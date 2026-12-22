# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Run a list of shell jobs on N workers, one log per job, and report them in list order.

    python3 -I scripts/par.py [-j N] [--serial] --logs DIR [--title T] [--first A,B,...] [--print-logs] JOBFILE

    python3 -I scripts/par.py --engine ENGINE_TEST [--seconds N]

--engine runs the engine suite in eight serial shards and its timing lane, within one deadline.
Every unit in the executable's inventory must appear in its shard exactly once. IDEIL_TEST_RESERVE_GIB
sets the minimum free disk space during that run (default 0). The exit status is nonzero on a missing,
failed or inconclusive result, a missed deadline or an exhausted disk reserve.

JOBFILE: one job per line, `name<TAB>bash command` (blank lines and `#` lines skipped). The jobs start
in file order, except that the jobs named by `--first` start before all others, in that order (the
longest first: the wall time is then close to the longest job's); each runs as `bash -c <command>` in its own process
group with stdin from /dev/null and stdout + stderr to `<DIR>/<name>.log`. `-j` defaults to
IDEIL_TEST_JOBS, else min(8, cores / 3); `--serial` is `-j 1`. A line per finished job goes to stderr
as it happens (`[k/n] name ok 12.3 s`). At the end, in file order: with `--print-logs`, every job's log
(so the merged output is the serial run's output), then one line per job (`<title>: <name> ok|FAIL(rc)
<secs> s <log>`), and `<DIR>/summary.tsv` (name, status, seconds, log, start offset in seconds). An interrupt (SIGINT/SIGTERM)
kills every running job's process group.

Admission (so a gate starts no more than the machine can run): a job starts only while fewer than
`allowed` jobs run, where `allowed` is the worker count N while the 1-minute load average is at most the
number of cores, and N × cores / load (at least 2) above it, re-read before each start. `--heavy A,B,...`:
jobs that each keep several cores busy (a build, a suite of their own processes); at most IDEIL_TEST_HEAVY
(default max(2, cores / 6)) of them run at once, and a waiting heavy job lets the next light one start
first. `--late A,B,...`: jobs that start only once every other job has started and at most two others still
run (a timing stage that wants a quieter machine). A held job is said once on stderr (`hold: ...`).

Machine-wide slots: before it starts a job, par.py takes one of IDEIL_TEST_SLOTS slots (default
cores / 2; 0 = no limit), an exclusive `flock` on /tmp/ideil-test-slots/slot-<k>, held by par.py (not the job)
until the job ends; every runner of every worktree (par.py, tests/pty/run_par.py shards) draws from the same
slots, so several worktrees' suites share the machine instead of oversubscribing it, and a dead runner's slots are
free at once (the kernel drops its locks). `--no-slot A,B,...`: jobs that only coordinate other runners (whose
own jobs take slots) start without one; `--no-slot '*'`: none takes a slot. Exit status: 0 when every job exited 0, else 1; 2 on a bad
job file.

A job's process group is ended with it: when the job's own process exits (its command ended, or a `timeout` inside
it killed the command it ran), every process still in the job's process group gets SIGKILL before the job counts as
done, so a test binary whose wrapper was killed cannot run on as an orphan. Only that group is signalled, never a
process chosen by name. On macOS the exit is seen through kqueue before the job's process is reaped, so its group id
cannot have been reused; elsewhere the group is signalled right after the reap.

Python, not Lean: a small process pool for the shell test runners (bash 3.2 on macOS has no `wait -n`).
"""

import argparse
import fcntl
import math
import os
import select
import shutil
import signal
import subprocess
import sys
import tempfile
import time


def default_jobs():
    """IDEIL_TEST_JOBS, else min(8, cores / 3), at least 1."""
    v = os.environ.get("IDEIL_TEST_JOBS", "")
    if v.isdigit() and int(v) > 0:
        return int(v)
    return max(1, min(8, (os.cpu_count() or 3) // 3))


SLOT_DIR = "/tmp/ideil-test-slots"


def slot_count():
    """IDEIL_TEST_SLOTS (0: no limit), else cores / 2, at least 2."""
    v = os.environ.get("IDEIL_TEST_SLOTS", "")
    if v.isdigit():
        return int(v)
    return max(2, (os.cpu_count() or 4) // 2)


def try_slot():
    """A free machine-wide slot: the fd holding its flock (close it to give the slot back); -1 when slots
    are off; None when every slot is taken."""
    n = slot_count()
    if n == 0:
        return -1
    os.makedirs(SLOT_DIR, exist_ok=True)
    for k in range(n):
        fd = os.open(os.path.join(SLOT_DIR, "slot-%d" % k), os.O_CREAT | os.O_RDWR, 0o666)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            return fd
        except OSError:
            os.close(fd)
    return None


def give_slot(fd):
    """Give a slot from try_slot back (closing its fd drops the lock)."""
    if fd is not None and fd >= 0:
        os.close(fd)


def heavy_cap():
    """IDEIL_TEST_HEAVY, else max(2, cores / 6): the heavy jobs that may run at once."""
    v = os.environ.get("IDEIL_TEST_HEAVY", "")
    if v.isdigit() and int(v) > 0:
        return int(v)
    return max(2, (os.cpu_count() or 12) // 6)


def load_avg():
    """The 1-minute load average (0 when it cannot be read)."""
    try:
        return os.getloadavg()[0]
    except OSError:
        return 0.0


def end_group(pgid):
    """SIGKILL every process left in process group `pgid` (a job's: its leader is the job's own process, started
    by this runner in a new session); nothing when the group is empty."""
    try:
        os.killpg(pgid, signal.SIGKILL)
    except OSError:
        pass


class Reaper:
    """Waits for the jobs' processes and ends each one's process group before it is reaped (`end_group`): with
    kqueue's exit notes where there are (macOS; the exited process stays unreaped, so its group id is still
    reserved), else by `waitpid` first."""

    def __init__(self):
        """A kqueue when the platform has one."""
        self.kq = select.kqueue() if hasattr(select, "kqueue") else None
        self.exited = []

    def watch(self, pid):
        """Ask for the exit note of job process `pid` (one that has already exited is noted at once)."""
        if self.kq is None:
            return
        ev = select.kevent(pid, filter=select.KQ_FILTER_PROC, flags=select.KQ_EV_ADD | select.KQ_EV_ONESHOT,
                           fflags=select.KQ_NOTE_EXIT)
        try:
            self.kq.control([ev], 0, 0)
        except OSError:
            self.exited.append(pid)

    def reap(self, timeout):
        """One exited job process, its group ended and the process reaped: `(pid, status)`, or None when none
        exited within `timeout` seconds."""
        if self.kq is None:
            pid, status = os.waitpid(-1, os.WNOHANG)
            if pid == 0:
                time.sleep(timeout)
                return None
            end_group(pid)
            return pid, status
        if not self.exited:
            self.exited.extend(e.ident for e in self.kq.control(None, 16, timeout))
        if not self.exited:
            return None
        pid = self.exited.pop(0)
        end_group(pid)
        _pid, status = os.waitpid(pid, 0)
        return pid, status


def allowed_jobs(n, load, cores):
    """How many jobs may run at once with N workers at this load: N up to one per core of load, then
    N x cores / load, at least 2 (and at most N)."""
    if load <= cores:
        return n
    return max(min(2, n), min(n, int(n * cores / load)))


def read_jobs(path):
    """The (name, command) pairs of a job file; exits 2 on a malformed line or a duplicate name."""
    jobs, seen = [], set()
    with open(path, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            line = line.rstrip("\n")
            if not line.strip() or line.lstrip().startswith("#"):
                continue
            if "\t" not in line:
                sys.stderr.write("par: %s:%d: want name<TAB>command\n" % (path, n))
                sys.exit(2)
            name, cmd = line.split("\t", 1)
            if name in seen or "/" in name:
                sys.stderr.write("par: %s:%d: bad or duplicate job name %r\n" % (path, n, name))
                sys.exit(2)
            seen.add(name)
            jobs.append((name, cmd))
    return jobs


class EngineSuite:
    """Run the engine units in serial shards with the same deadline and process-group cleanup for each child."""

    def __init__(self, exe, seconds):
        """Use a single suite deadline. Empty the selector environment even for a retry from QA."""
        self.exe = exe
        self.stop = time.monotonic() + seconds
        self.reserve = float(os.environ.get("IDEIL_TEST_RESERVE_GIB", "0"))
        if self.reserve < 0 or not math.isfinite(self.reserve):
            raise ValueError("invalid disk reserve")
        self.env = dict(os.environ, IDEIL_TEST_UNIT_TIMES="1")
        for key in ("SHARD", "CLAIMS", "COSTS", "RERUN", "UNITS", "PART"):
            self.env.pop("IDEIL_TEST_" + key, None)
        self.reaper = Reaper()
        self.interrupted = False

    def interrupt(self, _sig, _frame):
        """Defer interruption until the child's group can be stopped and reaped."""
        self.interrupted = True

    def guard(self):
        """Refuse to start or continue with an interrupt, expired deadline or depleted disk reserve."""
        if self.interrupted:
            raise RuntimeError("interrupted")
        if time.monotonic() >= self.stop:
            raise RuntimeError("engine suite deadline exceeded")
        if self.reserve and shutil.disk_usage(".").free < self.reserve * (1 << 30):
            raise RuntimeError("below disk reserve of %g GiB" % self.reserve)

    def child(self, shard):
        """Capture a single listing or shard. Keep stderr separate so diagnostics cannot corrupt unit rows."""
        self.guard()
        args = [self.exe] if shard else [self.exe, "--list-units"]
        env = dict(self.env, IDEIL_TEST_SHARD=shard) if shard else self.env
        with tempfile.TemporaryFile() as log, tempfile.TemporaryFile() as err:
            p = subprocess.Popen(args, env=env, stdout=log, stderr=err, start_new_session=True)
            try:
                self.reaper.watch(p.pid)
                while True:
                    self.guard()
                    done = self.reaper.reap(0.2)
                    if done:
                        p.returncode = os.waitstatus_to_exitcode(done[1])
                        break
            finally:
                if p.returncode is None:
                    end_group(p.pid)
                    p.wait(timeout=5)
                err.seek(0)
                diagnostics = err.read()
                sys.stderr.buffer.write(diagnostics)
                sys.stderr.buffer.flush()
                log.seek(0)
                text = log.read().decode("utf-8", errors="replace")
                if shard or p.returncode:
                    print(text.replace("engine-unit:", "shard result:"), end="", flush=True)
            if p.returncode:
                raise SystemExit(p.returncode)
            if any(line.startswith((b"FAIL:", b"NOT COMPARABLE:")) for line in diagnostics.splitlines()):
                raise ValueError("engine diagnostics contradict a successful exit")
            return text.splitlines()

    def run(self):
        """Check each ordered set against the compiled inventory, including the timing lane and empty shards."""
        signal.signal(signal.SIGHUP, self.interrupt)
        signal.signal(signal.SIGINT, self.interrupt)
        signal.signal(signal.SIGTERM, self.interrupt)
        groups = {str(i + 1) + "/8": [] for i in range(8)}
        groups["timing"] = []
        rows = self.child(None)
        if len(rows) < 2 or rows[-1] != "units\t%d" % (len(rows) - 1):
            raise ValueError("missing or incomplete engine unit inventory")
        names = set()
        for i, line in enumerate(rows[:-1]):
            index, kind, name = line.split("\t")
            if index != str(i) or kind not in ("timing", "plain") or not name:
                raise ValueError("bad unit inventory: " + line)
            if name in names:
                raise ValueError("duplicate engine unit name: " + name)
            names.add(name)
            groups["timing" if kind == "timing" else "%d/8" % (1 + i % 8)].append((index, name))
        total = 0
        for shard, expected in groups.items():
            print("engine shard", shard, flush=True)
            lines = self.child(shard)
            seen, count = [], 0
            for line in lines:
                if line.startswith("unit\t"):
                    _, index, name, elapsed, checks = line.split("\t")
                    if not elapsed.isdecimal() or not checks.isdecimal() or not int(checks):
                        raise ValueError("bad unit row: " + line)
                    seen.append((index, name))
                    count += int(checks)
            if seen != expected:
                raise ValueError("shard %s: expected %r, saw %r" % (shard, expected, seen))
            summaries = [line for line in lines if line.startswith("engine-unit:")]
            if summaries != ["engine-unit: %d passed, 0 failed" % count]:
                raise ValueError("shard %s: incomplete or inconsistent results" % shard)
            total += count
        self.guard()
        if not total:
            raise ValueError("no engine checks")
        print("engine suite: %d units" % (len(rows) - 1))
        print("engine-unit: %d passed, 0 failed" % total)
        return 0


def engine(argv):
    """Run just the engine suite with a single bounded budget under qa.sh or gate.sh."""
    ap = argparse.ArgumentParser()
    ap.add_argument("--engine", required=True)
    ap.add_argument("--seconds", type=int, default=5590)
    args = ap.parse_args(argv)
    try:
        return EngineSuite(args.engine, args.seconds).run()
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired) as e:
        print("FAIL: engine suite:", e, file=sys.stderr)
        return 1


def main(argv):
    """Run the job file; returns the exit status."""
    ap = argparse.ArgumentParser()
    ap.add_argument("-j", "--jobs", type=int, default=0)
    ap.add_argument("--serial", action="store_true")
    ap.add_argument("--logs", required=True)
    ap.add_argument("--title", default="par")
    ap.add_argument("--print-logs", action="store_true")
    ap.add_argument("--first", default="")
    ap.add_argument("--no-slot", default="")
    ap.add_argument("--heavy", default="")
    ap.add_argument("--late", default="")
    ap.add_argument("jobfile")
    a = ap.parse_args(argv)
    jobs = read_jobs(a.jobfile)
    n = 1 if a.serial else (a.jobs or default_jobs())
    os.makedirs(a.logs, exist_ok=True)
    names = [j[0] for j in jobs]
    first = [names.index(x) for x in a.first.split(",") if x in names]
    running, done, queue = {}, {}, first + [i for i in range(len(jobs)) if i not in first]
    t_all = time.time()

    def kill_all(sig, _frame):
        """Signal handler: kill every running job's process group, then exit."""
        for p, _i, _t, _s in running.values():
            try:
                os.killpg(p.pid, signal.SIGTERM)
            except OSError:
                pass
        sys.exit(130 if sig == signal.SIGINT else 143)

    reaper = Reaper()

    signal.signal(signal.SIGINT, kill_all)
    signal.signal(signal.SIGTERM, kill_all)
    sys.stderr.write("%s: %d jobs on %d worker(s), logs in %s\n" % (a.title, len(jobs), n, a.logs))
    free = set(names) if a.no_slot == "*" else set(x for x in a.no_slot.split(",") if x)
    heavy = set(x for x in a.heavy.split(",") if x)
    late = set(x for x in a.late.split(",") if x)
    cap, cores, held = heavy_cap(), os.cpu_count() or 1, set()
    started = {}

    def hold(name, why):
        """Say once on stderr why job `name` waits."""
        if name not in held:
            held.add(name)
            sys.stderr.write("hold: %s (%s)\n" % (name, why))

    def eligible():
        """The queue position of the first job that may start now, or None."""
        n_heavy = sum(1 for _p, i, _t, _s in running.values() if jobs[i][0] in heavy)
        others_left = any(jobs[i][0] not in late for i in queue)
        n_others = sum(1 for _p, i, _t, _s in running.values() if jobs[i][0] not in late)
        for pos, i in enumerate(queue):
            name = jobs[i][0]
            if name in heavy and n_heavy >= cap:
                hold(name, "%d heavy jobs run" % n_heavy)
                continue
            if name in late and (others_left or n_others > 2):
                hold(name, "late: other jobs still run")
                continue
            return pos
        return None

    while queue or running:
        while queue and len(running) < n:
            load = load_avg()
            if running and len(running) >= allowed_jobs(n, load, cores):
                hold("next", "load %.1f on %d cores: %d at once" % (load, cores, allowed_jobs(n, load, cores)))
                break
            pos = eligible()
            if pos is None:
                break
            i = queue[pos]
            name, cmd = jobs[i]
            slot = -1 if name in free else try_slot()
            if slot is None:
                break
            queue.pop(pos)
            log = os.path.join(a.logs, name + ".log")
            p = subprocess.Popen(["bash", "-c", cmd], stdin=subprocess.DEVNULL,
                                 stdout=open(log, "w"), stderr=subprocess.STDOUT, start_new_session=True)
            running[p.pid] = (p, i, time.time(), slot)
            reaper.watch(p.pid)
            started[i] = time.time() - t_all
        if not running:
            time.sleep(0.2)
            continue
        got = reaper.reap(0.2)
        if got is None:
            continue
        pid, status = got
        if pid not in running:
            continue
        p, i, t0, slot = running.pop(pid)
        give_slot(slot)
        rc = os.waitstatus_to_exitcode(status)
        secs = time.time() - t0
        done[i] = (rc, secs)
        sys.stderr.write("[%d/%d] %s %s %.1f s\n" % (len(done), len(jobs), jobs[i][0],
                                                    "ok" if rc == 0 else "FAIL(%d)" % rc, secs))
        sys.stderr.flush()
    out = sys.stdout
    if a.print_logs:
        for i, (name, _cmd) in enumerate(jobs):
            with open(os.path.join(a.logs, name + ".log"), encoding="utf-8", errors="replace") as f:
                text = f.read()
            out.write(text if not text or text.endswith("\n") else text + "\n")
    bad = 0
    with open(os.path.join(a.logs, "summary.tsv"), "w", encoding="utf-8") as tsv:
        for i, (name, _cmd) in enumerate(jobs):
            rc, secs = done[i]
            log = os.path.join(a.logs, name + ".log")
            st = "ok" if rc == 0 else "FAIL(%d)" % rc
            bad += rc != 0
            tsv.write("%s\t%s\t%.1f\t%s\t%.1f\n" % (name, st, secs, log, started.get(i, 0.0)))
            out.write("%s: %-24s %-8s %6.1f s  %s\n" % (a.title, name, st, secs, log))
    out.write("%s: %d jobs, %d failed, %.1f s on %d worker(s)\n" % (a.title, len(jobs), bad, time.time() - t_all, n))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit((engine if sys.argv[1:2] == ["--engine"] else main)(sys.argv[1:]))
