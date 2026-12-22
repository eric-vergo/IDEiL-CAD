# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""The pty suite (tests/pty) in parallel worker processes, with the result of one serial run.

    python3 tests/pty/run_par.py [-j N] [--serial] [-k SUBSTRING] [--log-dir DIR] [--durations FILE]

Discovers exactly what `python3 -m unittest discover -s tests/pty -v` discovers, in the same order,
splits it into units (one test; or a whole class when it has a setUpClass fixture, which must not be
built once per worker; or a declared group, GROUPS below; test_crash, POST below, runs after the shards
in one process of its own), assigns the units to N shards (longest
first onto the lightest shard, weights from tests/pty/durations.tsv: deterministic for a given file
and N), and runs each shard as `python3 tests/pty/run_par.py --worker ...` (its own process, its own
log `<log-dir>/shard-<k>.log`). Every app a test starts is already isolated by the harness (a fresh
mkdtemp per test, IDEIL_CONFIG/session/recent/... off), so shards share nothing but the read-only
fixtures, the toolchain and IDEIL_MATHLIB_DIR (whose tests form one group: one Mathlib process at a
time per run).

The output is unittest's verbose output in discovery order (each test's line, its stderr notes, the
FAIL/ERROR blocks, `Ran N tests in Xs`, then `OK (...)` or `FAILED (...)`), as the serial run prints
it, so scripts/qa.sh and its readers see the same lines. A test that fails in a parallel shard is run once
more alone after all shards finished, under the runners' retry rule (scripts/retry_rule.py): when the retry
passes, a test that scripts/timing-bound.txt marks (it asserts only a time bound: a timed open, a storm of
resizes) and whose first run failed by time bounds alone (FAIL, each failure from `load_bound`: never an
error, a crash, a timeout or a dead shard) is RETRIED, a counted pass (`pty: RETRIED: <id> …`), and any
other test is FLAKY, a failure
(`pty: FLAKY: <id> …`, its word FLAKY, `FAILED (flaky=N)`), its first log named; a retry that fails again
fails. `--serial`: one process, no retry.
`IDEIL_TEST_JOBS` sets the default N (else min(8, cores / 3)); each shard starts when one of the
machine-wide test slots is free (scripts/par.py, IDEIL_TEST_SLOTS). `--write-durations` rewrites the
durations file from this run (every run writes `<log-dir>/durations.tsv`). Exit status 0 when every test passed or was skipped, 1 otherwise, 2 on
a bad argument.

Python, not Lean: it is the runner around the Python unittest suite and must speak its API.
"""

import argparse
import io
import json
import os
import subprocess
import sys
import time
import traceback
import re
import shutil
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
# the start of a time bound's failure text (tests/pty/harness_py.py TIME_BOUND; not imported, so this runner
# loads without the harness's modules)
TIME_BOUND = "time bound exceeded: "
# the folder the suite is discovered in: this one, or IDEIL_PTY_START (scripts/retry_rule.py's self-test plants a
# suite there)
START = os.environ.get("IDEIL_PTY_START") or HERE
DEFAULT_WEIGHT = 6.0
# Units that must stay in one shard, by test id prefixes: the Mathlib tests (one multi-GB Mathlib
# process at a time per run; three worktrees at once would otherwise start six).
GROUPS = [["test_mathlib.", "test_interface_behaviours.SupervisedTabSwitch.test_mathlib"]]
# Run after all shards, one after the other in one process: the crash and watchdog tests (aborting
# fixtures, signals, the stuck-worker timings), which failed in turn on loaded runs.
POST = ["test_crash."]
# the environment variable that names the run's folder of private temporary folders, one per test file
# (`file_tmpdir`): made by `main`, removed when the run ends
TMP_ROOT_VAR = "IDEIL_PTY_TMP_ROOT"


def flatten(suite):
    """The test cases of a (nested) suite, in order."""
    out = []
    for t in suite:
        if isinstance(t, unittest.TestSuite):
            out.extend(flatten(t))
        else:
            out.append(t)
    return out


def discover():
    """The suite of `python3 -m unittest discover -s tests/pty`, flattened (loader errors included)."""
    if START not in sys.path:
        sys.path.insert(0, START)
    return flatten(unittest.defaultTestLoader.discover(START, top_level_dir=START))


def has_class_fixture(test):
    """True when the test's class defines its own setUpClass (built once per class)."""
    cls = type(test)
    return getattr(cls.setUpClass, "__func__", None) is not unittest.TestCase.setUpClass.__func__


def units_of(tests):
    """Group test ids into scheduling units: class-fixture classes and GROUPS stay whole."""
    units, index = [], {}
    for t in tests:
        tid = t.id()
        key = tid
        for k, g in enumerate(GROUPS):
            if any(tid.startswith(x) for x in g):
                key = "group:%d" % k
        if key == tid and has_class_fixture(t):
            key = "class:" + tid.rsplit(".", 1)[0]
        if key not in index:
            index[key] = len(units)
            units.append([])
        units[index[key]].append(tid)
    return units


def read_durations(path):
    """Seconds per test id from a `id<TAB>seconds` file ({} when missing)."""
    d = {}
    try:
        with open(path, encoding="utf-8") as f:
            for line in f:
                parts = line.rstrip("\n").split("\t")
                if len(parts) == 2 and not line.startswith("#"):
                    d[parts[0]] = float(parts[1])
    except OSError:
        pass
    return d


def assign(units, n, durations):
    """Longest-processing-time-first assignment of units to n shards; deterministic (ties by
    first test id, then shard number). Returns a list of n lists of test ids."""
    w = [(sum(durations.get(t, DEFAULT_WEIGHT) for t in u), u) for u in units]
    w.sort(key=lambda x: (-x[0], x[1][0]))
    shards, load = [[] for _ in range(n)], [0.0] * n
    for weight, u in w:
        k = min(range(n), key=lambda i: (load[i], i))
        shards[k].extend(u)
        load[k] += weight
    return [s for s in shards if s], load


class Tee(io.TextIOBase):
    """A text stream writing to several streams (a test's stderr: its record and the shard log)."""

    def __init__(self, *streams):
        """Write to every stream in `streams`."""
        self.streams = streams

    def write(self, s):
        """Write `s` to every stream; returns its length."""
        for st in self.streams:
            st.write(s)
            st.flush()
        return len(s)

    def flush(self):
        """Flush every stream."""
        for st in self.streams:
            st.flush()


class Recorder(unittest.TextTestResult):
    """unittest's verbose result that also records, per test, its outcome word, duration and
    stderr notes, and the failure text, for the parent to merge."""

    def __init__(self, *a, **k):
        """As TextTestResult; `records` maps a test id to its record."""
        super().__init__(*a, **k)
        self.records = {}
        self._err = None
        self._t0 = 0.0

    def startTest(self, test):
        """Start the clock and route sys.stderr through a buffer (tee'd to the log)."""
        self._t0 = time.time()
        self._buf = io.StringIO()
        self._err = sys.stderr
        sys.stderr = Tee(self._buf, self._err)
        self.records[test.id()] = {"desc": self.getDescription(test), "word": "ok", "detail": ""}
        super().startTest(test)

    def stopTest(self, test):
        """Store the duration and the stderr notes; restore sys.stderr."""
        super().stopTest(test)
        if self._err is not None:
            sys.stderr = self._err
        r = self.records.setdefault(test.id(), {"desc": str(test), "word": "ok", "detail": ""})
        r["secs"] = round(time.time() - self._t0, 2)
        r["notes"] = self._buf.getvalue() if self._err is not None else ""

    def _rec(self, test, word, detail=""):
        """Set the outcome word (and failure text) of a test."""
        r = self.records.setdefault(test.id(), {"desc": self.getDescription(test), "secs": 0.0, "notes": ""})
        r["word"], r["detail"] = word, detail

    def _bad(self, test, word, text):
        """Add a failure (`word` FAIL) or an error (ERROR) with its text to a test's record. The record
        keeps the worst word (ERROR over FAIL) and every text, in order: a failed subtest that a later
        failure of the test follows still shows, so the retry rule (`only_time_bounds`) sees both."""
        r = self.records.setdefault(test.id(), {"desc": self.getDescription(test), "secs": 0.0, "notes": ""})
        prev = r.get("word") if r.get("word") in ("FAIL", "ERROR") else None
        r["word"] = "ERROR" if "ERROR" in (word, prev) else "FAIL"
        r["detail"] = (r.get("detail", "") + "\n" if prev else "") + text

    def addFailure(self, test, err):
        """Record FAIL with its traceback, after any failed subtest of the same test."""
        super().addFailure(test, err)
        self._bad(test, "FAIL", self.failures[-1][1])

    def addError(self, test, err):
        """Record ERROR with its traceback (also class-fixture errors, under their own id), after any
        failed subtest of the same test."""
        super().addError(test, err)
        self._bad(test, "ERROR", self.errors[-1][1])

    def addSubTest(self, test, subtest, err):
        """Record a failed or erring subtest on its test (FAIL, or ERROR when any subtest erred),
        with each subtest's traceback appended: a test with a failed subtest never reads `ok`."""
        super().addSubTest(test, subtest, err)
        if err is None:
            return
        word = "FAIL" if issubclass(err[0], test.failureException) else "ERROR"
        text = (self.failures if word == "FAIL" else self.errors)[-1][1]
        self._bad(test, word, "%s\n%s" % (subtest, text))

    def addSkip(self, test, reason):
        """Record a skip with its reason, as unittest words it."""
        super().addSkip(test, reason)
        self._rec(test, "skipped %r" % (reason,))

    def addExpectedFailure(self, test, err):
        """Record an expected failure."""
        super().addExpectedFailure(test, err)
        self._rec(test, "expected failure")

    def addUnexpectedSuccess(self, test):
        """Record an unexpected success."""
        super().addUnexpectedSuccess(test)
        self._rec(test, "unexpected success")


def file_tmpdir(module):
    """The private temporary folder of the test file `module` (made with mode 0700 when missing):
    `<IDEIL_PTY_TMP_ROOT>/<module>`, which the runner made and removes when the run ends; None without a
    root (a worker started by hand)."""
    root = os.environ.get(TMP_ROOT_VAR)
    if not root:
        return None
    d = os.path.join(root, module)
    os.makedirs(d, mode=0o700, exist_ok=True)
    return d


def worker(ids_file, out_json, log_path):
    """Run the test ids in `ids_file` (one per line, in order) and write their records as JSON. The ids
    of one test file run together with TMPDIR set to that file's private folder (`file_tmpdir`), so
    what its apps and their children leave there (the log of a killed app) goes with the run."""
    with open(ids_file, encoding="utf-8") as f:
        ids = [l.strip() for l in f if l.strip()]
    by_id = {t.id(): t for t in discover()}
    runs = []
    for i in ids:
        if i not in by_id:
            continue
        module = i.split(".")[0]
        if not runs or runs[-1][0] != module:
            runs.append((module, []))
        runs[-1][1].append(by_id[i])
    records = {}
    with open(log_path, "a", encoding="utf-8", buffering=1) as log:
        sys.stderr = log
        t0 = time.time()
        for module, tests in runs:
            d = file_tmpdir(module)
            if d:
                os.environ["TMPDIR"] = d
            res = unittest.TextTestRunner(stream=log, verbosity=2, resultclass=Recorder).run(
                unittest.TestSuite(tests))
            records.update(res.records)
        sys.stderr = sys.__stderr__
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump({"records": records, "secs": time.time() - t0}, f)
    return 0


def only_time_bounds(record):
    """Whether a failed test's first run failed by time bounds alone: its word is FAIL (not ERROR, not
    missing: an exception, a crash, a timeout or a dead shard is never a time bound) and every failure in
    its text starts with the harness's TIME_BOUND words (tests/pty/harness_py.py `load_bound`)."""
    if record.get("word") != "FAIL":
        return False
    detail = record.get("detail", "")
    fails = re.findall(r"^\w*(?:Error|Exception|Failure)\b.*$", detail, re.M)
    return bool(fails) and all(TIME_BOUND in f for f in fails)


def default_jobs():
    """IDEIL_TEST_JOBS, else min(8, cores / 3) (at least 1)."""
    v = os.environ.get("IDEIL_TEST_JOBS", "")
    if v.isdigit() and int(v) > 0:
        return int(v)
    return max(1, min(8, (os.cpu_count() or 3) // 3))


def run_shards(shards, log_dir, tag):
    """Start one worker process per shard, each when a machine-wide slot is free (scripts/par.py's slots),
    wait for all; returns {id: record} and per-shard info."""
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(HERE)), "scripts"))
    import par  # noqa: E402  (scripts/par.py: the machine-wide test slots)
    sys.path.pop(0)
    procs, slots = [], []
    for k, ids in enumerate(shards):
        slot = par.try_slot()
        while slot is None:
            for _k, p, _b in procs:
                if p.poll() is not None and slots[_k] is not None:
                    par.give_slot(slots[_k])
                    slots[_k] = None
            time.sleep(0.2)
            slot = par.try_slot()
        slots.append(slot)
        base = os.path.join(log_dir, "%s-%d" % (tag, k))
        with open(base + ".ids", "w", encoding="utf-8") as f:
            f.write("\n".join(ids) + "\n")
        open(base + ".log", "w").close()
        env = dict(os.environ, IDEIL_PTY_SHARD=str(k))
        p = subprocess.Popen([sys.executable, os.path.abspath(__file__), "--worker", base + ".ids",
                              base + ".json", base + ".log"], env=env, stdin=subprocess.DEVNULL,
                             stdout=open(base + ".out", "w"), stderr=subprocess.STDOUT)
        procs.append((k, p, base))
    records, info = {}, []
    for k, p, base in procs:
        rc = p.wait()
        if slots[k] is not None:
            par.give_slot(slots[k])
            slots[k] = None
        try:
            with open(base + ".json", encoding="utf-8") as f:
                data = json.load(f)
        except (OSError, ValueError):
            data = {"records": {}, "secs": 0.0}
        for tid, r in data["records"].items():
            r["log"] = base + ".log"
            records[tid] = r
        info.append((k, rc, round(data.get("secs", 0.0), 1), len(shards[k]), base + ".log"))
    return records, info


def main(argv):
    """Parse the arguments, run the suite, print the merged result; returns the exit status."""
    ap = argparse.ArgumentParser(add_help=True)
    ap.add_argument("-j", "--jobs", type=int, default=0)
    ap.add_argument("--serial", action="store_true")
    ap.add_argument("-k", dest="pattern", default="")
    ap.add_argument("--log-dir", default=os.environ.get("IDEIL_PTY_LOG_DIR", ""))
    ap.add_argument("--durations", default=os.path.join(HERE, "durations.tsv"))
    ap.add_argument("--write-durations", action="store_true")
    ap.add_argument("--worker", nargs=3, metavar=("IDS", "JSON", "LOG"))
    a = ap.parse_args(argv)
    if a.worker:
        return worker(*a.worker)
    # every test file's apps get a TMPDIR of their own under one folder of this run, removed at its end
    # (a killed app leaves its stderr log there, never in the shared temporary folder)
    root = tempfile.mkdtemp(prefix="ideil-pty-tmp.", dir="/tmp" if sys.platform == "darwin" else None)
    os.environ[TMP_ROOT_VAR] = root
    try:
        return run(a)
    finally:
        shutil.rmtree(root, ignore_errors=True)


def run(a):
    """The run of the suite for the parsed arguments `a` (`main`); returns the exit status."""
    t_start = time.time()
    tests = discover()
    order = [t.id() for t in tests]
    if a.pattern:
        order = [i for i in order if a.pattern in i]
    n = 1 if a.serial else (a.jobs or default_jobs())
    log_dir = a.log_dir or os.path.join(os.path.dirname(os.path.dirname(HERE)), ".lake", "pty-par")
    os.makedirs(log_dir, exist_ok=True)
    durations = read_durations(a.durations)
    keep = set(order)
    post = [i for i in order if any(i.startswith(x) for x in POST)] if not a.serial else []
    units = [[i for i in u if i in keep and i not in post] for u in units_of(tests)]
    units = [u for u in units if u]
    shards, load = assign(units, n, durations)
    sys.stdout.write("pty: %d tests in %d shard(s) (IDEIL_TEST_JOBS=%d%s), logs %s/shard-*.log\n"
                     % (len(order), len(shards), n, ", serial" if a.serial else "", log_dir))
    sys.stdout.flush()
    records, info = run_shards(shards, log_dir, "shard")
    if post:  # the timing-sensitive group, alone (within this suite) after the shards
        precs, pinfo = run_shards([post], log_dir, "post")
        records.update(precs)
        info += [(len(info) + k, rc, secs, cnt, log) for k, rc, secs, cnt, log in pinfo]
    retried, flaky = [], []
    bad = [i for i in order if records.get(i, {}).get("word", "missing") in ("FAIL", "ERROR", "missing")]
    if bad and not a.serial and len(shards) > 1:
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(HERE)), "scripts"))
        import retry_rule  # noqa: E402  (scripts/retry_rule.py: which retried checks may pass)
        sys.path.pop(0)
        rows = retry_rule.read_list()
        again, _ = run_shards([bad], log_dir, "retry")
        for i in bad:
            first = records.get(i, {"word": "missing", "log": "?"})
            r = again.get(i)
            if r and r["word"] not in ("FAIL", "ERROR"):
                r["notes"] = first.get("notes", "") + r.get("notes", "")
                entry = (i, first["word"], first.get("log", "?"), r["log"])
                if (retry_rule.verdict("pty", True, [i], rows) == "RETRIED"
                        and only_time_bounds(first)):
                    retried.append(entry + (retry_rule.reason_for("pty", i, rows),))
                else:
                    flaky.append(entry)
                    r["word"] = "FLAKY"
                    r["detail"] = ("failed in its shard (%s), then passed alone; not timing-bound "
                                   "(scripts/timing-bound.txt), or its first run failed otherwise than by "
                                   "a time bound\n%s" % (first["word"], first.get("detail", "")))
                    r["first_log"] = first.get("log", "?")
                records[i] = r
            elif r:
                r["first_log"] = first.get("log", "?")
                records[i] = r
    out = sys.stdout
    fails, errors, flakes, skips, xf, us = [], [], [], 0, 0, 0
    for i in order:
        r = records.get(i)
        if r is None:
            r = {"desc": i, "word": "ERROR", "detail": "the shard died before this test reported "
                 "(see the shard logs)\n", "notes": "", "log": "?"}
            records[i] = r
        out.write("%s ... %s\n" % (r["desc"], r["word"]) if not r.get("notes") else
                  "%s ... %s%s\n" % (r["desc"], r["notes"] if r["notes"].endswith("\n") else r["notes"] + "\n", r["word"]))
        w = r["word"]
        if w == "FAIL":
            fails.append(i)
        elif w == "ERROR":
            errors.append(i)
        elif w == "FLAKY":
            flakes.append(i)
        elif w.startswith("skipped"):
            skips += 1
        elif w == "expected failure":
            xf += 1
        elif w == "unexpected success":
            us += 1
    for kind, ids in (("ERROR", errors), ("FAIL", fails), ("FLAKY", flakes)):
        for i in ids:
            r = records[i]
            out.write("\n" + "=" * 70 + "\n%s: %s\n" % (kind, r["desc"].split("\n")[0]) + "-" * 70 + "\n")
            out.write(r.get("detail", ""))
            out.write("(log: %s%s)\n" % (r.get("log", "?"), ", first attempt " + r["first_log"] if r.get("first_log") else ""))
    elapsed = time.time() - t_start
    out.write("\n" + "-" * 70 + "\n")
    for k, rc, secs, cnt, log in info:
        out.write("pty shard %d: %d tests, %.1f s, exit %d, %s\n" % (k, cnt, secs, rc, log))
    for i, w, first, again, why in retried:
        out.write("pty: RETRIED: %s (timing-bound: %s; %s in its shard, log %s; passed alone, log %s)\n"
                  % (i, why, w, first, again))
    for i, w, first, again in flaky:
        out.write("pty: FLAKY: %s (%s in its shard, log %s; passed alone, log %s; not timing-bound)\n"
                  % (i, w, first, again))
    for path in [os.path.join(log_dir, "durations.tsv")] + ([a.durations] if a.write_durations else []):
        with open(path, "w", encoding="utf-8") as f:
            f.write("# seconds per test of one run (tests/pty/run_par.py --write-durations); shard weights\n")
            for i in order:
                f.write("%s\t%.1f\n" % (i, records[i].get("secs", DEFAULT_WEIGHT)))
    out.write("Ran %d test%s in %.3fs\n\n" % (len(order), "" if len(order) == 1 else "s", elapsed))
    extra = []
    if fails:
        extra.append("failures=%d" % len(fails))
    if errors:
        extra.append("errors=%d" % len(errors))
    if flakes:
        extra.append("flaky=%d" % len(flakes))
    if retried:
        extra.append("retried=%d" % len(retried))
    if skips:
        extra.append("skipped=%d" % skips)
    if xf:
        extra.append("expected failures=%d" % xf)
    if us:
        extra.append("unexpected successes=%d" % us)
    ok = not fails and not errors and not flakes and not us
    out.write(("OK" if ok else "FAILED") + (" (%s)" % ", ".join(extra) if extra else "") + "\n")
    out.flush()
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
