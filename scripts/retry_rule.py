# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""The retry rule of the test runners: which failed checks may run again and turn green.

    python3 -I scripts/retry_rule.py verdict RUNNER ok|fail CHECK...
    python3 -I scripts/retry_rule.py rerun --runner R --jobs JOBFILE --logs DIR [--only GLOB,...]
        [--checks REGEX] [--keep PATTERN]... [--env K=V]... [--prefix CMD] [--list FILE] [--fail-codes N,...]
    python3 -I scripts/retry_rule.py timing-bound RUNNER CHECK
    python3 -I scripts/retry_rule.py selftest

A runner (qa.sh, accept.sh, gui-smoke.sh, gui-regress.sh, tests/engine/run.sh, tests/pty/run_par.py) runs a
check that failed beside other work once more alone. The verdict of that second run:

- the second run failed: FAIL;
- it passed and every check that failed the first time is timing-bound (a row of scripts/timing-bound.txt
  `<runner> <check glob> <reason>`: the check asserts a duration, a rate or a CPU budget, so a busy machine can
  fail it without a defect): RETRIED, a pass that the runner names and counts in its summary;
- it passed and some check that failed the first time is not on the list: FLAKY. FLAKY is not a pass: the
  stage and the run end non-green, and the first run's log is kept as `<name>.first.log` and named.

A check that failed without a name (no FAIL line) is the job itself (its name), which is timing-bound only
when the list names it. A job whose first run did not end with the runner's "checks failed" status (`--fail-codes`,
default 1: a crash or a signal, a timeout's 124, a missing program's 127, any other code) is never RETRIED,
whatever FAIL lines it printed: the job itself is then among its failed checks, and a pass of the second run is
FLAKY.

`rerun` works on the job file and `<DIR>/summary.tsv` of a scripts/par.py run: for each job whose status is
not `ok` (and whose name matches a glob of `--only`, when given) it keeps each of its logs (`--keep` patterns
with `{name}`; default `<DIR>/{name}.log`) as a copy with `.first` before the last `.log`, runs the job again
alone through par.py (`-j 1`, no slot; `--env` settings and `--prefix` put before its command), puts the new
par.py log at `<DIR>/<name>.log`, writes the verdict into summary.tsv (`RETRIED`, `FLAKY` or `FAIL(<rc>)`) and
prints one line per job (`<runner>: RETRIED: <name> (…)`, `<runner>: FLAKY: <name> (…)`,
`<runner>: FAIL: <name> (…)`). The names of the checks that failed come from the kept logs' lines that match
`--checks` (group 1), prefixed `<job>:`; none matched: the job's name. Exit status 0 when no job ended FLAKY or FAIL, 1 otherwise, 2 on a bad
argument. `verdict` prints the word and exits 0 for RETRIED, 1 otherwise. `selftest` runs planted jobs
through par.py and `rerun` (a check that fails once then passes, unmarked and marked; one that always
fails) and checks that every runner above goes through this file; the Lean suites' timing stages under the list, and the
defs of LeanTests reading no clock outside the support module unless `clock-allow.txt` names them with a reason,
and those a timing unit reaches reading none at all (`lean_clocks_outside_support`, with planted units: the fast
first line over the source text); and that the reach stages of scripts/gate.sh and scripts/qa.sh run the clock rule
on the built environment (`ideil-reach clocks-selftest`, `ideil-reach clocks`), which is the one that decides.

Python, not Lean: it runs around scripts/par.py and the shell runners before anything is built.
"""

import fnmatch
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
LIST = os.path.join(HERE, "timing-bound.txt")
# the runners that retry a failed check; each must go through this rule (the self-test reads them)
RUNNERS = ["scripts/qa.sh", "scripts/accept.sh", "scripts/gui-smoke.sh", "scripts/gui-regress.sh",
           "tests/engine/run.sh", "tests/pty/run_par.py"]


def read_list(path=None):
    """The rows of the timing-bound list (`path`, else IDEIL_TIMING_BOUND_LIST, else scripts/timing-bound.txt) as
    (runner, glob, reason); `#` lines and blank lines skipped."""
    path = path or os.environ.get("IDEIL_TIMING_BOUND_LIST") or LIST
    rows = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            parts = s.split(None, 2)
            if len(parts) < 3:
                raise ValueError("timing-bound list: a row needs runner, check and reason: %r" % s)
            rows.append((parts[0], parts[1], parts[2]))
    return rows


def reason_for(runner, check, rows):
    """The reason of the first row that marks `check` of `runner` timing-bound, or None."""
    for r, g, why in rows:
        if r == runner and fnmatch.fnmatchcase(check, g):
            return why
    return None


def verdict(runner, retry_ok, checks, rows, abnormal=False):
    """FAIL when the retry failed; RETRIED when it passed, the first run ended normally (not `abnormal`) and
    every check is timing-bound; else FLAKY."""
    if not retry_ok:
        return "FAIL"
    if not abnormal and checks and all(reason_for(runner, c, rows) for c in checks):
        return "RETRIED"
    return "FLAKY"


def abnormal_end(status, codes):
    """Whether a par.py status (`FAIL(<rc>)`) is not the runner's "checks failed" status: an exit code
    outside `codes`, a signal (a negative code, or 128 + the signal from a shell), anything unreadable."""
    m = re.match(r"^FAIL\((-?\d+)\)$", status or "")
    return not m or int(m.group(1)) not in codes


def read_jobs(path):
    """The (name, command) pairs of a scripts/par.py job file, in order."""
    jobs = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\n")
            if not line.strip() or line.startswith("#") or "\t" not in line:
                continue
            name, cmd = line.split("\t", 1)
            jobs.append((name, cmd))
    return jobs


def read_summary(path):
    """The rows of a par.py summary.tsv as lists of cells, in order."""
    with open(path, encoding="utf-8") as f:
        return [l.rstrip("\n").split("\t") for l in f if l.strip()]


def first_copy(path):
    """The name of a log's kept first copy: `.first` before the last `.log` (else at the end)."""
    return path[:-4] + ".first.log" if path.endswith(".log") else path + ".first"


def failed_checks(name, logs, pattern):
    """The checks the logs name as failed (`pattern`'s group 1, `<name>:` before each), else [name]."""
    found = []
    if pattern:
        rx = re.compile(pattern)
        for log in logs:
            try:
                with open(log, encoding="utf-8", errors="replace") as f:
                    for line in f:
                        m = rx.search(line.rstrip("\n"))
                        if m and m.group(1).strip():
                            c = "%s:%s" % (name, m.group(1).strip())
                            if c not in found:
                                found.append(c)
            except OSError:
                pass
    return found or [name]


def rerun(runner, jobfile, logs, pattern, env, prefix, list_path, only=(), keep=(), codes=(1,)):
    """Run every job of `logs`/summary.tsv that did not pass (and matches `only`) once more alone; write and
    print the verdicts; returns 1 when one ended FLAKY or FAIL, else 0."""
    rows = read_list(list_path)
    jobs = dict(read_jobs(jobfile))
    summ_path = os.path.join(logs, "summary.tsv")
    summary = read_summary(summ_path)
    bad = 0
    for row in summary:
        name, st = row[0], row[1]
        if st == "ok" or name not in jobs or (only and not any(fnmatch.fnmatchcase(name, g) for g in only)):
            continue
        log = os.path.join(logs, name + ".log")
        kept = []
        for k in (keep or [os.path.join(logs, "{name}.log")]):
            src = k.replace("{name}", name)
            if os.path.exists(src):
                shutil.copyfile(src, first_copy(src))
                kept.append(first_copy(src))
        first = kept[0] if kept else first_copy(log)
        checks = failed_checks(name, kept, pattern)
        odd = abnormal_end(st, codes)
        if odd and name not in checks:
            checks.append(name)
        rdir = os.path.join(logs, "retry")
        os.makedirs(rdir, exist_ok=True)
        rjobs = os.path.join(rdir, name + ".tsv")
        cmd = jobs[name]
        if env:
            cmd = "export %s; %s" % (" ".join(shlex.quote(e) for e in env), cmd)
        if prefix:
            cmd = "%s bash -c %s" % (prefix, shlex.quote(cmd))
        with open(rjobs, "w", encoding="utf-8") as f:
            f.write("%s\t%s\n" % (name, cmd))
        subprocess.run([sys.executable, "-I", os.path.join(HERE, "par.py"), "-j", "1", "--no-slot", "*",
                        "--logs", rdir, "--title", runner + "-retry", rjobs],
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=False)
        rst = "FAIL(2)"
        try:
            for r in read_summary(os.path.join(rdir, "summary.tsv")):
                if r[0] == name:
                    rst = r[1]
                    if len(r) > 2:
                        row[2] = r[2]
        except OSError:
            pass
        if os.path.exists(os.path.join(rdir, name + ".log")):
            shutil.copyfile(os.path.join(rdir, name + ".log"), log)
        v = verdict(runner, rst == "ok", checks, rows, odd)
        names = "; ".join(c[len(name) + 1:] if c.startswith(name + ":") else c for c in checks)[:200]
        firsts = ", ".join(kept) or first
        if v == "RETRIED":
            row[1] = "RETRIED"
            why = reason_for(runner, checks[0], rows)
            print("%s: RETRIED: %s (timing-bound: %s; first run failed: %s; first log %s)"
                  % (runner, name, why, names, firsts))
        elif v == "FLAKY":
            row[1] = "FLAKY"
            bad += 1
            why = ("its first run ended %s, not with the checks-failed status: never a time bound" % st
                   if odd else "not timing-bound")
            print("%s: FLAKY: %s (failed, then passed alone; %s; first run failed: %s; first log %s)"
                  % (runner, name, why, names, firsts))
        else:
            row[1] = rst if rst.startswith("FAIL") else "FAIL(1)"
            bad += 1
            print("%s: FAIL: %s (failed twice; first run failed: %s; first log %s; log %s)"
                  % (runner, name, names, firsts, log))
    with open(summ_path, "w", encoding="utf-8") as f:
        for row in summary:
            f.write("\t".join(row) + "\n")
    sys.stdout.flush()
    return 1 if bad else 0


def selftest():
    """Planted jobs through par.py and `rerun`, and every runner reading this rule; 0 when all hold."""
    d = tempfile.mkdtemp(prefix="ideil-retry-rule.")
    bad = []
    try:
        lst = os.path.join(d, "list.txt")
        with open(lst, "w", encoding="utf-8") as f:
            f.write("# planted\nplant marked:slow* reason: the planted check of the job is marked\n"
                    "plant timed reason: the job, which names no check, is marked\n"
                    "plant segv:slow* reason: marked, but its first run is killed by a signal\n"
                    "plant timeout:slow* reason: marked, but its first run times out\n"
                    "plant exit2:slow* reason: marked, but its first run ends with status 2\n"
                    "plant segv reason: the job itself is marked too: still never retried after a crash\n")
        jobs = os.path.join(d, "jobs.tsv")
        once = "if [ -e %s/$N.ran ]; then echo pass; else touch %s/$N.ran; echo 'FAIL: slow step'; exit 1; fi"
        with open(jobs, "w", encoding="utf-8") as f:
            for n in ("unmarked", "marked"):
                f.write("%s\tN=%s; %s\n" % (n, n, once % (d, d)))
            f.write("timed\tN=timed; %s\n" % (once % (d, d)).replace("echo 'FAIL: slow step'; ", ""))
            f.write("always\techo 'FAIL: always'; exit 1\n")
            # a marked check's FAIL line, then a crash, a timeout, a status that is not "checks failed"
            for n, end in (("segv", "kill -SEGV $$"), ("timeout", "exit 124"), ("exit2", "exit 2")):
                f.write("%s\tN=%s; %s\n" % (n, n, (once % (d, d)).replace("exit 1; fi", "%s; fi" % end)))
            f.write("fine\techo fine\n")
        logs = os.path.join(d, "logs")
        subprocess.run([sys.executable, "-I", os.path.join(HERE, "par.py"), "-j", "2", "--no-slot", "*",
                        "--logs", logs, "--title", "plant", jobs],
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=False)
        p = subprocess.run([sys.executable, "-I", os.path.abspath(__file__), "rerun", "--runner", "plant",
                            "--jobs", jobs, "--logs", logs, "--checks", r"^FAIL: (.*)", "--list", lst],
                           capture_output=True, text=True, check=False)
        got = {r[0]: r[1] for r in read_summary(os.path.join(logs, "summary.tsv"))}
        want = {"unmarked": "FLAKY", "marked": "RETRIED", "timed": "RETRIED", "always": "FAIL(1)", "fine": "ok",
                "segv": "FLAKY", "timeout": "FLAKY", "exit2": "FLAKY"}
        for k, v in want.items():
            if got.get(k) != v:
                bad.append("%s: %s, want %s" % (k, got.get(k), v))
        if p.returncode != 1:
            bad.append("rerun exit %d with a FLAKY and a FAIL job, want 1" % p.returncode)
        for k in ("unmarked", "always"):
            if not os.path.exists(os.path.join(logs, k + ".first.log")) or ("first log %s" % os.path.join(
                    logs, k + ".first.log")) not in p.stdout:
                bad.append("%s: the first run's log is not kept and named" % k)
        if "plant: FLAKY: unmarked" not in p.stdout or "plant: RETRIED: marked" not in p.stdout:
            bad.append("the verdict lines are missing: %r" % p.stdout)
        rows = read_list(lst)
        if verdict("plant", True, ["plant"], rows) != "FLAKY" or verdict("plant", True, [], rows) != "FLAKY":
            bad.append("an unnamed or unmarked check is not FLAKY")
        if verdict("other", True, ["marked"], rows) != "FLAKY":
            bad.append("a row of another runner marks a check")
        for st, want_odd in (("FAIL(1)", False), ("FAIL(2)", True), ("FAIL(124)", True), ("FAIL(-11)", True),
                             ("FAIL(139)", True), ("", True)):
            if abnormal_end(st, (1,)) != want_odd:
                bad.append("the first status %r is %s" % (st, "abnormal" if not want_odd else "normal"))
        if "never a time bound" not in p.stdout:
            bad.append("a crashed first run's FLAKY line does not say why: %r" % p.stdout)
        bad += selftest_pty(d, lst)
        bad += selftest_timing_stages(d)
        bad += pty_rows_bound(read_list(LIST))
        # planted rows: a glob over a class, a test with no bound, a test with a bound and a state check
        for row in ("test_stress.StressTest.*", "test_stress.StressTest.test_paste_10k_chars",
                    "test_stress.StressTest.test_monkey_rss_bounded"):
            if not pty_rows_bound([("pty", row, "planted")]):
                bad.append("the planted list row %s is accepted" % row)
        for r in RUNNERS:
            with open(os.path.join(os.path.dirname(HERE), r), encoding="utf-8") as f:
                if "retry_rule" not in f.read():
                    bad.append("%s retries outside scripts/retry_rule.py" % r)
    finally:
        shutil.rmtree(d, ignore_errors=True)
    for b in bad:
        print("retry-rule selftest: FAIL %s" % b)
    print("retry-rule selftest: %s" % ("PASS" if not bad else "FAIL"))
    return 0 if not bad else 1


def pty_rows_bound(rows):
    """The faults of the list's pty rows: each names one test (no glob) that exists in tests/pty and whose body
    asserts through `load_bound` and through no `assert…` or `fail` call of its own (its state checks are other
    tests); returns the faults found."""
    import ast
    bad = []
    for runner, glob, _ in rows:
        if runner != "pty":
            continue
        parts = glob.split(".")
        if len(parts) != 3 or any(c in glob for c in "*?["):
            bad.append("pty row %s: not one test (module.Class.test)" % glob)
            continue
        path = os.path.join(os.path.dirname(HERE), "tests", "pty", parts[0] + ".py")
        try:
            with open(path, encoding="utf-8") as f:
                tree = ast.parse(f.read())
        except (OSError, SyntaxError) as e:
            bad.append("pty row %s: %s" % (glob, e))
            continue
        fn = [n for c in tree.body if isinstance(c, ast.ClassDef) and c.name == parts[1]
              for n in c.body if isinstance(n, ast.FunctionDef) and n.name == parts[2]]
        if not fn:
            bad.append("pty row %s: no such test in %s" % (glob, path))
            continue
        calls = [n.func for n in ast.walk(fn[0]) if isinstance(n, ast.Call)]
        names = [c.id if isinstance(c, ast.Name) else c.attr if isinstance(c, ast.Attribute) else "" for c in calls]
        if "load_bound" not in names:
            bad.append("pty row %s: the test does not assert through load_bound" % glob)
        others = [n for n in names if n.startswith("assert") or n == "fail"]
        if others:
            bad.append("pty row %s: the test also asserts a state (%s): split it" % (glob, ", ".join(others)))
    return bad


# The timing units' clocks (LeanTests/Support/Timing.lean). A test gets a time only as an opaque `Span`, whose value
# only `boundCheck` (and `Measured.report`, `boundCheckAll`) compares; so a bound cannot hide in an ordinary check
# when no function a timing unit reaches reads a clock itself. That is the source rule below; the type system does
# the rest (a comparison of a `Span` does not compile).
LEAN = os.path.join(os.path.dirname(HERE), "LeanTests")
# the support module: the one place that reads a clock
SUPPORT = os.path.join("LeanTests", "Support", "Timing.lean")
# What reads a clock or the time of day: the toolchain's (`IO.monoMsNow`, `IO.monoNanosNow`, the heartbeats,
# `Std.Time`'s `now`s), the runtime's wrappers of its C clock (`Ideil.Rt.IO.sysMonoNs` of `ideil_sys_mono_ns` in
# c/ideil_sys.c, `monoNanos`, `monoMs`), IDEiL's own (`Recovery.nowSeconds`, `Recovery.procStart` of
# `ideil_proc_start_us` in c/ideil_recdir.c, the GUI's event arrival stamps `NativeView.stamps` of
# c/ideil_native_queue.c, the frame trace's `FrameTrace.stamp` / `liveStamp`). The other C clocks of c/ (the
# pacing, the trace and the inject helpers' `clock_gettime_nsec_np`, `CACurrentMediaTime`, `systemUptime`) have
# no Lean wrapper.
CLOCKS = re.compile(r"\b(?:monoMsNow|monoNanosNow|getNumHeartbeats|Timestamp\.now|PlainDateTime\.now|DateTime\.now|"
                    r"ZonedDateTime\.now|PlainDate\.now|PlainTime\.now|nowSeconds|sysMonoNs|monoNanos|monoMs|"
                    r"procStart|NativeView\.stamps|FrameTrace\.stamp|FrameTrace\.liveStamp)\b")
# Clocks that are not a clock call, where a simple exact pattern finds them: a process that prints the time
# (`date`), a file's modification time read as a time (`metadata`'s `modified.sec`), and a loop that counts its
# sleeps on one line (`+ 1`, `.succ` or `Nat.succ` on the line of an `IO.sleep`). This last one is a pattern, not
# a rule: a count of sleeps kept on another line or in another def is not found (docs/design/testing.md, "What
# the clock rule does not see").
_COUNT = r"(?:\+ ?1\b|\.succ\b|\bNat\.succ\b)"
OTHER_CLOCKS = re.compile(r"\.modified\.(?:sec|nsec)\b|\bIO\.sleep\b[^\n]*" + _COUNT + "|" + _COUNT +
                          r"[^\n]*\bIO\.sleep\b")
# the same in the raw source, where a string's contents count: a process that prints the time
DATE_PROCESS = re.compile(r'\bcmd := "(?:/bin/|/usr/bin/)?date"')
# the one form a test may use the random bit of the support module in: bound to a name
RUNTIME_BIT = re.compile(r"\bruntimeBit\b")
RUNTIME_BIT_OK = re.compile(r"^\s*let [\w']+ ← (?:LeanTests\.Support\.)?runtimeBit\b")
# a measured time's text made a string to compare, parse or search (raw source: string contents count)
SPAN_TEXTS = r"(?:msText|usText|nsText|msFloatText|usFloatText|perSecondText)"
_TEXT_USE = r"(?:==|!=|<|>|\.toNat|\.toInt|\.startsWith|\.endsWith|\.splitOn|\.contains|\.length|\.get)"
TEXT_COMPARE = re.compile(r"\btoString\s*\(?\s*[\w.'()← ]*\." + SPAN_TEXTS + r"\b|\." + SPAN_TEXTS +
                          r"\b[^}\n]*\}\"\s*" + _TEXT_USE + r"|\." + SPAN_TEXTS + r"\b\)*\s*" + _TEXT_USE)
# the places in LeanTests that read a clock outside the support module, each with its reason
CLOCK_ALLOW = os.path.join(HERE, "clock-allow.txt")
# what could open an opaque value outside its module: a recursor, a cast
OPENERS = re.compile(r"\b(?:casesOn|recOn|brecOn|binductionOn|noConfusion|unsafeCast|ptrAddrUnsafe|sizeOf)\b|"
                     r"\b[A-Z][\w']*\.rec\b")
# The four opaque types of the support module (a measured time and what is made from it). Their values are an opaque
# constant's carrier, so no derive handler and no instance can see one (LeanTests/OpaqueTimes.lean); as a second
# line, no file outside the support module derives or writes an instance that names one of them.
# (`Cad.Span` is a place in the source of a part, not a time)
MEASURED = re.compile(r"(?<!Core\.Cad\.)\b(?:Span|Stamp|SpanText|Note)\b")
# what a test can use to make one without naming its type: the support module's measuring functions and `note!`
# (`Pass3D.Span` is a run of a mesh, not a time)
MEASURING = re.compile(r"(?<!Pass3D\.)\b(?:Span|Stamp|SpanText|Note|timeOf|timeOfPure|timed|timedPure|cpuNow)\b|\bnote!")
DERIVE_FOR = re.compile(r"^\s*deriving\s+instance\b[^\n]*\bfor\b")
INSTANCE_HEAD = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|scoped|local|noncomputable|partial|unsafe)\s+)*"
                           r"instance\b")
# The one form of a derive the build must refuse on purpose (LeanTests/OpaqueTimes.lean): a single class for a single
# type, the command under `#guard_msgs` that requires the handler's error, so the instance is never made.
REFUSED_DERIVE_GUARD = "#guard_msgs (error, substring := true) in"
REFUSED_DERIVE_DOC = "/-- error: Failed to delta derive -/"
REFUSED_DERIVE = re.compile(r"^deriving instance [\w.]+ for [\w.]+\s*$")
# Code the compiler takes from somewhere else than the Lean it reads: it can reach any value past its type (an
# opaque carrier's too). Refused in LeanTests outside the support module, except in the files of
# scripts/native-allow.txt, which mention no measuring name (`MEASURING`).
NATIVE = re.compile(r"\bunsafe\b|\bimplemented_by\b|\bextern\b")
NATIVE_ALLOW = os.path.join(HERE, "native-allow.txt")
DECL = re.compile(r"^(?:@\[|theorem |lemma |def |private |protected |partial |noncomputable |unsafe |instance |"
                  r"structure |inductive |abbrev |class |namespace |end |section |open |set_option |initialize |"
                  r"macro|syntax|elab|example )")


def lean_strip(text):
    """Lean source with its comments and string literals blanked (a string, a raw one too, is `""` and blanks), so
    that line breaks and columns are kept."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            out.append("".join(c if c == "\n" else " " for c in text[i:j]))
            i = j
        elif text[i] == "r" and re.match(r'r(#*)"', text[i:i + 70]) and not (i > 0 and (text[i - 1].isalnum() or
                                                                                    text[i - 1] in "_.'")):
            # a raw string `r#"…"#`: its contents end only at the quote and the same number of `#`
            hashes = re.match(r'r(#*)"', text[i:]).group(1)
            start = i + 2 + len(hashes)
            j = text.find('"' + hashes, start)
            j = n if j < 0 else j
            out.append('""' + "".join(c if c == "\n" else " " for c in text[i + 2:j + 1 + len(hashes)]))
            i = j + 1 + len(hashes)
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text[i] == '"' and not (i > 0 and text[i - 1] == "'" and text.startswith("\"'", i)):
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append('""' + "".join(c if c == "\n" else " " for c in text[i + 1:j]))
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def lean_defs(top=None):
    """Every top-level `def` of LeanTests (or the folder `top`) as [file, namespace, name, first line, body lines
    (`lean_strip`ped)]."""
    top = top or LEAN
    defs = []
    for root, _, files in os.walk(top):
        for fn in sorted(files):
            if not fn.endswith(".lean"):
                continue
            path = os.path.join(root, fn)
            with open(path, encoding="utf-8") as f:
                lines = lean_strip(f.read()).split("\n")
            ns, cur = [], None
            for i, line in enumerate(lines):
                m = re.match(r"^namespace ([\w.]+)", line)
                if m:
                    ns.append(m.group(1))
                elif re.match(r"^end\b", line) and ns and line.split()[1:] in ([ns[-1]], [ns[-1].split(".")[-1]]):
                    ns.pop()
                d = re.match(r"^(?:(?:private|protected|partial|noncomputable|unsafe) )*def ([\w.'!?]+)", line)
                if d:
                    cur = [os.path.relpath(path, os.path.dirname(top)), ".".join(ns), d.group(1), i + 1, []]
                    defs.append(cur)
                elif cur is not None and DECL.match(line):
                    cur = None
                if cur is not None:
                    cur[4].append(line)
    return defs


def lean_timing_units(top=None):
    """The timing units of the two `units% do` mains (LeanTests/StubUnits.lean with `ck`, LeanTests/Unit.lean with
    `r`): (the main's file, the unit's name as written), each unit whose last name component contains `timing`
    (LeanTests/Support/Units.lean `isTimingUnit`)."""
    units = []
    for main, arg in (("StubUnits.lean", "ck"), ("Unit.lean", "r")):
        path = os.path.join(top or LEAN, main)
        if not os.path.exists(path):
            continue
        with open(path, encoding="utf-8") as f:
            body = lean_strip(f.read()).split("units% do", 1)[1]
        for line in body.split("\n"):
            m = re.match(r"^\s+([A-Za-z][\w.']*)\s(.*)$", line)
            if m and re.search(r"\b%s\b" % arg, m.group(2)) and "timing" in m.group(1).split(".")[-1].lower():
                units.append((os.path.basename(top or LEAN) + "/" + main, m.group(1)))
    return units


# the defs by their last name component, for `lean_resolve` (one index for the list it was made from)
RESOLVE = {}


def lean_resolve(defs, file, ns, name):
    """The defs a name used in `file` under the namespace `ns` can mean: a qualified name by its last components,
    a bare one in the same file (the same namespace first)."""
    if id(defs) not in RESOLVE:
        index = {}
        for d in defs:
            index.setdefault(d[2].split(".")[-1], []).append(d)
        RESOLVE[id(defs)] = index
    parts = [p for p in name.split(".") if p != "LeanTests"]
    short, qual = parts[-1], parts[:-1]
    cands = RESOLVE[id(defs)].get(short, [])
    if qual:
        q = ".".join(qual)
        return [d for d in cands if d[2] == short and (d[1] == q or d[1].endswith("." + q))] or \
            [d for d in cands if d[2] == ".".join(parts) or d[2].endswith("." + ".".join(parts))]
    same = [d for d in cands if d[0] == file and d[2] == short]
    return [d for d in same if d[1] == ns] or same


def lean_reached(defs, top=None):
    """The defs of LeanTests a timing unit reaches through the names it uses (resolved by `lean_resolve`, which
    takes every def a name can mean, so the set is never smaller than the calls), each with the first unit that
    reaches it, and the faults of units with no def."""
    seen, todo, bad = {}, [], []
    for main, unit in lean_timing_units(top):
        found = lean_resolve(defs, main, "", unit)
        if not found:
            bad.append("%s: the timing unit %s has no def in LeanTests" % (main, unit))
        todo += [(d, unit) for d in found]
    while todo:
        d, unit = todo.pop()
        key = (d[0], d[1], d[2])
        if key in seen:
            continue
        seen[key] = unit
        for name in set(re.findall(r"\b[A-Za-z][\w']*(?:\.[A-Za-z][\w']*)*", "\n".join(d[4]))):
            if name not in (d[2], "check", "ck", "r"):
                todo += [(c, unit) for c in lean_resolve(defs, d[0], d[1], name) if c is not d]
    return seen, bad


def quoted_name(line, k):
    """Whether the identifier around column `k` of `line` is a name literal (`` `Foo.rec ``), not a use."""
    j = k
    while j > 0 and (line[j - 1].isalnum() or line[j - 1] in "_.'"):
        j -= 1
    return j > 0 and line[j - 1] == "`"


def read_clock_allow(path=None):
    """The rows of `clock-allow.txt` as {(file, qualified def): reason}: `<file>\t<def>\t<reason>`, the def by its
    fully qualified name (its namespaces and its name, `lean_qualified`), and a fourth column, the record of the
    sources the def refers to, which the clock rule on the built environment holds to the def (`lake exe ideil-reach
    clocks`) and this rule does not read; `#` comments and blank lines skipped; a row without a reason, or one given
    twice, is refused (raises ValueError)."""
    rows = {}
    with open(path or CLOCK_ALLOW, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            line = line.rstrip("\n")
            if not line.strip() or line.startswith("#"):
                continue
            parts = line.split("\t")
            if len(parts) not in (3, 4) or not parts[2].strip():
                raise ValueError("clock-allow.txt:%d: want <file>\\t<def>\\t<reason>\\t<sources>: %r" % (n, line))
            if (parts[0], parts[1]) in rows:
                raise ValueError("clock-allow.txt:%d: a row given twice: %r" % (n, line))
            rows[(parts[0], parts[1])] = parts[2]
    return rows


def seen_files(top=None):
    """The `.lean` files of LeanTests (or the folder `top`), relative to its parent."""
    out = []
    for root, _, files in os.walk(top or LEAN):
        out += [os.path.relpath(os.path.join(root, fn), os.path.dirname(top or LEAN)) for fn in files
                if fn.endswith(".lean")]
    return out


def read_native_allow(path=None):
    """The rows of `native-allow.txt` as {file: reason}: `<file>\t<reason>`, `#` comments and blank lines skipped; a
    row without a reason, or a file given twice, is refused (raises ValueError)."""
    rows = {}
    with open(path or NATIVE_ALLOW, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            line = line.rstrip("\n")
            if not line.strip() or line.startswith("#"):
                continue
            parts = line.split("\t")
            if len(parts) != 2 or not parts[1].strip():
                raise ValueError("native-allow.txt:%d: want <file>\\t<reason>: %r" % (n, line))
            if parts[0] in rows:
                raise ValueError("native-allow.txt:%d: a file given twice: %r" % (n, line))
            rows[parts[0]] = parts[1]
    return rows


def lean_instances_and_native(rel, text, native_allow):
    """The faults of one LeanTests file `rel` (its source `text`) outside the support module: a `deriving instance`
    or an `instance` whose header names one of the opaque types (`MEASURED`), except the guarded refused derive
    (`REFUSED_DERIVE` right after `REFUSED_DERIVE_GUARD` and `REFUSED_DERIVE_DOC`); and `unsafe`, `implemented_by` or
    `extern` (`NATIVE`) in a file that `native_allow` does not name, or a measuring name (`MEASURING`) in one it
    names. Returns the faults as `file:line: …`."""
    bad = []
    lines = lean_strip(text).split("\n")
    rawl = text.split("\n")
    head, start = None, 0
    for n, line in enumerate(lines, 1):
        if NATIVE.search(line) and rel not in native_allow:
            bad.append("%s:%d: unsafe, implemented_by or extern outside the support module (code that can reach an "
                       "opaque value past its type): %s" % (rel, n, NATIVE.search(line).group(0)))
        if rel in native_allow and MEASURING.search(line):
            bad.append("%s:%d: a file of scripts/native-allow.txt names a measured time: %s" %
                       (rel, n, MEASURING.search(line).group(0)))
        if DERIVE_FOR.match(line) and MEASURED.search(line.split(" for ", 1)[1]):
            guarded = (n >= 3 and rawl[n - 2].strip() == REFUSED_DERIVE_GUARD and
                       rawl[n - 3].strip() == REFUSED_DERIVE_DOC and REFUSED_DERIVE.match(rawl[n - 1].strip()))
            if not guarded:
                bad.append("%s:%d: a derived instance of an opaque time type outside the support module" % (rel, n))
        if INSTANCE_HEAD.match(line):
            head, start = "", n
        if head is not None:
            cut = re.split(r":=|\bwhere\b|\|", re.sub(r"\(priority\s*:=[^)]*\)", "", line), maxsplit=1)
            head += " " + cut[0]
            if len(cut) > 1 or (n > start and line[:1] not in (" ", "\t")):
                if MEASURED.search(head):
                    bad.append("%s:%d: an instance that names an opaque time type outside the support module" %
                               (rel, start))
                head = None
    return bad


def lean_qualified(d):
    """The fully qualified name of the def `d` of `lean_defs`: its namespaces and its name, joined by `.`."""
    return d[1] + "." + d[2] if d[1] else d[2]


def lean_clocks_outside_support(top=None, allow=None, native_allow=None):
    """The faults of the clock rule in LeanTests (or the folder `top`), outside the support module (`SUPPORT`):

    * a clock read (`CLOCKS`) or another clock (`OTHER_CLOCKS`) in a def that `allow` (`clock-allow.txt`) does not
      name, and in any def a timing unit reaches, named or not;
    * the support module's random bit used other than bound to a name (`RUNTIME_BIT_OK`);
    * a measured time's text made a string to compare or parse (`TEXT_COMPARE`, on the raw source);
    * a recursor or a cast that could open an opaque value (`OPENERS`);
    * a derived or written instance that names an opaque time type, and `unsafe`, `implemented_by` or `extern`
      outside the files of `native_allow` (`native-allow.txt`), which name no measured time
      (`lean_instances_and_native`);
    * a row of `native_allow` that names no file of LeanTests.

    This is the fast first line over the source text. The clock rule on the built environment (`lake exe ideil-reach
    clocks`, LeanTests/Reach/Clocks.lean) is the one that decides: it sees what no text shows (a clock read inside an
    interpolated string, through a macro, an `elab` or a default argument; a private constant named by its mangled
    name; code elaborated from a string), and it alone says whether a row of `allow` is stale.

    Returns the faults as `file:line: …`."""
    if allow is None:
        allow = read_clock_allow() if top is None else {}
    if native_allow is None:
        native_allow = read_native_allow() if top is None else {}
    defs = lean_defs(top)
    seen, bad = lean_reached(defs, top)
    raw = {}
    for d in defs:
        if d[0] == SUPPORT:
            continue
        if d[0] not in raw:
            with open(os.path.join(os.path.dirname(top or LEAN), d[0]), encoding="utf-8") as f:
                raw[d[0]] = f.read().split("\n")
        unit = seen.get((d[0], d[1], d[2]))
        allowed = (d[0], lean_qualified(d)) in allow
        for i, line in enumerate(d[4]):
            whole = raw[d[0]][d[3] + i - 1] if d[3] + i - 1 < len(raw[d[0]]) else ""
            for m in (list(CLOCKS.finditer(line)) + list(OTHER_CLOCKS.finditer(line)) +
                      list(DATE_PROCESS.finditer(whole))):
                if unit is not None:
                    bad.append("%s:%d: %s (%s): a clock read outside the support module: %s" %
                               (d[0], d[3] + i, unit, d[2], m.group(0)))
                elif not allowed:
                    bad.append("%s:%d: %s: a clock read outside the support module (wait with waitUntil, or a "
                               "row in scripts/clock-allow.txt): %s" % (d[0], d[3] + i, d[2], m.group(0)))
            if RUNTIME_BIT.search(line) and not RUNTIME_BIT_OK.search(line):
                bad.append("%s:%d: %s: the random bit used other than bound to a name" % (d[0], d[3] + i, d[2]))
            for m in OPENERS.finditer(line):
                if quoted_name(line, m.start()):
                    continue
                bad.append("%s:%d: %s: opens a value outside its module: %s" % (d[0], d[3] + i, d[2], m.group(0)))
    for root, _, files in os.walk(top or LEAN):
        for fn in sorted(files):
            path = os.path.join(root, fn)
            rel = os.path.relpath(path, os.path.dirname(top or LEAN))
            if not fn.endswith(".lean") or rel == SUPPORT:
                continue
            with open(path, encoding="utf-8") as f:
                bad += lean_instances_and_native(rel, f.read(), native_allow)
            with open(path, encoding="utf-8") as f:
                # (a term of a `#check_failure` command is a form the build must refuse, on purpose)
                refused = False
                for n, line in enumerate(f, 1):
                    if line[:1] not in (" ", "\t", "\n", ""):
                        refused = line.startswith("#check_failure")
                    if TEXT_COMPARE.search(line) and not refused:
                        bad.append("%s:%d: a measured time's text made a string to compare or parse" % (rel, n))
    # (whether a row of either list is stale is the environment check's to say: it sees every clock, sleep and
    # native constant, the text sees fewer)
    for k in sorted(set(native_allow) - set(seen_files(top))):
        bad.append("scripts/native-allow.txt: %s is no file of LeanTests (a stale row)" % k)
    return sorted(set(bad))


# planted timing units for `lean_clocks_outside_support`: each `bad*` must be found, each `good*` must not. The plants
# that compare a measured `Span` (`if ms > 5`, `Nat.ble ms 5`, `ms - 5 == 0`, a bound through an alias of `check` or
# a function outside LeanTests) do not compile: LeanTests/OpaqueTimes.lean holds them with `#check_failure`.
PLANT_UNITS = """def all (r : IO.Ref Result) (ck : Check) : IO Unit := units% do
  Plant.timing ck
  Plant.goodTiming ck
"""
PLANT = """namespace Plant
def ifThenCheckFalse (check : Check) : IO Unit := do
  let t0 ← IO.monoMsNow
  let t1 ← IO.monoMsNow
  if t1 - t0 > 5 then check "within budget" false ""
def mutAcc (check : Check) : IO Unit := do
  let mut ok := true
  for _ in [0:3] do
    let t0 ← IO.monoMsNow
    let t1 ← IO.monoMsNow
    ok := ok && t1 - t0 ≤ 5
  check "an accumulated verdict" ok ""
def ifMutFalse (check : Check) : IO Unit := do
  let mut ok := true
  let t0 ← IO.monoMsNow
  let t1 ← IO.monoMsNow
  if t1 - t0 > 5 then
    ok := false
  check "a verdict set in a branch" ok ""
def getElapsed (check : Check) : IO Unit := do
  let start ← IO.monoNanosNow
  discard <| pure 3
  let stop ← IO.monoNanosNow
  let el := (stop - start) / 1000000
  check "elapsed in a later name" (el < 5) ""
def countPairUse (r : IO.Ref (Nat × Nat)) : IO Unit := do
  let t0 ← IO.monoMsNow
  let t1 ← IO.monoMsNow
  LeanTests.Support.countPair r "bound by countPair" (t1 - t0 ≤ 5) (fun _ => "x")
def clockThroughHelper : IO Nat := do
  let t0 ← IO.monoNanosNow
  return t0
def opened (s : LeanTests.Support.Span) : Nat := s.casesOn fun n => n
def sized (s : LeanTests.Support.Span) : Nat := sizeOf s
def productClock (check : Check) : IO Unit := do
  let t0 ← Ideil.Rt.IO.monoMs
  let t1 ← Ideil.Rt.IO.monoMs
  check "product clock" (t1 - t0 < 5) ""
def sysNs (check : Check) : IO Unit := do
  let t0 ← Ideil.Rt.IO.sysMonoNs
  check "sys ns" (t0 > 0) ""
def dateProc (check : Check) : IO Unit := do
  let o ← IO.Process.output { cmd := "date", args := #["+%s"] }
  check "date" (o.stdout.trim.toNat! > 0) ""
def mtimeClock (check : Check) : IO Unit := do
  let m ← System.FilePath.metadata "/tmp/x"
  check "mtime" (m.modified.sec > 0) ""
def sleepCount (check : Check) : IO Unit := do
  let flag ← IO.mkRef false
  let n ← IO.mkRef 0
  while !(← flag.get) do IO.sleep 1; n.modify (· + 1)
  check "sleep count" ((← n.get) < 5) ""
def sleepSucc (check : Check) : IO Unit := do
  let n ← IO.mkRef 0
  for _ in [0:9] do n.modify Nat.succ; IO.sleep 1
  check "sleep count by succ" ((← n.get) < 5) ""
def stdTime (check : Check) : IO Unit := do
  let t ← Std.Time.Timestamp.now
  check "std time" (t.toSecondsSinceUnixEpoch > 0) ""
def aliasClock (check : Check) : IO Unit := do
  let clock := IO.monoMsNow
  let t0 ← clock
  check "alias" (t0 > 0) ""
def runtimeBitUse (check : Check) : IO Unit := do
  check "bit" ((← LeanTests.Support.runtimeBit) == 0) ""
def textAsString (check : Check) : IO Unit := do
  let (_, ms, _) ← LeanTests.Support.timedPure fun _ => 3
  check "text" (toString ms.msText == "0") ""
def untimedClock (check : Check) : IO Unit := do
  let t0 ← IO.monoMsNow
  check "an untimed unit's bound" (t0 > 0) ""
def timing (check : Check) : IO Unit := do
  ifThenCheckFalse check
  mutAcc check
  ifMutFalse check
  getElapsed check
  countPairUse (← IO.mkRef (0, 0))
  discard clockThroughHelper
  productClock check
  sysNs check
  dateProc check
  mtimeClock check
  sleepCount check
  sleepSucc check
  stdTime check
  aliasClock check
def goodTiming (check : Check) : IO Unit := do
  let (n, ms, _) ← LeanTests.Support.timedPure fun _ => 3
  LeanTests.Support.boundCheck check "a bound" ms (.ofMs 5)
  check "the state of the same run" (n == 3) ""
  LeanTests.Support.waitUntil (pure true) 100
  LeanTests.Support.waitCheck check "a wait for a state" (pure true) 100
end Plant
"""


def selftest_timing_stages(d):
    """The timing stages of the Lean suites under the real list (a state check failing once in a timing stage is
    FLAKY, a bound failing once RETRIED, both together FLAKY), the timing units of LeanTests reading no clock outside
    the support module, and the planted units of `PLANT` (each `bad…` found, the `good…` unit clean); returns the
    faults."""
    bad = []
    rows = read_list(LIST)
    for checks, want in (
            (["unit-timing:large file: the cursor lands on line 500001"], "FLAKY"),
            (["gui-timing:find large: the match count is 3"], "FLAKY"),
            (["unit-timing"], "FLAKY"),
            (["gui-timing:time bound exceeded: find: each key typed into the bar"], "RETRIED"),
            (["unit-timing:time bound exceeded: lex 10k lines < 200 ms"], "RETRIED"),
            (["gui-timing:time bound exceeded: a bound", "gui-timing:a state of the same run"], "FLAKY")):
        got = verdict("qa", True, checks, rows)
        if got != want:
            bad.append("timing stage: %s gave %s, want %s" % (checks, got, want))
    for f in lean_clocks_outside_support():
        bad.append("timing unit: " + f)
    top = os.path.join(d, "LeanTests")
    os.makedirs(top)
    with open(os.path.join(top, "StubUnits.lean"), "w", encoding="utf-8") as f:
        f.write(PLANT_UNITS)
    with open(os.path.join(top, "Plant.lean"), "w", encoding="utf-8") as f:
        f.write(PLANT)
    with open(os.path.join(top, "Instances.lean"), "w", encoding="utf-8") as f:
        f.write("deriving instance Ord for LeanTests.Support.Span\n"
                "/-- error: x -/\n#guard_msgs (drop all) in\nderiving instance DecidableEq for Span\n"
                "/-- error: Failed to delta derive -/\n#guard_msgs (error, substring := true) in\n"
                "deriving instance Ord, BEq for Note\n"
                "/-- error: Failed to delta derive -/\n#guard_msgs (error, substring := true) in\n"
                "deriving instance Hashable for Stamp\n"
                "instance : Hashable\n    LeanTests.Support.SpanText := ⟨fun _ => 0⟩\n"
                "noncomputable instance (priority := low) : DecidableEq Span := fun _ _ => Classical.propDecidable _\n"
                "instance : Hashable Nat := ⟨fun _ => 0⟩\n"
                "@[extern \"lean_peek\"] opaque peek {α : Type} : α → Nat\n"
                "unsafe def peek2 (x : α) : Nat := unsafeCast x\n"
                "@[implemented_by peek2] opaque peek3 (x : α) : Nat\n")
    with open(os.path.join(top, "Allowed.lean"), "w", encoding="utf-8") as f:
        f.write("unsafe def go : IO Unit := pure ()\ndef show (s : LeanTests.Support.Span) : Unit := ()\n")
    native = {os.path.join("LeanTests", "Allowed.lean"): "a planted row",
              os.path.join("LeanTests", "Gone.lean"): "a stale row"}
    found = lean_clocks_outside_support(top, allow={}, native_allow=native)
    inst = os.path.join("LeanTests", "Instances.lean")
    for what, want in (("a derived Ord of a Span", inst + ":1: a derived instance"),
                       ("a derive under a guard that drops its messages", inst + ":4: a derived instance"),
                       ("a guarded derive of two classes", inst + ":7: a derived instance"),
                       ("an instance over two lines", inst + ":11: an instance that names"),
                       ("a noncomputable instance with a priority", inst + ":13: an instance that names"),
                       ("an extern", inst + ":15: unsafe, implemented_by or extern"),
                       ("an unsafe def", inst + ":16: unsafe, implemented_by or extern"),
                       ("an implemented_by", inst + ":17: unsafe, implemented_by or extern"),
                       ("an allowed file that names a measured time",
                        os.path.join("LeanTests", "Allowed.lean") + ":2: a file of scripts/native-allow.txt"),
                       ("a stale row of native-allow.txt", "Gone.lean is no file of LeanTests")):
        if not any(x.startswith(want) or want in x for x in found):
            bad.append("timing unit plant: %s is not found: %s" % (what, found))
    for clean in (inst + ":10:", inst + ":14:", os.path.join("LeanTests", "Allowed.lean") + ":1:"):
        if any(x.startswith(clean) for x in found):
            bad.append("timing unit plant: a fault found in a clean line %s: %s" % (clean, found))
    for fn in ("ifThenCheckFalse", "mutAcc", "ifMutFalse", "getElapsed", "countPairUse", "clockThroughHelper",
               "productClock", "sysNs", "dateProc", "mtimeClock", "sleepCount", "sleepSucc", "stdTime",
               "aliasClock"):
        if not any("(%s)" % fn in x for x in found):
            bad.append("timing unit plant: no clock read found in %s: %s" % (fn, found))
    for what, want in (("the recursor that opens a Span", "opened: opens a value"),
                       ("sizeOf of a Span", "sized: opens a value"),
                       ("the random bit in a check", "runtimeBitUse: the random bit"),
                       ("a time's text made a string", "a measured time's text made a string"),
                       ("a clock read in a unit no timing unit reaches", "untimedClock: a clock read")):
        if not any(want in x for x in found):
            bad.append("timing unit plant: %s is not found: %s" % (what, found))
    if any("(goodTiming)" in x or "goodTiming:" in x for x in found):
        bad.append("timing unit plant: a fault found in the clean unit: %s" % found)
    # the environment check runs where the text rule runs: in the reach stage of the gate and of qa.sh, its plants
    # first
    root = os.path.dirname(HERE)
    for script in ("scripts/gate.sh", "scripts/qa.sh"):
        with open(os.path.join(root, script), encoding="utf-8") as f:
            text = f.read()
        for want in ("ideil-reach clocks-selftest", "ideil-reach clocks"):
            if want not in text:
                bad.append("%s does not run `%s` (the clock rule on the built environment)" % (script, want))
    return bad


def selftest_pty(d, lst):
    """The pty runner (tests/pty/run_par.py) on a planted suite: tests that fail once then pass: unmarked
    (FLAKY); marked, failed by a time bound (RETRIED); marked, failed by a state check, by a bound and a state
    check in two subtests, by a state check in a subtest and then a bound of the test, or by an exception that
    names a bound (each FLAKY); one that always fails (FAIL); a test file's TMPDIR, its own under the run's folder,
    removed with what a test left there; returns the faults found."""
    bad = []
    suite = os.path.join(d, "pty")
    os.makedirs(suite)
    with open(os.path.join(suite, "test_plant.py"), "w", encoding="utf-8") as f:
        f.write("import os, unittest\n"
                "D = %r\n"
                "def once(name):\n"
                "    p = os.path.join(D, name + '.ran')\n"
                "    if os.path.exists(p):\n"
                "        return True\n"
                "    open(p, 'w').close()\n"
                "    return False\n"
                "BOUND = 'time bound exceeded: '\n"
                "class Plant(unittest.TestCase):\n"
                "    def test_unmarked(self):\n"
                "        self.assertTrue(once('unmarked'))\n"
                "    def test_marked(self):\n"
                "        if not once('marked'):\n"
                "            self.fail(BOUND + 'the planted bound')\n"
                "    def test_marked_state(self):\n"
                "        self.assertTrue(once('marked_state'), 'a state check, not a time bound')\n"
                "    def test_marked_both(self):\n"
                "        if not once('marked_both'):\n"
                "            for k in (1, 2):\n"
                "                with self.subTest(k=k):\n"
                "                    self.fail(BOUND + 'bound' if k == 1 else 'a state check')\n"
                "    def test_marked_state_then_bound(self):\n"
                "        if not once('marked_state_then_bound'):\n"
                "            with self.subTest(case='state'):\n"
                "                self.fail('a state check in a subtest')\n"
                "            self.fail(BOUND + 'then the bound of the test')\n"
                "    def test_marked_error(self):\n"
                "        if not once('marked_error'):\n"
                "            raise RuntimeError(BOUND + 'an exception is never a time bound')\n"
                "    def test_always(self):\n"
                "        self.fail('always')\n"
                "    def test_fine(self):\n"
                "        pass\n"
                "    def test_tmpdir(self):\n"
                "        t = os.environ.get('TMPDIR', '')\n"
                "        open(os.path.join(D, 'tmpdir.txt'), 'w').write(t)\n"
                "        open(os.path.join(t, 'ideil-stderr-1.log'), 'w').close()\n" % suite)
    with open(lst, "a", encoding="utf-8") as f:
        f.write("pty test_plant.Plant.test_marked* reason: the planted tests are marked\n")
    env = dict(os.environ, IDEIL_PTY_START=suite, IDEIL_TIMING_BOUND_LIST=lst, IDEIL_TEST_SLOTS="0")
    p = subprocess.run([sys.executable, os.path.join(os.path.dirname(HERE), "tests", "pty", "run_par.py"), "-j", "2",
                        "--log-dir", os.path.join(d, "pty-logs"), "--durations", os.path.join(d, "none.tsv")],
                       capture_output=True, text=True, env=env, check=False)
    out = p.stdout
    for want in ("test_unmarked (test_plant.Plant.test_unmarked) ... FLAKY", "pty: FLAKY: test_plant.Plant.test_unmarked",
                 "pty: RETRIED: test_plant.Plant.test_marked ", "test_always (test_plant.Plant.test_always) ... FAIL",
                 "pty: FLAKY: test_plant.Plant.test_marked_state ", "pty: FLAKY: test_plant.Plant.test_marked_both ",
                 "pty: FLAKY: test_plant.Plant.test_marked_error ",
                 "pty: FLAKY: test_plant.Plant.test_marked_state_then_bound ",
                 "FAILED (failures=1, flaky=5, retried=1)"):
        if want not in out:
            bad.append("pty runner: no %r in its output:\n%s" % (want, out[-1500:]))
    if p.returncode != 1:
        bad.append("pty runner: exit %d with a FLAKY and a FAIL test, want 1" % p.returncode)
    # a test file's TMPDIR is its own, under the run's folder, and the runner removes it with what a test left there
    try:
        with open(os.path.join(suite, "tmpdir.txt"), encoding="utf-8") as f:
            tmp = f.read()
    except OSError:
        tmp = ""
    if (os.path.basename(tmp) != "test_plant" or not os.path.basename(os.path.dirname(tmp)).startswith("ideil-pty-tmp.")
            or os.path.exists(tmp)):
        bad.append("pty runner: the test file's TMPDIR %r is not its own under the run's folder, or is left" % tmp)
    return bad


def main(argv):
    """Dispatch the subcommands; returns the exit status."""
    if not argv:
        print(__doc__)
        return 2
    cmd, rest = argv[0], argv[1:]
    if cmd == "selftest":
        return selftest()
    if cmd == "verdict" and len(rest) >= 2 and rest[1] in ("ok", "fail"):
        v = verdict(rest[0], rest[1] == "ok", rest[2:], read_list())
        print(v)
        return 0 if v == "RETRIED" else 1
    if cmd == "timing-bound" and len(rest) == 2:
        why = reason_for(rest[0], rest[1], read_list())
        print(why or "not timing-bound")
        return 0 if why else 1
    if cmd == "rerun":
        opts = {"--runner": None, "--jobs": None, "--logs": None, "--checks": "", "--prefix": "", "--list": LIST,
                "--only": "", "--fail-codes": "1"}
        env, keep, i = [], [], 0
        while i < len(rest):
            k = rest[i]
            if k == "--env" and i + 1 < len(rest):
                env.append(rest[i + 1])
            elif k == "--keep" and i + 1 < len(rest):
                keep.append(rest[i + 1])
            elif k in opts and i + 1 < len(rest):
                opts[k] = rest[i + 1]
            else:
                print("retry_rule: unknown argument %s" % k, file=sys.stderr)
                return 2
            i += 2
        if not (opts["--runner"] and opts["--jobs"] and opts["--logs"]):
            print("retry_rule: rerun needs --runner, --jobs and --logs", file=sys.stderr)
            return 2
        only = [g for g in opts["--only"].split(",") if g]
        try:
            codes = tuple(int(c) for c in opts["--fail-codes"].split(",") if c)
        except ValueError:
            print("retry_rule: --fail-codes takes exit codes: %s" % opts["--fail-codes"], file=sys.stderr)
            return 2
        return rerun(opts["--runner"], opts["--jobs"], opts["--logs"], opts["--checks"], env,
                     opts["--prefix"], opts["--list"], only, keep, codes)
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
