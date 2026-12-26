# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Terminal tests of crash safety: fatal signals, stack overflows and runaway evaluations.

A fatal signal must restore the terminal (canonical mode, echo, the main screen) and write a
recovery copy of a dirty buffer into the settings folder's `recover/` (mode 0600, nothing beside the
file); a clean buffer writes none. The terminal's stderr log is kept in the per-user temporary
folder, never in the shared /tmp, and a link planted at its name is not followed; the same for the
GUI's log (`IDEIL_GUI_STDERR=log`). With no settings folder (`IDEIL_HOME=off`, or no `HOME`) the
recovery copies go to the per-user temporary folder (`<TMPDIR>/ideil-cad-recover/`, never the shared
/tmp): written, found again and restored after a kill, removed on save and on a clean quit, and a
link planted at the folder's name is refused. A stack overflow in the embedded engine
aborts the process but leaves the tty restored and the edit kept, and in the supervised engine ends
only the worker. The `#eval` and size guards pick the external engine, and a runaway `#eval` is
stopped by an engine restart (Ctrl-R) or by the supervisor replacing the stuck worker. A solid that
leancad never finishes keeps its worker as long as the file has it, and in the embedded engine the
editor says that nothing stops it there. A solid that takes longer than its command waits is computed
once, whatever is typed around it meanwhile, and its number is there at the next check.

    python3 -m unittest discover -s tests/pty -p test_crash.py -v

Python because the test drives the real `ideil` binary through a pseudo-terminal from outside the
process under test, and Python's pty/pexpect/pyte/unittest stack has no Lean equivalent in this
repository.
"""

import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import termios
import time
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness_py import (App, IDENTITY, ROOT, SCRATCH_HOME, copy_text, pid_exists,  # noqa: E402
                        private_tmpdir, recovery_path, wait_recovery_copy)

FIXTURES = os.path.join(ROOT, "tests", "fixtures")
LEAVE_ALT = b"\x1b[?1049l"
# Leancad never finishes the first solid of this file (lines 6 and 7): its height is the end of a
# count of a million million steps. Its command waits 0.1 s for it.
COUNT = ("import CadView\nopen LeanKernel Solid\ndef count : Nat → Nat → Nat\n"
         "  | 0, a => a\n  | n + 1, a => count n (a + n % 3)\n")
ENDLESS = (COUNT + "set_option cad.timeout 100 in\n"
           "#cad block (vec 0 0 0) (vec 2 3 (Surd.ofRat (count 1000000000000 1 : Rat)))\n"
           "#cad block (vec 0 0 0) (vec 1 1 1)\n")
# The first solid of this file (lines 8 and 9) needs about 16 s of processor time, for its height, and
# its command waits 0.1 s for it. (Lean's kernel, which checks the height after that, does not count:
# for it, `dbgSleep _ f` is `f ()`.) Line 7 takes 3 s of the clock each time that it is checked. Line
# 10 is empty.
SLOW = (COUNT + "def slow (n : Nat) : Nat := dbgSleep (count (120000000 + n) 1 % 2).toUInt32 fun _ => n\n"
        "#eval IO.sleep 3000\nset_option cad.timeout 100 in\n"
        "#cad block (vec 0 0 0) (vec 2 3 (Surd.ofRat (slow 4 : Rat)))\n\n"
        "#cad block (vec 0 0 0) (vec 1 1 1)\n")
# The recovery folder's name in a temporary folder: this app's (ideil-cad-recover), and the
# installed IDEiL's, which no run of this app may make either.
RECOVER = IDENTITY["folder"] + "-recover"
RECOVERS = (RECOVER, "ideil-recover")


class RawLog(App):
    """App that also keeps every byte the child wrote."""

    def __init__(self, *a, **kw):
        """Start the app (arguments as for App) and tee every byte it writes into `self.raw` as well
        as the screen model.
        """
        self.raw = bytearray()
        super().__init__(*a, **kw)
        feed = self.stream.feed

        def tee(data):
            """Stream-feed wrapper: record the bytes in `self.raw`, then pass them to the pyte
            stream.
            """
            self.raw.extend(data)
            feed(data)
        self.stream.feed = tee


class CrashTest(unittest.TestCase):
    def setUp(self):
        """Create the temporary directory and the list of started apps."""
        self.tmp = tempfile.mkdtemp(prefix="ideil-crash-")
        self.apps = []

    def tearDown(self):
        """Close every app and remove the temporary directory."""
        for a in self.apps:
            a.close()
        shutil.rmtree(self.tmp, ignore_errors=True)

    def open(self, path, env, cols=100, rows=24, quiet_crash=False):
        """Start a RawLog app on `path` with `env` plus IDEIL_RECOVERY=on and the settings folder
        `<tmp>/home`, and wait for the title bar; `quiet_crash` as for `App`.
        """
        env = dict({"IDEIL_HOME": os.path.join(self.tmp, "home")}, **env)
        env = dict(env, IDEIL_RECOVERY="on")
        a = RawLog(path, cols, rows, env=env, quiet_crash=quiet_crash)
        self.apps.append(a)
        a.wait_for(r"IDEiL  ")
        return a

    def tty_flags(self, a):
        """The local-mode flags (lflag) of the app's tty, read from its pty."""
        return termios.tcgetattr(a.proc.child_fd)[3]  # lflag

    def assert_restored(self, a):
        """Assert that the tty is back in canonical mode with echo and that the output left the
        alternate screen last.
        """
        lflag = self.tty_flags(a)
        self.assertTrue(lflag & termios.ICANON, "tty left without ICANON")
        self.assertTrue(lflag & termios.ECHO, "tty left without ECHO")
        raw = bytes(a.raw)
        self.assertGreater(raw.rfind(LEAVE_ALT), raw.rfind(b"\x1b[?1049h"), "alternate screen not left")

    def wait_dead(self, a, timeout=30):
        """Wait up to `timeout` seconds for the app process to die; raises AssertionError otherwise.
        """
        deadline = time.time() + timeout
        while a.proc.isalive():
            a.pump()
            if time.time() > deadline:
                raise AssertionError("app did not die")
            time.sleep(0.05)
        a.pump()

    def check_signal(self, sig):
        """Edit a file without saving, send the app `sig`, and check that it dies with the tty
        restored, the recovery copy written in the settings folder (0600, nothing beside the
        file), the file untouched and the unsaved text restored by the next start.
        """
        proj = os.path.join(self.tmp, "proj")
        os.makedirs(proj)
        path = os.path.join(proj, "s.lean")
        with open(path, "w") as f:
            f.write("def a := 1\n")
        a = self.open(path, {"IDEIL_ENGINE": "off"})
        self.assertFalse(self.tty_flags(a) & termios.ECHO)  # raw while running
        a.send_keys("-- unsaved")
        a.wait_for(r"s\.lean\*")
        # the recovery text is handed over one tick after the keys; instead of a 0.3 s sleep
        # (too short on a loaded machine), wait until a later key's effect is on screen: that tick came after
        a.send_keys("<Left>")
        a.wait_for(r"Ln 1, Col 10")
        a.signal(sig)
        self.wait_dead(a)
        self.assert_restored(a)
        copy = recovery_path(path, {"IDEIL_HOME": os.path.join(self.tmp, "home")})
        self.assertEqual(copy_text(copy), "-- unsaveddef a := 1\n")
        self.assertEqual(os.stat(copy).st_mode & 0o777, 0o600)
        self.assertEqual(os.stat(os.path.dirname(copy)).st_mode & 0o777, 0o700)
        self.assertEqual(sorted(os.listdir(proj)), ["s.lean"], "nothing beside the file")
        with open(path) as f:
            self.assertEqual(f.read(), "def a := 1\n")
        # restored by the next start
        b = self.open(path, {"IDEIL_ENGINE": "off"})
        b.wait_for(r"Restored 1 unsaved buffer from recovery copies")
        b.wait_for(r"-- unsaveddef a := 1")

    def test_sigterm_restores_tty_and_recovers(self):
        """SIGTERM restores the tty and writes a recovery copy of the dirty buffer."""
        self.check_signal(signal.SIGTERM)

    def test_sighup_restores_tty_and_recovers(self):
        """SIGHUP restores the tty and writes a recovery copy of the dirty buffer."""
        self.check_signal(signal.SIGHUP)

    def test_clean_buffer_writes_no_recovery(self):
        """A saved (clean) buffer writes no recovery copy when the app is killed with SIGTERM."""
        path = os.path.join(self.tmp, "c.lean")
        with open(path, "w") as f:
            f.write("def a := 1\n")
        a = self.open(path, {"IDEIL_ENGINE": "off"})
        a.send_keys("x<C-s>")
        a.wait_for(r"Saved")
        time.sleep(0.3)
        a.signal(signal.SIGTERM)
        self.wait_dead(a)
        self.assert_restored(a)
        self.assertFalse(os.path.exists(
            recovery_path(path, {"IDEIL_HOME": os.path.join(self.tmp, "home")})))

    def test_embedded_stack_overflow_recovers(self):
        """With the guard off: the overflow still aborts the process (Lean's
        runtime aborts on stack overflow), but the tty is restored and the edit kept."""
        path = os.path.join(self.tmp, "deep.lean")
        shutil.copyfile(os.path.join(FIXTURES, "faults", "deep_recursion.lean"), path)
        # it aborts on purpose: no report from the system's reporter
        a = self.open(path, {"IDEIL_ENGINE": "embedded", "IDEIL_EVAL_GUARD": "off"},
                      quiet_crash=True)
        a.send_keys("-- mine<Enter>")
        a.wait_for(r"deep\.lean\*")
        self.wait_dead(a, timeout=60)
        self.assert_restored(a)
        raw = bytes(a.raw)
        self.assertTrue(b"IDEiL crashed (details" in raw, "no crash notice")
        # The notice names this process's own log
        self.assertIn(b"ideil-stderr-%d.log" % a.pid, raw)
        # Lean's stack dump went to /tmp/ideil-crash.log, not the terminal
        self.assertLess(len(raw), 1000000)
        copy = recovery_path(path, {"IDEIL_HOME": os.path.join(self.tmp, "home")})
        self.assertIn(copy.encode(), raw, "the notice names the recovery copy")
        self.assertTrue((copy_text(copy) or "").startswith("-- mine\n-- Fault fixture"))

    def test_eval_guard_uses_external(self):
        """With IDEIL_EVAL_GUARD=external, a file containing `#eval` switches the embedded engine to
        the external one and says so.
        """
        # `external` is not the default; ask for it
        path = os.path.join(self.tmp, "deep.lean")
        shutil.copyfile(os.path.join(FIXTURES, "faults", "deep_recursion.lean"), path)
        a = self.open(path, {"IDEIL_ENGINE": "embedded", "IDEIL_EVAL_GUARD": "external"})
        a.wait_for(r"File has #eval: using the external engine")
        a.wait_for(r"\| external ")

    def test_eval_guard_default_warns(self):
        """The default guard (`warn`) keeps the embedded engine and says so once."""
        path = os.path.join(self.tmp, "ev.lean")
        with open(path, "w") as f:
            f.write("def x : Nat := 1\n#eval x\n")
        a = self.open(path, {"IDEIL_ENGINE": "embedded", "IDEIL_EVAL_GUARD": None})
        # 100 columns: the message wraps, so match its start
        a.wait_for(r"#eval runs inside the editor; a runaway #eval cannot be stopped by")
        a.wait_for(r"\| embedded ")

    def test_cad_guard_uses_external(self):
        """With IDEIL_EVAL_GUARD=external, a file containing `#cad` (leancad's work, which cannot be
        stopped in the editor's process) switches the embedded engine to the external one and says so,
        also when `#cad` follows `set_option … in` on its line, as `#cad`'s timeout warning suggests.
        """
        path = os.path.join(self.tmp, "part.lean")
        with open(path, "w") as f:
            f.write("import CadView\nopen LeanKernel Solid\n"
                    "set_option cad.timeout 60000 in #cad block (vec 0 0 0) (vec 1 1 1)\n")
        a = self.open(path, {"IDEIL_ENGINE": "embedded", "IDEIL_EVAL_GUARD": "external"})
        a.wait_for(r"File has #cad: using the external engine")
        a.wait_for(r"\| external ")

    def test_cad_glued_guard_uses_external(self):
        """With IDEIL_EVAL_GUARD=external, a file whose `#cad` is glued to the `in` of
        `set_option … in` (Lean runs it as one with a space) switches to the external engine too.
        """
        path = os.path.join(self.tmp, "part.lean")
        with open(path, "w") as f:
            f.write("import CadView\nopen LeanKernel Solid\n"
                    "set_option cad.timeout 60000 in#cad block (vec 0 0 0) (vec 1 1 1)\n")
        a = self.open(path, {"IDEIL_ENGINE": "embedded", "IDEIL_EVAL_GUARD": "external"})
        a.wait_for(r"File has #cad: using the external engine")
        a.wait_for(r"\| external ")

    def test_cad_guard_default_warns(self):
        """The default guard (`warn`) keeps the embedded engine for a file with `#cad` and says
        once that a slow `#cad` cannot be stopped there."""
        path = os.path.join(self.tmp, "part.lean")
        with open(path, "w") as f:
            f.write("import CadView\nopen LeanKernel Solid\n#cad block (vec 0 0 0) (vec 1 1 1)\n")
        a = self.open(path, {"IDEIL_ENGINE": "embedded", "IDEIL_EVAL_GUARD": None})
        a.wait_for(r"#cad runs leancad inside the editor; a slow #cad goes on")
        a.wait_for(r"\| embedded ")

    def test_runaway_eval_stopped_by_restart(self):
        """With the guard, a runaway #eval runs in a lean worker process, and Ctrl-R
        ends it (no spinning thread left behind)."""
        path = os.path.join(self.tmp, "loop.lean")
        with open(os.path.join(FIXTURES, "faults", "infinite_loop.lean")) as f:
            src = f.read().replace("-- #eval loop 0", "#eval loop 0")
        with open(path, "w") as f:
            f.write(src)
        a = self.open(path, {"IDEIL_ENGINE": "embedded", "IDEIL_EVAL_GUARD": "external"})
        a.wait_for(r"\| external ⟳")
        deadline = time.time() + 20
        while len([p for p, c in a.descendants() if c == "lean"]) < 2:
            self.assertLess(time.time(), deadline, "no lean worker started")
            time.sleep(0.2)
        old = [p for p, c in a.descendants() if c == "lean"]
        time.sleep(1)
        a.send_keys("<C-r>")

        deadline = time.time() + 15
        while any(pid_exists(p) for p in old):
            if time.time() > deadline:
                raise AssertionError("old lean processes still running: %r" % [p for p in old if pid_exists(p)])
            time.sleep(0.2)

    def cpu_seconds(self, a):
        """Total CPU time (s) of the app and all its descendants (`ps -o time=`)."""
        total = 0.0
        for p in [a.pid] + [p for p, _ in a.descendants()]:
            r = subprocess.run(["ps", "-o", "time=", "-p", str(p)], capture_output=True,
                               text=True).stdout.strip()
            if not r:
                continue
            parts = r.replace("-", ":").split(":")
            secs = 0.0
            for x in parts:
                secs = secs * 60 + float(x)
            total += secs
        return total

    def workers(self, a):
        """PIDs of the app's `ideil-engine` worker processes."""
        return a.engine_workers()

    def test_supervised_runaway_eval_stopped_by_restart(self):
        """Under the default supervised engine a runaway #eval runs in the worker
        process. The default guard says nothing; deleting the #eval does not stop the loop
        (interpreted code never checks for cancellation), Ctrl-R kills the worker and starts a
        new one, and the CPU goes idle."""
        path = os.path.join(self.tmp, "loop.lean")
        with open(os.path.join(FIXTURES, "faults", "infinite_loop.lean")) as f:
            src = f.read().replace("-- #eval loop 0", "#eval loop 0")
        with open(path, "w") as f:
            f.write(src)
        a = self.open(path, {"IDEIL_ENGINE": None, "IDEIL_EVAL_GUARD": None})
        a.wait_for(r"\| supervised ⟳", timeout=30)
        self.assertNotIn("#eval runs inside the editor", a.text())
        deadline = time.time() + 20
        while not self.workers(a):
            self.assertLess(time.time(), deadline, "no ideil-engine worker")
            time.sleep(0.2)
        old = self.workers(a)
        # the loop spins: the status shows the elaboration at the `#eval` (line 9), and the worker
        # uses 1 s of CPU time (within 20 s: a loaded machine gives it only part of a core)
        a.wait_for(r"\| supervised ⟳ L9\b", timeout=60)
        c0 = self.cpu_seconds(a)
        deadline = time.time() + 20
        while self.cpu_seconds(a) - c0 < 1.0:
            self.assertLess(time.time(), deadline, "the #eval loop is not running")
            time.sleep(0.2)
        # delete the #eval line (the last one): the old worker keeps spinning
        a.send_keys("<C-End><S-Home><Del>")
        a.wait_for(r"loop\.lean\*")
        a.wait_for(r"\| supervised idle", timeout=30)
        a.send_keys("<C-r>")
        a.wait_for(r"Restarting engine")
        deadline = time.time() + 15
        while True:
            new = self.workers(a)
            if new and not set(new) & set(old):
                break
            self.assertLess(time.time(), deadline, "worker not replaced: old %r now %r" % (old, new))
            time.sleep(0.2)
        a.wait_for(r"\| supervised idle", timeout=30)
        time.sleep(1)
        c0 = self.cpu_seconds(a)
        time.sleep(3)
        used = self.cpu_seconds(a) - c0
        sys.stderr.write("\n    [supervised runaway: CPU after Ctrl-R %.2f s in 3 s]\n" % used)
        self.assertLess(used, 1.0, "CPU still busy after Ctrl-R")
        self.assertTrue(a.proc.isalive())

    def test_supervised_deleted_runaway_eval_respawns(self):
        """Deleting a runaway #eval leaves the old elaboration spinning in the
        worker (it cannot be cancelled); the supervisor sees the worker idle but CPU-busy after
        the update and replaces it: `worker restarted (previous elaboration did not stop)`,
        `supervised idle`, the CPU goes idle without Ctrl-R."""
        path = os.path.join(self.tmp, "loop.lean")
        with open(os.path.join(FIXTURES, "faults", "infinite_loop.lean")) as f:
            src = f.read().replace("-- #eval loop 0", "#eval loop 0")
        with open(path, "w") as f:
            f.write(src)
        # The watchdog's rule (Supervised.stuckStep, stuckDecide: 2 s of worker CPU time over two or
        # more polls in a row, each idle with nothing in flight at its start and at its end,
        # IDEIL_WORKER_STUCK_MS after the update; CPU time, so a loop starved by a loaded machine is
        # still found) with a 1 s poll instead of the 3 s default: the default needs 4 polls (12-15 s),
        # which is the test's timeout; the limits below are derived from the interval, with the same
        # margin for all.
        poll_ms, stuck_ms = 1000, 3000
        a = self.open(path, {"IDEIL_ENGINE": None, "IDEIL_EVAL_GUARD": None,
                             "IDEIL_WORKER_RSS_POLL_MS": str(poll_ms), "IDEIL_WORKER_STUCK_MS": str(stuck_ms)})
        a.wait_for(r"\| supervised ⟳", timeout=30)
        deadline = time.time() + 20
        while not self.workers(a):
            self.assertLess(time.time(), deadline, "no ideil-engine worker")
            time.sleep(0.2)
        old = self.workers(a)
        # the runaway must run before it is deleted: the status shows the elaboration at the
        # `#eval` (line 9); on a loaded machine a fixed 2 s was sometimes before the elaborator got there
        a.wait_for(r"\| supervised ⟳ L9\b", timeout=60)
        time.sleep(1)
        a.send_keys("<C-End><S-Home><Del>")
        a.wait_for(r"loop\.lean\*")
        t0 = time.time()
        # detection: the update's elaboration, then max(stuck, 4 polls) + one poll of phase; 8 s
        # margin; plus the CPU-time rule's 2 s of worker CPU at a starved 20 % of a core (10 s): the
        # rule counts CPU time, so on a loaded machine it takes longer but still fires
        limit = max(stuck_ms, 4 * poll_ms) / 1000 + poll_ms / 1000 + 8 + 10
        a.wait_for(r"worker restarted \(previous elaboration did not stop\)", timeout=limit)
        a.wait_for(r"\| supervised idle", timeout=10)
        sys.stderr.write("\n    [stuck worker replaced %.1f s after the delete]\n" % (time.time() - t0))
        self.assertLess(time.time() - t0, limit + 4)
        new = self.workers(a)
        self.assertTrue(new and not set(new) & set(old), "worker not replaced: %r → %r" % (old, new))
        time.sleep(1)
        c0 = self.cpu_seconds(a)
        time.sleep(3)
        self.assertLess(self.cpu_seconds(a) - c0, 1.0, "CPU still busy after the respawn")

    def test_supervised_endless_cad(self):
        """Under the default engine, a solid that leancad never finishes belongs to the file as long
        as the file has it: text typed below is checked by the same worker, and the engine item
        says that leancad computes. The supervisor replaces the worker when the solid is
        deleted."""
        path = os.path.join(self.tmp, "endless.lean")
        with open(path, "w") as f:
            f.write(ENDLESS)
        a = self.open(path, {"IDEIL_ENGINE": None, "IDEIL_WORKER_RSS_POLL_MS": "500",
                             "IDEIL_WORKER_STUCK_MS": "1000"}, cols=160)
        a.wait_for(r"\| supervised idle \[leancad computing\]", timeout=90)
        old = self.workers(a)
        a.send_keys("<C-End>-- typed")
        a.wait_for(r"endless\.lean\*")
        a.wait_for(r"\| supervised idle \[leancad computing\]", timeout=30)
        # the rule of a worker that does not stop needs 2 s of its CPU time in two polls: it has
        # more than twice that, and the worker is still there
        c0 = self.cpu_seconds(a)
        a.wait_until(lambda _: self.cpu_seconds(a) - c0 > 5, "5 s of CPU time", timeout=90)
        self.assertEqual(self.workers(a), old, "the worker was replaced")
        a.wait_for(r"\| supervised idle \[leancad computing\]")
        self.assertNotIn("worker restarted", a.text())
        # its command goes (lines 6 and 7)
        a.send_keys("<C-Home>" + "<Down>" * 5 + "<S-Down><S-Down><Del>")
        # (the numbers of the other solid, on whose line the cursor is, stand over the message)
        a.wait_until(lambda _: self.workers(a) and not set(self.workers(a)) & set(old),
                     "the worker is replaced", timeout=60)
        a.wait_for(r"\| supervised idle \(pid", timeout=60)
        self.assertFalse(set(self.workers(a)) & set(old), "the worker was not replaced")

    def typed_beside_a_slow_solid(self, engine):
        """While leancad computes a solid, text is typed in the empty line below it, directly below
        it, and above it, where a slow command stands. The computation goes on for the command of
        the new text. After its end the engine does some small work. The number is there at the next
        check, and the solid was computed once."""
        path = os.path.join(self.tmp, "slow.lean")
        with open(path, "w") as f:
            f.write(SLOW)
        a = self.open(path, {"IDEIL_ENGINE": engine, "IDEIL_EVAL_GUARD": None,
                             "IDEIL_WORKER_RSS_POLL_MS": "500", "IDEIL_WORKER_STUCK_MS": "1000"},
                      cols=160)
        computing = r"\| %s idle \[leancad computing\]" % (engine or "supervised")
        a.send_keys("<F10>")
        a.wait_for(computing, timeout=90)
        workers = self.workers(a)
        # the first letter is a command of its own, directly below the solid; the comment belongs to
        # the command of the solid
        a.send_keys("<C-Home>" + "<Down>" * 9 + "-- a")
        a.wait_for(r"slow\.lean\*")
        a.wait_for(computing, timeout=60)
        a.send_keys("b<Enter>def typed : Nat := 1")
        a.wait_for(r"def typed : Nat := 1")
        a.wait_for(computing, timeout=60)
        # an edit above: until line 7 is through, no command of the text has asked for the solid
        a.send_keys("<C-Home>" + "<Down>" * 4 + "<End> -- c")
        a.wait_for(r"⟳ L%d\b" % 7, timeout=60)
        a.wait_for(computing, timeout=60)
        # the end of the computation: the number comes by itself. Its command waits a tenth of a
        # second, but the independent measurement of a value that is there has five seconds at least,
        # so the number is exact. Then the small work of the engine at each move of the cursor
        a.wait_for(r"slow\.lean:9:6 info: volume 24, exact, not proved", timeout=180)
        a.wait_for(r"idle(?! \[leancad)", timeout=60)
        for _ in range(12):
            a.send_keys("<Down><Up>")
            time.sleep(0.25)
            self.assertNotIn("worker restarted", a.text())
        self.assertEqual(self.workers(a), workers, "the worker was replaced")
        # the command waits 9.1 s now (line 8), which is less than the solid needs
        c0 = self.cpu_seconds(a)
        a.send_keys("<Down>" * 3 + "<End>" + "<Left>" * 6 + "9")
        a.wait_for(r"set_option cad\.timeout 9100 in")
        a.wait_for(r"slow\.lean:9:6 info: volume 24, exact, not proved", timeout=60)
        a.wait_for(r"idle(?! \[leancad)", timeout=60)
        self.assertLess(self.cpu_seconds(a) - c0, 8, "the solid was computed again")
        self.assertEqual(self.workers(a), workers, "the worker was replaced")

    def number_comes_by_itself(self, engine, save):
        """A solid takes longer than its command waits. The message says that it is still being
        measured, and the number takes its place without a key, also when the text was saved
        meanwhile. The text stays as it was."""
        path = os.path.join(self.tmp, "slow.lean")
        with open(path, "w") as f:
            f.write(SLOW.replace("cad.timeout 100 ", "cad.timeout 9000 "))
        a = self.open(path, {"IDEIL_ENGINE": engine, "IDEIL_EVAL_GUARD": None}, cols=240)
        a.send_keys("<F10>")
        if save:
            a.wait_for(r"⟳ L[89]\b", timeout=90)
            a.send_keys("<C-End>-- typed")
            a.wait_for(r"slow\.lean\*")
            a.send_keys("<C-s>")
        a.wait_for(r"it is still being measured, and its number appears here by itself", timeout=90)
        workers = self.workers(a)
        a.wait_for(r"slow\.lean:9:6 info: volume 24, exact, not proved", timeout=180)
        a.wait_for(r"\| %s idle(?! \[leancad)" % (engine or "supervised"), timeout=60)
        self.assertNotIn("still being measured", a.text())
        self.assertNotIn("slow.lean*", a.text())
        self.assertEqual(self.workers(a), workers, "the worker was replaced")

    def test_supervised_number_comes_by_itself(self):
        """The default engine; the file is only opened."""
        self.number_comes_by_itself(None, False)

    def test_supervised_number_comes_after_a_save(self):
        """The default engine; the file is saved while leancad computes."""
        self.number_comes_by_itself(None, True)

    def test_embedded_number_comes_by_itself(self):
        """The embedded engine; the file is only opened."""
        self.number_comes_by_itself("embedded", False)

    def test_supervised_typed_beside_a_slow_solid(self):
        """The default engine, whose worker stays."""
        self.typed_beside_a_slow_solid(None)

    def test_embedded_typed_beside_a_slow_solid(self):
        """The embedded engine, in the editor's own process."""
        self.typed_beside_a_slow_solid("embedded")

    def test_embedded_endless_cad(self):
        """In the embedded engine leancad computes inside the editor, and nothing stops it: the
        editor says so when the file is opened and at Restart Engine, with the engine that helps.
        It still ends when the user quits."""
        path = os.path.join(self.tmp, "endless.lean")
        with open(path, "w") as f:
            f.write(ENDLESS)
        a = self.open(path, {"IDEIL_ENGINE": "embedded", "IDEIL_EVAL_GUARD": None}, cols=240)
        helps = (r"the supervised engine \(IDEIL_ENGINE=supervised, the default\) runs it in a "
                 r"process of its own, which Ctrl-R ends")
        a.wait_for(r"a slow #cad goes on after its wait and cannot be stopped by Ctrl-R; " + helps)
        a.wait_for(r"\| embedded idle \[leancad computing\]", timeout=90)
        a.send_keys("<C-r>")
        a.wait_for(r"leancad's computation goes on inside the editor and cannot be stopped; " + helps)
        a.wait_for(r"\| embedded ⟳", timeout=30)
        a.wait_for(r"\| embedded idle \[leancad computing\]", timeout=90)
        a.send_keys("<C-q>")
        a.wait_exit(timeout=30)

    def test_supervised_stack_overflow_survives(self):
        """An overflow (or an OOM kill) under the supervised engine ends
        the worker, not the editor: `supervised ✗`, the exit on the message line, no crash
        notice, the edit still in the buffer."""
        path = os.path.join(self.tmp, "deep.lean")
        shutil.copyfile(os.path.join(FIXTURES, "faults", "deep_recursion.lean"), path)
        a = self.open(path, {"IDEIL_ENGINE": None, "IDEIL_EVAL_GUARD": None})
        a.send_keys("-- mine<Enter>")
        a.wait_for(r"deep\.lean\*")
        a.wait_for(r"engine error: worker exited \(exit code 134\): Stack overflow", timeout=60)  # F-2
        # the bridge restarts once by itself; the replayed document overflows again
        a.wait_for(r"\| supervised ✗", timeout=60)
        time.sleep(3)
        self.assertTrue(a.proc.isalive(), "the editor died with the worker")
        self.assertFalse(b"IDEiL crashed" in bytes(a.raw))
        self.assertIn("-- mine", a.text())

    def test_line_guard_uses_external(self):
        """A file longer than IDEIL_EMBEDDED_MAX_LINES switches the embedded engine to the external
        one and says so.
        """
        path = os.path.join(self.tmp, "big.lean")
        with open(path, "w") as f:
            f.write("".join("def d%d : Nat := %d\n" % (i, i) for i in range(60)))
        a = self.open(path, {"IDEIL_ENGINE": "embedded", "IDEIL_EMBEDDED_MAX_LINES": "50"})
        a.wait_for(r"IDEIL_EMBEDDED_MAX_LINES=50: using the external engine")
        a.wait_for(r"\| external ")


GUI_BIN = os.path.join(ROOT, ".lake", "build", "bin", "ideil-gui")


@unittest.skipUnless(sys.platform == "darwin", "the per-user temporary folder is macOS's")
class StderrLogTest(unittest.TestCase):
    """SECURITY S-8: with TMPDIR unset (a launch by launchd or ssh) the stderr logs of the terminal
    UI and of the GUI go to the per-user temporary folder, never to the shared /tmp, with mode
    0600; a symbolic link planted at a log's name, in either folder, is not followed."""

    def setUp(self):
        """A temporary directory, the per-user temporary folder, and the paths to clean up."""
        self.tmp = tempfile.mkdtemp(prefix="ideil-log-")
        self.user_tmp = subprocess.check_output(["getconf", "DARWIN_USER_TEMP_DIR"],
                                                text=True).strip()
        self.cleanup = []
        self.numbered = []
        self.apps = []

    def tearDown(self):
        """Close the apps; remove the planted links, the logs (with the numbered names a log takes
        when a link holds its first name: `<name>-<pid>-<k>.log`) and the temporary directory."""
        for a in self.apps:
            a.close()
        for folder, stem in self.numbered:
            try:
                names = os.listdir(folder)
            except OSError:
                names = []
            for n in names:
                if re.fullmatch(re.escape(stem) + r"-[0-9]+\.log", n):
                    self.cleanup.append(os.path.join(folder, n))
        for p in self.cleanup:
            try:
                os.unlink(p)
            except OSError:
                pass
        shutil.rmtree(self.tmp, ignore_errors=True)

    def wrapper(self, binary, name, plant):
        """A script that execs `binary` with its arguments (keeping its pid), first planting, when
        `plant`, links named `<name>-<pid>.log` in /tmp and in the per-user folder to two targets in
        the temporary directory. Returns the script's path."""
        w = os.path.join(self.tmp, "run-%s.sh" % name)
        lines = ["#!/bin/sh"]
        if plant:
            lines += ['ln -s "%s/target-shared" "/tmp/%s-$$.log"' % (self.tmp, name),
                      'ln -s "%s/target-user" "%s/%s-$$.log"' % (self.tmp, self.user_tmp, name)]
        lines += ['echo $$ > "%s/pid"' % self.tmp, 'exec "%s" "$@"' % binary]
        with open(w, "w") as f:
            f.write("\n".join(lines) + "\n")
        os.chmod(w, 0o755)
        return w

    def logs(self, name, pid):
        """The log's two possible paths: (in /tmp, in the per-user folder); both cleaned up, with
        the numbered names beside each (`tearDown`)."""
        shared = "/tmp/%s-%d.log" % (name, pid)
        user = os.path.join(self.user_tmp, "%s-%d.log" % (name, pid))
        self.cleanup += [shared, user]
        self.numbered += [("/tmp", "%s-%d" % (name, pid)), (self.user_tmp, "%s-%d" % (name, pid))]
        return shared, user

    def tui(self, plant):
        """The terminal UI on a file with TMPDIR unset, started through `wrapper`; the app."""
        path = os.path.join(self.tmp, "a.lean")
        with open(path, "w") as f:
            f.write("def a := 1\n")
        a = App(path, env={"TMPDIR": None, "IDEIL_ENGINE": "off"},
                binary=self.wrapper(os.path.join(ROOT, ".lake", "build", "bin", "ideil"),
                                    "ideil-stderr", plant))
        self.apps.append(a)
        a.wait_for(r"IDEiL  ")
        return a

    def test_tui_log_in_user_folder(self):
        """The terminal UI's log, while the screen is raw: in the per-user folder, 0600; not in
        /tmp."""
        a = self.tui(plant=False)
        shared, user = self.logs("ideil-stderr", a.proc.pid)
        self.assertFalse(os.path.lexists(shared), "a log in the shared /tmp")
        self.assertTrue(os.path.isfile(user), "no log in the per-user folder")
        self.assertEqual(os.stat(user).st_mode & 0o777, 0o600)

    def test_tui_log_link_not_followed(self):
        """Links planted at the terminal UI's log names: neither target is written."""
        a = self.tui(plant=True)
        self.logs("ideil-stderr", a.proc.pid)
        a.send_keys("x")
        a.wait_for(r"a\.lean\*")
        self.assertFalse(os.path.lexists(os.path.join(self.tmp, "target-shared")))
        self.assertFalse(os.path.lexists(os.path.join(self.tmp, "target-user")))

    def gui(self, plant):
        """`ideil-gui --no-such-option` (the usage on stderr, exit 2, no window) with
        IDEIL_GUI_STDERR=log and TMPDIR unset, through `wrapper`; its pid."""
        if not os.path.exists(GUI_BIN):
            self.fail("ideil-gui is not built: lake build ideil-gui")
        env = dict(os.environ, IDEIL_GUI_STDERR="log")
        env.pop("TMPDIR", None)
        r = subprocess.run([self.wrapper(GUI_BIN, "ideil-gui-stderr", plant), "--no-such-option"],
                           env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                           timeout=60)
        self.assertEqual(r.returncode, 2)
        with open(os.path.join(self.tmp, "pid")) as f:
            return int(f.read())

    def test_gui_log_in_user_folder(self):
        """The GUI's log of a launch with IDEIL_GUI_STDERR=log: the usage text, in the per-user
        folder, 0600; not in /tmp."""
        pid = self.gui(plant=False)
        shared, user = self.logs("ideil-gui-stderr", pid)
        self.assertFalse(os.path.lexists(shared), "a log in the shared /tmp")
        self.assertTrue(os.path.isfile(user), "no log in the per-user folder")
        self.assertEqual(os.stat(user).st_mode & 0o777, 0o600)
        with open(user) as f:
            self.assertIn("usage", f.read().lower())

    def test_gui_log_link_not_followed(self):
        """Links planted at the GUI's log names: neither target is created or written."""
        pid = self.gui(plant=True)
        self.logs("ideil-gui-stderr", pid)
        self.assertFalse(os.path.lexists(os.path.join(self.tmp, "target-shared")))
        self.assertFalse(os.path.lexists(os.path.join(self.tmp, "target-user")))


def made_in(root, before, name, pids):
    """What the apps of `pids` made in the shared folder `root`. A recovery folder
    (`RECOVERS`: this app's or IDEiL's) that is new since `before` counts whole, empty or not: no
    test run makes one there, and its lock or temporary files carry no name of an app. Inside the
    entries new since `before` and inside a recovery folder that was there before, each read two
    levels deep, an entry counts when only these apps can give its name: it holds the copy's name `name` (a hash of
    the file's real path; also a temporary file of the copy), or one of the pids as a part
    (`inst-…-<pid>-…`, `ideil-stderr-<pid>.log`). Another run's scratch folders and logs in `root`
    do not count."""
    def ours(n):
        """True if the name `n` is one only the apps of `pids` give."""
        return name in n or any(re.search(r"(?:^|-)%d(?:[-.]|$)" % p, n) for p in pids)
    hits = []
    new = set(os.listdir(root)) - before
    for n in sorted(new | set(RECOVERS)):
        p = os.path.join(root, n)
        if not os.path.lexists(p):
            continue
        if ours(n) or (n in RECOVERS and n in new):
            hits.append(p)
        if os.path.isdir(p) and not os.path.islink(p):
            for d, ds, fs in os.walk(p, onerror=lambda e: None):
                hits += [os.path.join(d, x) for x in ds + fs if ours(x)]
                if d.count(os.sep) - p.count(os.sep) >= 1:
                    ds[:] = []
    return hits


class MadeInTest(unittest.TestCase):
    """`made_in` on a private folder that stands in for /tmp."""

    def setUp(self):
        """The stand-in folder, with one entry from before."""
        self.root = tempfile.mkdtemp(prefix="ideil-madein-")
        os.makedirs(os.path.join(self.root, "older"))
        self.before = set(os.listdir(self.root))

    def tearDown(self):
        """Remove the stand-in folder."""
        shutil.rmtree(self.root, ignore_errors=True)

    def test_another_run_does_not_count(self):
        """Entries of another run made at the same time (its scratch folder, its log, an instance
        folder of another pid in a recovery folder that was there before) are not this app's."""
        os.makedirs(os.path.join(self.root, RECOVER))
        self.before = set(os.listdir(self.root))
        os.makedirs(os.path.join(self.root, "ideil-recover-nohome-x", "proj"))
        open(os.path.join(self.root, "ideil-stderr-999.log"), "w").close()
        os.makedirs(os.path.join(self.root, RECOVER, "inst-999-1-0123abcd"))
        self.assertEqual(made_in(self.root, self.before, "0123456789abcdef-n.lean", [4242]), [])

    def test_product_in_shared_folder_counts(self):
        """The copy and instance folder of this app in the recovery folder, and its log, count,
        also when the recovery folder was there before."""
        rdir = os.path.join(self.root, RECOVER)
        os.makedirs(rdir)
        self.before = set(os.listdir(self.root))
        inst = os.path.join(rdir, "inst-4242-17-deadbeef")
        os.makedirs(inst)
        open(os.path.join(inst, "0123456789abcdef-n.lean"), "w").close()
        open(os.path.join(self.root, "ideil-stderr-4242.log"), "w").close()
        made = made_in(self.root, self.before, "0123456789abcdef-n.lean", [4242])
        self.assertEqual([p[len(self.root):] for p in made],
                         ["/" + RECOVER + "/inst-4242-17-deadbeef",
                          "/" + RECOVER + "/inst-4242-17-deadbeef/0123456789abcdef-n.lean",
                          "/ideil-stderr-4242.log"])

    def test_new_recovery_folder_counts_empty(self):
        """A recovery folder new in the shared folder counts, also empty or with only the id
        file's lock in it."""
        rdir = os.path.join(self.root, RECOVER)
        os.makedirs(rdir)
        made = made_in(self.root, self.before, "0123456789abcdef-n.lean", [4242])
        self.assertEqual([p[len(self.root):] for p in made], ["/" + RECOVER])
        os.makedirs(os.path.join(rdir, "host"))
        open(os.path.join(rdir, "host", ".id.lock"), "w").close()
        made = made_in(self.root, self.before, "0123456789abcdef-n.lean", [4242])
        self.assertEqual([p[len(self.root):] for p in made], ["/" + RECOVER])

    def test_temporary_copy_counts(self):
        """A temporary file of the copy in a recovery folder that was there before counts."""
        inst = os.path.join(self.root, RECOVER, "inst-77-1-0123abcd")
        os.makedirs(inst)
        self.before = set(os.listdir(self.root))
        open(os.path.join(inst, ".0123456789abcdef-n.lean.tmp"), "w").close()
        made = made_in(self.root, self.before, "0123456789abcdef-n.lean", [4242])
        self.assertEqual([p[len(self.root):] for p in made],
                         ["/" + RECOVER + "/inst-77-1-0123abcd/.0123456789abcdef-n.lean.tmp"])


class NoSettingsRecoveryTest(unittest.TestCase):
    """Recovery copies with no settings folder: in the per-user temporary folder."""

    def setUp(self):
        """A project folder with one file and a private temporary folder (`T`, mode 0700)."""
        self.tmp = tempfile.mkdtemp(prefix="ideil-recover-nohome-")
        self.proj = os.path.join(self.tmp, "proj")
        os.makedirs(self.proj)
        self.path = os.path.join(self.proj, "n.lean")
        with open(self.path, "w") as f:
            f.write("def a := 1\n")
        self.tdir = os.path.join(self.tmp, "T")
        os.makedirs(self.tdir, mode=0o700)
        self.apps, self.extra = [], []
        self.tmp_before = set(os.listdir("/tmp"))

    def tearDown(self):
        """Close every app; remove the scratch folder and any copy a test left elsewhere."""
        for a in self.apps:
            a.close()
        for p in self.extra:
            if os.path.isdir(p) and not os.path.islink(p):
                shutil.rmtree(p, ignore_errors=True)
            elif os.path.lexists(p):
                os.remove(p)
        shutil.rmtree(self.tmp, ignore_errors=True)

    def open(self, env, cols=100, rows=24):
        """Start the app on the file with `env` plus IDEIL_RECOVERY=on and no engine."""
        a = App(self.path, cols, rows, env=dict(env, IDEIL_RECOVERY="on", IDEIL_ENGINE="off"))
        self.apps.append(a)
        a.wait_start(r"IDEiL  ")
        return a

    def edit_until_copied(self, env):
        """Edit the file without saving and wait until its copy is written in the instance's
        folder (`wait_recovery_copy`, which fails after 10 seconds); the copy's path."""
        self.assertIsNotNone(recovery_path(self.path, env))
        a = self.open(env)
        a.send_keys("-- unsaved")
        a.wait_for(r"n\.lean\*")
        return a, wait_recovery_copy(self.path, env, 10)

    def assert_nowhere_else(self, copy):
        """Nothing beside the file, nothing in the scratch home, nothing new in /tmp itself."""
        self.assertEqual(sorted(os.listdir(self.proj)), ["n.lean"], "nothing beside the file")
        name = os.path.basename(copy)
        found = [os.path.join(d, f) for d, _, fs in os.walk(SCRATCH_HOME) for f in fs if f == name]
        self.assertEqual(found, [], "nothing in the home directory")
        made = made_in("/tmp", self.tmp_before, name, [a.pid for a in self.apps])
        self.assertEqual(made, [], "nothing in /tmp")

    def check_case(self, env):
        """Edit, wait for the copy, SIGKILL; the copy is in `<TMPDIR>/ideil-cad-recover/` (0700 /
        0600) and nowhere else; the next start brings the text back, saying the copy was in the
        temporary folder; a save removes the copy."""
        a, copy = self.edit_until_copied(env)
        self.assertEqual(os.path.dirname(os.path.dirname(copy)),
                         os.path.join(os.path.realpath(self.tdir), RECOVER))
        self.assertTrue(os.path.basename(os.path.dirname(copy)).startswith("inst-"), copy)
        a.signal(signal.SIGKILL)
        a.wait_until(lambda x: not x.proc.isalive(), "the app ended", 10)
        self.assertEqual(copy_text(copy), "-- unsaveddef a := 1\n")
        self.assertEqual(os.stat(copy).st_mode & 0o777, 0o600)
        self.assertEqual(os.stat(os.path.dirname(copy)).st_mode & 0o777, 0o700)
        self.assert_nowhere_else(copy)
        with open(self.path) as f:
            self.assertEqual(f.read(), "def a := 1\n")
        b = self.open(env, cols=320)
        b.wait_for(r"Restored 1 unsaved buffer from recovery copies")
        b.wait_for(re.escape("(the copy was in the temporary folder)"))
        b.wait_for(r"-- unsaveddef a := 1")
        b.send_keys("<C-s>")
        b.wait_for(r"Saved")
        b.wait_until(lambda x: not os.path.exists(copy), "the copy removed on save", 5)
        with open(self.path) as f:
            self.assertEqual(f.read(), "-- unsaveddef a := 1\n")
        self.assert_nowhere_else(copy)

    def test_ideil_home_off(self):
        """IDEIL_HOME=off: the copy in the per-user temporary folder, offered and restored."""
        self.check_case({"IDEIL_HOME": "off", "TMPDIR": self.tdir})

    def test_no_home(self):
        """HOME unset: the copy in the per-user temporary folder, offered and restored."""
        self.check_case({"HOME": None, "IDEIL_HOME": None, "TMPDIR": self.tdir})

    def test_quit_keeps_copy(self):
        """A quit with the edit unsaved keeps its copy in the temporary folder (no prompt), and the
        next start restores it."""
        env = {"IDEIL_HOME": "off", "TMPDIR": self.tdir}
        a, copy = self.edit_until_copied(env)
        a.send_keys("<C-q>")
        a.wait_until(lambda x: not x.proc.isalive(), "the app ended", 10)
        self.assertTrue(os.path.exists(copy), "the copy kept on quit")
        b = self.open(env, cols=320)
        b.wait_for(r"-- unsaveddef a := 1")

    def test_shared_tmp_not_used(self):
        """TMPDIR=/tmp (shared, other users may write it): the copy goes to the per-user folder
        the system names instead, never into /tmp."""
        env = {"IDEIL_HOME": "off", "TMPDIR": "/tmp"}
        user = subprocess.run(["getconf", "DARWIN_USER_TEMP_DIR"], capture_output=True,
                              text=True).stdout.strip()
        self.assertTrue(user, "the system names a per-user temporary folder")
        self.assertEqual(os.path.dirname(recovery_path(self.path, env)),
                         os.path.join(os.path.realpath(user), RECOVER))
        a, copy = self.edit_until_copied(env)
        self.extra.append(os.path.dirname(copy))
        self.assertEqual(os.path.dirname(os.path.dirname(copy)),
                         os.path.join(os.path.realpath(user), RECOVER))
        # the stderr log too: in the per-user folder, not /tmp (removed here: the kill leaves it)
        self.extra.append(os.path.join(os.path.realpath(user), "ideil-stderr-%d.log" % a.pid))
        a.signal(signal.SIGKILL)
        a.wait_until(lambda x: not x.proc.isalive(), "the app ended", 10)
        self.assertEqual(os.stat(copy).st_mode & 0o777, 0o600)
        self.assertFalse(os.path.lexists("/tmp/ideil-stderr-%d.log" % a.pid))
        self.assertTrue(os.path.lexists(self.extra[-1]), "the log is in the per-user folder")
        for r in RECOVERS:
            self.assertFalse(os.path.lexists(os.path.join("/tmp", r)))
            self.assertFalse(os.path.lexists(os.path.join("/private/tmp", r)))
        self.assert_nowhere_else(copy)

    def test_harness_gives_own_tmpdir(self):
        """A launch without a settings folder and without a TMPDIR of the test's gets this run's
        private temporary folder (tests/pty/harness_py.py `private_tmpdir`), so no run sees
        another's copies."""
        own = os.path.realpath(private_tmpdir()) + "/"
        place = lambda: recovery_path(self.path, {"IDEIL_HOME": "off"})  # noqa: E731
        self.assertTrue(place().startswith(own), place())
        a = self.open({"IDEIL_HOME": "off"})
        a.send_keys("-- unsaved")
        a.wait_until(lambda x: os.path.exists(place()), "the copy in the run's folder", 10)
        copy = place()
        self.assertTrue(copy.startswith(own), copy)
        a.signal(signal.SIGKILL)
        a.wait_until(lambda x: not x.proc.isalive(), "the app ended", 10)
        shutil.rmtree(os.path.dirname(copy))

    def test_planted_link_refused(self):
        """A link planted at `<TMPDIR>/ideil-cad-recover`: no copy is written through it and no copy
        is offered from its target."""
        env = {"IDEIL_HOME": "off", "TMPDIR": self.tdir}
        target = os.path.join(self.tmp, "elsewhere")
        os.makedirs(target, mode=0o700)
        os.symlink(target, os.path.join(self.tdir, RECOVER))
        copy = os.path.join(target, os.path.basename(recovery_path(self.path, env)))
        a = self.open(env)
        a.send_keys("-- unsaved")
        a.wait_for(r"n\.lean\*")
        time.sleep(3.5)  # the copy is due one second after the edit (at most three after the first)
        self.assertEqual(os.listdir(target), [], "nothing written through the link")
        a.signal(signal.SIGKILL)
        a.wait_until(lambda x: not x.proc.isalive(), "the app ended", 10)
        self.assertTrue(os.path.islink(os.path.join(self.tdir, RECOVER)))
        self.assertEqual(sorted(os.listdir(self.proj)), ["n.lean"])
        with open(copy, "w") as f:  # a copy in the link's target is not offered either
            f.write("planted\n")
        b = self.open(env)
        b.wait_for(r"n\.lean")
        time.sleep(0.5)
        self.assertNotIn("Recovery copy", "\n".join(b.screen.display))


if __name__ == "__main__":
    unittest.main()
