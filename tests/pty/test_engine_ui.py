# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Terminal tests of the engine integration (diagnostics, goals, restart), run once per engine.

    python3 -m unittest discover -s tests/pty -v
    IDEIL_TEST_ENGINES=external python3 -m unittest tests/pty/test_engine_ui.py -v

`IDEIL_TEST_ENGINES` (comma-separated, default `embedded,supervised,external`) picks the engines.
Each test copies its fixture into a temporary directory, so nothing in the repository is edited.

Python because the tests drive the real `ideil` binary through a pseudo-terminal from outside the
process under test, and Python's pty/pexpect/pyte/unittest stack has no Lean equivalent in this
repository.
"""

import os
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import harness_py  # noqa: E402
from harness_py import App, ENGINE_WORKERS, ROOT  # noqa: E402

FIXTURES = os.path.join(ROOT, "tests", "fixtures")
TEST_TIMEOUT = 60
MARK_COL = 5  # the diagnostic marker column (after the 5-column gutter)
TEXT_COL = 6
COLS, ROWS = 100, 24
MSG_ROW, STATUS_ROW = ROWS - 2, ROWS - 1


def msg_area(a):
    """The message rows: a long message wraps upwards from MSG_ROW onto up to 3 rows."""
    return "\n".join(a.row(r) for r in range(MSG_ROW - 2, MSG_ROW + 1))
ENGINES = [e.strip() for e in os.environ.get("IDEIL_TEST_ENGINES", "embedded,supervised,external").split(",")
           if e.strip()]


class _Timeout(Exception):
    pass


def _alarm(_sig, _frame):
    """SIGALRM handler: abort a test that has run longer than TEST_TIMEOUT seconds."""
    raise _Timeout("test exceeded %d s" % TEST_TIMEOUT)


def child_pids(pid):
    """Direct children of `pid` (uses harness_py's helper when it has one)."""
    helper = getattr(harness_py, "child_pids", None) or getattr(harness_py, "pgrep_children", None)
    if helper:
        return list(helper(pid))
    out = subprocess.run(["pgrep", "-P", str(pid)], capture_output=True, text=True).stdout
    return [int(x) for x in out.split()]


def log(msg):
    """Write `msg` to stderr as an indented bracketed timing note."""
    sys.stderr.write("    [%s]\n" % msg)


class _EngineUI:
    ENGINE = None

    def setUp(self):
        """Create the temporary directory and arm a TEST_TIMEOUT-second alarm for the test."""
        self.tmp = tempfile.mkdtemp(prefix="ideil-eng-")
        self.apps = []
        signal.signal(signal.SIGALRM, _alarm)
        signal.alarm(TEST_TIMEOUT)

    def tearDown(self):
        """Disarm the alarm, dump each app's screen (named after engine and test), close the apps
        and remove the temporary directory.
        """
        signal.alarm(0)
        for a in self.apps:
            a.dump("%s-%s" % (self.ENGINE, self.id().split(".")[-1]))
            a.close()
        shutil.rmtree(self.tmp, ignore_errors=True)

    # -- helpers ----------------------------------------------------------
    def fixture(self, name):
        """Copy the fixture `name` into the temporary directory and return the copy's path."""
        dst = os.path.join(self.tmp, name)
        shutil.copy(os.path.join(FIXTURES, name), dst)
        return dst

    def app(self, path, cols=COLS, rows=ROWS, env=None):
        """Start the app on `path` with this class's engine, no debounce and the eval guard off, and
        wait for the title bar. `env` is added to its environment.
        """
        a = App(path, cols, rows, env={"IDEIL_ENGINE": self.ENGINE, "IDEIL_DEBOUNCE_MS": "0",
                                       "IDEIL_EVAL_GUARD": "off", **(env or {})})
        self.apps.append(a)
        a.wait_start(r"IDEiL  ")
        return a

    def idle(self, a, timeout=20):
        """Wait until the status bar shows this engine idle (`<engine> idle`), up to `timeout` seconds.
        """
        a.wait_until(lambda x: (self.ENGINE + " idle") in x.row(STATUS_ROW), "engine idle", timeout)

    def marker(self, a, line):
        """The diagnostic marker character in the gutter at screen row `line` (0-based)."""
        return a.cell(line, MARK_COL).data

    def wait_marker(self, a, line, ch, timeout=20):
        """Wait until the diagnostic marker at screen row `line` (0-based) is `ch`, up to `timeout`
        seconds.
        """
        a.wait_until(lambda x: self.marker(x, line) == ch, "marker %r on line %d" % (ch, line + 1),
                     timeout)

    # -- tests ------------------------------------------------------------
    def test_type_error_then_fix(self):
        """A type error shows its marker, red text and message; fixing the text clears them while
        the other error stays.
        """
        a = self.app(self.fixture("type_error.lean"))
        t0 = time.time()
        self.wait_marker(a, 0, "E")
        self.idle(a)
        log("%s: open to first diagnostic %.2f s" % (self.ENGINE, time.time() - t0))
        # the string literal `"not a number"` (cols 15..29) is red, `def` is not
        self.assertEqual(a.cell(0, TEXT_COL + 16).fg, "red")
        self.assertNotEqual(a.cell(0, TEXT_COL).fg, "red")
        self.assertIn("Type mismatch", msg_area(a))
        self.assertEqual(self.marker(a, 1), " ")
        self.assertEqual(self.marker(a, 2), "E")
        # fix it: replace `"not a number"` (14 chars) with 42
        a.send_keys("<End>" + "<BS>" * 14 + "42")
        t0 = time.time()
        a.wait_until(lambda x: x.row(0)[TEXT_COL:].rstrip() == "def x : Nat := 42", "edit")
        self.wait_marker(a, 0, " ")
        log("%s: keystroke to cleared diagnostic %.2f s" % (self.ENGINE, time.time() - t0))
        self.idle(a)
        self.assertNotIn("Type mismatch   \"not", a.row(MSG_ROW))
        # empty apart from the dim "F1 commands" hint, shown when the bar has no room
        self.assertEqual(a.row(MSG_ROW).replace("F1 commands", "").strip(), "")
        self.assertNotEqual(a.cell(0, TEXT_COL + 16).fg, "red")
        self.assertEqual(self.marker(a, 2), "E")  # the other error stays

    def test_goals_pane(self):
        """The infoview shows two goals after `constructor`, `Goals accomplished` or `No goals`
        after the last tactic, and `No goals at cursor` on a blank line.
        """
        a = self.app(self.fixture("ok.lean"))
        self.idle(a)
        a.send_keys("<F9>")
        a.wait_for(r"│ Infoview")
        # after `constructor` (end of line 2): two goals
        a.send_keys("<Down><End>")
        a.wait_for(r"Ln 2, Col 14")
        t = a.wait_for(r"│     ⊢ q")
        self.assertIn("Tactic state", t)
        self.assertRegex(t, r"│     ⊢ p")
        self.assertIn("hq : q", t)
        # after `exact hq` (end of line 4): proof done
        a.send_keys("<Down><Down><End>")
        a.wait_for(r"Ln 4, Col 13")
        a.wait_for(r"│   (Goals accomplished ✓|No goals)")  # external has no `accomplished`
        self.assertNotIn("⊢ p", a.text())
        # nothing at the cursor: the blank line 7 (line 5 still says `Goals accomplished ✓`)
        a.send_keys("<Down><Down><Down><Home>")
        a.wait_for(r"Ln 7, Col 1 ")
        a.wait_for(r"No goals at cursor")

    def test_unsolved_goals_typed(self):
        """Typing an incomplete proof shows `unsolved goals` on the `by` token; completing the proof
        clears it.
        """
        path = os.path.join(self.tmp, "u.lean")
        a = self.app(path)
        first = "theorem u (p q : Prop) (hp : p) (hq : q) : p ∧ q := by"
        # Enter auto-indents (2 after `by`, then the line's indent), so no typed spaces
        a.send_keys(first + "<Enter>constructor<Enter>· exact hp")
        a.wait_for(r"Ln 3, Col 13")
        self.wait_marker(a, 0, "E")
        self.idle(a)
        a.wait_until(lambda x: "unsolved goals" in msg_area(x), "unsolved goals message")
        by = first.index("by")
        self.assertEqual(a.cell(0, TEXT_COL + by).fg, "red")
        self.assertNotEqual(a.cell(0, TEXT_COL + by - 3).fg, "red")
        a.send_keys("<C-Home>")
        a.wait_for(r"Ln 1, Col 1 ")
        self.assertIn("error: unsolved goals", msg_area(a))
        # finishing the proof clears it
        a.send_keys("<C-End><Enter>· exact hq")
        a.wait_for(r"Ln 4, Col 13")
        self.wait_marker(a, 0, " ")
        self.idle(a)

    def test_line_shift_keeps_marker(self):
        """Inserting lines above an error moves its marker down with the line at once and it stays
        after the engine catches up.
        """
        a = self.app(self.fixture("type_error.lean"))
        self.wait_marker(a, 2, "E")
        self.idle(a)
        # two new lines at the top: the stale marker moves with its line at once
        a.send_keys("<Enter><Enter>")
        a.wait_for(r"Ln 3, Col 1 ")
        self.assertEqual(self.marker(a, 4), "E")
        self.assertEqual(self.marker(a, 2), "E")
        self.idle(a)
        self.assertEqual(self.marker(a, 4), "E")
        self.assertEqual(self.marker(a, 0), " ")

    def test_responsive_while_busy(self):
        """Cursor moves render within a second while the engine is still busy on a slow file, and
        the late diagnostic arrives.
        """
        a = self.app(self.fixture("slow.lean"))
        a.wait_until(lambda x: (self.ENGINE + " ⟳") in x.row(STATUS_ROW), "engine busy")
        worst = 0.0
        for key, line in [("<Down>", 2), ("<Down>", 3), ("<Down>", 4), ("<Up>", 3), ("<Up>", 2)]:
            t0 = time.time()
            a.send_keys(key)
            a.wait_for(r"Ln %d, Col 1 " % line, timeout=2)
            worst = max(worst, time.time() - t0)
            self.assertIn(self.ENGINE + " ⟳", a.row(STATUS_ROW), "engine finished too early")
        log("%s: worst cursor-move render while busy %.3f s" % (self.ENGINE, worst))
        self.assertLess(worst, 1.0)
        self.wait_marker(a, 4, "I", timeout=40)
        self.idle(a)

    def test_ctrl_r_restart(self):
        """Ctrl-R restarts the engine and the diagnostics come back."""
        a = self.app(self.fixture("type_error.lean"))
        self.wait_marker(a, 0, "E")
        self.idle(a)
        a.send_keys("<C-r>")
        a.wait_for(r"Restarting engine")
        self.idle(a)
        self.wait_marker(a, 0, "E")

    def test_restart_during_the_import(self):
        """Ctrl-R several times while the imports of the file still load: in the end the file has its
        own messages, and none at its first line. (Each press makes a new engine. The embedded one
        lives in the editor's process, where the import of the engine before it goes on.)
        """
        path = os.path.join(self.tmp, "restarted.lean")
        with open(path, "w") as f:
            f.write('import Lean\n#eval 6 * 7\ndef bad : Nat := "text"\n')
        a = self.app(path, env={"IDEIL_EMBEDDED_MAX_IMPORTS": "0"})
        for wait in (0.1, 0.2, 0.3):
            a.send_keys("<C-r>")
            time.sleep(wait)
        self.wait_marker(a, 2, "E", timeout=40)
        self.idle(a, timeout=40)
        self.assertEqual([self.marker(a, i) for i in range(3)], [" ", "I", "E"], a.text())

    def test_save_marks_check_pending(self):
        """Saving starts the project check (pending, running or done), or reports it as n/a for the
        external engine.
        """
        a = self.app(self.fixture("ok.lean"), cols=120)
        self.idle(a)
        a.send_keys("<C-s>")
        # The embedded engine runs con-leche
        # (pending/running flash by within a poll), the external one has no check
        if self.ENGINE == "external":
            a.wait_for(r"check: n/a \(external\)")
        else:
            a.wait_for(r"check: (pending|running|con-leche ✓)")


class EmbeddedEngineUI(_EngineUI, unittest.TestCase):
    ENGINE = "embedded"


class SupervisedEngineUI(_EngineUI, unittest.TestCase):
    """The embedded engine in an `ideil-engine --serve` worker (the default)."""
    ENGINE = "supervised"

    def test_kill_worker_recovers(self):
        """Killing the engine worker (`ideil-engine-rt`, or `ideil-engine`) shows an engine error, then a new worker replaces it
        and the diagnostics return.
        """
        a = self.app(self.fixture("type_error.lean"))
        self.wait_marker(a, 0, "E")
        self.idle(a)
        kids = a.kill_child("|".join(ENGINE_WORKERS))
        self.assertTrue(kids, "no ideil-engine worker: %r" % a.descendants())
        t0 = time.time()
        a.wait_for(r"supervised ✗", timeout=10)
        a.wait_for(r"engine error: worker exited")
        self.idle(a, timeout=30)
        self.wait_marker(a, 0, "E")
        log("supervised: kill to recovered diagnostics %.2f s" % (time.time() - t0))
        new = a.engine_workers()
        self.assertTrue(new and not set(new) & set(kids))
        a.wait_until(lambda x: "engine error" not in msg_area(x) and "Type mismatch" in msg_area(x),
                     "engine error cleared after the restart", timeout=10)


class ExternalEngineUI(_EngineUI, unittest.TestCase):
    ENGINE = "external"

    def test_kill_server_recovers(self):
        """Killing the `lean --server` child shows an engine error, then the app restarts it and the
        diagnostics return with the stale error cleared.
        """
        a = self.app(self.fixture("type_error.lean"))
        self.wait_marker(a, 0, "E")
        self.idle(a)
        kids = child_pids(a.proc.pid)
        self.assertTrue(kids, "no lean child process")
        os.kill(kids[0], signal.SIGKILL)
        t0 = time.time()
        a.wait_for(r"external ✗", timeout=10)
        a.wait_for(r"engine error: lean --server exited")
        # automatic restart after 1 s; diagnostics come back
        self.idle(a, timeout=30)
        self.wait_marker(a, 0, "E")
        log("external: kill to recovered diagnostics %.2f s" % (time.time() - t0))
        new = child_pids(a.proc.pid)
        self.assertTrue(new and kids[0] not in new)
        # The stale engine error clears and the diagnostic shows again
        a.wait_until(lambda x: "engine error" not in msg_area(x) and "Type mismatch" in msg_area(x),
                     "engine error cleared after the restart", timeout=10)
        self.assertNotIn("Ctrl-R restarts", msg_area(a))


for _cls, _name in [(EmbeddedEngineUI, "embedded"), (SupervisedEngineUI, "supervised"),
                    (ExternalEngineUI, "external")]:
    if _name not in ENGINES:
        del globals()[_cls.__name__]
del _cls, _name

if __name__ == "__main__":
    unittest.main()
