# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Terminal test of the scratchpad panel with the embedded and supervised engines.

On a copy of tests/fixtures/ok.lean, `Lean: Scratchpad` from the palette shows the panel's
Scratchpad tab; `#eval 2+2` answers `✓ 4`, `#check Nat.add_comm` its signature, `#eval double 21`
uses the file's own `double` (42) and an unknown identifier gives a `✗` row. Up recalls the last
command, Ctrl-L clears, Esc gives the keys back to the editor, and the history lands in the file
named by IDEIL_SCRATCH_HISTORY (newest last) and is read again by a second instance. These rows run
on the supervised engine. With the embedded engine (in the app's process) a runaway `#eval` is
refused at once and the app does not grow, `#check` and `#reduce` still answer and Ctrl-R restarts
the engine. With `IDEIL_ENGINE=off` the run is refused with a message.

    python3 -m unittest discover -s tests/pty -p test_scratchpad.py -v

Python because the engine's timing needs waits that the scenario step language lacks, and the test
drives the real binary through a pseudo-terminal from outside it (pexpect, pyte).
"""

import os
import shutil
import sys
import tempfile
import time
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness_py import App, ROOT  # noqa: E402

FIXTURES = os.path.join(ROOT, "tests", "fixtures")
COLS, ROWS = 120, 36
STATUS_ROW = ROWS - 1


class B6ScratchTest(unittest.TestCase):
    def setUp(self):
        """Copy ok.lean into a temporary directory and choose the scratchpad history file path."""
        self.tmp = tempfile.mkdtemp(prefix="ideil-scratchpad-")
        self.apps = []
        self.path = os.path.join(self.tmp, "ok.lean")
        shutil.copy(os.path.join(FIXTURES, "ok.lean"), self.path)
        self.hist = os.path.join(self.tmp, "scratch")

    def tearDown(self):
        """Dump each started app's screen (named after the test) and close it, then remove the
        temporary directory.
        """
        for a in self.apps:
            a.dump("b6-%s" % self.id().split(".")[-1])
            a.close()
        shutil.rmtree(self.tmp, ignore_errors=True)

    def open(self, env=None, engine="embedded"):
        """Start the app on the copy of ok.lean with the given engine mode and extra environment,
        and wait for the editor.
        """
        e = {"IDEIL_ENGINE": engine, "IDEIL_SCRATCH_HISTORY": self.hist}
        if env:
            e.update(env)
        a = App(self.path, COLS, ROWS, env=e)
        self.apps.append(a)
        a.wait_start(r"Ln 1, Col 1")
        return a

    def idle(self, a, timeout=30, engine="embedded"):
        """Wait until the status bar shows the engine `engine` idle (`<engine> idle`), up to `timeout`
        seconds.
        """
        a.wait_until(lambda x: (engine + " idle") in x.row(STATUS_ROW), "engine idle", timeout)

    def palette(self, a, title):
        """Run the command-palette entry `title`: open the palette (F1), type the title, wait for it
        to show and press Enter on `a`.
        """
        a.send_keys("<F1>")
        a.wait_for(r"IDEiL commands")
        a.send_keys(title)
        a.wait_for(title.replace("(", r"\(").replace(")", r"\)").replace("…", "."))
        time.sleep(0.15)
        a.send_keys("<Enter>")

    def test_eval_check_history_clear_esc(self):
        """Scratchpad: `#eval`, `#check`, a failing command, history recall with Up, Ctrl-L, the
        history file, Esc back to the buffer and history reuse by a second instance.
        """
        # `#eval` runs on the supervised engine (the embedded one refuses it)
        a = self.open(engine="supervised")
        self.idle(a, engine="supervised")
        self.palette(a, "Lean: Scratchpad")
        a.wait_for(r"\[Scratchpad\]")
        a.wait_for(r"\[Run\]  \[Clear\]  \[History\]")
        a.wait_for(r"λ> ")
        # 1. #eval 2+2 → ✓ 4 (the file's context: `double` from ok.lean too)
        t0 = time.time()
        a.send_keys("#eval 2+2<Enter>")
        a.wait_for(r"› #eval 2\+2")
        a.wait_for(r"✓ 4", timeout=30)
        sys.stderr.write("    [scratch #eval 2+2: %.2f s]\n" % (time.time() - t0))
        self.assertNotIn("#eval 2+2", a.row(0))  # the buffer is untouched
        a.send_keys("#check Nat.add_comm<Enter>")
        a.wait_for(r"✓ Nat.add_comm \(n m : Nat\) : n \+ m = m \+ n", timeout=30)
        a.send_keys("#eval double 21<Enter>")
        a.wait_for(r"✓ 42", timeout=30)
        a.send_keys("#eval nosuch<Enter>")
        a.wait_for(r"✗ Unknown identifier", timeout=30)
        # 2. Up recalls the last command; Ctrl-L clears the rows, not the input
        a.send_keys("<Up>")
        a.wait_for(r"λ> #eval nosuch")
        a.send_keys("<C-l>")
        a.wait_for_not(r"✓ 42")
        self.assertIn("λ> #eval nosuch", a.text())
        a.send_keys("<Up><Up>")
        a.wait_for(r"λ> #check Nat.add_comm")
        # 3. the history file: newest last, no duplicates
        a.wait_until(lambda x: os.path.exists(self.hist) and open(self.hist).read().strip().endswith("#eval nosuch"), "history file")
        lines = open(self.hist).read().splitlines()
        self.assertEqual(lines, ["#eval 2+2", "#check Nat.add_comm", "#eval double 21", "#eval nosuch"])
        # 4. Esc leaves the panel: typing edits the buffer again (and the tab stays)
        a.send_keys("<Esc>")
        time.sleep(0.2)
        a.send_keys("x")
        a.wait_for(r"xtheorem t")
        self.assertIn("[Scratchpad]", a.text())
        a.send_keys("<C-z>")
        # 5. a second instance reads the history: Lean: Scratchpad, Up shows the newest entry
        # (the input still holds the recalled command and copies are off: the quit names it, and
        # its Quit, Tab then Enter, loses it)
        a.send_keys("<C-q>")
        a.wait_for(r"The Scratchpad's input has no recovery copy \(recovery copies are off\)")
        a.send_keys("<Tab><Enter>")
        a.wait_exit(10)
        b = self.open(engine="supervised")
        self.idle(b, engine="supervised")
        self.palette(b, "Lean: Scratchpad")
        b.wait_for(r"λ> ")
        time.sleep(0.5)  # the history file is read by a job on the first open (one tick later)
        b.send_keys("<Up>")
        b.wait_for(r"λ> #eval nosuch")
        b.send_keys("<Esc>")

    def test_runaway_eval_refused_embedded_then_restart(self):
        """The embedded engine runs in the app's process, where a runaway `#eval`
        cannot be stopped (V: 1.7 -> 17 GB in 3 s): the scratchpad refuses `#eval` at once, the
        app's RSS stays put, `#check` and `#reduce` still answer, Ctrl-R still restarts."""
        a = self.open()
        self.idle(a)
        self.palette(a, "Lean: Scratchpad")
        a.wait_for(r"λ> ")
        rss0 = a.proc_rss()
        a.send_keys("#eval (List.range 100000000000).length<Enter>")
        a.wait_for(r"✗ commands and tactics that run code do not run in the embedded engine \(use the "
                   r"default supervised", timeout=10)
        time.sleep(2)
        rss1 = a.proc_rss()
        sys.stderr.write("    [embedded #eval refused: RSS %s -> %s kB]\n" % (rss0, rss1))
        self.assertLess(rss1, rss0 + 200 * 1024, "the app grew after the refused #eval")
        self.assertNotIn("evaluating…", a.text())
        a.send_keys("#check Nat.add_comm<Enter>")
        a.wait_for(r"✓ Nat.add_comm \(n m : Nat\) : n \+ m = m \+ n", timeout=30)
        # Ctrl-R passes through the scratchpad: the engine restarts and answers again
        a.send_keys("<C-r>")
        self.idle(a, timeout=60)
        a.send_keys("#reduce 2+2<Enter>")
        a.wait_for(r"✓ 4", timeout=30)

    def test_cad_refused_embedded(self):
        """`#cad` runs leancad in a task that goes on after its wait and that Ctrl-R cannot stop:
        the embedded engine's scratchpad refuses it at once, also after `set_option … in`."""
        a = self.open()
        self.idle(a)
        self.palette(a, "Lean: Scratchpad")
        a.wait_for(r"λ> ")
        a.send_keys("set_option cad.timeout 60000 in #cad block (vec 0 0 0) (vec 1 1 1)<Enter>")
        a.wait_for(r"✗ commands and tactics that run code do not run in the embedded engine \(use the "
                   r"default supervised", timeout=10)
        self.assertNotIn("evaluating…", a.text())

    def test_cad_glued_refused_embedded(self):
        """`#cad` glued to the `in` of `set_option … in` runs as one with a space does: the embedded
        engine's scratchpad refuses it at once all the same."""
        a = self.open()
        self.idle(a)
        self.palette(a, "Lean: Scratchpad")
        a.wait_for(r"λ> ")
        a.send_keys("set_option cad.timeout 60000 in#cad block (vec 0 0 0) (vec 1 1 1)<Enter>")
        a.wait_for(r"✗ commands and tactics that run code do not run in the embedded engine \(use the "
                   r"default supervised", timeout=10)
        self.assertNotIn("evaluating…", a.text())

    def test_engine_off_is_refused(self):
        """With the engine off, a scratchpad command is refused with a message and no history file
        is written.
        """
        a = self.open(env={"IDEIL_ENGINE": "off"})
        self.palette(a, "Lean: Scratchpad")
        a.wait_for(r"λ> ")
        a.send_keys("#eval 1<Enter>")
        a.wait_for(r"The engine is off: the scratchpad needs the embedded or supervised engine")
        self.assertFalse(os.path.exists(self.hist))


if __name__ == "__main__":
    unittest.main()
