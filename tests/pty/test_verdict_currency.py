# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""A tab's check mark is current: end to end in the terminal UI.

With the status bar hidden each Lean tab shows its file's check state after its name. A positive mark
must be a statement of a running engine about the text the tab holds and the build products it imported:

* **A changed import.** `B.lean` imports `A.lean` and is shown as re-checked (`✓✓`). `A.lean` is changed
  on disk so that B's theorem is false, and rebuilt with the toolchain's own `lake`, outside the editor.
  The tab must stop saying checked and then show B's errors, without any action in the editor.
* **Settings IDEiL does not read in full.** A lakefile over the 1 MiB IDEiL reads of one settings file:
  the status bar says why the check is not confirmed and the tab shows the neutral dot, never the
  double tick, also after the lakefile is rewritten with its size and time kept.
* **A worker that dies.** A file whose `#eval` ends the worker's process (with a child that keeps the
  worker's output open for a while, so the exit is reported late), followed by a theorem that is never
  reached. The tab must never show a positive mark, and the automatic restart must stop after one try
  with the stopped mark.
* **The same with a process on the default streams.** The document's code starts a process with the
  default streams that outlives the watch. It holds none of the worker's pipes, so the tab shows the
  stopped mark while that process still runs.
* **A worker that stops again.** A file that ends the worker on every start: after the one automatic
  restart the message line says "stopped again after its one automatic restart", the engine item and
  the tab say stopped, no worker is started again until Restart Engine.
* **An unsaved forgery.** A theorem of `False` whose proof was put into the environment with the kernel
  switched off is pasted into a clean, re-checked file: unsaved, the tab shows the weaker mark (a dash `–`,
  elaborated only), never `✓✓`; saved, the independent check rejects it (`K✗`) and no line of the file
  keeps a tick in the gutter.
* **The re-check switched off** (`IDEIL_CHECKER=off`): the same forgery, opened from disk, never gets
  more than the weaker mark.

* **A file changed on disk by another program.** A re-checked file (`✓✓`) is rewritten from outside
  the editor: while its tab is hidden the mark must leave the double tick for `Δ` (changed since its
  last check) without the tab being shown; while it is shown the new text is checked; with unsaved
  edits the tab keeps them and never shows the double tick. The same for a file deleted, a file
  replaced by a rename over it, and a `git checkout` that changes several open files at once.

* **The re-check covers what the file imports**: a theorem proved from a constant an imported module
  forged with Lean's kernel switched off for it. The export holds the file's declarations with
  everything they use, so con-leche checks the forged constant and rejects it: the tab shows `K✗`, and
  no tick anywhere.

* **A quit while the re-check runs.** Its checker holds a private folder in the temporary folder: after
  the quit none is left.

* **A re-check in flight after a restart.** The import is rebuilt with the file still true and the
  re-check's answer held: while the re-check of the new run runs, neither the tab nor the theorem's line
  shows a tick; with the answer both do.

* **A re-check's answer against an Undo.** A saved forgery (`K✗`) is edited into a text the checker
  accepts and saved, so the re-check is of that saved text (on a fresh run of it); Undo brings the
  forgery back and it is saved again while that re-check runs. The checker is the real one with its
  answer held back by the test, so the answer about the accepted text arrives before the Undo, as the
  text after the Undo is handed to the engine, or after the forgery's save: in no order does the
  forgery show `✓✓`, and its own re-check rejects it.

* **A file or folder renamed in the Explorer.** Two re-checked tabs; the file of the hidden one, or the
  folder that holds it, is renamed in the Explorer, which stops the worker of the old name. The hidden
  tab must leave the double tick at once (`?`, not confirmed any more) and stay without it when its
  import is rebuilt into a state that breaks it; shown again it is checked afresh.

* **Stop Trusting.** Two re-checked tabs of a trusted project; Workspace: Manage Trust, Stop Trusting.
  Every worker ends, and both tabs, the hidden one too, show the restricted mark `⊘`; none keeps a tick.

* **A worker the engine replaced by itself.** A runaway Scratchpad evaluation takes the worker over its
  memory limit and the engine starts another: from the notice on, the tab and the theorem's line show no
  tick until the new worker has checked the file and the second checker has accepted it again.

Each test starts the real `ideil` under the pty harness with the supervised engine. Python because the
tests drive the app from outside as a black box through a pseudo-terminal (harness_py.py), and one of
them runs the toolchain's `lake` beside it; Lean has no pty test stack here.
"""

import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness_py import App  # noqa: E402

TOOLCHAIN = "leanprover/lean4:v4.36.0\n"

FORGED = ("open Lean Elab Command in\nset_option debug.skipKernelTC true in\nrun_cmd liftCoreM do\n"
          "  addDecl <| .thmDecl { name := `sneaky, levelParams := [], type := mkConst ``False, "
          "value := mkConst ``True.intro }\ntheorem false_holds : False := sneaky\n")

# The real checker with its answer held back: it runs at once, then, while the file `hold` exists,
# leaves the file `waiting` and waits for a line on the FIFO `go` before it prints and exits.
HELD_CHECKER = """#!/bin/sh
out=$("%(real)s" "$@" 2>&1)
code=$?
if [ -e "%(ctl)s/hold" ]; then
  : > "%(ctl)s/waiting"
  read _ < "%(ctl)s/go"
fi
printf '%%s\\n' "$out"
exit $code
"""

HIDE_BAR = "<F1>View: Toggle Status Bar Visibility<Enter>"
NEXT_TAB = "<F1>Next Tab<Enter>"


# the mark of a tab that is not in front and had no errors or warnings when it last was
SEEN = "·"


def tab_mark(app, name):
    """The text after tab `name` on the tab row, up to the next tab (its check mark, if any)."""
    app.pump()
    m = re.search(re.escape(name) + r"\*?((?: \S+)?)  ", app.row(0) + "  ")
    return m.group(1).strip() if m else None


def watch_marks(app, name, secs):
    """Every mark tab `name` shows during `secs` seconds, in order, without repeats."""
    seen, end = [], time.time() + secs
    while time.time() < end:
        mark = tab_mark(app, name)
        if mark is not None and (not seen or seen[-1] != mark):
            seen.append(mark)
        time.sleep(0.02)
    return seen


class Sighting:
    """Watches the screen of `app` from its start on a thread of its own: `seen` is true once any
    screen showed `regex`. The message line shows only the latest message, so a later message (a
    reload, a notice) can replace one before the test reads the screen; a test that asks whether a
    message was shown reads this instead of the screen at one moment."""

    def __init__(self, app, regex):
        """Starts watching `app` for `regex`."""
        self.pat = re.compile(regex)
        self.seen = False
        self._stop = threading.Event()
        self._thread = threading.Thread(target=self._watch, args=(app,), daemon=True)
        self._thread.start()

    def _watch(self, app):
        """Reads the screen every 10 ms until `stop`, or until `regex` was seen."""
        while not self._stop.is_set() and not self.seen:
            try:
                if self.pat.search(app.text()):
                    self.seen = True
            except Exception:
                return
            time.sleep(0.01)

    def stop(self):
        """Stops watching and returns `seen`."""
        self._stop.set()
        self._thread.join(timeout=2)
        return self.seen


class VerdictCurrencyTest(unittest.TestCase):
    """The marks of a Lean tab against what a running engine said of its text and its imports."""

    def setUp(self):
        """A scratch folder; no app yet."""
        self.tmp = os.path.realpath(tempfile.mkdtemp(prefix="ideil-verdict-"))
        self.proj = os.path.join(self.tmp, "proj")
        os.makedirs(self.proj)
        self.app = None
        self.ctl = None
        self.helpers = None

    def tearDown(self):
        """Let a held checker go, close the app and remove the folder."""
        if self.ctl is not None:
            # no further hold, and a checker that waits on the FIFO (or is about to) gets its line,
            # so none is left behind when the app is closed
            try:
                os.remove(os.path.join(self.ctl, "hold"))
            except OSError:
                pass
            for _ in range(6):
                try:
                    fd = os.open(os.path.join(self.ctl, "go"), os.O_WRONLY | os.O_NONBLOCK)
                    os.write(fd, b"go\n")
                    os.close(fd)
                except OSError:
                    pass
                time.sleep(0.05)
        if self.app is not None:
            self.app.close()
        for pid in self.helpers_alive():
            os.kill(pid, signal.SIGTERM)
        shutil.rmtree(self.tmp, ignore_errors=True)

    def helpers_alive(self):
        """The ids in the file `helpers` whose process is still the `sleep` that a document started."""
        if self.helpers is None or not os.path.exists(self.helpers):
            return []
        with open(self.helpers) as f:
            pids = [int(x) for x in f.read().split()]
        return [p for p in pids if subprocess.run(
            ["ps", "-o", "command=", "-p", str(p)], capture_output=True, text=True).stdout.strip()
            == "/bin/sleep 120"]

    def write(self, rel, text):
        """`text` into `rel` of the project."""
        path = os.path.join(self.proj, rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w") as f:
            f.write(text)
        return path

    def open(self, files, **kw):
        """The app on `files` with the supervised engine, the status bar hidden once it is idle."""
        env = {"IDEIL_ENGINE": "supervised"}
        env.update(kw.pop("env", {}))
        self.app = App(files, cols=140, rows=30, env=env, **kw)
        return self.app

    def test_changed_import(self):
        """An import rebuilt outside the editor: the tab stops saying checked, then shows the errors."""
        lake = os.path.join(os.environ["IDEIL_SUITE_TOOLCHAIN_DIR"], "bin", "lake")
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml",
                   'name = "p"\ndefaultTargets = ["P"]\n[[lean_lib]]\nname = "P"\nroots = ["P.A", "P.B"]\n')
        self.write("P/A.lean", "def n : Nat := 1\n")
        b = self.write("P/B.lean", "import P.A\ntheorem t : n = 1 := rfl\n")
        r = subprocess.run([lake, "build"], cwd=self.proj, capture_output=True, text=True, timeout=300)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        # (B beside a file that nothing changes, not beside A: a tab of A would be reloaded from
        # disk, and its message could replace the reason on the message line)
        other = self.write("C.lean", "theorem c : 1 = 1 := rfl\n")
        app = self.open([b, other])
        app.wait_for("supervised idle", timeout=120)
        app.wait_for("check: con-leche ✓", timeout=60)
        app.send_keys(HIDE_BAR)
        app.wait_for(r"B\.lean ✓✓ ", timeout=20)
        # the import changes on disk and is rebuilt: `t : n = 1` is now false (lake fails on B)
        why = Sighting(app, "P.A was rebuilt")
        self.write("P/A.lean", "def n : Nat := 2\n")
        r = subprocess.run([lake, "build"], cwd=self.proj, capture_output=True, text=True, timeout=300)
        self.assertNotEqual(r.returncode, 0, "the rebuilt import should break B")
        app.wait_for(r"B\.lean ⊗\d", timeout=30)
        self.assertTrue(why.stop(), "the message line never said why the file is checked again")
        self.assertNotRegex(app.row(0), r"B\.lean ✓")
        # no tick is left on the theorem's line
        self.assertNotRegex(app.text(), r"✓+ +2  theorem t")

    def test_settings_not_read_in_full_give_no_double_tick(self):
        """A lakefile larger than IDEiL reads of one settings file (1 MiB; padded with comments)
        sets `autoImplicit`, which the file needs. IDEiL cannot compare its text, so a rewrite that
        keeps its size and time would go unseen: the status bar says why the check is not
        confirmed, its check item shows no tick, and with the bar hidden the tab shows the neutral
        dot, never the double tick. The lakefile is then rewritten to turn the option off with its
        size and modification time kept: still no double tick on the tab or beside the theorem."""
        lake = os.path.join(os.environ["IDEIL_SUITE_TOOLCHAIN_DIR"], "bin", "lake")
        self.write("lean-toolchain", TOOLCHAIN)
        pad = ("#" + "x" * 99 + "\n") * 11000

        def lakefile(value):
            """The padded lakefile with `autoImplicit` set to `value` (both values of one length)."""
            return ('name = "p"\ndefaultTargets = ["Main"]\n[[lean_lib]]\nname = "Main"\n'
                    'leanOptions = { autoImplicit = %s }\n' % value) + pad
        path = self.write("lakefile.toml", lakefile("true "))
        self.assertGreater(os.path.getsize(path), 1024 * 1024)
        main = self.write("Main.lean", "theorem probeAuto : x = x := rfl\n")
        other = self.write("Other.lean", "theorem other : 1 = 1 := rfl\n")
        r = subprocess.run([lake, "build"], cwd=self.proj, capture_output=True, text=True, timeout=300)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        app = self.open([main, other])
        app.wait_for(r"supervised idle \[not confirmed: lakefile\.toml", timeout=120)
        app.wait_for(r"check: (con-leche|-)", timeout=60)
        time.sleep(3.0)
        app.pump()
        bar = [line for line in app.text().splitlines() if "check:" in line]
        self.assertTrue(bar and "✓" not in bar[-1], "the check item shows a tick: %r" % bar)
        app.send_keys(HIDE_BAR)
        app.wait_for(r"Main\.lean %s " % re.escape(SEEN), timeout=20)
        for mark in watch_marks(app, "Main.lean", 3.0):
            self.assertEqual(mark, SEEN, "the tab of a file whose settings are not all read")
        st = os.stat(path)
        self.write("lakefile.toml", lakefile("false"))
        os.utime(path, ns=(st.st_atime_ns, st.st_mtime_ns))
        self.assertEqual((os.stat(path).st_size, os.stat(path).st_mtime_ns),
                         (st.st_size, st.st_mtime_ns))
        end = time.time() + 8
        while time.time() < end:
            app.pump()
            self.assertNotRegex(app.row(0), r"Main\.lean ✓", "a tick under settings not read in full")
            self.assertNotRegex(app.text(), r"✓+ +1  theorem probeAuto",
                                "the theorem shows a tick under settings not read in full")
            time.sleep(0.05)

    def test_hidden_error_while_the_recheck_is_in_flight(self):
        """Leave the error tab before its verdict and after it. A hidden pending result loses
        confirmation. On return a new check can judge the independent declaration."""
        self.write("lean-toolchain", TOOLCHAIN)
        bad = self.write("Bad.lean", "theorem bad : True := trivial\n"
                         "theorem bad : 1 = 1 := rfl\ntheorem good : True := trivial\n")
        other = self.write("Other.md", "Notes\n")
        tc, ctl = self.held_checker()
        hooked = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))),
                              ".lake", "build", "bin", "ideil-engine-hooks")
        if not os.access(hooked, os.X_OK):
            self.fail("no ideil-engine-hooks (lake build ideil-engine-hooks)")
        open(os.path.join(ctl, "hold"), "w").close()
        app = self.open([bad, other], env={"IDEIL_TOOLCHAIN": tc, "IDEIL_WORKER_EXE": hooked,
                                          "IDEIL_STATUS_BAR": "off"})
        self.held(ctl, 60)
        app.wait_for(r"Bad\.lean ⊗1")
        self.assertNotIn("✓✓", app.text())
        app.send_keys(NEXT_TAB)
        app.wait_for("Notes")
        app.wait_for(r"Bad\.lean \?")
        self.release(ctl)
        app.send_keys(NEXT_TAB)
        self.held(ctl, 60)
        app.wait_for(r"Bad\.lean ⊗1")
        self.assertNotIn("✓✓", app.text())
        os.remove(os.path.join(ctl, "hold"))
        self.release(ctl)
        app.wait_for(r"✓✓\s*3\s+theorem good", timeout=60)
        self.assertEqual(tab_mark(app, "Bad.lean"), "⊗1")
        app.send_keys(NEXT_TAB)
        app.wait_for("Notes")
        self.assertEqual(tab_mark(app, "Bad.lean"), "⊗1")

    def test_quit_while_the_recheck_runs_leaves_no_folder(self):
        """A quit during the re-check, in the engine's worker and in the built-in engine: the export and
        the copy of the checker go with the app. The first re-check of a later process removes the
        folder that a killed one left."""
        self.write("lean-toolchain", TOOLCHAIN)
        good = self.write("Good.lean", "theorem good : True := trivial\n")
        tc, ctl = self.held_checker()
        hooked = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))),
                              ".lake", "build", "bin", "ideil-engine-hooks")
        if not os.access(hooked, os.X_OK):
            self.fail("no ideil-engine-hooks (lake build ideil-engine-hooks)")
        gone = subprocess.Popen(["/usr/bin/true"])
        gone.wait()
        for engine in ("supervised", "embedded"):
            with self.subTest(engine=engine):
                tmp = os.path.join(self.tmp, "tmp-" + engine)
                os.makedirs(os.path.join(tmp, "ideil-check-%d-1-0" % gone.pid))
                open(os.path.join(ctl, "hold"), "w").close()
                app = self.open([good], env={"IDEIL_TOOLCHAIN": tc, "IDEIL_WORKER_EXE": hooked,
                                             "IDEIL_ENGINE": engine, "TMPDIR": tmp})
                self.held(ctl, 60)
                held = [n for n in os.listdir(tmp) if n.startswith("ideil-check-")]
                self.assertEqual(len(held), 1, held)
                self.assertNotIn("-%d-" % gone.pid, held[0])
                self.assertTrue(os.path.getsize(os.path.join(tmp, held[0], "check.ndjson")) > 0)
                app.send_keys("<C-q>")
                app.wait_exit(20)
                self.assertEqual([n for n in os.listdir(tmp) if n.startswith("ideil-check-")], [])
                os.remove(os.path.join(ctl, "waiting"))

    def test_no_tick_while_the_recheck_of_a_new_run_is_in_flight(self):
        """An import rebuilt outside the editor, the file still true, the re-check's answer held: the
        engine starts again, finishes, and its re-check runs. While it runs neither the tab nor the
        theorem's line keeps the tick of the run before; with its answer both ticks are back."""
        lake = os.path.join(os.environ["IDEIL_SUITE_TOOLCHAIN_DIR"], "bin", "lake")
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml",
                   'name = "p"\ndefaultTargets = ["P"]\n[[lean_lib]]\nname = "P"\nroots = ["P.A", "P.B"]\n')
        self.write("P/A.lean", "def n : Nat := 1\n")
        b = self.write("P/B.lean", "import P.A\ntheorem t : n = 1 := rfl\n")
        r = subprocess.run([lake, "build"], cwd=self.proj, capture_output=True, text=True, timeout=300)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        tc, ctl = self.held_checker()
        hooked = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))),
                              ".lake", "build", "bin", "ideil-engine-hooks")
        if not os.access(hooked, os.X_OK):
            self.fail("no ideil-engine-hooks (lake build ideil-engine-hooks)")
        # (B beside a file that nothing changes, as in `test_changed_import`)
        other = self.write("C.lean", "theorem c : 1 = 1 := rfl\n")
        app = self.open([b, other], env={"IDEIL_TOOLCHAIN": tc, "IDEIL_WORKER_EXE": hooked})
        app.wait_for("supervised idle", timeout=120)
        app.send_keys(HIDE_BAR)
        tick = r"✓+ +2  theorem t"
        app.wait_for(r"B\.lean ✓✓ ", timeout=60)
        app.wait_for(tick, timeout=20)
        # from here on a re-check's answer is held; the import is rebuilt, and B is still true
        open(os.path.join(ctl, "hold"), "w").close()
        why = Sighting(app, "P.A was rebuilt")
        self.write("P/A.lean", "def n : Nat := 1\ndef m : Nat := 2\n")
        r = subprocess.run([lake, "build"], cwd=self.proj, capture_output=True, text=True, timeout=300)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        # the engine started again on the rebuilt import and finished: its re-check runs, held
        self.held(ctl, 120)
        end = time.time() + 3
        while time.time() < end:
            app.pump()
            self.assertNotRegex(app.row(0), r"B\.lean ✓", "the tab kept a tick while the re-check ran")
            self.assertNotRegex(app.text(), tick, "the theorem kept its tick while the re-check ran")
            time.sleep(0.05)
        self.assertTrue(why.stop(), "the message line never said why the file is checked again")
        os.remove(os.path.join(ctl, "hold"))
        self.release(ctl)
        app.wait_for(r"B\.lean ✓✓ ", timeout=60)
        app.wait_for(tick, timeout=20)

    def test_dead_worker_never_reads_as_checked(self):
        """A worker that ends while a child holds its output open: no positive mark, one restart."""
        k = self.write("K.lean", "import Lean\n#eval show IO Unit from do\n"
                       "  let _ ← IO.Process.spawn { cmd := \"/bin/sleep\", args := #[\"4\"], "
                       "stdin := .null, stdout := .null, stderr := .inherit }\n"
                       "  IO.Process.exit 0\ntheorem never : False := by simp\n")
        self.write("lean-toolchain", TOOLCHAIN)
        c = self.write("C.lean", "theorem c2 : 1 = 1 := rfl\n")
        app = self.open([k, c], quiet_crash=True)
        app.wait_for(r"K\.lean", timeout=30)
        app.send_keys(HIDE_BAR)
        marks = watch_marks(app, "K.lean", 22)
        self.assertFalse([m for m in marks if "✓" in m], "a positive mark was shown: %r" % marks)
        self.assertIn("✗", marks, "the stopped mark never showed: %r" % marks)
        self.assertEqual(marks[-1], "✗", "the tab does not end stopped: %r" % marks)
        self.assertLessEqual(marks.count("✗"), 2, "the restart did not stop after one try: %r" % marks)
        # nothing claims the goals are done while no worker checks the file
        self.assertNotIn("Goals accomplished", app.text())
        self.assertNotIn("No goals", app.text())

    def test_dead_worker_with_a_process_on_its_default_streams(self):
        """The same with a process that the document's code starts with the default streams and that
        outlives the watch: it holds none of the worker's pipes, so the stop is shown meanwhile."""
        self.helpers = os.path.join(self.tmp, "helpers")
        k = self.write("K.lean", "import Lean\n#eval show IO Unit from do\n"
                       "  let _ ← IO.Process.spawn { cmd := \"/bin/sh\", args := #[\"-c\", "
                       "\"echo $$ >>'%s'; exec /bin/sleep 120\"] }\n"
                       "  while !(← System.FilePath.pathExists \"%s\") do IO.sleep 10\n"
                       "  IO.Process.exit 0\ntheorem never : False := by simp\n"
                       % (self.helpers, self.helpers))
        self.write("lean-toolchain", TOOLCHAIN)
        c = self.write("C.lean", "theorem c2 : 1 = 1 := rfl\n")
        app = self.open([k, c], quiet_crash=True)
        app.wait_for(r"K\.lean", timeout=30)
        app.send_keys(HIDE_BAR)
        marks = watch_marks(app, "K.lean", 22)
        self.assertTrue(self.helpers_alive(), "the document's process ended before the watch did")
        self.assertFalse([m for m in marks if "✓" in m], "a positive mark was shown: %r" % marks)
        self.assertIn("✗", marks, "the stopped mark never showed: %r" % marks)
        self.assertEqual(marks[-1], "✗", "the tab does not end stopped: %r" % marks)
        self.assertLessEqual(marks.count("✗"), 2, "the restart did not stop after one try: %r" % marks)
        self.assertNotIn("Goals accomplished", app.text())
        self.assertNotIn("No goals", app.text())

    def test_worker_that_stops_again_says_so(self):
        """A file whose `#eval` ends the worker on every start: the worker is restarted once, the
        second stop is said in those words on the message line, the engine item and the tab say
        stopped, nothing restarts again by itself, and Restart Engine does what the message says."""
        self.write("lean-toolchain", TOOLCHAIN)
        k = self.write("K.lean", "import Lean\n#eval (IO.Process.exit 0 : IO Unit)\n"
                       "theorem never : False := by simp\n")
        c = self.write("C.lean", "theorem c2 : 1 = 1 := rfl\n")
        app = self.open([k, c], quiet_crash=True)

        seen = []

        def note():
            """Records the worker pid the engine item shows now, if it is a new one."""
            app.pump()
            m = re.search(r"supervised [^|]*\(pid (\d+)\)", app.text())
            if m and m.group(1) not in seen:
                seen.append(m.group(1))

        def wait_noting(what, done, timeout=60):
            """Waits for the event `done` (a pattern on the screen, or a function), recording every
            worker pid shown on the way: the event itself, however long the machine takes."""
            end = time.time() + timeout
            while time.time() < end:
                note()
                if (re.search(done, app.text()) if isinstance(done, str) else done()):
                    return
                time.sleep(0.05)
            self.fail("%s: not seen in %d s (worker pids shown: %r)\n%s" % (what, timeout, seen, app.text()))

        again = (r"engine error: worker exited \(exit code 0\) "
                 r"\(stopped again after its one automatic restart; Ctrl-R restarts\)")
        wait_noting("the first stop", r"engine error: worker exited \(exit code 0\) \(restarting in 1 s\)")
        wait_noting("the second stop", again)
        wait_noting("the stopped engine item", r"supervised ✗", timeout=10)
        # the one automatic restart: two workers were shown, the one that stopped and its replacement
        wait_noting("the pid of the worker of the automatic restart", lambda: len(seen) >= 2)
        self.assertEqual(len(seen), 2, "the worker was not restarted exactly once: %r" % (seen,))
        # no further restart: no other worker, the same message, for a while
        end = time.time() + 8
        while time.time() < end:
            note()
            time.sleep(0.05)
        self.assertEqual(len(seen), 2, "a worker was started again by itself: %r" % (seen,))
        self.assertRegex(app.text(), again)
        self.assertRegex(app.text(), r"supervised ✗")
        self.assertNotIn("restarting in", app.text())
        self.assertNotIn("Goals accomplished", app.text())
        # the tab says stopped, and never anything positive
        app.send_keys(HIDE_BAR)
        marks = watch_marks(app, "K.lean", 3)
        self.assertEqual([m for m in marks if m], ["✗"], "the tab of the stopped worker: %r" % marks)
        app.send_keys(HIDE_BAR)
        app.wait_for(r"supervised ✗", timeout=10)
        # Restart Engine, as the message says, starts a worker again (and allows one more restart)
        app.send_keys("<C-r>")
        wait_noting("the worker Restart Engine starts", lambda: len(seen) >= 3)
        wait_noting("the stop of that worker",
                    r"engine error: worker exited \(exit code 0\) \(restarting in 1 s\)")

    def test_unsaved_forgery_gets_the_weaker_mark(self):
        """Unsaved: the dash `–` only. Saved: rejected, and no tick stays in the gutter."""
        self.write("lean-toolchain", TOOLCHAIN)
        k = self.write("K.lean", "import Lean\ntheorem c : 1 = 1 := rfl\n")
        c = self.write("C.lean", "theorem c2 : 1 = 1 := rfl\n")
        app = self.open([k, c])
        app.wait_for("supervised idle", timeout=120)
        app.wait_for("check: con-leche ✓", timeout=60)
        app.send_keys(HIDE_BAR)
        app.wait_for(r"K\.lean ✓✓ ", timeout=20)
        app.send_keys("<C-End>")
        app.paste("\n" + FORGED)
        marks = watch_marks(app, "K.lean", 10)
        self.assertNotIn("✓✓", marks, "an unsaved buffer showed the re-checked mark: %r" % marks)
        self.assertEqual(marks[-1], "–", "the unsaved forgery should end elaborated-only, a dash: %r" % marks)
        app.send_keys("<C-s>")
        app.wait_for(r"K\.lean K✗ ", timeout=40)
        time.sleep(1.5)
        app.pump()
        self.assertNotRegex(app.text(), r"(?m)^✓+ +\d+  ", "a gutter tick stayed after the rejection")

    def test_checker_off_never_gets_the_stronger_mark(self):
        """With the re-check switched off the forgery opened from disk is elaborated-only."""
        self.write("lean-toolchain", TOOLCHAIN)
        k = self.write("K.lean", "import Lean\n" + FORGED)
        c = self.write("C.lean", "theorem c2 : 1 = 1 := rfl\n")
        app = self.open([k, c], env={"IDEIL_CHECKER": "off"})
        app.wait_for("supervised idle", timeout=120)
        app.send_keys(HIDE_BAR)
        marks = watch_marks(app, "K.lean", 8)
        self.assertNotIn("✓✓", marks, "the re-checked mark without a re-check: %r" % marks)
        self.assertEqual(marks[-1], "–", "the file should end elaborated-only, a dash: %r" % marks)

    def test_forged_import_is_rejected_by_the_recheck(self):
        """A theorem proved from a constant its import forged with Lean's kernel switched off for
        it: the re-check's export holds `key` with the file's own declarations, con-leche rejects
        it, and neither the tab nor the gutter shows a tick."""
        lake = os.path.join(os.environ["IDEIL_SUITE_TOOLCHAIN_DIR"], "bin", "lake")
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml",
                   'name = "p"\ndefaultTargets = ["P"]\n[[lean_lib]]\nname = "P"\nroots = ["P.A", "P.B"]\n')
        self.write("P/A.lean",
                   "import Lean\nopen Lean Elab Command Term Meta\ndef n : Nat := 2\n"
                   "set_option debug.skipKernelTC true in\nrun_cmd liftTermElabM do\n"
                   "  let ty ← instantiateMVars (← elabType (← `(n = 1)))\n"
                   "  addDecl <| .thmDecl { name := `key, levelParams := [], type := ty, "
                   "value := mkConst ``True.intro }\n")
        b = self.write("P/B.lean", "import P.A\ntheorem t : n = 1 := key\n")
        c = self.write("P/C.lean", "theorem c : 1 = 1 := rfl\n")
        r = subprocess.run([lake, "build"], cwd=self.proj, capture_output=True, text=True, timeout=600)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        app = self.open([b, c])
        app.wait_for("supervised idle", timeout=180)
        app.wait_for(r"check: rejected: .*key", timeout=60)
        self.assertNotIn("✓", app.text(), "a tick for a file whose import holds a forged constant")
        app.send_keys(HIDE_BAR)
        marks = watch_marks(app, "B.lean", 8)
        self.assertNotIn("✓✓", marks, "the double tick over a forged import: %r" % marks)
        self.assertEqual(marks[-1], "K✗", "the re-check's rejection: %r" % marks)
        self.assertNotIn("✓", app.text(), "a tick on the screen: tab or gutter")

    def checked_tabs(self, names, texts=None):
        """The app on one file per name of `names` (each a true theorem, or its text of `texts`),
        every tab shown once so that each is re-checked (`✓✓` while shown, `·` once another tab is),
        the last one left shown."""
        self.write("lean-toolchain", TOOLCHAIN)
        paths = [self.write(n, (texts or {}).get(n, "theorem t%d : 1 = 1 := rfl\n" % i))
                 for i, n in enumerate(names)]
        app = self.open(paths)
        app.wait_for("supervised idle", timeout=120)
        app.wait_for("check: con-leche ✓", timeout=60)
        app.send_keys(HIDE_BAR)
        for i, n in enumerate(names):
            app.wait_for(re.escape(n) + r" ✓✓ ", timeout=60)
            if i + 1 < len(names):
                app.send_keys(NEXT_TAB)
        # only the tab in front shows the tick; the others say they were checked when last shown
        for n in names:
            self.assertEqual(tab_mark(app, n), "✓✓" if n == names[-1] else SEEN,
                             "tab %s is not re-checked: %r" % (n, app.row(0)))
        return app, paths

    def test_file_changed_on_disk_while_hidden(self):
        """A hidden tab whose file another program rewrites leaves the double tick without being
        shown, and shows the new text's errors once it is shown."""
        app, (a, _c) = self.checked_tabs(["A.lean", "C.lean"])
        with open(a, "w") as f:
            f.write("theorem t0 : 1 = 2 := rfl\n")
        app.wait_for(r"A\.lean Δ ", timeout=10)
        marks = watch_marks(app, "A.lean", 4)
        self.assertEqual(marks, ["Δ"], "the hidden tab's mark after the change on disk: %r" % marks)
        self.assertRegex(app.row(0), r"C\.lean ✓✓ ", "the shown tab lost its own mark")
        app.send_keys(NEXT_TAB)
        app.wait_for(r"A\.lean ⊗\d ", timeout=40)
        self.assertIn("1 = 2", app.text())

    def test_file_changed_on_disk_while_shown(self):
        """The shown tab's file is rewritten: the new text is checked from the start of the file and
        re-checked, as after an open; then, with unsaved edits, another change on disk is told and the
        tab never shows the double tick."""
        app, (_c, a) = self.checked_tabs(["C.lean", "A.lean"])
        with open(a, "w") as f:
            f.write("theorem t1 : 1 = 2 := rfl\n")
        app.wait_for(r"A\.lean ⊗\d ", timeout=40)
        self.assertNotRegex(app.row(0), r"A\.lean\*? ✓")
        with open(a, "w") as f:
            f.write("theorem t1 : 2 = 2 := rfl\n")
        marks = watch_marks(app, "A.lean", 8)
        self.assertEqual(marks[-1], "✓✓", "the reloaded clean text should end re-checked: %r" % marks)
        self.assertIn("2 = 2", app.text())
        # unsaved edits, then the file changes again: the tab keeps its text and says so
        app.send_keys("<C-End>")
        app.paste("\n")
        app.wait_for(r"A\.lean\* ", timeout=10)
        with open(a, "w") as f:
            f.write("theorem t1 : 3 = 3 := rfl\n")
        app.wait_for("file changed on disk", timeout=10)
        marks = watch_marks(app, "A.lean", 5)
        self.assertNotIn("✓✓", marks, "a tab with unsaved edits over a changed file: %r" % marks)
        self.assertIn("2 = 2", app.text())

    def test_file_deleted_or_replaced_while_hidden(self):
        """A hidden tab whose file is deleted keeps its text as unsaved changes (the neutral mark
        of a tab that is not in front, never the double tick); one whose file is replaced by a
        rename over it is `Δ`."""
        app, (a, b, _c) = self.checked_tabs(["A.lean", "B.lean", "C.lean"])
        os.remove(a)
        other = self.write("B.new", "theorem t1 : 5 = 5 := rfl\n")
        os.replace(other, b)
        app.wait_for(r"A\.lean\* · ", timeout=10)
        app.wait_for(r"B\.lean Δ ", timeout=10)
        self.assertIn("file deleted on disk", app.text())
        for name in ("A.lean", "B.lean"):
            marks = watch_marks(app, name, 3)
            self.assertNotIn("✓✓", marks, "%s kept the double tick: %r" % (name, marks))
        self.assertFalse(os.path.exists(a), "the deleted file was written again without a save")

    def test_git_checkout_changes_many_open_files(self):
        """A `git checkout` that changes three open files at once: the two hidden tabs leave the
        double tick for `Δ`, the shown one is checked again."""
        git = shutil.which("git")
        if git is None:
            self.skipTest("no git")
        names = ["A.lean", "B.lean", "C.lean"]
        env = dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")
        ident = ["-c", "user.name=t", "-c", "user.email=t@example.org", "-c", "commit.gpgsign=false"]

        def run(*args):
            """`git` with `args` in the project; it must succeed."""
            r = subprocess.run([git, *ident, *args], cwd=self.proj, env=env, capture_output=True,
                               text=True, timeout=60)
            self.assertEqual(r.returncode, 0, "git %s: %s" % (" ".join(args), r.stdout + r.stderr))

        run("init", "-q", "-b", "one")
        for i, n in enumerate(names):
            self.write(n, "theorem t%d : 1 = 2 := rfl\n" % i)
        self.write("lean-toolchain", TOOLCHAIN)
        run("add", "-A")
        run("commit", "-q", "-m", "one")
        run("checkout", "-q", "-b", "two")
        for i, n in enumerate(names):
            self.write(n, "theorem t%d : 1 = 1 := rfl\n" % i)
        run("commit", "-q", "-a", "-m", "two")
        app, _paths = self.checked_tabs(names)
        run("checkout", "-q", "one")
        app.wait_for(r"A\.lean Δ ", timeout=10)
        app.wait_for(r"B\.lean Δ ", timeout=10)
        app.wait_for(r"C\.lean ⊗\d ", timeout=40)
        self.assertNotRegex(app.row(0), r"\.lean\*? ✓", "a tab kept a tick after the checkout")

    def test_marks_follow_what_was_checked(self):
        """The tab and the gutter tell one story: the saved file the re-check accepted has the
        double tick on its tab as beside its theorem; an unsaved edit, which con-leche has not
        seen, is the dash `–` and no line keeps a tick. `IDEIL_KERNEL` changes nothing."""
        self.write("lean-toolchain", TOOLCHAIN)
        k = self.write("K.lean", "theorem k1 : 1 = 1 := rfl\n")
        c = self.write("C.lean", "theorem c2 : 1 = 1 := rfl\n")
        app = self.open([k, c], env={"IDEIL_KERNEL": "skip"})
        app.wait_for("supervised idle", timeout=120)
        self.assertNotIn("kernel:", app.text())
        app.send_keys(HIDE_BAR)
        app.wait_for(r"K\.lean ✓✓ ", timeout=60)
        # (the declaration statuses are asked for once the engine's inputs are confirmed, so the
        # gutter's tick follows the tab's by one answer)
        app.wait_for(r"(?m)^✓✓ +1  theorem k1", timeout=10)
        app.paste("\n")
        marks = watch_marks(app, "K.lean", 8)
        self.assertEqual(marks[-1], "–", "an unsaved text should end at the dash: %r" % marks)
        self.assertNotIn("✓✓", marks[1:], "a tick without a second check of this text: %r" % marks)

    def two_checked_tabs(self, env=None, sub=""):
        """A built project `p` with `A.lean` and `B.lean` (`B` imports `A`; both under `sub` when
        given, then without the import), both tabs re-checked (`A` shown with `✓✓`, `B` hidden with `·`), the
        status bar hidden. The app, and the two paths."""
        lake = os.path.join(os.environ["IDEIL_SUITE_TOOLCHAIN_DIR"], "bin", "lake")
        self.write("lean-toolchain", TOOLCHAIN)
        if sub:
            a = self.write(sub + "/A.lean", "def n : Nat := 1\n")
            b = self.write(sub + "/B.lean", "theorem t : 1 = 1 := rfl\n")
        else:
            self.write("lakefile.toml", 'name = "p"\ndefaultTargets = ["A", "B"]\n[[lean_lib]]\n'
                       'name = "A"\n[[lean_lib]]\nname = "B"\n')
            a = self.write("A.lean", "def n : Nat := 1\n")
            b = self.write("B.lean", "import A\ntheorem t : n = 1 := rfl\n")
            r = subprocess.run([lake, "build"], cwd=self.proj, capture_output=True, text=True, timeout=300)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        e = {"IDEIL_STATUS_BAR": "off"}
        e.update(env or {})
        # (with the folder named first the Explorer's root is the project, whatever the files' own)
        self.app = app = App(([self.proj] if sub else []) + [b, a], cols=150, rows=34,
                             env=dict({"IDEIL_ENGINE": "supervised"}, **e))
        app.wait_for(r"B\.lean ✓✓ ", timeout=180)
        app.send_keys(NEXT_TAB)
        app.wait_for(r"A\.lean ✓✓ ", timeout=120)
        self.assertEqual(tab_mark(app, "B.lean"), SEEN)
        return app, a, b

    def explorer_rename(self, app, old, new):
        """Renames the Explorer's row `old` to `new` (Explorer: Rename on the selected row)."""
        if "▾ proj" not in app.text():
            app.send_keys("<C-b>")
        app.wait_for(r"▾ proj", timeout=10)
        app.wait_until(lambda x: any(old in l[:26] for l in x.text().splitlines()[1:]),
                       "the Explorer's row " + old, timeout=10)
        rows = app.text().splitlines()
        top = next(i for i, l in enumerate(rows) if "▾ proj" in l)
        at = next(i for i, l in enumerate(rows) if i > top and old in l[:26])
        app.send_keys("<F6>")
        time.sleep(0.3)
        app.send_keys("<Home>")
        time.sleep(0.2)
        for _ in range(at - top):
            app.send_keys("<Down>")
            time.sleep(0.15)
        app.send_keys("<C-p>")
        time.sleep(0.4)
        app.send_keys(">Explorer: Rename")
        time.sleep(0.4)
        app.send_keys("<Enter>")
        time.sleep(0.4)
        app.send_keys(new)
        time.sleep(0.2)
        app.send_keys("<Enter>")
        app.wait_for(r"Renamed to " + re.escape(new), timeout=10)

    def test_renamed_file_of_a_hidden_tab(self):
        """The hidden tab's file renamed in the Explorer: its worker ends, and its tab stops saying
        checked at once; its import rebuilt into a breaking state leaves no tick; shown again, the
        file is checked afresh and shows its errors."""
        lake = os.path.join(os.environ["IDEIL_SUITE_TOOLCHAIN_DIR"], "bin", "lake")
        app, a, b = self.two_checked_tabs()
        before = app.engine_workers()
        self.explorer_rename(app, "B.lean", "Beta.lean")
        self.assertTrue(os.path.exists(os.path.join(self.proj, "Beta.lean")))
        self.assertFalse(os.path.exists(b))
        app.wait_until(lambda x: len(x.engine_workers()) < len(before), "the renamed file's worker to end",
                       timeout=30)
        marks = watch_marks(app, "Beta.lean", 3)
        self.assertEqual(marks[-1], "?", "the renamed hidden tab does not say it is no longer "
                         "confirmed: %r" % marks)
        # the import is rebuilt outside: `t : n = 1` is now false
        self.write("A.lean", "def n : Nat := 2\n")
        r = subprocess.run([lake, "build", "+A"], cwd=self.proj, capture_output=True, text=True, timeout=300)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        marks = watch_marks(app, "Beta.lean", 8)
        self.assertNotIn("✓✓", marks, "the renamed hidden tab shows the double tick with no worker: "
                         "%r" % marks)
        app.send_keys(NEXT_TAB)
        app.wait_for(r"Beta\.lean ⊗\d", timeout=60)

    def test_renamed_folder_of_a_hidden_tab(self):
        """The folder of two re-checked tabs renamed in the Explorer: the hidden tab stops saying
        checked, the shown one is checked afresh under its new path, and so is the hidden one once
        it is shown."""
        app, a, b = self.two_checked_tabs(sub="sub")
        self.explorer_rename(app, "sub", "moved")
        self.assertTrue(os.path.exists(os.path.join(self.proj, "moved", "B.lean")))
        marks = watch_marks(app, "B.lean", 3)
        self.assertEqual(marks[-1], "?", "the hidden tab of the renamed folder does not say it is no "
                         "longer confirmed: %r" % marks)
        app.wait_for(r"A\.lean ✓✓ ", timeout=120)
        self.assertEqual(tab_mark(app, "B.lean"), "?")
        app.send_keys(NEXT_TAB)
        app.wait_for(r"B\.lean ✓✓ ", timeout=120)

    def test_stop_trusting_marks_every_tab_of_the_folder(self):
        """Stop Trusting with a re-checked hidden tab: every worker ends and both tabs, the hidden
        one too, show the restricted mark; no tick stays."""
        trust = os.path.join(self.tmp, "trust")
        with open(trust, "w") as f:
            f.write(self.proj + "\n")
        app, a, b = self.two_checked_tabs(env={"IDEIL_TRUST": trust,
                                               "IDEIL_HOME": os.path.join(self.tmp, "home")})
        app.send_keys("<F1>")
        time.sleep(0.5)
        app.send_keys("Manage Trust")
        time.sleep(0.5)
        app.send_keys("<Enter>")
        app.wait_for(r"Workspace Trust", timeout=10)
        app.send_keys("<Left>")
        app.send_keys("<Enter>")
        app.wait_for(r"Restricted mode: Lean, Lake, Git and the blueprint site are off", timeout=15)
        app.wait_until(lambda x: not x.engine_workers(), "the workers to end", timeout=30)

        def marks(x):
            """The marks of `B.lean` and `A.lean` on the rows below the banner."""
            x.pump()
            both = []
            for name in ("B.lean", "A.lean"):
                found = None
                for i in (0, 1, 2):
                    m = re.search(re.escape(name) + r"\*?((?: \S+)?)  ", x.row(i) + "  ")
                    if m:
                        found = m.group(1).strip()
                        break
                both.append(found)
            return both

        app.wait_until(lambda x: marks(x) == ["⊘", "⊘"], "both tabs to show the restricted mark", timeout=20)
        end = time.time() + 4
        while time.time() < end:
            self.assertEqual(marks(app), ["⊘", "⊘"], "a tab of the restricted folder left the restricted mark")
            time.sleep(0.05)

    def test_worker_replaced_by_the_engine(self):
        """A runaway Scratchpad evaluation takes the worker over its memory limit and the engine
        starts another: after the notice no tick is shown on the tab or beside the theorem until the
        new worker checked the file and the second checker accepted it again; then both are back,
        and the status bar's check item agrees."""
        self.write("lean-toolchain", TOOLCHAIN)
        t = self.write("T.lean", "theorem t : 1 = 1 := rfl\n\ntheorem u : 2 = 2 := rfl\n")
        c = self.write("C.lean", "theorem c2 : 1 = 1 := rfl\n")
        self.app = app = App([t, c], cols=150, rows=36,
                             env={"IDEIL_ENGINE": "supervised", "IDEIL_STATUS_BAR": "off",
                                  "IDEIL_SCRATCH_RSS_MB": "300"})
        tick = r"✓+ +1  theorem t"
        app.wait_for(r"T\.lean ✓✓ ", timeout=180)
        app.wait_for(tick, timeout=30)
        first = app.engine_workers()
        app.send_keys("<F1>")
        app.wait_for(r"IDEiL commands")
        app.send_keys("Lean: Scratchpad")
        time.sleep(0.4)
        app.send_keys("<Enter>")
        app.wait_for(r"λ> ", timeout=20)
        app.send_keys("#eval (List.range 100000000000).length<Enter>")
        seen, end = [], time.time() + 90
        while time.time() < end:
            app.pump()
            text = app.text()
            # (the tab's mark and the theorem's line from one reading of the screen)
            m = re.search(r"T\.lean\*?((?: \S+)?)  ", text.splitlines()[0] + "  ")
            state = (m.group(1).strip() if m else None, bool(re.search(tick, text)),
                     "worker restarted" in text or "was restarted" in text)
            if not seen or seen[-1] != state:
                seen.append(state)
            if state[2] and state[0] == "✓✓" and state[1] and len(seen) > 2:
                break
            time.sleep(0.02)
        self.assertTrue(any(s[2] for s in seen), "the worker was never replaced: %r" % seen)
        noticed = next(i for i, s in enumerate(seen) if s[2])
        self.assertTrue(any(s[0] != "✓✓" and not s[1] for s in seen[noticed:]),
                        "the tab or the theorem kept a tick across the replaced worker: %r" % seen)
        self.assertEqual(seen[-1][:2], ("✓✓", True), "the new worker's check never came back: %r" % seen)
        self.assertNotEqual(app.engine_workers(), first, "the worker is the one from before")
        sys.stderr.write("    [tab mark, tick beside the theorem, notice: %r]\n" % (seen,))
        app.send_keys("<Esc>")
        time.sleep(0.5)
        app.send_keys(HIDE_BAR)
        app.wait_for(r"check: con-leche ✓", timeout=30)

    def held_checker(self):
        """A toolchain root (for the test build's `IDEIL_TOOLCHAIN` hook: the product takes a
        verdict only from the checker program it was built with, so `LEAN_SYSROOT` cannot name a
        stand-in) that is the suite's toolchain through symbolic links,
        except that its `bin/con-leche` is `HELD_CHECKER` around the real one; and the folder of its
        `hold`, `waiting` and `go`."""
        real_root = os.environ.get("IDEIL_SUITE_TOOLCHAIN_DIR", "")
        real = os.path.join(real_root, "bin", "con-leche")
        if not real_root or not os.access(real, os.X_OK):
            self.skipTest("no con-leche in the suite's toolchain")
        root, ctl = os.path.join(self.tmp, "tc"), os.path.join(self.tmp, "ctl")
        os.makedirs(os.path.join(root, "bin"))
        os.makedirs(ctl)
        os.mkfifo(os.path.join(ctl, "go"))
        for name in os.listdir(real_root):
            if name != "bin":
                os.symlink(os.path.join(real_root, name), os.path.join(root, name))
        for name in os.listdir(os.path.join(real_root, "bin")):
            if name != "con-leche":
                os.symlink(os.path.join(real_root, "bin", name), os.path.join(root, "bin", name))
        exe = os.path.join(root, "bin", "con-leche")
        with open(exe, "w") as f:
            f.write(HELD_CHECKER % {"real": real, "ctl": ctl})
        os.chmod(exe, 0o755)
        self.ctl = ctl
        return root, ctl

    def held(self, ctl, secs=40):
        """Waits until a checker run holds its answer (`waiting`), `secs` seconds at most."""
        end = time.time() + secs
        while not os.path.exists(os.path.join(ctl, "waiting")):
            self.assertLess(time.time(), end, "no re-check started")
            time.sleep(0.01)

    def release(self, ctl):
        """Lets the held answer go (the checker reads the FIFO; five seconds at most)."""
        os.remove(os.path.join(ctl, "waiting"))
        end = time.time() + 5
        while True:
            try:
                fd = os.open(os.path.join(ctl, "go"), os.O_WRONLY | os.O_NONBLOCK)
                break
            except OSError:
                self.assertLess(time.time(), end, "the held checker is gone")
                time.sleep(0.002)
        os.write(fd, b"go\n")
        os.close(fd)

    def recheck_against_undo(self, order, rounds):
        """The forgery `K.lean`, saved; per round: edited into an accepted text (`/-` makes the
        forgery a comment; the theorem after it stays, so the edited text declares something for the
        re-check to accept) and saved, so the re-check of that saved text runs, on a fresh
        elaboration of it, and is held; Undo brings the forgery back and it is saved again, with the
        held answer about the accepted text let go `order` it: "before" (a second before the Undo),
        "with" (as the text after the Undo is handed to the engine) or "after" (a second after the
        forgery's save, whose own re-check started in place of the re-check kept waiting). Then the
        forgery's own re-check is let go, and the tab shows its rejection. Every mark the tab
        showed."""
        self.write("lean-toolchain", TOOLCHAIN)
        k = self.write("K.lean", "import Lean\n" + FORGED + "-- -/\ntheorem kept : 1 = 1 := rfl\n")
        c = self.write("C.lean", "theorem c2 : 1 = 1 := rfl\n")
        tc, ctl = self.held_checker()
        hooked = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), ".lake", "build", "bin", "ideil-engine-hooks")
        if not os.access(hooked, os.X_OK):
            self.fail("no ideil-engine-hooks (lake build ideil-engine-hooks)")
        # the re-check runs in the engine's worker: the worker is the engine program's test build,
        # which takes its checkers from the toolchain hook
        app = self.open([k, c], env={"IDEIL_TOOLCHAIN": tc, "IDEIL_WORKER_EXE": hooked})
        app.wait_for("supervised idle", timeout=120)
        app.send_keys(HIDE_BAR)
        app.wait_for(r"K\.lean K✗ ", timeout=60)
        open(os.path.join(ctl, "hold"), "w").close()
        marks = []
        for i in range(rounds):
            app.send_keys("<C-Home><Down>")
            app.paste("/-")
            time.sleep(0.5)
            app.send_keys("<C-s>")
            # (the saved text is elaborated afresh first, then re-checked)
            self.held(ctl, secs=120)
            if order == "before":
                self.release(ctl)
                time.sleep(1.0)
                app.send_keys("<C-z>")
            elif order == "with":
                # the text after the Undo goes to the engine at one of the loop's polls of it (every
                # 100 ms) once the edit's debounce has passed: the answer lands just before that poll
                # (measured: between 0.10 and 0.15 s after the key)
                app.send_keys("<C-z>")
                time.sleep((0.1, 0.13, 0.16, 0.07, 0.19)[i % 5])
                self.release(ctl)
            else:
                app.send_keys("<C-z>")
            app.send_keys("<C-s>")
            if order == "after":
                time.sleep(1.0)
                self.release(ctl)
            marks += watch_marks(app, "K.lean", 4)
            self.assertIn("theorem false_holds", app.text(), "the Undo did not bring the forgery back")
            # the forgery's own re-check, of a fresh elaboration of the saved forgery: it starts at its
            # save, in place of the one kept waiting (`RecheckStep.supersede`), so it may have been let
            # go with that one; else it holds its own answer
            end = time.time() + 120
            while tab_mark(app, "K.lean") != "K✗":
                if os.path.exists(os.path.join(ctl, "waiting")):
                    self.release(ctl)
                self.assertLess(time.time(), end, "the forgery's re-check never answered")
                time.sleep(0.05)
            marks += watch_marks(app, "K.lean", 1)
        os.remove(os.path.join(ctl, "hold"))
        return marks

    def test_recheck_answer_before_an_undo(self):
        """The answer about the saved, edited text arrives a second before the Undo."""
        marks = self.recheck_against_undo("before", 1)
        self.assertNotIn("✓✓", marks, "the forgery showed the re-checked mark: %r" % marks)

    def test_recheck_answer_with_an_undo(self):
        """The answer about the saved, edited text arrives as the text after the Undo is handed to
        the engine: the poll that hands it over finds the answer."""
        marks = self.recheck_against_undo("with", 5)
        self.assertNotIn("✓✓", marks, "the forgery showed the re-checked mark of the text before "
                         "the Undo: %r" % marks)

    def test_recheck_answer_after_an_undo(self):
        """The answer about the saved, edited text arrives a second after the forgery's save."""
        marks = self.recheck_against_undo("after", 1)
        self.assertNotIn("✓✓", marks, "the forgery showed the re-checked mark: %r" % marks)


if __name__ == "__main__":
    unittest.main()
