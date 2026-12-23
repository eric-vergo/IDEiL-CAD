# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
"""A tab's double tick has ground under every name of its file and every state of its project.

With the status bar hidden each Lean tab shows its file's check state after its name. These tests
change what a tick rests on in ways the editor is not told about, with the real supervised engine:

* **One file under two spellings.** The same file named twice on the command line (through a
  symbolic link to its folder; as `/tmp/…` and `/private/tmp/…`; as `A.lean` and `a.lean` on a
  volume that ignores case), and a session saved under one spelling opened again under the other:
  one tab, never two; and after the file's import is rebuilt into a state that breaks it no tab
  keeps the double tick.
* **Quick tab switches.** Seven checked tabs and seven presses of Next Tab 35 ms apart: at rest no
  hidden tab says "checking" and every tab shows the mark it had.
* **A toolchain that changes.** `lean-toolchain` rewritten to another toolchain under a shown and
  a hidden tab: neither keeps the double tick past the next round of questions about the inputs,
  and a save of the shown tab does not bring it back.
* **A lakefile that changes a file's result.** An option added to the lakefile makes a file that
  was accepted an error: the shown tab is checked again by itself and shows the error, the hidden
  one leaves the double tick.
* **A symbolic link that is given another target.** A tab opened through a link to one checkout;
  the link is moved to another checkout whose copy of the file has the same text and time but an
  import that breaks it: the tab leaves the double tick by itself and shows the errors.
* **A lakefile rewritten with its size and time kept**, and **workers that are stopped, not
  killed**: the tick does not stand on the file's time, nor on an engine that no longer answers;
  also while no engine of the project runs (the file closed, the lakefile rewritten so, the file
  opened again): Lake's kept answer is used only for the same texts of the settings.
* **A file written again with the same text.** A re-checked tab hidden, its file written again
  with the very text it holds: shown again it has no double tick until the re-check runs again (a
  save); a reload is a new generation, whatever its text.
* **A file replaced by bytes that are not UTF-8.** The shown, re-checked tab leaves the double
  tick, keeps its text as unsaved changes and says why.
* **The shown tab's worker stopped, then another tab shown.** The tab of the stopped worker
  never shows the double tick again, hidden or shown, no mark stays beside its declaration, and
  the tab shown next is not held up.
* **The lakefile of a package required by path.** An option changed there changes a file's
  result: the hidden tab leaves the double tick, the shown one is checked again by itself.
* **Lake's package overrides.** `.lake/package-overrides.json` appears, changes and is removed under
  a shown tab, and each time gives a package that the tab's file imports another folder: the tab is
  checked again by itself and shows what a new engine shows, on both of IDEiL's engines.
* **A hidden tab's worker that is killed.** With six hidden tabs, the tab whose worker was killed
  leaves its mark within a bound that does not grow with the number of tabs.
* **Only the tab in front shows a tick.** A checked tab that is hidden shows the neutral mark `·`;
  shown again it holds the double tick only once its engine has confirmed it, at once when
  nothing changed and never when its import was rebuilt into a state that breaks it.
* **A tick covers only what con-leche judged.** A theorem beside an `unsafe` declaration, an
  `example` or a `partial` definition (none of which goes into the export): the re-check
  accepts what it was given, the tab shows `K∅` and never the double tick, the theorem keeps its
  tick and the other declaration shows `∅`, never a tick. The same for an `example` Lean
  elaborated that is not written as one: under `#guard_msgs in`, from a macro, from `run_cmd`,
  from an `elab` command, beside a theorem from `macro_rules` (`∅` at the line of the command,
  the counts of the status bar). A file whose declarations are all judged (a recursive
  definition, whose compiled copy is not exported) keeps the double tick.
* **Lake's artifact cache.** A module that the project's build takes from the cache has no
  `.olean` in the build folder: the tab is checked from the files that Lake names in the cache
  and gets the double tick; the module built anew elsewhere and taken from the cache again leaves
  the files that were read as they were, and the tab leaves the double tick and shows the error.
  A second file of such a project, shown after the first was checked, starts from its own answer
  of Lake: no error flash, no restart, and the double tick. A file that is closed, or hidden behind
  a file outside the project, while its import is built again (with `sorry`, or with another number)
  shows the new build when it is opened or shown again, and never the double tick of the old one;
  so it does without the cache.
* **An import that is edited and not built.** A file whose import, in the project or in a package by
  path, got a `sorry` that nobody built has no double tick when an engine starts for it or imports
  again: Lake is asked, and the tab says that it has no answer. So it is when the import is typed into
  an open file, also when the module moved to a place where it is not built, or was taken away.
* **Imports that do not settle.** A module that moved out of a package with the cache on leaves an old
  record of Lake: the file that rests on it gets its double tick, and is not checked without end. A
  compiled file with a time in the future gives a few checks and then the reason.
* **A file that Lean reads differently than the editor shows it.** A carriage return that no line
  feed follows is a line end in the editor and is none for Lean. Such a file that Lake rejects
  (the character in white space) and one that Lake accepts (the character in a comment, with a
  false theorem after it) each open as a modified tab that says why, and never show the double
  tick while the file on disk is as it was; the file keeps its bytes and its time until a save,
  and after the save the tab and Lake agree. For each kind of line end and of other unusual
  bytes (a carriage return at the end of the file, before a CRLF and after a line feed; CRLF;
  mixed line ends; no final newline; a byte order mark; a NUL), a tab that is not modified shows
  the double tick only when Lake accepts the bytes on disk, and shows errors only when Lake
  rejects them.
* **A final newline through a recovery copy.** A file without a final newline whose proof needs
  one: an edit and a line break at its end kept by a quit with recovery on, restored at the next
  start and undone. The tab is not modified, and its mark, at once and after an engine restart, is
  the error Lake gives for the bytes on disk, never the double tick; Redo and a save make both
  accept the file.
* **A command that reads the whole file.** A `run_cmd` that fails unless a marker follows it:
  the marker deleted and saved, the engine's incremental run keeps the command's earlier result,
  and the tab shows no double tick on any reading and then the error Lake gives for the bytes on
  disk (the re-check waits for a fresh elaboration of the saved text); typed again, no double tick
  until it is saved. The same with an import of a library of the project, with the times printed.
* **A project module named under a toolchain library's name.** A module of the project under
  `Lean.` or `LeanSearchClient.`, rebuilt outside the editor so that Lake rejects the proof that
  imports it: the tab leaves the double tick and shows the error, on both of IDEiL's engines.
* **The number of a drawing that is not in front.** The module with the dimensions of a drawing is
  built again, in a terminal or with F7, while the drawing is in a hidden tab or in the other half
  of a split. Its old volume never stands on the screen as "exact, not proved" without words of
  IDEiL before it, neither in the list of problems nor after its line. In front again, the drawing
  gets its new volume.
* **A drawing beside a tab that uses no engine.** A Markdown file has the focus and the drawing stays on
  the screen. The drawing gets its volume, that of a rebuilt import and that of a new text on the
  disk without a click, and no old volume stands there without words. With another Lean file in
  focus it has words again.
* **A save beside a rebuilt import.** The check that the save of a drawing starts goes on over the old
  import while the engine takes the new one. With nothing done after the save, the drawing gets its
  new volume and the errors of a theorem that the new height breaks, it keeps them, and it has no
  tick.
* **Drawings in a file that is typed in while it is checked.** Lines are typed at the end of the
  file while a command before its two drawings waits, and while the first drawing is measured. Both
  get their volumes, and both are "exact, not proved".

Each test starts the real `ideil` under the pty harness. Python because the tests drive the app from
outside as a black box through a pseudo-terminal (harness_py.py) and run the toolchain's `lake`
beside it; Lean has no pty test stack here.
"""

import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness_py import App, copy_text, load_bound, recovery_path  # noqa: E402

TOOLCHAIN = "leanprover/lean4:v4.36.0\n"
OTHER_TOOLCHAIN = "leanprover/lean4:v4.35.0\n"
NEXT_TAB = "<F1>Next Tab<Enter>"
TWO_LIBS = ('name = "p"\ndefaultTargets = ["A", "B"]\n[[lean_lib]]\nname = "A"\n[[lean_lib]]\nname = "B"\n'
            '[[lean_lib]]\nname = "C"\n')
MARK = r"(✓✓|–|·|✗|\?|⟳|K-|K⟳|K✗|K∅|Δ|⊘|L\?|RO|⊗\d+|⚠\d+)"
# the mark of a tab that is not in front and had no errors or warnings when it last was: only the
# tab in front shows a tick
SEEN = "·"


def marks(app, names):
    """The check mark after each tab named in `names` (`""`: none, `None`: no such tab), from one
    reading of the tab row."""
    app.pump()
    row = app.row(0) + "  "
    out = []
    for n in names:
        m = re.search(re.escape(n) + r"\*?((?: \S+)?)  ", row)
        out.append(m.group(1).strip() if m else None)
    return tuple(out)


def tabs_named(app, name):
    """How many tabs of the tab row are named `name`."""
    app.pump()
    return len(re.findall(r"(?<!\S)" + re.escape(name) + r"\*?(?: " + MARK + r")?(?=  |$)",
                          app.row(0).rstrip()))


def quick_open(app, name):
    """Opens the file `name` with Go to File. Each step waits for the screen, so no key goes to the
    file that is shown, and none is lost at the start of the app."""
    app.wait_until(lambda x: x.row(0).strip(), "the tab row", timeout=60)
    time.sleep(0.5)
    app.send_keys("<C-p>")
    app.wait_for("Go to file", timeout=20)
    app.send_keys(name)
    # (the name is in the field, and in the row of the file)
    app.wait_until(lambda x: sum(name in l for l in x.text().splitlines()[1:]) >= 2,
                   "the row of " + name, timeout=20)
    app.send_keys("<Enter>")
    app.wait_until(lambda x: "Go to file" not in x.text(), "the list closed", timeout=20)


def close_shown(app, name):
    """Closes the shown tab `name`, and waits until its engine ended too: a file that is opened
    again before that has the engine and the mark of the closed tab."""
    before = tabs_named(app, name)
    app.send_keys("<C-w>")
    app.wait_until(lambda x: tabs_named(x, name) < before, name + " closed", timeout=20)
    time.sleep(1.5)


def watch(app, names, secs):
    """Every reading of `marks(app, names)` during `secs` seconds, each with the seconds since the
    start, without repeats."""
    seen, t0 = [], time.time()
    while time.time() - t0 < secs:
        st = marks(app, names)
        if not seen or seen[-1][1] != st:
            seen.append((round(time.time() - t0, 2), st))
        time.sleep(0.02)
    return seen


def gutter(app, needle):
    """The cells between the editor's left edge and `needle` on the first row below the tab row
    that shows it (the declaration mark and the line number); `""` when no row does."""
    app.pump()
    for line in app.text().splitlines()[1:]:
        if needle in line:
            return line[:line.index(needle)].split("│")[-1].strip()
    return ""


class VerdictGroundTest(unittest.TestCase):
    """The double tick of a Lean tab against the file, the project and the engine it rests on."""

    def setUp(self):
        """A scratch folder under `/tmp` (so a path has the two spellings `/tmp` and `/private/tmp`
        on macOS); no app yet."""
        self.tmp = os.path.realpath(tempfile.mkdtemp(prefix="ideil-ground-", dir="/tmp"))
        self.proj = os.path.join(self.tmp, "proj")
        os.makedirs(self.proj)
        self.app = None
        self.lake = os.path.join(os.environ["IDEIL_SUITE_TOOLCHAIN_DIR"], "bin", "lake")

    def tearDown(self):
        """Close the app and remove the folder."""
        if self.app is not None:
            self.app.close()
        shutil.rmtree(self.tmp, ignore_errors=True)

    def write(self, rel, text, root=None):
        """`text` into `rel` of the project (or of `root`)."""
        path = os.path.join(root or self.proj, rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w") as f:
            f.write(text)
        return path

    def build(self, *args, root=None):
        """The toolchain's `lake build` in the project (or `root`); its return code."""
        r = subprocess.run([self.lake, "build"] + list(args), cwd=root or self.proj,
                           capture_output=True, text=True, timeout=600)
        return r.returncode

    def start(self, files, env=None, cols=170):
        """The app on `files` with the supervised engine and the status bar hidden."""
        e = {"IDEIL_ENGINE": "supervised", "IDEIL_STATUS_BAR": "off"}
        e.update(env or {})
        self.app = App(files, cols=cols, rows=34, env=e)
        return self.app

    def importing_project(self):
        """`A.lean` (`n := 1`) and `B.lean` (imports `A`, proves `n = 1`), built; B's path."""
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", TWO_LIBS)
        self.write("A.lean", "def n : Nat := 1\n")
        b = self.write("B.lean", "import A\ntheorem t : n = 1 := rfl\n")
        # (a second file, so that the tab row is shown with one tab of B)
        self.other = self.write("C.lean", "theorem c : 1 = 1 := rfl\n")
        self.assertEqual(self.build(), 0)
        return b

    def break_import(self):
        """`A` rebuilt outside the editor so that B's theorem is false."""
        self.write("A.lean", "def n : Nat := 2\n")
        self.assertEqual(self.build("+A"), 0)

    def no_tick_after_the_import_broke(self, name):
        """After `break_import`: every tab named `name` leaves the double tick, the shown one shows
        the errors, and none has it 8 s later."""
        app = self.app
        self.break_import()
        app.wait_for(re.escape(name) + r" ⊗\d", timeout=40)
        end = time.time() + 8
        while time.time() < end:
            self.assertNotRegex(app.row(0), re.escape(name) + r"\*? ✓✓",
                                "a tab of the broken file keeps the double tick")
            app.pump()
            time.sleep(0.05)

    def no_tick_until_the_error(self, name):
        """The hidden tab `name`, whose import broke, shows no double tick for three seconds; then
        it is shown, and from the press to its error count no reading of the tab row (every 20 ms)
        has the double tick on it."""
        app = self.app
        for _, st in watch(app, [name], 3.0):
            self.assertNotEqual(st, ("✓✓",), "a tab that is not in front shows the double tick")
        app.send_keys(NEXT_TAB)
        t0 = time.time()
        while time.time() - t0 < 60:
            mark = marks(app, [name])[0]
            self.assertNotEqual(mark, "✓✓", "the tab shown flashes the tick of its last visit")
            if re.match(r"⊗\d", mark or ""):
                return
            time.sleep(0.02)
        self.fail("the tab shown never showed its errors: " + app.row(0).rstrip())

    def one_tab_for_two_spellings(self, first, second, name):
        """`first` and `second` name one file: the app shows one tab for it, checked; a rebuilt
        import that breaks it leaves no double tick on any tab."""
        app = self.start([first, second, self.other])
        app.wait_for(re.escape(name) + r" ✓✓", timeout=180)
        time.sleep(1.0)
        self.assertEqual(tabs_named(app, name), 1, "one file, one tab: " + app.row(0).rstrip())
        # the other file shown and checked, then the first again: still one tab of it
        app.send_keys(NEXT_TAB)
        app.wait_for(r"C\.lean ✓✓", timeout=120)
        self.assertEqual(marks(app, [name]), (SEEN,), app.row(0).rstrip())
        self.assertEqual(tabs_named(app, name), 1, app.row(0).rstrip())
        # with the file's tab hidden, then shown: no tick once its import broke, at any moment
        self.break_import()
        self.no_tick_until_the_error(name)

    def test_one_file_through_a_symlinked_folder(self):
        """The file named by its real path and through a symbolic link to its folder."""
        b = self.importing_project()
        link = os.path.join(self.tmp, "link")
        os.symlink(self.proj, link)
        self.one_tab_for_two_spellings(b, os.path.join(link, "B.lean"), "B.lean")

    @unittest.skipUnless(os.path.realpath("/tmp") == "/private/tmp", "needs /tmp -> /private/tmp")
    def test_one_file_as_tmp_and_private_tmp(self):
        """The file named as `/private/tmp/…` and as `/tmp/…`."""
        b = self.importing_project()
        self.assertTrue(b.startswith("/private/tmp/"))
        self.one_tab_for_two_spellings(b, b[len("/private"):], "B.lean")

    def test_one_file_in_two_letter_cases(self):
        """`B.lean` and `b.lean` on a volume that ignores case: one tab, under the first name."""
        b = self.importing_project()
        other = os.path.join(self.proj, "b.lean")
        if not os.path.exists(other):
            self.skipTest("the volume distinguishes letter case")
        app = self.start([b, other, self.other])
        app.wait_for(r"B\.lean ✓✓", timeout=180)
        time.sleep(1.0)
        self.assertEqual(tabs_named(app, "B.lean") + tabs_named(app, "b.lean"), 1, app.row(0).rstrip())
        self.no_tick_after_the_import_broke("B.lean")

    @unittest.skipUnless(os.path.realpath("/tmp") == "/private/tmp", "needs /tmp -> /private/tmp")
    def test_session_saved_under_one_spelling_opened_under_the_other(self):
        """A session saved with the folder named `/tmp/…`, the app started again on the same file
        named `/private/tmp/…`: the file has one tab, and no tab keeps a double tick once its
        import broke."""
        b = self.importing_project()
        proj = self.proj[len("/private"):]
        env = {"IDEIL_SESSION": os.path.join(self.tmp, "sessions")}
        app = self.start([proj + "/A.lean", proj + "/B.lean"], env=env)
        app.wait_for(r"A\.lean ✓✓", timeout=180)
        app.send_keys(NEXT_TAB)
        app.wait_for(r"B\.lean ✓✓", timeout=120)
        app.send_keys("<C-q>")
        app.wait_exit(15)
        self.app = None
        app = self.start([b], env=env)
        app.wait_for(r"B\.lean ✓✓", timeout=180)
        time.sleep(1.5)
        self.assertEqual(tabs_named(app, "B.lean"), 1, "one file, one tab: " + app.row(0).rstrip())
        self.assertEqual(tabs_named(app, "A.lean"), 1, app.row(0).rstrip())
        self.no_tick_after_the_import_broke("B.lean")

    def seven_checked_tabs(self):
        """Seven files, six true and one false, each shown once until it is checked; the app, the
        tab names, and each tab's worker pids in the order the tabs were first shown."""
        self.write("lean-toolchain", TOOLCHAIN)
        files = [self.write("T%d.lean" % i, "theorem t%d : %d = %d := rfl\n" % (i, i, i)) for i in range(6)]
        files.append(self.write("Bad.lean", "theorem bad : 1 = 2 := rfl\n"))
        names = ["T%d.lean" % i for i in range(6)] + ["Bad.lean"]
        app = self.start(files)
        workers = []
        for i in range(7):
            app.wait_until(lambda x: marks(x, [names[i]])[0] in ("✓✓", "⊗2"),
                           "tab %d to be checked" % i, timeout=180)
            if names[i] == "Bad.lean":
                # The error count can arrive before the re-check. Hiding the tab then
                # leaves it unconfirmed until its next visit.
                toggle = "<F1>View: Toggle Status Bar Visibility<Enter>"
                app.send_keys(toggle)
                app.wait_for("check: skipped: error recovery", timeout=60)
                app.send_keys(toggle)
                app.wait_for(r"Bad\.lean ⊗2")
            now = app.engine_workers()
            workers.append([p for p in now if p not in sum(workers, [])])
            app.send_keys(NEXT_TAB)
        want = self.marks_with_shown(0)
        app.wait_until(lambda x: marks(x, names) == want, "every tab to show its mark", timeout=60)
        return app, names, workers

    def marks_with_shown(self, shown):
        """The marks of the seven tabs at rest with tab `shown` in front: the double tick on that
        tab when it is one of the six true files, the neutral mark on the other true files, and
        the error count on the false one wherever it is."""
        return tuple("✓✓" if i == shown else SEEN for i in range(6)) + ("⊗2",)

    def test_quick_tab_switches_leave_no_tab_checking(self):
        """Bursts of Next Tab with less time between the presses than a switch takes: at rest the
        tab in front holds its double tick, every other true file's tab the neutral mark, and none
        says "checking" with nothing checking it."""
        app, names, _ = self.seven_checked_tabs()
        shown = 0
        for burst, gap in ((2, 0.0), (3, 0.0), (7, 0.035), (7, 0.1), (14, 0.035)):
            for _ in range(burst):
                app.send_keys("<C-PgDn>")
                if gap:
                    time.sleep(gap)
            shown = (shown + burst) % 7
            want = self.marks_with_shown(shown)
            deadline = time.time() + 25
            while time.time() < deadline and marks(app, names) != want:
                time.sleep(0.1)
            self.assertEqual(marks(app, names), want,
                             "%d presses %d ms apart" % (burst, int(gap * 1000)))

    def test_killed_worker_of_a_hidden_tab_among_many(self):
        """Six hidden tabs; the worker of one is killed: its tab leaves the neutral mark (it says
        that no engine stands behind it) within 2.5 s, whatever the number of hidden tabs, and no
        other tab changes."""
        app, names, workers = self.seven_checked_tabs()
        for victim in (3, 5):
            self.assertEqual(len(workers[victim]), 1, workers)
            os.kill(workers[victim][0], signal.SIGKILL)
            t0 = time.time()
            while time.time() - t0 < 30 and marks(app, [names[victim]])[0] == SEEN:
                time.sleep(0.02)
            took = time.time() - t0
            self.assertEqual(marks(app, [names[victim]])[0], "?", app.row(0).rstrip())
            load_bound(self, took <= 2.5,
                       "the hidden tab %s kept its mark %.1f s after its worker was killed" % (names[victim], took))
        others = [n for i, n in enumerate(names) if i not in (3, 5)]
        self.assertEqual(marks(app, others), ("✓✓",) + (SEEN,) * 3 + ("⊗2",))

    def two_checked_tabs(self, a_text="def n : Nat := 1\ntheorem ta : n = 1 := rfl\n",
                         b_text="import A\ntheorem t : n = 1 := rfl\n", lakefile=TWO_LIBS):
        """A built project with `A.lean` and `B.lean`, both re-checked, `A` shown and `B` hidden."""
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", lakefile)
        a = self.write("A.lean", a_text)
        b = self.write("B.lean", b_text)
        self.assertEqual(self.build(), 0)
        app = self.start([b, a])
        app.wait_for(r"B\.lean ✓✓ ", timeout=180)
        app.send_keys(NEXT_TAB)
        app.wait_for(r"A\.lean ✓✓", timeout=120)
        self.assertEqual(marks(app, ["B.lean"]), (SEEN,))
        return app, a, b

    def test_toolchain_changed_under_a_shown_and_a_hidden_tab(self):
        """`lean-toolchain` rewritten to another toolchain: within 6 s neither the shown nor the
        hidden tab keeps the double tick, and a save of the shown tab does not bring it back."""
        app, a, b = self.two_checked_tabs()
        self.write("lean-toolchain", OTHER_TOOLCHAIN)
        t0 = time.time()
        while time.time() - t0 < 30 and "✓✓" in marks(app, ["A.lean", "B.lean"]):
            time.sleep(0.05)
        took = time.time() - t0
        self.assertNotIn("✓✓", marks(app, ["A.lean", "B.lean"]),
                         "a tab keeps the tick of the toolchain before: " + app.row(0).rstrip())
        load_bound(self, took <= 6.0, "the ticks of the toolchain before stayed %.1f s" % took)
        app.send_keys("<C-s>")
        for _, st in watch(app, ["A.lean", "B.lean"], 10):
            self.assertNotIn("✓✓", st, "a save brought the tick of the toolchain before back")

    def test_lakefile_option_that_changes_a_files_result(self):
        """An option added to the lakefile turns an accepted file into an error (`autoImplicit`
        off): the shown tab is checked again by itself and shows the error; the hidden one leaves
        the double tick and shows the error when shown."""
        text = "theorem t%s (x : α) : x = x := rfl\n"
        app, a, b = self.two_checked_tabs(a_text=text % "a", b_text=text % "b")
        self.write("lakefile.toml",
                   'name = "p"\ndefaultTargets = ["A", "B"]\n[[lean_lib]]\nname = "A"\n'
                   'leanOptions = { autoImplicit = false }\n[[lean_lib]]\nname = "B"\n'
                   'leanOptions = { autoImplicit = false }\n')
        app.wait_for(r"A\.lean ⊗\d", timeout=60)
        self.assertNotEqual(marks(app, ["B.lean"]), ("✓✓",), app.row(0).rstrip())
        app.send_keys(NEXT_TAB)
        app.wait_for(r"B\.lean ⊗\d", timeout=60)

    def test_lakefile_rewritten_with_its_size_and_time_kept(self):
        """The lakefile rewritten to a text of the same size, its modification time put back (as
        a copy that keeps times does): the option now makes the file an error, and the shown tab
        is checked again by itself."""
        lakefile = ('name = "p"\ndefaultTargets = ["A", "B"]\n[[lean_lib]]\nname = "A"\n'
                    'leanOptions = { autoImplicit = %s }\n[[lean_lib]]\nname = "B"\n'
                    'leanOptions = { autoImplicit = %s }\n')
        text = "theorem t%s (x : α) : x = x := rfl\n"
        app, a, b = self.two_checked_tabs(a_text=text % "a", b_text=text % "b",
                                          lakefile=lakefile % ("true ", "true "))
        path = os.path.join(self.proj, "lakefile.toml")
        st = os.stat(path)
        self.write("lakefile.toml", lakefile % ("false", "false"))
        os.utime(path, ns=(st.st_atime_ns, st.st_mtime_ns))
        self.assertEqual(os.stat(path).st_size, st.st_size)
        app.wait_for(r"A\.lean ⊗\d", timeout=60)
        self.assertNotEqual(marks(app, ["B.lean"]), ("✓✓",), app.row(0).rstrip())

    def test_lakefile_rewritten_with_its_size_and_time_kept_while_no_engine_runs(self):
        """The file needs `autoImplicit`, which the lakefile turns on; it is accepted and its tab
        closed, so no engine of the project runs. The lakefile is rewritten to turn it off, its size
        and modification time kept, and the file opened again: Lake's answer kept for the text
        before is not used, and the file shows its error, never the double tick."""
        lf = ('name = "p"\ndefaultTargets = ["A"]\n[[lean_lib]]\nname = "A"\n'
              'leanOptions = { autoImplicit = %s }\n')
        self.write("lean-toolchain", TOOLCHAIN)
        lakefile = self.write("lakefile.toml", lf % "true ")
        a = self.write("A.lean", "theorem ta (x : α) : x = x := rfl\n")
        loose = self.write("O.lean", "theorem o : 1 = 1 := rfl\n", root=os.path.join(self.tmp, "loose"))
        self.assertEqual(self.build(), 0)
        app = self.start([a, loose])
        app.wait_for(r"A\.lean ✓✓", timeout=180)
        app.send_keys("<C-w>")
        app.wait_until(lambda x: "A.lean" not in x.row(0), "A.lean closed", timeout=10)
        time.sleep(1.5)
        st = os.stat(lakefile)
        self.write("lakefile.toml", lf % "false")
        os.utime(lakefile, ns=(st.st_atime_ns, st.st_mtime_ns))
        self.assertEqual(os.stat(lakefile).st_size, st.st_size)
        self.assertNotEqual(self.build(), 0, "the rewritten lakefile makes the file an error")
        os.utime(lakefile, ns=(st.st_atime_ns, st.st_mtime_ns))
        time.sleep(3.0)
        app.send_keys("<C-p>")
        time.sleep(0.5)
        app.send_keys("A.lean")
        time.sleep(1.0)
        app.send_keys("<Enter>")
        end = time.time() + 60
        while time.time() < end:
            mark = marks(app, ["A.lean"])[0]
            self.assertNotEqual(mark, "✓✓", "a tick under settings that make the file an error")
            if re.match(r"⊗\d", mark or ""):
                return
            app.pump()
            time.sleep(0.05)
        self.fail("the file opened again never showed its error: " + app.row(0).rstrip())

    def import_rebuilt_while_away(self, engine, number=False, away="closed", cached=True):
        """`Main.lean` rests on `A.lean` and holds the double tick; it leaves the front, closed
        (`away="closed"`) or hidden behind a file outside the project (`"hidden"`), or it stays
        (`"shown"`, where the double tick must go in 20 s). Then `A` is
        changed and `lake build` runs in a terminal: the proof of `base` becomes `sorry`, or with
        `number` the definition `f` becomes 2, which makes `Main.lean` an error. Shown again,
        `Main.lean` says so: `[sorryAx]` or an error count, and no reading of the tab row in the
        next 8 s has the double tick. With `cached` Lake's artifact cache is on (a line of the
        lakefile), so its files of the build before are still there, unchanged. With
        `cached="terminal"` only the environment of the terminal turns it on, and both builds were
        made before: the last build takes `A` from the cache and removes its files from the build
        folder."""
        cache = os.path.join(self.tmp, "cache")
        env = dict(os.environ, LAKE_CACHE_DIR=cache, GIT_ALLOW_PROTOCOL="file")
        env.pop("LAKE_ARTIFACT_CACHE", None)
        if cached == "terminal":
            env["LAKE_ARTIFACT_CACHE"] = "true"
        if number:
            good, bad = "def f : Nat := 1\n", "def f : Nat := 2\n"
            text, wrong = "import A\n\ntheorem top : f = 1 := rfl\n\n#print axioms top\n", r"⊗\d"
        else:
            good, bad = ("theorem base (n : Nat) : n + 0 = n := %s\n" % p for p in ("by simp", "sorry"))
            text = "import A\n\ntheorem top (n : Nat) : n + 0 = n := base n\n\n#print axioms top\n"
            wrong = r"(K-|–|\?|⚠\d)"
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", 'name = "p"\ndefaultTargets = ["P"]\n'
                   + ("enableArtifactCache = true\n" if cached is True else "")
                   + '[[lean_lib]]\nname = "P"\nroots = ["A", "Main"]\n')
        self.write("A.lean", good)
        main = self.write("Main.lean", text)
        loose = self.write("O.lean", "theorem o : 1 = 1 := rfl\n", root=os.path.join(self.tmp, "loose"))

        def build():
            """The toolchain's `lake build` in a terminal; its return code."""
            return subprocess.run([self.lake, "build"], cwd=self.proj, env=env, capture_output=True,
                                  text=True, timeout=600).returncode

        if cached == "terminal":
            self.write("A.lean", bad)
            self.assertEqual(build(), 0)
            self.write("A.lean", good)
        self.assertEqual(build(), 0)
        app = self.start([main, loose], env={"IDEIL_ENGINE": engine, "LAKE_CACHE_DIR": cache,
                                             "LAKE_ARTIFACT_CACHE": None,
                                             "GIT_ALLOW_PROTOCOL": "file"})
        app.wait_for(r"Main\.lean ✓✓", timeout=180)
        if away == "closed":
            app.send_keys("<C-w>")
            app.wait_until(lambda x: "Main.lean" not in x.row(0), "Main.lean closed", timeout=10)
        elif away == "hidden":
            app.send_keys(NEXT_TAB)
            app.wait_for(r"O\.lean ✓✓", timeout=120)
        time.sleep(1.5)
        self.write("A.lean", bad)
        self.assertEqual(build() != 0, number, "lake build judges Main.lean over the new A")
        if cached == "terminal":
            self.assertFalse(os.path.exists(os.path.join(self.proj, ".lake/build/lib/lean/A.olean")),
                             "the build took A from the cache")
        if away == "closed":
            app.send_keys("<C-p>")
            time.sleep(0.5)
            app.send_keys("Main.lean")
            time.sleep(1.0)
            app.send_keys("<Enter>")
        elif away == "hidden":
            app.send_keys(NEXT_TAB)
        else:
            app.wait_until(lambda x: marks(x, ["Main.lean"])[0] != "✓✓",
                           "the double tick gone after the build", timeout=20)
        said, end = None, time.time() + 60
        while time.time() < end and (said is None or time.time() < said + 8):
            mark = marks(app, ["Main.lean"])[0] or ""
            self.assertNotEqual(mark, "✓✓", "a tick over a build that is gone: " + app.row(0).rstrip())
            if said is None and re.fullmatch(wrong, mark):
                said = time.time()
            time.sleep(0.05)
        self.assertIsNotNone(said, "Main.lean never showed what its import is now: "
                             + app.row(0).rstrip())
        if not number:
            app.send_keys("<F1>Lean: Toggle Infoview<Enter>")
            time.sleep(0.6)
            app.send_keys("<C-End>")
            app.wait_for(r"sorryAx", timeout=20)

    def test_import_from_the_cache_given_a_sorry_while_closed_supervised(self):
        """The supervised engine; the import's proof becomes `sorry`."""
        self.import_rebuilt_while_away("supervised")

    def test_import_from_the_cache_given_a_sorry_while_closed_embedded(self):
        """The embedded engine; the import's proof becomes `sorry`."""
        self.import_rebuilt_while_away("embedded")

    def test_import_from_the_cache_given_another_number_while_closed_supervised(self):
        """The supervised engine; Lake rejects the file."""
        self.import_rebuilt_while_away("supervised", number=True)

    def test_import_from_the_cache_given_another_number_while_closed_embedded(self):
        """The embedded engine; Lake rejects the file."""
        self.import_rebuilt_while_away("embedded", number=True)

    def test_import_from_the_cache_given_a_sorry_behind_a_loose_file_supervised(self):
        """The supervised engine; no tab is closed."""
        self.import_rebuilt_while_away("supervised", away="hidden")

    def test_import_from_the_cache_given_a_sorry_behind_a_loose_file_embedded(self):
        """The embedded engine, which leaves the project for the loose file; no tab is closed."""
        self.import_rebuilt_while_away("embedded", away="hidden")

    def test_import_taken_away_by_a_terminal_with_the_cache_while_closed_supervised(self):
        """The supervised engine; the editor's Lake has no cache of its own."""
        self.import_rebuilt_while_away("supervised", cached="terminal")

    def test_import_taken_away_by_a_terminal_with_the_cache_while_closed_embedded(self):
        """The embedded engine; the editor's Lake has no cache of its own."""
        self.import_rebuilt_while_away("embedded", cached="terminal")

    def test_import_taken_away_by_a_terminal_with_the_cache_while_shown_supervised(self):
        """The supervised engine; the tab stays in front."""
        self.import_rebuilt_while_away("supervised", away="shown", cached="terminal")

    def test_import_taken_away_by_a_terminal_with_the_cache_while_shown_embedded(self):
        """The embedded engine; the tab stays in front."""
        self.import_rebuilt_while_away("embedded", away="shown", cached="terminal")

    def test_import_without_the_cache_given_a_sorry_while_closed_supervised(self):
        """The supervised engine without the cache: the same steps, the same result."""
        self.import_rebuilt_while_away("supervised", cached=False)

    def test_import_without_the_cache_given_a_sorry_while_closed_embedded(self):
        """The embedded engine without the cache: the same steps, the same result."""
        self.import_rebuilt_while_away("embedded", cached=False)

    def import_moved(self, engine, name, into_package):
        """`Main.lean` rests on the module `name`, which moves between the project and a package by
        path: into the package with `into_package`, else out of it. Its proof becomes `sorry` with the
        move, and Lake leaves the compiled file of the old place where it is. `Main.lean`, opened after
        a build in a terminal, rests on `sorryAx` and gets no double tick. The two names that the tests
        give sort before and after the other modules of the project."""
        dep = os.path.join(self.tmp, "dep")
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lean-toolchain", TOOLCHAIN, root=dep)
        lakefile = ('name = "p"\ndefaultTargets = ["P"]\n\n[[require]]\nname = "dep"\npath = "../dep"\n'
                    '\n[[lean_lib]]\nname = "P"\nroots = ["Main", "Mid"]\n')
        own = '\n[[lean_lib]]\nname = "%s"\n' % name
        package = 'name = "dep"\n\n[[lean_lib]]\nname = "Apart"\n'
        proved = "theorem base (n : Nat) : n + 0 = n := by simp\n"
        env = dict(os.environ, GIT_ALLOW_PROTOCOL="file")

        def state(in_package, text):
            """The module in the package or in the project, with this text, built."""
            old, new = (self.proj, dep) if in_package else (dep, self.proj)
            if os.path.exists(os.path.join(old, name + ".lean")):
                os.unlink(os.path.join(old, name + ".lean"))
            self.write(name + ".lean", text, root=new)
            self.write("lakefile.toml", lakefile + ("" if in_package else own))
            self.write("lakefile.toml", package + (own if in_package else ""), root=dep)
            r = subprocess.run([self.lake, "build"], cwd=self.proj, env=env, capture_output=True,
                               text=True, timeout=600)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

        self.write("Apart.lean", "def apart := 1\n", root=dep)
        # (Lake gives the package of a module that is imported a place on the path)
        self.write("Mid.lean", "import %s\n" % name + ("" if into_package else "import Apart\n"))
        main = self.write("Main.lean", "import Mid\n\ntheorem top (n : Nat) : n + 0 = n := base n\n\n"
                          "#print axioms top\n")
        state(not into_package, proved)
        state(into_package, proved.replace("by simp", "sorry"))
        for d in (self.proj, dep):
            self.assertTrue(os.path.exists(os.path.join(d, ".lake/build/lib/lean", name + ".olean")), d)
        # (the row of tabs, which has the marks, needs two)
        app = self.start([main, os.path.join(self.proj, "Mid.lean")],
                         env={"IDEIL_ENGINE": engine, "LAKE_ARTIFACT_CACHE": None,
                              "GIT_ALLOW_PROTOCOL": "file"})
        said, end = None, time.time() + 90
        while time.time() < end and (said is None or time.time() < said + 5):
            mark = marks(app, ["Main.lean"])[0] or ""
            self.assertNotEqual(mark, "✓✓", "a tick over the old file: " + app.row(0).rstrip())
            if said is None and re.fullmatch(r"(K-|–|\?|⚠\d)", mark):
                said = time.time()
            time.sleep(0.05)
        self.assertIsNotNone(said, "no result: " + app.row(0).rstrip())
        app.send_keys("<F1>Lean: Toggle Infoview<Enter>")
        time.sleep(0.6)
        app.send_keys("<C-End>")
        app.wait_for(r"sorryAx", timeout=20)

    def import_written_later(self, engine, gone):
        """`Main.lean` has the double tick and imports nothing of the project. Then it gets an import,
        saved by another program, of a module whose old compiled file proves `base`. With `gone` the
        module was taken away from the project, and Lean's own server says that it is unknown. Else
        it moved to a package by path, where its proof is `sorry`. The tab gets no double tick."""
        dep = os.path.join(self.tmp, "dep")
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lean-toolchain", TOOLCHAIN, root=dep)
        lakefile = ('name = "p"\ndefaultTargets = ["P"]\n\n[[require]]\nname = "dep"\npath = "../dep"\n'
                    '\n[[lean_lib]]\nname = "P"\nroots = ["Main"]\n')
        own = '\n[[lean_lib]]\nname = "Aaa"\n'
        package = 'name = "dep"\n'
        self.write("Aaa.lean", "theorem base (n : Nat) : n + 0 = n := by simp\n")
        main = self.write("Main.lean", "theorem fine : 1 = 1 := rfl\n")
        self.write("lakefile.toml", lakefile + own)
        self.write("lakefile.toml", package, root=dep)

        def build(*what):
            """`lake build` in a terminal."""
            r = subprocess.run([self.lake, "build", *what], cwd=self.proj, capture_output=True,
                               env=dict(os.environ, GIT_ALLOW_PROTOCOL="file"), text=True, timeout=600)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

        build("Aaa", "P")
        os.unlink(os.path.join(self.proj, "Aaa.lean"))
        self.write("lakefile.toml", lakefile)
        if not gone:
            self.write("Aaa.lean", "theorem base (n : Nat) : n + 0 = n := sorry\n", root=dep)
            self.write("lakefile.toml", package + own, root=dep)
            build("Aaa")
        build("P")
        app = self.start([main, self.write("Z.lean", "")],
                         env={"IDEIL_ENGINE": engine, "LAKE_ARTIFACT_CACHE": None,
                              "GIT_ALLOW_PROTOCOL": "file"})
        app.wait_for(r"Main\.lean ✓✓", timeout=120)
        self.write("Main.lean", "import Aaa\n\ntheorem top (n : Nat) : n + 0 = n := base n\n")
        app.wait_for(r"theorem top", timeout=20)
        said, end = None, time.time() + 60
        while time.time() < end and (said is None or time.time() < said + 6):
            mark = marks(app, ["Main.lean"])[0] or ""
            if said is None and mark not in ("", "✓✓", "✓", "⟳"):
                said = time.time()
            if said is not None:
                self.assertNotEqual(mark, "✓✓", "a tick over the old file: " + app.row(0).rstrip())
            time.sleep(0.05)
        self.assertNotEqual(marks(app, ["Main.lean"])[0], "✓✓", app.row(0).rstrip())
        self.assertIsNotNone(said, "no result: " + app.row(0).rstrip())

    def test_import_written_later_of_a_module_that_moved_supervised(self):
        """The supervised engine; the module is in a package now."""
        self.import_written_later("supervised", False)

    def test_import_written_later_of_a_module_that_moved_embedded(self):
        """The embedded engine; the module is in a package now."""
        self.import_written_later("embedded", False)

    def test_import_written_later_of_a_module_taken_away_supervised(self):
        """The supervised engine; the module has no source."""
        self.import_written_later("supervised", True)

    def test_import_written_later_of_a_module_taken_away_embedded(self):
        """The embedded engine; the module has no source."""
        self.import_written_later("embedded", True)

    def test_import_moved_into_a_package_first_name_supervised(self):
        """The supervised engine; the name sorts before the others."""
        self.import_moved("supervised", "Base", True)

    def test_import_moved_into_a_package_first_name_embedded(self):
        """The embedded engine; the name sorts before the others."""
        self.import_moved("embedded", "Base", True)

    def test_import_moved_into_a_package_last_name_supervised(self):
        """The supervised engine; the name sorts after the others."""
        self.import_moved("supervised", "Zero", True)

    def test_import_moved_into_a_package_last_name_embedded(self):
        """The embedded engine; the name sorts after the others."""
        self.import_moved("embedded", "Zero", True)

    def test_import_moved_out_of_a_package_first_name_supervised(self):
        """The supervised engine; the name sorts before the others."""
        self.import_moved("supervised", "Aaa", False)

    def test_import_moved_out_of_a_package_first_name_embedded(self):
        """The embedded engine; the name sorts before the others."""
        self.import_moved("embedded", "Aaa", False)

    def test_import_moved_out_of_a_package_last_name_supervised(self):
        """The supervised engine; the name sorts after the others."""
        self.import_moved("supervised", "Zero", False)

    def test_import_moved_out_of_a_package_last_name_embedded(self):
        """The embedded engine; the name sorts after the others."""
        self.import_moved("embedded", "Zero", False)

    def edited_import_project(self, in_package=False):
        """A project whose `Main.lean` rests on `A.lean`, which is a module of its own or of a package
        by path, and imports `B.lean`; built. Lake's artifact cache is off. The result is the path of
        `Main.lean` and that of `A.lean`."""
        dep = os.path.join(self.tmp, "dep")
        self.write("lean-toolchain", TOOLCHAIN)
        lakefile = 'name = "p"\ndefaultTargets = ["P"]\n'
        if in_package:
            self.write("lean-toolchain", TOOLCHAIN, root=dep)
            self.write("lakefile.toml", 'name = "dep"\n\n[[lean_lib]]\nname = "A"\n', root=dep)
            lakefile += '\n[[require]]\nname = "dep"\npath = "../dep"\n'
        roots = '"Main", "B"' + ("" if in_package else ', "A"')
        self.write("lakefile.toml", lakefile + '\n[[lean_lib]]\nname = "P"\nroots = [%s]\n' % roots)
        a = self.write("A.lean", "theorem base (n : Nat) : n + 0 = n := by simp\n",
                       root=dep if in_package else None)
        self.write("B.lean", "def b : Nat := 1\n")
        main = self.write("Main.lean", "import A\nimport B\n\n"
                          "theorem top (n : Nat) : n + 0 = n := base n\n\n#print axioms top\n")
        self.lake_build()
        return main, a

    def lake_build(self, *what):
        """`lake build` in a terminal without the artifact cache."""
        env = dict(os.environ, GIT_ALLOW_PROTOCOL="file")
        env.pop("LAKE_ARTIFACT_CACHE", None)
        r = subprocess.run([self.lake, "build", *what], cwd=self.proj, env=env, capture_output=True,
                           text=True, timeout=600)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def no_tick_and_not_built(self, app, never=("✓✓",)):
        """`Main.lean` says that it has no answer of Lake (`L?`), and no reading before that or in
        the next 5 s has a mark of `never`."""
        said, end = None, time.time() + 60
        while time.time() < end and (said is None or time.time() < said + 5):
            mark = marks(app, ["Main.lean"])[0] or ""
            self.assertNotIn(mark, never, "a tick over an import that is not built: "
                             + app.row(0).rstrip())
            if said is None and mark == "L?":
                said = time.time()
            time.sleep(0.03)
        self.assertIsNotNone(said, "Main.lean never said that its import is not built: "
                             + app.row(0).rstrip())

    def reopened_reads_as_checking(self, engine):
        """Nothing changed since `Main.lean` was closed. When it is opened again, its engine starts
        from the kept answer and Lake is asked behind it. Until the double tick is back, the tab
        only says that the check runs: no error, no question mark and no tick before."""
        main, _ = self.edited_import_project()
        loose = self.write("O.lean", "theorem o : 1 = 1 := rfl\n",
                           root=os.path.join(self.tmp, "loose"))
        app = self.start([main, loose], env={"IDEIL_ENGINE": engine, "LAKE_ARTIFACT_CACHE": None,
                                             "GIT_ALLOW_PROTOCOL": "file"})
        app.wait_for(r"Main\.lean ✓✓", timeout=120)
        app.send_keys("<C-w>")
        app.wait_until(lambda x: "Main.lean" not in x.row(0), "Main.lean closed", timeout=10)
        self.open_main(app)
        seen, end = [], time.time() + 60
        while time.time() < end and "✓✓" not in seen:
            mark = marks(app, ["Main.lean"])[0]
            if mark and mark not in seen:
                seen.append(mark)
            time.sleep(0.02)
        self.assertEqual([m for m in seen if m not in ("⟳", "K⟳", "–")], ["✓✓"], str(seen))

    def open_main(self, app):
        """`Main.lean` is opened with quick open."""
        app.send_keys("<C-p>")
        time.sleep(0.5)
        app.send_keys("Main.lean")
        time.sleep(1.0)
        app.send_keys("<Enter>")

    def test_reopened_file_reads_as_checking_until_lake_answers_supervised(self):
        """The supervised engine."""
        self.reopened_reads_as_checking("supervised")

    def test_reopened_file_reads_as_checking_until_lake_answers_embedded(self):
        """The embedded engine."""
        self.reopened_reads_as_checking("embedded")

    def ticked_over_a_linked_toolchain(self, engine):
        """The folder of elan's toolchains is a link, as when they are on another disk. Lake names the
        library of the toolchain by its physical path. A file of a built project has its double tick,
        and the double tick goes away when an import is edited, not built, and the file opened again."""
        b = self.importing_project()
        a = os.path.join(self.proj, "A.lean")
        elan = os.path.join(self.tmp, "elan")
        os.makedirs(elan)
        real = os.path.join(os.environ.get("ELAN_HOME") or os.path.expanduser("~/.elan"), "toolchains")
        os.symlink(os.path.realpath(real), os.path.join(elan, "toolchains"))
        app = self.start([b, self.other], env={"IDEIL_ENGINE": engine, "LAKE_ARTIFACT_CACHE": None,
                                               "GIT_ALLOW_PROTOCOL": "file", "ELAN_HOME": elan,
                                               "LEAN_SYSROOT": None})
        app.wait_for(r"B\.lean ✓✓", timeout=120)
        close_shown(app, "B.lean")
        with open(a, "w") as f:
            f.write("def n : Nat := 2\n")
        quick_open(app, "B.lean")
        app.wait_for(r"B\.lean L\?", timeout=120)

    def test_file_over_a_linked_toolchain_supervised(self):
        """The supervised engine."""
        self.ticked_over_a_linked_toolchain("supervised")

    def test_file_over_a_linked_toolchain_embedded(self):
        """The embedded engine."""
        self.ticked_over_a_linked_toolchain("embedded")

    def import_edited_not_built(self, engine, in_package=False, away="closed"):
        """`Main.lean` has the double tick, and its tab is closed or hidden behind a file outside the
        project. Another program gives the proof in `A.lean` a `sorry`, and nobody builds it. When
        `Main.lean` is opened or shown again, an engine starts for it, and it has no double tick."""
        main, a = self.edited_import_project(in_package)
        loose = self.write("O.lean", "theorem o : 1 = 1 := rfl\n",
                           root=os.path.join(self.tmp, "loose"))
        app = self.start([main, loose], env={"IDEIL_ENGINE": engine, "LAKE_ARTIFACT_CACHE": None,
                                             "GIT_ALLOW_PROTOCOL": "file"})
        app.wait_for(r"Main\.lean ✓✓", timeout=120)
        if away == "closed":
            app.send_keys("<C-w>")
            app.wait_until(lambda x: "Main.lean" not in x.row(0), "Main.lean closed", timeout=10)
        else:
            app.send_keys(NEXT_TAB)
            app.wait_for(r"O\.lean ✓✓", timeout=120)
        time.sleep(1.5)
        with open(a, "w") as f:
            f.write("theorem base (n : Nat) : n + 0 = n := sorry\n")
        if away == "closed":
            self.open_main(app)
        else:
            app.send_keys(NEXT_TAB)
        self.no_tick_and_not_built(app)
        # the build makes it a file that rests on `sorry`
        self.lake_build()
        app.wait_until(lambda x: re.fullmatch(r"(K-|–|\?|⚠\d)", marks(x, ["Main.lean"])[0] or ""),
                       "the result over the new build", timeout=60)

    def test_import_edited_and_not_built_while_closed_supervised(self):
        """The supervised engine; the import is in the project."""
        self.import_edited_not_built("supervised")

    def test_import_edited_and_not_built_while_closed_embedded(self):
        """The embedded engine; the import is in the project."""
        self.import_edited_not_built("embedded")

    def test_import_in_a_package_edited_and_not_built_while_closed_supervised(self):
        """The supervised engine; the import is in a package by path."""
        self.import_edited_not_built("supervised", in_package=True)

    def test_import_in_a_package_edited_and_not_built_while_closed_embedded(self):
        """The embedded engine; the import is in a package by path."""
        self.import_edited_not_built("embedded", in_package=True)

    def test_import_edited_and_not_built_behind_a_loose_file_embedded(self):
        """The embedded engine, which leaves the project for the loose file; no tab is closed."""
        self.import_edited_not_built("embedded", away="hidden")

    def import_edited_beside_a_rebuilt_one(self, engine):
        """`Main.lean` stays in front with its double tick. `A.lean` gets a `sorry` that nobody
        builds. Then another import is built again in a terminal, so the engine imports again: from
        then on the tab has no double tick."""
        main, a = self.edited_import_project()
        app = self.start([main, self.write("Z.lean", "")],
                         env={"IDEIL_ENGINE": engine, "LAKE_ARTIFACT_CACHE": None,
                              "GIT_ALLOW_PROTOCOL": "file"})
        app.wait_for(r"Main\.lean ✓✓", timeout=120)
        with open(a, "w") as f:
            f.write("theorem base (n : Nat) : n + 0 = n := sorry\n")
        self.write("B.lean", "def b : Nat := 2\n")
        self.lake_build("B")
        app.wait_until(lambda x: marks(x, ["Main.lean"])[0] != "✓✓",
                       "the double tick gone after the build", timeout=30)
        self.no_tick_and_not_built(app)

    def test_import_edited_beside_a_rebuilt_one_supervised(self):
        """The supervised engine."""
        self.import_edited_beside_a_rebuilt_one("supervised")

    def test_import_edited_beside_a_rebuilt_one_embedded(self):
        """The embedded engine."""
        self.import_edited_beside_a_rebuilt_one("embedded")

    def import_built_while_typing_above(self, engine, what):
        """`Main.lean` has its double tick. It imports `Mid`, whose theorem is proved by a macro of
        `A`. The macro gets a `sorry`, and a terminal builds `A`, but not `Mid`, while a comment, empty
        lines, or an import that is undone again (`what`) are typed above the import of `Mid`. The
        header names the same module as before, and the engine imports it again. After a save there
        is no double tick: Lake would build `Mid` again."""
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", 'name = "p"\ndefaultTargets = ["P"]\n\n[[lean_lib]]\nname = "P"\n'
                   'roots = ["Main", "Mid", "A"]\n')
        macro = 'macro "trick" : tactic => `(tactic| %s)\n'
        self.write("A.lean", macro % "simp")
        self.write("Mid.lean", "import A\n\ntheorem mid (n : Nat) : n + 0 = n := by trick\n")
        main = self.write("Main.lean", "import Mid\n\ntheorem top (n : Nat) : n + 0 = n := mid n\n")
        self.lake_build()
        app = self.start([main, self.write("Z.lean", "")],
                         env={"IDEIL_ENGINE": engine, "LAKE_ARTIFACT_CACHE": None,
                              "GIT_ALLOW_PROTOCOL": "file"})
        app.wait_for(r"Main\.lean ✓✓", timeout=120)
        self.write("A.lean", macro % "sorry")
        env = dict(os.environ, GIT_ALLOW_PROTOCOL="file")
        env.pop("LAKE_ARTIFACT_CACHE", None)
        key = "<Enter>" if what == "lines" else "x"
        # (on a line of its own, so that `import Mid` is in the header all the time)
        app.send_keys("<C-Home><Enter><C-Home>")
        app.send_keys({"comment": "-- ", "lines": "<Enter>", "undone": "import Std.Data.HashMap -- "}[what])
        build = subprocess.Popen([self.lake, "build", "A"], cwd=self.proj, env=env,
                                 stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        # (a key each 0.1 s: no question about the inputs runs before the typing ends)
        while build.poll() is None:
            app.send_keys(key)
            time.sleep(0.1)
        self.assertEqual(build.returncode, 0)
        app.send_keys(key)
        if what == "undone":
            for _ in range(400):
                app.pump()
                if "HashMap" not in app.text():
                    break
                app.send_keys("<C-z>")
                time.sleep(0.02)
            self.assertNotIn("HashMap", app.text())
        app.wait_until(lambda x: marks(x, ["Main.lean"])[0] != "✓✓", "the tick gone", timeout=10)
        app.send_keys("<C-s>")
        self.no_tick_and_not_built(app)

    def test_import_built_while_a_comment_is_typed_above_supervised(self):
        """The supervised engine."""
        self.import_built_while_typing_above("supervised", "comment")

    def test_import_built_while_a_comment_is_typed_above_embedded(self):
        """The embedded engine."""
        self.import_built_while_typing_above("embedded", "comment")

    def test_import_built_while_empty_lines_are_typed_above_supervised(self):
        """The supervised engine."""
        self.import_built_while_typing_above("supervised", "lines")

    def test_import_built_while_empty_lines_are_typed_above_embedded(self):
        """The embedded engine."""
        self.import_built_while_typing_above("embedded", "lines")

    def test_import_built_while_another_is_typed_and_undone_supervised(self):
        """The supervised engine, which starts a new worker for each header."""
        self.import_built_while_typing_above("supervised", "undone")

    def test_import_built_while_another_is_typed_and_undone_embedded(self):
        """The embedded engine, which imports again in the same process."""
        self.import_built_while_typing_above("embedded", "undone")

    def import_typed(self, engine, state):
        """`Main.lean` is open with its double tick and imports nothing. The compiled file of `A` proves
        `base`, and Lake would not import it: the source of `A` has a `sorry` that nobody built
        (`"edited"`), or it moved from a package by path into the project with a `sorry` and is not
        built there (`"moved"`), or it was taken away from a package that has a build folder of its
        own (`"gone"`), or no library has it any more, and its source was edited (`"dropped"`).
        `import A` is typed and saved: no double tick, and the tab says that Lake has
        no answer."""
        dep = os.path.join(self.tmp, "dep")
        proved = "theorem base (n : Nat) : n + 0 = n := by simp\n"
        in_package = state in ("moved", "gone")
        for root in (self.proj, dep):
            self.write("lean-toolchain", TOOLCHAIN, root=root)

        def settle(in_dep, text, libs):
            """`A` in the package or in the project with this text (`None`: nowhere)."""
            for root in (self.proj, dep):
                if os.path.exists(os.path.join(root, "A.lean")):
                    os.unlink(os.path.join(root, "A.lean"))
            if text is not None:
                self.write("A.lean", text, root=dep if in_dep else None)
            own = '\n[[lean_lib]]\nname = "A"\n'
            self.write("lakefile.toml", 'name = "p"\ndefaultTargets = ["P"]\n\n[[require]]\n'
                       'name = "dep"\npath = "../dep"\n\n[[lean_lib]]\nname = "P"\nroots = ["Main"]\n'
                       + (own if libs == "project" else ""))
            self.write("lakefile.toml", 'name = "dep"\n' + ('buildDir = "out"\n' if state == "gone" else "")
                       + '\n[[lean_lib]]\nname = "Apart"\n' + (own if libs == "package" else ""), root=dep)

        self.write("Apart.lean", "def apart := 1\n", root=dep)
        main = self.write("Main.lean", "import Apart\n\ntheorem fine : 1 = 1 := by omega\n")
        settle(in_package, proved, "package" if in_package else "project")
        self.lake_build()
        self.lake_build("A")
        if state == "moved":
            settle(False, proved.replace("by simp", "sorry"), "project")
        elif state == "gone":
            settle(False, None, None)
        elif state == "dropped":
            settle(False, proved.replace("by simp", "sorry"), None)
        app = self.start([main, self.write("Z.lean", "")],
                         env={"IDEIL_ENGINE": engine, "LAKE_ARTIFACT_CACHE": None,
                              "GIT_ALLOW_PROTOCOL": "file"})
        app.wait_for(r"Main\.lean ✓✓", timeout=120)
        if state == "edited":
            # (the lakefiles stay as they are: a change of them opens the file again)
            self.write("A.lean", proved.replace("by simp", "sorry"))
        app.send_keys("<C-Home>")
        app.send_keys("import A<Enter>")
        time.sleep(0.5)
        app.send_keys("<C-End><Enter>")
        app.send_keys("theorem top (n : Nat) : n + 0 = n := base n<Enter>")
        app.wait_until(lambda x: marks(x, ["Main.lean"])[0] != "✓✓", "the tick gone", timeout=10)
        time.sleep(1.0)
        app.send_keys("<C-s>")
        self.no_tick_and_not_built(app)

    def test_import_typed_of_a_module_not_built_supervised(self):
        """The supervised engine; the module was edited after its build."""
        self.import_typed("supervised", "edited")

    def test_import_typed_of_a_module_not_built_embedded(self):
        """The embedded engine; the module was edited after its build."""
        self.import_typed("embedded", "edited")

    def test_import_typed_of_a_module_moved_and_not_built_supervised(self):
        """The supervised engine; only the package has a compiled file."""
        self.import_typed("supervised", "moved")

    def test_import_typed_of_a_module_moved_and_not_built_embedded(self):
        """The embedded engine; only the package has a compiled file."""
        self.import_typed("embedded", "moved")

    def test_import_typed_of_a_module_gone_from_another_build_folder_supervised(self):
        """The supervised engine; the old file is not in the default folder."""
        self.import_typed("supervised", "gone")

    def test_import_typed_of_a_module_gone_from_another_build_folder_embedded(self):
        """The embedded engine; the old file is not in the default folder."""
        self.import_typed("embedded", "gone")

    def test_import_typed_of_a_module_that_no_library_has_supervised(self):
        """The supervised engine; the edited source is there, and Lake says nothing about it."""
        self.import_typed("supervised", "dropped")

    def test_import_typed_of_a_module_that_no_library_has_embedded(self):
        """The embedded engine; the edited source is there, and Lake says nothing about it."""
        self.import_typed("embedded", "dropped")

    def private_import_that_no_library_has(self, engine):
        """All files have a `module` header. `Main.lean` imports `Mid`, which imports `A` for itself.
        `Main.lean` gets the mark of a checked file with such a header, `K-`. Then `A` is taken out
        of the library, its source gets a `sorry`, and Lake builds `Mid` again over the old compiled
        file of `A`. Neither mark comes back, and the tab says that Lake has no answer."""
        def lakefile(roots):
            """The lakefile of a library with these roots."""
            return 'name = "p"\ndefaultTargets = ["P"]\n\n[[lean_lib]]\nname = "P"\nroots = [%s]\n' % roots
        proved = "module\n\npublic theorem base (n : Nat) : n + 0 = n := by simp\n"
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", lakefile('"A", "Mid", "Main"'))
        self.write("A.lean", proved)
        self.write("Mid.lean", "module\nimport A\n\npublic theorem mid (n : Nat) : n + 0 = n := base n\n")
        main = self.write("Main.lean", "module\nimport Mid\n\ntheorem top (n : Nat) : n + 0 = n := mid n\n")
        self.lake_build()
        loose = self.write("O.lean", "theorem o : 1 = 1 := rfl\n",
                           root=os.path.join(self.tmp, "loose"))
        app = self.start([main, loose], env={"IDEIL_ENGINE": engine, "LAKE_ARTIFACT_CACHE": None})
        app.wait_for(r"Main\.lean K-", timeout=120)
        app.send_keys("<C-w>")
        app.wait_until(lambda x: "Main.lean" not in x.row(0), "Main.lean closed", timeout=10)
        self.write("A.lean", proved.replace("by simp", "sorry"))
        self.write("lakefile.toml", lakefile('"Mid", "Main"'))
        self.lake_build()
        self.open_main(app)
        self.no_tick_and_not_built(app, never=("✓✓", "K-"))

    def test_private_import_that_no_library_has_supervised(self):
        """The supervised engine."""
        self.private_import_that_no_library_has("supervised")

    def test_private_import_that_no_library_has_embedded(self):
        """The embedded engine."""
        self.private_import_that_no_library_has("embedded")

    def compiled_files_exchanged(self, engine):
        """The project has two build folders for two states of `A.lean`, one with a proof and one with
        a `sorry`, both older than the start of the program. During the check of `Main.lean`, the
        second takes the place of the first, with its source. Lake takes all as built. The tab ends
        without a double tick, because a build of now gives `sorryAx`."""
        proved = "theorem base (n : Nat) : n + 0 = n := by simp\n"
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", 'name = "p"\ndefaultTargets = ["P"]\n\n[[lean_lib]]\nname = "P"\n'
                                    'roots = ["A", "Main"]\n')
        main = self.write("Main.lean", "import A\n\n#eval IO.sleep 8000\n\n"
                                       "theorem top (n : Nat) : n + 0 = n := base n\n")
        self.write("A.lean", proved.replace("by simp", "sorry"))
        self.lake_build()
        lake = os.path.join(self.proj, ".lake")
        os.rename(lake, lake + "-two")
        self.write("A.lean", proved)
        self.lake_build()
        loose = self.write("O.lean", "theorem o : 1 = 1 := rfl\n",
                           root=os.path.join(self.tmp, "loose"))
        app = self.start([main, loose], env={"IDEIL_ENGINE": engine, "LAKE_ARTIFACT_CACHE": None})
        time.sleep(4)
        self.assertNotIn("✓", marks(app, ["Main.lean"])[0] or "")
        os.rename(lake, lake + "-one")
        os.rename(lake + "-two", lake)
        self.write("A.lean", proved.replace("by simp", "sorry"))
        end = time.time() + 45
        while time.time() < end:
            self.assertNotEqual(marks(app, ["Main.lean"])[0], "✓✓", app.text())
            time.sleep(0.05)

    def test_compiled_files_exchanged_during_the_check_supervised(self):
        """The supervised engine."""
        self.compiled_files_exchanged("supervised")

    def test_compiled_files_exchanged_during_the_check_embedded(self):
        """The embedded engine."""
        self.compiled_files_exchanged("embedded")

    def typed_while_the_check_ends(self, engine):
        """A comment is typed at the end of the file from before the first check is over until after
        Lake's answer about its import, and then the file is saved. The import stays the same. The tab
        gets its double tick."""
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", 'name = "p"\ndefaultTargets = ["P"]\n\n[[lean_lib]]\nname = "P"\n'
                                    'roots = ["A", "Main"]\n')
        self.write("A.lean", "theorem base (n : Nat) : n + 0 = n := by simp\n")
        main = self.write("Main.lean", "import A\n\ntheorem top (n : Nat) : n + 0 = n := base n\n")
        other = self.write("O.lean", "theorem o : 1 = 1 := rfl\n", root=os.path.join(self.tmp, "loose"))
        self.lake_build()
        app = self.start([main, other], env={"IDEIL_ENGINE": engine, "LAKE_ARTIFACT_CACHE": None})
        app.wait_for(r"1 +import A", timeout=30)
        app.send_keys("<C-End><Enter>-- ")
        for k in range(150):
            app.send_keys("x" if k % 7 else " ")
            time.sleep(0.02 + 0.01 * (k % 9))
        app.send_keys("<C-s>")
        app.wait_until(lambda x: marks(x, ["Main.lean"])[0] == "✓✓", "the double tick", timeout=60)

    def test_typed_while_the_check_ends_supervised(self):
        """The supervised engine."""
        self.typed_while_the_check_ends("supervised")

    def test_typed_while_the_check_ends_embedded(self):
        """The embedded engine."""
        self.typed_while_the_check_ends("embedded")

    def import_moved_out_from_the_cache(self, engine):
        """With Lake's artifact cache on, the module `Base` was built in a package by path, and then
        moved into the project with another text and built there. Lake leaves its record of the first
        build. `Main.lean`, which rests on it, gets its double tick and keeps it: the tab is not
        checked again and again."""
        dep = os.path.join(self.tmp, "dep")
        on = "enableArtifactCache = true\n"
        own = '\n[[lean_lib]]\nname = "Base"\n'
        lakefile = ('name = "p"\ndefaultTargets = ["P"]\n' + on + '\n[[require]]\nname = "dep"\n'
                    'path = "../dep"\n\n[[lean_lib]]\nname = "P"\nroots = ["Main", "Mid"]\n')
        package = 'name = "dep"\n' + on + '\n[[lean_lib]]\nname = "Apart"\n'
        env = dict(os.environ, GIT_ALLOW_PROTOCOL="file", LAKE_CACHE_DIR=os.path.join(self.tmp, "cache"))
        env.pop("LAKE_ARTIFACT_CACHE", None)
        for root in (self.proj, dep):
            self.write("lean-toolchain", TOOLCHAIN, root=root)
        self.write("Apart.lean", "def apart := 1\n", root=dep)
        self.write("Mid.lean", "import Base\nimport Apart\n")
        main = self.write("Main.lean", "import Mid\n\ntheorem top (n : Nat) : n + 0 = n := base n\n")
        for in_package, proof in ((True, "by simp"), (False, "by rfl")):
            old, new = (self.proj, dep) if in_package else (dep, self.proj)
            if os.path.exists(os.path.join(old, "Base.lean")):
                os.unlink(os.path.join(old, "Base.lean"))
            self.write("Base.lean", "theorem base (n : Nat) : n + 0 = n := %s\n" % proof, root=new)
            self.write("lakefile.toml", lakefile + ("" if in_package else own))
            self.write("lakefile.toml", package + (own if in_package else ""), root=dep)
            r = subprocess.run([self.lake, "build"], cwd=self.proj, env=env, capture_output=True,
                               text=True, timeout=600)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        for d in (self.proj, dep):
            self.assertTrue(os.path.exists(os.path.join(d, ".lake/build/lib/lean/Base.trace")), d)
        app = self.start([main, self.write("Z.lean", "")],
                         env={"IDEIL_ENGINE": engine, "LAKE_ARTIFACT_CACHE": None,
                              "LAKE_CACHE_DIR": env["LAKE_CACHE_DIR"], "GIT_ALLOW_PROTOCOL": "file"})
        app.wait_for(r"Main\.lean ✓✓", timeout=120)
        self.assertEqual({m for _, (m,) in watch(app, ["Main.lean"], 8)}, {"✓✓"})

    def test_import_moved_out_of_a_package_from_the_cache_supervised(self):
        """The supervised engine."""
        self.import_moved_out_from_the_cache("supervised")

    def test_import_moved_out_of_a_package_from_the_cache_embedded(self):
        """The embedded engine."""
        self.import_moved_out_from_the_cache("embedded")

    def import_from_the_future(self, engine):
        """The compiled file of an import has a modification time in the future, so each import of it
        looks like one that a build can have changed. The tab is checked a few times, then it says
        that it is not confirmed. It gets no double tick, and no more checks."""
        main, _ = self.edited_import_project()
        olean = os.path.join(self.proj, ".lake/build/lib/lean/B.olean")
        future = time.time() + 400000
        os.utime(olean, (future, future))
        app = self.start([main, self.write("Z.lean", "")],
                         env={"IDEIL_ENGINE": engine, "IDEIL_STATUS_BAR": "on",
                              "LAKE_ARTIFACT_CACHE": None, "GIT_ALLOW_PROTOCOL": "file"}, cols=250)
        app.wait_for(r"not confirmed: the compiled files of B", timeout=120)
        seen = watch(app, ["Main.lean"], 10)
        self.assertEqual(len(seen), 1, "the tab is checked again and again: %s" % seen)
        self.assertNotIn(seen[0][1][0], ("✓✓", "✓", "⟳"))

    def test_import_from_the_future_supervised(self):
        """The supervised engine."""
        self.import_from_the_future("supervised")

    def test_import_from_the_future_embedded(self):
        """The embedded engine."""
        self.import_from_the_future("embedded")

    def test_hidden_tab_written_again_with_the_same_text(self):
        """A re-checked tab hidden, its file written again with the very same text (a new
        modification time): shown again, it is re-checked as after an open. It has no double tick
        at any reading before that re-check runs (`K⟳`), and the double tick after it; a save keeps
        it."""
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", 'name = "p"\ndefaultTargets = ["B", "C"]\n[[lean_lib]]\n'
                   'name = "B"\n[[lean_lib]]\nname = "C"\n')
        btext = "theorem t : 1 + 1 = 2 := rfl\n"
        b = self.write("B.lean", btext)
        c = self.write("C.lean", "theorem c : 1 = 1 := rfl\n")
        self.assertEqual(self.build(), 0)
        app = self.start([b, c])
        app.wait_for(r"B\.lean ✓✓", timeout=180)
        app.send_keys(NEXT_TAB)
        app.wait_for(r"C\.lean ✓✓", timeout=120)
        time.sleep(1.1)
        self.write("B.lean", btext)
        # the disk poll (2 s) and the pool's upkeep hand the reload to the kept engine
        time.sleep(4.5)
        app.send_keys(NEXT_TAB)
        timed = watch(app, ["B.lean"], 30.0)
        sys.stderr.write("the reloaded tab shown: %r\n" % (timed,))
        seen = [st for _, st in timed]
        rechecked = seen.index(("K⟳",)) if ("K⟳",) in seen else len(seen)
        self.assertNotIn(("✓✓",), seen[:rechecked],
                         "the reloaded tab shows the tick of the generation before: %r" % seen)
        self.assertEqual(seen[-1], ("✓✓",), "no re-check of the reloaded text: %r" % seen)
        app.send_keys("<C-s>")
        app.wait_for(r"B\.lean ✓✓", timeout=60)

    def test_shown_file_replaced_by_bytes_that_are_not_utf8(self):
        """The shown, re-checked file is replaced on disk by bytes that do not decode as UTF-8: the
        tab leaves the double tick within the disk poll, keeps its text as unsaved changes, and the
        message line says the file cannot be read."""
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", 'name = "p"\ndefaultTargets = ["A", "C"]\n[[lean_lib]]\n'
                   'name = "A"\n[[lean_lib]]\nname = "C"\n')
        a = self.write("A.lean", "theorem t : 1 + 1 = 2 := rfl\n")
        c = self.write("C.lean", "theorem c : 1 = 1 := rfl\n")
        self.assertEqual(self.build(), 0)
        app = self.start([a, c])
        app.wait_for(r"A\.lean ✓✓", timeout=180)
        with open(a, "wb") as f:
            f.write(b"theorem t : 1 + 1 = 3 := rfl -- \xff\xfe\n")
        app.wait_until(lambda x: marks(x, ["A.lean"])[0] != "✓✓", "the tick taken back", timeout=8)
        app.wait_for(r"A\.lean: the file on disk can no longer be read", timeout=8)
        for _, st in watch(app, ["A.lean"], 4.0):
            self.assertNotEqual(st, ("✓✓",), "the tick came back over a file that cannot be read")
        self.assertRegex(app.row(0), r"A\.lean\*", "the tab keeps its text as unsaved changes")

    def test_stopped_worker_keeps_no_tick(self):
        """The shown tab's worker and a hidden tab's worker are stopped (not killed: they stay,
        and answer nothing); the import is rebuilt so that the shown file is false. Neither tab
        keeps the double tick past the round of questions and its wait for an answer, and a third
        tab's own check of the rebuilt import is not held up by them."""
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", TWO_LIBS + '[[lean_lib]]\nname = "D"\n')
        self.write("A.lean", "def n : Nat := 1\n")
        b = self.write("B.lean", "import A\ntheorem t : n = 1 := rfl\n")
        c = self.write("C.lean", "import A\ntheorem c : n = 1 := rfl\n")
        d = self.write("D.lean", "import A\ntheorem d : n = 1 := rfl\n")
        self.assertEqual(self.build(), 0)
        app = self.start([d, c, b])
        workers, names = [], ["D.lean", "C.lean", "B.lean"]
        for name in names:
            app.wait_for(re.escape(name) + r" ✓✓", timeout=180)
            now = app.engine_workers()
            workers.append([p for p in now if p not in sum(workers, [])])
            if name != "B.lean":
                app.send_keys(NEXT_TAB)
        self.assertEqual(marks(app, names), (SEEN, SEEN, "✓✓"))
        stopped = [workers[1][0], workers[2][0]]          # C (hidden) and B (shown); D runs
        try:
            for pid in stopped:
                os.kill(pid, signal.SIGSTOP)
            time.sleep(1.0)
            self.break_import()
            t0 = time.time()
            while time.time() - t0 < 40 and "✓✓" in marks(app, names):
                time.sleep(0.05)
            took = time.time() - t0
            self.assertNotIn("✓✓", marks(app, names), "a tick stands over a stopped worker")
            load_bound(self, took <= 8.0, "the ticks stood %.1f s over stopped workers" % took)
        finally:
            for pid in stopped:
                try:
                    os.kill(pid, signal.SIGCONT)
                except OSError:
                    pass
        app.wait_for(r"B\.lean ⊗\d", timeout=60)

    def test_followed_worker_stopped_then_another_tab_shown(self):
        """The shown tab's worker is stopped (it stays, and answers nothing): its tab leaves the
        double tick and says that no engine stands behind it, and no dash or tick stays beside its
        declaration. Its import is rebuilt so that the file is false. Then another tab is shown:
        the tab now hidden never shows the double tick again (the tab row is read every 20 ms for
        five seconds), and the tab now shown holds its own double tick without waiting for the
        stopped worker. Shown again, the tab has no tick; its worker continued, it shows the
        error."""
        b = self.importing_project()
        app = self.start([self.other, b])
        app.wait_for(r"C\.lean ✓✓", timeout=180)
        before = app.engine_workers()
        app.send_keys(NEXT_TAB)
        app.wait_for(r"B\.lean ✓✓", timeout=120)
        pid = [p for p in app.engine_workers() if p not in before][0]
        names = ["B.lean", "C.lean"]
        self.assertEqual(marks(app, names), ("✓✓", SEEN))
        os.kill(pid, signal.SIGSTOP)
        try:
            t0 = time.time()
            while time.time() - t0 < 40 and marks(app, ["B.lean"]) == ("✓✓",):
                time.sleep(0.05)
            took = time.time() - t0
            self.assertEqual(marks(app, ["B.lean"]), ("?",), app.row(0).rstrip())
            load_bound(self, took <= 6.0, "the tick stood %.1f s over a stopped worker" % took)
            self.assertNotRegex(gutter(app, "theorem t"), "[–✓▎]", "a mark of a worker that does "
                                "not answer stays beside the declaration")
            self.break_import()
            time.sleep(3.0)
            self.assertEqual(marks(app, ["B.lean"]), ("?",), app.row(0).rstrip())
            app.send_keys(NEXT_TAB)
            seen = watch(app, names, 5.0)
            self.assertFalse([r for r in seen if r[1][0] == "✓✓"],
                             "the hidden tab of a stopped worker shows the double tick again: %r" % seen)
            shown = [t for t, st in seen if st[1] == "✓✓"]
            self.assertTrue(shown, "the tab shown next never held its double tick: %r" % seen)
            load_bound(self, shown[0] <= 2.5, "the tab shown after a tab with a stopped worker "
                       "waited %.1f s for its double tick: %r" % (shown[0], seen))
            app.send_keys(NEXT_TAB)
            seen = watch(app, names, 3.0)
            self.assertFalse([r for r in seen if r[1][0] == "✓✓"],
                             "shown again, the tab of a stopped worker shows the double tick: %r" % seen)
        finally:
            try:
                os.kill(pid, signal.SIGCONT)
            except OSError:
                pass
        app.wait_for(r"B\.lean ⊗\d", timeout=60)

    def test_lakefile_of_a_package_required_by_path(self):
        """The project requires the package in `sub` by path, and `sub/S.lean` is accepted only
        with the option `sub/lakefile.toml` sets. That lakefile is rewritten while the tab is
        hidden: the tab leaves the double tick, and shows the error once shown. Rewritten back
        and again while the tab is shown: the tab is checked again by itself each time."""
        sub = ('name = "sub"\n[[lean_lib]]\nname = "S"\nleanOptions = {autoImplicit = %s}\n')
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", 'name = "p"\ndefaultTargets = ["A"]\n[[require]]\n'
                   'name = "sub"\npath = "sub"\n[[lean_lib]]\nname = "A"\n')
        a = self.write("A.lean", "theorem ta : 1 = 1 := rfl\n")
        self.write("sub/lakefile.toml", sub % "true")
        self.write("sub/lean-toolchain", TOOLCHAIN)
        s = self.write("sub/S.lean", "theorem ts (_h : x = x) : True := trivial\n")
        self.assertEqual(self.build("+A", "S"), 0)
        app = self.start([s, a])
        app.wait_for(r"S\.lean ✓✓", timeout=180)
        app.send_keys(NEXT_TAB)
        app.wait_for(r"A\.lean ✓✓", timeout=120)
        self.assertEqual(marks(app, ["S.lean"]), (SEEN,))
        self.write("sub/lakefile.toml", sub % "false")
        t0 = time.time()
        while time.time() - t0 < 40 and marks(app, ["S.lean"]) == (SEEN,):
            time.sleep(0.05)
        took = time.time() - t0
        self.assertEqual(marks(app, ["S.lean"]), ("?",),
                         "a hidden tab does not say that its project's settings changed")
        load_bound(self, took <= 6.0, "a dependency's changed lakefile went unnoticed %.1f s" % took)
        app.send_keys(NEXT_TAB)
        t0 = time.time()
        while time.time() - t0 < 90:
            mark = marks(app, ["S.lean"])[0]
            self.assertNotEqual(mark, "✓✓", "the tab shown flashes the tick of the old lakefile")
            if re.match(r"⊗\d", mark or ""):
                break
            time.sleep(0.02)
        app.wait_for(r"S\.lean ⊗\d", timeout=90)
        self.write("sub/lakefile.toml", sub % "true")
        app.wait_for(r"S\.lean ✓✓", timeout=90)
        self.write("sub/lakefile.toml", sub % "false")
        app.wait_for(r"S\.lean ⊗\d", timeout=90)

    def package_moved_by_the_overrides(self, engine):
        """`A.lean` proves `n = 1` with the `n` of the package `dep`, which is 1 in the folder of the
        lakefile and in `three`, and 2 in `two`. The overrides send Lake to `two`, then to `three`, then
        to `two` again, and are removed. Nothing is typed, and the tab follows each time."""
        dep = 'name = "dep"\n[[lean_lib]]\nname = "Dep"\n'
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", 'name = "p"\ndefaultTargets = ["A"]\n[[require]]\n'
                   'name = "dep"\npath = "../one"\n[[lean_lib]]\nname = "A"\n')
        a = self.write("A.lean", "import Dep\ntheorem ta : n = 1 := rfl\n")
        other = self.write("C.lean", "theorem c : 1 = 1 := rfl\n")
        for name, n in (("one", 1), ("two", 2), ("three", 1)):
            root = os.path.join(self.tmp, name)
            self.write("lean-toolchain", TOOLCHAIN, root)
            self.write("lakefile.toml", dep, root)
            self.write("Dep.lean", "def n : Nat := %d\n" % n, root)
            self.assertEqual(self.build("Dep", root=root), 0)
        self.assertEqual(self.build("+A"), 0)
        file = os.path.join(self.proj, ".lake", "package-overrides.json")

        def send_to(name):
            """The overrides with the one entry that gives `dep` the folder `name`."""
            self.write(".lake/package-overrides.json", '{"version": "1.1.0", "packages": [{"type": "path", '
                       '"name": "dep", "dir": "../%s", "inherited": false}]}\n' % name)

        # (one load of the imports at the start and one for each step: the built-in engine takes 4 by
        # default, and with one load too many it says so and leaves the file to the external engine)
        app = self.start([a, other], env={"IDEIL_ENGINE": engine, "IDEIL_EMBEDDED_MAX_IMPORTS": "5"})
        app.wait_for(r"A\.lean ✓✓", timeout=180)
        for what, act, mark in (("appear", lambda: send_to("two"), r"⊗\d"),
                                ("change", lambda: send_to("three"), "✓✓"),
                                ("change back", lambda: send_to("two"), r"⊗\d"),
                                ("are removed", lambda: os.remove(file), "✓✓")):
            act()
            t0 = time.time()
            while time.time() - t0 < 90 and not re.fullmatch(mark, marks(app, ["A.lean"])[0] or ""):
                time.sleep(0.05)
            took = time.time() - t0
            self.assertRegex(marks(app, ["A.lean"])[0] or "", mark,
                             "the overrides %s and the tab keeps what it said: %s"
                             % (what, app.row(0).rstrip()))
            self.assertNotIn("Imports loaded", app.text(), "the overrides %s: a needless load" % what)
            sys.stderr.write("the overrides %s: noticed and checked in %.2f s\n" % (what, took))

    def test_package_moved_by_the_overrides_supervised(self):
        """The supervised engine."""
        self.package_moved_by_the_overrides("supervised")

    def test_package_moved_by_the_overrides_embedded(self):
        """The embedded engine, in the editor's own process."""
        self.package_moved_by_the_overrides("embedded")

    def drawings(self):
        """`Dimensions.lean` with the height 4, built, and two drawings over it: the volume of
        `Client.lean` is 6 times the height, and that of `Other.lean` 12 times. Their paths."""
        names = ("Dimensions", "Client", "Other")
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", 'name = "p"\ndefaultTargets = ["Dimensions"]\n'
                   + "".join('[[lean_lib]]\nname = "%s"\n' % n for n in names))
        text = ("import CadView\nimport Dimensions\nopen LeanKernel Solid\n"
                "#cad block (vec 0 0 0) (vec 2 3 (Surd.ofRat (%s : Rat)))\n")
        files = [self.write(name + ".lean", text) for name, text in
                 zip(names, ("def height : Nat := 4\n", text % "height", text % "2 * height"))]
        self.assertEqual(self.build("Dimensions"), 0)
        return files

    def start_with_messages(self, files, engine):
        """The app on `files`, drawn, with the message after the line, as a user has it by default, and
        wide enough for all of its words. (Each check loads the imports again, and the built-in
        engine takes 4 loads by default.)"""
        app = self.start(files, env={"IDEIL_ENGINE": engine, "IDEIL_ERROR_LENS": "on",
                                     "IDEIL_EMBEDDED_MAX_IMPORTS": "12"}, cols=280)
        with open(files[0]) as f:
            app.wait_for(re.escape(f.readline().strip()), timeout=60)
        return app

    def volume_rows(self, app, volume):
        """The rows of the screen that show `volume`: those with words of IDEiL before such a number
        ("from the last check: ", or the reason why it is not confirmed now), and those without. (The
        list of problems has "info: " before each result.)"""
        app.pump()
        words = r"(?<!info): $"
        led, bare = [], []
        for row in app.text().split("\n"):
            for before in row.split("volume %d," % volume)[:-1]:
                (led if re.search(words, before) else bare).append(row.rstrip())
        return led, bare

    def old_volume_has_words(self, app, volume, until=None, secs=120):
        """On each reading, no row shows the old `volume` without words before it: until the screen
        shows `until`, or for `secs` seconds without it."""
        end = time.time() + secs
        while time.time() < end:
            _, bare = self.volume_rows(app, volume)
            self.assertEqual(bare, [], "an old volume is shown as if it was confirmed")
            if until and re.search(until, app.text()):
                return
            time.sleep(0.02)
        self.assertIsNone(until, "not shown within %d s: %s\n%s" % (secs, until, app.text()))

    def old_volume_in_a_hidden_tab(self, engine):
        """`Client.lean` is in a hidden tab and `Other.lean` in front. `Dimensions` is built again in
        a terminal. The drawing in front follows by itself, and the other one once it is in front."""
        _, client, other = self.drawings()
        app = self.start_with_messages([client, other], engine)
        app.send_keys("<F10>")
        app.wait_for(r"Client\.lean:4:6 info: volume 24, exact, not proved", timeout=180)
        app.wait_for(r"Client\.lean ✓✓", timeout=60)
        app.send_keys(NEXT_TAB)
        app.wait_for(r"Client\.lean:4:6 info: from the last check: volume 24, exact", timeout=30)
        self.old_volume_has_words(app, 24, r"Other\.lean:4:6 info: volume 48, exact, not proved", 180)
        self.write("Dimensions.lean", "def height : Nat := 5\n")
        self.assertEqual(self.build("Dimensions"), 0)
        self.old_volume_has_words(app, 24, r"Other\.lean:4:6 info: volume 60, exact, not proved", 180)
        led, _ = self.volume_rows(app, 24)
        self.assertEqual(len(led), 1, app.text())
        app.send_keys(NEXT_TAB)
        self.old_volume_has_words(app, 24, r"Client\.lean:4:6 info: volume 30, exact, not proved", 180)

    def test_old_volume_in_a_hidden_tab_supervised(self):
        """The supervised engine."""
        self.old_volume_in_a_hidden_tab("supervised")

    def test_old_volume_in_a_hidden_tab_embedded(self):
        """The embedded engine, in the editor's own process."""
        self.old_volume_in_a_hidden_tab("embedded")

    def old_volume_in_the_other_group(self, engine):
        """`Dimensions.lean` is in one half of a split and `Client.lean` in the other, which stays on
        the screen. The height is edited, saved and built with F7."""
        dimensions, _, _ = self.drawings()
        app = self.start_with_messages([dimensions], engine)
        app.send_keys("<C-Backslash>")
        app.wait_for("Open a file in this group", timeout=30)
        app.send_keys("<C-p>")
        app.send_keys("Client.lean")
        app.wait_for(r"Client\.lean", timeout=30)
        app.send_keys("<Enter>")
        app.wait_for(r"#cad block.*volume 24, exact", timeout=180)
        app.send_keys("<F10>")
        app.wait_for(r"Client\.lean:4:6 info: volume 24, exact, not proved", timeout=30)
        app.wait_for(r"Client\.lean ✓✓", timeout=60)
        app.send_keys("<C-k>o")
        app.wait_for(r"Client\.lean:4:6 info: from the last check: volume 24, exact", timeout=30)
        led, bare = self.volume_rows(app, 24)
        self.assertEqual((len(led), bare), (2, []), app.text())
        app.send_keys("<C-Home><End><BS>5")
        self.old_volume_has_words(app, 24, "height : Nat := 5", 30)
        app.send_keys("<C-s>")
        self.old_volume_has_words(app, 24, "Saved", 30)
        app.send_keys("<F7>")
        self.old_volume_has_words(app, 24, r"Build: exit 0", 180)
        app.send_keys("<F10>")
        # (the editor looks at the imports of the tabs that are not in front every few seconds)
        self.old_volume_has_words(app, 24, secs=8)
        led, _ = self.volume_rows(app, 24)
        self.assertEqual(len(led), 2, app.text())
        app.send_keys("<C-k>o")
        self.old_volume_has_words(app, 24, r"Client\.lean:4:6 info: volume 30, exact, not proved", 180)

    def test_old_volume_in_the_other_group_supervised(self):
        """The supervised engine."""
        self.old_volume_in_the_other_group("supervised")

    def test_old_volume_in_the_other_group_embedded(self):
        """The embedded engine, in the editor's own process."""
        self.old_volume_in_the_other_group("embedded")

    def drawing_beside_notes(self, engine):
        """A Markdown file is opened in the other half of a split while `Client.lean` is checked, and
        it keeps the focus. The drawing stays on the screen, and it is followed: it gets its volume,
        the volume of a new `Dimensions` and that of a new text without a click into it. A Lean file
        that gets the focus beside it is then the followed one, until the notes are in front again."""
        _, client, _ = self.drawings()
        self.write("Notes.md", "# Some notes\n")
        app = self.start_with_messages([client], engine)
        app.send_keys("<C-Backslash>")
        app.wait_for("Open a file in this group", timeout=30)
        app.send_keys("<C-p>")
        app.wait_for("Go to file", timeout=20)
        app.send_keys("Notes.md")
        app.wait_until(lambda x: sum("Notes.md" in l for l in x.text().splitlines()[1:]) >= 1,
                       "the row of Notes.md", timeout=20)
        app.send_keys("<Enter>")
        app.wait_for("# Some notes", timeout=30)
        app.wait_for(r"#cad block.*\)  volume 24, exact, not proved", timeout=180)
        self.assertNotIn("tab was hidden", app.text())
        app.wait_for(r"Client\.lean ✓✓", timeout=60)
        self.write("Dimensions.lean", "def height : Nat := 5\n")
        self.assertEqual(self.build("Dimensions"), 0)
        # (from the moment that IDEiL sees the new file: it looks at the imports at intervals)
        app.wait_for(r"(since this file was checked|not confirmed yet): volume 24|volume 30", timeout=60)
        self.old_volume_has_words(app, 24, r"#cad block.*\)  volume 30, exact, not proved", 180)
        app.wait_for(r"Client\.lean ✓✓", timeout=60)
        with open(client) as f:
            text = f.read()
        self.write("Client.lean", text.replace("(height : Rat)", "(3 * height : Rat)"))
        app.wait_for(r"3 \* height", timeout=30)
        self.old_volume_has_words(app, 30, r"#cad block.*\)  volume 90, exact, not proved", 180)
        app.wait_for(r"Client\.lean ✓✓", timeout=60)
        # another Lean file in the group of the notes
        app.send_keys("<C-p>")
        app.wait_for("Go to file", timeout=20)
        app.send_keys("Other.lean")
        app.wait_until(lambda x: sum("Other.lean" in l for l in x.text().splitlines()[1:]) >= 1,
                       "the row of Other.lean", timeout=20)
        app.send_keys("<Enter>")
        app.wait_for(r"#cad block.*\)  volume 60, exact, not proved", timeout=180)
        self.old_volume_has_words(app, 90, secs=3)
        self.assertNotRegex(app.row(0), r"Client\.lean ✓✓")
        self.assertNotIn("tab was hidden", app.text())
        # the notes in front again
        app.send_keys("<F1>Previous Tab<Enter>")
        app.wait_for(r"#cad block.*\)  volume 90, exact, not proved", timeout=180)
        app.wait_for(r"Client\.lean ✓✓", timeout=60)

    def test_drawing_beside_notes_supervised(self):
        """The supervised engine."""
        self.drawing_beside_notes("supervised")

    def test_drawing_beside_notes_embedded(self):
        """The embedded engine, in the editor's own process."""
        self.drawing_beside_notes("embedded")

    def save_beside_a_rebuilt_import(self, engine, build_first):
        """A comment is typed at the end of `Client.lean`, and the drawing is saved. The check of the
        saved text is at the last command of the file while the engine takes the import with a new
        `Dimensions`. That module is built in a terminal before the save (`build_first`), or during
        the check, when nothing more is done in the editor.

        The last command writes the file `at`, and it goes on when there is no file `closed`."""
        _, client, other = self.drawings()
        at, closed = (os.path.join(self.proj, name) for name in ("at", "closed"))
        with open(client, "a") as f:
            f.write('theorem four : height = 4 := rfl\n#eval show IO Unit from do\n'
                    '  IO.FS.writeFile "%s" ""\n'
                    '  while (← System.FilePath.pathExists "%s") do IO.sleep 20\n' % (at, closed))
        app = self.start_with_messages([client, other], engine)
        app.wait_for(r"Client\.lean ✓", timeout=180)
        app.send_keys("<C-End>-- a comment<F10>")
        app.wait_for(r"Client\.lean\*", timeout=30)
        app.wait_for(r"Client\.lean:4:6 info: volume 24, exact, not proved", timeout=60)

        def build():
            """Gives `Dimensions` the height 5 and builds it, as in a terminal."""
            self.write("Dimensions.lean", "def height : Nat := 5\n")
            self.assertEqual(self.build("Dimensions"), 0)

        self.write("closed", "")
        os.unlink(at)
        if build_first:
            build()
        app.send_keys("<C-s>")
        end = time.time() + 60
        while not os.path.exists(at) and time.time() < end:
            app.pump()
            time.sleep(0.02)
        self.assertTrue(os.path.exists(at), "no check of the saved text within 60 s: " + app.text())
        if not build_first:
            build()
        # (IDEiL looks at the compiled files at intervals. Then the old volume loses its confirmation,
        # and the first command of the new check can give the new one, which has none yet)
        app.wait_for(r"(since this file was checked|not confirmed yet): volume (24|30)", timeout=60)
        os.unlink(closed)
        errors = r"(?s)Client\.lean:4:6 info: volume 30, exact, not proved.*Client\.lean:5:\d+ error"
        self.old_volume_has_words(app, 24, errors, 180)
        end = time.time() + 8
        while time.time() < end:
            app.pump()
            self.assertRegex(app.text(), r"Client\.lean:5:\d+ error")
            self.assertNotRegex(app.row(0), r"Client\.lean ✓", "a tick beside the errors")
            self.assertEqual(self.volume_rows(app, 24), ([], []), app.text())
            time.sleep(0.05)

    def test_save_and_then_a_rebuilt_import_supervised(self):
        """The supervised engine, with the module built during the check of the saved text."""
        self.save_beside_a_rebuilt_import("supervised", build_first=False)

    def test_save_and_then_a_rebuilt_import_embedded(self):
        """The embedded engine, in the editor's own process, with the module built during the check
        of the saved text."""
        self.save_beside_a_rebuilt_import("embedded", build_first=False)

    def test_rebuilt_import_and_then_a_save_supervised(self):
        """The supervised engine, with the module built before the save."""
        self.save_beside_a_rebuilt_import("supervised", build_first=True)

    def test_rebuilt_import_and_then_a_save_embedded(self):
        """The embedded engine, in the editor's own process, with the module built before the save."""
        self.save_beside_a_rebuilt_import("embedded", build_first=True)

    def typed_while_checked(self, engine):
        """A line is typed at the end of a file while a command before its two drawings waits, and
        another line while the first drawing is measured. Both drawings get their exact volumes.

        The command writes the file `at`, and it goes on when there is no file `closed`. The height
        of the first drawing takes seconds to compute."""
        at, closed = (os.path.join(self.proj, name) for name in ("at", "closed"))
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", 'name = "p"\n[[lean_lib]]\nname = "Typed"\n')
        typed = self.write(
            "Typed.lean",
            "import CadView\nopen LeanKernel Solid\nset_option cad.timeout 60000\n"
            "def late (n : Nat) : Nat := Nat.gcd (n * 3 ^ 9000000) (n * 5 ^ 6000000)\n"
            '#eval show IO Unit from do\n  IO.FS.writeFile "%s" ""\n'
            '  while (← System.FilePath.pathExists "%s") do IO.sleep 20\n'
            "#cad block (vec 0 0 0) (vec 2 3 (Surd.ofRat (late 4 : Rat)))\n"
            "#cad block (vec 0 0 0) (vec 2 3 5)\n" % (at, closed))
        self.write("closed", "")
        app = self.start_with_messages([typed], engine)

        def no_volume_for(secs):
            """No drawing shows a volume in this number of seconds."""
            end = time.time() + secs
            while time.time() < end:
                app.pump()
                self.assertNotRegex(app.text(), r"volume \d", "a drawing was measured too early")
                time.sleep(0.02)

        app.wait_until(lambda _: os.path.exists(at), "the command before the drawings", 180)
        app.send_keys("<C-End>-- one")
        app.wait_for("-- one", timeout=30)
        no_volume_for(1)
        os.unlink(closed)
        no_volume_for(1)
        app.send_keys("<Enter>-- two")
        app.wait_for("-- two", timeout=30)
        no_volume_for(0.5)
        app.send_keys("<F10>")
        for line, volume in ((8, 24), (9, 30)):
            app.wait_for(r"Typed\.lean:%d:6 info: volume %d, exact, not proved" % (line, volume),
                         timeout=180)
        # (the label of a command that has no document, and its warning)
        self.assertNotRegex(app.text(), r"volume about|could not confirm the origin")

    def test_typed_while_checked_supervised(self):
        """The supervised engine."""
        self.typed_while_checked("supervised")

    def test_typed_while_checked_embedded(self):
        """The embedded engine, in the editor's own process."""
        self.typed_while_checked("embedded")

    def test_hidden_tab_shows_no_tick_and_none_before_its_engine_confirms(self):
        """Only the tab in front shows a tick. A checked tab that is hidden shows the neutral mark.
        Shown again with nothing changed, it holds the double tick again without a new check of
        the file (the time from the press is printed and bounded). Hidden again and shown after
        its import was rebuilt into a state that breaks it: no reading of the tab row between
        the press and its error count has the double tick."""
        b = self.importing_project()
        app = self.start([b, self.other])
        app.wait_for(r"B\.lean ✓✓", timeout=180)
        app.send_keys(NEXT_TAB)
        app.wait_for(r"C\.lean ✓✓", timeout=120)
        names = ["B.lean", "C.lean"]
        for _, st in watch(app, names, 3.0):
            self.assertEqual(st, (SEEN, "✓✓"), "a tab that is not in front shows a tick")
        workers = app.engine_workers()
        app.send_keys(NEXT_TAB)
        seen = watch(app, names, 4.0)
        back = [t for t, st in seen if st[0] == "✓✓"]
        self.assertTrue(back, "the tab shown again never held its double tick: %r" % seen)
        self.assertEqual(seen[-1][1], ("✓✓", SEEN), repr(seen))
        self.assertEqual(app.engine_workers(), workers, "a worker was started for an unchanged file")
        self.assertFalse([st for _, st in seen if st[0] and st[0].startswith("⟳ L")],
                         "an unchanged file was elaborated again: %r" % seen)
        sys.stderr.write("an unchanged tab shown again held its double tick after %.2f s\n" % back[0])
        load_bound(self, back[0] <= 1.5, "an unchanged tab shown again waited %.1f s for its "
                   "double tick: %r" % (back[0], seen))
        app.send_keys(NEXT_TAB)
        app.wait_for(r"C\.lean ✓✓", timeout=60)
        self.break_import()
        self.no_tick_until_the_error("B.lean")

    def import_missing_then_built(self, engine):
        """`B.lean` in front with the double tick; `A.olean` taken away as a build that rewrites it
        does: B is checked again by itself and its import cannot be loaded (an error on the import
        line). The `.olean` then comes back with a new time, as the build's end writes it: within
        the bound of an import rebuilt outside (its 2 s question, plus the check) B leaves the error
        and holds the double tick again, with no Restart Engine and no edit."""
        b = self.importing_project()
        olean = os.path.join(self.proj, ".lake", "build", "lib", "lean", "A.olean")
        self.assertTrue(os.path.exists(olean), olean)
        app = self.start([self.other, b], env={"IDEIL_ENGINE": engine})
        app.wait_for(r"C\.lean ✓✓", timeout=180)
        app.send_keys(NEXT_TAB)
        app.wait_for(r"B\.lean ✓✓", timeout=120)
        aside = olean + ".aside"
        os.rename(olean, aside)
        try:
            app.wait_for(r"B\.lean ⊗\d", timeout=40)
            time.sleep(3.0)
            self.assertRegex(marks(app, ["B.lean"])[0] or "", r"⊗\d", app.row(0).rstrip())
        finally:
            os.rename(aside, olean)
        os.utime(olean)
        t0 = time.time()
        while time.time() - t0 < 60 and marks(app, ["B.lean"]) != ("✓✓",):
            time.sleep(0.05)
        took = time.time() - t0
        self.assertEqual(marks(app, ["B.lean"]), ("✓✓",),
                         "the error of the missing import stays after the import was built: "
                         + app.row(0).rstrip())
        sys.stderr.write("an import built after its absence was noticed in %.2f s\n" % took)
        load_bound(self, took <= 8.0, "the error of the missing import stayed %.1f s" % took)

    def test_import_missing_then_built_supervised(self):
        """The supervised engine: its worker lists what it looked for."""
        self.import_missing_then_built("supervised")

    def test_import_missing_then_built_embedded(self):
        """The embedded engine, in the editor's own process."""
        self.import_missing_then_built("embedded")

    def project_module_under_a_toolchain_root(self, engine, root):
        """A project whose own module is named under `root`, the first name of a toolchain library
        or of a package Mathlib depends on (`Lean`, `LeanSearchClient`): `Main.lean` imports it
        and proves `localProbeN = 1`. `Main.lean` in front with the double tick; the module
        changed and rebuilt outside the editor, so that Lake rejects the proof: within the bound of
        an import rebuilt outside (its 2 s question, plus the check) the tab leaves the double tick
        by itself and shows the error, and no reading of the tab row on the way has the double
        tick once the bound has passed."""
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", 'name = "probe"\ndefaultTargets = ["Probe"]\n[[lean_lib]]\n'
                   'name = "Probe"\nroots = ["%s.LocalProbe", "Main"]\n' % root)
        self.write(os.path.join(root, "LocalProbe.lean"), "def localProbeN : Nat := 1\n")
        main = self.write("Main.lean",
                          "import %s.LocalProbe\ntheorem probeChecked : localProbeN = 1 := rfl\n" % root)
        other = self.write("C.lean", "theorem c : 1 = 1 := rfl\n")
        self.assertEqual(self.build(), 0)
        app = self.start([main, other], env={"IDEIL_ENGINE": engine})
        app.wait_for(r"Main\.lean ✓✓", timeout=180)
        self.write(os.path.join(root, "LocalProbe.lean"), "def localProbeN : Nat := 2\n")
        self.assertNotEqual(self.build(), 0, "Lake rejects the proof once the module is rebuilt")
        t0 = time.time()
        while time.time() - t0 < 60:
            mark = marks(app, ["Main.lean"])[0] or ""
            if re.match(r"⊗\d", mark):
                break
            if time.time() - t0 > 8.0:
                self.assertNotEqual(mark, "✓✓", "the double tick stays after Lake rejected the proof "
                                    "its module was rebuilt for: " + app.row(0).rstrip())
            time.sleep(0.05)
        self.assertRegex(marks(app, ["Main.lean"])[0] or "", r"⊗\d",
                         "the rebuilt module's error never showed: " + app.row(0).rstrip())
        sys.stderr.write("a rebuilt module under %s was noticed in %.2f s\n" % (root, time.time() - t0))

    def test_project_module_under_a_toolchain_root_rebuilt_supervised(self):
        """The supervised engine; the module under `Lean`."""
        self.project_module_under_a_toolchain_root("supervised", "Lean")

    def test_project_module_under_a_toolchain_root_rebuilt_embedded(self):
        """The embedded engine; the module under `LeanSearchClient`."""
        self.project_module_under_a_toolchain_root("embedded", "LeanSearchClient")

    def module_private_part_rebuilt(self, engine):
        """A `module` file `A.lean` whose public definition `f` keeps its body out of the exported
        `.olean` (no `@[expose]`); `Main.lean`, a plain file, imports it and proves `f = 1` by
        `rfl`, which reads the body from `A.olean.private`. `Main.lean` in front with the double
        tick; `f` changed and `A` rebuilt outside the editor, then every build product of `A`
        whose bytes did not change given back its old time, as a build that leaves an identical
        output file alone does: only the private part and the compiled code differ, and the
        exported `.olean` keeps its time and size. Within the bound of an import rebuilt outside
        the tab leaves the double tick by itself and shows the error."""
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", 'name = "modp"\ndefaultTargets = ["Modp"]\n[[lean_lib]]\n'
                   'name = "Modp"\nroots = ["A", "Main"]\n')
        self.write("A.lean", "module\n\npublic def f : Nat := 1\n")
        main = self.write("Main.lean", "import A\n\ntheorem fb : f = 1 := rfl\n")
        other = self.write("C.lean", "theorem c : 1 = 1 := rfl\n")
        self.assertEqual(self.build(), 0)
        lib = os.path.join(self.proj, ".lake", "build", "lib", "lean")
        parts = sorted(n for n in os.listdir(lib) if n.startswith("A.") and not n.endswith(".hash")
                       and not n.endswith(".trace") and not n.startswith("A.ilean"))
        self.assertIn("A.olean.private", parts, "Lake wrote no private part for a `module` file")
        before = {}
        for n in parts:
            with open(os.path.join(lib, n), "rb") as f:
                before[n] = (f.read(), os.stat(os.path.join(lib, n)).st_mtime_ns)
        app = self.start([main, other], env={"IDEIL_ENGINE": engine})
        app.wait_for(r"Main\.lean ✓✓", timeout=180)
        self.write("A.lean", "module\n\npublic def f : Nat := 2\n")
        self.assertEqual(self.build("A"), 0)
        kept = []
        for n, (data, mtime) in before.items():
            path = os.path.join(lib, n)
            with open(path, "rb") as f:
                if f.read() == data:
                    os.utime(path, ns=(mtime, mtime))
                    kept.append(n)
        self.assertIn("A.olean", kept, "the exported part changed with a private body: the case "
                      "this test sets up does not arise")
        self.assertNotIn("A.olean.private", kept, "the private part did not change")
        t0 = time.time()
        while time.time() - t0 < 60:
            mark = marks(app, ["Main.lean"])[0] or ""
            if re.match(r"⊗\d", mark):
                break
            if time.time() - t0 > 8.0:
                self.assertNotEqual(mark, "✓✓", "the double tick stays on a private part rebuilt "
                                    "outside the editor: " + app.row(0).rstrip())
            time.sleep(0.05)
        self.assertRegex(marks(app, ["Main.lean"])[0] or "", r"⊗\d",
                         "the rebuilt private part's error never showed: " + app.row(0).rstrip())
        sys.stderr.write("a rebuilt private part (%s kept) was noticed in %.2f s\n"
                         % (", ".join(kept), time.time() - t0))

    def test_module_private_part_rebuilt_supervised(self):
        """The supervised engine."""
        self.module_private_part_rebuilt("supervised")

    def test_module_private_part_rebuilt_embedded(self):
        """The embedded engine."""
        self.module_private_part_rebuilt("embedded")

    def artifact_cache(self, engine):
        """A project with Lake's artifact cache on (`enableArtifactCache`, the cache in a scratch
        folder named by `LAKE_CACHE_DIR`): `A.lean`, a `module` file, built in a first checkout
        (`seed`) fills the cache, and the project's own build takes `A` from it, so its build folder
        holds no `.olean` of `A` and `lake setup-file` names the files in the cache. `Main.lean`
        imports `A` and proves `f = 1`: it is checked from the cache's files and gets the double
        tick. Then `f` is changed and built in the seed, and the project's build takes the new `A`
        from the cache: the files the check read stay as they were, Lake's record of the build of
        `A` changes, and the tab leaves the double tick by itself and shows the error."""
        cache = os.path.join(self.tmp, "cache")
        seed = os.path.join(self.tmp, "seed")
        env = dict(os.environ, LAKE_CACHE_DIR=cache, GIT_ALLOW_PROTOCOL="file")
        lakefile = ('name = "modp"\ndefaultTargets = ["Modp"]\nenableArtifactCache = true\n'
                    '[[lean_lib]]\nname = "Modp"\nroots = ["A", "Main"]\n')
        for root in (seed, self.proj):
            self.write("lean-toolchain", TOOLCHAIN, root=root)
            self.write("lakefile.toml", lakefile, root=root)
            self.write("A.lean", "module\n\npublic def f : Nat := 1\n", root=root)
            self.write("Main.lean", "import A\n\ntheorem fb : f = 1 := rfl\n", root=root)

        def build(root, *targets):
            """The toolchain's `lake build` of `targets` in `root`, with the scratch cache."""
            r = subprocess.run([self.lake, "build"] + list(targets), cwd=root, env=env,
                               capture_output=True, text=True, timeout=600)
            return r.returncode

        self.assertEqual(build(seed), 0)
        self.assertEqual(build(self.proj), 0)
        lib = os.path.join(self.proj, ".lake", "build", "lib", "lean")
        self.assertFalse(os.path.exists(os.path.join(lib, "A.olean")),
                         "the project's build did not take A from the cache: the case does not arise")
        main = os.path.join(self.proj, "Main.lean")
        other = self.write("C.lean", "theorem c : 1 = 1 := rfl\n")
        app = self.start([main, other], env={"IDEIL_ENGINE": engine, "LAKE_CACHE_DIR": cache,
                                      "GIT_ALLOW_PROTOCOL": "file"})
        app.wait_for(r"Main\.lean ✓✓", timeout=180)
        for root in (seed, self.proj):
            self.write("A.lean", "module\n\npublic def f : Nat := 2\n", root=root)
        # (only `A`: `Main` no longer builds)
        self.assertEqual(build(seed, "A"), 0)
        self.assertEqual(build(self.proj, "A"), 0)
        self.assertFalse(os.path.exists(os.path.join(lib, "A.olean")),
                         "the project's build did not take the new A from the cache")
        t0 = time.time()
        while time.time() - t0 < 60:
            mark = marks(app, ["Main.lean"])[0] or ""
            if re.match(r"⊗\d", mark):
                break
            if time.time() - t0 > 8.0:
                self.assertNotEqual(mark, "✓✓", "the double tick stays on a module rebuilt into "
                                    "Lake's artifact cache: " + app.row(0).rstrip())
            time.sleep(0.05)
        self.assertRegex(marks(app, ["Main.lean"])[0] or "", r"⊗\d",
                         "the rebuilt module's error never showed: " + app.row(0).rstrip())
        sys.stderr.write("a module rebuilt into the artifact cache was noticed in %.2f s\n"
                         % (time.time() - t0))

    def artifact_cache_second_file(self, engine):
        """A project with Lake's artifact cache on, whose build takes `A` from the cache (as in
        `artifact_cache`), and two files that import `A`, `Main.lean` and `Main2.lean`. Once
        `Main.lean` holds the double tick, `Main2.lean` is shown: its engine starts from its own
        answer of Lake (the project's record names no files of the cache, so it gives no quick
        start), so no reading of the screen in 40 s shows an error count on it, an error of the
        import or a restart message, and it gets the double tick."""
        cache = os.path.join(self.tmp, "cache")
        seed = os.path.join(self.tmp, "seed")
        env = dict(os.environ, LAKE_CACHE_DIR=cache, GIT_ALLOW_PROTOCOL="file")
        lakefile = ('name = "modp"\ndefaultTargets = ["Modp"]\nenableArtifactCache = true\n'
                    '[[lean_lib]]\nname = "Modp"\nroots = ["A", "Main", "Main2"]\n')
        for root in (seed, self.proj):
            self.write("lean-toolchain", TOOLCHAIN, root=root)
            self.write("lakefile.toml", lakefile, root=root)
            self.write("A.lean", "module\n\npublic def f : Nat := 1\n", root=root)
            for n in ("Main", "Main2"):
                self.write(n + ".lean", "import A\n\ntheorem %s_fb : f = 1 := rfl\n" % n,
                           root=root)
        for root in (seed, self.proj):
            r = subprocess.run([self.lake, "build"], cwd=root, env=env, capture_output=True,
                               text=True, timeout=600)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertFalse(os.path.exists(os.path.join(self.proj, ".lake", "build", "lib", "lean",
                                                     "A.olean")),
                         "the project's build did not take A from the cache: the case does not arise")
        other = self.write("C.lean", "theorem c : 1 = 1 := rfl\n")
        app = self.start([os.path.join(self.proj, "Main.lean"),
                          os.path.join(self.proj, "Main2.lean"), other],
                         env={"IDEIL_ENGINE": engine, "LAKE_CACHE_DIR": cache,
                              "GIT_ALLOW_PROTOCOL": "file"})
        app.wait_for(r"Main\.lean ✓✓", timeout=180)
        app.send_keys(NEXT_TAB)
        t0, ticked = time.time(), None
        while time.time() - t0 < 40:
            m = marks(app, ["Main2.lean"])[0] or ""
            screen = app.text()
            self.assertFalse(re.match(r"⊗\d", m), "an error count on the second file: "
                             + app.row(0).rstrip())
            for bad in ("engine restarted", "unknown module", "object file"):
                self.assertNotIn(bad, screen, "the second file's engine: " + bad)
            if m == "✓✓" and ticked is None:
                ticked = time.time() - t0
            time.sleep(0.02)
        self.assertIsNotNone(ticked, "the second file never got the double tick: "
                             + app.row(0).rstrip())
        sys.stderr.write("the second file of a cached project got its tick in %.2f s\n" % ticked)

    def test_artifact_cache_second_file_supervised(self):
        """The supervised engine."""
        self.artifact_cache_second_file("supervised")

    def test_artifact_cache_second_file_embedded(self):
        """The embedded engine."""
        self.artifact_cache_second_file("embedded")

    def test_artifact_cache_supervised(self):
        """The supervised engine."""
        self.artifact_cache("supervised")

    def test_artifact_cache_embedded(self):
        """The embedded engine."""
        self.artifact_cache("embedded")

    def test_recheck_of_a_stopped_worker_does_not_hold_up_another_tab(self):
        """`First.lean` is edited and saved, and its worker is stopped (not killed) while its re-check
        is asked for: its tab says that its engine does not answer. `Second.lean` is shown, edited and
        saved: its own re-check is not held up by the stopped worker's, and it holds the double
        tick within the bound of a re-check (the time from the save is printed)."""
        self.write("lean-toolchain", TOOLCHAIN)
        first = self.write("First.lean", "theorem t1 : 1 + 1 = 2 := rfl\n")
        second = self.write("Second.lean", "theorem t2 : 2 + 1 = 3 := rfl\n")
        app = self.start([first, second])
        app.wait_for(r"First\.lean ✓✓", timeout=180)
        before = app.engine_workers()
        app.send_keys(NEXT_TAB)
        app.wait_for(r"Second\.lean ✓✓", timeout=120)
        app.send_keys(NEXT_TAB)
        app.wait_for(r"First\.lean ✓✓", timeout=60)
        pid = before[0] if len(before) == 1 else None
        self.assertIsNotNone(pid, "one worker for the first tab: %r" % before)
        app.send_keys("<C-End>")
        app.send_keys("-- a")
        time.sleep(1.5)
        app.send_keys("<C-s>")
        time.sleep(0.05)
        os.kill(pid, signal.SIGSTOP)
        try:
            app.wait_until(lambda x: marks(x, ["First.lean"]) == ("?",),
                           "the first tab to say that its engine does not answer", timeout=30)
            app.send_keys(NEXT_TAB)
            app.wait_for(r"Second\.lean ✓✓", timeout=60)
            app.send_keys("<C-End>")
            app.send_keys("-- b")
            time.sleep(1.5)
            app.send_keys("<C-s>")
            t0 = time.time()
            app.wait_until(lambda x: marks(x, ["Second.lean"])[0] in ("K⟳", "–"),
                           "the second tab to wait for its re-check", timeout=30)
            while time.time() - t0 < 120 and marks(app, ["Second.lean"]) != ("✓✓",):
                time.sleep(0.05)
            took = time.time() - t0
            self.assertEqual(marks(app, ["Second.lean"]), ("✓✓",), app.row(0).rstrip())
            sys.stderr.write("a re-check behind a stopped worker's ended %.2f s after the save\n"
                             % took)
            load_bound(self, took <= 15.0, "a re-check waited %.1f s behind the re-check of a "
                       "stopped worker" % took)
        finally:
            try:
                os.kill(pid, signal.SIGCONT)
            except OSError:
                pass

    def unjudged_file(self, name, text, second, counts=None):
        """`name` holding `text`: a theorem and `second` (the start of the line of a
        declaration con-leche does not judge, or of the command Lean elaborated one for), shown
        with the real checker. At rest after the re-check: the tab shows `K∅` (never the double
        tick), the theorem the tick, the line of `second` `∅` (never a tick). With `counts`
        `(N, M)` the status bar, shown then, says con-leche accepted N declarations and M items
        were not judged."""
        self.write("lean-toolchain", TOOLCHAIN)
        path = self.write(name, text)
        other = self.write("Other.lean", "def other : Nat := 1\n")
        app = self.start([path, other])
        app.wait_for(re.escape(name) + r" K∅", timeout=120)
        end = time.time() + 3
        while time.time() < end:
            self.assertNotRegex(app.row(0), re.escape(name) + r"\*? ✓✓",
                                "a file with an item con-leche did not judge shows the double tick")
            app.pump()
            time.sleep(0.05)
        self.assertTrue(gutter(app, "theorem ok1").startswith("✓✓"), app.text())
        mark = gutter(app, second)
        self.assertTrue(mark.startswith("∅"), app.text())
        self.assertNotIn("✓", mark, app.text())
        if counts:
            app.send_keys("<F1>View: Toggle Status Bar Visibility<Enter>")
            want = "check: partly judged: con-leche accepted %d, %d not judged" % counts
            app.wait_until(lambda x: want in x.row(33), want, 30)
        return app

    def test_unsafe_declaration_gets_no_tick(self):
        """An `unsafe` definition beside a theorem: `K∅` on the tab, `∅` beside it, no tick."""
        self.unjudged_file("U.lean", "theorem ok1 : 1 + 1 = 2 := rfl\nunsafe def ug : Nat := 5\n",
                           "unsafe def ug")

    def test_example_alone_has_no_constant_to_judge(self):
        """A lone example adds no constant. Confirm both dashes and the reason for no re-check."""
        self.write("lean-toolchain", TOOLCHAIN)
        path = self.write("Single.lean", "example : 1 = 1 := rfl\n")
        other = self.write("Other.lean", "def other : Nat := 1\n")
        app = self.start([path, other])
        app.wait_for(r"Single\.lean –", timeout=120)
        self.assertTrue(gutter(app, "example : 1").startswith("–"), app.text())
        app.send_keys("<F1>View: Toggle Status Bar Visibility<Enter>")
        want = "check: n/a (the file declares no constant for the re-check to check)"
        app.wait_until(lambda x: want in x.row(33), want, 30)

    def test_example_takes_the_tick_from_the_tab(self):
        """An `example` beside a theorem: `K∅` on the tab, `∅` beside it, the theorem's tick."""
        self.unjudged_file("E.lean", "theorem ok1 : 1 + 1 = 2 := rfl\nexample : 2 + 2 = 4 := rfl\n",
                           "example : 2")

    def test_example_under_guard_msgs_takes_the_tick(self):
        """An `example` under `#guard_msgs in` (no `example` command at the top level): `K∅`,
        `∅` at the example, one declaration accepted and one item not judged."""
        self.unjudged_file("G.lean", "theorem ok1 : 1 + 1 = 2 := rfl\n#guard_msgs in\n"
                           "example : 2 + 2 = 4 := rfl\n", "example : 2", counts=(1, 1))

    def test_example_from_a_macro_takes_the_tick(self):
        """A command macro that expands to an `example`: `∅` at the line of its use."""
        self.unjudged_file("M.lean", "theorem ok1 : 1 + 1 = 2 := rfl\nmacro \"myex\" : command => "
                           "`(example : 2 + 2 = 4 := rfl)\nmyex\n", "3  myex", counts=(1, 1))

    def test_example_from_run_cmd_takes_the_tick(self):
        """`run_cmd` elaborating an `example` with `elabCommand`: `∅` at the `run_cmd`."""
        self.unjudged_file("R.lean", "import Lean\nopen Lean Elab Command\n"
                           "theorem ok1 : 1 + 1 = 2 := rfl\n"
                           "run_cmd do elabCommand (← `(example : 2 + 2 = 4 := rfl))\n",
                           "run_cmd do")

    def test_example_from_an_elab_command_takes_the_tick(self):
        """An `elab` command whose elaborator runs `elabCommand` on an `example`."""
        self.unjudged_file("L.lean", "import Lean\nopen Lean Elab Command\nelab \"myelab\" : "
                           "command => do elabCommand (← `(example : 2 + 2 = 4 := rfl))\n"
                           "theorem ok1 : 1 + 1 = 2 := rfl\nmyelab\n", "5  myelab")

    def test_example_beside_a_theorem_from_macro_rules_takes_the_tick(self):
        """`macro_rules` expanding to a theorem and an `example`: the example is not judged."""
        self.unjudged_file("X.lean", "syntax \"ex!\" : command\nmacro_rules | `(ex!) => "
                           "`(theorem fromMacro : 3 = 3 := rfl\nexample : 4 = 4 := rfl)\n"
                           "theorem ok1 : 1 + 1 = 2 := rfl\nex!\n", "5  ex!", counts=(1, 1))

    def test_partial_definition_gets_no_tick(self):
        """A `partial` definition beside a theorem: `K∅` on the tab, `∅` beside it, no tick."""
        self.unjudged_file("P.lean", "theorem ok1 : 1 + 1 = 2 := rfl\npartial def loop (n : Nat) : "
                           "Nat := if n = 0 then 0 else loop (n + 1)\n", "partial def loop")

    # a command whose syntax opens with an atom without a position, as Verso's lists do
    UNPLACED = ("import Lean\nopen Lean Parser Elab Command PrettyPrinter\n"
                "def unplaced : Parser where\n  fn := fun _ s => s.pushSyntax (mkAtom \"\")\n"
                "@[combinator_formatter unplaced] def unplaced.formatter : Formatter := pure ()\n"
                "@[combinator_parenthesizer unplaced] def unplaced.parenthesizer : Parenthesizer :=\n"
                "  pure ()\n"
                "syntax (name := placedLater) unplaced \"placed_later \" ident : command\n"
                "@[command_elab placedLater] def elabPlacedLater : CommandElab := fun stx => do\n"
                "  elabCommand (\u2190 `(theorem $(\u27e8stx[2]\u27e9) : 1 = 1 := rfl))\n"
                "syntax (name := infoOffLater) unplaced \"info_off_later\" : command\n"
                "@[command_elab infoOffLater] def elabInfoOffLater : CommandElab := fun _ =>\n"
                "  modifyInfoState fun s => { s with enabled := false }\n"
                "theorem ok1 : 1 + 1 = 2 := rfl\n")

    def test_command_without_a_placed_first_token_keeps_the_tick(self):
        """A command whose first token has no position (Lean recorded it all the same): the
        file keeps `✓✓`, the theorem its tick."""
        self.write("lean-toolchain", TOOLCHAIN)
        path = self.write("Q.lean", self.UNPLACED + "placed_later t1\n")
        other = self.write("Other.lean", "def other : Nat := 1\n")
        app = self.start([path, other])
        app.wait_for(r"Q\.lean ✓✓", timeout=120)
        self.assertTrue(gutter(app, "theorem ok1").startswith("✓✓"), app.text())

    def test_command_without_a_placed_first_token_that_hides_itself_takes_the_tick(self):
        """Such a command that switches the information trees off is not seen: `K∅`, `∅` at it."""
        self.unjudged_file("H.lean", self.UNPLACED + "info_off_later\n", "15  info_off_later")

    def test_file_with_only_judged_declarations_keeps_its_tick(self):
        """A recursive definition (its compiled copy is not exported) and a theorem: `✓✓` stays."""
        self.write("lean-toolchain", TOOLCHAIN)
        path = self.write("R.lean", "def str : Nat → Nat\n  | 0 => 0\n  | n + 1 => str n\n"
                          "theorem ok1 : str 0 = 0 := rfl\n")
        other = self.write("Other.lean", "def other : Nat := 1\n")
        app = self.start([path, other])
        app.wait_for(r"R\.lean ✓✓", timeout=120)
        self.assertTrue(gutter(app, "def str").startswith("✓✓"), app.text())

    def test_symlink_given_another_target(self):
        """A tab opened through a link to one checkout; the link is moved to another checkout
        whose file has the same text and modification time and an import that breaks it: the tab
        leaves the double tick by itself and shows the errors of the file it now names."""
        for name, n in (("p1", 1), ("p2", 2)):
            d = os.path.join(self.tmp, name)
            self.write("lean-toolchain", TOOLCHAIN, root=d)
            self.write("lakefile.toml", TWO_LIBS, root=d)
            self.write("A.lean", "def n : Nat := %d\n" % n, root=d)
            self.write("B.lean", "import A\ntheorem t : n = 1 := rfl\n", root=d)
            self.write("C.lean", "theorem c : 1 = 1 := rfl\n", root=d)
            self.assertEqual(self.build("A", root=d), 0)
        st = os.stat(os.path.join(self.tmp, "p1", "B.lean"))
        os.utime(os.path.join(self.tmp, "p2", "B.lean"), ns=(st.st_atime_ns, st.st_mtime_ns))
        link = os.path.join(self.tmp, "current")
        os.symlink(os.path.join(self.tmp, "p1"), link)
        app = self.start([os.path.join(link, "C.lean"), os.path.join(link, "B.lean")])
        app.wait_for(r"C\.lean ✓✓", timeout=180)
        app.send_keys(NEXT_TAB)
        app.wait_for(r"B\.lean ✓✓", timeout=120)
        os.symlink(os.path.join(self.tmp, "p2"), link + ".new")
        os.replace(link + ".new", link)
        t0 = time.time()
        while time.time() - t0 < 30 and marks(app, ["B.lean"]) == ("✓✓",):
            time.sleep(0.05)
        took = time.time() - t0
        self.assertNotEqual(marks(app, ["B.lean"]), ("✓✓",), "the tick of the other checkout stays")
        load_bound(self, took <= 3.0, "the tick of the other checkout stayed %.1f s" % took)
        app.wait_for(r"B\.lean ⊗\d", timeout=60)

    def eol_project(self, files):
        """A project with one library for each `(name, bytes)` of `files` and the file `C.lean`;
        the paths of the files in order, and for each whether Lake accepts its bytes on disk."""
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", 'name = "p"\n' + "".join(
            '[[lean_lib]]\nname = "%s"\n' % n for n in ["C"] + [n for n, _ in files]))
        self.other = self.write("C.lean", "theorem c : 1 = 1 := rfl\n")
        paths, accepted = [], []
        for name, data in files:
            path = os.path.join(self.proj, name + ".lean")
            with open(path, "wb") as f:
                f.write(data)
            paths.append(path)
            accepted.append(self.build(name) == 0)
        return paths, accepted

    def line_ends_to_lf(self, app):
        """Change End of Line Sequence to LF from the command palette, then a save."""
        app.send_keys("<F1>")
        time.sleep(0.5)
        app.send_keys("Change End of Line Sequence")
        time.sleep(0.5)
        app.send_keys("<Enter>")
        app.wait_for(r"Select End of Line Sequence")
        app.send_keys("<Enter>")
        app.wait_for(r"End of line: LF")
        app.send_keys("<C-s>")

    def settled(self, app, name, secs=90):
        """The mark of the shown tab `name` once it is a final one (not the neutral mark, a check
        or a re-check in progress) and stayed the same for 3 s; every mark read on the way."""
        seen, same_since, last = [], None, None
        end = time.time() + secs
        while time.time() < end:
            app.pump()
            got = re.search(r"(?<!\S)" + re.escape(name) + r"\*?((?: \S+)?)  ", app.row(0) + "  ")
            m = got.group(1).strip() if got else None
            if m != last:
                seen.append(m)
                last, same_since = m, time.time()
            final = m in ("✓✓", "–", "K∅") or (m or "").startswith(("⊗", "⚠"))
            if final and time.time() - same_since >= 3.0:
                break
            time.sleep(0.05)
        return last, seen

    @staticmethod
    def file_bytes(path):
        """The bytes of the file at `path`."""
        with open(path, "rb") as f:
            return f.read()

    def test_lone_carriage_return_that_lake_rejects(self):
        """`by\\r  rfl`: Lake rejects the file on disk (an isolated carriage return), and the
        editor's text, with a line end there, is a correct proof. The tab opens with the notice and
        never shows the double tick; the file keeps its bytes and time. A save keeps the carriage
        return, and the tab still takes no double tick. Change End of Line Sequence and a save write
        the line end, and then Lake accepts the file and the tab takes the double tick."""
        data = b"theorem t : 1 = 1 := by\r  rfl\n"
        (a,), (ok,) = self.eol_project([("A", data)])
        self.assertFalse(ok, "Lake accepts a file with an isolated carriage return in white space")
        t0 = os.stat(a).st_mtime_ns
        app = self.start([self.other, a])
        app.wait_for(r"C\.lean ✓✓", timeout=180)
        app.send_keys(NEXT_TAB)
        app.wait_for(r"A\.lean: a carriage return without a line feed is shown as a line end")
        last, seen = self.settled(app, "A.lean")
        self.assertNotIn("✓✓", seen, "a double tick for a file that Lake rejects")
        self.assertEqual(last, "–", "the editor's text is a correct proof: %r" % (seen,))
        self.assertEqual(tabs_named(app, "A.lean"), 1)
        self.assertEqual(self.file_bytes(a), data)
        self.assertEqual(os.stat(a).st_mtime_ns, t0, "opening the file wrote it")
        app.send_keys("<C-s>")
        app.wait_for(r"check: skipped \(saved line endings change the checker input\)")
        self.assertEqual(self.file_bytes(a), data)
        last, seen = self.settled(app, "A.lean")
        self.assertNotIn("✓✓", seen, "a double tick for a saved file that Lake rejects")
        self.line_ends_to_lf(app)
        app.wait_until(lambda x: self.file_bytes(a) != data, "the line ends saved", 15)
        self.assertEqual(self.file_bytes(a), b"theorem t : 1 = 1 := by\n  rfl\n")
        app.wait_for(r"A\.lean ✓✓", timeout=120)
        self.assertEqual(self.build("A"), 0, "the double tick is on a file that Lake rejects")

    def test_lone_carriage_return_that_lake_accepts(self):
        """`-- note\\rtheorem …` with a false theorem: for Lean the whole file is one comment, and
        Lake accepts it; the editor's text has the false theorem on its own line. The tab opens
        with the notice and shows the error of its text, never the double tick. After Change End of
        Line Sequence and a save the file holds the false theorem, and the tab and Lake both reject
        it."""
        data = b"-- note\rtheorem t : 1 = 2 := by decide\n"
        (a,), (ok,) = self.eol_project([("A", data)])
        self.assertTrue(ok, "Lake rejects a file whose carriage return is in a comment")
        app = self.start([self.other, a])
        app.wait_for(r"C\.lean ✓✓", timeout=180)
        app.send_keys(NEXT_TAB)
        app.wait_for(r"A\.lean: a carriage return without a line feed is shown as a line end")
        last, seen = self.settled(app, "A.lean")
        self.assertNotIn("✓✓", seen)
        self.assertTrue((last or "").startswith("⊗"), "the error of the shown text: %r" % (seen,))
        self.assertEqual(self.file_bytes(a), data)
        self.line_ends_to_lf(app)
        app.wait_until(lambda x: self.file_bytes(a) != data, "the line ends saved", 15)
        self.assertEqual(self.file_bytes(a), b"-- note\ntheorem t : 1 = 2 := by decide\n")
        app.wait_for(r"A\.lean ⊗\d", timeout=120)
        self.assertNotEqual(self.build("A"), 0)

    def test_tab_and_lake_agree_for_each_kind_of_line_end(self):
        """One file for each kind of line end and of other unusual bytes. No tab has
        unsaved changes after the load. A tab whose file has a carriage return that no line feed
        follows shows the notice and no double tick. Any other tab shows the double tick exactly
        when Lake accepts the bytes on disk. No file is written by being opened."""
        thm = b"theorem t : 1 = 1 := rfl"
        files = [("CrEnd", thm + b"\r"), ("CrCrLf", thm + b"\r\r\n"), ("LfCr", thm + b"\n\r"),
                 ("CrLf", thm + b"\r\ntheorem u : 2 = 2 := rfl\r\n"),
                 ("Mixed", thm + b"\r\ntheorem u : 2 = 2 := rfl\ntheorem v : 3 = 3 := rfl\n"),
                 ("NoFinal", thm), ("Bom", b"\xef\xbb\xbf" + thm + b"\n"),
                 ("Nul", thm + b"\n\x00\n")]
        differs = {"CrEnd", "CrCrLf", "LfCr"}
        paths, accepted = self.eol_project(files)
        times = [os.stat(p).st_mtime_ns for p in paths]
        app = self.start([self.other] + paths, cols=200)
        app.wait_for(r"C\.lean ✓✓", timeout=180)
        for (name, data), path, ok, t0 in zip(files, paths, accepted, times):
            tab = name + ".lean"
            app.send_keys(NEXT_TAB)
            last, seen = self.settled(app, tab)
            star = re.search(r"(?<!\S)" + re.escape(tab) + r"\*", app.row(0)) is not None
            print("%s: Lake %s the bytes on disk; the tab is %s and shows %r"
                  % (name, "accepts" if ok else "rejects", "modified" if star else "not modified", last))
            with self.subTest(file=name, lake=ok, mark=last):
                self.assertFalse(star, "modified: %r" % app.row(0).rstrip())
                if name in differs:
                    self.assertNotIn("✓✓", seen)
                    self.assertRegex(app.text(), "carriage return without a line feed")
                else:
                    self.assertEqual(last == "✓✓", ok,
                                     "the tab says %r (%r), Lake %s the file on disk"
                                     % (last, seen, "accepts" if ok else "rejects"))
                    if not ok:
                        self.assertTrue((last or "").startswith("⊗"), repr(seen))
                self.assertEqual(self.file_bytes(path), data)
                self.assertEqual(os.stat(path).st_mtime_ns, t0)

    def test_restored_line_end_undone_agrees_with_lake(self):
        """A file without a final newline whose proof fails without one (`run_tac` reads the file's
        text), so Lake rejects the bytes on disk. An edit and a line break typed at its end, kept by
        a quit with recovery on; the next start restores them. Undo gives back the file: the tab is
        not modified, and its mark is the error Lake gives for the bytes on disk, never the double
        tick, at once (the re-check waits for a fresh run of the saved text) and again after an
        engine restart; the file keeps its bytes. Redo and a save write the line end, and then the
        tab and Lake both accept the file."""
        data = ("import Lean\nopen Lean\ntheorem t : True := by\n  run_tac\n"
                "    unless (← getFileMap).source.endsWith \"\\n\" do\n"
                "      throwError \"missing final newline\"\n  trivial\n-- end").encode()
        (a,), (ok,) = self.eol_project([("A", data)])
        self.assertFalse(ok, "Lake accepts a file without the final newline its proof asks for")
        env = {"IDEIL_HOME": os.path.join(self.tmp, "home"), "IDEIL_RECOVERY": "on"}
        app = self.start([a, self.other], env=env)
        app.wait_for(r"A\.lean ⊗\d", timeout=180)
        app.send_keys("<C-End><End>X<Enter>")
        app.wait_for(r"A\.lean\*")
        want = data.decode() + "X\n"
        app.wait_until(lambda x: copy_text(recovery_path(a, env)) == want, "the copy written", 10)
        app.send_keys("<C-q>")
        app.wait_exit(15)
        app.close()
        app = self.start([a, self.other], env=env)
        app.wait_for(r"Restored 1 unsaved buffer from recovery copies")
        app.wait_for(r"A\.lean\*")
        app.send_keys("<C-z>")
        app.wait_until(lambda x: re.search(r"(?<!\S)A\.lean(?!\*)", x.row(0)) is not None,
                       "the tab not modified after Undo", 10)
        last, seen = self.settled(app, "A.lean")
        self.assertNotIn("✓✓", seen, "a double tick after Undo for a file that Lake rejects")
        self.assertTrue((last or "").startswith("⊗"), "the error after Undo: %r" % (seen,))
        app.send_keys("<C-r>")
        last, seen = self.settled(app, "A.lean")
        self.assertNotIn("✓✓", seen, "a double tick for a file that Lake rejects")
        self.assertTrue((last or "").startswith("⊗"), "the error of the file: %r" % (seen,))
        self.assertEqual(self.file_bytes(a), data)
        self.assertNotEqual(self.build("A"), 0, "Lake accepts the bytes on disk")
        app.send_keys("<C-y>")
        app.wait_for(r"A\.lean\*")
        app.send_keys("<C-s>")
        app.wait_for(r"Saved")
        self.assertEqual(self.file_bytes(a), want.encode())
        app.wait_for(r"A\.lean ✓✓", timeout=120)
        self.assertEqual(self.build("A"), 0, "the double tick is on a file that Lake rejects")

    def marker_project(self, imports=""):
        """A project whose library `A` holds a command that reads the whole file and fails unless a
        marker follows it (`MARKER` on the last line), then a theorem; with `imports`, `A` also
        imports the library `Lib` (built first). The path of `A.lean`; Lake accepts it."""
        head = "import Lean\n" + ("import Lib\n" if imports else "")
        data = (head + "open Lean\nrun_cmd do\n"
                "  unless ((← getFileMap).source.splitOn (\"MAR\" ++ \"KER\")).length > 1 do\n"
                "    throwError \"no marker\"\ntheorem t : True := trivial\n-- MARKER\n").encode()
        if imports:
            self.write("Lib.lean", imports)
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", 'name = "p"\n' + "".join(
            '[[lean_lib]]\nname = "%s"\n' % n for n in ["C", "Lib", "A"]))
        self.other = self.write("C.lean", "theorem c : 1 = 1 := rfl\n")
        a = os.path.join(self.proj, "A.lean")
        with open(a, "wb") as f:
            f.write(data)
        self.assertEqual(self.build("A"), 0, "Lake rejects the file with its marker")
        return a

    def saved_marks(self, app, name, secs):
        """Every mark of tab `name` read during `secs` seconds (every 50 ms)."""
        seen = []
        end = time.time() + secs
        while time.time() < end:
            m = marks(app, [name])[0]
            if not seen or seen[-1] != m:
                seen.append(m)
            time.sleep(0.05)
        return seen

    def test_saved_file_verdict_rests_on_a_fresh_elaboration(self):
        """A command that reads the whole file and needs a marker after it, then a theorem: the tab
        shows the double tick. The marker deleted: the engine's incremental run keeps the command's
        earlier result, and the tab, modified, shows no double tick. Saved: no double tick on any
        reading; once the saved text was elaborated afresh the tab shows the error that Lake gives
        for the bytes on disk. The marker typed again: still no double tick while unsaved. Saved:
        the double tick, and Lake accepts the file. The time from each save to the tab's final mark
        is printed."""
        a = self.marker_project()
        app = self.start([a, self.other])
        app.wait_for(r"A\.lean ✓✓", timeout=180)
        app.send_keys("<C-End><End><BS><BS><BS><BS><BS><BS>")
        app.wait_for(r"A\.lean\*")
        seen = self.saved_marks(app, "A.lean", 4)
        self.assertNotIn("✓✓", seen, "a double tick on a modified tab")
        t0 = time.time()
        app.send_keys("<C-s>")
        app.wait_for(r"Saved")
        last, seen = self.settled(app, "A.lean")
        print("save without the marker: %r after %.1f s" % (last, time.time() - t0))
        self.assertNotIn("✓✓", seen, "a double tick for a saved file that Lake rejects")
        self.assertTrue((last or "").startswith("⊗"), "the error of the saved file: %r" % (seen,))
        self.assertNotEqual(self.build("A"), 0, "Lake accepts the file without its marker")
        app.send_keys("MARKER")
        app.wait_for(r"A\.lean\*")
        seen = self.saved_marks(app, "A.lean", 4)
        self.assertNotIn("✓✓", seen, "a double tick on a modified tab")
        t0 = time.time()
        app.send_keys("<C-s>")
        app.wait_for(r"A\.lean ✓✓", timeout=120)
        print("save with the marker: double tick after %.1f s" % (time.time() - t0))
        self.assertEqual(self.build("A"), 0, "the double tick is on a file that Lake rejects")

    def test_fresh_check_of_a_file_that_imports_a_library(self):
        """The same file importing a library of the project (`Lib`): the marker deleted and saved
        shows the error and no double tick, typed again and saved shows the double tick; the time
        from each save to the tab's final mark is printed (the cost of the fresh elaboration of a
        file with an import beyond the toolchain's)."""
        lib = "".join("theorem lib%d : %d = %d := rfl\n" % (i, i, i) for i in range(400))
        a = self.marker_project(imports=lib)
        app = self.start([a, self.other])
        app.wait_for(r"A\.lean ✓✓", timeout=180)
        app.send_keys("<C-End><End><BS><BS><BS><BS><BS><BS>")
        app.wait_for(r"A\.lean\*")
        t0 = time.time()
        app.send_keys("<C-s>")
        app.wait_for(r"Saved")
        last, seen = self.settled(app, "A.lean")
        print("with an import, save without the marker: %r after %.1f s (load %.1f)"
              % (last, time.time() - t0, os.getloadavg()[0]))
        self.assertNotIn("✓✓", seen)
        self.assertTrue((last or "").startswith("⊗"), repr(seen))
        app.send_keys("MARKER")
        app.wait_for(r"A\.lean\*")
        t0 = time.time()
        app.send_keys("<C-s>")
        app.wait_for(r"A\.lean ✓✓", timeout=120)
        print("with an import, save with the marker: double tick after %.1f s (load %.1f)"
              % (time.time() - t0, os.getloadavg()[0]))
        self.assertEqual(self.build("A"), 0)


    def watch_marks(self, app, names, secs):
        """The marks of the tabs `names` read during `secs` seconds (every 30 ms), each change with
        the time it was seen."""
        seen, t0 = [], time.time()
        while time.time() - t0 < secs:
            st = marks(app, names)
            if not seen or seen[-1][1] != st:
                seen.append((round(time.time() - t0, 2), st))
            time.sleep(0.03)
        return seen

    def test_file_reloaded_through_a_hard_link_is_elaborated_afresh(self):
        """`A.lean` and `B.lean` are hard links to one file with the marker; A shows the double
        tick. B is shown, the marker deleted and saved: A's file changed on disk while its tab was
        hidden. Shown again at once, A is loaded again and elaborated afresh (`Engine.refresh`): it
        shows the error Lake gives, found by that elaboration itself (no re-check waited for), never
        the dash or the double tick of an incremental run that kept the command's earlier
        result."""
        self.hard_link_reload(0)

    def test_file_reloaded_through_a_hard_link_while_hidden(self):
        """`test_file_reloaded_through_a_hard_link_is_elaborated_afresh`, with A shown again only
        after the look at the disk (every two seconds) reloaded its hidden tab, whose kept engine
        then got the new text (`sendHidden`): elaborated afresh there too."""
        self.hard_link_reload(5)

    def hard_link_reload(self, wait):
        """The hard-link case: A shown again `wait` seconds after B's save shows its error."""
        a = self.marker_project()
        b = os.path.join(self.proj, "B.lean")
        os.link(a, b)
        app = self.start([a, b])
        app.wait_for(r"A\.lean ✓✓", timeout=180)
        app.send_keys(NEXT_TAB)
        app.wait_for(r"B\.lean ✓✓", timeout=120)
        app.send_keys("<C-End><End><BS><BS><BS><BS><BS><BS>")
        time.sleep(0.4)
        app.send_keys("<C-s>")
        app.wait_for(r"Saved")
        app.wait_until(lambda x: (marks(x, ["B.lean"])[0] or "").startswith("⊗"),
                       "the saved B to show its error", timeout=120)
        time.sleep(wait)
        app.send_keys(NEXT_TAB)
        seen = self.watch_marks(app, ["A.lean"], 25)
        self.assertNotEqual(self.build("A"), 0, "Lake accepts the file without its marker")
        sys.stderr.write("A shown again: %r\n" % (seen,))
        self.assertNotIn(("✓✓",), [m for _, m in seen], repr(seen))
        # (the dash would be the mark of an incremental run of the new text, and a re-check waited
        # for the error that the file's own fresh check finds)
        self.assertNotIn(("–",), [m for _, m in seen], repr(seen))
        self.assertNotIn(("K⟳",), [m for _, m in seen], repr(seen))
        self.assertTrue((seen[-1][1][0] or "").startswith("⊗"), repr(seen))

    def test_audit_judges_the_saved_files_afresh(self):
        """The Comparator audit after the solution changed on disk (reloaded): its proof's tactic is
        `rfl` when a marker follows it and `sorry` when none does, and the new file has no marker.
        The audit judges a fresh elaboration of the saved file: it reports the `sorry`, and never
        "Printed statements match"."""
        sol = ("import Lean\nopen Lean Elab Tactic\ntheorem foo : 1 = 1 := by\n  run_tac do\n"
               "    if ((← getFileMap).source.splitOn (\"MAR\" ++ \"KER\")).length > 1 then\n"
               "      evalTactic (← `(tactic| rfl))\n    else\n"
               "      evalTactic (← `(tactic| sorry))\n")
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", 'name = "p"\n' + "".join(
            '[[lean_lib]]\nname = "%s"\n' % n for n in ["Challenge", "Solution"]))
        self.write("Challenge.lean", "theorem foo : 1 = 1 := sorry\n")
        solution = self.write("Solution.lean", sol + "-- MARKER\n")
        challenge = os.path.join(self.proj, "Challenge.lean")
        self.assertEqual(self.build("Solution"), 0)
        app = self.start([solution, challenge], cols=200)
        app.wait_for(r"Solution\.lean ✓✓", timeout=180)
        with open(solution, "w") as f:
            f.write(sol + "-- none\n")
        app.wait_for(r"Reloaded from disk", timeout=20)
        app.send_keys("<F1>Comparator: Audit<Enter>")
        app.wait_until(lambda x: "sorry" in x.text() and ("differs" in x.text()
                                                           or "incomplete" in x.text()),
                       "the audit's verdict", timeout=180)
        lines = [l.strip() for l in app.text().splitlines() if "Printed statements match" in l]
        self.assertEqual(lines, [], "the audit passed a solution whose saved file uses sorry")
        r = subprocess.run([self.lake, "build", "Solution"], cwd=self.proj, capture_output=True,
                           text=True)
        self.assertIn("sorry", r.stdout + r.stderr)

    def audit_verdict(self, app):
        """The verdict of a new Comparator audit."""
        verdict = r"[✓·✗] (Printed statements match|Matched when the audit ran|Audit incomplete|" \
                  r"Solution differs)[^\n]*"
        app.pump()
        again = re.search(verdict, app.text())
        app.send_keys("<F1>")
        app.wait_for("IDEiL commands", timeout=20)
        app.send_keys("Comparator: Audit<Enter>")
        # (the progress takes the place of an earlier verdict. An audit that is refused at once has none)
        if again:
            app.wait_for(r"Comparator: ", timeout=20)
        app.wait_until(lambda x: "IDEiL commands" not in x.text() and "Comparator: " not in x.text()
                       and re.search(verdict, x.text()), "the audit's verdict", timeout=120)
        return re.search(verdict, app.text()).group(0)

    def assert_audit_passed(self, said, engine):
        """`said` is the verdict of an audit that passed. It has its `✓` with the supervised engine,
        which keeps an engine for each of the two files. The embedded engine is the one of the tab in
        front, so with it the verdict says that nothing confirms the pass now. (After the last change of
        the tab the words can say for a moment that its engine was not asked yet.)"""
        self.assertRegex(said, r"^(✓ Printed statements match|· Matched when the audit ran)")
        self.app.wait_for(r"✓ Printed statements match: " if engine == "supervised" else
                          r"· Matched when the audit ran, not confirmed now \(no engine is kept for ", timeout=60)

    def audit_over_an_import_without_lake(self, engine, way):
        """`Solution.lean` proves its theorem by `A.lean`, which gets a `sorry` that nobody builds.
        The Comparator audit gives no pass, and names the import. The edit is made while the tab is
        closed (`way="reopened"`), or while it is shown with its double tick (`way="shown"`). With
        `way="typed"` no library has `A` any more, and the import is typed after that. Before the
        edit the same audit passes (not for `typed`)."""
        roots = '[[lean_lib]]\nname = "P"\nroots = [%s]\n'
        head = 'name = "p"\ndefaultTargets = ["P"]\n'
        whole = "import A\n\ntheorem top (n : Nat) : n + 0 = n := base n\n"
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", head + roots % '"A", "Challenge", "Solution"')
        a = self.write("A.lean", "theorem base (n : Nat) : n + 0 = n := by simp\n")
        challenge = self.write("Challenge.lean", "theorem top (n : Nat) : n + 0 = n := sorry\n")
        solution = self.write("Solution.lean", whole)
        self.lake_build()
        if way == "typed":
            self.write("Solution.lean", "theorem top (n : Nat) : n + 0 = n := by\n"
                       "  first | exact base n | simp\n")
            self.write("lakefile.toml", head + roots % '"Challenge", "Solution"')
            self.lake_build()
        app = self.start([challenge, solution], cols=250, env={
            "IDEIL_ENGINE": engine, "LAKE_ARTIFACT_CACHE": None, "GIT_ALLOW_PROTOCOL": "file",
            "IDEIL_EMBEDDED_MAX_IMPORTS": "12"})

        open_solution = lambda: quick_open(app, "Solution.lean")
        verdict = lambda: self.audit_verdict(app)

        open_solution()
        app.wait_for(r"Solution\.lean ✓✓", timeout=120)
        if way == "typed":
            app.send_keys("<C-Home>import A <Enter><C-s>")
            why = r"Lake does not name the imported module A"
        else:
            self.assert_audit_passed(verdict(), engine)
            open_solution()
            app.wait_for(r"Solution\.lean ✓✓", timeout=120)
            if way == "reopened":
                close_shown(app, "Solution.lean")
            with open(a, "w") as f:
                f.write("theorem base (n : Nat) : n + 0 = n := sorry\n")
            if way == "reopened":
                open_solution()
            why = r"imports not built: A"
        if way != "shown":
            app.wait_for(r"Solution\.lean L\?", timeout=120)
        self.assertRegex(verdict(), r"✗ Audit incomplete: Solution\.lean: .*" + why)

    def test_audit_over_an_import_edited_while_closed_supervised(self):
        """The supervised engine."""
        self.audit_over_an_import_without_lake("supervised", "reopened")

    def test_audit_over_an_import_edited_while_closed_embedded(self):
        """The embedded engine."""
        self.audit_over_an_import_without_lake("embedded", "reopened")

    def test_audit_over_an_import_edited_while_shown_supervised(self):
        """The supervised engine."""
        self.audit_over_an_import_without_lake("supervised", "shown")

    def test_audit_over_an_import_edited_while_shown_embedded(self):
        """The embedded engine."""
        self.audit_over_an_import_without_lake("embedded", "shown")

    def test_audit_over_an_import_that_no_library_has_supervised(self):
        """The supervised engine."""
        self.audit_over_an_import_without_lake("supervised", "typed")

    def test_audit_over_an_import_that_no_library_has_embedded(self):
        """The embedded engine."""
        self.audit_over_an_import_without_lake("embedded", "typed")


    def manage_trust(self, app, title):
        """Workspace: Manage Trust, and the button to the left of the selected one in the dialog
        `title`: Stop Trusting, or Trust."""
        app.send_keys("<F1>")
        app.wait_for("IDEiL commands", timeout=20)
        app.send_keys("Manage Trust")
        time.sleep(0.6)
        app.send_keys("<Enter>")
        app.wait_for(title, timeout=20)
        app.send_keys("<Left>")
        app.send_keys("<Enter>")
        time.sleep(1)

    def audited_pair(self, engine, env=None):
        """`Solution.lean` proves its theorem by `A.lean`, all is built, and the tab of
        `Solution.lean` has its double tick. `env` is added to the variables of the app. Returns the
        app, the path of `A.lean`, a function that shows `Solution.lean`, and one that runs a new
        audit and returns its verdict."""
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", 'name = "p"\ndefaultTargets = ["P"]\n[[lean_lib]]\nname = "P"\n'
                                    'roots = ["A", "Challenge", "Solution"]\n')
        a = self.write("A.lean", "theorem base (n : Nat) : n + 0 = n := by simp\n")
        challenge = self.write("Challenge.lean", "theorem top (n : Nat) : n + 0 = n := sorry\n")
        solution = self.write("Solution.lean",
                              "import A\n\ntheorem top (n : Nat) : n + 0 = n := base n\n")
        self.lake_build()
        app = self.start([challenge, solution], cols=250, env={
            "IDEIL_ENGINE": engine, "LAKE_ARTIFACT_CACHE": None, "GIT_ALLOW_PROTOCOL": "file",
            "IDEIL_EMBEDDED_MAX_IMPORTS": "12", **(env or {})})

        show = lambda: quick_open(app, "Solution.lean")
        verdict = lambda: self.audit_verdict(app)

        show()
        app.wait_for(r"Solution\.lean ✓✓", timeout=120)
        return app, a, show, verdict

    def audit_from_the_other_file(self, engine):
        """`Challenge.lean` is shown when the source of an import of `Solution.lean` gets a `sorry`
        that nobody builds, and the audit starts there. It gives no pass: Lake is asked again for
        each of the two files, also for the one whose tab had its double tick before."""
        app, a, _, verdict = self.audited_pair(engine)
        quick_open(app, "Challenge.lean")
        app.wait_until(lambda x: marks(x, ["Challenge.lean"])[0] not in (None, "", "⟳", "?"),
                       "the mark of Challenge.lean", timeout=120)
        with open(a, "w") as f:
            f.write("theorem base (n : Nat) : n + 0 = n := sorry\n")
        self.assertRegex(verdict(), r"✗ Audit incomplete: Solution\.lean: .*imports not built: A")

    def test_audit_from_the_other_file_supervised(self):
        """The supervised engine."""
        self.audit_from_the_other_file("supervised")

    def test_audit_from_the_other_file_embedded(self):
        """The embedded engine."""
        self.audit_from_the_other_file("embedded")

    def audit_result_after_a_build(self, engine, look):
        """A passed audit, then the import of `Solution.lean` gets a `sorry` and is built in a
        terminal. The pass does not stay in the Audit tab. With `look`, one of the two files is shown
        then, and before that the look at each of them keeps the pass. Without it, the diff is in
        front all the time."""
        app, a, show, verdict = self.audited_pair(engine)
        self.assert_audit_passed(verdict(), engine)
        passed = "Printed statements match" if engine == "supervised" else "Matched when the audit ran"
        for name in ("Challenge.lean", "Solution.lean") if look else ():
            quick_open(app, name)
            app.wait_until(lambda x, n=name: marks(x, [n])[0] not in (None, "", "⟳", "?"),
                           "the mark of " + name, timeout=120)
            app.wait_until(lambda x: passed in x.text(), "the pass after a look at " + name, timeout=30)
        time.sleep(1.5)
        self.assertIn(passed, app.text())
        with open(a, "w") as f:
            f.write("theorem base (n : Nat) : n + 0 = n := sorry\n")
        self.lake_build()
        # (the message about it can be gone at once: that of the check of the tab takes its place)
        app.wait_for(r"No audit yet", timeout=120)
        self.assertNotIn(passed, app.text())
        self.assertRegex(verdict(), r"✗ Solution differs: .*sorry|✗ Solution differs: extra axioms: .*sorryAx")

    def test_audit_result_after_a_build_supervised(self):
        """The supervised engine."""
        self.audit_result_after_a_build("supervised", look=True)

    def test_audit_result_after_a_build_embedded(self):
        """The embedded engine."""
        self.audit_result_after_a_build("embedded", look=True)

    def test_audit_result_behind_the_diff(self):
        """The two files stay hidden behind the diff of the audit. The supervised engine."""
        self.audit_result_after_a_build("supervised", look=False)

    def audit_result_after_a_build_of_the_app(self, engine):
        """A passed audit, with its diff in front. The import of `Solution.lean` gets a `sorry`, and
        the app builds the project. The result goes away, and the panel has no Audit tab then. The
        embedded engine serves only the tab in front: with it the rows stay without a `✓`, and they go
        when `Solution.lean` is shown."""
        app, a, _, verdict = self.audited_pair(engine)
        self.assert_audit_passed(verdict(), engine)
        with open(a, "w") as f:
            f.write("theorem base (n : Nat) : n + 0 = n := sorry\n")
        app.send_keys("<F7>")
        olean = os.path.join(self.proj, ".lake", "build", "lib", "lean", "Solution.olean")

        def built(_):
            """Lake removes the file when it starts to build the module."""
            try:
                return os.path.getmtime(a) < os.path.getmtime(olean)
            except FileNotFoundError:
                return False

        app.wait_until(built, "the build", timeout=120)
        # (the message about it can be gone at once: that of the end of the build takes its place)
        panel = lambda x: next((l for l in x.text().split("\n") if "F7 rebuild" in l), "")
        app.wait_until(panel, "the end of the build in the panel", timeout=60)
        if engine == "embedded":
            self.assertNotIn("✓ Printed statements match", app.text())
            quick_open(app, "Solution.lean")
        app.wait_until(lambda x: panel(x) and "Audit" not in panel(x), "the result gone", timeout=60)
        self.assertNotRegex(app.text(), r"Printed statements match|Matched when the audit ran")

    def test_audit_result_after_a_build_of_the_app_supervised(self):
        """The supervised engine."""
        self.audit_result_after_a_build_of_the_app("supervised")

    def test_audit_result_after_a_build_of_the_app_embedded(self):
        """The embedded engine."""
        self.audit_result_after_a_build_of_the_app("embedded")

    def test_audit_result_under_the_external_engine(self):
        """A passed audit, then the embedded engine reaches its limit of imports, and the external
        engine takes over (the mark `–`). It does not list the files of its import. No `✓` stays for the
        pass."""
        app, a, show, verdict = self.audited_pair("embedded", {"IDEIL_EMBEDDED_MAX_IMPORTS": "8"})
        self.assert_audit_passed(verdict(), "embedded")
        show()
        app.wait_for(r"Solution\.lean ✓✓", timeout=120)
        self.assertNotIn("Printed statements match", app.text())
        # (each build makes the tab import again. How many imports there were before is not fixed)
        mark = lambda x: marks(x, ["Solution.lean"])[0]
        for n in range(20):
            with open(a, "w") as f:
                f.write("theorem base (n : Nat) : n + 0 = n := sorry\n" + "-- again\n" * n)
            self.lake_build()
            app.wait_until(lambda x: mark(x) in ("K-", "–"), "the check of Solution.lean after a build",
                           timeout=120)
            self.assertNotIn("Printed statements match", app.text())
            if mark(app) == "–":
                break
            time.sleep(2)
        self.assertEqual(mark(app), "–")
        time.sleep(3)
        self.assertNotIn("Printed statements match", app.text())

    def test_audit_result_in_restricted_mode(self):
        """A passed audit, then Stop Trusting: no engine watches the pair, and the `✓` goes away."""
        trust = os.path.join(self.tmp, "trust")
        with open(trust, "w") as f:
            f.write(os.path.realpath(self.proj) + "\n")
        app, a, show, verdict = self.audited_pair("supervised", {
            "IDEIL_TRUST": trust, "IDEIL_HOME": os.path.join(self.tmp, "home")})
        self.assert_audit_passed(verdict(), "supervised")
        self.manage_trust(app, r"Workspace Trust")
        app.wait_until(lambda x: "Printed statements match" not in x.text(), "the pass gone", timeout=60)
        with open(a, "w") as f:
            f.write("theorem base (n : Nat) : n + 0 = n := sorry\n")
        self.lake_build()
        show()
        app.wait_for(r"[Rr]estricted", timeout=60)
        time.sleep(3)
        self.assertNotIn("Printed statements match", app.text())

    def test_audit_result_after_other_settings(self):
        """A passed audit, then an option of the project is changed while the folder is in
        restricted mode, so that no engine watches it. Nothing is built: the only import of the pair
        is of a path package. The proof is a tactic of that package, and gives a `sorry` with the
        option. The pass does not come back with the trust, when the engines check the pair again."""
        lib = '[[lean_lib]]\nname = "%s"\nroots = [%s]\n'
        dep = os.path.join(self.tmp, "dep")
        os.makedirs(dep)
        for name, text in (
                ("lean-toolchain", TOOLCHAIN),
                ("lakefile.toml", 'name = "dep"\n' + lib % ("Dep", '"Dep"')),
                ("Dep.lean", "import Lean.Elab.Tactic\n"
                             "theorem base (n : Nat) : n + 0 = n := by simp\n"
                             "open Lean Elab Tactic in\n"
                             'elab "byopt" : tactic => do\n'
                             "  if autoImplicit.get (← getOptions) then\n"
                             "    evalTactic (← `(tactic| sorry))\n"
                             "  else evalTactic (← `(tactic| exact base _))\n")):
            with open(os.path.join(dep, name), "w") as f:
                f.write(text)

        def options(value):
            """Writes the lakefile with `autoImplicit` as `value`."""
            self.write("lakefile.toml",
                       'name = "p"\ndefaultTargets = ["P"]\n[leanOptions]\nautoImplicit = %s\n'
                       '[[require]]\nname = "dep"\npath = "../dep"\n%s'
                       % (value, lib % ("P", '"Challenge", "Solution"')))

        self.write("lean-toolchain", TOOLCHAIN)
        options("false")
        challenge = self.write("Challenge.lean",
                               "import Dep\n\ntheorem top (n : Nat) : n + 0 = n := sorry\n")
        solution = self.write("Solution.lean",
                              "import Dep\n\ntheorem top (n : Nat) : n + 0 = n := by byopt\n")
        self.lake_build()
        trust = os.path.join(self.tmp, "trust")
        with open(trust, "w") as f:
            f.write(os.path.realpath(self.proj) + "\n")
        app = self.start([challenge, solution], cols=250, env={
            "IDEIL_ENGINE": "supervised", "LAKE_ARTIFACT_CACHE": None, "GIT_ALLOW_PROTOCOL": "file",
            "IDEIL_TRUST": trust, "IDEIL_HOME": os.path.join(self.tmp, "home")})
        quick_open(app, "Solution.lean")
        app.wait_for(r"Solution\.lean ✓✓", timeout=120)
        self.assert_audit_passed(self.audit_verdict(app), "supervised")
        self.manage_trust(app, r"Workspace Trust")
        app.wait_until(lambda x: "Printed statements match" not in x.text(), "the pass gone", timeout=60)
        options("true")
        time.sleep(1)
        self.manage_trust(app, r"Trust this folder")
        for name in ("Solution.lean", "Challenge.lean", "Solution.lean"):
            quick_open(app, name)
            app.wait_for(re.escape(name) + r" ⚠", timeout=120)
        until = time.time() + 10
        while time.time() < until:
            app.pump()
            self.assertNotIn("Printed statements match", app.text())
            time.sleep(0.1)

    def audit_after_a_source_is_put_back(self, engine):
        """The source of an import was edited while the tab was closed, so the tab says `L?`. The
        source is put back, and an audit is asked for at once. It passes: the reason of the `L?` is
        over."""
        app, a, show, verdict = self.audited_pair(engine)
        with open(a) as f:
            before = f.read()
        close_shown(app, "Solution.lean")
        with open(a, "w") as f:
            f.write(before.replace("by simp", "sorry"))
        show()
        app.wait_for(r"Solution\.lean L\?", timeout=120)
        with open(a, "w") as f:
            f.write(before)
        self.assert_audit_passed(verdict(), engine)

    def test_audit_after_a_source_is_put_back_supervised(self):
        """The supervised engine."""
        self.audit_after_a_source_is_put_back("supervised")

    def test_audit_after_a_source_is_put_back_embedded(self):
        """The embedded engine."""
        self.audit_after_a_source_is_put_back("embedded")

    def test_audit_with_a_stopped_engine(self):
        """`Solution.lean` has a command that ends the worker, also after its one automatic restart.
        The audit says at once that the engine stopped."""
        app, _, show, verdict = self.audited_pair("supervised")
        close_shown(app, "Solution.lean")
        with open(os.path.join(self.proj, "Solution.lean"), "w") as f:
            f.write("import A\n\n#eval (IO.Process.exit 0 : IO Unit)\n"
                    "theorem top (n : Nat) : n + 0 = n := base n\n")
        show()
        app.wait_for(r"stopped again after its one automatic restart", timeout=120)
        start = time.time()
        said = verdict()
        self.assertRegex(said, r"✗ Audit incomplete: Solution\.lean: its engine stopped; Restart Engine")
        load_bound(self, time.time() - start <= 30.0, "the audit took %.1f s" % (time.time() - start))

    def test_audit_of_a_file_with_a_lone_carriage_return(self):
        """`Solution.lean` has a carriage return without a line feed in a comment. The audit ends at
        once with that reason."""
        app, _, show, verdict = self.audited_pair("supervised")
        close_shown(app, "Solution.lean")
        with open(os.path.join(self.proj, "Solution.lean"), "w", newline="") as f:
            f.write("import A\n\n-- a\rb\ntheorem top (n : Nat) : n + 0 = n := base n\n")
        show()
        app.wait_for(r"carriage return without a line feed", timeout=60)
        self.assertRegex(verdict(), r"✗ Audit incomplete: Solution\.lean: the file has a carriage return")

    def test_checked_declaration_belongs_to_the_saved_run(self):
        """An earlier command can declare the same name with another type after a later edit.
        The duplicate has an error, while the independent theorem is still checked."""
        text = ("import Lean\nopen Lean Elab Command\nrun_cmd do\n"
                "  unless ((← getFileMap).source.splitOn (\"MAR\" ++ \"KER\")).length > 1 do\n"
                "    let n := mkIdent `foo\n"
                "    elabCommand (← `(theorem $n : True := trivial))\n"
                "theorem foo : 1 = 1 := rfl\ntheorem bar : True := trivial\n-- MARKER\n")
        paths, accepted = self.eol_project([("Proof", text.encode())])
        self.assertEqual(accepted, [True])
        app = self.start(paths + [self.other])
        app.wait_for(r"Proof\.lean ✓✓", timeout=180)
        app.send_keys("<C-End><End><BS><BS><BS><BS><BS><BS>")
        time.sleep(0.5)
        app.send_keys("<C-s>")
        app.wait_for(r"Proof\.lean ⊗1", timeout=180)
        app.wait_for(r"✓✓\s*8\s+theorem bar", timeout=60)
        self.assertNotRegex(app.text(), r"✓✓\s*7\s*E?theorem foo")
        app.wait_for(r"✗\s*7\s*Etheorem foo", timeout=20)
        self.assertNotEqual(self.build("Proof"), 0)

    def separate_check(self, engine):
        """Only the independent theorem may get a tick. Include a direct hole, transitive users,
        a standard axiom, a duplicate and a partial body with its own user."""
        shared = ("theorem good : True := trivial\n"
                  "theorem hole : True := sorry\n"
                  "theorem viaHole : True := hole\n"
                  "theorem indirect : True := viaHole\n"
                  "theorem viaAxiom : True = True := propext Iff.rfl\n"
                  "partial def cycle (n : Nat) : Nat := cycle n\n"
                  "def viaCycle : Nat := cycle 0\n")
        mixed = (shared + 'def broken : Nat := "x"\n'
                 "theorem dup : True := trivial\ntheorem dup : True := trivial\n"
                 "theorem viaDup : True := dup\n")
        recovery = 'def broken : Nat := "x"\ntheorem good : True := trivial\n'
        unsupported = ("axiom sorryAx_name : True\ntheorem hole : True := sorry\n"
                       "theorem good : True := trivial\n")
        sources = [mixed, shared, recovery, unsupported]
        paths = [self.write("Part%d.lean" % i, src) for i, src in enumerate(sources)]
        home = os.path.join(self.tmp, "settings")
        cfg = self.write("settings/config", "statusBarVisible = on\n", self.tmp)
        self.write("settings/trust", self.proj + "\n", self.tmp)
        app = self.start(paths, {"IDEIL_ENGINE": engine, "IDEIL_EMBEDDED_MAX_IMPORTS": "12",
                                 "IDEIL_STATUS_BAR": "on", "IDEIL_HOME": home, "IDEIL_CONFIG": cfg},
                         cols=200)

        def checked(index, cause):
            """The whole file is declined, and the sole positive declaration is good."""
            label = "check: partial · 1 declaration accepted · file declined (%s)" % cause
            app.wait_for(re.escape(label), timeout=90)
            app.wait_for(r"✓✓\s*\d+\s+theorem good", timeout=30)
            self.assertNotIn("Part%d.lean ✓✓" % index, app.row(0))
            self.assertEqual(len(re.findall(r"✓✓\s*\d+", app.text())), 1, app.text())
            self.assertNotIn("check: con-leche ✓", app.text())

        checked(0, "error recovery and sorry")
        app.resize(125, 34)
        app.wait_for(r"check: partial \(error recovery and sorry\)")
        app.resize(200, 34)
        app.send_keys("<C-r>")
        app.wait_for_not(r"✓✓\s*1\s+theorem good")
        checked(0, "error recovery and sorry")
        app.send_keys("<End> ")
        app.wait_for_not(r"✓✓\s*1\s+theorem good")
        app.send_keys("<C-s>")
        checked(0, "error recovery and sorry")
        for index, cause in [(1, "sorry"), (2, "error recovery")]:
            app.send_keys(NEXT_TAB)
            checked(index, cause)
        app.send_keys(NEXT_TAB)
        app.wait_for(r"check: declined: .*non-standard axiom \(sorryAx_name\)", timeout=90)
        self.assertNotRegex(app.text(), r"✓✓\s*\d+")
        self.assertNotIn("check: partial", app.text())
        app.send_keys(NEXT_TAB)
        checked(0, "error recovery and sorry")

    def test_supervised_separate_check(self):
        """Supervised checks distinguish error recovery and source holes on the saved file."""
        self.separate_check("supervised")

    def test_embedded_separate_check(self):
        """Embedded checks distinguish error recovery and source holes on the saved file."""
        self.separate_check("embedded")

    def declaration_identities(self, engine):
        """Selection depends on Lean names. Opened namespaces do not change declaration names,
        and qualified or root-qualified duplicates exclude the original and its users."""
        sources = [
            ("namespace One\ntheorem p : True := trivial\nend One\n"
             "open One\nnamespace Two\ntheorem p : True := trivial\nend Two\n"
             "theorem u : True := One.p\ntheorem v : True := Two.p\n"),
            ("namespace One\nprivate theorem p : True := trivial\nend One\n"
             "namespace Two\nprivate theorem p : True := trivial\nend Two\n"
             "theorem u : True := One.p\ntheorem v : True := Two.p\n"),
            ("namespace One\ntheorem p : True := trivial\nend One\n"
             "theorem One.p : True := trivial\n"),
            ("theorem One.p : True := trivial\nnamespace One\n"
             "theorem p : True := trivial\nend One\n"),
            ("namespace One\nprivate theorem p : True := trivial\nend One\n"
             "namespace Two.Inner\ntheorem _root_.One.p : True := trivial\nend Two.Inner\n"),
            ("namespace Two.Inner\ntheorem _root_.One.p : True := trivial\nend Two.Inner\n"
             "namespace One\nprivate theorem p : True := trivial\nend One\n"),
        ]
        prefix = "theorem hole : True := sorry\ntheorem good : True := trivial\n"
        users = "theorem u : True := One.p\ntheorem v : True := u\n"
        paths = [self.write("Names%d.lean" % i, prefix + src + (users if i >= 2 else ""))
                 for i, src in enumerate(sources)]
        # This diagnostic deliberately quotes Lean's duplicate wording. It identifies no conflict.
        alias = ("import Lean\n" + prefix + "namespace One\ntheorem p : True := trivial\nend One\n"
                 "namespace Alias\nexport One (p)\nend Alias\nnamespace Two.Inner\nopen Alias\n"
                 "theorem p : True := trivial\nend Two.Inner\ntheorem u : True := Alias.p\n"
                 "theorem v : True := Two.Inner.p\n"
                 'run_cmd Lean.logError "`One.p` has already been declared"\n')
        paths.append(self.write("Names6.lean", alias))
        simultaneous = ("mutual\n  theorem One.p : True := trivial\n"
                        "  theorem Two.p : True := trivial\nend\n"
                        "theorem u : True := One.p\ntheorem v : True := Two.p\n")
        paths.append(self.write("Names7.lean", prefix + simultaneous))
        home = os.path.join(self.tmp, "settings")
        cfg = self.write("settings/config", "statusBarVisible = on\n", self.tmp)
        self.write("settings/trust", self.proj + "\n", self.tmp)
        app = self.start(paths, {"IDEIL_ENGINE": engine, "IDEIL_EMBEDDED_MAX_IMPORTS": "12",
                                 "IDEIL_STATUS_BAR": "on", "IDEIL_HOME": home, "IDEIL_CONFIG": cfg},
                         cols=200)
        for i in range(len(paths)):
            if i:
                app.send_keys(NEXT_TAB)
            app.wait_for(r"Names%d\.lean  \[%d/%d\]" % (i, i + 1, len(paths)), timeout=30)
            want = 5 if i < 2 or i >= 6 else 1
            app.wait_for(r"check: partial · %d declarations? accepted · file declined" % want,
                         timeout=60)
            app.wait_for(r"✓✓\s*%d\s+theorem good" % (3 if i == 6 else 2), timeout=15)
            self.assertEqual(len(re.findall(r"✓✓\s*\d+", app.text())), want, app.text())
            if want == 5:
                for name in ["u", "v"]:
                    self.assertRegex(app.text(), r"✓✓\s*\d+\s+theorem " + name)
            else:
                self.assertRegex(app.text(), r"✗\s*\d+\s*E")
                self.assertNotRegex(app.text(), r"✓✓\s*\d+\s+(private )?theorem [puv]")

            if i == 2:
                # Rename only the duplicate. On Undo even the earlier declaration loses the
                # separate acceptance of the repaired version, as do both transitive users.
                app.send_keys("<C-Home>" + "<Down>" * 5 + "<Home>" + "<Right>" * 13 + "x")
                app.wait_for(r"theorem One\.px : True")
                app.wait_for_not(r"✓✓\s*\d+")
                app.send_keys("<C-s>")
                app.wait_for("check: partial · 5 declarations accepted", timeout=60)
                app.wait_for(r"✓✓\s*8\s+theorem v")
                self.assertEqual(len(re.findall(r"✓✓\s*\d+", app.text())), 5, app.text())
                app.send_keys("<C-z>")
                app.wait_for(r"theorem One\.p : True")
                app.wait_for_not(r"✓✓\s*\d+")
                app.send_keys("<C-s>")
                app.wait_for("check: partial · 1 declaration accepted", timeout=60)
                app.wait_for(r"✓✓\s*2\s+theorem good")
                self.assertEqual(len(re.findall(r"✓✓\s*\d+", app.text())), 1, app.text())

    def test_supervised_declaration_identities(self):
        """Supervised partial checks use the actual namespace and reject qualified duplicates."""
        self.declaration_identities("supervised")

    def test_embedded_declaration_identities(self):
        """Embedded partial checks use the actual namespace and reject qualified duplicates."""
        self.declaration_identities("embedded")

    def checked_neighbor(self, engine):
        """A saved error leaves its neighbor eligible on open, return, restart and save."""
        path = self.write("Proof.lean", "theorem foo : True := trivial\n"
                         "theorem foo : 1 = 1 := rfl\ntheorem bar : True := trivial\n")
        other = self.write("Other.lean", "-- other\n")
        app = self.start([path, other], {"IDEIL_ENGINE": engine, "IDEIL_EMBEDDED_MAX_IMPORTS": "12"})

        def marks():
            """The file and the duplicate stay in error while the independent theorem is checked."""
            app.wait_for(r"Proof\.lean ⊗1", timeout=60)
            app.wait_for(r"✓✓\s*3\s+theorem bar", timeout=60)
            app.wait_for(r"✗\s*2\s*Etheorem foo", timeout=20)
            self.assertNotRegex(app.text(), r"✓✓\s*2\s*E?theorem foo")
            self.assertNotIn("Proof.lean ✓✓", app.row(0))

        marks()
        app.send_keys(NEXT_TAB)
        app.wait_for("-- other")
        app.send_keys(NEXT_TAB)
        marks()
        app.send_keys("<C-r>")
        app.wait_for_not(r"✓✓\s*3\s+theorem bar")
        marks()
        app.send_keys("<C-s>")
        app.wait_for("Saved .*Proof.lean")
        marks()

    def test_supervised_checked_neighbor(self):
        """A supervised worker checks a theorem even with a duplicate declaration in its file."""
        self.checked_neighbor("supervised")

    def test_embedded_checked_neighbor(self):
        """An embedded engine checks a theorem even with a duplicate declaration in its file."""
        self.checked_neighbor("embedded")

    def test_repeat_audit_after_final_newline_change(self):
        """A new audit must see a removed final newline even with all buffer lines unchanged."""
        sol = ("import Lean\nopen Lean Elab Tactic\ntheorem foo : 1 = 1 := by\n  run_tac do\n"
               "    if (← getFileMap).source.endsWith \"\\n\" then\n"
               "      evalTactic (← `(tactic| rfl))\n    else\n"
               "      evalTactic (← `(tactic| sorry))\n-- end\n")
        paths, accepted = self.eol_project([("Solution", sol.encode()),
                                            ("Challenge", b"theorem foo : 1 = 1 := sorry\n")])
        self.assertTrue(all(accepted))
        app = self.start(paths, cols=200)
        app.wait_for(r"Solution\.lean ✓✓", timeout=180)
        app.send_keys("<F1>Comparator: Audit<Enter>")
        app.wait_for("Printed statements match", timeout=180)
        app.send_keys("<F1>Close Tab<Enter>")
        app.wait_until(lambda x: "⇄" not in x.row(0), "diff closed", timeout=20)
        with open(paths[0], "w") as f:
            f.write(sol[:-1])
        app.wait_for("Reloaded from disk", timeout=20)
        app.send_keys("<F1>Comparator: Audit<Enter>")
        app.wait_for(r"Challenge\.lean ⇄ Solution\.lean", timeout=180)
        self.assertIn("Solution differs: 1 sorry", app.text())

    def embedded_race(self, trigger):
        """`A` (the marker) and `B` (none) in one project, the embedded engine. An edit of `A` is
        sent while its engine imports again (`trigger`: a restart, or the fresh elaboration of a
        save), then `B` is shown: B's run starts from a new processor and takes nothing from A's
        queued text. B never shows the double tick (Lake rejects it); three rounds."""
        body = ("import Lean\nopen Lean\nrun_cmd do\n"
                "  unless ((← getFileMap).source.splitOn (\"MAR\" ++ \"KER\")).length > 1 do\n"
                "    throwError \"no marker\"\ntheorem t : True := trivial\n")
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", 'name = "p"\n' + "".join(
            '[[lean_lib]]\nname = "%s"\n' % n for n in ["A", "B"]))
        a = self.write("A.lean", body + "-- MARKER\n")
        b = self.write("B.lean", body + "-- none\n")
        self.assertEqual(self.build("A"), 0)
        self.assertNotEqual(self.build("B"), 0)
        for wait in (0.25, 0.3, 0.35):
            app = self.start([a, b], env={"IDEIL_ENGINE": "embedded"})
            app.wait_for(r"A\.lean ✓✓", timeout=180)
            app.send_keys("<C-End><End>")
            if trigger == "restart":
                app.send_keys("<C-r>")
                time.sleep(0.05)
                app.send_keys("-")
            else:
                app.send_keys("-")
                time.sleep(0.4)
                app.send_keys("<C-s>")
                app.wait_for(r"Saved")
                time.sleep(0.12)
                app.send_keys("-")
            time.sleep(wait)
            app.send_keys(NEXT_TAB)
            seen = self.watch_marks(app, ["A.lean", "B.lean"], 20)
            self.assertNotIn("✓✓", [m[1] for _, m in seen], repr(seen))
            self.assertTrue((seen[-1][1][1] or "").startswith("⊗"), repr(seen))
            app.close()
            self.app = None

    def test_embedded_engine_switch_after_a_restart(self):
        """`embedded_race` with a restart."""
        self.embedded_race("restart")

    def test_embedded_engine_switch_after_a_save(self):
        """`embedded_race` with a save."""
        self.embedded_race("save")

    def test_edit_feedback_during_the_recheck(self):
        """A file whose whole elaboration takes about 6 s (30 commands of 200 ms). A save of an
        edit, then an error typed 0.3 s later: the error's mark comes from the engine's own run,
        not after the re-check's fresh elaboration of the saved text. The times are printed: from
        the save to the double tick, and from the error typed to its mark, with and without a
        save just before."""
        cmds = "".join("run_cmd do\n  IO.sleep 200\n" for _ in range(30))
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("lakefile.toml", 'name = "p"\n[[lean_lib]]\nname = "A"\n[[lean_lib]]\n'
                   'name = "C"\n')
        a = self.write("A.lean", "import Lean\nopen Lean\n" + cmds + "theorem t : True := trivial\n")
        self.other = self.write("C.lean", "theorem c : 1 = 1 := rfl\n")
        app = self.start([a, self.other])
        app.wait_for(r"A\.lean ✓✓", timeout=300)
        app.send_keys("<C-End><End><Enter>-- y")
        time.sleep(1.0)
        t0 = time.time()
        app.send_keys("<C-s>")
        app.wait_for(r"A\.lean ✓✓", timeout=300)
        tick = time.time() - t0
        app.send_keys("<C-End><End><Enter>-- z")
        time.sleep(1.0)
        app.send_keys("<C-s>")
        time.sleep(0.3)
        t0 = time.time()
        app.send_keys("<Enter>theorem bad : 1 = 2 := rfl")
        app.wait_for(r"A\.lean\* ⊗\d", timeout=300)
        during = time.time() - t0
        app.send_keys("<C-z>")
        app.wait_until(lambda x: not re.search(r"A\.lean\* ⊗", x.row(0)), "the error gone", 120)
        time.sleep(2.0)
        t0 = time.time()
        app.send_keys("<Enter>theorem bad2 : 1 = 3 := rfl")
        app.wait_for(r"A\.lean\* ⊗\d", timeout=300)
        alone = time.time() - t0
        sys.stderr.write("save to double tick %.1f s; error typed after a save shown after %.1f s, "
                         "without a save %.1f s (load %.1f)\n"
                         % (tick, during, alone, os.getloadavg()[0]))
        load_bound(self, during <= 3.0, "an error typed during a re-check took %.1f s to show"
                   % during)

if __name__ == "__main__":
    unittest.main()
