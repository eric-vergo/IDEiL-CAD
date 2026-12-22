# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
"""A file is shown as checked only when it was checked with the options its project sets.

The real `ideil` under the pty harness, on Lake projects made here:

* `lost` sets `autoImplicit = false`, and `Lost/B.lean` elaborates only with it on. With its import
  built the tab shows Lean's error. With the imported source edited and not rebuilt Lake gives no answer
  for B; the engine then elaborates B without the project's options and finds nothing. The tab must say
  that (`L?`, the engine item's `[no project settings]`), and neither the tab nor the gutter nor the
  status items may show a tick or a dash. After the import is built and the engine restarted, the
  error is back.
* `slow` keeps every Lake run busy (a target that sleeps) and sets `warn.sorry=false`; `Slow/Open.lean`
  has a `sorry`. In a trusted folder, in one trusted while the editor runs, and on the built-in engine,
  the lookup runs to its end: no project warning, no `sorry` warning, no `[no project settings]`.
* `InstalledAppTest` has an application folder with the CAD view, and projects whose modules import it:
  the settings come through the editor's library link, and Build (F7) runs the app's own Lake for a
  module over the view, the toolchain's for every other project.
* Trust taken back while the lookup runs (the record removed, as Stop Trusting in another window
  does): Lake is ended (its target never finishes), nothing says the lookup "took longer" than a limit,
  and no engine checks the file.

Python because the tests drive the app from outside as a black box through a pseudo-terminal
(harness_py.py); Lean has no pty test stack here.
"""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness_py import App  # noqa: E402

LAKE = os.path.join(os.environ.get("IDEIL_SUITE_TOOLCHAIN_DIR", ""), "bin", "lake")
TOOLCHAIN = "leanprover/lean4:v4.36.0\n"
HIDE_BAR = "<F1>View: Toggle Status Bar Visibility<Enter>"

SLOW_LAKEFILE = """import Lake
open Lake DSL

package slowlookup where
  leanOptions := #[⟨`warn.sorry, false⟩]

/-- Keeps every Lake run of this project busy (`SLOW_MS`, default 1500 ms), then leaves a mark. -/
target slow : Unit := Job.async do
  let ms := ((← IO.getEnv "SLOW_MS").bind String.toNat?).getD 1500
  IO.sleep ms.toUInt32
  if let some f ← IO.getEnv "SLOW_MARK" then IO.FS.writeFile f "done"
  return ()

@[default_target]
lean_lib Slow where
  extraDepTargets := #[`slow]
"""


def write(root, rel, text):
    """Write `text` to `root/rel` (folders made) and return the path."""
    path = os.path.join(root, rel)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        f.write(text)
    return path


def lake(proj, *args, env=None):
    """Run the suite toolchain's `lake` in `proj`; the finished process."""
    e = dict(os.environ)
    e.update(env or {})
    return subprocess.run([LAKE, *args], cwd=proj, capture_output=True, text=True, timeout=600, env=e)


def make_slow(tmp):
    """The `slow` project, built; the path of `Slow/Open.lean`."""
    proj = os.path.join(tmp, "slow")
    write(proj, "lean-toolchain", TOOLCHAIN)
    write(proj, "lakefile.lean", SLOW_LAKEFILE)
    write(proj, "Slow/Base.lean", "theorem Slow.base : True := trivial\n")
    op = write(proj, "Slow/Open.lean", "import Slow.Base\n\ntheorem Slow.open : 1 + 1 = 2 := sorry\n")
    write(proj, "Slow.lean", "import Slow.Base\nimport Slow.Open\n")
    r = lake(proj, "build", env={"SLOW_MS": "0"})
    assert r.returncode == 0, r.stdout + r.stderr
    return proj, op


class ProjectSettingsTest(unittest.TestCase):
    """What the tabs, the gutter and the status items say when Lake's options did or did not apply."""

    def setUp(self):
        """A scratch folder; no app yet."""
        self.tmp = os.path.realpath(tempfile.mkdtemp(prefix="ideil-project-settings-"))
        self.app = None

    def tearDown(self):
        """Close the app and remove the folder."""
        if self.app is not None:
            self.app.close()
        shutil.rmtree(self.tmp, ignore_errors=True)

    def start(self, paths, **env):
        """Start the app on `paths` (160 x 30) with `env` added."""
        e = {"IDEIL_HOME": os.path.join(self.tmp, "home")}
        e.update(env)
        self.app = App(paths, 160, 30, env=e)
        self.app.wait_start(r"IDEiL")
        return self.app

    def test_no_tick_without_the_projects_options(self):
        """An import edited and not rebuilt: no positive mark anywhere; built again, Lean's error."""
        proj = os.path.join(self.tmp, "lost")
        write(proj, "lean-toolchain", TOOLCHAIN)
        write(proj, "lakefile.toml", 'name = "lost"\ndefaultTargets = ["Lost"]\n\n[leanOptions]\n'
              'autoImplicit = false\n\n[[lean_lib]]\nname = "Lost"\nroots = ["Lost.A", "Lost.B"]\n')
        a = write(proj, "Lost/A.lean", "def Lost.a : Nat := 1\n")
        b = write(proj, "Lost/B.lean",
                  "import Lost.A\ntheorem Lost.t (xs : List α) : xs.length = xs.length := rfl\n")
        r = lake(proj, "build")
        self.assertNotEqual(r.returncode, 0, "Lake rejects B under the project's options")
        self.assertIn("autoImplicit", r.stdout + r.stderr)
        write(proj, "Lost/A.lean", "def Lost.a : Nat := 1\n-- edited, not rebuilt\n")
        app = self.start([b, a], IDEIL_ENGINE="supervised")
        app.wait_for(r"supervised idle \[no project settings\]", timeout=180)
        # the re-check and the declaration marks have had their time
        time.sleep(8)
        app.pump()
        screen = app.text()
        self.assertIn("check: - (no project settings)", screen, "the re-check item")
        self.assertNotIn("✓", screen, "a tick in the status bar")
        # the tabs show their marks while the status bar is hidden
        app.send_keys(HIDE_BAR)
        time.sleep(2)
        app.pump()
        screen = app.text()
        self.assertRegex(app.row(0), r"B\.lean L\? ", "the tab's mark; screen:\n" + screen)
        self.assertNotRegex(screen, r"B\.lean (✓✓|–) ", "a positive mark on a file Lake rejects")
        self.assertNotRegex(screen, r"(✓✓|–) +2 +theorem Lost\.t", "a positive gutter mark")
        self.assertNotIn("✓", screen, "a tick on the screen of a file checked without its options")
        # the import is built (B itself still fails) and the engine restarted: Lean's error
        lake(proj, "build", "Lost.A")
        app.send_keys("<F1>")
        time.sleep(0.5)
        app.send_keys("Restart Engine")
        time.sleep(0.5)
        app.send_keys("<Enter>")
        app.wait_for(r"B\.lean ⊗1", timeout=180)

    def slow_is_clean(self, app):
        """The slow project's file was looked up to the end and checked with `warn.sorry=false`."""
        app.wait_for(r"(supervised|embedded) idle", timeout=180)
        time.sleep(4)
        app.pump()
        screen = app.text()
        self.assertNotIn("[no project settings]", screen)
        self.assertNotIn("took longer", screen)
        self.assertNotIn("was stopped", screen)
        self.assertNotRegex(screen, r"Open\.lean (⚠|⊗|L\?)", "a warning the project switches off")

    def test_trusted_folder_supervised(self):
        """A trusted folder, the supervised worker: the slow lookup ends and its options apply."""
        proj, op = make_slow(self.tmp)
        self.slow_is_clean(self.start([proj, op], IDEIL_ENGINE="supervised"))

    def test_trusted_folder_embedded(self):
        """The same on the built-in engine."""
        proj, op = make_slow(self.tmp)
        self.slow_is_clean(self.start([proj, op], IDEIL_ENGINE="embedded"))

    def test_folder_trusted_while_the_editor_runs(self):
        """Restricted at the start, then trusted through the prompt: the lookup ends, options apply."""
        proj, op = make_slow(self.tmp)
        trust = write(self.tmp, "trust", "")
        app = self.start([proj, op], IDEIL_ENGINE="supervised", IDEIL_TRUST=trust)
        app.wait_for(r"Trust slow\?", timeout=30)
        self.assertIn("engine: - (restricted)", app.text())
        # Stay restricted is selected: Left moves to Trust
        app.send_keys("<Left>")
        app.send_keys("<Enter>")
        app.wait_until(lambda _a: os.path.getsize(trust) > 0, "the trust record", timeout=15)
        self.slow_is_clean(app)

    def test_trust_taken_back_during_the_lookup(self):
        """The record removed while Lake runs: Lake is ended, no timeout is claimed, nothing checks."""
        proj, op = make_slow(self.tmp)
        trust = write(self.tmp, "trust", proj + "\n")
        mark = os.path.join(self.tmp, "lake-finished")
        app = self.start([proj, op], IDEIL_ENGINE="supervised", IDEIL_TRUST=trust,
                         SLOW_MS="12000", SLOW_MARK=mark)
        # the lookup is running: Lake's target sleeps
        time.sleep(4)
        self.assertFalse(os.path.exists(mark))
        self.assertFalse(app.engine_workers(), "a worker before the lookup ended")
        with open(trust, "w") as f:
            f.write("")
        seen = []
        deadline = time.time() + 16
        while time.time() < deadline:
            app.pump()
            seen.append(app.text())
            time.sleep(0.5)
        self.assertFalse(os.path.exists(mark), "Lake ran on after trust was taken back")
        self.assertFalse(app.engine_workers(), "a worker started after trust was taken back")
        self.assertFalse(any("took longer" in s for s in seen), "a stopped lookup shown as a timeout")
        self.assertNotRegex(seen[-1], r"Open\.lean (✓✓|–|⚠)", "a check state from no check")
        self.assertIn("Restricted mode: the Lean engine is off until you trust this folder", seen[-1])


class InstalledAppTest(unittest.TestCase):
    """The terminal programs beside an application folder, on projects whose modules import the CAD view.
    Only the application has the view and `cad-entry`. The tests share one application."""

    @classmethod
    def setUpClass(cls):
        """Stage the application and the terminal programs of this build."""
        root = Path(__file__).resolve().parents[2]
        sys.path.insert(0, str(root / 'tests/engine'))
        try:
            import cad_hosts as cad
        finally:
            sys.path.pop(0)
        cls.cad, cls.root = cad, root
        cls.work = Path(os.path.realpath(tempfile.mkdtemp(prefix="ideil-installed-app-")))
        cls.addClassCleanup(shutil.rmtree, cls.work, ignore_errors=True)
        cls.stage = cls.work / 'dist'
        application = cls.work / 'application'
        cad.run(root, 'bash', 'scripts/cad-distribution.sh', cls.stage, application)
        cad.stage_terminal(cls.work / 'terminal', application / 'Contents')
        shutil.copy(cad.BUILD / "bin/ideil", cls.work / 'terminal')

    def project(self, name, files):
        """A new project with the pinned toolchain and these files."""
        return self.cad.lake_project(self.work / name, files)

    def start(self, files, mode, home, cols=160, rows=30):
        """The terminal editor on `files`, with the engine `mode` and IDEiL's own files in `home`."""
        env = {'IDEIL_ENGINE': mode, 'IDEIL_HOME': str(self.work / home)}
        app = App([str(f) for f in files], cols, rows, env=env,
                  binary=str(self.work / 'terminal/ideil'))
        self.addCleanup(app.close)
        app.wait_start(r'IDEiL')
        return app

    def test_private_dependency_through_terminal_links(self):
        """The settings of a file over a private import come through the editor's library link."""
        cad, private = self.cad, self.stage / 'bin/lake'
        project = self.project("terminal-settings", {
            'lakefile.toml': 'name="terminal"\n[leanOptions]\nautoImplicit=false\n'
                             '[[lean_lib]]\nname="Design"\n[[lean_lib]]\nname="Wrapped"\n',
            'Design.lean': cad.DOC, 'Wrapped.lean': 'import Design\n',
            'Check.lean': 'import Wrapped\ntheorem check (x : α) : x = x := rfl\n'})
        design, check = project / "Design.lean", project / 'Check.lean'
        cad.exact(cad.run(project, private, 'build', 'Wrapped'))
        args = ['--no-build', 'setup-file', check]
        cad.run(project, LAKE, *args, status=3)
        setup = json.loads(cad.run(project, private, *args))
        self.assertIs(setup['options']['autoImplicit'], False)
        for stale in (False, True):
            if stale:
                design.write_text(cad.DOC + '-- source changed\n')
                cad.run(project, private, *args, status=3)
            for mode in ('embedded', 'supervised'):
                with self.subTest(stale=stale, mode=mode):
                    app = self.start([check, design], mode, f'home-{mode}-{stale}')
                    if stale:
                        app.wait_for(r'idle \[no project settings\]', timeout=120)
                        self.assertNotIn('✓', app.text())
                    else:
                        app.wait_for(r'2 Etheorem check', timeout=120)
                        app.wait_for(f'{mode} idle', timeout=120)
                        self.assertNotIn('[no project settings]', app.text())
                        self.assertNotIn('Eimport Wrapped', app.text())
                    app.close()

    def test_build_over_the_cad_view(self):
        """A module that the project builds by default imports the view and is not built. The editor
        advises Build. F7 runs the app's own Lake, and says why. Then the solid that uses the module
        gets its exact volume, without another step."""
        cad = self.cad
        for mode in ('supervised', 'embedded'):
            with self.subTest(mode=mode):
                project = self.project(f"over-{mode}", {
                    'lakefile.toml': 'name="over"\ndefaultTargets=["Parts"]\n[[lean_lib]]\nname="Parts"\n',
                    'Parts.lean': 'import CadView\ndef wall : Nat := 4\n',
                    'Client.lean': 'import CadView\nimport Parts\nopen LeanKernel Solid\n'
                                   + cad.BLOCK.format('(Surd.ofRat (wall : Rat))')})
                app = self.start([project / 'Client.lean'], mode, 'home-build', 240, 60)
                app.wait_for(r'imports not built: Parts; run build \(F7\)', timeout=180)
                self.assertNotRegex(app.text(), r'volume \d')
                app.send_keys('<F7>')
                app.wait_for(r"Parts imports CadView, which comes with IDEiL, so IDEiL's own Lake runs "
                             r"this build", timeout=60)
                app.wait_for(r'\$ \S+/Contents/MacOS/cad-entry --lake \S+ build --no-ansi', timeout=60)
                app.wait_for(r'Build: exit 0 in', timeout=600)
                app.send_keys('<Esc><F10>')
                app.wait_for(r'Client\.lean:4:6 info: volume 24: exact, not proved', timeout=180)
                self.assertNotIn('imports not built', app.text())
                app.close()
        # One private Lake serves both projects.
        self.assertEqual(len(list((self.work / 'home-build/cad-lake').iterdir())), 1)

    def test_build_without_the_cad_view(self):
        """No module that the project builds imports the view: F7 runs the Lake of the toolchain, and
        the app prepares nothing."""
        project = self.project("without", {
            'lakefile.toml': 'name="without"\ndefaultTargets=["Parts"]\n[[lean_lib]]\nname="Parts"\n',
            'Parts.lean': 'def wall : Nat := 4\n', 'Client.lean': 'import CadView\nimport Parts\n'})
        app = self.start([project / 'Client.lean'], 'supervised', 'home-without', 200, 50)
        app.wait_for(r'imports not built: Parts; run build \(F7\)', timeout=180)
        app.send_keys('<F7>')
        app.wait_for(r'Build: exit 0 in', timeout=300)
        self.assertIn('$ lake build --no-ansi', app.text())
        self.assertNotIn('--lake', app.text())
        self.assertFalse((self.work / 'home-without/cad-lake').exists())


if __name__ == "__main__":
    unittest.main()
