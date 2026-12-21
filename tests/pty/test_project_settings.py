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

    def test_private_dependency_through_terminal_links(self):
        """Only the application has cad-entry. Follow the editor's library link."""
        root = Path(__file__).resolve().parents[2]
        sys.path.insert(0, str(root / 'tests/engine'))
        try:
            import cad_hosts as cad
        finally:
            sys.path.pop(0)
        work = Path(self.tmp)
        stage = work / 'dist'
        source = work / 'application'
        terminal = work / 'terminal'
        cad.run(root, 'bash', 'scripts/cad-distribution.sh', stage, source)
        build = source / 'Contents'
        cad.stage_terminal(terminal, build)
        shutil.copy(cad.BUILD / "bin/ideil", terminal)
        project = work / "terminal-settings"
        project.mkdir()
        shutil.copy(root / "lean-toolchain", project)
        (project / 'lakefile.toml').write_text(
            'name="terminal"\n[leanOptions]\nautoImplicit=false\n'
            '[[lean_lib]]\nname="Design"\n[[lean_lib]]\nname="Wrapped"\n')
        design = project / "Design.lean"
        design.write_text(cad.DOC)
        (project / 'Wrapped.lean').write_text('import Design\n')
        check = project / 'Check.lean'
        check.write_text('import Wrapped\ntheorem check (x : α) : x = x := rfl\n')
        private = stage / 'bin/lake'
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
                    home = work / f'home-{mode}-{stale}'
                    env = {'IDEIL_ENGINE': mode, 'IDEIL_HOME': str(home)}
                    app = App([str(check), str(design)], 160, 30, env=env, binary=str(terminal / 'ideil'))
                    try:
                        app.wait_start(r'IDEiL')
                        if stale:
                            app.wait_for(r'idle \[no project settings\]', timeout=120)
                            self.assertNotIn('✓', app.text())
                        else:
                            app.wait_for(r'2 Etheorem check', timeout=120)
                            app.wait_for(f'{mode} idle', timeout=120)
                            self.assertNotIn('[no project settings]', app.text())
                            self.assertNotIn('Eimport Wrapped', app.text())
                    finally:
                        app.close()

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


if __name__ == "__main__":
    unittest.main()
