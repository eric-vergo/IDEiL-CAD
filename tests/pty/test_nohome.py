# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Terminal tests of a launch without a settings folder: an empty `HOME`, a relative one, no `HOME` and
`IDEIL_HOME=off`.

Each case starts the real `ideil` in an empty working directory with none of the harness's per-file
overrides (so every per-user file takes its default path), edits and saves a file, changes a setting
(Ctrl-B, the side bar) and quits. Nothing may be created outside the edited file's folder and the
run's own temporary folder (an empty or relative `HOME` must not put `.config/ideil-cad/` under the working
directory), and the settings change says once, naming why, that settings last only for the run.

    python3 -m unittest discover -s tests/pty -p test_nohome.py -v

Python because the tests drive the real `ideil` binary through a pseudo-terminal from outside the
process under test, and Python's pty/pexpect/pyte/unittest stack has no Lean equivalent in this
repository.
"""

import os
import shutil
import sys
import tempfile
import time
import unittest

import pexpect
import pyte

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness_py import BIN, ROOT  # noqa: E402

# The harness's per-file overrides: removed, so each file takes its default path.
OVERRIDES = ["IDEIL_HOME", "IDEIL_CONFIG", "IDEIL_THEME", "IDEIL_RECENT", "IDEIL_SESSION",
             "IDEIL_SCRATCH_HISTORY", "IDEIL_AUTOBP", "IDEIL_LIBRARY", "IDEIL_BLUEPRINT_CACHE",
             "IDEIL_TRUST", "IDEIL_RECOVERY", "XDG_CACHE_HOME"]


def files_under(root):
    """Every file and folder below `root`, as paths relative to it, sorted."""
    out = []
    for d, ds, fs in os.walk(root):
        for n in ds + fs:
            out.append(os.path.relpath(os.path.join(d, n), root))
    return sorted(out)


class NoSettingsFolderTest(unittest.TestCase):
    """A launch without a settings folder writes nothing outside the expected places and says so."""

    def setUp(self):
        """A scratch tree: `run/` (the working directory, empty), `work/notes.md`, `tmp/`."""
        self.root = tempfile.mkdtemp(prefix="ideil-nohome-")
        self.run_dir = os.path.join(self.root, "run")
        self.work = os.path.join(self.root, "work")
        self.tmp = os.path.join(self.root, "tmp")
        for d in (self.run_dir, self.work, self.tmp):
            os.makedirs(d)
        self.file = os.path.join(self.work, "notes.md")
        with open(self.file, "w") as f:
            f.write("# Notes\n")

    def tearDown(self):
        """Remove the scratch tree."""
        shutil.rmtree(self.root, ignore_errors=True)

    def launch(self, env):
        """Start `ideil` on the file from the empty working directory with `env` (None removes a
        variable); returns the process and its screen."""
        e = {k: v for k, v in os.environ.items() if k not in OVERRIDES}
        e.update({"TERM": "xterm-256color", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
                  "IDEIL_COLORS": "16", "IDEIL_GIT": "off", "IDEIL_VIEWER": "off", "IDEIL_TRASH": "off",
                  "TMPDIR": self.tmp})
        for k, v in env.items():
            if v is None:
                e.pop(k, None)
            else:
                e[k] = v
        screen = pyte.Screen(100, 30)
        stream = pyte.ByteStream(screen)
        proc = pexpect.spawn(BIN, [self.file], env=e, dimensions=(30, 100), cwd=self.run_dir)
        return proc, screen, stream

    def pump(self, proc, stream, secs):
        """Feed `secs` seconds of output into the screen."""
        stop = time.time() + secs
        while time.time() < stop:
            try:
                stream.feed(proc.read_nonblocking(65536, timeout=0.05))
            except pexpect.TIMEOUT:
                pass
            except pexpect.EOF:
                return

    def wait_for(self, proc, screen, stream, text, secs=20):
        """Pump until `text` is on the screen; whether it came."""
        stop = time.time() + secs
        while time.time() < stop:
            self.pump(proc, stream, 0.1)
            if any(text in line for line in screen.display):
                return True
        return False

    def check_case(self, env, why, first_toggle=False):
        """Edit, save, change a setting and quit under `env`; check the files and the message."""
        proc, screen, stream = self.launch(env)
        try:
            self.assertTrue(self.wait_for(proc, screen, stream, "Notes"), "\n".join(screen.display))
            if first_toggle:  # the setting changed by the very first key
                proc.send("\x02")
                self.assertTrue(self.wait_for(proc, screen, stream, "Settings are kept only"),
                                "\n".join(screen.display))
                proc.send("\x02")
                self.pump(proc, stream, 0.5)
            proc.send("x")
            proc.send("\x13")  # Ctrl-S
            self.assertTrue(self.wait_for(proc, screen, stream, "Saved"), "\n".join(screen.display))
            proc.send("\x02")  # Ctrl-B: the side bar, a setting
            note = f"Settings are kept only until IDEiL quits: no settings folder ({why})"
            if not first_toggle:
                self.assertTrue(self.wait_for(proc, screen, stream, note), "\n".join(screen.display))
            proc.send("\x02")  # back: said once only
            self.pump(proc, stream, 1.0)
            proc.send("\x1b")
            self.pump(proc, stream, 0.5)
            proc.send("\x02")
            self.pump(proc, stream, 1.0)
            self.assertFalse(any(note in line for line in screen.display), "\n".join(screen.display))
            proc.send("\x11")  # Ctrl-Q
            proc.expect(pexpect.EOF, timeout=20)
        finally:
            if proc.isalive():
                proc.terminate(force=True)
        self.assertEqual(files_under(self.run_dir), [])
        self.assertEqual(files_under(self.work), ["notes.md"])
        with open(self.file) as f:
            self.assertEqual(f.read(), "x# Notes\n")
        # nothing beside the three folders; the temporary folder holds no per-user settings file
        self.assertEqual(sorted(os.listdir(self.root)), ["run", "tmp", "work"])
        for p in files_under(self.tmp):
            self.assertNotIn(".config", p)
            self.assertNotIn("Caches", p)

    def screen_text(self, screen):
        """The screen's rows joined into one line, runs of blanks as one space (a wrapped message
        reads whole)."""
        return " ".join(" ".join(line.split()) for line in screen.display)

    def test_trust_without_folder(self):
        """With no settings folder, Trust still trusts the folder, for this run, and says so once."""
        proj = os.path.join(self.work, "proj")
        os.makedirs(proj)
        with open(os.path.join(proj, "lakefile.toml"), "w") as f:
            f.write('name = "proj"\n')
        with open(os.path.join(proj, "A.lean"), "w") as f:
            f.write("def a := 1\n")
        # the checkout's toolchain, never elan's default
        shutil.copy(os.path.join(ROOT, "lean-toolchain"), os.path.join(proj, "lean-toolchain"))
        self.file = os.path.join(proj, "A.lean")
        proc, screen, stream = self.launch({"HOME": ""})
        try:
            self.assertTrue(self.wait_for(proc, screen, stream, "Trust this folder?"),
                            "\n".join(screen.display))
            proc.send("\x1b[D\r")  # Left, Enter: Trust
            note = "Trust is kept only until IDEiL quits: no settings folder (HOME is empty)"
            stop = time.time() + 20
            while time.time() < stop and note not in self.screen_text(screen):
                self.pump(proc, stream, 0.1)
            self.assertIn("Trusted proj", self.screen_text(screen))
            self.assertIn(note, self.screen_text(screen))
            self.assertFalse(any("Restricted mode" in line for line in screen.display))
            proc.send("\x11")  # Ctrl-Q
            proc.expect(pexpect.EOF, timeout=20)
        finally:
            if proc.isalive():
                proc.terminate(force=True)
        self.assertEqual(files_under(self.run_dir), [])

    def test_empty_home(self):
        """HOME set to the empty string: no settings folder, nothing under the working directory."""
        self.check_case({"HOME": ""}, "HOME is empty")

    def test_relative_home(self):
        """HOME set to a relative path: no settings folder, nothing under the working directory."""
        self.check_case({"HOME": "rel"}, "HOME is not an absolute path")

    def test_no_home(self):
        """HOME unset: no settings folder."""
        self.check_case({"HOME": None}, "HOME is not set")

    def test_first_key_a_setting(self):
        """The very first key changes a setting: said at once."""
        self.check_case({"HOME": ""}, "HOME is empty", first_toggle=True)

    def test_ideil_home_off(self):
        """IDEIL_HOME=off: no settings folder."""
        self.check_case({"IDEIL_HOME": "off"}, "IDEIL_HOME=off")


if __name__ == "__main__":
    unittest.main()
