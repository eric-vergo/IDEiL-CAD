# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Terminal tests: every per-user file follows the settings directory.

The app runs with HOME a fresh directory of its own and IDEIL_CONFIG pointing into another one, the
other per-file variables unset (their defaults), and writes each kind of settings file: the theme
editor's Save, the palette's recent commands, the config and the session at the quit. Nothing may
appear under HOME; every file lands beside IDEIL_CONFIG. With IDEIL_THEME=off the editor's Save
writes nothing anywhere and says so.

    python3 -m unittest discover -s tests/pty -p test_settings_directory.py -v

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

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness_py import App  # noqa: E402


def files_under(d):
    """Every file and directory below `d`, relative, sorted."""
    out = []
    for root, dirs, files in os.walk(d):
        for n in dirs + files:
            out.append(os.path.relpath(os.path.join(root, n), d))
    return sorted(out)


class SettingsDirTest(unittest.TestCase):
    def setUp(self):
        """A home, a settings directory and a project folder, each a fresh temporary directory."""
        self.tmp = tempfile.mkdtemp(prefix="ideil-settings-dir-")
        self.home = os.path.join(self.tmp, "home")
        self.cfg = os.path.join(self.tmp, "settings")
        self.proj = os.path.join(self.tmp, "proj")
        for d in (self.home, self.cfg, self.proj):
            os.makedirs(d)
        self.path = os.path.join(self.proj, "a.lean")
        with open(self.path, "w") as f:
            f.write("theorem t : True := trivial\n")
        self.apps = []

    def tearDown(self):
        """Close every app and remove the temporary directories."""
        for a in self.apps:
            a.close()
        shutil.rmtree(self.tmp, ignore_errors=True)

    def open(self, **env):
        """Start the app on the file with HOME and IDEIL_CONFIG set and the per-file variables
        unset (each file's default), plus `env`; wait for the title bar."""
        e = {"IDEIL_ENGINE": "off", "HOME": self.home, "CFFIXED_USER_HOME": self.home,
             "IDEIL_CONFIG": os.path.join(self.cfg, "config"), "IDEIL_THEME": None,
             "IDEIL_SESSION": None, "IDEIL_RECENT": None, "IDEIL_SCRATCH_HISTORY": None,
             "IDEIL_BLUEPRINT_CACHE": None, "IDEIL_HOME": None}
        e.update(env)
        a = App(self.path, 120, 40, env=e)
        self.apps.append(a)
        a.wait_start(r"IDEiL  ")
        return a

    def test_every_file_follows_ideil_config(self):
        """The theme editor's Save, the palette history, the config and the session all
        land in IDEIL_CONFIG's directory; HOME stays empty."""
        a = self.open()
        a.send_keys("<F1>Color Theme Editor<Enter>")
        a.wait_for(r"\[Save\]")
        a.send_keys("<C-s>")
        a.wait_for(r"Theme saved to " + self.cfg.replace("/", ".") + ".theme.conf", 10)
        a.send_keys("<Esc>")
        a.wait_for_not(r"\[Save\]")
        a.send_keys("<C-q>")
        a.wait_exit(15)
        self.assertEqual(files_under(self.home), [], "nothing under HOME")
        got = files_under(self.cfg)
        for f in ("theme.conf", "commands", "config", "sessions"):
            self.assertIn(f, got, "%s beside IDEIL_CONFIG (%s)" % (f, got))

    def test_ideil_home_moves_every_file(self):
        """IDEIL_HOME=<dir> (no IDEIL_CONFIG) takes every file with it."""
        root = os.path.join(self.tmp, "ideilhome")
        a = self.open(IDEIL_CONFIG=None, IDEIL_HOME=root)
        a.send_keys("<F1>Color Theme Editor<Enter>")
        a.wait_for(r"\[Save\]")
        a.send_keys("<C-s>")
        a.wait_for(r"Theme saved to", 10)
        a.send_keys("<Esc><C-q>")
        a.wait_exit(15)
        self.assertEqual(files_under(self.home), [], "nothing under HOME")
        got = files_under(root)
        for f in ("theme.conf", "commands", "config", "sessions"):
            self.assertIn(f, got, "%s under IDEIL_HOME (%s)" % (f, got))

    def test_theme_off_editor_save_writes_nothing(self):
        """With IDEIL_THEME=off the editor's Save writes no file (not
        ~/.config/ideil-cad/theme.conf) and the status line says so."""
        a = self.open(IDEIL_THEME="off", IDEIL_SESSION="off")
        a.send_keys("<F1>Color Theme Editor<Enter>")
        a.wait_for(r"\[Save\]")
        a.send_keys("<C-s>")
        a.wait_for(r"Theme not saved \(no theme file", 10)
        time.sleep(0.5)
        a.send_keys("<Esc><C-q>")
        a.wait_exit(15)
        self.assertEqual(files_under(self.home), [], "nothing under HOME")
        self.assertNotIn("theme.conf", files_under(self.cfg))


if __name__ == "__main__":
    unittest.main()
