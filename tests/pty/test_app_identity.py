# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Terminal test of the app's own identity in the home folder: a session in a fresh home leaves
files under the app's own names only (Ideil/Core/AppIdentity.lean: the settings folder
`~/.config/ideil-cad`, the cache folder `~/Library/Caches/ideil-cad`), never under the names of
the installed IDEiL (`~/.config/ideil`, `~/Library/Caches/ideil`, `ideil-recover`, its bundle
identifier).

The real `ideil` starts on a Lake project in a fresh home folder with none of the harness's
per-file overrides, so every per-user file takes its default path. As a user would, the test trusts
the folder at the prompt, edits and saves the file, changes a setting (Ctrl-B, the side bar), closes
the tab and quits. The test build's hardware-id hook reads the id as unknown, so the run also keeps
the computer's id in the cache folder. Then every file and folder the run made in the home folder
lies under the app's own folders, the trust record, the settings file and the kept id are there,
and the run's temporary folder holds no recovery folder.

It drives the terminal editor, not the app on the stub backend: the settings, trust, session,
recovery and cache code is the same in both, and what only the app keeps per user (WebKit's data,
the preferences domain, the saved window state) macOS files under the bundle identifier, which the
stub-suite unit LeanTests/AppIdentity.lean and `scripts/app_identity.py check-bundle` check.

    python3 -m unittest discover -s tests/pty -p test_app_identity.py -v

Python because the test drives the real `ideil` binary through a pseudo-terminal from outside the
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
from harness_py import BIN, IDENTITY, ROOT  # noqa: E402

# The harness's per-file overrides: removed, so each file takes its default path.
OVERRIDES = ["IDEIL_HOME", "IDEIL_CONFIG", "IDEIL_THEME", "IDEIL_RECENT", "IDEIL_SESSION",
             "IDEIL_SCRATCH_HISTORY", "IDEIL_AUTOBP", "IDEIL_LIBRARY", "IDEIL_BLUEPRINT_CACHE",
             "IDEIL_TRUST", "IDEIL_RECOVERY", "XDG_CACHE_HOME"]
# The app's own folders in the home folder, and the folders above them.
OWN = [os.path.join(".config", IDENTITY["folder"]),
       os.path.join("Library", "Caches", IDENTITY["folder"]),
       os.path.join(".cache", IDENTITY["folder"])]
ABOVE = {".config", "Library", os.path.join("Library", "Caches"), ".cache"}
# The names of the installed IDEiL: its folder, its recovery folder, its bundle identifier.
OTHER = {"ideil", "ideil-recover"}
OTHER_ID = "io.github.eric-vergo.ideil"


def files_under(root):
    """Every file and folder below `root`, as paths relative to it, sorted."""
    out = []
    for d, ds, fs in os.walk(root):
        for n in ds + fs:
            out.append(os.path.relpath(os.path.join(d, n), root))
    return sorted(out)


def misplaced(paths):
    """The paths (relative to a home folder) that are neither one of the app's own folders, a path
    below one, nor a folder above one."""
    return [p for p in paths if p not in ABOVE
            and not any(p == o or p.startswith(o + os.sep) for o in OWN)]


def others(paths):
    """The paths that name the installed IDEiL: a component that is its folder or recovery folder,
    or a name that holds its bundle identifier (and not this app's)."""
    return [p for p in paths
            if any(c in OTHER or (OTHER_ID in c and IDENTITY["bundleId"] not in c)
                   for c in p.split(os.sep))]


class AppIdentityHomeTest(unittest.TestCase):
    """A session in a fresh home leaves files under the app's own names only."""

    def setUp(self):
        """A scratch tree: `home/` (empty), `run/` (the working directory), `tmp/` (TMPDIR) and
        `work/proj`, a Lake project with the checkout's toolchain and one file."""
        self.root = os.path.realpath(tempfile.mkdtemp(prefix="ideil-identity-"))
        self.home = os.path.join(self.root, "home")
        self.run_dir = os.path.join(self.root, "run")
        self.tmp = os.path.join(self.root, "tmp")
        self.proj = os.path.join(self.root, "work", "proj")
        for d in (self.home, self.run_dir, self.tmp, self.proj):
            os.makedirs(d)
        os.chmod(self.tmp, 0o700)
        with open(os.path.join(self.proj, "lakefile.toml"), "w") as f:
            f.write('name = "proj"\n')
        shutil.copy(os.path.join(ROOT, "lean-toolchain"), os.path.join(self.proj, "lean-toolchain"))
        self.file = os.path.join(self.proj, "A.lean")
        with open(self.file, "w") as f:
            f.write("def a := 1\n")

    def tearDown(self):
        """Remove the scratch tree."""
        shutil.rmtree(self.root, ignore_errors=True)

    def launch(self):
        """Start `ideil` on the project and its file in the fresh home, from the working directory,
        with none of the per-file overrides; returns the process and its screen."""
        e = {k: v for k, v in os.environ.items() if k not in OVERRIDES}
        e.update({"TERM": "xterm-256color", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
                  "IDEIL_COLORS": "16", "IDEIL_GIT": "off", "IDEIL_VIEWER": "off",
                  "IDEIL_TRASH": "off", "HOME": self.home, "TMPDIR": self.tmp,
                  # the hardware id reads as unknown, so the computer's id is kept in the cache
                  # folder (Recovery.idFile): the run writes a cache
                  "IDEIL_TEST_HOST_ID": "unread"})
        screen = pyte.Screen(120, 30)
        stream = pyte.ByteStream(screen)
        proc = pexpect.spawn(BIN, [self.proj, self.file], env=e, dimensions=(30, 120),
                             cwd=self.run_dir)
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

    def text(self):
        """The file's text on disk."""
        with open(self.file) as f:
            return f.read()

    def wait_for(self, proc, screen, stream, text, secs=30):
        """Pump until `text` is on the screen; whether it came."""
        stop = time.time() + secs
        while time.time() < stop:
            self.pump(proc, stream, 0.1)
            if any(text in line for line in screen.display):
                return True
        return False

    def test_session_leaves_files_under_the_apps_names_only(self):
        """Trust, edit and save, a setting, close the tab, quit: the files are the app's own."""
        proc, screen, stream = self.launch()
        trust = os.path.join(self.home, OWN[0], "trust")
        try:
            self.assertTrue(self.wait_for(proc, screen, stream, "Trust proj?"),
                            "\n".join(screen.display))
            proc.send("\x1b[D\r")  # Left, Enter: Trust
            stop = time.time() + 20
            while time.time() < stop and not (os.path.isfile(trust) and os.path.getsize(trust)):
                self.pump(proc, stream, 0.1)
            proc.send("-- x")
            self.pump(proc, stream, 0.5)
            proc.send("\x13")  # Ctrl-S
            stop = time.time() + 30
            while time.time() < stop and self.text() != "-- xdef a := 1\n":
                self.pump(proc, stream, 0.1)
            self.assertEqual(self.text(), "-- xdef a := 1\n", "\n".join(screen.display))
            proc.send("\x02")  # Ctrl-B: the side bar, a setting
            self.pump(proc, stream, 1.0)
            proc.send("\x17")  # Ctrl-W: close the tab
            self.pump(proc, stream, 1.0)
            proc.send("\x11")  # Ctrl-Q
            proc.expect(pexpect.EOF, timeout=30)
        finally:
            if proc.isalive():
                proc.terminate(force=True)
        made = files_under(self.home)
        self.assertEqual(others(made), [], "a file under the installed IDEiL's names")
        self.assertEqual(misplaced(made), [], "a file outside the app's own folders")
        with open(trust) as f:
            self.assertIn(self.proj, f.read().split("\n"), "the trust record")
        self.assertTrue(os.path.isfile(os.path.join(self.home, OWN[0], "config")), made)
        self.assertTrue(os.path.isfile(os.path.join(self.home, OWN[1], "host", "id")), made)
        self.assertEqual(others(files_under(self.tmp)), [], "a recovery folder of IDEiL's")
        self.assertFalse(any(n.endswith("-recover") for n in os.listdir(self.tmp)),
                         os.listdir(self.tmp))


class PathRulesTest(unittest.TestCase):
    """The rules of the check above, on planted paths (nothing is started)."""

    def test_a_path_on_the_installed_apps_name_fails(self):
        """A trust record under `~/.config/ideil`, a cache under `~/Library/Caches/ideil` and the
        installed app's preferences are each caught; the app's own folders are not."""
        own = [".config", OWN[0], os.path.join(OWN[0], "trust"), "Library",
               os.path.join("Library", "Caches"), os.path.join(OWN[1], "host", "id")]
        self.assertEqual(others(own) + misplaced(own), [])
        planted = [os.path.join(".config", "ideil", "trust"),
                   os.path.join("Library", "Caches", "ideil", "library"),
                   os.path.join("Library", "Preferences", OTHER_ID + ".plist")]
        for p in planted:
            self.assertEqual(others([p]), [p], p)
            self.assertEqual(misplaced([p]), [p], p)


if __name__ == "__main__":
    unittest.main()
