# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""The terminal editor written beside the app bundle runs the app's supervised worker.

`scripts/bundle-app.sh` writes the terminal editor beside the bundle (`dist/ideil`) with relative links
to the bundle's worker and to the folder of the libraries that come with the app
(`scripts/build-manifest.py beside`: `ideil-engine`, `ideil-engine-rt`, `libideil_engine.dylib`,
`lean-libs`). These tests make that layout in a scratch folder from the checkout's built binaries (a
stand-in bundle holding copies of the worker, the launcher and the engine library, and a folder of
libraries whose list is empty, as every bundle has one; the app itself is never started), with the
links written by the same code as the bundle step:

* **Beside the bundle**: the terminal editor's status bar names the supervised engine, and its worker
  is the program beside it, which leads into the bundle; the folder of libraries beside it leads to the
  bundle's; no fallback message.
* **Moved away from the bundle**: a copy of the terminal editor alone, with the links copied beside it
  (they lead nowhere there), finds no worker: it uses the embedded engine and says so once on the
  message line.

Each test starts the editor under the pty harness (an isolated home, `IDEIL_WORKER_EXE` removed and
`PATH` without any folder that holds a worker, so the worker can come only from beside the editor).
Python because the tests drive the real binary from outside through a pseudo-terminal (harness_py.py);
Lean has no pty test stack here.
"""

import os
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness_py import IDENTITY, App, ROOT  # noqa: E402

BIN = os.path.join(ROOT, ".lake", "build", "bin")
LIB = os.path.join(ROOT, ".lake", "build", "lib", "libideil_engine.dylib")
FALLBACK = "Supervised engine unavailable"
# no folder of this `PATH` holds an `ideil-engine` (the test build looks there last)
PLAIN_PATH = "/usr/bin:/bin:/usr/sbin:/sbin"


class TerminalBesideBundleTest(unittest.TestCase):
    """The worker of the terminal editor beside a stand-in bundle, and without it."""

    def setUp(self):
        """A scratch folder with the layout of the bundle step's output; no app yet."""
        for f in ("ideil", "ideil-engine", "ideil-engine-rt"):
            if not os.access(os.path.join(BIN, f), os.X_OK):
                self.fail("no .lake/build/bin/%s (lake build ideil ideil-engine ideil-engine-rt)" % f)
        if not os.path.isfile(LIB):
            self.fail("no .lake/build/lib/libideil_engine.dylib (lake build ideil-engine-lib)")
        self.tmp = os.path.realpath(tempfile.mkdtemp(prefix="ideil-beside-"))
        self.out = os.path.join(self.tmp, "dist")
        app = os.path.join(self.out, IDENTITY["bundle"], "Contents")
        os.makedirs(os.path.join(app, "MacOS"))
        os.makedirs(os.path.join(app, "Frameworks"))
        os.makedirs(os.path.join(app, "Resources", "lean-libs"))
        with open(os.path.join(app, "Resources", "lean-libs", "libraries.txt"), "w"):
            pass
        for f in ("ideil-engine", "ideil-engine-rt"):
            shutil.copy2(os.path.join(BIN, f), os.path.join(app, "MacOS", f))
        shutil.copy2(LIB, os.path.join(app, "Frameworks", "libideil_engine.dylib"))
        shutil.copy2(os.path.join(BIN, "ideil"), os.path.join(self.out, "ideil"))
        r = subprocess.run([sys.executable, "-I", os.path.join(ROOT, "scripts", "build-manifest.py"),
                            "beside", self.out, os.path.join(self.out, IDENTITY["bundle"]), "--make"],
                           capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.doc = os.path.join(self.tmp, "Probe.lean")
        with open(self.doc, "w") as f:
            f.write("theorem probe : 1 + 1 = 2 := rfl\n")
        self.app = None

    def tearDown(self):
        """Close the app and remove the folder."""
        if self.app is not None:
            self.app.close()
        shutil.rmtree(self.tmp, ignore_errors=True)

    def start(self, binary):
        """The terminal editor `binary` on the probe file, with no worker from anywhere else."""
        self.app = App(self.doc, cols=140, rows=30, binary=binary,
                       env={"IDEIL_WORKER_EXE": None, "IDEIL_ENGINE": None, "PATH": PLAIN_PATH})
        return self.app

    def test_beside_the_bundle_runs_the_supervised_worker(self):
        """The editor beside the stand-in bundle: the supervised engine, its worker the program
        beside the editor, which leads into the bundle, and the folder of libraries beside the
        editor a relative link to the bundle's."""
        app = self.start(os.path.join(self.out, "ideil"))
        app.wait_for(r"supervised idle", timeout=120)
        self.assertNotIn(FALLBACK, app.text())
        commands = []
        for pid in app.engine_workers():
            r = subprocess.run(["ps", "-o", "command=", "-p", str(pid)], capture_output=True,
                               text=True)
            commands.append(r.stdout.strip())
        self.assertTrue(commands, "no engine worker runs: %r" % app.descendants())
        # (the program path may hold spaces: the command line is compared by its prefix)
        prog = os.path.join(self.out, "ideil-engine-rt")
        self.assertTrue(commands[0].startswith(prog + " "),
                        "the worker is not the one beside the editor: %r" % commands)
        self.assertTrue(os.path.realpath(prog).startswith(os.path.join(os.path.realpath(self.out),
                                                                       IDENTITY["bundle"]) + "/"),
                        "the worker beside the editor does not lead into the bundle: %r" % prog)
        libs = os.path.join(self.out, "lean-libs")
        self.assertTrue(os.path.islink(libs) and not os.path.isabs(os.readlink(libs)),
                        "no relative link lean-libs beside the editor")
        self.assertTrue(os.path.samefile(libs, os.path.join(self.out, IDENTITY["bundle"], "Contents",
                                                            "Resources", "lean-libs")),
                        "the folder of libraries beside the editor is not the bundle's")

    def test_moved_away_from_the_bundle_uses_the_embedded_engine_and_says_so(self):
        """A copy of the editor alone, with the links beside it leading nowhere: no worker is found;
        the embedded engine checks the file, and the message line says so once."""
        alone = os.path.join(self.tmp, "alone")
        os.makedirs(alone)
        shutil.copy2(os.path.join(self.out, "ideil"), os.path.join(alone, "ideil"))
        for f in ("ideil-engine", "ideil-engine-rt", "libideil_engine.dylib", "lean-libs"):
            shutil.copy(os.path.join(self.out, f), os.path.join(alone, f), follow_symlinks=False)
        self.assertFalse(os.path.exists(os.path.join(alone, "ideil-engine")))
        app = self.start(os.path.join(alone, "ideil"))
        app.wait_for(FALLBACK, timeout=60)
        app.wait_for(r"embedded", timeout=60)
        self.assertEqual(app.engine_workers(), [], "a worker runs: %r" % app.descendants())
        # said once: after another message takes the message line, it does not come back
        app.send_keys("<F1>View: Toggle Status Bar Visibility<Enter>")
        app.wait_for("Status bar hidden", timeout=20)
        end = time.time() + 4
        seen_again = False
        while time.time() < end:
            if FALLBACK in app.text():
                seen_again = True
            time.sleep(0.05)
        self.assertFalse(seen_again, "the fallback message came back")


if __name__ == "__main__":
    unittest.main()
