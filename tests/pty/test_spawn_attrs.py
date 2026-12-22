# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Tests of the crash ports of IDEiL's children.

A child spawned from a process that runs under a terminal's crash reporter does not inherit the
reporter: a stand-in reporter (a Mach port set as this process's task-level EXC_CRASH handler, as
VS Code's Crashpad does for its terminal) records one "dump" for an aborting direct child (the
control: the engine aborting in its own process) and none for the supervised worker that aborts on
the deep-recursion fixture. The worker's crash reaches the system's reporter, which writes its
small report; the control's does not (the stand-in answers it).

    python3 -m unittest discover -s tests/pty -p test_spawn_attrs.py -v

`IDEIL_SPAWN_TEST_BIN_DIR` points the test at another build's `ideil-engine` (the parent commit's,
to show that it fails there). The scheduling classes are checked by `LeanTests/SpawnClass.lean`.

Python because the check owns a Mach exception port through ctypes from outside the processes
under test, as `scripts/crashpad_off.py` does for the suites.
"""

import os
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness_py import ROOT, private_tmpdir  # noqa: E402

sys.path.insert(0, os.path.join(ROOT, "scripts"))
import crashpad_off  # noqa: E402

BIN_DIR = os.environ.get("IDEIL_SPAWN_TEST_BIN_DIR") or os.path.join(ROOT, ".lake", "build", "bin")
ENGINE = os.path.join(BIN_DIR, "ideil-engine")
DEEP = os.path.join(ROOT, "tests", "fixtures", "faults", "deep_recursion.lean")
DARWIN = sys.platform == "darwin"


class CrashCatcher:
    """A stand-in crash reporter: `crashpad_off.QuietCrashes` installed as this task's EXC_CRASH
    handler, inherited by every child started while it is installed, writing one file into
    `folder` per crash. It answers each crash as handled, so the system's crash reporter writes no
    report for a child that keeps the handler (and shows no dialog)."""

    def __init__(self, folder):
        """Install the handler; each crash it answers writes `dump-<n>` into `folder`."""
        self.folder = folder
        self.quiet = crashpad_off.QuietCrashes(on_crash=self._dump)
        self.quiet.install()

    @property
    def count(self):
        """The number of crashes answered so far."""
        return self.quiet.count

    def _dump(self, n):
        """Write the n-th crash's file."""
        with open(os.path.join(self.folder, "dump-%d" % n), "w") as f:
            f.write("crash message\n")

    def close(self):
        """Uninstall (no handler, as `crashpad_off.detach` left it), stop the thread, free the
        port."""
        self.quiet.close()


@unittest.skipUnless(DARWIN, "macOS scheduling classes and Mach exception ports")
class CrashPortsTest(unittest.TestCase):
    def test_aborting_worker_leaves_no_dump(self):
        """Under a terminal's crash reporter (here a stand-in), the supervised worker that aborts on
        the deep-recursion fixture writes no dump into the reporter's folder; the engine aborting on
        the same fixture in its own process (embedded: no worker, so no reset), a direct child of
        this process, does (the control). The control is not an app (an aborting Python is, and
        macOS shows a dialog for it) and the stand-in answers its crash, so it leaves no report.
        The reporter's folder is made in the suite's private TMPDIR and removed at the end."""
        folder = tempfile.mkdtemp(prefix="ideil-crash-", dir=private_tmpdir())
        c = CrashCatcher(folder)
        try:
            subprocess.run([ENGINE, "--engine", "embedded", "--diags", DEEP],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=120)
            deadline = time.monotonic() + 5
            while c.count < 1 and time.monotonic() < deadline:
                time.sleep(0.05)
            self.assertEqual(c.count, 1, "the stand-in reporter saw no crash of the control")
            r = subprocess.run([ENGINE, "--engine", "supervised", "--timeout", "60000", "--diags",
                                DEEP], capture_output=True, text=True, timeout=120)
            self.assertIn("worker exited (exit code 134): Stack overflow", r.stderr, r.stderr[-400:])
            time.sleep(1)
            self.assertEqual(sorted(os.listdir(folder)), ["dump-1"],
                             "dumps from IDEiL's children: %s" % os.listdir(folder))
        finally:
            c.close()
            shutil.rmtree(folder, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
