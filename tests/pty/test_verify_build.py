# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Terminal tests of Help: Verify This Build: the terminal editor beside a test app runs the command
from the palette, shows the report in a dialog, and gives the same result as `ideil --verify-build`.

    python3 -m unittest discover -s tests/pty -p test_verify_build.py -v

The test app is made by `tests/build/verify-build.sh fixture` with this build's `ideil` beside it
(as `scripts/bundle-app.sh` puts the terminal editor beside IDEiL-CAD.app), so the app is found the way
a user's is. Python because the tests drive the real binary through a pseudo-terminal from outside
the process under test, and Python's pty/pexpect/pyte/unittest stack has no Lean equivalent in
this repository.
"""

import os
import pty
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness_py import IDENTITY, App, BIN, ROOT  # noqa: E402

GROUPS = ("Source", "Build record", "Programs", "Other files", "Manual", "Terminal editor",
          "Signature")


class VerifyBuildTest(unittest.TestCase):
    def setUp(self):
        """Make a test app with this build's `ideil` beside it, and a file to open."""
        self.tmp = os.path.realpath(tempfile.mkdtemp(prefix="ideil-verify-"))
        self.dir = os.path.join(self.tmp, "dist")
        r = subprocess.run(["bash", os.path.join(ROOT, "tests/build/verify-build.sh"), "fixture",
                            self.dir, BIN], capture_output=True, text=True, cwd=ROOT)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.bin = os.path.join(self.dir, "ideil")
        self.path = os.path.join(self.tmp, "a.lean")
        with open(self.path, "w") as f:
            f.write("def a : Nat := 1\n")
        self.apps = []

    def tearDown(self):
        """Close every app and remove the temporary directory."""
        for a in self.apps:
            a.close()
        shutil.rmtree(self.tmp, ignore_errors=True)

    def verify(self, cols=100, rows=30):
        """Start the terminal editor beside the test app, run Help: Verify This Build from the
        palette and wait for the report; the app and its screen."""
        a = App(self.path, cols, rows, env={"IDEIL_ENGINE": "off"}, binary=self.bin)
        self.apps.append(a)
        a.wait_start(r"Ln 1, Col 1")
        a.send_keys("<F1>")
        a.wait_for(r"IDEiL commands")
        a.send_keys("Verify This Build")
        a.wait_for(r"Help: Verify This Build")
        a.send_keys("<Enter>")
        a.wait_for(r"This build (matches|differs|could not)", timeout=60)
        return a, a.text()

    def printed(self):
        """`ideil --verify-build` of the same program: its exit status and output."""
        r = subprocess.run([self.bin, "--verify-build"], capture_output=True, text=True,
                           env=dict(os.environ, IDEIL_CONFIG="off"), timeout=120)
        return r.returncode, r.stdout

    @staticmethod
    def group_lines(text):
        """Each group's line (`<name> <verdict> <detail>`) as found in `text`, by name."""
        out = {}
        for g in GROUPS:
            m = re.search(r"%s +(matches|differs|absent|not checked) +[^│\n]*" % re.escape(g), text)
            if m:
                out[g] = re.sub(r"\s+$", "", m.group(0))
        return out

    def test_matches_in_the_terminal_as_printed(self):
        """A fresh test app: the dialog says it matches, every group matches, the toolchain's
        runtime line is there; Esc closes it; `ideil --verify-build` gives the same verdict and
        group lines."""
        a, t = self.verify()
        self.assertIn("This build matches its build manifests.", t)
        lines = self.group_lines(t)
        self.assertEqual(sorted(lines), sorted(GROUPS), t)
        for g, line in lines.items():
            self.assertRegex(line, r"%s +matches" % re.escape(g))
        self.assertIn("The Lean toolchain's runtime is not in the app", t)
        self.assertIn("[Close]", t)
        self.assertIn("Verify This Build: matches", t)  # the message line
        a.send_keys("<Esc>")
        a.wait_for_not(r"This build matches")
        code, out = self.printed()
        self.assertEqual(code, 0, out)
        self.assertIn("This build matches its build manifests.", out)
        self.assertEqual(self.group_lines(out), lines)

    def test_flipped_byte_named_in_the_terminal_as_printed(self):
        """A flipped byte in a resource of the app: the dialog names the file under Other files, as
        `ideil --verify-build` does."""
        p = os.path.join(self.dir, IDENTITY["bundle"], "Contents/Resources/other.css")
        with open(p, "rb") as f:
            b = bytearray(f.read())
        b[2] ^= 1
        with open(p, "wb") as f:
            f.write(b)
        a, t = self.verify()
        self.assertRegex(t, r"This build differs from its build manifests: \d+ problems?\.")
        self.assertIn("first: Contents/Resources/other.css: changed", t)
        lines = self.group_lines(t)
        self.assertRegex(lines.get("Other files", ""), r"Other files +differs")
        code, out = self.printed()
        self.assertEqual(code, 1, out)
        self.assertIn("  Contents/Resources/other.css: changed", out)
        self.assertEqual(self.group_lines(out), lines)

    def test_close(self):
        """Esc while the dialog is up (running or done) closes it and the editor goes on."""
        a, _ = self.verify()
        a.send_keys("<Esc>")
        a.wait_for_not(r"Verify This Build")
        a.send_keys("x")
        a.wait_for(r"xdef a")

    def test_planted_name_prints_no_control_sequence(self):
        """A file name planted in the app with escape sequences (retitle the terminal, clear the
        screen, change the colour): `ideil --verify-build` run in a pseudo-terminal sends no escape
        or bell byte, and the name still reads, its controls as pictures, under Other files."""
        name = "x\x1b]0;PWNED\x07\x1b[2J\x1b[31mred"
        with open(os.path.join(self.dir, IDENTITY["bundle"], "Contents/Resources", name), "w"):
            pass
        pid, fd = pty.fork()
        if pid == 0:
            try:  # the child: on a failed exec it ends at once, running no exit hook of the parent's
                os.environ["IDEIL_CONFIG"] = "off"
                os.execv(self.bin, [self.bin, "--verify-build"])
            finally:
                os._exit(127)
        out = bytearray()
        while True:
            try:
                chunk = os.read(fd, 65536)
            except OSError:
                break
            if not chunk:
                break
            out += chunk
        _, status = os.waitpid(pid, 0)
        os.close(fd)
        self.assertEqual(os.waitstatus_to_exitcode(status), 1, out)
        self.assertNotIn(b"\x1b", out)
        self.assertNotIn(b"\x07", out)
        text = out.decode("utf-8", "replace")
        self.assertIn("Contents/Resources/x\u241b]0;PWNED\u2407\u241b[2J\u241b[31mred: not in "
                      "BUILD-OUTPUTS.json", text)
        self.assertRegex(text, r"Other files +differs")


if __name__ == "__main__":
    unittest.main()
