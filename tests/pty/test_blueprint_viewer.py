# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
"""Terminal test of the blueprint viewer, with a fake viewer binary.

`IDEIL_VIEWER=force` (tests only) skips the window-server checks and `IDEIL_GUI_BIN` names a fake
`ideil-gui` (a shell script) that records its arguments, prints a `jump` line for
`lean:decl/Test.thm_a` the way `ideil-gui --viewer` reports a click on a node's Lean link, then
`closed`, and exits. The terminal must start it with `--viewer -` and the served URL on its standard
input (never on its command line), read the line, jump to the declaration (A.lean line 3), answer
the window's Lean button without showing the site's token, and say the viewer closed.

    python3 -m unittest discover -s tests/pty -p test_blueprint_viewer.py -v

Python because it drives the real `ideil` binary through a pseudo-terminal from outside the process
under test (pexpect, pyte), with a shell script standing in for the viewer.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness_py import App, ROOT  # noqa: E402

MKPROJ = os.path.join(ROOT, "tests", "fixtures", "blueprint", "mkproj.sh")

# The fake viewer reports its jump and its close when the test says so (the files `go` and
# `close` in its directory), not after fixed sleeps: on a loaded machine a message shown for
# 0.5 s can come and go between two reads of the screen. It writes the address first and its
# arguments last, each file whole under its final name (a rename), so a test that has seen
# viewer-args.txt can read both.
FAKE_VIEWER = """#!/bin/sh
d="%s"
read url
echo "$url" > "$d/viewer-url.tmp" && mv "$d/viewer-url.tmp" "$d/viewer-url.txt"
echo "$@" > "$d/viewer-args.tmp" && mv "$d/viewer-args.tmp" "$d/viewer-args.txt"
while [ ! -e "$d/go" ]; do sleep 0.05; done
printf 'jump\\t1\\tlean:decl/Test.thm_a\\t%%s\\t\\n' "$url"
while [ ! -e "$d/lean" ]; do sleep 0.05; done
printf 'jump\\t1\\t%%s\\n' "$url"
while [ ! -e "$d/close" ]; do sleep 0.05; done
printf 'closed\\t1\\t\\n'
"""


class B8ViewerTest(unittest.TestCase):
    def setUp(self):
        """Build a temporary fake blueprint project with an already-built site (fresh mtimes, so no
        rebuild starts) and the fake viewer script.
        """
        self.tmp = os.path.realpath(tempfile.mkdtemp(prefix="ideil-viewer-"))
        subprocess.run(["bash", MKPROJ, self.tmp], check=True, capture_output=True)
        self.proj = os.path.join(self.tmp, "proj")
        os.remove(os.path.join(self.proj, ".slow"))
        shutil.copytree(os.path.join(ROOT, "tests", "fixtures", "blueprint", "_out"), os.path.join(self.proj, "_out"))
        # A site built after its sources (copytree keeps the fixture's old mtimes, which
        # would make it stale and start a background rebuild whose message replaces the viewer's)
        for d, _, fs in os.walk(os.path.join(self.proj, "_out")):
            for f in fs:
                os.utime(os.path.join(d, f))
        self.viewer = os.path.join(self.tmp, "fake-viewer.sh")
        with open(self.viewer, "w") as f:
            f.write(FAKE_VIEWER % self.tmp)
        os.chmod(self.viewer, 0o755)
        self.apps = []

    def tearDown(self):
        """Close every app and remove the temporary directory."""
        for a in self.apps:
            a.close()
        shutil.rmtree(self.tmp, ignore_errors=True)

    def test_viewer_jump_back(self):
        """Blueprint: Open starts the fake viewer with `--viewer <URL>`, jumps to the declaration it
        reports (Ln 3) and reports the viewer closed, with no browser fallback.
        """
        prefix = os.environ.get("IDEIL_SUITE_TOOLCHAIN_DIR", "")  # the pinned toolchain (home_isolate)
        env = {"IDEIL_ENGINE": "embedded", "ELAN_HOME": os.path.join(self.tmp, "elan"),
               "IDEIL_OPEN_URL": os.path.join(self.tmp, "open.sh"), "IDEIL_VIEWER": "force",
               "IDEIL_GUI_BIN": self.viewer}
        if prefix:
            env["PATH"] = os.path.join(prefix, "bin") + os.pathsep + os.environ.get("PATH", "")
        a = App(os.path.join(self.proj, "A.lean"), 160, 40, env=env)
        self.apps.append(a)
        a.wait_start(r"Ln 1, Col 1")
        # Let startup and the first check finish before reading the viewer's own messages.
        a.wait_for(r"\| blueprint", timeout=15)
        a.wait_until(lambda x: re.search(r"embedded idle .*check: \S+ ✓", x.row(39)) is not None,
                     "the engine idle and the file checked", timeout=30)
        a.send_keys("<F1>")
        a.wait_for(r"IDEiL commands")
        a.send_keys("Blueprint: Open")
        a.wait_for(r"Blueprint: Open")
        time.sleep(0.15)
        a.send_keys("<Enter>")
        # the message names the page by its path in the site, as a web tab's toolbar does; it shows
        # once the viewer has started. 30 s: in the first seconds of three accept runs at once the
        # viewer's shell took over the default 10 s to start (all three copies); the condition, not
        # a sleep, ends the wait
        a.wait_for(r"Blueprint viewer open: /", timeout=30)
        args = os.path.join(self.tmp, "viewer-args.txt")
        a.wait_until(lambda x: os.path.exists(args), "the fake viewer ran", timeout=30)
        # the address with its token on the viewer's standard input, not on its command line
        self.assertRegex(open(args).read(), r"^--viewer -\s*$")
        url = open(os.path.join(self.tmp, "viewer-url.txt")).read().strip()
        self.assertRegex(url, r"^http://127\.0\.0\.1:\d+/[0-9a-f]{32}/$")
        token = url.rstrip("/").rsplit("/", 1)[-1]
        # the jump line, with the page it came from: the declaration's file and line
        open(os.path.join(self.tmp, "go"), "w").close()
        a.wait_for(r"Ln 3, Col 1", timeout=15)
        a.wait_for(r"theorem thm_a")
        # the window's Lean button (the page's own address): the page's declarations, no token shown
        open(os.path.join(self.tmp, "lean"), "w").close()
        a.wait_until(lambda x: "Lean declaration" in x.text() or "thm_a" in x.row(29),
                     "the Lean button's answer", timeout=15)
        self.assertNotIn(token, a.text(), "the site's token on screen")
        open(os.path.join(self.tmp, "close"), "w").close()
        a.wait_for(r"Blueprint viewer closed", timeout=10)
        self.assertFalse(os.path.exists(os.path.join(self.tmp, "opened.txt")), "no browser fallback")


if __name__ == "__main__":
    unittest.main()
