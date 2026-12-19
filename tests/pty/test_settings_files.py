# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Terminal tests of the settings folder's bounded reader, on the theme file.

Each case starts the real `ideil` with `IDEIL_THEME` naming a theme file under a scratch folder in
`/tmp` (never the user's own `~/.config/ideil-cad/theme.conf`) that the reader must refuse: a FIFO, a
symbolic link to `/dev/zero`, a 60 MB file, 200 kB of binary bytes, a file holding one 0xFF byte.
Each must reach the first screen in about the time a launch without a theme file takes, with
bounded memory, and the message line must say once why the file was not read; the default theme is
used. A symbolic link to a regular theme file is still read (its ignored line is reported).

    python3 -m unittest discover -s tests/pty -p test_settings_files.py -v

Python because the tests drive the real `ideil` binary through a pseudo-terminal from outside the
process under test, and Python's pty/pexpect/pyte/unittest stack has no Lean equivalent in this
repository.
"""

import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness_py import App, load_bound  # noqa: E402

# The longest a refused file may delay the first screen beyond a launch without a theme file (s),
# and the most resident memory a launch may reach (MB). A launch is about 0.4 s and 60 MB.
EXTRA_S = 2.0
MAX_RSS_MB = 400


def rss_mb(pid):
    """The resident memory of process `pid` in MB. Raises RuntimeError when `ps` does not answer
    within 5 s or gives no number: a reading that failed is no measurement, so it never counts as a
    small one under the memory bound."""
    try:
        out = subprocess.run(["ps", "-o", "rss=", "-p", str(pid)], capture_output=True,
                             text=True, timeout=5).stdout.strip()
        return int(out) // 1024
    except (subprocess.SubprocessError, ValueError):
        raise RuntimeError("the resident memory of %d could not be read" % pid)


def launch(file, theme):
    """Start `ideil` (160x30) on `file` with `IDEIL_THEME=theme`; the seconds until the first screen,
    the peak resident memory (MB) and the screen. Raises RuntimeError when no first screen came within
    20 s: that is no measurement, so it is an error of the test, never a time bound's failure."""
    t0 = time.time()
    app = App(file, cols=160, rows=30, env={"IDEIL_THEME": theme})
    peak, seen = 0, False
    try:
        while time.time() - t0 < 20:
            peak = max(peak, rss_mb(app.proc.pid))
            if "theorem t" in app.text():
                seen = True
                break
            if peak > 2000:
                break
            time.sleep(0.05)
        took = time.time() - t0
        time.sleep(0.5)
        peak = max(peak, rss_mb(app.proc.pid))
        screen = app.text()
    finally:
        app.close()
    if not seen:
        raise RuntimeError("no first screen with %s (peak %d MB):\n%s" % (theme, peak, app.text()))
    return took, peak, screen


def scratch():
    """A scratch folder under /tmp with the edited file `te.lean`; (folder, file)."""
    root = tempfile.mkdtemp(prefix="ideil-settings-", dir="/tmp")
    file = os.path.join(root, "te.lean")
    with open(file, "w") as f:
        f.write("theorem t : True := trivial\n")
    return root, file


def case_dir(root, name):
    """A fresh folder for case `name` under `root`; the theme file in it is `theme.conf`."""
    d = os.path.join(root, name)
    os.makedirs(d)
    return d, os.path.join(d, "theme.conf")


class RefusedThemeFilesTest(unittest.TestCase):
    """A theme file the bounded reader refuses (FIFO, link to /dev/zero, 60 MB, 200 kB of binary,
    one 0xFF byte) never stalls or bloats the launch. One launch per case in `setUpClass`; each test
    asserts one thing about them: the messages, the memory, the time (only the last is timing-bound,
    scripts/timing-bound.txt)."""

    @classmethod
    def setUpClass(cls):
        """Launch once without a theme file and once per refused file; keep what each launch gave."""
        cls.root, file = scratch()
        try:
            _, missing = case_dir(cls.root, "none")
            cls.base, cls.base_rss, _ = launch(file, missing)
            cases = {}
            _, p = case_dir(cls.root, "fifo")
            os.mkfifo(p)
            cases["fifo"] = (p, r"theme\.conf not read: it is not a regular file")
            _, p = case_dir(cls.root, "zero")
            os.symlink("/dev/zero", p)
            cases["zero"] = (p, r"theme\.conf not read: it is not a regular file")
            _, p = case_dir(cls.root, "huge")
            with open(p, "w") as f:
                f.write("name = Huge\n")
                line = "# " + "x" * 98 + "\n"
                f.write(line * (60 * 1024 * 1024 // len(line)))
            cases["huge"] = (p, r"theme\.conf not read: it is larger than 4 MiB")
            _, p = case_dir(cls.root, "binary")
            with open(p, "wb") as f:
                f.write(random.Random(7).randbytes(200 * 1024))
            cases["binary"] = (p, r"theme\.conf not read: it is not UTF-8 text")
            _, p = case_dir(cls.root, "badbyte")
            with open(p, "wb") as f:
                f.write(b"\xff")
            cases["badbyte"] = (p, r"theme\.conf not read: it is not UTF-8 text \(invalid byte at "
                                   r"offset 0\)")
            cls.runs = {}
            cls.report = ["no theme file: first screen %.2f s, peak %d MB" % (cls.base, cls.base_rss)]
            for name, (p, msg) in cases.items():
                took, peak, screen = launch(file, p)
                cls.runs[name] = (msg, took, peak, screen)
                cls.report.append("%-8s first screen %.2f s, peak %d MB" % (name, took, peak))
            print("\n" + "\n".join(cls.report))
        except BaseException:
            shutil.rmtree(cls.root, ignore_errors=True)
            raise

    @classmethod
    def tearDownClass(cls):
        """Remove the scratch folder."""
        shutil.rmtree(cls.root, ignore_errors=True)

    def test_refusal_messages(self):
        """Each refused file: the reason once on the message line, and the default theme is used."""
        for name, (msg, _, _, screen) in self.runs.items():
            with self.subTest(case=name):
                self.assertRegex(screen, msg)
                self.assertRegex(screen, "the default theme is used")
                self.assertEqual(len(re.findall(r"theme\.conf not read", screen)), 1)

    def test_memory_bound(self):
        """Each refused file: the launch stays within MAX_RSS_MB of resident memory (the reader's
        bound, which a busy machine does not change)."""
        for name, (_, _, peak, _) in self.runs.items():
            with self.subTest(case=name):
                self.assertLessEqual(peak, MAX_RSS_MB, "\n".join(self.report))

    def test_first_screen_time(self):
        """Each refused file: the first screen comes within EXTRA_S of the launch without a theme file
        (the only assertion: a wall time)."""
        for name, (_, took, _, _) in self.runs.items():
            with self.subTest(case=name):
                load_bound(self, took <= self.base + EXTRA_S, "\n".join(self.report))


class BoundedThemeReadTest(unittest.TestCase):
    """A theme file kept as a link to a regular file is still read."""

    def setUp(self):
        """A scratch folder under /tmp with the edited file and one folder per case."""
        self.root, self.file = scratch()

    def tearDown(self):
        """Remove the scratch folder."""
        shutil.rmtree(self.root, ignore_errors=True)

    def test_link_to_a_regular_file_is_read(self):
        """A theme file kept as a link to a regular file elsewhere is read (its ignored line says
        so); nothing says it was refused."""
        d, p = case_dir(self.root, "link")
        real = os.path.join(d, "real-theme.conf")
        with open(real, "w") as f:
            f.write("name = Linked\nnot a theme line\n")
        os.symlink(real, p)
        _, _, screen = launch(self.file, p)
        self.assertRegex(screen, r"theme\.conf: 1 line ignored \(first: line 2\)")
        self.assertNotRegex(screen, "not read")


if __name__ == "__main__":
    unittest.main()
