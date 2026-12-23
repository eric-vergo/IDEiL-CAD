# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""A file behind a symbolic link that leads out of a trusted project, end to end in the terminal UI.

The project `proj` is trusted. A link in it leads to a folder that no trust record covers. A file there
has the settings of a project and a text from that folder, so it runs only when both are trusted: the
prompt names the folder, and the file's `#eval`, which writes a marker, runs after Trust and not before.
When a link gets another target while its file is open, the banner names the new place, and the keys
that the user types go to the file and answer no prompt. Restart Engine opens the prompt. Stop Trusting
ends the worker of such a file.

A tab keeps its text when its link is removed or gets another target. After Stay restricted, a text
that was read in the other place does not run by a tab switch, by Restart Engine or in the next
session, until the file is read again in the project.

Each test starts the real `ideil` under the pty harness with a scratch trust file. Python because the
tests drive the app from outside as a black box through a pseudo-terminal (harness_py.py); Lean has no
pty test stack here.
"""

import os
import shutil
import signal
import sys
import tempfile
import time
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness_py import App  # noqa: E402


class LinkedFoldersTest(unittest.TestCase):
    """Files behind a link in a trusted project."""

    def setUp(self):
        """The trusted project `proj` with the folder `inside`, the project `other`, and the folder
        `loose` in no project; no app yet."""
        self.tmp = os.path.realpath(tempfile.mkdtemp(prefix="ideil-linked-folders-"))
        self.proj = self.path("proj")
        for d in ("marks", "proj/inside", "other/sub", "loose"):
            os.makedirs(self.path(d))
        for d in ("proj", "other"):
            with open(self.path(d, "lakefile.toml"), "w") as f:
                f.write('name = "%s"\n' % d)
            with open(self.path(d, "lean-toolchain"), "w") as f:
                f.write("leanprover/lean4:v4.36.0\n")
        for d, tag in (("proj/inside", "inside"), ("other/sub", "other"), ("loose", "loose")):
            with open(self.path(d, "A.lean"), "w") as f:
                f.write('#eval (IO.FS.writeFile "%s" "x" : IO Unit)\n' % self.path("marks", tag))
        self.trust = self.path("trust")
        self.app = None
        self.ended = []

    def tearDown(self):
        """Close the apps and remove the folders."""
        for a in self.ended + [self.app]:
            if a is not None:
                a.close()
        shutil.rmtree(self.tmp, ignore_errors=True)

    def path(self, *parts):
        """A path in the test's folder."""
        return os.path.join(self.tmp, *parts)

    def marks(self):
        """The files that ran."""
        return sorted(os.listdir(self.path("marks")))

    def records(self):
        """The trust records."""
        with open(self.trust) as f:
            return f.read().split()

    def start(self, engine, *files, env=None):
        """Open the project and `files` of it with `engine`."""
        self.app = a = App([self.proj] + [self.path("proj", f) for f in files], 160, 40,
                           env={"IDEIL_TRUST": self.trust, "IDEIL_ENGINE": engine,
                                "IDEIL_HOME": self.path("home"), **(env or {})})
        a.wait_start(r"IDEiL")
        return a

    def open_link(self, engine, target, trusted, link="way", file="way/A.lean", env=None):
        """Open `proj/<file>` with `engine`, where `proj/<link>` leads to `target` and the folders
        `trusted` are recorded."""
        os.symlink(target, self.path("proj", link))
        with open(self.trust, "w") as f:
            f.writelines(self.path(d) + "\n" for d in trusted)
        return self.start(engine, file, env=env)

    def command(self, name):
        """Run the command `name` from the command palette."""
        self.app.send_keys("<F1>")
        time.sleep(0.5)
        self.app.send_keys(name)
        time.sleep(0.5)
        self.app.send_keys("<Enter>")

    def lead(self, target):
        """The link `proj/way` leads to `target` from now on, in one step."""
        os.symlink(target, self.path("proj", "new"))
        os.rename(self.path("proj", "new"), self.path("proj", "way"))

    def wait_mark(self, tag):
        """Wait until the file with the marker `tag` ran."""
        self.app.wait_until(lambda _app: tag in self.marks(), "the #eval of " + tag, timeout=180)

    def asks_for_folder(self, engine):
        """The folder behind the link is asked about, and the file runs after Trust alone."""
        a = self.open_link(engine, "../loose", ["proj"])
        a.wait_for(r"Folder behind a link: ", timeout=30)
        self.assertIn(self.path("loose"), a.text())
        self.assertNotIn("Lake project: ", a.text(), "the trusted project is asked about")
        time.sleep(5)
        self.assertEqual(self.marks(), [], "the file ran before Trust")
        # Stay restricted is selected: Left moves to Trust
        a.send_keys("<Left>")
        a.send_keys("<Enter>")
        self.wait_mark("loose")
        self.assertEqual(self.records(), [self.path("proj"), self.path("loose")])

    def asks_for_file(self, engine):
        """The project behind a link to a single file is asked about, and the file runs after Trust
        alone."""
        a = self.open_link(engine, "../other/sub/A.lean", ["proj"], "One.lean", "One.lean")
        a.wait_for(r"Lake project behind a link: ", timeout=30)
        self.assertIn(self.path("other"), a.text())
        self.assertNotIn("Lake project: ", a.text(), "the trusted project is asked about")
        time.sleep(5)
        self.assertEqual(self.marks(), [], "the file ran before Trust")
        a.send_keys("<Left>")
        a.send_keys("<Enter>")
        self.wait_mark("other")
        self.assertEqual(self.records(), [self.path("proj"), self.path("other")])

    def asks_for_moved_link(self, engine):
        """A link that leads to another project while the file is open: the banner names the project,
        no prompt takes the keys that the user types, and Restart Engine opens the prompt."""
        a = self.open_link(engine, "inside", ["proj"])
        self.wait_mark("inside")
        self.lead("../other/sub")
        a.wait_for(r"Restricted mode: .* for other", timeout=60)
        self.assertNotIn("Trust other?", a.text(), "the prompt opened by itself")
        a.send_keys("-- typed")
        a.wait_for(r"-- typed", timeout=10)
        self.assertNotIn(self.path("other"), self.records(), "a typed key gave trust")
        self.command("Restart Engine")
        a.wait_for(r"Trust other\?", timeout=30)
        self.assertIn(self.path("other"), a.text())
        time.sleep(5)
        self.assertEqual(self.marks(), ["inside"], "the file of the other project ran")
        self.assertIn("engine: - (restricted)", a.text())

    def refused_text(self, engine, env=None):
        """The file of the other project is open, and the user chose Stay restricted for it."""
        a = self.open_link(engine, "../other/sub", ["proj"], env=env)
        a.wait_for(r"Trust other\?", timeout=30)
        a.send_keys("<Enter>")
        a.wait_until(lambda app: "Trust other?" not in app.text(), "the prompt to close", timeout=10)
        return a

    def never_ran(self):
        """The text of the other project did not run, and no trust was given."""
        time.sleep(6)
        self.assertEqual(self.marks(), [], "the text of the other project ran")
        self.assertEqual(self.records(), [self.proj])

    def keeps_removed_text(self, engine):
        """The link is removed, and then made again to a folder of the project. The tab still holds the
        text of the other project, which does not run. Revert File reads the file of the project."""
        a = self.refused_text(engine)
        os.remove(self.path("proj", "way"))
        a.wait_for(r"file deleted on disk", timeout=30)
        self.command("Restart Engine")
        self.never_ran()
        os.symlink("inside", self.path("proj", "way"))
        a.wait_for(r"file changed on disk", timeout=30)
        self.command("Restart Engine")
        self.never_ran()
        self.command("Revert File")
        self.wait_mark("inside")
        self.assertEqual(self.marks(), ["inside"])

    def keeps_edited_text(self, engine):
        """A text that was edited in the other project does not run after the link leads into the
        project, and the banner names the project that it comes from."""
        a = self.refused_text(engine)
        a.send_keys("<End> -- typed")
        a.wait_for(r"-- typed", timeout=10)
        self.lead("inside")
        a.wait_for(r"file changed on disk", timeout=30)
        self.command("Restart Engine")
        self.never_ran()
        self.assertRegex(a.text(), r"Restricted mode: .* for other")

    def test_supervised_removed_link(self):
        """The supervised engine: the link of a refused text is removed."""
        self.keeps_removed_text("supervised")

    def test_embedded_removed_link(self):
        """The built-in engine: the link of a refused text is removed."""
        self.keeps_removed_text("embedded")

    def test_external_removed_link(self):
        """The server of Lean: the link of a refused text is removed."""
        self.keeps_removed_text("external")

    def test_supervised_edited_text(self):
        """The supervised engine: a refused text is edited, and its link leads into the project."""
        self.keeps_edited_text("supervised")

    def test_embedded_edited_text(self):
        """The built-in engine: a refused text is edited, and its link leads into the project."""
        self.keeps_edited_text("embedded")

    def test_restored_text(self):
        """A refused text that the next session brings back from its recovery copy does not run."""
        on = {"IDEIL_RECOVERY": "on"}
        a = self.refused_text("supervised", env=on)
        os.remove(self.path("proj", "way"))
        a.wait_for(r"file deleted on disk", timeout=30)
        time.sleep(5)
        a.signal(signal.SIGTERM)
        time.sleep(3)
        self.ended.append(a)
        b = self.start("supervised", env=on)
        b.wait_for(r"[Rr]estored", timeout=30)
        self.assertIn("marks/other", b.text(), "the text is not back")
        self.command("Restart Engine")
        self.never_ran()

    def test_supervised_folder(self):
        """The supervised engine: a link to an untrusted folder."""
        self.asks_for_folder("supervised")

    def test_embedded_folder(self):
        """The built-in engine: a link to an untrusted folder."""
        self.asks_for_folder("embedded")

    def test_supervised_file(self):
        """The supervised engine: a link to a single file of an untrusted project."""
        self.asks_for_file("supervised")

    def test_embedded_file(self):
        """The built-in engine: a link to a single file of an untrusted project."""
        self.asks_for_file("embedded")

    def test_supervised_moved_link(self):
        """The supervised engine: a link that gets another target."""
        self.asks_for_moved_link("supervised")

    def test_embedded_moved_link(self):
        """The built-in engine: a link that gets another target."""
        self.asks_for_moved_link("embedded")

    def test_stop_trusting(self):
        """Stop Trusting names both places, and the worker of the file ends."""
        a = self.open_link("supervised", "../loose", ["proj", "loose"])
        self.wait_mark("loose")
        a.wait_until(lambda app: app.engine_workers(), "a worker", timeout=30)
        self.command("Manage Trust")
        a.wait_for(r"Workspace Trust", timeout=10)
        self.assertIn("Folder behind a link: " + self.path("loose"), a.text())
        a.send_keys("<Left>")
        a.send_keys("<Enter>")
        a.wait_for(r"Restricted mode: Lean, Lake, Git and the blueprint site are off", timeout=15)
        self.assertEqual(self.records(), [])
        a.wait_until(lambda app: not app.engine_workers(), "the worker to end", timeout=30)


if __name__ == "__main__":
    unittest.main()
