# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
"""Recovery like VS Code's hot exit, end to end in the terminal UI: every unsaved buffer (a saved
file's changes, a new file never saved, the scratchpad's input) has a recovery copy written about a
second after the last change; after a hard kill (SIGKILL), a quit without a prompt, or a crash of the
machine, the next start brings every one back in its tab, modified, with a notice. Also a copy whose
file changed on disk, one whose file is gone, a damaged copy, twenty buffers, a folder in
restricted mode, and a line break typed at the end of a file without a final newline (restored,
undone back to the file's bytes, redone).

Each test starts the real `ideil` under the pty harness with a scratch settings folder
(`IDEIL_HOME=<tmp>/home`, so the copies are in `<tmp>/home/recover`) and recovery switched on
(the harness's default is off). Python because the tests drive the app from outside as a black box
through a pseudo-terminal (harness_py.py); Lean has no pty test stack here.
"""

import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness_py import App, copy_name, copy_text, instance_folders, make_copy, read_copy, recovery_path  # noqa: E402


class HotExitTest(unittest.TestCase):
    """Copies written, kept on quit, restored at the next start."""

    def setUp(self):
        """A project folder with one saved file, a scratch settings folder, no apps yet."""
        self.tmp = os.path.realpath(tempfile.mkdtemp(prefix="ideil-hot-exit-"))
        self.proj = os.path.join(self.tmp, "proj")
        os.makedirs(self.proj)
        self.path = os.path.join(self.proj, "a.lean")
        with open(self.path, "w") as f:
            f.write("def a := 1\n")
        self.home = os.path.join(self.tmp, "home")
        self.rdir = os.path.join(self.home, "recover")
        self.apps = []

    def tearDown(self):
        """Close every app and remove the scratch folder."""
        for a in self.apps:
            a.close()
        shutil.rmtree(self.tmp, ignore_errors=True)

    def start(self, paths=None, env=None, cols=160, rows=30):
        """Start the app on `paths` (default: the saved file) with recovery on, the scratch settings
        folder and no engine, plus `env`; wait for its first frame."""
        e = {"IDEIL_HOME": self.home, "IDEIL_RECOVERY": "on", "IDEIL_ENGINE": "off"}
        e.update(env or {})
        a = App(paths if paths is not None else self.path, cols, rows, env=e)
        self.apps.append(a)
        a.wait_start(r"IDEiL  ")
        return a

    def copies(self):
        """The copies in the recovery folder and its instance folders: {name: (header, text)} (no
        .tmp, no .bad; a name in two folders, a restored copy and the new instance's own copy of the
        same buffer, counts once)."""
        out = {}
        for d in [self.rdir] + instance_folders(self.rdir):
            if not os.path.isdir(d):
                continue
            for n in sorted(os.listdir(d)):
                if n.endswith(".tmp") or n.endswith(".bad") or n.startswith("inst-"):
                    continue
                r = read_copy(os.path.join(d, n))
                if r:
                    out[n] = r
        return out

    def copy(self):
        """Where the copy of the saved file is now (`recovery_path`: in the instance's folder once
        written)."""
        return recovery_path(self.path, {"IDEIL_HOME": self.home})

    def kinds(self):
        """The copies' (kind, text) pairs, sorted."""
        return sorted((h["kind"], t) for h, t in self.copies().values())

    def kill(self, a):
        """SIGKILL the app (nothing of it runs after: no handler, no flush) and wait for it to end."""
        a.signal(signal.SIGKILL)
        a.wait_until(lambda x: not x.proc.isalive(), "the app ended", 10)

    def type_three(self, a):
        """Type into the saved file, a new file and the scratchpad's input."""
        a.send_keys("-- kept ")
        a.wait_for(r"a\.lean\*")
        a.send_keys("<F1>File: New File<Enter>")
        a.wait_for(r"untitled-1\.lean")
        a.send_keys("new words")
        a.wait_for(r"new words")
        a.send_keys("<F1>Lean: Scratchpad<Enter>")
        a.wait_for(r"λ>")
        a.send_keys("#eval 6 * 7")
        a.wait_for(r"#eval 6 \* 7")

    def assert_three_back(self, b):
        """The saved file's changes, the new file and the scratchpad's input are back, with their
        notices."""
        b.wait_for(r"Restored 3 unsaved buffers from recovery copies")
        b.wait_for(r"-- kept def a := 1")
        b.wait_for(r"a\.lean\*↺")
        b.wait_for(r"untitled-1\.lean\*↺")
        b.send_keys("<F1>Lean: Scratchpad<Enter>")
        b.wait_for(r"#eval 6 \* 7")
        b.wait_for(r"Restored the unsent input from")
        with open(self.path) as f:
            self.assertEqual(f.read(), "def a := 1\n", "the file on disk is untouched")
        self.assertEqual(sorted(os.listdir(self.proj)), ["a.lean"], "nothing beside the file")

    def test_kill_after_the_delay_restores_all_three(self):
        """Typed into a saved file, a new file and the scratchpad; SIGKILL after the copy delay;
        the next start has all three back, each with its notice; the copies are 0600 in a 0700
        folder."""
        a = self.start()
        self.type_three(a)
        want = [("file", "-- kept def a := 1\n"), ("scratch", "#eval 6 * 7"),
                ("untitled", "new words\n")]
        a.wait_until(lambda x: self.kinds() == want, "the three copies written", 10)
        folders = instance_folders(self.rdir)
        self.assertEqual(len(folders), 1, "one instance folder")
        for n in self.copies():
            self.assertEqual(os.stat(os.path.join(folders[0], n)).st_mode & 0o777, 0o600)
        self.assertEqual(os.stat(self.rdir).st_mode & 0o777, 0o700)
        self.assertEqual(os.stat(folders[0]).st_mode & 0o777, 0o700)
        self.kill(a)
        b = self.start()
        self.assert_three_back(b)

    def test_kill_right_after_a_keystroke(self):
        """What was typed before the last completed copy comes back; a keystroke after it, killed
        before the next copy (written a second after the last change), does not."""
        a = self.start()
        a.send_keys("-- first ")
        a.wait_until(lambda x: "-- first " in (copy_text(recovery_path(self.path, {
            "IDEIL_HOME": self.home})) or ""), "the first copy", 10)
        a.send_keys("SECOND")
        a.wait_for(r"SECOND")
        self.kill(a)
        b = self.start()
        b.wait_for(r"Restored 1 unsaved buffer from recovery copies")
        b.wait_for(r"-- first def a := 1")
        self.assertNotIn("SECOND", b.text())

    def test_quit_without_a_prompt_then_restore(self):
        """Ctrl-Q with unsaved buffers quits at once (no save prompt), keeps the copies, and the
        next start restores them."""
        a = self.start()
        self.type_three(a)
        a.send_keys("<Esc><C-q>")
        a.wait_exit(10)
        self.assertNotIn("Unsaved changes", a.text())
        self.assertEqual(len(self.copies()), 3)
        b = self.start()
        self.assert_three_back(b)

    def test_setting_brings_the_prompt_back(self):
        """askToSaveOnQuit = on: Ctrl-Q asks; a second Ctrl-Q does not answer it; Discard (Tab,
        then Enter) discards and removes the copy."""
        cfg = os.path.join(self.tmp, "config")
        with open(cfg, "w") as f:
            f.write("version = 1\naskToSaveOnQuit = on\n")
        a = self.start(env={"IDEIL_CONFIG": cfg})
        a.send_keys("-- x ")
        a.wait_until(lambda x: os.path.exists(self.copy()), "the copy written", 10)
        copy = self.copy()
        a.send_keys("<C-q>")
        a.wait_for(r"Unsaved changes in a\.lean")
        a.send_keys("<C-q>")
        time.sleep(0.5)
        self.assertTrue(a.proc.isalive(), "a second Ctrl-Q left the question open")
        a.send_keys("<Tab><Enter>")
        a.wait_exit(10)
        self.assertFalse(os.path.exists(copy), "Discard removed the copy")

    def test_close_tab_still_asks(self):
        """Closing a tab with unsaved changes still asks, as in VS Code."""
        a = self.start()
        a.send_keys("-- x <C-w>")
        a.wait_for(r"Unsaved changes in a\.lean")

    def test_file_changed_on_disk(self):
        """A copy whose file changed on disk after it was made restores the unsaved text and says
        the file changed. Cancel keeps both versions and Revert discards only the local edits."""
        a = self.start()
        a.send_keys("-- mine ")
        a.wait_until(lambda x: "-- mine" in (copy_text(self.copy()) or ""), "the copy written", 10)
        self.kill(a)
        with open(self.path, "w") as f:
            f.write("def a := 2 -- someone else\n")
        st = os.stat(self.path)
        os.utime(self.path, (st.st_atime, st.st_mtime + 5))
        b = self.start()
        b.wait_for(r"the file changed on disk since")
        b.wait_for(r"-- mine def a := 1")
        b.send_keys("<C-s>")
        b.wait_for(r"File changed on disk since it was opened")
        b.wait_for(r"Revert drops local edits and reloads the file\.")
        self.assertNotIn("then reopen", b.text())
        b.send_keys("<Enter>")
        b.wait_until(lambda x: "File Changed on Disk" not in x.text(), "Cancel closed the dialog", 10)
        b.wait_for(r"-- mine def a := 1")
        with open(self.path) as f:
            self.assertEqual(f.read(), "def a := 2 -- someone else\n")
        b.send_keys("<C-s>")
        b.wait_for(r"File Changed on Disk")
        b.send_keys("<Left><Enter>")
        b.wait_for(r"def a := 2 -- someone else")
        self.assertNotIn("-- mine", b.text())
        self.assertNotIn("a.lean*", b.text())
        with open(self.path) as f:
            self.assertEqual(f.read(), "def a := 2 -- someone else\n")

    def test_file_gone(self):
        """A copy whose file is gone restores as an unsaved tab of the old path; a save writes the
        file again. Started on the folder (no file given), the tab opens by itself."""
        a = self.start()
        a.send_keys("-- orphan ")
        a.wait_until(lambda x: "-- orphan" in (copy_text(self.copy()) or ""), "the copy written", 10)
        copy = self.copy()
        self.kill(a)
        os.remove(self.path)
        b = self.start(paths=self.proj)
        b.wait_for(r"the file is no longer on disk")
        b.wait_for(r"-- orphan def a := 1")
        b.wait_for(r"a\.lean\*")
        b.send_keys("<C-s>")
        b.wait_until(lambda x: os.path.exists(self.path), "the file written again", 10)
        with open(self.path) as f:
            self.assertEqual(f.read(), "-- orphan def a := 1\n")
        b.wait_until(lambda x: not os.path.exists(copy), "the copy removed on save", 10)

    def plant_crash_copy(self):
        """A crash copy of the saved file that belongs to another folder, so a start does not restore
        it and the file's open offers it; its path."""
        other = os.path.join(self.tmp, "other")
        os.makedirs(other)
        copy = os.path.join(self.rdir, copy_name(self.path))
        os.makedirs(self.rdir, mode=0o700)
        with open(copy, "wb") as f:
            f.write(make_copy("file", self.path, other, "def crash := 7\n"))
        return copy

    def test_a_save_keeps_a_crash_copy_that_nobody_loaded(self):
        """The file is opened, one letter typed, saved, closed and opened again, in the same IDEiL and
        in a new one: the crash copy is still offered. Loaded and saved, it is gone."""
        copy = self.plant_crash_copy()
        offer = r"Recovery copy from a crash"
        a = self.start(paths=self.proj)

        def open_file():
            """Go to File opens a.lean, whose message offers the copy."""
            a.send_keys("<C-p>")
            a.wait_for(r"Go to file")
            a.send_keys("a.lean")
            a.wait_for(r"a\.lean")
            time.sleep(0.5)
            a.send_keys("<Enter>")
            a.wait_for(offer)

        open_file()
        a.send_keys("x<C-s>")
        a.wait_for(r"Saved")
        App.assert_file(self.path, b"xdef a := 1\n")
        a.send_keys("<C-w>")
        a.wait_until(lambda x: "a.lean" not in x.row(0), "the tab closed", 10)
        self.assertEqual(copy_text(copy), "def crash := 7\n", "the crash copy after a save")
        open_file()
        a.wait_for(r"xdef a := 1")
        a.send_keys("<C-q>")
        a.wait_exit(10)
        b = self.start()
        b.wait_for(offer)
        b.send_keys("<F1>Restore from Recovery Copy<Enter>")
        b.wait_for(r"def crash := 7")
        b.send_keys("<C-s>")
        b.wait_for(r"Saved")
        b.wait_until(lambda x: not os.path.exists(copy), "the loaded copy removed on save", 10)
        App.assert_file(self.path, b"def crash := 7\n")

    def test_edits_beside_a_waiting_crash_copy_have_their_own_copy(self):
        """While a crash copy waits, the edits of the tab get a copy of their own. Before and after a
        save, neither copy changes the other. After a kill the edits come back, and the crash copy
        can still be loaded."""
        copy = self.plant_crash_copy()
        a = self.start()
        a.wait_for(r"Recovery copy from a crash")
        for typed, text in (("one ", "one def a := 1\n"), ("two ", "one two def a := 1\n")):
            a.send_keys(typed)
            a.wait_until(lambda x: copy_text(self.copy()) == text, "the copy of the edits", 10)
            self.assertNotEqual(self.copy(), copy, "two copies")
            self.assertEqual(copy_text(copy), "def crash := 7\n", "the crash copy beside edits")
            if typed == "one ":
                a.send_keys("<C-s>")
                a.wait_for(r"Saved")
        self.kill(a)
        b = self.start(paths=self.proj)
        b.wait_for(r"one two def a := 1")
        b.wait_for(r"a\.lean\*")
        self.assertEqual(copy_text(copy), "def crash := 7\n", "the crash copy after a kill")
        b.send_keys("<C-s>")
        b.wait_for(r"Saved")
        self.assertEqual(copy_text(copy), "def crash := 7\n", "the crash copy after the next save")
        b.send_keys("<F1>Restore from Recovery Copy<Enter>")
        b.wait_for(r"def crash := 7")

    def test_damaged_copy_refused(self):
        """A damaged copy (its length wrong, then garbage) is refused with one message, set aside as
        .bad, and the app starts normally."""
        os.makedirs(self.rdir, mode=0o700)
        good = make_copy("file", self.path, self.proj, "def a := 9\n")
        with open(os.path.join(self.rdir, "0000000000000000-cut.lean"), "wb") as f:
            f.write(good[:-3])
        with open(os.path.join(self.rdir, "0000000000000001-junk"), "wb") as f:
            f.write(b"\x00\xff junk \n\n\x1b[31m")
        a = self.start()
        a.wait_for(r"2 recovery copies could not be read and were set aside as \.bad")
        a.wait_for(r"def a := 1")
        names = sorted(n for n in os.listdir(self.rdir) if not n.startswith("inst-"))
        self.assertEqual(names, ["0000000000000000-cut.lean.bad", "0000000000000001-junk.bad"])
        a.send_keys("x")
        a.wait_for(r"xdef a := 1")

    def test_twenty_buffers(self):
        """Twenty unsaved files: twenty copies; after SIGKILL the folder opened again brings all
        twenty back."""
        paths = []
        for i in range(20):
            p = os.path.join(self.proj, "f%02d.lean" % i)
            with open(p, "w") as f:
                f.write("def f%d := %d\n" % (i, i))
            paths.append(p)
        a = self.start(paths=paths)
        for i in range(20):
            a.send_keys("-- %02d <C-PgDn>" % i)
        a.wait_until(lambda x: len(self.copies()) == 20, "twenty copies", 20)
        self.kill(a)
        b = self.start(paths=self.proj)
        b.wait_for(r"Restored 20 unsaved buffers from recovery copies", 20)
        texts = sorted(t for _, t in self.copies().values())
        self.assertEqual(texts, sorted("-- %02d def f%d := %d\n" % (i, i, i) for i in range(20)))
        # a quit keeps all twenty
        b.send_keys("<C-q>")
        b.wait_exit(10)
        self.assertEqual(len(self.copies()), 20)

    def test_restricted_folder_starts_nothing(self):
        """A restored buffer of a file in a folder that is not trusted: the folder is in restricted
        mode as on any open; no engine, Lake or git process starts."""
        a = self.start()
        a.send_keys("-- restricted ")
        a.wait_until(lambda x: "-- restricted" in (copy_text(self.copy()) or ""), "the copy written", 10)
        self.kill(a)
        trust = os.path.join(self.tmp, "trust-empty")
        open(trust, "w").close()
        b = self.start(env={"IDEIL_TRUST": trust, "IDEIL_ENGINE": "supervised"})
        b.wait_for(r"-- restricted def a := 1")
        b.wait_for(r"[Rr]estricted mode")
        time.sleep(2)
        kids = [c for _, c in b.descendants() if c in ("ideil-engine", "lean", "lake", "git")]
        self.assertEqual(kids, [], "nothing of the folder's ran")

    def hunk_app(self, head, data):
        """The app on `A.txt` with the bytes `data` in a Git folder whose HEAD has `head` for it,
        after Revert hunk was chosen in the menu of its gutter mark."""
        self.path = os.path.join(self.proj, "A.txt")
        path = Path(self.path)
        path.write_bytes(head)
        for args in (["init", "-q"], ["add", "A.txt"], ["commit", "-qm", "fixture"]):
            subprocess.run(["git", "-c", "user.name=Tester", "-c", "user.email=test@example.org",
                            "-c", "core.autocrlf=false", "-c", "commit.gpgSign=false",
                            "-c", "core.hooksPath=/dev/null", *args], cwd=self.proj, check=True)
        path.write_bytes(data)
        os.makedirs(self.home)
        Path(self.home, "trust").write_text(self.proj + "\n")
        a = self.start(env={"IDEIL_GIT": "on"})

        def click(label):
            """Press and release over the gutter mark or its menu item."""
            a.wait_for(label)
            row = next(i for i in range(a.rows) if label in a.row(i))
            col = a.row(row).index(label)
            a.proc.send(("\x1b[<0;%d;%dM\x1b[<0;%d;%dm" % (col + 1, row + 1, col + 1, row + 1)).encode())

        click("▎")
        click("Revert hunk")
        return a

    def undo_saved_hunk(self, save_all, other_group=False):
        """Revert hunk puts a line back with the line end that it has in HEAD, and a save keeps the
        line ends of both lines. Undo after the save is a change to save: it must survive quit, with
        exactly the original CRLF bytes."""
        head, data = b"abc\nkeep\r\n", b"xyz\r\nkeep\r\n"
        a = self.hunk_app(head, data)
        path = Path(self.path)
        a.wait_for("Hunk reverted")
        a.wait_for("abc")
        if other_group:
            a.send_keys("<F1>View: Split Editor Right<Enter>")
            a.wait_for(r"untitled-1\.lean")
        a.send_keys("<F1>File: Save All<Enter>" if save_all else "<C-s>")
        a.wait_for("Saved 1 file" if save_all else "Saved .*A.txt")
        self.assertEqual(path.read_bytes(), head)
        if other_group:
            a.send_keys("<F1>View: Focus Other Editor Group<Enter>")
        a.send_keys("<C-z>")
        a.wait_for("xyz")
        a.send_keys("<C-q>")
        a.wait_exit()
        self.assertEqual(path.read_bytes(), head)
        self.assertEqual(copy_text(self.copy()), data.decode())
        b = self.start()
        b.wait_for("xyz")
        b.send_keys("<C-s>")
        b.wait_for("Saved .*A.txt")
        self.assertEqual(path.read_bytes(), data)

    def test_hunk_with_a_lone_carriage_return_is_refused(self):
        """HEAD has a carriage return without a line feed, which Git does not count as a line end:
        Revert hunk says so and changes nothing, in the tab, on disk and in the recovery copies."""
        data = b"xyz\r\n"
        a = self.hunk_app(b"abc\r", data)
        a.wait_for("Revert hunk: a lone carriage return changes Git line numbers")
        time.sleep(3)
        a.pump()
        self.assertIn("xyz", a.text())
        self.assertNotIn("abc", a.text())
        self.assertNotRegex(a.row(0), r"A\.txt ?\*")
        self.assertEqual(self.kinds(), [], "a copy of a tab that holds no change")
        a.send_keys("<C-q>")
        a.wait_exit()
        self.assertEqual(Path(self.path).read_bytes(), data)

    def test_undo_after_save_hunk(self):
        """Save, Undo, quit and reopen a reverted hunk whose lines have different line ends."""
        self.undo_saved_hunk(False)

    def test_undo_after_save_all_hunk(self):
        """Save All records the focused group's saved lines for Undo and recovery."""
        self.undo_saved_hunk(True)

    def test_undo_after_save_all_other_group(self):
        """Save All records the other group's saved lines for Undo and recovery."""
        self.undo_saved_hunk(True, other_group=True)

    def test_changed_endings_replace_an_existing_copy(self):
        """A file edited and copied in LF, then changed to CRLF alone, survives a hard kill
        with its new bytes before a normal quit could check and repair its copy."""
        Path(self.path).write_bytes(b"abc\nxyz\n")
        a = self.start()
        a.send_keys("X")
        a.wait_until(lambda x: copy_text(self.copy()) == "Xabc\nxyz\n", "first copy")
        a.send_keys("<F1>Change End of Line Sequence<Enter>")
        a.wait_for("Select End of Line Sequence")
        a.send_keys("<Down><Enter>")
        a.wait_for("End of line: CRLF")
        expected = "Xabc\r\nxyz\r\n"
        a.wait_until(lambda x: copy_text(self.copy()) == expected, "copy with the new line ends")
        self.kill(a)
        self.assertEqual(copy_text(self.copy()), expected)
        b = self.start()
        b.wait_for("Xabc")
        b.send_keys("<C-s>")
        b.wait_for("Saved")
        App.assert_file(self.path, expected.encode())

    def test_crlf_tab_keeps_crlf_through_its_copy(self):
        """A CRLF file with an unsaved edit: its recovery copy holds the text as a save writes it,
        CRLF for every line; the app killed and started again restores a CRLF tab, and its save
        writes CRLF for every line."""
        with open(self.path, "wb") as f:
            f.write(b"def a := 1\r\ndef b := 2\r\n")
        a = self.start(env={"IDEIL_CHROME": "on"})
        a.send_keys("-- kept ")
        a.wait_until(lambda x: "-- kept " in (copy_text(self.copy()) or ""), "the copy written", 10)
        self.assertEqual(copy_text(self.copy()), "-- kept def a := 1\r\ndef b := 2\r\n")
        self.kill(a)
        b = self.start(env={"IDEIL_CHROME": "on"})
        b.wait_for(r"Restored 1 unsaved buffer")
        b.wait_for(r"CRLF  \{\} ")
        b.send_keys("<C-s>")
        b.wait_for(r"Saved")
        App.assert_file(self.path, b"-- kept def a := 1\r\ndef b := 2\r\n")

    def test_lone_cr_file_with_an_edit_is_restored(self):
        """A file with a carriage return that no line feed follows (Lean reads it as a different
        text than the editor shows). An unsaved edit of it has a recovery copy; the app killed and started
        again on the file restores the edit into the tab of the file, and a save writes it."""
        with open(self.path, "wb") as f:
            f.write(b"def a := 1\rdef b := 2\n")
        a = self.start(env={"IDEIL_CHROME": "on"})
        a.wait_for(r"a carriage return without a line feed")
        a.send_keys("-- kept ")
        a.wait_until(lambda x: "-- kept " in (copy_text(self.copy()) or ""), "the copy written", 10)
        self.assertEqual(copy_text(self.copy()), "-- kept def a := 1\rdef b := 2\n")
        self.kill(a)
        b = self.start(env={"IDEIL_CHROME": "on"})
        b.wait_for(r"Restored 1 unsaved buffer from recovery copies")
        b.wait_for(r"-- kept def a := 1")
        b.wait_for(r"Restored unsaved changes from")
        App.assert_file(self.path, b"def a := 1\rdef b := 2\n")
        b.send_keys("<C-s>")
        b.wait_for(r"Saved")
        App.assert_file(self.path, b"-- kept def a := 1\rdef b := 2\n")

    def test_lone_cr_file_without_an_edit_has_no_copy(self):
        """A file with a lone carriage return and no edit: the tab has no unsaved changes, so no
        recovery copy is written, the next start restores nothing and gives the notice again, and a
        quit keeps nothing and leaves the file as it was."""
        data = b"def a := 1\rdef b := 2\n"
        with open(self.path, "wb") as f:
            f.write(data)
        a = self.start(env={"IDEIL_CHROME": "on"})
        a.wait_for(r"a carriage return without a line feed")
        time.sleep(3)
        self.assertEqual(self.kinds(), [], "no copy of a buffer without a change")
        self.kill(a)
        b = self.start(env={"IDEIL_CHROME": "on"})
        b.wait_for(r"a carriage return without a line feed")
        time.sleep(3)
        b.pump()
        self.assertNotIn("Restored", b.text())
        self.assertEqual(self.kinds(), [])
        b.send_keys("<C-q>")
        b.wait_exit(10)
        self.assertNotIn("Unsaved changes", b.text())
        self.assertEqual(self.kinds(), [])
        App.assert_file(self.path, data)

    def test_lone_cr_file_edit_undone_drops_its_copy(self):
        """An edit of a file with a lone carriage return gets a copy; Undo brings the buffer back
        to the bytes of the file, the copy goes and the tab has no unsaved changes."""
        with open(self.path, "wb") as f:
            f.write(b"def a := 1\rdef b := 2\n")
        a = self.start(env={"IDEIL_CHROME": "on"})
        a.send_keys("-- kept ")
        a.wait_until(lambda x: "-- kept " in (copy_text(self.copy()) or ""), "the copy written", 10)
        a.send_keys("<C-z>")
        a.wait_until(lambda x: self.kinds() == [], "the copy removed", 10)
        self.assertNotRegex(a.row(0), r"a\.lean ?\*")

    def line_break_at_the_end(self, data):
        """`data` (no final newline) in the file; a line break typed at its end, the only change,
        and a quit that keeps its copy. The next start restores it: modified, the cursor on the empty
        last line as before the quit. Undo gives the file back: not modified, and a save writes its
        bytes as they were. Redo gives the copy back, and a save then writes the line end."""
        with open(self.path, "wb") as f:
            f.write(data)
        a = self.start()
        a.send_keys("<C-End><End><Enter>")
        a.wait_for(r"a\.lean\*")
        a.wait_until(lambda x: copy_text(self.copy()) == data.decode() + "\n", "the copy written", 10)
        a.send_keys("<C-q>")
        a.wait_exit(10)
        b = self.start()
        b.wait_for(r"Restored 1 unsaved buffer from recovery copies")
        b.wait_for(r"a\.lean\*  Ln 2, Col 1")
        b.send_keys("<C-z>")
        b.wait_for(r"a\.lean  Ln 1, ")
        b.send_keys("<C-s>")
        b.wait_for(r"Saved")
        App.assert_file(self.path, data)
        b.send_keys("<C-y>")
        b.wait_for(r"a\.lean\*  Ln 2, Col 1")
        b.send_keys("<C-s>")
        b.wait_for(r"a\.lean  Ln 2, Col 1")
        App.assert_file(self.path, data + b"\n")

    def test_line_break_at_the_end_of_a_file_without_a_final_newline(self):
        """`abc`, no final newline: the line break at its end is restored, undone and redone
        (`line_break_at_the_end`)."""
        self.line_break_at_the_end(b"abc")

    def test_line_break_in_an_empty_file(self):
        """An empty file: the line break typed in it is restored, undone and redone
        (`line_break_at_the_end`)."""
        self.line_break_at_the_end(b"")

    def test_restore_command_reads_an_earlier_sessions_copy_first(self):
        """A copy of the file that an earlier session left (here: of another workspace root, so no
        start restores it) and a copy of this session's own edit: File: Restore from Recovery Copy
        brings back the earlier session's text, which this session's copy never hides. The file is as
        it was when the copy was written, so Undo brings this session's edit back."""
        os.makedirs(self.rdir, mode=0o700)
        mtime = divmod(os.stat(self.path).st_mtime_ns, 10 ** 9)
        with open(os.path.join(self.rdir, os.path.basename(self.copy())), "wb") as f:
            f.write(make_copy("file", self.path, os.path.join(self.tmp, "elsewhere"),
                              "-- earlier def a := 1\n", mtime=mtime))
        a = self.start()
        a.send_keys("-- mine ")
        a.wait_until(lambda x: "-- mine " in (copy_text(self.copy()) or ""), "the copy written", 10)
        a.send_keys("<F1>Restore from Recovery Copy<Enter>")
        a.wait_for(r"Restored a\.lean from its recovery copy")
        a.wait_for(r"-- earlier def a := 1")
        a.send_keys("<C-z>")
        a.wait_for(r"-- mine ")


if __name__ == "__main__":
    unittest.main()
