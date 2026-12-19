# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Recovery copies with several IDEiL instances on one settings folder, copies changed behind IDEiL's back, and
a recovery folder swapped for a link, end to end in the terminal UI.

Each instance keeps its copies in a folder of its own (`<home>/recover/inst-<pid>-<start>-<random>`); a start offers
the copies of instances that no longer run, never a live one's; two copies of one place (one file, one untitled tab
name, the Scratchpad's input) are both brought back, the newest in its place and each older one in an untitled tab
named after the place and its time (Ideil.Project.Recovery.loadFor). Before a quit keeps a copy, IDEiL reads it again
and compares it with the text it must hold; a copy another program truncated, rewrote, removed or replaced by a link
is written again, and only one that cannot be written again stops the quit with the true reason. A recovery folder
replaced by a link while IDEiL runs is never written through: copies cannot be written now, and a quit asks.

Every test starts the real `ideil` under the pty harness with a scratch settings folder and no engine, then starts
again on the same home and asserts what comes back. Python because the tests drive the app from outside through a
pseudo-terminal (harness_py.py).
"""

import os
import shutil
import signal
import sys
import tempfile
import time
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness_py import IDENTITY, App, instance_folders, make_copy, read_copy  # noqa: E402


class InstancesTest(unittest.TestCase):
    """Two instances on one settings folder lose nothing of each other's."""

    def setUp(self):
        """A project with one saved file and a scratch settings folder."""
        self.tmp = os.path.realpath(tempfile.mkdtemp(prefix="ideil-instances-"))
        self.proj = os.path.join(self.tmp, "proj")
        os.makedirs(self.proj)
        self.path = os.path.join(self.proj, "a.lean")
        with open(self.path, "w") as f:
            f.write("def a := 1\n")
        self.home = os.path.join(self.tmp, "home")
        self.rdir = os.path.join(self.home, "recover")
        self.apps = []

    def tearDown(self):
        """Close every app, give the folders their modes back, remove the scratch folder."""
        for a in self.apps:
            a.close()
        for d in [self.home, self.rdir] + instance_folders(self.rdir):
            if os.path.isdir(d) and not os.path.islink(d):
                os.chmod(d, 0o700)
        shutil.rmtree(self.tmp, ignore_errors=True)

    def start(self, env=None, cols=160, rows=30):
        """An instance on the saved file with copies on (plus `env`), at its first frame."""
        e = {"IDEIL_HOME": self.home, "IDEIL_RECOVERY": "on", "IDEIL_ENGINE": "off"}
        e.update(env or {})
        a = App(self.path, cols, rows, env=e)
        self.apps.append(a)
        a.wait_start(r"IDEiL  ")
        return a

    def texts(self):
        """The texts of every copy in the recovery folder and its instance folders, sorted."""
        out = []
        for d in [self.rdir] + instance_folders(self.rdir):
            if not os.path.isdir(d):
                continue
            for n in os.listdir(d):
                if n.startswith(".") or n.endswith(".tmp") or n.endswith(".bad") or n.startswith("inst-"):
                    continue
                r = read_copy(os.path.join(d, n))
                if r:
                    out.append(r[1])
        return sorted(out)

    def has_copy(self, word):
        """True if some copy holds `word`."""
        return any(word in t for t in self.texts())

    def kill(self, a):
        """SIGKILL the instance and wait for it to end."""
        a.signal(signal.SIGKILL)
        a.wait_until(lambda x: not x.proc.isalive(), "the app ended", 10)

    def hot_exit(self, a):
        """Ctrl-Q with copies kept: the instance ends asking nothing."""
        a.send_keys("<Esc><C-q>")
        a.wait_exit(10)
        self.assertNotIn("Unsaved changes", a.text())

    def tab_names(self, a):
        """The tab bar's row of `a`."""
        a.pump()
        return a.text().splitlines()[0]

    def visit_tabs(self, a, n):
        """The text of each of the first `n` tabs of `a` (Ctrl-PgDn between them), joined."""
        seen = []
        for _ in range(n):
            a.pump()
            seen.append(a.text())
            a.send_keys("<C-PgDn>")
            time.sleep(0.3)
        return "\n".join(seen)

    def scratch(self, a, text):
        """Types `text` into the Scratchpad's input and leaves the panel."""
        a.send_keys("<F1>Lean: Scratchpad<Enter>")
        a.wait_for(r"λ>")
        a.send_keys(text)
        a.wait_for(text.replace("*", r"\*"))
        a.send_keys("<Esc>")

    def untitled(self, a, text):
        """A File ▸ New File tab holding `text`."""
        a.send_keys("<F1>File: New File<Enter>")
        a.wait_for(r"untitled-1")
        a.send_keys(text)
        a.wait_for(r"untitled-1[^ ]*\*")

    # -- the same file ---------------------------------------------------------

    def test_same_file_one_hot_exits_one_is_killed(self):
        """Both instances type into a.lean; the first hot-exits, the second is killed. Each kept its own copy;
        the next start brings back both texts: the newer in a.lean, the older in a tab of its own."""
        a = self.start()
        b = self.start()
        a.send_keys("-- AAAFIRST ")
        a.wait_until(lambda x: self.has_copy("AAAFIRST"), "the first copy", 10)
        time.sleep(1.2)  # the second copy's time is a later second
        b.send_keys("-- BBBSECOND ")
        b.wait_until(lambda x: self.has_copy("BBBSECOND"), "the second copy", 10)
        self.hot_exit(a)
        self.kill(b)
        self.assertTrue(self.has_copy("AAAFIRST") and self.has_copy("BBBSECOND"), self.texts())
        self.assertEqual(len(instance_folders(self.rdir)), 2, "one folder for each instance")
        c = self.start()
        c.wait_for(r"BBBSECOND")
        c.wait_for(r"a\.lean \(recovered ")
        seen = self.visit_tabs(c, 3)
        self.assertIn("AAAFIRST", seen, "the older text is in a tab of its own")
        self.assertIn("BBBSECOND", seen)

    def test_same_file_both_killed(self):
        """Both instances type into a.lean and both are killed: the next start brings back both texts."""
        a = self.start()
        b = self.start()
        a.send_keys("-- AAAFIRST ")
        a.wait_until(lambda x: self.has_copy("AAAFIRST"), "the first copy", 10)
        time.sleep(1.2)
        b.send_keys("-- BBBSECOND ")
        b.wait_until(lambda x: self.has_copy("BBBSECOND"), "the second copy", 10)
        self.kill(a)
        self.kill(b)
        c = self.start()
        c.wait_for(r"Restored 2 unsaved buffers")
        seen = self.visit_tabs(c, 3)
        self.assertIn("AAAFIRST", seen)
        self.assertIn("BBBSECOND", seen)

    def test_a_save_of_the_other_instance_keeps_a_copy_it_never_showed(self):
        """The first instance hot-exits with AAA kept; the second, which never showed that copy, saves its own
        BBB text and quits. AAA's copy stays, and the next start offers it (the file changed on disk since)."""
        a = self.start()
        b = self.start()
        a.send_keys("-- AAAFIRST ")
        a.wait_until(lambda x: self.has_copy("AAAFIRST"), "the first copy", 10)
        b.send_keys("-- BBBSECOND ")
        b.wait_until(lambda x: self.has_copy("BBBSECOND"), "the second copy", 10)
        self.hot_exit(a)
        b.send_keys("<C-s>")
        b.wait_for(r"Saved")
        self.hot_exit(b)
        with open(self.path) as f:
            self.assertIn("BBBSECOND", f.read())
        self.assertTrue(self.has_copy("AAAFIRST"), self.texts())
        c = self.start()
        c.wait_for(r"AAAFIRST")
        c.wait_for(r"the file changed on disk since")

    def test_a_live_instances_copies_are_never_taken(self):
        """While the first instance runs with unsaved text, a second start neither restores nor removes its copy;
        once the first is killed, a third start restores it."""
        a = self.start()
        a.send_keys("-- AAALIVE ")
        a.wait_until(lambda x: self.has_copy("AAALIVE"), "the copy", 10)
        b = self.start()
        time.sleep(1.0)
        b.pump()
        self.assertNotIn("AAALIVE", b.text())
        self.assertNotIn("Restored", b.text())
        self.hot_exit(b)
        self.assertTrue(self.has_copy("AAALIVE"), "the live instance's copy is still there")
        self.kill(a)
        c = self.start()
        c.wait_for(r"AAALIVE")

    # -- untitled tabs and the Scratchpad's input ---------------------------------

    def test_untitled_tabs_and_inputs_of_two_instances(self):
        """Each instance has an untitled-1 and a Scratchpad input of its own; the first hot-exits, the second is
        killed. Both untitled texts and both inputs come back: the newer in place, the older in tabs named after
        their place and time."""
        a = self.start()
        b = self.start()
        self.untitled(a, "untitled AAAFIRST")
        self.scratch(a, "#eval 1 -- AAAINPUT")
        a.wait_until(lambda x: self.has_copy("AAAINPUT") and self.has_copy("untitled AAAFIRST"), "a's copies", 10)
        time.sleep(1.2)
        self.untitled(b, "untitled BBBSECOND")
        self.scratch(b, "#eval 2 -- BBBINPUT")
        b.wait_until(lambda x: self.has_copy("BBBINPUT") and self.has_copy("untitled BBBSECOND"), "b's copies", 10)
        self.hot_exit(a)
        self.kill(b)
        for w in ("AAAFIRST", "BBBSECOND", "AAAINPUT", "BBBINPUT"):
            self.assertTrue(self.has_copy(w), "%s kept: %s" % (w, self.texts()))
        c = self.start()
        c.wait_for(r"Restored 4 unsaved buffers")
        seen = self.visit_tabs(c, 5)
        for w in ("AAAFIRST", "BBBSECOND", "AAAINPUT"):
            self.assertIn(w, seen, "%s back in a tab" % w)
        self.assertIn("recovered", seen)
        c.send_keys("<F1>Lean: Scratchpad<Enter>")
        c.wait_for(r"λ> #eval 2 -- BBBINPUT")


class ChangedCopyTest(unittest.TestCase):
    """A copy changed behind IDEiL's back is written again before a quit keeps it."""

    MARK = "TYPEDMARK"

    def setUp(self):
        """A project with one saved file and a scratch settings folder."""
        self.tmp = os.path.realpath(tempfile.mkdtemp(prefix="ideil-changedcopy-"))
        self.proj = os.path.join(self.tmp, "proj")
        os.makedirs(self.proj)
        self.path = os.path.join(self.proj, "a.lean")
        with open(self.path, "w") as f:
            f.write("def a := 1\n")
        self.home = os.path.join(self.tmp, "home")
        self.rdir = os.path.join(self.home, "recover")
        self.apps = []

    def tearDown(self):
        """Close every app, give the folders their modes back, remove the scratch folder."""
        for a in self.apps:
            a.close()
        for d in [self.home, self.rdir] + instance_folders(self.rdir):
            if os.path.isdir(d) and not os.path.islink(d):
                os.chmod(d, 0o700)
        shutil.rmtree(self.tmp, ignore_errors=True)

    def start(self):
        """An instance on the saved file with copies on, at its first frame."""
        a = App(self.path, 160, 30, env={"IDEIL_HOME": self.home, "IDEIL_RECOVERY": "on", "IDEIL_ENGINE": "off"})
        self.apps.append(a)
        a.wait_start(r"IDEiL  ")
        return a

    def copy_path(self):
        """The file's copy in the instance's folder (the only folder)."""
        for d in instance_folders(self.rdir):
            for n in os.listdir(d):
                if n.endswith("-a.lean"):
                    return os.path.join(d, n)
        return None

    def typed(self):
        """An instance with the file's change typed and its copy written; the instance and the copy's path."""
        a = self.start()
        a.send_keys("-- " + self.MARK + " ")
        a.wait_until(lambda x: self.copy_path() and self.MARK in (read_copy(self.copy_path()) or ("", ""))[1],
                     "the copy", 10)
        time.sleep(0.3)
        return a, self.copy_path()

    def quit_then_restart(self, a):
        """Ctrl-Q (copies kept, no question), then a start on the same home: its screen text."""
        a.send_keys("<C-q>")
        a.wait_exit(10)
        self.assertNotIn("No recovery copy", a.text())
        b = self.start()
        time.sleep(1.0)
        b.pump()
        return b.text()

    def test_truncated_copy_is_written_again(self):
        """The copy cut short by another program: the quit writes it again; the next start restores the text."""
        a, p = self.typed()
        with open(p, "r+b") as f:
            f.truncate(40)
        self.assertIn(self.MARK, self.quit_then_restart(a))

    def test_rewritten_copy_is_written_again(self):
        """The copy rewritten with another valid text: the quit writes the typed text again."""
        a, p = self.typed()
        hdr, _ = read_copy(p)
        with open(p, "wb") as f:
            f.write(make_copy("file", hdr["path"], hdr["root"], "def a := 1\n-- OTHERTEXT\n"))
        t = self.quit_then_restart(a)
        self.assertIn(self.MARK, t)
        self.assertNotIn("OTHERTEXT", t)

    def test_removed_copy_is_written_again(self):
        """The copy removed: the quit writes it again (no dialog), and the next start restores the text."""
        a, p = self.typed()
        os.remove(p)
        self.assertIn(self.MARK, self.quit_then_restart(a))

    def test_copy_replaced_by_a_link_is_written_again(self):
        """The copy replaced by a link: the quit replaces the link by the copy (its target untouched)."""
        a, p = self.typed()
        target = os.path.join(self.tmp, "target.txt")
        with open(target, "w") as f:
            f.write("keep me\n")
        os.remove(p)
        os.symlink(target, p)
        self.assertIn(self.MARK, self.quit_then_restart(a))
        with open(target) as f:
            self.assertEqual(f.read(), "keep me\n")

    def test_removed_copy_that_cannot_be_written_again_is_named_with_why(self):
        """The copy removed and the instance's folder made read-only: the quit names a.lean with the true
        reason (removed, and writing it again failed); Discard (Tab, then Enter) quits."""
        a, p = self.typed()
        os.remove(p)
        os.chmod(os.path.dirname(p), 0o500)
        a.send_keys("<C-q>")
        a.wait_for(r"No recovery copy could be written for a\.lean\.")
        a.wait_for(r"its recovery copy was removed, and writing it again failed")
        a.send_keys("<Tab><Enter>")
        a.wait_exit(10)


class SwappedFolderTest(unittest.TestCase):
    """A recovery folder replaced by a link while IDEiL runs is never written through."""

    def setUp(self):
        """A project with one saved file, a scratch settings folder and a link target in the scratch folder."""
        self.tmp = os.path.realpath(tempfile.mkdtemp(prefix="ideil-swapped-"))
        self.proj = os.path.join(self.tmp, "proj")
        os.makedirs(self.proj)
        self.path = os.path.join(self.proj, "a.lean")
        with open(self.path, "w") as f:
            f.write("def a := 1\n")
        self.home = os.path.join(self.tmp, "home")
        self.rdir = os.path.join(self.home, "recover")
        self.target = os.path.join(self.tmp, "elsewhere")
        os.makedirs(self.target, mode=0o700)
        self.apps = []

    def tearDown(self):
        """Close every app and remove the scratch folder."""
        for a in self.apps:
            a.close()
        shutil.rmtree(self.tmp, ignore_errors=True)

    def test_folder_swapped_for_a_link_is_not_written_through(self):
        """The recovery folder moved aside and a link to another folder put at its name: later edits write no
        file into the link's target, copies cannot be written now, and the quit asks about a.lean, naming why."""
        a = App(self.path, 160, 30, env={"IDEIL_HOME": self.home, "IDEIL_RECOVERY": "on", "IDEIL_ENGINE": "off"})
        self.apps.append(a)
        a.wait_start(r"IDEiL  ")
        a.send_keys("-- first ")
        a.wait_until(lambda x: any(os.listdir(d) for d in instance_folders(self.rdir)), "the copy", 10)
        os.rename(self.rdir, self.rdir + ".aside")
        os.symlink(self.target, self.rdir)
        # an instance folder of the same name in the target, so a write through the link would land in it
        for n in os.listdir(self.rdir + ".aside"):
            os.makedirs(os.path.join(self.target, n), mode=0o700)
        a.send_keys("more ")
        a.wait_for(r"Recovery copies cannot be written \(the recovery folder was moved or replaced", 10)
        found = [os.path.join(r, f) for r, _, fs in os.walk(self.target) for f in fs]
        self.assertEqual(found, [], "nothing written through the link")
        a.send_keys("<Esc><C-q>")
        a.wait_for(r"Unsaved changes in a\.lean|No recovery copy could be written for a\.lean")
        time.sleep(0.5)
        self.assertTrue(a.proc.isalive(), "the quit asked")
        found = [os.path.join(r, f) for r, _, fs in os.walk(self.target) for f in fs]
        self.assertEqual(found, [], "nothing written through the link at the quit either")
        a.send_keys("<Esc>")
        a.signal(signal.SIGKILL)
        a.wait_until(lambda x: not x.proc.isalive(), "the app ended", 10)


class TwoComputersTest(unittest.TestCase):
    """A settings folder that two computers share (synchronized, or on a network volume), each computer staged by
    the test build's IDEIL_TEST_HOST_ID: whether the other computer's IDEiL runs cannot be told, so its copies are
    offered and never removed, whatever this computer does."""

    setUp = InstancesTest.setUp
    tearDown = InstancesTest.tearDown
    start = InstancesTest.start
    texts = InstancesTest.texts
    has_copy = InstancesTest.has_copy
    kill = InstancesTest.kill
    hot_exit = InstancesTest.hot_exit

    A = {"IDEIL_TEST_HOST_ID": "aaaaaaaaaaaaaaaa"}
    B = {"IDEIL_TEST_HOST_ID": "bbbbbbbbbbbbbbbb"}

    def folders_of(self, host):
        """The instance folders of the computer `host`."""
        return [f for f in instance_folders(self.rdir) if os.path.basename(f).startswith("inst-%s-" % host)]

    def a_copy(self, word):
        """True if a copy in computer A's folders holds `word`."""
        for f in self.folders_of("aaaaaaaaaaaaaaaa"):
            for n in os.listdir(f):
                r = read_copy(os.path.join(f, n)) if not n.startswith(".") else None
                if r and word in r[1]:
                    return True
        return False

    def check_order(self, b_steps, kill_a):
        """A types and its copy is written (A then runs on, or is killed); B starts, shows A's text and says the
        copy is another computer's, runs `b_steps` and quits; A's copy is still there, and A's next start shows its
        text."""
        a = self.start(self.A)
        self.assertTrue(os.path.basename(self.folders_of("aaaaaaaaaaaaaaaa")[0]).startswith("inst-aaaa"))
        a.send_keys("-- ONMACHINEA ")
        a.wait_until(lambda x: self.a_copy("ONMACHINEA"), "A's copy", 10)
        if kill_a:
            self.kill(a)
        b = self.start(self.B)
        b.wait_for(r"ONMACHINEA")
        b.wait_for(r"another computer's copy")
        b_steps(b)
        b.wait_until(lambda x: not x.proc.isalive(), "B ended", 10)
        self.assertTrue(self.a_copy("ONMACHINEA"), "B removed A's copy: %s" % self.texts())
        if not kill_a:
            self.hot_exit(a)
            self.assertTrue(self.a_copy("ONMACHINEA"), self.texts())
        c = self.start(self.A)
        c.wait_for(r"ONMACHINEA")

    def test_b_hot_exits_with_as_text(self):
        """B restores A's copy and hot-exits; A is killed first."""
        self.check_order(lambda b: self.hot_exit(b), kill_a=True)

    def test_b_types_and_hot_exits_while_a_runs(self):
        """A still runs; B types into the restored tab and hot-exits."""
        def steps(b):
            """B types into the restored tab, its copy is written, B hot-exits."""
            b.send_keys("-- ONMACHINEB ")
            b.wait_until(lambda x: self.has_copy("ONMACHINEB"), "B's copy", 10)
            self.hot_exit(b)
        self.check_order(steps, kill_a=False)

    def test_b_saves_the_file(self):
        """B saves the restored text into the file, then quits: A's copy stays."""
        def steps(b):
            """B saves the restored text, then hot-exits."""
            b.send_keys("<C-s>")
            b.wait_until(lambda x: "ONMACHINEA" in open(self.path).read(), "the save", 10)
            self.hot_exit(b)
        self.check_order(steps, kill_a=True)

    def test_b_discards_in_the_quit_dialog(self):
        """B's quit dialog names the restored tab and B discards it: B's own copy goes, A's stays."""
        def steps(b):
            """B's quit dialog names a.lean; Tab and Enter discard it."""
            b.send_keys("<Esc><C-q>")
            b.wait_for(r"Unsaved changes in a\.lean")
            b.send_keys("<Tab><Enter>")
        cfg = os.path.join(self.tmp, "ask.toml")
        with open(cfg, "w") as f:
            f.write("version = 1\naskToSaveOnQuit = on\n")
        a = self.start(self.A)
        a.send_keys("-- ONMACHINEA ")
        a.wait_until(lambda x: self.a_copy("ONMACHINEA"), "A's copy", 10)
        self.kill(a)
        b = self.start(dict(self.B, IDEIL_CONFIG=cfg))
        b.wait_for(r"ONMACHINEA")
        steps(b)
        b.wait_until(lambda x: not x.proc.isalive(), "B ended", 10)
        self.assertTrue(self.a_copy("ONMACHINEA"), self.texts())
        c = self.start(self.A)
        c.wait_for(r"ONMACHINEA")

    def test_computers_whose_hardware_id_cannot_be_read_stay_apart(self):
        """Neither computer can read its hardware id (the test build's IDEIL_TEST_HOST_ID=unread), each has a home
        of its own: each folder still carries a computer's id (a random one kept in that home's cache folder, the
        same at the next start), so B shows A's copy as another computer's and leaves it, and A's next start writes
        under the same id."""
        def unread(name):
            """The environment of the computer `name`: an unreadable hardware id and a home of its own."""
            home = os.path.join(self.tmp, "user-" + name)
            os.makedirs(home, exist_ok=True)
            return {"IDEIL_TEST_HOST_ID": "unread", "HOME": home}
        a = self.start(unread("a"))
        a.send_keys("-- ONMACHINEA ")
        a.wait_until(lambda x: self.has_copy("ONMACHINEA"), "A's copy", 10)
        names = [os.path.basename(f) for f in instance_folders(self.rdir)]
        self.assertEqual(len(names), 1, names)
        host_a = names[0].split("-")[1]
        self.assertTrue(len(host_a) == 16 and all(c in "0123456789abcdef" for c in host_a), names)
        with open(os.path.join(self.tmp, "user-a", "Library", "Caches", IDENTITY["folder"], "host",
                               "id")) as f:
            self.assertEqual(f.read().strip(), host_a)
        self.kill(a)
        b = self.start(unread("b"))
        b.wait_for(r"ONMACHINEA")
        b.wait_for(r"another computer's copy")
        self.hot_exit(b)
        hosts = sorted({os.path.basename(f).split("-")[1] for f in instance_folders(self.rdir)})
        self.assertEqual(len(hosts), 2, hosts)
        self.assertTrue(self.has_copy("ONMACHINEA"), "B removed A's copy: %s" % self.texts())
        c = self.start(unread("a"))
        c.wait_for(r"ONMACHINEA")
        # A's next start carries the same id: its new folder is named with host_a, beside the earlier one
        c.wait_until(lambda x: len([f for f in instance_folders(self.rdir)
                                    if os.path.basename(f).split("-")[1] == host_a]) == 2,
                     "A's new folder with the same id", 15)
        self.assertTrue(os.path.isdir(os.path.join(self.rdir, names[0])), instance_folders(self.rdir))

    def test_a_folder_without_a_computers_id_counts_as_this_computers(self):
        """A copy in an older instance folder (no computer's id) of an ended process is restored and then removed
        by B, as on one computer."""
        p = subprocess_ended_pid()
        d = os.path.join(self.rdir, "inst-%d-1-0000abcd" % p)
        os.makedirs(d, mode=0o700)
        os.chmod(self.rdir, 0o700)
        from harness_py import copy_name
        with open(os.path.join(d, copy_name(self.path)), "wb") as f:
            f.write(make_copy("file", self.path, self.proj, "def a := 1\n-- OLDERFOLDER\n"))
        b = self.start(self.B)
        b.wait_for(r"OLDERFOLDER")
        b.wait_until(lambda x: not os.path.exists(d), "the older folder removed after B's own copy", 15)
        self.hot_exit(b)


def subprocess_ended_pid():
    """The pid of a process that already ended."""
    import subprocess
    p = subprocess.Popen(["/usr/bin/true"])
    p.wait()
    return p.pid


if __name__ == "__main__":
    unittest.main(verbosity=2)
