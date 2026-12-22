# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Terminal stress tests: a 50k-line file, a 10k-character paste, a resize storm, a 60 s monkey and a
program in the terminal panel that prints without end.

Skipped when IDEIL_QA_QUICK=1 (scripts/qa.sh --quick). The monkey duration can be set with
IDEIL_MONKEY_SECONDS. The 50k-line fixture is generated on first use (it is not stored in the
repository).

Python because the tests drive the real `ideil` binary through a pseudo-terminal from outside the
process under test, and Python's pty/pexpect/pyte/unittest stack has no Lean equivalent in this
repository.
"""

import os
import random
import shutil
import signal
import sys
import tempfile
import time
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from harness_py import App, FIXTURES, load_bound  # noqa: E402

QUICK = os.environ.get("IDEIL_QA_QUICK") == "1"
TEST_TIMEOUT = 180
BIG50K = os.path.join(FIXTURES, "big50k.lean")
MONKEY_SECONDS = float(os.environ.get("IDEIL_MONKEY_SECONDS", "60"))


def ensure_big50k():
    """tests/fixtures/big50k.lean: 50000 comment lines + `def last`, generated (gitignored)."""
    if os.path.exists(BIG50K) and os.path.getsize(BIG50K) > 500000:
        return BIG50K
    tmp = BIG50K + ".tmp%d" % os.getpid()
    with open(tmp, "w", encoding="utf-8") as f:
        for i in range(1, 50001):
            f.write("-- line %d\n" % i)
        f.write("def last : Nat := 50000\n")
    os.replace(tmp, BIG50K)
    return BIG50K


class _Timeout(Exception):
    pass


def _alarm(_sig, _frame):
    """SIGALRM handler: abort a test that has run longer than TEST_TIMEOUT seconds."""
    raise _Timeout("stress test exceeded %d s" % TEST_TIMEOUT)


@unittest.skipIf(QUICK, "IDEIL_QA_QUICK=1")
class StressTest(unittest.TestCase):
    """The paste and the monkey: what they assert is the app's state (none of these is timing-bound)."""

    def setUp(self):
        """Create the temporary directory and arm a TEST_TIMEOUT-second alarm."""
        self.tmp = tempfile.mkdtemp(prefix="ideil-stress-")
        self.apps = []
        signal.signal(signal.SIGALRM, _alarm)
        signal.alarm(TEST_TIMEOUT)

    def tearDown(self):
        """Disarm the alarm, dump and close each started app and remove the temporary directory."""
        signal.alarm(0)
        for a in self.apps:
            a.dump("stress-" + self.id().split(".")[-1])
            a.close()
        shutil.rmtree(self.tmp, ignore_errors=True)

    def app(self, path, cols=80, rows=24, timeout=10, **kw):
        """Start the app on `path` at `cols` x `rows` cells with the engine off (unless `env` is
        given), and wait up to `timeout` seconds for the title bar.
        """
        # Stress tests compare screens between instances; the engine's timing-dependent
        # status labels (e.g. `check: con-leche ✓ 26 (73 ms)`) would make that racy.
        kw.setdefault("env", {"IDEIL_ENGINE": "off"})
        a = App(path, cols, rows, **kw)
        self.apps.append(a)
        a.wait_for(r"IDEiL  ", timeout)
        return a

    def _last_number(self, a):
        """The largest number on a row of the terminal panel's body (rows 15 to 21 at 80x24), or
        0 when there is none."""
        # (each row is read once: the program prints on between two readings)
        rows = [a.row(r).strip() for r in range(15, 22)]
        return max([int(t) for t in rows if t.isdigit()] or [0])

    def test_terminal_endless_output_memory_bound(self):
        """A program in the terminal panel that prints without end (`jot 0`: 1, 2, 3, ...) does
        not make the app's memory grow: the scrollback keeps at most 2000 rows. The RSS is sampled
        once the scrollback is full and again after millions more lines; it grows by less than
        32 MiB (a bound on the memory, not on the time).
        """
        path = os.path.join(self.tmp, "a.lean")
        with open(path, "w", encoding="utf-8") as f:
            f.write("def a := 1\n")
        a = self.app(path, 80, 24, env={"IDEIL_ENGINE": "off", "IDEIL_SHELL": "/usr/bin/jot",
                                        "IDEIL_SHELL_ARGS": "0"})
        a.send_keys("<A-Grave>")
        # the scrollback is full once more than 2000 lines went past the panel
        a.wait_until(lambda app: self._last_number(app) > 20000, "20000 lines printed", 60)
        first_n, first_rss = self._last_number(a), a.proc_rss()
        a.wait_until(lambda app: self._last_number(app) > first_n + 500000, "500000 more lines", 120)
        last_n, last_rss = self._last_number(a), a.proc_rss()
        self.assertTrue(a.proc.isalive())
        sys.stderr.write("[endless output: line %d rss %d kB, line %d rss %d kB] "
                         % (first_n, first_rss, last_n, last_rss))
        self.assertLess(last_rss - first_rss, 32 * 1024,
                        "RSS grew from %d kB to %d kB over %d lines"
                        % (first_rss, last_rss, last_n - first_n))

    def test_paste_10k_chars(self):
        """A 10 000-character bracketed paste arrives complete, saves exactly, and one undo step
        removes all of it.
        """
        path = os.path.join(self.tmp, "paste.lean")
        rnd = random.Random(7)
        words = ["theorem", "foo", ":", "∀", "n", "Nat,", "n", "+", "0", "=", "n", ":=", "by",
                 "simp", "⟨hp,", "hq⟩", "λ", "x", "↦", "x"]
        lines, total = [], 0
        while total < 10000:
            ln = " ".join(rnd.choice(words) for _ in range(rnd.randint(3, 14)))
            lines.append(ln)
            total += len(ln) + 1
        text = "\n".join(lines)
        self.assertGreaterEqual(len(text), 10000)
        a = self.app(path)
        a.paste(text)
        a.wait_for(r"Ln %d, Col %d " % (len(lines), len(lines[-1]) + 1), 20)
        a.send_keys("<C-s>")
        a.wait_for(r"Saved", 10)
        App.assert_file(path, text + "\n")
        # one undo step removes the whole paste
        a.send_keys("<C-z>")
        a.wait_for(r"Ln 1, Col 1 ", 10)
        self.assertEqual(a.row(0)[6:].strip(), "")

    def test_monkey_rss_bounded(self):
        """A random key and resize monkey for MONKEY_SECONDS leaves the app alive and its memory
        within three times its starting size (a memory peak bounded by the undo history's limits,
        not by the machine's load, so a failure is never a busy machine's).
        """
        # A small file: the undo history keeps line changes within a step limit and a line budget
        # (Ideil/Core/Undo.lean), so the memory stays within three times its start.
        path = os.path.join(self.tmp, "monkey.lean")
        shutil.copyfile(os.path.join(FIXTURES, "ok.lean"), path)
        a = self.app(path, 100, 30)
        samples = [a.proc_rss()]
        t0 = time.time()
        next_sample = t0 + 2.0
        seed = 0
        sent = 0
        while time.time() - t0 < MONKEY_SECONDS:
            a.monkey(40, seed=seed)
            seed += 1
            sent += 40
            if time.time() >= next_sample:
                next_sample += 2.0
                self.assertTrue(a.proc.isalive(), "app died during monkey (seed %d)" % seed)
                samples.append(a.proc_rss())
        time.sleep(0.5)
        a.pump()
        self.assertTrue(a.proc.isalive(), "app died after monkey")
        a.send_keys("<C-l>")
        a.wait_for(r"IDEiL  ", 10)
        first, peak = samples[0], max(samples)
        sys.stderr.write("[monkey %d actions, rss first %d kB max %d kB] " % (sent, first, peak))
        self.assertLessEqual(peak, 3 * first,
                             "RSS grew from %d kB to %d kB: %s" % (first, peak, samples))


class _ClassApps(unittest.TestCase):
    """A class whose apps live for the whole class: `setUpClass` starts them and measures, each test
    asserts one thing about what was measured, so a time bound and the state checks are separate
    tests (scripts/timing-bound.txt lists only the time bounds)."""

    @classmethod
    def start(cls, path, cols, rows, timeout=10):
        """Start the app on `path` with the engine off and wait up to `timeout` s for the title bar."""
        a = App(path, cols, rows, env={"IDEIL_ENGINE": "off"})
        cls.apps.append(a)
        a.wait_for(r"IDEiL  ", timeout)
        return a

    @classmethod
    def setUpClass(cls):
        """Arm the alarm and run the class's measurement (`measure`)."""
        cls.apps = []
        signal.signal(signal.SIGALRM, _alarm)
        signal.alarm(TEST_TIMEOUT)
        try:
            cls.measure()
        except BaseException:
            cls.tearDownClass()
            raise

    @classmethod
    def tearDownClass(cls):
        """Disarm the alarm, dump and close the apps."""
        signal.alarm(0)
        for a in cls.apps:
            a.dump("stress-" + cls.__name__)
            a.close()
        cls.apps = []

    def setUp(self):
        """Re-arm the alarm for this test."""
        signal.signal(signal.SIGALRM, _alarm)
        signal.alarm(TEST_TIMEOUT)

    def tearDown(self):
        """Disarm the alarm."""
        signal.alarm(0)


@unittest.skipIf(QUICK, "IDEIL_QA_QUICK=1")
class Big50kTest(_ClassApps):
    """A 50 000-line file: the time to its first screen (timing-bound) and the moves in it."""

    @classmethod
    def measure(cls):
        """Open the file at 120 x 40 and record the seconds to its first screen."""
        path = ensure_big50k()
        t0 = time.time()
        # the waits are generous (functional); the bound of `test_open_time` is the timing check
        cls.app = cls.start(path, 120, 40, timeout=60)
        cls.app.wait_for(r"-- line 38\b", 60)
        cls.t_open = time.time() - t0
        sys.stderr.write("[big50k open %.2f s, rss %d kB] " % (cls.t_open, cls.app.proc_rss()))

    def test_open_time(self):
        """The file shows its first screen within 15 s (the only assertion: a wall time)."""
        load_bound(self, self.t_open < 15.0, "opening 50k lines took %.1f s" % self.t_open)

    def test_navigate(self):
        """Ctrl-End, PgUp, Ctrl-Home, PgDn, an edit and its undo land on the expected lines."""
        a = self.app
        a.send_keys("<C-End>")
        t = a.wait_for(r"Ln 50001, Col 24", 10)
        self.assertIn("def last : Nat := 50000", t)
        a.send_keys("<PgUp>" * 20)
        a.wait_for(r"Ln 49241, Col", 10)  # 50001 - 20 * 38
        a.send_keys("<C-Home>")
        a.wait_for(r"Ln 1, Col 1 ", 10)
        a.send_keys("<PgDn>" * 100)
        a.wait_for(r"Ln 3801, Col 1 ", 10)
        # an edit and its undo in the big buffer
        a.send_keys("X")
        a.wait_for(r"big50k\.lean\*  Ln 3801, Col 2 ", 10)
        a.send_keys("<C-z>")
        a.wait_for(r"Ln 3801, Col 1 ", 10)
        self.assertTrue(a.proc.isalive())


@unittest.skipIf(QUICK, "IDEIL_QA_QUICK=1")
class ResizeStormTest(_ClassApps):
    """Twenty random resizes: the time they take (timing-bound), then the repaint after them."""

    @classmethod
    def measure(cls):
        """Open big5k.lean with the infoview at 120 x 40, resize it twenty times, record the time."""
        cls.path = os.path.join(FIXTURES, "big5k.lean")
        a = cls.app = cls.start(cls.path, 120, 40)
        a.send_keys("<F9>")
        a.wait_for(r"│ Infoview")
        rnd = random.Random(3)
        t0 = time.time()
        for _ in range(20):
            a.resize(rnd.randint(30, 200), rnd.randint(5, 60))
            time.sleep(0.1)
            a.pump()
        cls.t_storm = time.time() - t0

    def test_storm_time(self):
        """The twenty resizes with their 0.1 s pauses are absorbed within 3 s (only a wall time)."""
        load_bound(self, self.t_storm < 3.0, "twenty resizes took %.2f s" % self.t_storm)

    def test_repaint(self):
        """The app repaints to match a fresh instance of the final size, and Ctrl-L restores a wiped
        screen."""
        a = self.app
        a.resize(100, 30)
        fresh = self.start(self.path, 100, 30)
        fresh.send_keys("<F9>")
        fresh.wait_for(r"│ Infoview")
        # the app repaints fully after the final size change, without help
        a.wait_until(lambda x: x.text() == fresh.text(), "repaint matching a fresh 100x30 instance",
                     10)
        # and Ctrl-L restores a wiped terminal model
        a.stream.feed(b"\x1b[2J")
        a.send_keys("<C-l>")
        a.wait_until(lambda x: x.text() == fresh.text(), "Ctrl-L redraw", 10)
        self.assertTrue(a.row(29).startswith("IDEiL  "))
        self.assertTrue(a.proc.isalive())


if __name__ == "__main__":
    unittest.main()
