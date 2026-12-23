# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Shared harness for the pseudo-terminal tests: drives the real `ideil` binary and models its
screen.

The App class starts the binary under pexpect, feeds everything it prints into a pyte terminal
model, and offers key input, waiting and screen queries. The Scenario class runs the plain-text step
files in tests/scenarios. It is imported by the other tests/pty modules; nothing runs when it is
executed directly. It is Python because the tests are black-box and run outside the process under
test, and Python's pty/pexpect/pyte/unittest stack has no Lean equivalent in this repository.
"""

import os
import random
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time

import pexpect
import pyte

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
# Detach from a crash handler inherited from the terminal (VS Code's Crashpad dumps
# 1-2 GiB per aborting test child, e.g. the deep-recursion fixture), also when this suite is run
# directly with `python3 -m unittest` rather than through scripts/qa.sh.
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import app_identity  # noqa: E402
import crashpad_off  # noqa: E402
import home_isolate  # noqa: E402

sys.path.pop(0)
crashpad_off.detach()
# The app's identity (Ideil/Core/AppIdentity.lean): its settings and cache folder name, its
# bundle's name; the folders a test expects are this app's, never the installed IDEiL's.
IDENTITY = app_identity.read_module(ROOT)
# The crash handler for apps that crash on purpose (`App(quiet_crash=True)`): their crash leaves no
# report from the system's reporter; made on first use, kept for the run.
_QUIET = []


def timing_max_load():
    """The load above which a failed timing check is not comparable: `IDEIL_TIMING_MAX_LOAD`, else
    the core count (the rule of the Lean suites' timing units, `LeanTests/Support/Units.lean`)."""
    try:
        return float(os.environ["IDEIL_TIMING_MAX_LOAD"])
    except (KeyError, ValueError):
        return float(os.cpu_count() or 1)


# The words a time bound's failure starts with (`load_bound`): tests/pty/run_par.py counts a retried pass of
# a test that scripts/timing-bound.txt lists as RETRIED only when every failure of its first run says so.
TIME_BOUND = "time bound exceeded: "


def load_bound(test, ok, msg):
    """A check that bounds a wall time: it passes when `ok`; when it fails while the 1-minute load
    average is above `timing_max_load()`, it prints `NOT COMPARABLE: <test> (load <l> > <max>;
    <msg>)` on stderr and skips the test instead of failing it, as the Lean suites report a timing
    check measured on a busy machine; at or below that load it fails with `TIME_BOUND` and `msg`."""
    if ok:
        return
    load, limit = os.getloadavg()[0], timing_max_load()
    if load > limit:
        sys.stderr.write("NOT COMPARABLE: %s (load %.1f > %.0f; %s)\n"
                         % (test.id(), load, limit, msg))
        test.skipTest("not comparable at load %.1f: %s" % (load, msg))
    test.fail(TIME_BOUND + msg)


def quiet_crashes():
    """The run's `crashpad_off.QuietCrashes`, made on first use."""
    if not _QUIET:
        _QUIET.append(crashpad_off.QuietCrashes())
    return _QUIET[0]


# The names of an engine worker process: the shared-runtime worker's launcher (the default) and the
# built-in engine (its fallback).
ENGINE_WORKERS = ("ideil-engine-rt", "ideil-engine")
# HOME (and CFFIXED_USER_HOME) is a per-run scratch directory for every app this suite
# starts, so not even a product bug can write the real ~/.config/ideil-cad (scripts/home_isolate.py).
SCRATCH_HOME = home_isolate.isolate()
# macOS puts tempfile under /var/folders/<two long segments>/T. At 80 columns that path
# overflows the status bar and hides the "Ln, Col" and dirty markers the tests
# wait for, so every test module's mkdtemp lands in the short /tmp instead. Linux: unchanged.
if sys.platform == "darwin" and len(tempfile.gettempdir()) > len("/tmp/"):
    tempfile.tempdir = "/tmp"
# A `lean` started outside any project (the external engine and the eval guard on a standalone
# test file) resolves elan's default channel over the network on every start (14 s on a slow link; parallel
# lookups time out); pin it to the repository's toolchain, the one IDEiL is built with, unless the caller
# chose one. Projects are unaffected: IDEiL runs a project's toolchain by its path (Ideil.Project.binDir).
if not os.environ.get("ELAN_TOOLCHAIN"):
    os.environ["ELAN_TOOLCHAIN"] = home_isolate.toolchain_name()
# IDEIL_SUITE_BUILD: another folder with the same programs in its bin/ (scripts/native-check.sh: their checked copies)
BIN = os.path.join(ROOT, os.environ.get("IDEIL_SUITE_BUILD") or os.path.join(".lake", "build"), "bin", "ideil")
# Whether the engine library that the app's worker runs (`ideil-engine-rt` loads
# `.lake/build/lib/libideil_engine.dylib`) is what the checkout's sources build: asked once per run.
_ENGINE_LIB = []
# Seconds an app may take to show its first screen (`App.wait_start`).
START_TIMEOUT = 30
SHOTS = os.path.join(ROOT, "tests", "pty", "shots")

KEYS = {
    "<Enter>": "\r",
    "<Tab>": "\t",
    "<BS>": "\x7f",
    "<Del>": "\x1b[3~",
    "<Ins>": "\x1b[2~",
    "<Up>": "\x1b[A",
    "<Down>": "\x1b[B",
    "<Right>": "\x1b[C",
    "<Left>": "\x1b[D",
    "<Home>": "\x1b[H",
    "<End>": "\x1b[F",
    "<C-Home>": "\x1b[1;5H",
    "<C-End>": "\x1b[1;5F",
    "<PgUp>": "\x1b[5~",
    "<PgDn>": "\x1b[6~",
    "<F1>": "\x1bOP",
    "<Esc>": "\x1b",
}
for _c in "abcdefghijklmnopqrstuvwxyz":
    KEYS["<C-%s>" % _c] = chr(ord(_c) - 96)
# More keys; keep in sync with tests/harness/keys.mjs
KEYS.update({
    "<Space>": " ",
    "<S-Tab>": "\x1b[Z",
    "<Backspace>": "\x7f",
    "<C-Up>": "\x1b[1;5A",
    "<C-Down>": "\x1b[1;5B",
    "<C-Right>": "\x1b[1;5C",
    "<C-Left>": "\x1b[1;5D",
    "<F2>": "\x1bOQ",
    "<F3>": "\x1bOR",
    "<F4>": "\x1bOS",
    "<F5>": "\x1b[15~",
    "<F6>": "\x1b[17~",
    "<F7>": "\x1b[18~",
    "<F8>": "\x1b[19~",
    "<F9>": "\x1b[20~",
    "<F10>": "\x1b[21~",
    "<F11>": "\x1b[23~",
    "<F12>": "\x1b[24~",
})
# Selection and tab keys (xterm modifier parameters: 2 = Shift, 5 = Ctrl, 6 = Ctrl-Shift)
KEYS.update({
    "<S-Right>": "\x1b[1;2C",
    "<S-Left>": "\x1b[1;2D",
    "<S-Up>": "\x1b[1;2A",
    "<S-Down>": "\x1b[1;2B",
    "<S-Home>": "\x1b[1;2H",
    "<S-End>": "\x1b[1;2F",
    "<C-S-Right>": "\x1b[1;6C",
    "<C-S-Left>": "\x1b[1;6D",
    "<C-PgUp>": "\x1b[5;5~",
    "<C-PgDn>": "\x1b[6;5~",
})
for _d in "123456789":
    KEYS["<A-%s>" % _d] = "\x1b" + _d
# The key map's keys (xterm modifier parameters: 2 = Shift, 3 = Alt, 5 = Ctrl,
# 6 = Ctrl-Shift; Alt+key without a CSI form is ESC + key)
KEYS.update({
    "<S-F3>": "\x1b[1;2R",
    "<S-F6>": "\x1b[17;2~",
    "<S-F8>": "\x1b[19;2~",
    "<S-F12>": "\x1b[24;2~",
    "<A-Left>": "\x1b[1;3D",
    "<A-Right>": "\x1b[1;3C",
    "<A-Up>": "\x1b[1;3A",
    "<A-Down>": "\x1b[1;3B",
    "<A-BS>": "\x1b\x7f",
    "<A-Enter>": "\x1b\r",
    "<A-Grave>": "\x1b`",
    "<A-b>": "\x1bb",
    "<A-f>": "\x1bf",
    "<A-d>": "\x1bd",
    "<A-c>": "\x1bc",  # The find bar's toggles
    "<A-w>": "\x1bw",
    "<A-r>": "\x1br",
    "<C-Space>": "\x00",
    "<C-Slash>": "\x1f",
    "<C-]>": "\x1d",
    "<C-S-Up>": "\x1b[1;6A",
    "<C-S-Down>": "\x1b[1;6B",
})
# Shift-F10 opens the context menu (xterm: CSI 21;2~)
KEYS["<S-F10>"] = "\x1b[21;2~"
# What Terminal.app sends for Shift-F10 (VT220 F20 numbering)
KEYS["<S-F10-VT>"] = "\x1b[32~"
# Ctrl-\ (FS)
KEYS["<C-Backslash>"] = "\x1c"
# Alt-Shift-F (find in files) is ESC F
KEYS["<A-F>"] = "\x1bF"
PASTE_START, PASTE_END = "\x1b[200~", "\x1b[201~"

_TOKEN = re.compile(r"<[A-Za-z0-9\]-]+>")


def engine_lib_stale():
    """None when the checkout's engine library needs no rebuild, else why
    (`home_isolate.engine_lib_why`: Lake's own trace, run offline, never where it would clone a
    package). The answer is kept for the run."""
    if not _ENGINE_LIB:
        _ENGINE_LIB.append(home_isolate.engine_lib_why(ROOT))
    return _ENGINE_LIB[0]


def pid_exists(pid):
    """Whether process `pid` exists, by `kill(pid, 0)` (the Lean suites' `processExists`): True when the
    call succeeds or is refused for permission (another user's process has the id), False only on "no such
    process". Any other failure raises, and so does an id that names no single process (0 or less, or past
    the signed 32-bit range, where `kill` would address a process group), so a failed probe is never read
    as "gone". A zombie (ended, not yet reaped) still exists."""
    if not 0 < pid < 2 ** 31:
        raise ValueError("pid_exists: %r is not a process id" % (pid,))
    try:
        os.kill(pid, 0)
        return True
    except ProcessLookupError:
        return False
    except PermissionError:
        return True


class App:
    def __init__(self, path, cols=80, rows=24, env=None, binary=BIN, preexec=None,
                 quiet_crash=False):
        """path: one path, or a list of paths (one tab each).
        env: extra environment variables passed to the app (e.g. {"IDEIL_FAULT": "x"});
        a value of None removes that variable.
        preexec: a function run in the child just before the app is executed (after the pty
        harness closed every descriptor above 2), e.g. to hand the app an extra descriptor.
        quiet_crash: the app is started under `quiet_crashes()`, for a test that makes it crash
        on purpose: its crash leaves no report from the system's reporter (the processes it starts
        itself are not covered)."""
        self.cols, self.rows = cols, rows
        # the checkout's own app runs the checkout's engine library: never one of other sources
        # (GUI_DRIVE_STALE_OK=1 accepts it with a note, as the GUI drivers do a stale binary)
        if binary == BIN:
            stale = engine_lib_stale()
            if stale and os.environ.get("GUI_DRIVE_STALE_OK") == "1":
                sys.stderr.write("harness: GUI_DRIVE_STALE_OK=1: " + stale + "\n")
            elif stale:
                raise RuntimeError("harness: " + stale)
        e = dict(os.environ)
        e.update({"TERM": "xterm-256color", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8"})
        # Tests kill apps with dirty buffers on repo fixtures; no recovery copies piling up in the
        # scratch home. tests/pty/test_crash.py turns it back on.
        e.setdefault("IDEIL_RECOVERY", "off")
        # The infoview shows itself the first time a document has goals; most tests
        # assume the 80-column layout without it. Scenario 35 turns it back on.
        e.setdefault("IDEIL_INFOVIEW_AUTO", "off")
        # Nor entries in the user's ~/.config/ideil-cad/recent; scenarios may set a path.
        e.setdefault("IDEIL_RECENT", "off")
        # Nor the user's ~/.config/ideil-cad/theme.conf: the built-in Dark+.
        e.setdefault("IDEIL_THEME", "off")
        # Nor the error lens: diagnostic text after the line would change most rows
        # with a diagnostic; scenario 65 turns it on.
        e.setdefault("IDEIL_ERROR_LENS", "off")
        # Nor the user's ~/.config/ideil-cad/config: default widths, nothing saved.
        e.setdefault("IDEIL_CONFIG", "off")
        e.setdefault("IDEIL_SESSION", "off")
        e.setdefault("IDEIL_TRASH", "off")  # Explorer deletes never reach the user's Trash
        e.setdefault("IDEIL_SCRATCH_HISTORY", "off")  # Nor ~/.config/ideil-cad/scratch
        e.setdefault("IDEIL_AUTOBP", "off")  # nor ~/Library/Caches/ideil-cad/autobp
        e.setdefault("IDEIL_LIBRARY", "off")  # nor ~/Library/Caches/ideil-cad/library
        e.setdefault("IDEIL_BLUEPRINT_CACHE", "off")  # Nor ~/Library/Caches/ideil-cad/blueprint
        # Nor a real viewer window (Blueprint: Open in the terminal starts `ideil-gui
        # --viewer` when a window server is there); test_blueprint_viewer turns it on with a fake viewer.
        e.setdefault("IDEIL_VIEWER", "off")
        # Nor git marks: the repo's own status would show in the tree / status bar;
        # scenario 68 turns them on in a temp repository.
        e.setdefault("IDEIL_GIT", "off")
        # Nor the VS Code chrome (off in the terminal anyway, but a user's config may
        # say `chrome = on`); scenario 73 turns it on. The declaration marks are not gated.
        e.setdefault("IDEIL_CHROME", "off")
        # The status bar stays shown (the product hides it unless the settings file says; the
        # scenarios pin its row); a test of the hidden default sets IDEIL_STATUS_BAR=off.
        e.setdefault("IDEIL_STATUS_BAR", "on")
        # pyte reports 256/truecolour SGR as hex; the tests compare colour names
        e["IDEIL_COLORS"] = "16"
        removed = set()
        if env:
            e.update(env)
            for k in [k for k, v in e.items() if v is None]:
                del e[k]
                removed.add(k)
        # The command bar is on by default in the terminal at 100+ columns. The harness
        # sets it only with IDEIL_CHROME=on, since 44 scenarios at 100+
        # columns pin row numbers without it; `unenv IDEIL_COMMAND_BAR` (scenario 94) sees the
        # real default. docs/design/keys-and-menus.md.
        if "IDEIL_COMMAND_BAR" not in e and "IDEIL_COMMAND_BAR" not in removed:
            e["IDEIL_COMMAND_BAR"] = "on" if e.get("IDEIL_CHROME") == "on" else "off"
        # Every launch gets a private TMPDIR (`private_tmpdir`) unless the test names or removes
        # TMPDIR itself, whatever its settings folder: a killed app's stderr log, and with no
        # settings folder its crash-recovery copies, go there and are removed with it, and no test
        # sees another run's files.
        if "TMPDIR" not in (env or {}):
            e["TMPDIR"] = private_tmpdir()
        self.screen = pyte.Screen(cols, rows)
        self.stream = pyte.ByteStream(self.screen)
        paths = list(path) if isinstance(path, (list, tuple)) else [path]
        quiet = quiet_crashes() if quiet_crash else None
        if quiet is not None:
            # the app's own children (workers, Lean's server) keep the handler too (the test build's
            # keepCrashPorts), so a crash the test causes in them leaves no report either
            e["IDEIL_KEEP_CRASH_PORTS"] = "1"
        if quiet is not None:
            quiet.install()
        try:
            self.proc = pexpect.spawn(binary, paths, env=e, dimensions=(rows, cols), cwd=ROOT,
                                       preexec_fn=preexec)
        finally:
            if quiet is not None:
                quiet.uninstall()
        self.exitstatus = None
        # A real terminal always reads: drain the pty continuously so an app that writes more
        # than the pty buffer while a test waits on something else (processes, files, sleeps)
        # never blocks on its stdout flush (the runaway-eval restart test would stall).
        self._lock = threading.Lock()
        asked, turn = self.proc.ptyproc.isalive, threading.Lock()

        def isalive():
            """Whether the process still runs, asked by one thread at a time: `read_nonblocking` asks
            in the reader thread while a test asks too, and of two questions at the end of the process
            one finds no child any more and raises."""
            with turn:
                return asked()
        self.proc.ptyproc.isalive = isalive
        self._reader = threading.Thread(target=self._read_loop, daemon=True)
        self._reader.start()

    def _read_loop(self):
        """Reader-thread body: pull output from the pty and feed it to the pyte stream until EOF."""
        while True:
            try:
                data = self.proc.read_nonblocking(65536, timeout=0.05)
            except pexpect.TIMEOUT:
                continue
            except (pexpect.EOF, OSError, ValueError):
                return
            if data:
                with self._lock:
                    self.stream.feed(data)

    # -- output ---------------------------------------------------------
    def pump(self):
        """Output is fed by the reader thread; a short pause lets a frame in flight land."""
        time.sleep(0.005)

    def text(self):
        """The whole screen as one string, one line per row."""
        self.pump()
        with self._lock:
            return "\n".join(self.screen.display)

    def row(self, i):
        """Row `i` (0-based) of the screen as a string."""
        self.pump()
        with self._lock:
            return self.screen.display[i]

    def cell(self, r, c):
        """The pyte cell at row `r`, column `c` (both 0-based), with its character and attributes.
        """
        self.pump()
        with self._lock:
            return self.screen.buffer[r][c]

    def wait_for(self, regex, timeout=10):
        """Wait until `regex` matches somewhere on the screen and return the screen text. Raises
        AssertionError after `timeout` seconds (and dumps the screen to the shots directory).
        """
        pat = re.compile(regex)
        deadline = time.time() + timeout
        while True:
            t = self.text()
            if pat.search(t):
                return t
            if time.time() > deadline:
                self.dump("timeout")
                raise AssertionError("timed out waiting for %r; screen:\n%s" % (regex, t))
            time.sleep(0.025)

    def wait_start(self, regex):
        """Wait for the app's first screen (`regex` on it), up to START_TIMEOUT seconds: a cold start
        (the first test of a shard while other suites run) took over 10 s. Only the start gets the
        longer bound; every later wait keeps its own.
        """
        return self.wait_for(regex, START_TIMEOUT)

    def wait_until(self, pred, what="condition", timeout=10):
        """Wait until `pred(self)` is true. Raises AssertionError naming `what` after `timeout`
        seconds (and dumps the screen).
        """
        deadline = time.time() + timeout
        while True:
            self.pump()
            if pred(self):
                return
            if time.time() > deadline:
                self.dump("timeout")
                raise AssertionError("timed out waiting for %s; screen:\n%s" % (what, self.text()))
            time.sleep(0.025)

    def wait_for_not(self, regex, timeout=10):
        """Wait until `regex` no longer matches anywhere on the screen and return the screen text.
        Raises AssertionError after `timeout` seconds.
        """
        pat = re.compile(regex)
        deadline = time.time() + timeout
        while True:
            t = self.text()
            if not pat.search(t):
                return t
            if time.time() > deadline:
                self.dump("timeout")
                raise AssertionError("timed out waiting for %r to vanish; screen:\n%s" % (regex, t))
            time.sleep(0.025)

    # -- input ----------------------------------------------------------
    def send_keys(self, s):
        """Send text with named keys like <Enter>, <C-s>, <Up>, <Esc>, <PgDn>, <F1>.
        A bare <Esc> is followed by a pause so the app sees it as a lone Esc."""
        pos = 0
        buf = ""
        for m in _TOKEN.finditer(s):
            name = m.group(0)
            if name not in KEYS:
                continue
            buf += s[pos:m.start()]
            pos = m.end()
            if name == "<Esc>":
                if buf:
                    self.proc.send(buf.encode("utf-8"))
                    buf = ""
                self.proc.send(KEYS[name].encode())
                time.sleep(0.3)
            else:
                buf += KEYS[name]
        buf += s[pos:]
        if buf:
            self.proc.send(buf.encode("utf-8"))

    def resize(self, cols, rows):
        """Resize the terminal model and the pty to `cols` x `rows` cells, so the app sees SIGWINCH.
        """
        self.cols, self.rows = cols, rows
        self.pump()
        with self._lock:
            self.screen.resize(rows, cols)
        self.proc.setwinsize(rows, cols)

    def paste(self, text):
        """Bracketed paste of `text`."""
        self.proc.send((PASTE_START + text + PASTE_END).encode("utf-8"))

    # -- process --------------------------------------------------------
    @property
    def pid(self):
        """The process id of the app."""
        return self.proc.pid

    def descendants(self):
        """[(pid, comm)] of every process below the app, found with pgrep -P. A pgrep that does not
        answer within 10 s, or fails (an exit status other than 0, found, and 1, none found), raises
        RuntimeError: a check that no process is left never reads a failed probe as an empty list."""
        out, todo = [], [self.proc.pid]
        while todo:
            p = todo.pop()
            try:
                r = subprocess.run(["pgrep", "-P", str(p)], capture_output=True, text=True,
                                   timeout=10)
            except subprocess.TimeoutExpired:
                raise RuntimeError("pgrep -P %d did not answer within 10 s" % p)
            if r.returncode not in (0, 1):
                raise RuntimeError("pgrep -P %d failed (%d): %s" % (p, r.returncode, r.stderr))
            kids = r.stdout.split()
            for k in map(int, kids):
                try:
                    with open("/proc/%d/comm" % k) as f:
                        comm = f.read().strip()
                except OSError:
                    r = subprocess.run(["ps", "-o", "comm=", "-p", str(k)],
                                       capture_output=True, text=True).stdout.strip()
                    comm = r.split("/")[-1] if r else "?"
                out.append((k, comm))
                todo.append(k)
        return out

    def engine_workers(self):
        """PIDs of the app's engine workers: the shared-runtime worker (`ideil-engine-rt`) or the
        built-in one (`ideil-engine`)."""
        return [p for p, c in self.descendants() if c in ENGINE_WORKERS]

    def kill_child(self, name, sig=signal.SIGKILL):
        """Send `sig` to every descendant whose comm is `name` (e.g. "lean"; `a|b` for either).
        Returns pids."""
        names = name.split("|")
        pids = [p for p, c in self.descendants() if any(c == n or c == n[:15] for n in names)]
        for p in pids:
            os.kill(p, sig)
        return pids

    def signal(self, sig):
        """Send signal `sig` to the app process."""
        os.kill(self.proc.pid, sig)

    def proc_status(self):
        """The app's /proc/<pid>/status as a dict of field name to value text (Linux only; raises
        OSError elsewhere).
        """
        with open("/proc/%d/status" % self.proc.pid) as f:
            return dict(line.rstrip("\n").split(":", 1) for line in f if ":" in line)

    def proc_rss(self):
        """Resident set size of the app in kB (Linux /proc, else ps)."""
        try:
            return int(self.proc_status()["VmRSS"].split()[0])
        except OSError:
            r = subprocess.run(["ps", "-o", "rss=", "-p", str(self.proc.pid)],
                               capture_output=True, text=True).stdout.strip()
            return int(r or 0)

    def monkey(self, n=1000, seed=0, resize=True, allow_quit_save=False, rss_every=0):
        """Send `n` random actions (never Ctrl-Q/Ctrl-S unless allowed). Returns RSS samples
        (kB) taken every `rss_every` actions (empty list if 0)."""
        rnd = random.Random(seed)
        chars = "abcdefghijklmnopqrstuvwxyzABCXYZ0123456789 :=()[]{}.,;-+*/<>_|∀∃→λ⟨⟩"
        named = ["<Up>", "<Down>", "<Left>", "<Right>", "<Enter>", "<BS>", "<Del>", "<PgUp>",
                 "<PgDn>", "<Home>", "<End>", "<C-Home>", "<C-End>", "<C-z>", "<C-y>", "<F9>",
                 "<C-l>"]
        if allow_quit_save:
            named += ["<C-s>", "<C-q>"]
        samples = []
        saved_delay = self.proc.delaybeforesend
        self.proc.delaybeforesend = None  # pexpect sleeps 50 ms before each send by default
        try:
            self._monkey_loop(n, rnd, chars, named, resize, rss_every, samples)
        finally:
            self.proc.delaybeforesend = saved_delay
        self.pump()
        return samples

    def _monkey_loop(self, n, rnd, chars, named, resize, rss_every, samples):
        """The loop of `monkey`: `n` random characters, named keys, palette opens and (if `resize`)
        resizes, appending an RSS sample to `samples` every `rss_every` actions.
        """
        for i in range(n):
            x = rnd.random()
            if x < 0.5:
                self.proc.send(rnd.choice(chars).encode("utf-8"))
            elif x < 0.98:
                self.send_keys(rnd.choice(named))
            elif x < 0.99 or not resize:
                # the palette (F1) captures keys and Enter would run a command: open it
                # rarely and always close it again
                self.send_keys("<F1><Esc>" if rnd.random() < 0.5 else "<F1>x<Esc>")
            else:
                self.resize(rnd.randint(40, 160), rnd.randint(8, 50))
            if i % 20 == 0:
                self.pump()
            if rss_every and i % rss_every == 0:
                samples.append(self.proc_rss())
            time.sleep(rnd.uniform(0.0, 0.01))

    # -- checks ---------------------------------------------------------
    @staticmethod
    def assert_file(path, expected):
        """Assert that the file at `path` holds exactly `expected` (str is encoded as UTF-8); raises
        AssertionError otherwise.
        """
        with open(path, "rb") as f:
            got = f.read()
        if isinstance(expected, str):
            expected = expected.encode("utf-8")
        if got != expected:
            raise AssertionError("file %s: expected %r, got %r" % (path, expected, got))

    def dump(self, name):
        """Write the current screen text to tests/pty/shots/<name>.txt for post-mortem reading."""
        os.makedirs(SHOTS, exist_ok=True)
        with open(os.path.join(SHOTS, name + ".txt"), "w", encoding="utf-8") as f:
            f.write("\n".join(self.screen.display) + "\n")

    def wait_exit(self, timeout=10):
        """Wait up to `timeout` seconds for the app to exit, close the pty and return the exit
        status. Raises AssertionError if it is still running.
        """
        deadline = time.time() + timeout
        while self.proc.isalive():
            self.pump()
            if time.time() > deadline:
                raise AssertionError("app did not exit")
            time.sleep(0.025)
        self.pump()
        self.proc.close()
        self.exitstatus = self.proc.exitstatus
        return self.exitstatus

    def close(self):
        """Terminate the app if it is still running and release the pty; never raises."""
        if self.proc.isalive():
            self.proc.terminate(force=True)
        try:
            self.proc.close(force=True)
        except Exception:
            pass


# ---------------------------------------------------------------------------
# Scenario runner: plain-text step files in tests/scenarios/*.txt
# (one step per line; the command list is in tests/scenarios/README.md)
# ---------------------------------------------------------------------------
SCENARIOS = os.path.join(ROOT, "tests", "scenarios")
FIXTURES = os.path.join(ROOT, "tests", "fixtures")


def unescape(s):
    """Decode \\n \\r \\t \\e \\s \\\\ \\xNN \\uNNNN; other text (UTF-8) is kept as is."""
    def rep(m):
        """Replacement function for `re.sub`: the character for one escape sequence."""
        e = m.group(1)
        if e[0] in "xu" and len(e) > 1:
            return chr(int(e[1:], 16))
        return {"n": "\n", "r": "\r", "t": "\t", "e": "\x1b", "\\": "\\", "s": " "}.get(e, "\\" + e)
    return re.sub(r"\\(x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)", rep, s)


def settings_folder(e):
    """The settings folder of an app started with the environment `e` (Ideil.Project.ConfigDir):
    IDEIL_HOME's (None for `off`), else IDEIL_CONFIG's folder, else `$HOME/.config/ideil-cad`
    (`IDENTITY`; None with no HOME)."""
    home, cfg = e.get("IDEIL_HOME"), e.get("IDEIL_CONFIG")
    if home:
        return None if home == "off" else home
    if cfg and cfg != "off":
        return os.path.dirname(cfg) or "."
    if e.get("HOME") is None:
        return None
    return os.path.join(e["HOME"], ".config", IDENTITY["folder"])


def no_settings_folder(e):
    """Whether an app started with the environment `e` has no settings folder."""
    return settings_folder(e) is None


_RUN_TMPDIR = []


def run_tmpdir():
    """This run's per-user temporary folder for apps without a settings folder: `tmp` (mode 0700)
    in the run's scratch home, so it goes with the scratch home and no other run sees it."""
    if not _RUN_TMPDIR:
        d = os.path.join(SCRATCH_HOME, "tmp")
        os.makedirs(d, mode=0o700, exist_ok=True)
        _RUN_TMPDIR.append(d)
    return _RUN_TMPDIR[0]


def private_tmpdir():
    """The private TMPDIR of every process this suite starts: the folder of the running test file
    when tests/pty/run_par.py runs it (its TMPDIR, inside the run's folder `IDEIL_PTY_TMP_ROOT`,
    which the runner removes at its end), else `run_tmpdir()` (removed with the scratch home)."""
    root = os.environ.get("IDEIL_PTY_TMP_ROOT")
    t = os.environ.get("TMPDIR")
    if root and t and os.path.realpath(t).startswith(os.path.realpath(root) + os.sep):
        return t
    return run_tmpdir()


# Every process the tests start, the app through `App` or another way, inherits a private TMPDIR
# (`private_tmpdir`), never the per-user temporary folder of the caller: what a killed process leaves
# there goes with the run. A test that needs the shared folder unsets TMPDIR itself and cleans up.
os.environ["TMPDIR"] = private_tmpdir()


def user_temp_dir(e):
    """The per-user temporary folder of an app started with the environment `e`, as the app
    finds it (`ideil_user_temp_dir` in c/ideil_errlog.c): the real path of $TMPDIR when that is a
    directory of this user that neither group nor others may write, else the folder
    `getconf DARWIN_USER_TEMP_DIR` names; None when neither is."""
    cands = [e.get("TMPDIR")]
    try:
        cands.append(subprocess.run(["getconf", "DARWIN_USER_TEMP_DIR"], capture_output=True,
                                    text=True).stdout.strip())
    except OSError:
        pass
    for c in cands:
        if not c:
            continue
        r = os.path.realpath(c)
        try:
            st = os.stat(r)
        except OSError:
            continue
        if os.path.isdir(r) and st.st_uid == os.getuid() and not st.st_mode & 0o022:
            return r
    return None


def recovery_folder(env=None):
    """The recovery folder of an app started with `env` over this process's environment (a value
    of None counts as unset): `<settings folder>/recover` (`settings_folder`), else `<per-user
    temporary folder>/ideil-cad-recover` (`user_temp_dir`, with the TMPDIR `App` gives a launch);
    None when there is none. Each instance keeps its copies in a folder of its own inside it
    (`instance_folders`); copies of no instance lie in it directly."""
    e = dict(os.environ)
    e.update(env or {})
    for k in [k for k, v in e.items() if v is None]:
        del e[k]
    d = settings_folder(e)
    if d is not None:
        return os.path.join(d, "recover")
    if "TMPDIR" not in (env or {}):
        e["TMPDIR"] = private_tmpdir()
    t = user_temp_dir(e)
    return None if t is None else os.path.join(t, IDENTITY["folder"] + "-recover")


def instance_folders(rdir):
    """The instance folders in the recovery folder `rdir` (`inst-[<host>-]<pid>-<start>-<random>`,
    Ideil.Project.Recovery.Instance.name), real folders only, sorted by name."""
    try:
        names = sorted(os.listdir(rdir))
    except OSError:
        return []
    return [os.path.join(rdir, n) for n in names
            if re.fullmatch(r"inst-(?:[0-9a-f]{16}-)?(?:0|[1-9][0-9]*)-(?:0|[1-9][0-9]*)-[0-9a-f]{8}", n)
            and os.path.isdir(os.path.join(rdir, n)) and not os.path.islink(os.path.join(rdir, n))]


def copy_name(path):
    """The name of the crash-recovery copy of the file `path` (Ideil.Project.Recovery.fileName):
    16 hex digits of the FNV-1a hash of its real path, `-`, and the file's name with ASCII letters,
    digits, `.`, `_` and `-` kept and the rest `_`, at most 64 of them."""
    canon = os.path.realpath(os.path.abspath(path))
    h = 0xcbf29ce484222325
    for b in canon.encode("utf-8"):
        h = ((h ^ b) * 0x100000001b3) & 0xffffffffffffffff
    keep = set("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789._-")
    name = "".join(c if c in keep else "_" for c in os.path.basename(canon)[:64])
    return "%016x-%s" % (h, name)


def recovery_path(path, env=None):
    """Where the app keeps the crash-recovery copy of the file `path`: the newest copy of that
    name (`copy_name`) in an instance folder of the recovery folder (`recovery_folder`,
    `instance_folders`) when there is one, else its place directly in the recovery folder (where a
    test plants a copy of no instance). None without a recovery folder."""
    d = recovery_folder(env)
    if d is None:
        return None
    found = instance_copies(d, copy_name(path))
    if found:
        return found[-1]
    return os.path.join(d, copy_name(path))


def instance_copies(rdir, name):
    """The copies named `name` in the instance folders of the recovery folder `rdir`, oldest
    first by modification time; a copy that goes away while it is read (one being replaced) is
    left out."""
    out = []
    for f in instance_folders(rdir):
        try:
            out.append((os.stat(os.path.join(f, name)).st_mtime_ns, os.path.join(f, name)))
        except OSError:
            continue
    return [c for _, c in sorted(out)]


def wait_recovery_copy(path, env=None, timeout=10):
    """The path of the newest crash-recovery copy of the file `path` in an instance folder of the
    recovery folder of `env` (`recovery_path`), waited for until one exists; AssertionError when
    none exists after `timeout` seconds or there is no recovery folder."""
    d = recovery_folder(env)
    if d is None:
        raise AssertionError("no recovery folder for this environment")
    end = time.time() + timeout
    while True:
        found = instance_copies(d, copy_name(path))
        if found:
            return found[-1]
        if time.time() > end:
            raise AssertionError("no recovery copy of %s in %s after %s s" % (path, d, timeout))
        time.sleep(0.05)


def all_copies(env=None):
    """Every copy in the recovery folder of `env` and in its instance folders (no temporary file,
    no copy set aside), each as (its path, its header, its text) (`read_copy`), sorted by path;
    an unreadable one has None for its header and text."""
    d = recovery_folder(env)
    if d is None:
        return []
    out = []
    for f in [d] + instance_folders(d):
        try:
            names = sorted(os.listdir(f))
        except OSError:
            continue
        for n in names:
            p = os.path.join(f, n)
            if n.startswith(".") or n.endswith(".tmp") or n.endswith(".bad") or not os.path.isfile(p):
                continue
            r = read_copy(p)
            out.append((p, r[0] if r else None, r[1] if r else None))
    return out


COPY_MAGIC = "IDEiL recovery copy 1"


def read_copy(copy):
    """A recovery copy's header (a dict of its `key = value` lines) and text (Ideil.UI.Backup), or
    None when `copy` is missing or is not a copy."""
    try:
        with open(copy, "rb") as f:
            raw = f.read()
    except OSError:
        return None
    end = raw.find(b"\n\n")
    if end < 0:
        return None
    lines = raw[:end].decode("utf-8").split("\n")
    if lines[0] != COPY_MAGIC:
        return None
    head = dict(l.split(" = ", 1) if " = " in l else (l.rstrip(" ="), "") for l in lines[1:])
    return head, raw[end + 2:].decode("utf-8")


def copy_text(copy):
    """The text of the recovery copy `copy` (`read_copy`), or None."""
    r = read_copy(copy)
    return r[1] if r else None


def make_copy(kind, path, root, text, time_s=None, mtime=None, tab=(0, 0), cursor=(0, 0)):
    """The bytes of a recovery copy as IDEiL writes one (Ideil.UI.Backup.encode)."""
    head = [COPY_MAGIC, "kind = %s" % kind]
    if path:
        head.append("path = %s" % path)
    m = "none" if mtime is None else "%d %d" % mtime
    data = text.encode("utf-8")
    head += ["root = %s" % root, "time = %d" % int(time_s if time_s is not None else time.time()),
             "mtime = %s" % m, "tab = %d %d" % tab, "cursor = %d %d" % cursor,
             "bytes = %d" % len(data)]
    return ("\n".join(head) + "\n\n").encode("utf-8") + data


class ScenarioError(AssertionError):
    pass


class Scenario:
    """Runs a scenario file. Each non-blank line not starting with `#` is
    `<command> <argument>`, the argument being the rest of the line after one space.
    $TMP (a fresh temp dir), $ROOT and $FIXTURES are substituted in path arguments."""

    def __init__(self, path, tmp):
        """Prepare to run the scenario file `path`, using `tmp` as the temporary directory that
        `$TMP` stands for.
        """
        self.path = path
        self.name = os.path.splitext(os.path.basename(path))[0]
        self.tmp = tmp
        self.app = None
        self.apps = []
        # Scenarios are editor-level and deterministic: no engine unless a scenario sets `env IDEIL_ENGINE ...`.
        self.env = {"IDEIL_ENGINE": "off"}
        # `quiet_crash`: the app (and its children) crash on purpose; no report (App(quiet_crash))
        self.quiet_crash = False
        self.timeout = 10.0
        with open(path, encoding="utf-8") as f:
            self.lines = f.read().split("\n")

    def subst(self, s):
        """Substitute $TMP, $FIXTURES and $ROOT in `s`, then `$RECOVER{<path>}` by the place of
        that file's crash-recovery copy under the scenario's environment (`recovery_path`)."""
        s = (s.replace("$TMP", self.tmp).replace("$FIXTURES", FIXTURES)
             .replace("$ROOT", ROOT))
        return re.sub(r"\$RECOVER\{([^}]*)\}",
                      lambda m: recovery_path(m.group(1), self.env) or "/nonexistent", s)

    def need_app(self):
        """The running app, or ScenarioError if no `open` step has started one."""
        if self.app is None:
            raise ScenarioError("no app: use `open <path>` first")
        return self.app

    def run(self):
        """Execute every step of the file in order; an AssertionError in a step is re-raised as
        ScenarioError with the file name, line number and step text.
        """
        for n, raw in enumerate(self.lines, 1):
            line = raw.rstrip("\r")
            if not line.strip() or line.lstrip().startswith("#"):
                continue
            cmd, _, arg = line.partition(" ")
            fn = getattr(self, "do_" + cmd, None)
            if fn is None:
                raise ScenarioError("%s:%d: unknown step %r" % (self.path, n, cmd))
            try:
                fn(arg)
            except AssertionError as e:
                if self.app:
                    self.app.dump("scenario-%s" % self.name)
                raise ScenarioError("%s:%d: `%s` failed: %s"
                                    % (os.path.basename(self.path), n, line, e)) from None

    def close(self):
        """Close every app this scenario started, dumping each screen first."""
        for a in self.apps:
            try:
                a.dump("scenario-%s" % self.name)
            except Exception:
                pass
            a.close()

    # -- steps ----------------------------------------------------------
    def do_env(self, arg):
        """env K=V  (applies to later `open` steps)"""
        k, _, v = arg.partition("=")
        self.env[k.strip()] = self.subst(v)

    def do_unenv(self, arg):
        """unenv K  (later `open` steps run without K, e.g. `unenv IDEIL_ENGINE` for the default
        engine)"""
        self.env[arg.strip()] = None

    def do_kill_child(self, arg):
        """kill_child <name>  (SIGKILL every descendant process named <name>, `a|b` for either; at least one;
        )"""
        pids = self.need_app().kill_child(arg.strip())
        if not pids:
            raise AssertionError("no child process named %r: %r"
                                 % (arg.strip(), self.app.descendants()))

    def do_timeout(self, arg):
        """timeout <seconds>  (for later expect/assert steps; default 10)"""
        self.timeout = float(arg)

    def do_quiet_crash(self, arg):
        """quiet_crash  (the app opened after this crashes on purpose, or a child of it does: started
        under the quiet crash handler, which its children keep; no crash report, no dialog)"""
        self.quiet_crash = True

    def do_copy(self, arg):
        """copy <src> <dst>  (copies a file; both paths have $TMP/$ROOT/$FIXTURES substituted)."""
        src, dst = [self.subst(x) for x in shlex.split(arg)]
        shutil.copyfile(src, dst)

    def do_write(self, arg):
        """write <path> <content with escapes>"""
        p, _, content = arg.partition(" ")
        os.makedirs(os.path.dirname(self.subst(p)), exist_ok=True)
        with open(self.subst(p), "w", encoding="utf-8") as f:
            f.write(unescape(content))

    def do_open(self, arg):
        """open <path>... [COLSxROWS]  (default 80x24; waits for the status bar, or with the bar
        hidden for the message line's F1 hint; several paths open one tab each; a lone `-` path: no
        file argument)"""
        parts = arg.split()
        cols, rows = 80, 24
        if len(parts) > 1 and re.fullmatch(r"\d+[xX]\d+", parts[-1]):
            cols, rows = map(int, parts.pop().lower().split("x"))
        if self.app is not None and self.app.proc.isalive():
            self.app.close()
        # `open - WxH`: a lone `-` launches with no file argument
        paths = [] if parts == ["-"] else [self.subst(p) for p in parts]
        self.app = App(paths if len(paths) != 1 else paths[0], cols, rows, env=dict(self.env) or None,
                       quiet_crash=self.quiet_crash)
        self.apps.append(self.app)
        self.app.wait_for(r"IDEiL  |F1 commands", self.timeout)

    def do_type(self, arg):
        """type <text with <Enter>-style tokens>  (`$TMP` is substituted, for path prompts)"""
        self.need_app().send_keys(arg.replace("$TMP", self.tmp))

    def do_key(self, arg):
        """key <Name> [<Name>...]"""
        names = arg.split()
        bad = [k for k in names if "<%s>" % k not in KEYS]
        if bad:
            raise ScenarioError("unknown key(s) %s" % bad)
        self.need_app().send_keys("".join("<%s>" % k for k in names))

    def do_raw(self, arg):
        """raw <bytes with escapes>"""
        self.need_app().proc.send(unescape(arg).encode("utf-8"))

    def do_click(self, arg):
        """click <col> <row> [left|right]  (1-based cells; SGR 1006 press + release)"""
        parts = arg.split()
        button = parts[2] if len(parts) == 3 else "left"
        if len(parts) not in (2, 3) or button not in ("left", "right"):
            raise ScenarioError("click <col> <row> [left|right]")
        col, row = int(parts[0]), int(parts[1])
        b = {"left": 0, "right": 2}[button]
        self.need_app().proc.send(("\x1b[<%d;%d;%dM\x1b[<%d;%d;%dm" % (b, col, row, b, col, row)).encode())

    def do_paste(self, arg):
        """paste <text with escapes>  (bracketed paste)"""
        self.need_app().paste(unescape(arg))

    def do_expect(self, arg):
        """expect <regex>  (wait until the regex matches the screen)."""
        self.need_app().wait_for(arg, self.timeout)

    def do_expect_not(self, arg):
        """expect_not <regex>  (wait until the regex no longer matches the screen)."""
        self.need_app().wait_for_not(arg, self.timeout)

    def do_expect_row(self, arg):
        """expect_row <n> <regex>; n < 0 counts from the bottom (-1 = status bar).
        Trailing blanks are stripped from the row before matching."""
        n, _, rx = arg.partition(" ")
        a = self.need_app()
        i = int(n)
        pat = re.compile(rx)
        a.wait_until(lambda x: pat.search(x.row(i if i >= 0 else x.rows + i).rstrip())
                     is not None,
                     "row %s =~ %r" % (n, rx), self.timeout)

    # pyte cell attributes `expect_cell` can check
    CELL_ATTRS = ("data", "fg", "bg", "bold", "underscore", "reverse", "italics")

    @classmethod
    def _cell_preds(cls, specs):
        """[(attr, value)] from `attr=value` words; booleans accept true/false/1/0."""
        out = []
        for w in specs:
            k, eq, v = w.partition("=")
            if not eq or k not in cls.CELL_ATTRS:
                raise ScenarioError("bad cell check %r (attrs: %s)" % (w, " ".join(cls.CELL_ATTRS)))
            if k in ("bold", "underscore", "reverse", "italics"):
                v = v.lower() in ("1", "true", "yes", "on")
            elif k == "data":
                v = unescape(v)
            out.append((k, v))
        return out

    @staticmethod
    def _cell_ok(cell, preds):
        """Whether `cell` satisfies every (attribute, value) pair in `preds`."""
        return all(getattr(cell, k) == v for k, v in preds)

    @staticmethod
    def _describe(cell):
        """A one-line description of a cell's character and attributes, for failure messages."""
        return "data=%r fg=%s bg=%s bold=%s underscore=%s reverse=%s" % (
            cell.data, cell.fg, cell.bg, cell.bold, cell.underscore, cell.reverse)

    def do_expect_cell(self, arg):
        """expect_cell <row> <col> <attr>=<value> [...]  (pyte attribute names: data fg bg
        bold underscore reverse; colours as pyte names them, e.g. red, default, brightblack)"""
        parts = arg.split()
        r, c, preds = int(parts[0]), int(parts[1]), self._cell_preds(parts[2:])
        a = self.need_app()
        row = lambda x: r if r >= 0 else x.rows + r
        try:
            a.wait_until(lambda x: self._cell_ok(x.cell(row(x), c), preds),
                         "cell (%s, %s) %s" % (r, c, " ".join(parts[2:])), self.timeout)
        except AssertionError as e:
            raise AssertionError("%s\ncell is %s" % (e, self._describe(a.cell(row(a), c)))) from None

    def do_expect_cell_re(self, arg):
        r"""expect_cell_re <row> <regex> <attr>=<value> [...]: the cell where the first match
        of <regex> in the row starts (the regex is one word: use \s for spaces)"""
        parts = arg.split()
        r, pat, preds = int(parts[0]), re.compile(parts[1]), self._cell_preds(parts[2:])
        a = self.need_app()
        row = lambda x: r if r >= 0 else x.rows + r

        def ok(x):
            """Predicate for `wait_until`: the regex matches in the row and the cell at its start
            has the wanted attributes.
            """
            m = pat.search(x.row(row(x)))
            return m is not None and self._cell_ok(x.cell(row(x), m.start()), preds)
        a.wait_until(ok, "row %s =~ %r with %s" % (r, parts[1], " ".join(parts[2:])), self.timeout)

    def do_shot(self, arg):
        """shot <name>  (text dump to tests/pty/shots/<name>.txt; PNGs need tests/harness)"""
        self.need_app().dump(arg.strip() or self.name)

    RESIZE_SETTLE = 0.4

    def do_resize(self, arg):
        """resize <cols> <rows>. Then sleeps 400 ms: the app polls the size once per tick
        (~100-200 ms), and a second resize inside one tick is never seen by it. Note
        that pyte itself truncates/shifts rows on shrink, so check for text only a repaint
        can produce."""
        cols, rows = map(int, arg.split())
        self.need_app().resize(cols, rows)
        time.sleep(self.RESIZE_SETTLE)

    def do_run(self, arg):
        """run <shell command>  (runs in $TMP, $TMP/$ROOT/$FIXTURES substituted; waits for it and
        fails on a non-zero exit)"""
        r = subprocess.run(self.subst(arg), shell=True, cwd=self.tmp, capture_output=True,
                           text=True, timeout=max(self.timeout, 30))
        if r.returncode != 0:
            raise AssertionError("`%s` exited %d: %s%s" % (arg, r.returncode, r.stdout, r.stderr))

    def do_sleep(self, arg):
        """sleep <ms>  (pause for the given whole number of milliseconds). Anything else fails the
        step: a fraction such as `0.5`, written as seconds, would pause a thousandth of that.
        """
        if not re.fullmatch(r"[0-9]+", arg.strip()):
            raise AssertionError("sleep takes whole milliseconds, got %r" % arg)
        time.sleep(int(arg) / 1000.0)

    def do_assert_file(self, arg):
        """assert_file <path> <exact content with escapes>"""
        p, _, content = arg.partition(" ")
        p = self.subst(p)
        deadline = time.time() + self.timeout
        while True:
            try:
                App.assert_file(p, unescape(content))
                return
            except (AssertionError, OSError):
                if time.time() > deadline:
                    if not os.path.exists(p):
                        raise AssertionError("file %s does not exist" % p)
                    raise
                time.sleep(0.05)

    def do_assert_no_file(self, arg):
        """assert_no_file <path>  (fails if the path exists)."""
        p = self.subst(arg.strip())
        if os.path.exists(p):
            raise AssertionError("file %s exists" % p)

    def do_assert_alive(self, _arg):
        """assert_alive  (fails if the app has exited)."""
        if not self.need_app().proc.isalive():
            raise AssertionError("app is not running")

    def do_wait_exit(self, arg):
        """wait_exit [code]"""
        code = self.need_app().wait_exit(self.timeout)
        if arg.strip() and code != int(arg):
            raise AssertionError("exit status %r, expected %s" % (code, arg))
