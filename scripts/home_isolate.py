# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""The Python side of scripts/home-isolate.sh: point HOME at a per-run scratch directory.

    sys.path.insert(0, "<checkout>/scripts"); import home_isolate; home_isolate.isolate()

Test modules that start IDEiL or a test executable call `isolate()` before they start anything:
HOME and CFFIXED_USER_HOME become a fresh /tmp/ideil-home.<random> (IDEIL_HOME_ROOT in place of /tmp when
set: a test of this module names a private folder; unless the caller already
runs under one: IDEIL_REAL_HOME set and HOME different from it), ELAN_HOME, PYTHONUSERBASE and
PLAYWRIGHT_BROWSERS_PATH keep naming the real ones, and IDEIL_REAL_HOME keeps the real home for
tools that read it. Children inherit the environment, so even a product bug cannot write the real
~/.config/ideil-cad or ~/.config/ideil (docs/design/testing.md). `isolate()` also switches the Library's
downloads off unless the caller names a folder (`IDEIL_LIBRARY`), keeps the status bar shown in the
test build unless the caller says (`IDEIL_STATUS_BAR=on`), names the suites' workspace trust (`trust()`, docs/design/testing.md) and pins the toolchain the
suite runs under (`pin_toolchain()`, the twin of scripts/env.sh, docs/design/testing.md):
the one this checkout's lean-toolchain names, its bin first on PATH, never elan's default.
The home records its holder (`<pid> <start time>` in `.ideil-home-holder`, as home-isolate.sh writes it) and is
removed when that process exits.

    python3 -I scripts/home_isolate.py alive FILE        exit 0 when FILE's holder still runs
    python3 -I scripts/home_isolate.py release HOME PID  remove HOME unless a running process may still use it:
                                                         one PID started, or one whose environment names HOME
                                                         (the sourcing shell's EXIT trap; PID is that shell)
    python3 -I scripts/home_isolate.py sweep [--root DIR] [--dry-run]
    python3 -I scripts/home_isolate.py selftest

`sweep` removes the scratch homes (`ideil-home.*`, this user's) under DIR (default IDEIL_HOME_ROOT, else /tmp) whose holder is gone:
its pid is not running, or runs with another start time (the pid was reused), and that no running process may
still use (`users_of`: one whose environment names it as HOME, or a member of the process group the holder led
and recorded in `.ideil-home-group`: a child the holder started may outlive it). A home whose holder cannot be told (no
record, an unreadable or empty one, one without a start time) is never removed; each is named. The removal at
exit (`release`, from the sourcing shell's EXIT trap or this module's) likewise leaves a home to the sweep while a
process the holder started still runs, or one that names the home. `selftest` runs the sweep
on a private root (never on the shared temporary folder), the removal at exit from bash and zsh, and the refusal
in a shell where home-isolate.sh cannot find its folder.

`engine_lib_why()` says whether the checkout's engine library is older than its sources, the check
the terminal harness and the engine suite make before they start workers on it.

    python3 -I scripts/home_isolate.py engine-lib

prints why when it is not current.
Exit status: a library; the commands: 0 on success (for `engine-lib`: the library is current), 1
otherwise, 2 on a bad argument.
Python, not Lean: the pty and QA suites are Python and must set their own process environment
before they spawn anything.
"""

import atexit
import json
import os
import re
import shutil
import signal
import site
import subprocess
import sys
import tempfile
import time

HOLDER = ".ideil-home-holder"
GROUP = ".ideil-home-group"


# the variables naming the real home that the suites need from it on purpose (scripts/home-isolate.sh `_hi_keep`)
KEEP = {"HOME", "CFFIXED_USER_HOME", "ZDOTDIR", "ELAN_HOME", "PYTHONUSERBASE", "PLAYWRIGHT_BROWSERS_PATH", "PATH",
        "PWD", "OLDPWD"}


def names_home(value, real):
    """Whether `value` names the folder `real` or a path under it (alone or as one item of a `:` list). A value is a
    path when it starts with `/` and holds no `=` (a path with blanks is one); anything else is a setting."""
    if not value.startswith("/") or "=" in value:
        return False
    return any(v == real or v.startswith(real + "/") for v in value.split(":"))


def harness_path(value, elan=None):
    """Whether `value` names this checkout or the toolchain folder (`elan`, ELAN_HOME): the paths of the real home
    an IDEIL_* setting of the suites may name on purpose (a fixture, the suite toolchain)."""
    roots = [CHECKOUT] + ([elan] if elan else [])
    return all(any(v == r or v.startswith(r + "/") for r in roots) for v in value.split(":"))


def scrub(env, real, scratch, first=True):
    """The shells the suites start read no start-up file of the real home `real`: ZDOTDIR is the scratch home,
    BASH_ENV, ENV, PROMPT_COMMAND and USER_ZDOTDIR go, and at the first isolation (`first`; a nested process keeps
    what its caller set on purpose) so does every other variable that names `real` (`names_home`), except `KEEP`,
    IDEIL_REAL_HOME and an IDEIL_* setting that names this checkout or the toolchain (`harness_path`): an IDEIL_HOME
    or another IDEIL_* setting naming a folder of the real home elsewhere goes (scripts/home-isolate.sh does the
    same)."""
    env["ZDOTDIR"] = scratch
    for k in ("BASH_ENV", "ENV", "PROMPT_COMMAND", "USER_ZDOTDIR"):
        env.pop(k, None)
    if not first:
        return
    elan = env.get("ELAN_HOME")
    for k in [k for k, v in env.items() if k not in KEEP and k != "IDEIL_REAL_HOME" and names_home(v, real)
              and not (k.startswith("IDEIL_") and harness_path(v, elan))]:
        env.pop(k, None)


def isolate():
    """Redirect HOME for this process and its children (idempotent); returns the scratch home."""
    env = os.environ
    real = env.get("IDEIL_REAL_HOME")
    if real and env.get("HOME") and env["HOME"] != real:
        env.setdefault("CFFIXED_USER_HOME", env["HOME"])
        scrub(env, real, env["HOME"], first=False)
        env.setdefault("IDEIL_LIBRARY", "off")  # the Library's downloads, as home-isolate.sh
        env.setdefault("IDEIL_STATUS_BAR", "on")  # the suites' status bar, as home-isolate.sh
        pin_toolchain()
        trust(env["HOME"])
        return env["HOME"]
    real = env.get("HOME") or os.path.expanduser("~")
    env["IDEIL_REAL_HOME"] = real
    env.setdefault("ELAN_HOME", os.path.join(real, ".elan"))
    elan_bin = os.path.join(env["ELAN_HOME"], "bin")
    if elan_bin not in env.get("PATH", "").split(os.pathsep):
        env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")
    if not env.get("PYTHONUSERBASE"):
        env["PYTHONUSERBASE"] = site.getuserbase()
    pw = os.path.join(real, "Library", "Caches", "ms-playwright")
    if sys.platform == "darwin" and not env.get("PLAYWRIGHT_BROWSERS_PATH") and os.path.isdir(pw):
        env["PLAYWRIGHT_BROWSERS_PATH"] = pw
    scratch = tempfile.mkdtemp(prefix="ideil-home.", dir=home_root())
    pid = os.getpid()
    with open(os.path.join(scratch, HOLDER), "w", encoding="utf-8") as f:
        f.write("%d %s\n" % (pid, start_time(pid)))
    if os.getpgid(0) == pid:  # the holder leads its process group: its children are in it
        with open(os.path.join(scratch, GROUP), "w", encoding="utf-8") as f:
            f.write("%d\n" % pid)
    atexit.register(remove_own, scratch, pid)
    # `atexit` runs on a normal exit only: SIGTERM, when nothing else handles it, becomes one
    if signal.getsignal(signal.SIGTERM) is signal.SIG_DFL:
        signal.signal(signal.SIGTERM, lambda *_: sys.exit(128 + signal.SIGTERM))
    env["HOME"] = scratch
    env["CFFIXED_USER_HOME"] = scratch
    scrub(env, real, scratch)
    env.setdefault("IDEIL_LIBRARY", "off")  # the Library's downloads, as home-isolate.sh
    env.setdefault("IDEIL_STATUS_BAR", "on")  # the suites' status bar, as home-isolate.sh
    pin_toolchain()
    trust(scratch)
    return scratch


CHECKOUT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def toolchain_name():
    """The toolchain this checkout's lean-toolchain names (`leanprover/lean4:v4.36.0`)."""
    with open(os.path.join(CHECKOUT, "lean-toolchain"), encoding="utf-8") as f:
        return f.read().strip()


def toolchain_dir(name=None):
    """The folder of toolchain `name` (default: `toolchain_name()`; the short `v4.34.1` form too) in
    elan's toolchains under ELAN_HOME (else ~/.elan), or None when it is not installed there: a test of
    a fixture on another toolchain then skips and names it (the twin of `ideil_toolchain_dir`); without
    ELAN_HOME, the real home's .elan (IDEIL_REAL_HOME, else the home)."""
    t = name or toolchain_name()
    if ":" not in t:
        t = "leanprover/lean4:" + t
    home = os.environ.get("ELAN_HOME") or os.path.join(
        os.environ.get("IDEIL_REAL_HOME") or os.path.expanduser("~"), ".elan")
    d = os.path.join(home, "toolchains", t.replace("/", "--").replace(":", "---"))
    return d if os.access(os.path.join(d, "bin", "lean"), os.X_OK) else None


def drop_elan_bins(path, elan_home):
    """`path` (a list of folders) without `elan_home`/bin and any folder that holds an `elan`: elan's
    proxies, wherever they are (the twin of `ideil_drop_elan_bins` in scripts/env.sh)."""
    own = os.path.join(elan_home, "bin")
    return [p for p in path if p and p != own and not os.access(os.path.join(p, "elan"), os.X_OK)]


# The settings of Lake's artifact cache, which scripts/env.sh drops too (its header says why).
LAKE_CACHE_SETTINGS = ("LAKE_CACHE_DIR", "LAKE_ARTIFACT_CACHE", "LAKE_RESTORE_ARTIFACTS")


def pin_toolchain():
    """On macOS, put the bin of the checkout's toolchain first on PATH (elan's proxies after it) and
    export IDEIL_SUITE_TOOLCHAIN and IDEIL_SUITE_TOOLCHAIN_DIR, as scripts/env.sh does; elan is never
    asked, so neither its default nor a folder's lean-toolchain picks a suite's `lean` or `lake`.
    ELAN_HOME defaults to the real home's .elan (IDEIL_REAL_HOME, else the home). Returns the
    toolchain's folder. When it is not installed it fails closed, as env.sh does: elan's proxies are
    taken off PATH (so nothing is downloaded) and RuntimeError says so. The caller's settings of Lake's
    artifact cache are dropped, as env.sh does."""
    env = os.environ
    for k in LAKE_CACHE_SETTINGS:
        env.pop(k, None)
    if sys.platform != "darwin":
        return env.get("IDEIL_TOOLCHAIN")
    env.setdefault("ELAN_HOME", os.path.join(env.get("IDEIL_REAL_HOME") or os.path.expanduser("~"), ".elan"))
    path = env.get("PATH", "").split(os.pathsep)
    elan_bin = os.path.join(env["ELAN_HOME"], "bin")
    if elan_bin not in path:
        path.insert(0, elan_bin)
    env["IDEIL_SUITE_TOOLCHAIN"] = toolchain_name()
    d = toolchain_dir()
    if d is None:
        env.pop("IDEIL_SUITE_TOOLCHAIN_DIR", None)
        env["PATH"] = os.pathsep.join(drop_elan_bins(path, env["ELAN_HOME"]))
        raise RuntimeError(f"home_isolate: {env['IDEIL_SUITE_TOOLCHAIN']} is not installed in "
                           f"{env['ELAN_HOME']}/toolchains; elan's proxies are off PATH, so nothing is "
                           f"downloaded (install it: elan toolchain install {env['IDEIL_SUITE_TOOLCHAIN']})")
    env["IDEIL_SUITE_TOOLCHAIN_DIR"] = d
    if path[0] != os.path.join(d, "bin"):
        path.insert(0, os.path.join(d, "bin"))
    env["PATH"] = os.pathsep.join(path)
    return d


def trust(home):
    """Unless IDEIL_TRUST names one already (a test of trust itself names an empty file), point it at
    a file in the scratch `home` that trusts the fixture roots: /tmp, $TMPDIR and this checkout, each
    by its real path (the twin of the trust block in home-isolate.sh); returns the file in use."""
    env = os.environ
    if env.get("IDEIL_TRUST"):
        return env["IDEIL_TRUST"]
    roots = ["/tmp", env.get("TMPDIR") or "", CHECKOUT]
    lines = [os.path.realpath(r) for r in roots if r and os.path.isdir(r)]
    path = os.path.join(home, ".ideil-suite-trust")
    with open(path, "w", encoding="utf-8") as f:
        f.write("".join(dict.fromkeys(l + "\n" for l in lines)))
    env["IDEIL_TRUST"] = path
    return path


def start_time(pid):
    """The start time `ps -o lstart=` prints for a running `pid` (a reused pid has another), "" when gone."""
    try:
        out = subprocess.run(["ps", "-o", "lstart=", "-p", str(pid)], capture_output=True, text=True,
                             check=False).stdout
    except OSError:
        return ""
    return out.strip()


def remove_own(home, pid):
    """At exit: remove `home` when this process is the one that made it (a forked child inherits the hook) and
    no other process still names it (`users_of`); else it is left to the sweep."""
    if os.getpid() == pid:
        release(home)


def processes():
    """This user's running processes as (pid, ppid, pgid, command and environment) tuples (`ps -E`: the
    environment a process started with, which macOS shows for processes that are not the system's own); None
    when the list cannot be read."""
    try:
        p = subprocess.Popen(["ps", "-E", "-ww", "-o", "pid=,ppid=,pgid=,command=", "-U", str(os.getuid())],
                             stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, errors="replace")
        out, _ = p.communicate(timeout=30)
    except (OSError, subprocess.SubprocessError):
        return None
    if p.returncode != 0:
        return None
    rows = []
    for line in out.splitlines():
        f = line.split(None, 3)
        if len(f) >= 3 and all(x.isdigit() for x in f[:3]) and int(f[0]) != p.pid:
            rows.append((int(f[0]), int(f[1]), int(f[2]), f[3] if len(f) > 3 else ""))
    return rows


def users_of(homes, roots=(), groups=None, skip=()):
    """For each of `homes`, the pids of this user's running processes that may still use it: those whose
    environment names it as HOME or CFFIXED_USER_HOME, the descendants of `roots` (the processes a holder started,
    while it still runs), and the members of its recorded process group (`groups`: home -> pgid). This process
    and `skip` are left out. None when the process list cannot be read (then every home counts as in use)."""
    rows = processes()
    if rows is None:
        return None
    mine = {os.getpid()} | set(skip)
    kids, below = {}, set()
    for pid, ppid, _, _ in rows:
        kids.setdefault(ppid, []).append(pid)
    todo = list(roots)
    while todo:
        for k in kids.get(todo.pop(), []):
            if k not in below:
                below.add(k)
                todo.append(k)
    users = {h: [] for h in homes}
    for pid, _, pgid, rest in rows:
        if pid in mine:
            continue
        for h in homes:
            if (pid in below or (groups or {}).get(h) == pgid
                    or re.search(r"(?:^|\s)(?:HOME|CFFIXED_USER_HOME)=%s(?=\s|$)" % re.escape(h), rest)):
                users[h].append(pid)
    return users


def group_of(home):
    """The process group recorded in `home` (`.ideil-home-group`: the holder's group when it led one), or None."""
    try:
        with open(os.path.join(home, GROUP), encoding="utf-8") as f:
            g = f.read().strip()
        return int(g) if g.isdigit() and int(g) > 1 else None
    except OSError:
        return None


def release(home, holder=None):
    """Remove `home` unless a running process may still use it (`users_of`: its environment names the home, or it
    descends from `holder`, the exiting process, by default this one); returns True when it was removed."""
    holder = os.getpid() if holder is None else holder
    users = users_of([home], roots=[holder], skip=[holder])
    if users is None or users[home]:
        return False
    shutil.rmtree(home, ignore_errors=True)
    return True


def holder_alive(path):
    """True when the holder record at `path` names a pid that runs with the recorded start time; False when the
    pid is gone or reused; None when there is no readable record, or the record is empty or names no start time
    (a home whose holder cannot be told is never swept)."""
    try:
        with open(path, encoding="utf-8") as f:
            pid, _, started = f.read().strip().partition(" ")
        pid = int(pid)
    except (OSError, ValueError):
        return None
    if pid <= 0 or not started.strip():
        return None
    now = start_time(pid)
    return bool(now) and now == started.strip()


def home_root():
    """The folder scratch homes are made in and swept from: IDEIL_HOME_ROOT when set (made absolute), else /tmp."""
    return os.path.abspath(os.environ.get("IDEIL_HOME_ROOT") or "/tmp")


def sweep(root=None, dry_run=False, out=sys.stdout):
    """Remove this user's `ideil-home.*` folders under `root` (default `home_root()`) whose holder is gone; keep the
    others (a live holder, or no record). Returns (removed, kept_unknown)."""
    root = root or home_root()
    removed, unknown = [], []
    uid = os.getuid()
    try:
        names = sorted(os.listdir(root))
    except OSError:
        return removed, unknown
    users, asked = None, False
    for n in names:
        d = os.path.join(root, n)
        if not n.startswith("ideil-home.") or os.path.islink(d) or not os.path.isdir(d):
            continue
        try:
            if os.stat(d).st_uid != uid:
                continue
        except OSError:
            continue
        alive = holder_alive(os.path.join(d, HOLDER))
        if alive is None:
            unknown.append(d)
            out.write("home-isolate sweep: kept %s (its holder cannot be told: no record, or an empty or unreadable one)\n" % d)
        elif not alive:
            if not asked:
                hs = [os.path.join(root, m) for m in names if m.startswith("ideil-home.")]
                users, asked = users_of(hs, groups={h: group_of(h) for h in hs}), True
            if users is None or users.get(d):
                why = "pids %s" % " ".join(map(str, users[d])) if users else "the process list cannot be read"
                out.write("home-isolate sweep: kept %s (its holder is gone, but a running process may still use "
                          "it: %s)\n" % (d, why))
                continue
            removed.append(d)
            out.write("home-isolate sweep: %s %s (its holder is gone)\n" % ("would remove" if dry_run else "removed", d))
            if not dry_run:
                shutil.rmtree(d, ignore_errors=True)
    return removed, unknown


def selftest():
    """The sweep on a private root and the sourced script's removal at exit and refusal; 0 when all hold."""
    bad = []
    root = tempfile.mkdtemp(prefix="ideil-sweep-selftest.")
    try:
        def home(name, record):
            """A planted home `name` under the private root, with the holder `record` (None: no record)."""
            d = os.path.join(root, name)
            os.mkdir(d)
            if record is not None:
                with open(os.path.join(d, HOLDER), "w", encoding="utf-8") as f:
                    f.write(record)
            return d
        me = os.getpid()
        gone = subprocess.Popen(["true"])
        gone.wait()
        live = home("ideil-home.live", "%d %s\n" % (me, start_time(me)))
        dead = home("ideil-home.dead", "%d Thu Jan  1 00:00:00 1970\n" % gone.pid)
        reused = home("ideil-home.reused", "%d Thu Jan  1 00:00:00 1970\n" % me)
        norec = home("ideil-home.norecord", None)
        other = home("other.dead", "%d x\n" % gone.pid)
        # records that cannot tell the holder: no start time (a live pid), garbage, empty: never swept
        nostart = home("ideil-home.nostart", "%d \n" % me)
        garbage = home("ideil-home.garbage", "abc\n")
        empty = home("ideil-home.empty", "")
        # the holder gone, but a process it started still runs with that home
        used = home("ideil-home.used", "%d Thu Jan  1 00:00:00 1970\n" % gone.pid)
        child = subprocess.Popen(["sleep", "30"], env=dict(os.environ, HOME=used), start_new_session=True)
        with open(os.path.join(used, GROUP), "w", encoding="utf-8") as f:
            f.write("%d\n" % child.pid)  # the group a gone holder led, its child still in it
        try:
            removed, unknown = sweep(root, out=open(os.devnull, "w"))
        finally:
            child.kill()
            child.wait()
        for d, want in ((live, True), (dead, False), (reused, False), (norec, True), (other, True), (nostart, True),
                        (garbage, True), (empty, True), (used, True)):
            if os.path.isdir(d) != want:
                bad.append("%s %s, want %s" % (os.path.basename(d), "kept" if os.path.isdir(d) else "removed",
                                                "kept" if want else "removed"))
        if sorted(unknown) != sorted([norec, nostart, garbage, empty]):
            bad.append("the homes whose holder cannot be told are not named: %r" % unknown)
        sweep(root, out=open(os.devnull, "w"))
        if os.path.isdir(used):
            bad.append("a home whose holder and users are gone is kept")
        here = os.path.dirname(os.path.abspath(__file__))
        script = os.path.join(here, "home-isolate.sh")
        for sh in (["bash"], ["zsh", "-f"]):
            if not shutil.which(sh[0]):
                continue
            env = {k: v for k, v in os.environ.items() if k not in ("IDEIL_REAL_HOME", "CFFIXED_USER_HOME", "IDEIL_TRUST")}
            env["HOME"] = os.environ.get("IDEIL_REAL_HOME") or os.environ.get("HOME", "")
            p = subprocess.run(sh + ["-c", 'source "$1" && cat "$HOME/%s" && printf "%%s\\n" "$HOME"' % HOLDER,
                                     "x", script], capture_output=True, text=True, env=env, check=False)
            lines = p.stdout.strip().splitlines()
            made = lines[-1] if lines else ""
            if p.returncode != 0 or not made.startswith("/tmp/ideil-home."):
                bad.append("%s: sourcing failed: %r %r" % (sh[0], p.stdout, p.stderr))
            elif os.path.exists(made):
                bad.append("%s: the home %s is left after the shell exited" % (sh[0], made))
                shutil.rmtree(made, ignore_errors=True)
            elif len(lines) < 2 or not lines[0].split(" ", 1)[0].isdigit():
                bad.append("%s: no holder record: %r" % (sh[0], p.stdout))
        # a process the sourcing shell started outlives it: the home stays (for the sweep) until it ends
        if shutil.which("bash"):
            env = {k: v for k, v in os.environ.items() if k not in ("IDEIL_REAL_HOME", "CFFIXED_USER_HOME", "IDEIL_TRUST")}
            env["HOME"] = os.environ.get("IDEIL_REAL_HOME") or os.environ.get("HOME", "")
            p = subprocess.run(["bash", "-c", 'source "$1" && { sleep 30 >/dev/null 2>&1 & echo "$!"; } && '
                                'printf "%s\\n" "$HOME"', "x", script], capture_output=True, text=True, env=env,
                               check=False)
            lines = p.stdout.split()
            if len(lines) == 2 and lines[0].isdigit() and lines[1].startswith("/tmp/ideil-home."):
                kid, made = int(lines[0]), lines[1]
                if not os.path.isdir(made):
                    bad.append("bash: the home was removed while a process the shell started still runs")
                try:
                    os.kill(kid, 9)
                except OSError:
                    pass
                for _ in range(50):  # until the killed child is gone from the process list
                    if subprocess.run(["kill", "-0", str(kid)], stderr=subprocess.DEVNULL, check=False).returncode:
                        break
                    time.sleep(0.1)
                subprocess.run([sys.executable, "-I", os.path.abspath(__file__), "release", made, str(gone.pid)],
                               check=False)
                if os.path.isdir(made):
                    bad.append("bash: release kept a home that nothing uses")
                    shutil.rmtree(made, ignore_errors=True)
            else:
                bad.append("bash: sourcing with a background child failed: %r %r" % (p.stdout, p.stderr))
        # a planted start-up file in a fake real home's ZDOTDIR is not read by a shell a suite starts, through the
        # sourced script and through isolate()
        realhome = os.path.join(root, "realhome")
        os.mkdir(realhome)
        mark = os.path.join(root, "rc-was-read")
        for rc in (".zshenv", ".zprofile", ".zshrc", ".bashrc", ".profile"):
            with open(os.path.join(realhome, rc), "w", encoding="utf-8") as f:
                f.write("echo %s >> %s\n" % (rc, mark))
        base = {k: v for k, v in os.environ.items() if k not in ("IDEIL_REAL_HOME", "CFFIXED_USER_HOME", "IDEIL_TRUST")}
        elan = os.environ.get("ELAN_HOME") or os.path.join(os.environ.get("IDEIL_REAL_HOME") or
                                                           os.path.expanduser("~"), ".elan")
        base.update(HOME=realhome, ZDOTDIR=realhome, ELAN_HOME=elan, XDG_CONFIG_HOME=os.path.join(realhome, ".config"),
                    PROMPT_COMMAND="echo prompt >> %s" % mark)
        # a setting that names a path there among other words (a runner's GUI_DRIVE_ENV) is no path: it stays
        base["SUITE_SETTING"] = "X=1 PATH=%s/bin" % realhome
        # a path with a blank in the real home is a path, and an IDEIL_* setting naming the real home goes
        base["SPACED_FOLDER"] = os.path.join(realhome, "My Folder")
        base["IDEIL_HOME"] = os.path.join(realhome, ".config", "ideil")
        # Lake's cache in a folder outside the real home, which only its own rule takes away
        base.update(LAKE_CACHE_DIR=os.path.join(root, "lake"), LAKE_ARTIFACT_CACHE="true", LAKE_RESTORE_ARTIFACTS="true")
        planted = {"BASH_ENV": os.path.join(realhome, ".bashrc"), "ENV": os.path.join(realhome, ".profile")}
        if shutil.which("zsh"):
            # (BASH_ENV and ENV are set inside the shell that sources the script, so that only the shells it
            # starts could read them)
            p = subprocess.run(["bash", "-c", 'export BASH_ENV="$2" ENV="$3"; source "$1" >/dev/null 2>&1 && '
                                'zsh -i -c true && bash -c true && env', "x", script, planted["BASH_ENV"],
                                planted["ENV"]], capture_output=True, text=True, env=base, check=False)
            if os.path.exists(mark):
                with open(mark, encoding="utf-8") as f:
                    bad.append("a test shell read the real home's start-up files: %r" % f.read())
                os.remove(mark)
            left = [ln.split("=", 1)[0] for ln in p.stdout.splitlines() if "=" in ln and
                    names_home(ln.split("=", 1)[1], realhome) and ln.split("=", 1)[0] not in KEEP and
                    not ln.startswith("IDEIL_REAL_HOME=")]
            if p.returncode != 0 or left:
                bad.append("the sourced script left variables naming the real home: %r %r" % (left, p.stderr[-300:]))
            if any(ln.split("=", 1)[0] in LAKE_CACHE_SETTINGS for ln in p.stdout.splitlines()):
                bad.append("the sourced script left a setting of Lake's artifact cache")
            if "SUITE_SETTING=X=1" not in p.stdout:
                bad.append("the sourced script dropped a setting that names a path in the real home")
            code = ("import sys, subprocess, os; sys.path.insert(0, %r); import home_isolate as h; h.isolate(); "
                    "subprocess.run(['zsh', '-i', '-c', 'true']); subprocess.run(['bash', '-c', 'true']); "
                    "print(sorted(k for k, v in os.environ.items() if h.names_home(v, %r) or "
                    "k in h.LAKE_CACHE_SETTINGS))" % (here, realhome))
            q = subprocess.run([sys.executable, "-I", "-c", code], capture_output=True, text=True,
                               env=dict(base, **planted), check=False)
            if os.path.exists(mark):
                with open(mark, encoding="utf-8") as f:
                    bad.append("a shell started after isolate() read the real home's start-up files: %r" % f.read())
                os.remove(mark)
            left = q.stdout.strip()
            if q.returncode != 0 or any(k in left for k in ("ZDOTDIR", "XDG_CONFIG_HOME", "BASH_ENV", "'ENV'",
                                                            "SPACED_FOLDER", "IDEIL_HOME", "LAKE_")):
                bad.append("isolate() left a variable naming the real home, or a setting of Lake's cache: %r %r" % (left, q.stderr[-300:]))
        # a copy of the script whose folder lacks env.sh: refused before HOME changes
        lone = os.path.join(root, "lone")
        os.mkdir(lone)
        shutil.copy(script, os.path.join(lone, "home-isolate.sh"))
        p = subprocess.run(["bash", "-c", 'h="$HOME"; source "$1"; r=$?; [ "$HOME" = "$h" ] && echo same; exit $r',
                            "x", os.path.join(lone, "home-isolate.sh")], capture_output=True, text=True, check=False)
        if p.returncode != 1 or "same" not in p.stdout or "nothing was changed" not in p.stderr:
            bad.append("a shell that cannot find the folder is not refused cleanly: %d %r %r"
                       % (p.returncode, p.stdout, p.stderr))
    finally:
        shutil.rmtree(root, ignore_errors=True)
    for b in bad:
        print("home-isolate selftest: FAIL %s" % b)
    print("home-isolate selftest: %s" % ("PASS" if not bad else "FAIL"))
    return 0 if not bad else 1


def missing_packages(root):
    """The packages of `root`'s lake-manifest.json that are not on disk: each git package's folder
    under the manifest's packagesDir (`.lake/packages/<name>`, the name without its `«»`), each path
    package's `dir`. Lake clones a missing git package before it builds anything."""
    try:
        with open(os.path.join(root, "lake-manifest.json"), encoding="utf-8") as f:
            m = json.load(f)
    except (OSError, ValueError):
        return []
    pdir = m.get("packagesDir") or ".lake/packages"
    out = []
    for p in m.get("packages", []):
        name = str(p.get("name", "")).strip("«»")
        d = p.get("dir") if p.get("type") == "path" else os.path.join(pdir, name)
        if d and not os.path.isdir(os.path.join(root, d)):
            out.append(name)
    return out


def engine_lib_why(root=CHECKOUT, lake=None):
    """None when the engine library of the checkout `root` (.lake/build/lib/libideil_engine.dylib)
    needs no rebuild, else why. No test executable depends on the library (a bare `lake build` builds
    it), so a hand run in a checkout whose `.lake` was copied from another, or after a change of the
    engine, could start workers on a library built from other sources. Lake's own trace decides
    (`lake build --no-build ideil-engine-lib`, by content: a file only touched is not a change; exit
    3 is "needs a rebuild"), run with `lake` (default: the toolchain's own by its path, never elan's
    proxy). Lake is not run when a package of the manifest is not on disk (it would clone it), and
    runs with GIT_ALLOW_PROTOCOL=file, so git fetches nothing from the network."""
    if lake is None:
        tc = toolchain_dir()
        if tc is None:
            return "the toolchain of lean-toolchain is not installed"
        lake = os.path.join(tc, "bin", "lake")
    missing = missing_packages(root)
    if missing:
        return (f"the engine library was not checked: the checkout has no folder for the package "
                f"{missing[0]} of lake-manifest.json, and Lake would clone it")
    env = dict(os.environ, GIT_ALLOW_PROTOCOL="file")
    r = subprocess.run([lake, "build", "--no-build", "ideil-engine-lib"], cwd=root, env=env,
                       capture_output=True, text=True)
    if r.returncode == 0:
        return None
    if r.returncode == 3:
        return ("the engine library (.lake/build/lib/libideil_engine.dylib) is older than its "
                "sources: run `lake build ideil-engine-lib` (or a bare `lake build`) first")
    lines = [l for l in (r.stdout + r.stderr).splitlines() if l.strip()]
    return (f"the engine library was not checked: `lake build --no-build ideil-engine-lib` failed "
            f"with exit code {r.returncode}, not the exit code 3 of a needed rebuild "
            f"({lines[-1] if lines else 'no output'})")



def main(argv):
    """The commands `alive`, `release`, `sweep`, `selftest` and `engine-lib`; returns the exit status."""
    if argv[:1] == ["alive"] and len(argv) == 2:
        return 0 if holder_alive(argv[1]) else 1
    if argv[:1] == ["sweep"]:
        root, dry, rest = home_root(), False, argv[1:]
        while rest:
            if rest[0] == "--root" and len(rest) > 1:
                root, rest = rest[1], rest[2:]
            elif rest[0] == "--dry-run":
                dry, rest = True, rest[1:]
            else:
                print("home_isolate: unknown argument %s" % rest[0], file=sys.stderr)
                return 2
        sweep(root, dry)
        return 0
    if argv[:1] == ["release"] and len(argv) == 3 and argv[2].isdigit():
        release(argv[1], int(argv[2]))
        return 0
    if argv == ["selftest"]:
        return selftest()
    if argv == ["engine-lib"]:
        why = engine_lib_why()
        if why:
            print(why)
        return 1 if why else 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
