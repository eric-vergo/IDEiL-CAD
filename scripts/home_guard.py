# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Home guard: fail when a test run changed the files of this app or of IDEiL in the real home
directory.

  python3 -I scripts/home_guard.py snapshot <file>   record the watched locations
  python3 -I scripts/home_guard.py compare <file>    exit 1 and name every path that changed
  python3 -I scripts/home_guard.py selftest          a planted write in a fake home must fail

The watched locations (docs/design/testing.md) are, under the real
home (IDEIL_GUARD_HOME, else IDEIL_REAL_HOME, which scripts/home-isolate.sh sets, else HOME): the
settings folders of both apps, ~/.config/ideil-cad (this app's, Ideil/Core/AppIdentity.lean) and
~/.config/ideil (the installed IDEiL's), and every entry whose name contains "ideil" (any case; so
both apps' cache folders and bundle identifiers) in ~/Library/Caches,
Application Support, Preferences, WebKit, HTTPStorages, Cookies, Containers and
Saved Application State. For each file: its path, size, modification time and SHA-256; for each
directory and symlink its path and kind. The guard only reads: it never creates, changes or
removes anything there, and it prints paths, never contents.
Exit status: 0 (no change, or the snapshot was written), 1 (a change: the paths are printed),
2 (bad usage or an unreadable snapshot).
Python, not Lean: it runs around the test suites before anything is built and must work when the
Lean build is broken.
"""

import hashlib
import importlib.util
import json
import os
import sys
import tempfile

# The settings folders watched under ~/.config: this app's and the installed IDEiL's (`config_dirs`,
# set by `main`).
CONFIG_DIRS = []
# Library folders whose IDEiL-named entries are watched (searched one level deep).
LIBRARY_DIRS = ["Caches", "Application Support", "Preferences", "WebKit", "HTTPStorages",
                "Cookies", "Containers", "Saved Application State"]


def config_dirs():
    """The settings folders to watch under ~/.config: this app's, the `folder` of
    Ideil/Core/AppIdentity.lean, and the installed IDEiL's, both as scripts/app_identity.py reads
    them. Raises when the module cannot be read."""
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "app_identity.py")
    spec = importlib.util.spec_from_file_location("app_identity", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return [mod.read_module(mod.ROOT)["folder"], mod.OTHER["folder"]]


def guard_home():
    """The home directory the guard watches (see the module doc)."""
    return (os.environ.get("IDEIL_GUARD_HOME") or os.environ.get("IDEIL_REAL_HOME")
            or os.path.expanduser("~"))


def roots(home):
    """The watched top-level paths under `home` that exist now."""
    out = []
    for name in CONFIG_DIRS:
        cfg = os.path.join(home, ".config", name)
        if os.path.lexists(cfg):
            out.append(cfg)
    for sub in LIBRARY_DIRS:
        d = os.path.join(home, "Library", sub)
        try:
            names = sorted(os.listdir(d))
        except OSError:
            continue
        out.extend(os.path.join(d, n) for n in names if "ideil" in n.lower())
    return out


def digest(path):
    """The SHA-256 of a file's bytes ("?" when it cannot be read)."""
    h = hashlib.sha256()
    try:
        with open(path, "rb") as f:
            for block in iter(lambda: f.read(1 << 20), b""):
                h.update(block)
    except OSError:
        return "?"
    return h.hexdigest()


def entry(path):
    """One record: kind, size, mtime (ns) and digest of a file; kind of a directory or link."""
    try:
        st = os.lstat(path)
    except OSError:
        return None
    if os.path.islink(path):
        return {"kind": "link", "to": os.readlink(path)}
    if os.path.isdir(path):
        return {"kind": "dir"}
    return {"kind": "file", "size": st.st_size, "mtime": st.st_mtime_ns, "sha256": digest(path)}


def scan(home):
    """Every watched path under `home` (recursively, symlinks not followed) and its record."""
    found = {}
    for r in roots(home):
        found[r] = entry(r)
        if os.path.isdir(r) and not os.path.islink(r):
            for d, dirs, files in os.walk(r, followlinks=False):
                for n in dirs + files:
                    p = os.path.join(d, n)
                    found[p] = entry(p)
    return {p: e for p, e in found.items() if e is not None}


def diff(before, after):
    """The changes between two scans, one line each: `added`, `removed` or `changed` and a path."""
    lines = []
    for p in sorted(set(before) | set(after)):
        a, b = before.get(p), after.get(p)
        if a is None:
            lines.append("added   " + p)
        elif b is None:
            lines.append("removed " + p)
        elif a != b:
            what = ", ".join(k for k in sorted(set(a) | set(b)) if a.get(k) != b.get(k))
            lines.append("changed %s (%s)" % (p, what))
    return lines


def snapshot(out):
    """Write the scan of the watched home to `out`."""
    home = guard_home()
    data = {"home": home, "entries": scan(home)}
    with open(out, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=0, sort_keys=True)
    print("home-guard: snapshot of %d paths under %s" % (len(data["entries"]), home))
    return 0


def compare(path):
    """Compare the watched home with the snapshot in `path`; 1 on any change."""
    try:
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
    except (OSError, ValueError) as e:
        print("home-guard: FAIL (no snapshot %s: %s)" % (path, e))
        return 2
    home = data["home"]
    lines = diff(data["entries"], scan(home))
    if lines:
        for l in lines:
            print("  " + l)
        print("home-guard: FAIL (%d change%s under %s: %s)" % (
            len(lines), "" if len(lines) == 1 else "s", home, lines[0].split(None, 1)[1]))
        return 1
    print("home-guard: PASS (no change to %d paths: %s and ~/Library/*/*ideil* under %s)" % (
        len(data["entries"]), ", ".join("~/.config/" + d for d in CONFIG_DIRS), home))
    return 0


def selftest():
    """A fake home: no change passes; a planted write (in either app's settings folder, and as a
    new cache folder of this app), a removal and an edit each fail by name."""
    with tempfile.TemporaryDirectory(prefix="ideil-guard-selftest.") as fake:
        own, other = CONFIG_DIRS
        os.makedirs(os.path.join(fake, ".config", other))
        os.makedirs(os.path.join(fake, ".config", own))
        os.makedirs(os.path.join(fake, "Library", "Caches"))
        os.makedirs(os.path.join(fake, "Library", "Preferences"))
        with open(os.path.join(fake, ".config", other, "config"), "w") as f:
            f.write("a\n")
        with open(os.path.join(fake, "Library", "Preferences", "x.ideil.plist"), "w") as f:
            f.write("p")
        snap = os.path.join(fake, "snap.json")
        os.environ["IDEIL_GUARD_HOME"] = fake
        ok = True
        snapshot(snap)
        ok &= compare(snap) == 0
        planted = os.path.join(fake, ".config", other, "theme.conf")
        with open(planted, "w") as f:
            f.write("planted")
        ok &= compare(snap) == 1
        os.remove(planted)
        ok &= compare(snap) == 0
        planted = os.path.join(fake, ".config", own, "trust")
        with open(planted, "w") as f:
            f.write("planted")
        ok &= compare(snap) == 1
        os.remove(planted)
        ok &= compare(snap) == 0
        planted = os.path.join(fake, "Library", "Caches", own)
        os.makedirs(os.path.join(planted, "host"))
        ok &= compare(snap) == 1
        os.rmdir(os.path.join(planted, "host"))
        os.rmdir(planted)
        ok &= compare(snap) == 0
        with open(os.path.join(fake, "Library", "Preferences", "x.ideil.plist"), "w") as f:
            f.write("q")
        ok &= compare(snap) == 1
        print("home-guard selftest: %s" % ("PASS" if ok else "FAIL"))
        return 0 if ok else 1


def main(argv):
    """Dispatch on the subcommand, once the watched settings folders are known."""
    global CONFIG_DIRS
    try:
        CONFIG_DIRS = config_dirs()
    except Exception as e:  # noqa: BLE001 (a guard that cannot tell what to watch refuses to run)
        print("home-guard: the app's identity cannot be read (scripts/app_identity.py): %s" % e,
              file=sys.stderr)
        return 2
    if len(argv) == 3 and argv[1] == "snapshot":
        return snapshot(argv[2])
    if len(argv) == 3 and argv[1] == "compare":
        return compare(argv[2])
    if len(argv) == 2 and argv[1] == "selftest":
        return selftest()
    print("usage: home_guard.py snapshot <file> | compare <file> | selftest", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
