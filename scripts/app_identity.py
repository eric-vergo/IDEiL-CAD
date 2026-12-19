# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""The app's identity on the side of the scripts: the names under which the app meets macOS and
the home folder, read from their one home, the Lean module Ideil/Core/AppIdentity.lean.

  python3 -I scripts/app_identity.py get name|bundle|id|executable|folder|about
                                                print one value (bundle: the bundle's folder name)
  python3 -I scripts/app_identity.py check-source
                                                the bundle's description (mac/Info.plist) and the
                                                release's fixed key set (scripts/release-data.py,
                                                INFO_PLIST) hold the module's name, identifier and
                                                executable, mac/Credits.html holds its About line,
                                                and the code names none of the other app's folders,
                                                bundle or identifier (OLD_NAMES, below)
  python3 -I scripts/app_identity.py check-bundle APP
                                                a built bundle has the app's identity: its folder
                                                name, the four keys of its Info.plist, its
                                                executable, the About line in its Credits.html, and
                                                no value of the Info.plist is the other app's
                                                identifier
  python3 -I scripts/app_identity.py selftest   planted faults in fake checkouts and bundles fail

IDEiL, the app this one is built from, is the other app: its identifier, its bundle and its folder
name (`OTHER`) are those this app must never take. `check-source` also scans the tracked code
folders (`SCAN_DIRS`) for the other app's settings folder, cache folder and identifier, and the
Lean code of the app (`LEAN_DIRS`) for a string literal that names its bundle or its folder, so
that a change merged from IDEiL cannot bring them back unseen; the files that name them on purpose
are listed with their reasons (`OLD_NAMES_ALLOWED`). The module is read by exact patterns
(`def <name> : String := "<text>"`); a module that does not have that form is refused.
Exit status: 0 (the value printed, or the check passed), 1 (a check failed: each problem is
printed), 2 (bad usage, or the module cannot be read).
Python, not Lean: the bundle scripts and the gate call it before anything is built, and it reads
property lists (plistlib).
"""

import importlib.util
import os
import plistlib
import re
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MODULE = os.path.join("Ideil", "Core", "AppIdentity.lean")
KEYS = ("name", "bundleId", "executable", "folder", "about")
# The other app: the installed IDEiL, whose names this app must never take.
OTHER = {"bundleId": "io.github.eric-vergo.ideil", "bundle": "IDEiL.app", "folder": "ideil"}
# The folders check-source scans for the other app's names, the suffixes of the files it reads,
# and the largest file it reads.
SCAN_DIRS = ("Ideil", "IdeilGui", "c", "LeanTests", "scripts", "tests")
SCAN_SUFFIXES = (".lean", ".c", ".m", ".h", ".py", ".sh", ".mjs", ".js", ".txt", ".md", ".json")
SCAN_MAX = 1 << 20
# The other app's settings folder, cache folder and identifier, in any file of SCAN_DIRS.
OLD_NAMES = [re.compile(r"\.config/ideil(?![-\w])"), re.compile(r"(?:Caches|\.cache)/ideil(?![-\w])"),
             re.compile(r"io\.github\.eric-vergo\.ideil(?![-\w])")]
# The Lean code of the app, and the string literals there that name the other app's bundle or a
# folder of its own (a path component "ideil" or "ideil-recover").
LEAN_DIRS = ("Ideil", "IdeilGui")
OLD_LEAN = [re.compile(r'"[^"\n]*IDEiL\.app[^"\n]*"'), re.compile(r'/ "ideil(?:-recover)?"')]
# The files that name the other app's folders on purpose, each with its reason.
OLD_NAMES_ALLOWED = {
    "scripts/app_identity.py": "the other app's names, which these checks refuse",
    "scripts/home_guard.py": "the home guard watches the other app's folders too",
    "scripts/home_isolate.py": "the isolation keeps tests out of both apps' folders",
    "scripts/home-isolate.sh": "the isolation keeps tests out of both apps' folders",
    "scripts/home-leak-check.sh": "an example of a leak into a settings folder",
    "scripts/accept.sh": "the acceptance checks that both apps' folders are unchanged",
    "scripts/docs-shots.sh": "a Library folder inside the run's scratch home",
    "tests/gui/docs_library.txt": "a Library folder inside the run's scratch home",
    "tests/pty/test_app_identity.py": "the test that no file lands under the other app's names",
    "LeanTests/AppIdentity.lean": "the unit that no folder of the app is the other app's",
    "LeanTests/DialogLayout.lean": "sample paths whose length the layout checks measure",
}


class Bad(Exception):
    """A module, a property list or a bundle that cannot be read."""


def read_module(root):
    """The identity of the Lean module under `root`: the five literals and `bundle`."""
    path = os.path.join(root, MODULE)
    try:
        with open(path, encoding="utf-8") as f:
            text = f.read(1 << 16)
    except OSError as e:
        raise Bad("%s: %s" % (MODULE, e)) from None
    out = {}
    for key in KEYS:
        found = re.findall(r'^def %s : String := "([^"\\]+)"$' % key, text, re.M)
        if len(found) != 1:
            raise Bad("%s: no single literal `def %s : String := \"…\"`" % (MODULE, key))
        out[key] = found[0]
    if len(re.findall(r'^def bundle : String := name \+\+ "\.app"$', text, re.M)) != 1:
        raise Bad("%s: `bundle` is not `name ++ \".app\"`" % MODULE)
    out["bundle"] = out["name"] + ".app"
    return out


def load_plist(path):
    """The dictionary of the property list at `path`."""
    try:
        with open(path, "rb") as f:
            d = plistlib.load(f)
    except Exception as e:  # noqa: BLE001 (any parse failure refuses the file)
        raise Bad("%s: not a property list: %s" % (path, e)) from None
    if not isinstance(d, dict):
        raise Bad("%s: not a dictionary" % path)
    return d


def release_plist(root):
    """The release's fixed key set, `INFO_PLIST` of scripts/release-data.py under `root`."""
    path = os.path.join(root, "scripts", "release-data.py")
    spec = importlib.util.spec_from_file_location("release_data", path)
    mod = importlib.util.module_from_spec(spec)
    try:
        spec.loader.exec_module(mod)
    except Exception as e:  # noqa: BLE001 (a script that cannot be loaded is a finding)
        raise Bad("scripts/release-data.py cannot be loaded: %s" % e) from None
    return mod.INFO_PLIST


def plist_problems(d, ident, where):
    """What in the bundle description `d` (named `where`) is not the identity `ident`."""
    want = {"CFBundleName": ident["name"], "CFBundleDisplayName": ident["name"],
            "CFBundleIdentifier": ident["bundleId"], "CFBundleExecutable": ident["executable"]}
    out = ["%s: %s is %r, not %r" % (where, k, d.get(k), v) for k, v in want.items() if d.get(k) != v]
    if OTHER["bundleId"] in strings(d):
        out.append("%s: a value is the other app's identifier %s" % (where, OTHER["bundleId"]))
    return out


def strings(v):
    """Every string inside the property-list value `v`, keys included."""
    if isinstance(v, str):
        return [v]
    if isinstance(v, dict):
        return [s for k, x in v.items() for s in strings(k) + strings(x)]
    if isinstance(v, list):
        return [s for x in v for s in strings(x)]
    return []


def source_problems(root):
    """`check-source`: the module against itself (never the other app's names), mac/Info.plist,
    the release's INFO_PLIST, the About line of mac/Credits.html, and the other app's names in the
    code (`old_name_problems`)."""
    ident = read_module(root)
    out = ["%s: %s is the other app's %r" % (MODULE, k, ident[k]) for k in OTHER if ident[k] == OTHER[k]]
    out += plist_problems(load_plist(os.path.join(root, "mac", "Info.plist")), ident, "mac/Info.plist")
    out += plist_problems(release_plist(root), ident, "scripts/release-data.py INFO_PLIST")
    try:
        with open(os.path.join(root, "mac", "Credits.html"), encoding="utf-8") as f:
            credits = f.read(1 << 20)
    except OSError as e:
        raise Bad("mac/Credits.html: %s" % e) from None
    if ident["about"] not in credits:
        out.append("mac/Credits.html (the About panel) does not say %r" % ident["about"])
    return out + old_name_problems(root)


def scanned_files(root, dirs):
    """The files under the folders `dirs` of `root` that the scan reads, as paths relative to
    `root` with `/`: no hidden folder, no folder behind a symbolic link, no symbolic link, only
    `SCAN_SUFFIXES`."""
    out = []
    for top in dirs:
        for d, ds, fs in os.walk(os.path.join(root, top)):
            ds[:] = sorted(n for n in ds if not n.startswith(".") and n != "node_modules")
            for n in sorted(fs):
                p = os.path.join(d, n)
                if n.endswith(SCAN_SUFFIXES) and not os.path.islink(p):
                    out.append(os.path.relpath(p, root).replace(os.sep, "/"))
    return out


def old_name_problems(root):
    """Each line of the scanned code that names the other app's settings folder, cache folder or
    identifier (`OLD_NAMES`), or, in the app's Lean code, holds a string literal with its bundle or
    folder (`OLD_LEAN`); the files of `OLD_NAMES_ALLOWED` are skipped."""
    out = []
    lean = set(scanned_files(root, LEAN_DIRS))
    for rel in scanned_files(root, SCAN_DIRS):
        if rel in OLD_NAMES_ALLOWED:
            continue
        try:
            with open(os.path.join(root, rel), encoding="utf-8", errors="replace") as f:
                text = f.read(SCAN_MAX)
        except OSError as e:
            out.append("%s: cannot be read: %s" % (rel, e))
            continue
        pats = OLD_NAMES + (OLD_LEAN if rel in lean and rel.endswith(".lean") else [])
        for i, line in enumerate(text.split("\n"), 1):
            if any(p.search(line) for p in pats):
                out.append("%s:%d: names the other app's folder, bundle or identifier: %s"
                           % (rel, i, line.strip()[:120]))
    return out


def bundle_problems(app, ident):
    """`check-bundle`: what is not the identity `ident` in the built bundle `app`."""
    app = app.rstrip("/")
    out = []
    if os.path.basename(app) != ident["bundle"]:
        out.append("%s: the bundle is not named %s" % (app, ident["bundle"]))
    contents = os.path.join(app, "Contents")
    try:
        out += plist_problems(load_plist(os.path.join(contents, "Info.plist")), ident, "Info.plist")
    except Bad as e:
        out.append(str(e))
    exe = os.path.join(contents, "MacOS", ident["executable"])
    if not (os.path.isfile(exe) and os.access(exe, os.X_OK)):
        out.append("%s: no executable Contents/MacOS/%s" % (app, ident["executable"]))
    try:
        with open(os.path.join(contents, "Resources", "Credits.html"), encoding="utf-8") as f:
            credits = f.read(1 << 20)
    except OSError:
        credits = ""
    if ident["about"] not in credits:
        out.append("%s: Credits.html (the About panel) does not say %r" % (app, ident["about"]))
    return out


def report(problems, what):
    """Print `problems` and one PASS or FAIL line about `what`; the exit status."""
    for p in problems:
        print("  " + p)
    print("app-identity: %s (%s)" % ("FAIL" if problems else "PASS", what))
    return 1 if problems else 0


def fake_root(t, ident, plist=None, release=None, about=True):
    """A fake checkout under `t`: the module, mac/Info.plist, mac/Credits.html (with the About line
    unless `about` is false) and a release-data.py with INFO_PLIST."""
    os.makedirs(os.path.join(t, "Ideil", "Core"))
    os.makedirs(os.path.join(t, "mac"))
    os.makedirs(os.path.join(t, "scripts"))
    with open(os.path.join(t, MODULE), "w", encoding="utf-8") as f:
        for k in KEYS:
            f.write('def %s : String := "%s"\n' % (k, ident[k]))
            if k == "name":
                f.write('def bundle : String := name ++ ".app"\n')
    good = {"CFBundleName": ident["name"], "CFBundleDisplayName": ident["name"],
            "CFBundleIdentifier": ident["bundleId"], "CFBundleExecutable": ident["executable"]}
    with open(os.path.join(t, "mac", "Info.plist"), "wb") as f:
        plistlib.dump(plist or good, f)
    with open(os.path.join(t, "scripts", "release-data.py"), "w", encoding="utf-8") as f:
        f.write("INFO_PLIST = %r\n" % (release or good))
    with open(os.path.join(t, "mac", "Credits.html"), "w", encoding="utf-8") as f:
        f.write("<p>%s.</p>\n" % (ident["about"] if about else "IDEiL"))
    return t


def plant(root, rel, text):
    """Write `text` to the file `rel` of the fake checkout `root`; `root`."""
    p = os.path.join(root, rel)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w", encoding="utf-8") as f:
        f.write(text)
    return root


def fake_bundle(t, ident, name=None, plist=None, exe=True, about=True):
    """A fake built bundle under `t`, by default one with the identity `ident`."""
    app = os.path.join(t, name or ident["bundle"])
    os.makedirs(os.path.join(app, "Contents", "MacOS"))
    os.makedirs(os.path.join(app, "Contents", "Resources"))
    good = {"CFBundleName": ident["name"], "CFBundleDisplayName": ident["name"],
            "CFBundleIdentifier": ident["bundleId"], "CFBundleExecutable": ident["executable"]}
    with open(os.path.join(app, "Contents", "Info.plist"), "wb") as f:
        plistlib.dump(plist or good, f)
    if exe:
        p = os.path.join(app, "Contents", "MacOS", ident["executable"])
        with open(p, "w") as f:
            f.write("#!/bin/sh\n")
        os.chmod(p, 0o755)
    with open(os.path.join(app, "Contents", "Resources", "Credits.html"), "w", encoding="utf-8") as f:
        f.write("<p>%s</p>\n" % (ident["about"] if about else "IDEiL"))
    return app


def selftest():
    """The checks on fake checkouts and bundles: the honest ones pass, each planted fault fails."""
    ident = {"name": "App-X", "bundle": "App-X.app", "bundleId": "org.example.app-x",
             "executable": "AppX", "folder": "app-x", "about": "an app for the test"}
    other = dict(ident, bundleId=OTHER["bundleId"])
    ok = True

    def expect(what, cond):
        """Note the case `what` as failed unless `cond` holds."""
        nonlocal ok
        if not cond:
            print("  selftest: " + what)
            ok = False

    with tempfile.TemporaryDirectory(prefix="ideil-app-identity.") as t:
        good = fake_root(os.path.join(t, "good"), ident)
        expect("the module's values are read", read_module(good) == ident)
        expect("an honest checkout passes", source_problems(good) == [])
        expect("the other app's identifier in the module is refused",
               source_problems(fake_root(os.path.join(t, "o"), other)) != [])
        expect("mac/Info.plist with another identifier is refused", source_problems(fake_root(
            os.path.join(t, "p"), ident, plist={"CFBundleName": "App-X", "CFBundleDisplayName": "App-X",
                                                 "CFBundleIdentifier": OTHER["bundleId"],
                                                 "CFBundleExecutable": "AppX"})) != [])
        expect("a release key set with another name is refused", source_problems(fake_root(
            os.path.join(t, "r"), ident, release={"CFBundleName": "IDEiL", "CFBundleDisplayName": "App-X",
                                                   "CFBundleIdentifier": "org.example.app-x",
                                                   "CFBundleExecutable": "AppX"})) != [])
        expect("mac/Credits.html without the About line is refused",
               source_problems(fake_root(os.path.join(t, "c"), ident, about=False)) != [])
        honest = fake_root(os.path.join(t, "n"), ident)
        plant(honest, "Ideil/Project/Config.lean", 'def dir (h : FilePath) := h / ".config" / "ideil-cad"\n'
              '-- the other app keeps IDEiL.app and ~/.config/ideil-cad apart\n')
        plant(honest, "scripts/home_guard.py", 'WATCHED = "~/.config/ideil"\n')
        plant(honest, "LeanTests/BuildVerify.lean", 'def bin (t : FilePath) := t / "ideil"\n')
        expect("the app's own folders, an allowed file and the other app in a comment pass",
               source_problems(honest) == [])
        for i, (rel, line) in enumerate([
                ("Ideil/Project/Config.lean", 'def dir := "~/.config/ideil/config"\n'),
                ("c/ideil_recdir.c", 'static const char *d = "Library/Caches/ideil/host";\n'),
                ("scripts/env.sh", 'defaults read io.github.eric-vergo.ideil\n'),
                ("tests/pty/harness_py.py", 'P = "~/.cache/ideil/host/id"\n'),
                ("IdeilGui/Entry.lean", 'def app := "/Applications/IDEiL.app"\n'),
                ("Ideil/Project/Recovery.lean", 'def rec (b : FilePath) := b / "ideil-recover"\n')]):
            got = old_name_problems(plant(fake_root(os.path.join(t, "l%d" % i), ident), rel, line))
            expect("the other app's name in %s is refused" % rel,
                   len(got) == 1 and got[0].startswith(rel + ":1:"))
        bad = fake_root(os.path.join(t, "m"), ident)
        with open(os.path.join(bad, MODULE), "a", encoding="utf-8") as f:
            f.write('def folder : String := "ideil"\n')
        try:
            read_module(bad)
            expect("a module with two literals for one name is refused", False)
        except Bad:
            pass
        b = os.path.join(t, "b")
        expect("an honest bundle passes", bundle_problems(fake_bundle(os.path.join(b, "1"), ident), ident) == [])
        expect("a bundle named as the other app's fails",
               bundle_problems(fake_bundle(os.path.join(b, "2"), ident, name=OTHER["bundle"]), ident) != [])
        expect("a bundle with the other app's identifier fails", bundle_problems(fake_bundle(
            os.path.join(b, "3"), ident, plist={"CFBundleName": "App-X", "CFBundleDisplayName": "App-X",
                                                 "CFBundleIdentifier": OTHER["bundleId"],
                                                 "CFBundleExecutable": "AppX"}), ident) != [])
        expect("a bundle without its executable fails",
               bundle_problems(fake_bundle(os.path.join(b, "4"), ident, exe=False), ident) != [])
        expect("a bundle whose About panel does not say what the app is fails",
               bundle_problems(fake_bundle(os.path.join(b, "5"), ident, about=False), ident) != [])
    print("app-identity selftest: %s" % ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


def main(argv):
    """Dispatch on the subcommand."""
    try:
        if len(argv) == 3 and argv[1] == "get":
            ident = read_module(ROOT)
            key = {"id": "bundleId"}.get(argv[2], argv[2])
            if key not in ident:
                raise Bad("no value %r" % argv[2])
            print(ident[key])
            return 0
        if len(argv) == 2 and argv[1] == "check-source":
            return report(source_problems(ROOT), "Ideil/Core/AppIdentity.lean, mac/Info.plist, the "
                          "release's key set and mac/Credits.html agree; the code names none of the "
                          "other app's folders")
        if len(argv) == 3 and argv[1] == "check-bundle":
            return report(bundle_problems(argv[2], read_module(ROOT)), argv[2])
        if len(argv) == 2 and argv[1] == "selftest":
            return selftest()
    except Bad as e:
        print("app-identity: %s" % e, file=sys.stderr)
        return 2
    print("usage: app_identity.py get name|bundle|id|executable|folder|about | check-source | "
          "check-bundle APP | selftest", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
