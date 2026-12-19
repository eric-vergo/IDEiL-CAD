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
                                                executable
  python3 -I scripts/app_identity.py check-bundle APP
                                                a built bundle has the app's identity: its folder
                                                name, the four keys of its Info.plist, its
                                                executable, the About line in its Credits.html, and
                                                no value of the Info.plist is the other app's
                                                identifier
  python3 -I scripts/app_identity.py selftest   planted faults in fake checkouts and bundles fail

IDEiL, the app this one is built from, is the other app: its identifier, its bundle and its folder
name (`OTHER`) are those this app must never take. The module is read by exact patterns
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
    """`check-source`: the module against itself (never the other app's names), mac/Info.plist and
    the release's INFO_PLIST."""
    ident = read_module(root)
    out = ["%s: %s is the other app's %r" % (MODULE, k, ident[k]) for k in OTHER if ident[k] == OTHER[k]]
    out += plist_problems(load_plist(os.path.join(root, "mac", "Info.plist")), ident, "mac/Info.plist")
    out += plist_problems(release_plist(root), ident, "scripts/release-data.py INFO_PLIST")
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


def fake_root(t, ident, plist=None, release=None):
    """A fake checkout under `t`: the module, mac/Info.plist and a release-data.py with INFO_PLIST."""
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
    return t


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
            return report(source_problems(ROOT), "Ideil/Core/AppIdentity.lean, mac/Info.plist and "
                          "the release's key set agree")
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
