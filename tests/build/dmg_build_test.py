#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""The designed disk image, built by `scripts/dmg-build.sh` around a small stand-in app, so the test
needs no 700 MB bundle; and the refusal of `bundle-app.sh --dmg` in this checkout, whose image would
hold the app as IDEiL.app, the installed IDEiL's name.

The stand-in is a signed folder `IDEiL.app` with an Info.plist, a two-line executable and the app
icon. The test builds the image through `dmg-build.sh build`, then checks the shipped (compressed,
read-only) image on its own, without the script's check: the format and the file system, exactly the
expected items, the link, the hidden picture equal to a fresh render of the art for that version
and architecture, the hidden volume icon equal to the app's with the custom-icon bit set, the layout
read back by `scripts/dmg-layout-read.py` with the design's arguments, and the `.sha256` file. Then
planted faults, each in its own copy of the image (a moved icon, the picture missing, the volume
icon missing, the custom-icon bit cleared, an extra visible file, the read-write form), must each be
reported by `dmg-build.sh check`; a step failing while the image is attached must leave nothing
attached and no scratch behind. `bundle-app.sh --dmg` must be refused in either build, wherever the
option stands, before anything is built: the case runs a copy of the script made at run time beside
a stand-in assembly that only records that it was called, so a lost refusal fails the case and builds
nothing.

Every attach is under a scratch folder in /tmp with `-nobrowse -noautoopen`; nothing is opened in
Finder and nothing is scripted. While the build runs, a watcher lists `/Volumes` and `hdiutil info`
every 50 ms: no new entry may appear under `/Volumes` (before, during and after the build), and the
build's own images may be attached only under its scratch folder; the volumes already there (the
user's among them) are only listed, never touched. Needs macOS with hdiutil, tiffutil, iconutil
and a built `ideil-art` (`lake build ideil-art`, the art and the stand-in's icon).

Python like the layout writer's test (`tests/build/dmg_layout_test.py`); a test tool, nothing of it
ships.

Usage: python3 -I tests/build/dmg_build_test.py [CASE ...]   (default: every case, in order; the
cases after `builds` need its image)
"""

import contextlib
import io
import os
import shutil
import stat
import subprocess
import sys
import tempfile
import threading
import time

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
BUILD = os.path.join(ROOT, "scripts", "dmg-build.sh")
READER = os.path.join(ROOT, "scripts", "dmg-layout-read.py")
WRITER = os.path.join(ROOT, "scripts", "dmg-layout.py")
ART = os.path.join(ROOT, ".lake", "build", "bin", "ideil-art")  # `lake build ideil-art`
LAYOUT = ["--window", "640x400", "--icon-size", "128", "--text-size", "14",
          "--item", "IDEiL.app=170,168", "--item", "Applications=470,168",
          "--background", ".background/background.tiff"]
VERSION, ARCH = "9.8.7", "arm64"
ITEMS = [".DS_Store", ".VolumeIcon.icns", ".background", "Applications", "IDEiL.app"]
CASES = []
WORK = tempfile.mkdtemp(prefix="ideil-dmg-test.", dir="/tmp")
IMG = os.path.join(WORK, "out", f"IDEiL-{VERSION}-{ARCH}.dmg")


def case(fn):
    """Register a test case (run in the order defined)."""
    CASES.append(fn)
    return fn


def check(cond, what):
    """Fail the current case with `what` unless `cond`."""
    if not cond:
        raise AssertionError(what)


def summary(total, failed, left):
    """The last line and the exit status of a run of `total` cases of which `failed` failed, with the
    images `left` still attached under the scratch at the end."""
    line = f"dmg-build test: {total - failed} passed, {failed} failed"
    if left:
        line += f", an image left attached ({len(left)})"
    return line, 1 if failed or left else 0


@case
def summary_counts():
    """The summary counts cases: an image left attached fails the run but is no case, so the count
    of passed cases never goes below zero and the failed cases are not counted twice."""
    check(summary(3, 0, []) == ("dmg-build test: 3 passed, 0 failed", 0), summary(3, 0, []))
    line, st = summary(3, 3, ["/tmp/x"])
    check(st == 1 and line.startswith("dmg-build test: 0 passed, 3 failed"), line)
    line, st = summary(3, 0, ["/tmp/x"])
    check(st == 1 and line.startswith("dmg-build test: 3 passed, 0 failed") and "left attached" in line, line)


@case
def main_counts():
    """The run's own wiring of the summary: two failing cases and an image left attached give `0 passed,
    2 failed` and the image named, exit 1 (an attached image counted as a case would give -1 passed)."""
    def failing():
        """A stand-in case that fails."""
        raise AssertionError("planted")
    out, scratch = io.StringIO(), tempfile.mkdtemp(prefix="ideil-dmg-main.", dir="/tmp")
    try:
        with contextlib.redirect_stdout(out):
            st = main(argv=[], cases=[failing, failing], work=scratch, attached=lambda w: ["/planted"])
    finally:
        shutil.rmtree(scratch, ignore_errors=True)
    last = out.getvalue().strip().splitlines()[-1]
    check(st == 1 and last.startswith("dmg-build test: 0 passed, 2 failed") and "left attached" in last, last)


def run(*args, env=None, cwd=ROOT):
    """Run a command; the CompletedProcess with its output as text."""
    return subprocess.run(list(args), capture_output=True, text=True, env=env, cwd=cwd)


def attached_under(folder):
    """The mount points `hdiutil info` lists under `folder`."""
    real = os.path.realpath(folder)
    out = run("hdiutil", "info").stdout
    return [ln for ln in out.splitlines() if real in ln or folder in ln]


def attachments():
    """`hdiutil info` as (image path, mount point) pairs, one per mounted volume."""
    out, img = [], None
    for ln in run("hdiutil", "info").stdout.splitlines():
        if ln.startswith("image-path"):
            img = ln.split(":", 1)[1].strip()
        elif ln.startswith("/dev/") and len(ln.split("\t")) >= 3 and ln.split("\t")[2].strip():
            out.append((img, ln.split("\t")[2].strip()))
    return out


class MountWatch:
    """While in use, list `/Volumes` and `hdiutil info` every 50 ms: the entries that appear under
    `/Volumes`, and every mount point of an image under `mine` outside `inside`. Lists only."""

    def __init__(self, mine, inside):
        """Watch the images under `mine`, allowed to be mounted under `inside`."""
        self.mine, self.inside = os.path.realpath(mine), os.path.realpath(inside)
        self.before = set(os.listdir("/Volumes"))
        self.new, self.outside, self.samples = set(), set(), 0
        self.stop = threading.Event()
        self.thread = threading.Thread(target=self.loop, daemon=True)

    def look(self):
        """Take one sample of `/Volumes` and of the build's attached images."""
        self.new |= set(os.listdir("/Volumes")) - self.before
        for img, mnt in attachments():
            if img and os.path.realpath(img).startswith(self.mine + "/") and \
                    not os.path.realpath(mnt).startswith(self.inside + "/"):
                self.outside.add(f"{img} at {mnt}")
        self.samples += 1

    def loop(self):
        """Take a sample every 50 ms until the watch stops."""
        while not self.stop.is_set():
            self.look()
            time.sleep(0.05)

    def __enter__(self):
        """Start the sampling thread; the watch itself."""
        self.thread.start()
        return self

    def __exit__(self, *exc):
        """Stop the sampling thread, then take one sample after the build."""
        self.stop.set()
        self.thread.join()
        self.look()


class Mounted:
    """An image attached at a scratch mount point (read-only unless `rw`), detached on exit."""

    def __init__(self, img, mnt, rw=False):
        """Remember what to attach and where."""
        self.img, self.mnt, self.rw = img, mnt, rw

    def __enter__(self):
        """Attach, never browsed or opened; the mount point."""
        os.makedirs(self.mnt, exist_ok=True)
        opts = ["-noverify"] if self.rw else ["-readonly"]
        p = run("hdiutil", "attach", "-quiet", "-nobrowse", "-noautoopen", *opts,
                "-mountpoint", self.mnt, self.img)
        check(p.returncode == 0, f"attach {self.img}: {p.stderr}")
        return self.mnt

    def __exit__(self, *exc):
        """Detach (forced when the plain detach fails)."""
        if run("hdiutil", "detach", "-quiet", self.mnt).returncode != 0:
            run("hdiutil", "detach", "-quiet", "-force", self.mnt)


def stand_in(folder):
    """A small signed `IDEiL.app` in `folder`: Info.plist, an executable script, the app icon."""
    app = os.path.join(folder, "IDEiL.app")
    for d in ("MacOS", "Resources"):
        os.makedirs(os.path.join(app, "Contents", d))
    with open(os.path.join(ROOT, "mac", "Info.plist"), encoding="utf-8") as f:
        plist = f.read().replace("@VERSION@", VERSION)
    with open(os.path.join(app, "Contents", "Info.plist"), "w", encoding="utf-8") as f:
        f.write(plist)
    exe = os.path.join(app, "Contents", "MacOS", "IDEiL")
    with open(exe, "w", encoding="utf-8") as f:
        f.write("#!/bin/sh\nexit 0\n")
    os.chmod(exe, 0o755)
    iconset = os.path.join(folder, "IDEiL.iconset")
    p = run(ART, "iconset", iconset)
    check(p.returncode == 0, f"ideil-art iconset: {p.stderr}")
    p = run("iconutil", "-c", "icns", iconset, "-o", os.path.join(app, "Contents", "Resources", "IDEiL.icns"))
    check(p.returncode == 0, f"iconutil: {p.stderr}")
    p = run("codesign", "--force", "--sign", "-", app)
    check(p.returncode == 0, f"codesign the stand-in: {p.stderr}")
    return app


def hidden(path):
    """The UF_HIDDEN flag is set on `path`."""
    return bool(os.lstat(path).st_flags & stat.UF_HIDDEN)


def finder_flags(path):
    """The Finder flags (bytes 8 and 9 of com.apple.FinderInfo) of `path`, 0 when absent."""
    p = run("xattr", "-px", "com.apple.FinderInfo", path)
    raw = bytes.fromhex(p.stdout.replace(" ", "").replace("\n", "")) if p.returncode == 0 else b""
    return int.from_bytes(raw[8:10], "big") if len(raw) == 32 else 0


def fresh_tiff():
    """The art for VERSION and ARCH rendered now and joined into one TIFF, as the build does."""
    art = os.path.join(WORK, "art")
    os.makedirs(art, exist_ok=True)
    p = run(ART, "dmg", art, "--version", VERSION, "--arch", ARCH)
    check(p.returncode == 0, f"ideil-art dmg: {p.stderr}")
    tiff = os.path.join(WORK, "fresh.tiff")
    p = run("tiffutil", "-cathidpicheck", os.path.join(art, "dmg-background.png"),
            os.path.join(art, "dmg-background@2x.png"), "-out", tiff)
    check(p.returncode == 0, f"tiffutil: {p.stderr}")
    return tiff


DMG_REFUSAL = ("bundle-app: --dmg is refused in this checkout: the disk image holds the app as "
               "IDEiL.app, the installed IDEiL's name")


@case
def refuses_disk_image():
    """`bundle-app.sh --dmg` is refused with its reason and exit 2, in the product and the test
    build and before or after the other options, and nothing is built: no output folder, no call of
    the assembly. The script runs as a copy of itself in a scratch tree whose
    `scripts/release-build.sh` (the assembly) is a stand-in that records its call and fails, so a
    lost refusal cannot start a build."""
    tree = os.path.join(WORK, "refusal")
    os.makedirs(os.path.join(tree, "scripts"))
    shutil.copy2(os.path.join(ROOT, "scripts", "bundle-app.sh"), os.path.join(tree, "scripts"))
    called = os.path.join(tree, "assembly-called")
    with open(os.path.join(tree, "scripts", "release-build.sh"), "w", encoding="utf-8") as f:
        f.write('#!/bin/sh\n: >"$(dirname "$0")/../assembly-called"\nexit 1\n')
    out = os.path.join(tree, "out")
    for args in (["--dmg"], ["--flavour", "product", "--dmg"], ["--test", "--dmg"], ["--dmg", "--test"],
                 ["--no-docs", "--dmg", "--out", out]):
        p = run("bash", os.path.join(tree, "scripts", "bundle-app.sh"), *args, cwd=tree)
        check(p.returncode == 2, f"{args}: exit {p.returncode}: {p.stdout}{p.stderr}")
        check(p.stderr.strip() == DMG_REFUSAL and p.stdout == "", f"{args}: {p.stdout}{p.stderr}")
        check(not os.path.exists(called), f"{args}: the assembly was started")
        made = [d for d in ("dist", "out") if os.path.exists(os.path.join(tree, d))]
        check(not made, f"{args}: an output folder was made: {made}")


@case
def builds():
    """The build succeeds on the stand-in, checks its image and writes a matching .sha256."""
    app = stand_in(os.path.join(WORK, "app"))
    env = dict(os.environ, IDEIL_DMG_SCRATCH=os.path.join(WORK, "scratch"))
    os.makedirs(env["IDEIL_DMG_SCRATCH"])
    with MountWatch(WORK, env["IDEIL_DMG_SCRATCH"]) as w:
        p = run("bash", BUILD, "build", app, IMG, "--background", fresh_tiff(), "--version", VERSION,
                "--arch", ARCH, env=env)
    check(p.returncode == 0, f"build exit {p.returncode}: {p.stdout}{p.stderr}")
    check(w.samples > 2, f"the mount watcher took {w.samples} samples")
    check(not w.new, f"new entries under /Volumes during the build: {sorted(w.new)}")
    check(not w.outside, f"the build's image attached outside its scratch: {sorted(w.outside)}")
    check("check: PASS" in p.stdout, p.stdout)
    p = run("shasum", "-a", "256", "-c", os.path.basename(IMG) + ".sha256", cwd=os.path.dirname(IMG))
    check(p.returncode == 0, f"shasum -c: {p.stdout}{p.stderr}")
    check(os.listdir(env["IDEIL_DMG_SCRATCH"]) == [], "the build left scratch behind")
    check(attached_under(WORK) == [], f"left attached: {attached_under(WORK)}")


@case
def shipped_image():
    """The shipped image, checked here without the build script's own check."""
    info = run("hdiutil", "imageinfo", IMG).stdout
    check("Format: UDZO" in info.splitlines(), "not UDZO")
    check(any(ln.strip() == "HFS+:" for ln in info.splitlines()), "no HFS+ volume")
    tiff = fresh_tiff()
    with Mounted(IMG, os.path.join(WORK, "ro")) as m:
        check(sorted(os.listdir(m)) == ITEMS, f"items {sorted(os.listdir(m))}")
        check(os.readlink(os.path.join(m, "Applications")) == "/Applications", "the link")
        p = run("diskutil", "info", m)
        names = [ln.split(":", 1)[1].strip() for ln in p.stdout.splitlines()
                 if ln.strip().startswith("Volume Name:")]
        check(names == ["IDEiL"], f"volume name {names}")
        bg = os.path.join(m, ".background", "background.tiff")
        check(hidden(os.path.join(m, ".background")), ".background not hidden")
        with open(bg, "rb") as a, open(tiff, "rb") as b:
            check(a.read() == b.read(), "the picture is not the art for this version")
        out = run("tiffutil", "-info", bg).stdout
        check(out.count("Image Width:") == 2 and "Image Width: 1280 Image Length: 800" in out,
              "not a two-image Retina TIFF")
        icon = os.path.join(m, ".VolumeIcon.icns")
        check(hidden(icon), ".VolumeIcon.icns not hidden")
        with open(icon, "rb") as a, open(os.path.join(m, "IDEiL.app", "Contents", "Resources", "IDEiL.icns"), "rb") as b:
            check(a.read() == b.read(), "the volume icon is not the app icon")
        check(finder_flags(m) & 0x0400, "the volume's custom-icon bit is not set")
        p = run(sys.executable, "-I", "-B", READER, os.path.join(m, ".DS_Store"), "--volume", m,
                *LAYOUT)
        check(p.returncode == 0 and "PASS" in p.stdout, f"reader: {p.stdout}{p.stderr}")


def planted(name, mutate, expect):
    """A copy of the image with `mutate(mount)` applied, re-compressed; `check` must report `expect`."""
    d = os.path.join(WORK, name)
    os.makedirs(d)
    rw, ro = os.path.join(d, "rw.dmg"), os.path.join(d, "IDEiL.dmg")
    p = run("hdiutil", "convert", "-quiet", IMG, "-format", "UDRW", "-o", rw)
    check(p.returncode == 0, f"convert: {p.stderr}")
    if mutate is not None:
        with Mounted(rw, os.path.join(d, "mnt"), rw=True) as m:
            mutate(m)
        p = run("hdiutil", "convert", "-quiet", rw, "-format", "UDZO", "-o", ro)
        check(p.returncode == 0, f"convert: {p.stderr}")
    env = dict(os.environ, IDEIL_DMG_SCRATCH=d)
    p = run("bash", BUILD, "check", ro if mutate is not None else rw, env=env)
    check(p.returncode == 1, f"{name}: check exit {p.returncode}: {p.stdout}{p.stderr}")
    check(expect in p.stdout, f"{name}: '{expect}' not in: {p.stdout}{p.stderr}")
    check(attached_under(d) == [], f"{name}: left attached")


def moved_icon(m):
    """Rewrite the layout with IDEiL.app one point to the right."""
    args = [a.replace("IDEiL.app=170,168", "IDEiL.app=171,168") for a in LAYOUT]
    p = run(sys.executable, "-I", "-B", WRITER, "--volume", m, *args)
    check(p.returncode == 0, f"writer: {p.stdout}{p.stderr}")


@case
def wrong_icon_position():
    """A moved icon is reported by the layout read-back."""
    planted("moved", moved_icon, "FAIL: layout:")


@case
def missing_picture():
    """A missing background picture is reported."""
    planted("nopicture", lambda m: os.remove(os.path.join(m, ".background", "background.tiff")),
            "the picture .background/background.tiff is missing")


@case
def missing_volume_icon():
    """A missing volume icon is reported."""
    planted("noicon", lambda m: os.remove(os.path.join(m, ".VolumeIcon.icns")),
            "the volume icon .VolumeIcon.icns is missing")


@case
def custom_icon_bit_cleared():
    """A volume whose custom-icon bit is clear is reported."""
    planted("nobit", lambda m: run("xattr", "-d", "com.apple.FinderInfo", m),
            "custom-icon bit is not set")


@case
def extra_item():
    """An extra visible file is reported."""
    def add(m):
        """Write a stray file at the volume's root."""
        with open(os.path.join(m, "README"), "w", encoding="utf-8") as f:
            f.write("x\n")
    planted("extra", add, "FAIL: the volume holds")


@case
def read_write_form():
    """The read-write image is not what ships."""
    planted("rwform", None, "not a compressed read-only (UDZO) image")


@case
def failure_detaches():
    """A step failing while the image is attached leaves nothing attached and no scratch.

    The failing step is the copy onto the attached volume: the stand-in carries a sparse file whose
    length is far above the image's size while it takes no blocks, so the stage measures small, the
    blank image is made to that measure, and the copy fills the volume (HFS+ keeps no sparse files).
    The script's commands are its own absolute paths, so the fault comes in through its input."""
    app = stand_in(os.path.join(WORK, "failapp"))
    with open(os.path.join(app, "Contents", "Resources", "filler"), "wb") as f:
        f.truncate(256 << 20)
    scratch = os.path.join(WORK, "failscratch")
    os.makedirs(scratch)
    env = dict(os.environ, IDEIL_DMG_SCRATCH=scratch)
    img = os.path.join(WORK, "fail", "IDEiL.dmg")
    p = run("bash", BUILD, "build", app, img, "--background", fresh_tiff(), env=env)
    check(p.returncode == 1 and "could not copy the stage onto the image" in p.stderr,
          f"{p.returncode}: {p.stderr}")
    check(attached_under(scratch) == [], f"left attached: {attached_under(scratch)}")
    check(os.listdir(scratch) == [], f"scratch left: {os.listdir(scratch)}")
    check(not os.path.exists(img), "an image was written")


@case
def scratch_outside_tmp():
    """A scratch folder outside /tmp is refused (a system folder: the checkout itself may lie under /tmp)."""
    env = dict(os.environ, IDEIL_DMG_SCRATCH="/usr/share")
    p = run("bash", BUILD, "check", IMG, env=env)
    check(p.returncode == 1 and "must lie under /tmp" in p.stderr, f"{p.returncode}: {p.stderr}")


def main(argv=None, cases=None, work=None, attached=None):
    """Run every case (or the ones `argv` names, default the command line; `cases` in place of CASES), in
    the scratch `work` (default WORK) whose attached images `attached` lists (default `attached_under`);
    exit 1 when any fails. The scratch is removed when nothing is attached."""
    if sys.platform != "darwin":
        print("dmg-build test: skipped (macOS only)")
        return 0
    failed, every = 0, CASES if cases is None else cases
    work, attached = work or WORK, attached or attached_under
    names = sys.argv[1:] if argv is None else argv
    unknown = [n for n in names if n not in [f.__name__ for f in every]]
    if unknown:
        print(f"dmg-build test: unknown case {unknown}; cases: {[f.__name__ for f in every]}")
        return 2
    cases = [f for f in every if not names or f.__name__ in names]
    try:
        for fn in cases:
            try:
                fn()
                print(f"ok   {fn.__name__}")
            except Exception as e:  # report every failure kind, then go on
                failed += 1
                print(f"FAIL: {fn.__name__}: {type(e).__name__}: {e}")
    finally:
        left = attached(work)
        if left:
            print(f"FAIL: still attached under {work}: {left}")
        else:
            shutil.rmtree(work, ignore_errors=True)
    line, status = summary(len(cases), failed, left)
    print(line)
    return status


if __name__ == "__main__":
    sys.exit(main())
