#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
"""The release's trusted handling of untrusted bytes: phase A's output tree, the strings read from
the repository, the bundle's description and the signature policy (docs/design/proofs-package.md,
"The release in three phases"). Run as `/usr/bin/python3 -I -S`; it reads no environment variable.

    release-data.py take SRC DEST MANIFEST     phase A's output SRC into the private copy DEST
    release-data.py check DIR MANIFEST         DIR is exactly what MANIFEST lists
    release-data.py digest MANIFEST PATH KIND  the sha256 (KIND sha256) or normalised (normal) digest
    release-data.py final APP --seal SEAL --manifest M --sign IDENTITY [--editor FILE]
    release-data.py lean-libs LIST             the plugins that the list of libraries names
    release-data.py identity-html FILE|DIR ID [--manifest M --prefix P]
    release-data.py srclinks MANUAL REF [--manifest M --prefix P]
    release-data.py version FILE | toolchain FILE | identity TEXT
    release-data.py sealed-version VERSION-FILE VERSION
    release-data.py plist COMMITTED OUT --version V --identity ID
    release-data.py bundle-name                the bundle's folder name: INFO_PLIST's CFBundleName.app
    release-data.py entitlements PROGRAM OUT
    release-data.py tools TRUSTED-BASE SCRIPT...
    release-data.py remove ROOT NAME           ROOT/NAME removed through folder descriptors
    release-data.py audit-libs SEALED TAKEN TAKEN-MANIFEST DEST DEST-MANIFEST
    release-data.py figures AUDIT-OUT --exit N --stderr FILE --identity ID --record FILE
                            --statements FILE --site DIR [--pilean REVISION]
    release-data.py mark-audited (the arguments of figures, with --pilean)
    release-data.py figure-modules MANIFEST | figure-pins ROOT-MANIFEST MANUAL-MANIFEST
    release-data.py standing-words FILE
    release-data.py site-assets SITE...
    release-data.py selftest

Every value that comes from the repository or from phase A is hostile bytes here: a name, a file's
contents, a count, a size, a path. None reaches a shell, a `sed` or `perl` program text, an option
position or a path join without a containment check.

* `take` walks SRC through folder descriptors (`openat` with `O_NOFOLLOW | O_DIRECTORY`, so no
  symbolic link is followed even if one is swapped in during the walk) and accepts only a tree in
  which every entry is a regular file or a folder (no link, FIFO, socket or device), no entry has
  the setuid, setgid or sticky bit, no file has more than one hard link, every name is made of
  `NAME_CHARS` (ASCII letters, digits, `.`, `_`, `-`, `@` and `,`: the honest manual, the
  Reference, the icon set and the fonts need no other; a name may start with `-` or `.`, as the
  manual's `-verso-data` and the Reference's `.fingerprint` do, and no path from this tree ever
  reaches an option position: every consumer joins it under an absolute folder), no name is `.`
  or `..` or longer than 200 bytes, no path is longer than 1024 bytes or deeper than 32 folders,
  and the totals stay under `MAX_ENTRIES` entries and `MAX_BYTES` bytes. It copies each file's
  bytes into DEST (new files, `O_EXCL | O_NOFOLLOW`, mode 0644 or 0755 by the file's user execute bit;
  no extended attribute is copied, so the copy carries none), hashing the bytes it copies, and
  writes MANIFEST: JSON with every folder and, for every file, its SHA-256, its size, its execute
  bit and, for a Mach-O file, its normalised SHA-256 (`build-manifest.py`'s `file_entry`). Then it
  walks SRC again and fails when SRC no longer matches (an entry added or changed during the copy).
* `check` walks DIR the same way and requires exactly MANIFEST's folders and files, each with its
  digest and execute bit.
* `final` is the comparison of the final verification on a bundle: every Mach-O file of APP (and
  the editor beside it) against SEAL's normalised digest of its sealed file (`PROGRAMS`; the
  generator against MANIFEST's), any other Mach-O file a fault; each program's signature in its
  exact form (`SIGNING`: the code directory's flags and the entitlements, for the signing identity
  IDENTITY); the files copied unchanged from phase A (`logo.png`, `file-icons.bin`, the Reference,
  the fonts) against MANIFEST; no symbolic link anywhere in APP. The libraries that come with the app
  (`LEAN_LIBS`) are the sealed build's: their list must be there, each file of their folder has the
  digest that SEAL lists for its file of the build and no file of the build is left out, and each
  plugin that the list names is in `Contents/Frameworks`, a Mach-O file compared and signed as a
  library of `PROGRAMS` is.
* `lean-libs` prints the file name of each plugin that the list of the libraries that come with the
  app names (lakefile.lean's `lean-libs`: one line `<package> <plugin or -> <roots> <packages or ->`
  for each library), one per line, only when every line has the form `LEAN_LIBS_LINE` and no plugin
  is named twice.
* `identity-html` and `srclinks` rewrite, by exact byte replacement, one FILE, or the `.html`
  files under DIR: with `--manifest`, only the files the phase-A manifest lists under the prefix
  P, each addressed by its manifest path under DIR; without, every `.html` file of DIR's tree,
  which must have the form `take` requires (a published site's copy); never a file under the
  manual's `Proved-Properties/` (in any letter case), which the release writes itself. They replace the
  identity between `<!--ideil-identity-->` and `<!--/ideil-identity-->`, and the manual's Source
  address `<repository>/blob/main` (from its `ideil-source-url` meta tag, which must have the form
  `SOURCE_URL`) followed by `"`, `/` or `#`, which becomes `<repository>/blob/<commit>`.
* `version`, `toolchain` and `identity` print a value only when it has its exact form (`VERSION`,
  `TOOLCHAIN`, `IDENTITY`); `sealed-version` prints the version the sealed build compiled (its
  verdict's `version.txt`) only when it equals VERSION, the literal `version` read; `plist` writes the bundle's `Info.plist` from `INFO_PLIST`, a fixed key
  set, with the two version keys and `IDEiLBuildIdentity` filled in, after checking that the
  committed `mac/Info.plist` holds exactly that key set (so no launch setting such as
  `LSEnvironment` can come from the commit); `entitlements` writes the entitlements a program is
  signed with.
* `remove` removes ROOT/NAME (phase A's tree, the private copy, the self-check's copy: the
  release's clean-up) through folder descriptors (`remove_entry`): no link is followed, no entry
  on another device is entered, each folder's user flags and mode are changed only through its
  own descriptor, and an entry that cannot be removed is named and left.
* `audit-libs` puts together, in the new folder DEST, the folders of compiled files that PILean's
  audit of the manual's figures reads (docs/design/release-figure-audit.md): the files of the
  sealed build SEALED that its SEAL lists (IDEiL's library, the proofs package, their packages but
  the audit's own), each compared with SEAL's digest as it is copied, and the other files of
  TAKEN, the take of phase A's copies, which must be exactly what TAKEN-MANIFEST lists
  (`audit_libs` states every refusal). It writes DEST-MANIFEST (take's form, so `check` compares
  DEST with it later) and prints one line of counts, a line `left-out MODULE` for each module
  that two sealed folders hold with different files, a line `under-sealed-root MODULE` for each
  module of phase A under a root of the sealed build that the sealed build did not compile, and
  a line `lib FOLDER` for each folder of DEST that the audit is given.
* `figures` compares the output AUDIT-OUT of that audit (its exit status N, its standard error
  FILE, the audit's identity ID as the sealed build records it) with the commit's records
  (`manual/figure-audit.txt`, and the theorem names of `manual/figure-statements.txt`), with the
  manifest of figures of the site DIR and with DIR's files (`figures`, `audit_read`,
  `figure_problems` and `page_figures` state every rule). The audit's output comes from a process
  that read phase A's files: it is read by the audit's own grammar, and a line that is not of the
  grammar fails. The pages are hostile too: the three forms in which PILean's renderer shows a
  label are each required whole, and the renderer's classes and attributes of a label are refused
  in any other place of any file. The style sheets and the scripts of the site decide what a
  reader sees of a page, and phase A writes them: they are not evaluated; each must be the bytes
  of the record `site-assets.txt` beside this script (a file of the trusted base, never an
  argument), and a page has no other way to a style or a script (`markup_fault`,
  `site_file_fault`; docs/design/release-site-assets.md). Exit status 0: the audit ran and
  every figure has the audit's label in the record, in the manifest and in those forms, and the
  site's style sheets and scripts are the record's; the lines say what was compared and what was
  not looked at. 1: a figure failed, or a page or a
  record has a problem. 3: the audit did not run to a result that the release takes, or the
  result could not be compared. While `AUDIT_LAYOUT` is None the status is always 3: no output is
  an audit's result. With `--pilean REVISION` (the PILean of the audit), each figure's own page
  with a theorem must show PILean's lead and text for a label that the release's audit gave.
* `mark-audited` runs that comparison on the pages as the build wrote them ("Claimed by the
  build:"), and only when it passes writes the lead "Checked by the publisher's audit, if the
  build's compiled files are well formed:" and PILean's text on it into the own page of each
  figure with a theorem; then it runs `figures --pilean` on the result.
* `figure-modules` prints the modules of the figures of the site's manifest, one a line;
  `figure-pins` prints the one revision of PILean that the two Lake manifests pin, and fails when
  they pin PILean, its adapter or LeAnTeX at different revisions.
* `standing-words` compares this script's words of the labels, the leads and that text with FILE,
  the output of `pilean-info --standing-words` of the pinned PILean.
* `site-assets` prints the record of the style sheets, the scripts and the loads of the sites
  SITE... (the manual's site; the folder of the chapter that the release writes), in the form of
  `site-assets.txt`: the lines that scripts/docs-build.sh compares with the tracked record and
  writes there after a pin moved (`site_assets`). Exit status 1, with each reason, when a site has
  something that no record covers. It says nothing of a figure and is run by no release.
* `tools` lists the commands that the given phase-C scripts run (a bash script's command words; a
  Python script's `subprocess.run([...])` and `run([...])` programs) and fails on one named without
  an absolute path or not on the trusted base's tool list (its `#tool <path>` lines), and on every
  form that `form_problems`, `shell_state_problems`, `arith_problems`, `anchor_problems`,
  `git_problems`, `awk_problems` and `python_problems` refuse. It is a pattern check over the
  scripts' own forms, not a parser of bash or Python: a form it does not know can pass it (its
  self-test lists such forms); what a release runs is fixed by the trusted-base digest and review.

Exit status: 0 when all is well, 1 on a problem (each printed), 2 on bad usage; `figures` also 3.
Python, not Lean: it runs in the release's trusted phases, before any IDEiL program of the release
may run, as the system's Python with no site packages and no environment.
"""
import ctypes
import hashlib
import html
import importlib.util
import json
import os
import plistlib
import re
import stat
import struct
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
SCHEMA = "ideil-phase-a/2"
NAME_CHARS = frozenset("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789._-@,")
MAX_NAME, MAX_PATH, MAX_DEPTH = 200, 1024, 32
MAX_ENTRIES, MAX_BYTES = 100_000, 4 << 30
VERSION = re.compile(r"[0-9]+(\.[0-9]+){1,3}(-[0-9A-Za-z.]+)?\Z")
MAX_VERSION = 40
TOOLCHAIN = re.compile(r"leanprover/lean4:v([0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?)\Z")
IDENTITY = re.compile(r"(?P<version>[^ ]+) \(commit [0-9a-f]{12}(-dirty)?, source [0-9a-f]{12}"
                      r"(, inputs [0-9a-f]{12})?, Lean [0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?, "
                      r"[0-9]{4}-[0-9]{2}-[0-9]{2}\)\Z")
SOURCE_URL = re.compile(r"https://github\.com/[A-Za-z0-9-]{1,39}/[A-Za-z0-9._-]{1,100}/blob/main\Z")
MARK_OPEN, MARK_CLOSE = b"<!--ideil-identity-->", b"<!--/ideil-identity-->"
CHAPTER = "Proved-Properties"
# The programs of the bundle and the sealed file each is (compared with SEAL's normalised digest).
PROGRAMS = {"Contents/MacOS/IDEiL": ".lake/build/bin/ideil-gui-product",
            "Contents/MacOS/cad-entry": ".lake/build/bin/cad-entry",
            "Contents/MacOS/cad-measure": ".lake/build/bin/cad-measure",
            "Contents/MacOS/ideil-engine": ".lake/build/bin/ideil-engine",
            "Contents/MacOS/ideil-engine-rt": ".lake/build/bin/ideil-engine-rt",
            "Contents/Frameworks/libideil_engine.dylib": ".lake/build/lib/libideil_engine.dylib"}
EDITOR = ".lake/build/bin/ideil-product"
GENERATOR = "Contents/Frameworks/libideil_vbp.dylib"
# The libraries that come with the app (lakefile.lean's `lean-libs`, Ideil.Project.Bundled): their
# folder in the bundle and in the build, the list in it, the folder of their plugins in the build, and
# the form of a line of the list. A plugin is a library: signed as `libideil_engine.dylib` is.
LEAN_LIBS = "Contents/Resources/lean-libs"
LEAN_LIBS_BUILD = ".lake/build/lean-libs"
LEAN_LIBS_LIST = "libraries.txt"
LEAN_LIBS_PLUGINS = ".lake/build/cad-final"
LEAN_LIBS_LINE = re.compile(r"([A-Za-z0-9_-]{1,64}) (-|lib[A-Za-z0-9_]{1,120}\.dylib) "
                            r"([A-Za-z0-9_]{1,64}(?:,[A-Za-z0-9_]{1,64})*) "
                            r"(-|[A-Za-z0-9_-]{1,64}(?:,[A-Za-z0-9_-]{1,64})*)\Z")
LEAN_LIBS_MAX = 1 << 16
# The signature each program carries (the release's signing step and the final verification):
# the code directory's flags besides `adhoc` (which an ad hoc signature adds), and the
# entitlements. The executables run with the hardened runtime, so the dynamic loader ignores every
# DYLD_* variable; the engine, its shared-runtime launcher and the terminal editor (which holds the
# engine) load the Lean toolchain's libraries, IDEiL's engine library, the generator library and
# Lake's plugins, none signed by a team of IDEiL's, so library validation is off for them; the GUI
# loads only system frameworks and keeps it. No program may be debugged (no get-task-allow), take
# DYLD_* variables or map writable code.
RUNTIME = 0x10000
NO_LV = {"com.apple.security.cs.disable-library-validation": True}
SIGNING = {"Contents/MacOS/IDEiL": (RUNTIME, {}),
           "Contents/MacOS/cad-entry": (RUNTIME, {}),
           "Contents/MacOS/cad-measure": (RUNTIME, {}),
           "Contents/MacOS/ideil-engine": (RUNTIME, NO_LV),
           "Contents/MacOS/ideil-engine-rt": (RUNTIME, NO_LV),
           "Contents/Frameworks/libideil_engine.dylib": (0, {}),
           GENERATOR: (0, {}),
           "ideil": (RUNTIME, NO_LV)}
# The bundle's Info.plist: every key the app bundle has, and nothing from the commit but the version
# (checked by VERSION) and the build identity (checked by IDENTITY).
INFO_PLIST = {
    "CFBundleName": "IDEiL-CAD", "CFBundleDisplayName": "IDEiL-CAD",
    "CFBundleIdentifier": "io.github.eric-vergo.ideil-cad",
    "CFBundleVersion": "@VERSION@", "CFBundleShortVersionString": "@VERSION@",
    "CFBundlePackageType": "APPL", "CFBundleSignature": "????", "CFBundleExecutable": "IDEiL",
    "CFBundleIconFile": "IDEiL.icns", "CFBundleInfoDictionaryVersion": "6.0",
    "CFBundleDevelopmentRegion": "en", "LSMinimumSystemVersion": "26.0",
    "LSArchitecturePriority": ["arm64"],
    "LSApplicationCategoryType": "public.app-category.developer-tools",
    "NSPrincipalClass": "NSApplication", "NSHighResolutionCapable": True,
    "NSSupportsAutomaticGraphicsSwitching": True,
    "NSHumanReadableCopyright": "Released under the Apache License 2.0",
    "CFBundleDocumentTypes": [
        {"CFBundleTypeName": "Lean source file", "CFBundleTypeRole": "Editor",
         "LSHandlerRank": "Alternate", "LSItemContentTypes": ["org.leanprover.lean-source"]},
        {"CFBundleTypeName": "Folder", "CFBundleTypeRole": "Viewer",
         "LSHandlerRank": "Alternate", "LSItemContentTypes": ["public.folder"]}],
    "UTExportedTypeDeclarations": [
        {"UTTypeIdentifier": "org.leanprover.lean-source",
         "UTTypeDescription": "Lean source file", "UTTypeConformsTo": ["public.source-code"],
         "UTTypeTagSpecification": {"public.filename-extension": ["lean"]}}],
    "NSAppTransportSecurity": {"NSAllowsLocalNetworking": True}}
# The shell's builtins and keywords that the `tools` check does not take for programs.
SHELL_WORDS = frozenset("""
. : [ [[ ]] alias bg break builtin case cd command continue declare do done echo elif else esac
exec exit export false fg fi for function getopts hash if in local printf pwd read readonly
return select set shift source test then time trap true type typeset ulimit umask unalias unset
until wait while { } ! ( ) mapfile let caller compgen complete disown enable help history jobs
kill logout popd pushd shopt suspend times dirs
""".split())


def _bm():
    """build-manifest.py, loaded from its path beside this script (no search path is read)."""
    spec = importlib.util.spec_from_file_location("build_manifest", os.path.join(HERE, "build-manifest.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


BM = _bm()


class Refused(Exception):
    """A tree, a value or a file that the release refuses; the message says why."""


def name_fault(name):
    """Why a name of phase A's tree is refused (None when it is accepted)."""
    if name in (".", ".."):
        return "the name . or .."
    if len(name.encode("utf-8", "surrogateescape")) > MAX_NAME:
        return f"a name longer than {MAX_NAME} bytes"
    bad = sorted({c for c in name if c not in NAME_CHARS})
    if bad:
        return "a name with the characters " + ", ".join(repr(c) for c in bad[:5])
    return None


def walk(root, visit_file, visit_dir=None):
    """Walk the tree at root through folder descriptors; refuse it (Refused) unless it has the form
    the module docstring states. visit_file(rel, dir_fd, name, st) and visit_dir(rel) are called
    for each accepted entry, in sorted order; visit_file opens the file itself (relative to
    dir_fd, O_NOFOLLOW). Returns (entries, bytes)."""
    fd = os.open(root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    count, total = 0, 0
    stack = [("", fd, 0)]
    try:
        while stack:
            rel, dfd, depth = stack.pop()
            try:
                names = sorted(os.listdir(dfd))
                subdirs = []
                for name in names:
                    path = f"{rel}{name}"
                    why = name_fault(name)
                    if why:
                        raise Refused(f"{path!r}: {why}")
                    if len(path.encode()) > MAX_PATH:
                        raise Refused(f"{path[:80]!r}...: a path longer than {MAX_PATH} bytes")
                    count += 1
                    if count > MAX_ENTRIES:
                        raise Refused(f"more than {MAX_ENTRIES} entries")
                    st = os.stat(name, dir_fd=dfd, follow_symlinks=False)
                    if st.st_mode & 0o7000:
                        raise Refused(f"{path}: a setuid, setgid or sticky bit")
                    if stat.S_ISDIR(st.st_mode):
                        if depth + 1 > MAX_DEPTH:
                            raise Refused(f"{path}: deeper than {MAX_DEPTH} folders")
                        subdirs.append((path, name, st))
                    elif stat.S_ISREG(st.st_mode):
                        if st.st_nlink != 1:
                            raise Refused(f"{path}: {st.st_nlink} hard links")
                        total += st.st_size
                        if total > MAX_BYTES:
                            raise Refused(f"more than {MAX_BYTES} bytes")
                        visit_file(path, dfd, name, st)
                    else:
                        kind = ("a symbolic link" if stat.S_ISLNK(st.st_mode) else "a FIFO"
                                if stat.S_ISFIFO(st.st_mode) else "a socket" if stat.S_ISSOCK(st.st_mode)
                                else "a device")
                        raise Refused(f"{path}: {kind}, not a file or a folder")
                for path, name, st in reversed(subdirs):
                    cfd = os.open(name, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=dfd)
                    cst = os.fstat(cfd)
                    if (cst.st_ino, cst.st_dev) != (st.st_ino, st.st_dev):
                        os.close(cfd)
                        raise Refused(f"{path}: changed while it was read")
                    if visit_dir:
                        visit_dir(path)
                    stack.append((path + "/", cfd, depth + 1))
            finally:
                os.close(dfd)
    except BaseException:
        for _, d, _ in stack:
            try:
                os.close(d)
            except OSError:
                pass
        raise
    return count, total


def read_file(dfd, name, st, path):
    """The bytes of the regular file name in folder dfd, opened without following a link; the file
    must be the one st describes and have its size."""
    fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW, dir_fd=dfd)
    try:
        fst = os.fstat(fd)
        if (fst.st_ino, fst.st_dev) != (st.st_ino, st.st_dev) or not stat.S_ISREG(fst.st_mode):
            raise Refused(f"{path}: changed while it was read")
        chunks, n = [], 0
        while True:
            b = os.read(fd, 1 << 20)
            if not b:
                break
            n += len(b)
            if n > st.st_size:
                raise Refused(f"{path}: grew while it was read")
            chunks.append(b)
        if n != st.st_size:
            raise Refused(f"{path}: changed size while it was read")
        return b"".join(chunks)
    finally:
        os.close(fd)


def entry_of(data, st):
    """The manifest's entry for a file with bytes data and status st."""
    e = {"sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data),
         "exec": bool(st.st_mode & 0o100), "normal": None}
    try:
        is_macho = BM.macho_load_commands(data) is not None
    except ValueError as err:
        raise Refused(f"a Mach-O file the release does not take: {err}") from None
    if is_macho:
        e["normal"] = BM.file_entry_bytes(data)["sha256"]
    return e


def scan(root):
    """The manifest document of the tree at root (walk's form; nothing is copied)."""
    files, dirs = {}, []

    def visit(path, dfd, name, st):
        """Record one file."""
        try:
            files[path] = entry_of(read_file(dfd, name, st, path), st)
        except Refused as e:
            raise Refused(f"{path}: {e}") from None
    walk(root, visit, dirs.append)
    return {"schema": SCHEMA, "dirs": sorted(dirs, key=str.encode),
            "files": {k: files[k] for k in sorted(files, key=str.encode)}}


def write_new(dest_fd, path, data, executable):
    """data into a new file at path under the folder descriptor dest_fd: each folder on the way is
    made there (mkdirat) and opened without following a link; the file is created new."""
    parts = path.split("/")
    fd = os.dup(dest_fd)
    try:
        for part in parts[:-1]:
            try:
                os.mkdir(part, 0o755, dir_fd=fd)
            except FileExistsError:
                pass
            nfd = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=fd)
            os.close(fd)
            fd = nfd
        out = os.open(parts[-1], os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                      0o755 if executable else 0o644, dir_fd=fd)
        with os.fdopen(out, "wb") as f:
            f.write(data)
    finally:
        os.close(fd)


def take(src, dest, manifest):
    """The `take` command: copy phase A's tree src into the new folder dest, write the manifest."""
    if os.path.lexists(dest):
        raise Refused(f"{dest} exists")
    os.mkdir(dest, 0o700)
    dfd = os.open(dest, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    files, dirs = {}, []
    try:
        def visit(path, sfd, name, st):
            """Copy one file, hashing the bytes copied."""
            data = read_file(sfd, name, st, path)
            try:
                files[path] = entry_of(data, st)
            except Refused as e:
                raise Refused(f"{path}: {e}") from None
            write_new(dfd, path, data, files[path]["exec"])

        def visit_dir(path):
            """Record and make one folder."""
            dirs.append(path)
            write_dir(dfd, path)
        count, total = walk(src, visit, visit_dir)
    finally:
        os.close(dfd)
    doc = {"schema": SCHEMA, "dirs": sorted(dirs, key=str.encode),
           "files": {k: files[k] for k in sorted(files, key=str.encode)}}
    with open(manifest, "x", encoding="ascii") as f:
        f.write(json.dumps(doc, indent=1, sort_keys=True, ensure_ascii=True) + "\n")
    again = compare(scan(src), doc)
    if again:
        raise Refused("phase A's tree changed while it was copied: " + "; ".join(again[:5]))
    return count, total


def write_dir(dest_fd, path):
    """Make the folder path under dest_fd (its parents first), following no link."""
    fd = os.dup(dest_fd)
    try:
        for part in path.split("/"):
            try:
                os.mkdir(part, 0o755, dir_fd=fd)
            except FileExistsError:
                pass
            nfd = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=fd)
            os.close(fd)
            fd = nfd
    finally:
        os.close(fd)


USER_FLAGS = 0x0000FFFF


def clear_user_flags(fd, st):
    """Clear the user flags (`uchg`, `uappnd`, ...) of the entry open at fd (st its status) with
    fchflags(2) on the descriptor, so no path is followed; the system flags stay."""
    if st.st_flags & USER_FLAGS:
        libc = ctypes.CDLL(None, use_errno=True)
        if libc.fchflags(fd, ctypes.c_uint(st.st_flags & ~USER_FLAGS)) != 0:
            raise OSError(ctypes.get_errno(), "fchflags")


def remove_entry(parent_fd, name, dev, probs, rel):
    """Remove the entry name of the folder open at parent_fd, through folder descriptors only: a
    folder is opened with `O_NOFOLLOW | O_DIRECTORY`, checked to be the entry that was looked at and
    on the device dev, its user flags cleared and its mode made 0700 by its descriptor
    (fchflags, fchmod), its entries removed first (unlinkat, never following a link: a link is
    unlinked itself), then removed (rmdir relative to its parent). An entry on another device or
    one that changes while it is removed is left, and each such entry or failed removal is a line
    of probs (rel names it); nothing is retried another way."""
    try:
        st = os.stat(name, dir_fd=parent_fd, follow_symlinks=False)
    except FileNotFoundError:
        return
    if st.st_dev != dev:
        probs.append(f"{rel}: on another device; left")
        return
    if stat.S_ISDIR(st.st_mode):
        try:
            fd = os.open(name, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=parent_fd)
        except OSError as e:
            probs.append(f"{rel}: not opened as a folder ({e.strerror}); left")
            return
        try:
            fst = os.fstat(fd)
            if (fst.st_dev, fst.st_ino) != (st.st_dev, st.st_ino):
                probs.append(f"{rel}: changed while it was removed; left")
                return
            clear_user_flags(fd, fst)
            os.fchmod(fd, 0o700)
            for n in os.listdir(fd):
                remove_entry(fd, n, dev, probs, f"{rel}/{n}")
        except OSError as e:
            probs.append(f"{rel}: {e.strerror or e}; left")
            return
        finally:
            os.close(fd)
        try:
            os.rmdir(name, dir_fd=parent_fd)
        except OSError as e:
            probs.append(f"{rel}: not removed ({e.strerror}); left")
        return
    try:
        os.unlink(name, dir_fd=parent_fd)
        return
    except PermissionError:
        pass
    except OSError as e:
        probs.append(f"{rel}: not removed ({e.strerror}); left")
        return
    if not (stat.S_ISREG(st.st_mode) or stat.S_ISFIFO(st.st_mode)):
        probs.append(f"{rel}: not removed (its flags); left")
        return
    try:
        fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=parent_fd)
        try:
            fst = os.fstat(fd)
            if (fst.st_dev, fst.st_ino) == (st.st_dev, st.st_ino):
                clear_user_flags(fd, fst)
        finally:
            os.close(fd)
        os.unlink(name, dir_fd=parent_fd)
    except OSError as e:
        probs.append(f"{rel}: not removed ({e.strerror}); left")


def remove(root, name):
    """The `remove` command: remove ROOT/NAME (`remove_entry`, staying on ROOT's device); the
    problems, none when it is gone."""
    probs = []
    if "/" in name or name in ("", ".", ".."):
        return [f"{name!r}: not one name"]
    rfd = os.open(root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        remove_entry(rfd, name, os.fstat(rfd).st_dev, probs, name)
    finally:
        os.close(rfd)
    return probs


def load_manifest(path):
    """The phase-A manifest at path, checked for its form (Refused otherwise)."""
    with open(path, encoding="ascii") as f:
        doc = json.load(f)
    if not isinstance(doc, dict) or doc.get("schema") != SCHEMA or not isinstance(doc.get("files"), dict) \
            or not isinstance(doc.get("dirs"), list):
        raise Refused(f"{path}: not a phase-A manifest")
    for p in list(doc["files"]) + doc["dirs"]:
        if not isinstance(p, str) or any(name_fault(n) for n in p.split("/")):
            raise Refused(f"{path}: a path of another form: {p!r}")
    return doc


def compare(now, want):
    """Lines for each difference between two manifest documents (none when equal)."""
    out = []
    for d in sorted(set(now["dirs"]) ^ set(want["dirs"]), key=str.encode):
        out.append(("not in the phase-A manifest: " if d in now["dirs"] else "missing: ") + d + "/")
    for p in sorted(set(now["files"]) | set(want["files"]), key=str.encode):
        a, b = now["files"].get(p), want["files"].get(p)
        if b is None:
            out.append(f"not in the phase-A manifest: {p}")
        elif a is None:
            out.append(f"missing: {p}")
        elif (a["sha256"], a["exec"]) != (b["sha256"], b["exec"]):
            out.append(f"not the phase-A digest: {p}")
    return out


def read_seal(path):
    """SEAL's `file` and `normal` lines as {(kind, path): digest}; a path listed twice for one kind
    is refused."""
    out = {}
    with open(path, "rb") as f:
        for line in f.read().split(b"\n"):
            parts = line.split(b" ")
            if len(parts) < 3 or parts[0] not in (b"file", b"normal"):
                continue
            key = (parts[0].decode(), b" ".join(parts[2:]).decode("utf-8", "surrogateescape").lstrip(" "))
            if key in out:
                raise Refused(f"SEAL lists {key[1]!r} twice")
            out[key] = parts[1].decode("ascii", "replace")
    return out


def lean_lib_plugins(path):
    """The file names of the plugins that the list of the libraries that come with the app at path
    names, in its order (see the module docstring); Refused for a list that is too large, a line
    without the form `LEAN_LIBS_LINE`, or a plugin named twice."""
    with open(path, "rb") as f:
        data = f.read(LEAN_LIBS_MAX + 1)
    if len(data) > LEAN_LIBS_MAX:
        raise Refused(f"{path}: larger than {LEAN_LIBS_MAX} bytes")
    out = []
    for no, line in enumerate(data.split(b"\n"), 1):
        if not line:
            continue
        m = LEAN_LIBS_LINE.match(line.decode("ascii", "replace"))
        if not m:
            raise Refused(f"{path}:{no}: not a line of the list of libraries")
        if m.group(2) != "-":
            if m.group(2) in out:
                raise Refused(f"{path}:{no}: the plugin {m.group(2)} is named twice")
            out.append(m.group(2))
    return out


def lean_libs_problems(app, sealed):
    """What is wrong with the libraries that come with the app in app (see `final`), and the bundle
    paths of their plugins."""
    top = os.path.join(app, LEAN_LIBS)
    listed = os.path.join(top, LEAN_LIBS_LIST)
    if not os.path.isfile(listed) or os.path.islink(listed):
        return [f"{LEAN_LIBS}/{LEAN_LIBS_LIST}: missing"], set()
    try:
        plugins = {f"Contents/Frameworks/{p}" for p in lean_lib_plugins(listed)}
    except Refused as e:
        return [f"{LEAN_LIBS}/{LEAN_LIBS_LIST}: {e}"], set()
    out, seen = [], set()
    for d, _, fs in os.walk(top):
        for n in fs:
            rel = os.path.relpath(os.path.join(d, n), top)
            seen.add(rel)
            want = sealed.get(("file", f"{LEAN_LIBS_BUILD}/{rel}"))
            if want is None:
                out.append(f"{LEAN_LIBS}/{rel}: not a file of the sealed build")
            elif BM.sha256_file(os.path.join(d, n)) != want:
                out.append(f"{LEAN_LIBS}/{rel}: not as SEAL lists it")
    for kind, path in sealed:
        if kind == "file" and path.startswith(LEAN_LIBS_BUILD + "/") \
                and path[len(LEAN_LIBS_BUILD) + 1:] not in seen:
            out.append(f"{LEAN_LIBS}/{path[len(LEAN_LIBS_BUILD) + 1:]}: missing")
    for rel in sorted(plugins):
        if not os.path.isfile(os.path.join(app, rel)):
            out.append(f"{rel}: missing")
    return out, plugins


def signing_policy(sign, rel):
    """(flags, entitlements) a program at bundle path rel must carry when signed with identity sign
    (`-`: ad hoc, which adds the adhoc flag); a plugin of the libraries that come with the app is
    not in `SIGNING` and is signed as the engine library is."""
    flags, ents = SIGNING.get(rel, SIGNING["Contents/Frameworks/libideil_engine.dylib"])
    return flags | (0x2 if sign == "-" else 0), ents


def signature_problems(data, sign, rel):
    """What is wrong with the signature of the program rel (bytes data) for SIGNING."""
    try:
        flags, ents = BM.signature_info(data)
    except ValueError as e:
        return [f"{rel}: its signature: {e}"]
    want_flags, want_ents = signing_policy(sign, rel)
    out = []
    if flags != want_flags:
        out.append(f"{rel}: signed with the flags {BM.flag_names(flags)}, not {BM.flag_names(want_flags)}")
    if ents != want_ents:
        out.append(f"{rel}: signed with the entitlements {sorted(ents)}, not {sorted(want_ents)}")
    return out


def final(app, seal, manifest, sign, editor):
    """The `final` command's problems (see the module docstring)."""
    sealed = read_seal(seal)
    man = load_manifest(manifest)
    out, plugins = lean_libs_problems(app, sealed)
    for d, ds, fs in os.walk(app):
        for n in ds + fs:
            p = os.path.join(d, n)
            rel = os.path.relpath(p, app)
            st = os.lstat(p)
            if stat.S_ISLNK(st.st_mode) or not (stat.S_ISREG(st.st_mode) or stat.S_ISDIR(st.st_mode)):
                out.append(f"{rel}: not a file or a folder")
                continue
            if not stat.S_ISREG(st.st_mode):
                continue
            with open(p, "rb") as f:
                head = f.read(4)
            magic = struct.unpack(">I", head)[0] if len(head) == 4 else 0
            if magic not in (0xCFFAEDFE, 0xCEFAEDFE, 0xFEEDFACF, 0xFEEDFACE) + BM.FAT_MAGICS:
                continue
            with open(p, "rb") as f:
                data = f.read()
            if rel in PROGRAMS:
                want = sealed.get(("normal", PROGRAMS[rel]))
            elif rel == GENERATOR:
                want = (man["files"].get("libideil_vbp.dylib") or {}).get("normal")
            elif rel in plugins:
                want = sealed.get(("normal", f"{LEAN_LIBS_PLUGINS}/{os.path.basename(rel)}"))
            else:
                out.append(f"{rel}: a Mach-O file the bundle may not hold")
                continue
            try:
                got = BM.file_entry_bytes(data)["sha256"]
            except ValueError as e:
                out.append(f"{rel}: {e}")
                continue
            if not want or got != want:
                out.append(f"{rel}: not the checked program (normalised digest)")
            if rel in plugins or rel == "Contents/MacOS/cad-measure":
                src = PROGRAMS.get(rel, f"{LEAN_LIBS_PLUGINS}/{os.path.basename(rel)}")
                if BM.sha256_bytes(data) != sealed.get(("file", src)):
                    out.append(f"{rel}: different signed bytes from the seal")
            out += signature_problems(data, sign, rel)
    for rel in PROGRAMS:
        if not os.path.isfile(os.path.join(app, rel)):
            out.append(f"{rel}: missing")
    if editor:
        with open(editor, "rb") as f:
            data = f.read()
        try:
            got = BM.file_entry_bytes(data)["sha256"]
        except ValueError as e:
            got = None
            out.append(f"{os.path.basename(editor)}: {e}")
        if got is not None and got != sealed.get(("normal", EDITOR)):
            out.append(f"{os.path.basename(editor)}: not the checked terminal editor (normalised digest)")
        out += signature_problems(data, sign, "ideil")
    res = os.path.join(app, "Contents", "Resources")
    for rel, e in man["files"].items():
        if rel in ("logo.png", "file-icons.bin") or rel.startswith(("books/", "fonts/")):
            p = os.path.join(res, rel)
            if not os.path.isfile(p) or os.path.islink(p) or BM.sha256_file(p) != e["sha256"]:
                out.append(f"Resources/{rel}: not as the phase-A manifest lists it")
    return out


def rewrite_listed(top, manifest, prefix, fn):
    """Apply fn(bytes) -> bytes to each .html file under top: with a manifest, only the manifest's
    files under prefix, each at top/<path without prefix>; without one (None), every .html file
    of top's tree, which must have walk's form. Files are read and written without following a
    link; returns the number of files changed."""
    if manifest:
        rels = [r[len(prefix):] for r in load_manifest(manifest)["files"] if r.startswith(prefix)]
    else:
        rels = list(scan(top)["files"])
    # the Proved Properties chapter is written by the release itself (scripts/proved-pages.py),
    # never one of phase A's pages, and nothing is put into it
    rels = [r for r in rels if r.split("/", 1)[0].lower() != CHAPTER.lower()]
    return sum(rewrite_file(os.path.join(top, r), fn) for r in rels if r.endswith(".html"))


def rewrite_file(p, fn):
    """Apply fn to the bytes of the regular file p (opened without following a link) and write the
    result back when it differs; 1 when it changed, else 0."""
    fd = os.open(p, os.O_RDWR | os.O_NOFOLLOW)
    with os.fdopen(fd, "r+b") as f:
        if not stat.S_ISREG(os.fstat(f.fileno()).st_mode):
            raise Refused(f"{p}: not a file")
        data = f.read()
        new = fn(data)
        if new == data:
            return 0
        f.seek(0)
        f.write(new)
        f.truncate()
    return 1


def stamp_identity(data, ident):
    """data with the text between each identity marker pair replaced by ident (exact bytes)."""
    out, i = [], 0
    while True:
        a = data.find(MARK_OPEN, i)
        if a < 0:
            break
        b = data.find(MARK_CLOSE, a + len(MARK_OPEN))
        if b < 0:
            break
        out += [data[i:a + len(MARK_OPEN)], ident]
        i = b
    out.append(data[i:])
    return b"".join(out)


def source_url(manual):
    """The manual's Source address (its `ideil-source-url` meta tag), checked for SOURCE_URL; ''
    when the tag is absent."""
    p = os.path.join(manual, "index.html")
    fd = os.open(p, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as f:
        text = f.read(1 << 22).decode("utf-8", "replace")
    m = re.search(r'<meta name="ideil-source-url" content="([^"<>]{0,300})"', text)
    if not m:
        return ""
    if not SOURCE_URL.match(m.group(1)):
        raise Refused(f"the manual's Source address {m.group(1)!r} is not of the form {SOURCE_URL.pattern}")
    return m.group(1)


def srclinks(manual, manifest, prefix, ref):
    """The `srclinks` command: point the Source links of the manual at manual (files as
    rewrite_listed selects them) at ref (`blob/<commit>`, or `dirty`, which changes nothing); the
    output line."""
    url = source_url(manual)
    if not url:
        return "none"
    if ref == "dirty":
        return "blob/main (dirty tree)"
    if not re.fullmatch(r"blob/[0-9a-f]{40}", ref):
        raise Refused(f"the link target {ref!r} is not blob/<commit>")
    frm, to = url.encode(), (url[:-len("main")] + ref[len("blob/"):]).encode()
    pat = re.compile(re.escape(frm) + rb'(?=["/#])')
    rewrite_listed(manual, manifest, prefix, lambda d: pat.sub(lambda _m: to, d))
    return ref


def check_version(text):
    """The version of Ideil/Core/Version.lean's text, checked for VERSION (Refused otherwise)."""
    found = re.findall(r'^def version : String := "([^"\n]*)"$', text, re.M)
    if len(found) != 1:
        raise Refused(f"Ideil/Core/Version.lean defines the version {len(found)} times")
    v = found[0]
    if len(v) > MAX_VERSION or not VERSION.match(v):
        raise Refused(f"the version {v[:60]!r} is not of the form {VERSION.pattern}")
    return v


def sealed_version(path, checked):
    """The version the sealed build compiled (its verdict's `version.txt`: one line, the value of
    `Ideil.version` read from the sealed `.olean`), when it has the form VERSION and equals checked,
    the literal `version` read from Ideil/Core/Version.lean; Refused otherwise."""
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as f:
        data = f.read(MAX_VERSION + 2)
    v = data.decode("ascii", "replace")
    if not v.endswith("\n") or "\n" in v[:-1]:
        raise Refused(f"{path}: not one line")
    v = v[:-1]
    if len(v) > MAX_VERSION or not VERSION.match(v):
        raise Refused(f"the sealed build's version {v[:60]!r} is not of the form {VERSION.pattern}")
    if v != checked:
        raise Refused(f"the sealed build compiled the version {v!r}, not {checked!r} (the literal of "
                      "Ideil/Core/Version.lean that the form check read)")
    return v


def check_toolchain(text):
    """The toolchain name of lean-toolchain's text and its Lean version, checked for TOOLCHAIN."""
    name = text.strip()
    m = TOOLCHAIN.match(name)
    if not m or text not in (name, name + "\n"):
        raise Refused(f"lean-toolchain {text[:60]!r} is not of the form {TOOLCHAIN.pattern}")
    return name, m.group(1)


def check_identity(text, version=None):
    """text when it is a build identity (IDENTITY) of version (when given)."""
    m = IDENTITY.match(text)
    if not m or not VERSION.match(m.group("version")) or (version and m.group("version") != version):
        raise Refused(f"the identity {text[:80]!r} is not of the form the release writes")
    return text


def plist_doc(version, ident):
    """The bundle's Info.plist document for a checked version and identity."""
    doc = json.loads(json.dumps(INFO_PLIST))
    doc["CFBundleVersion"] = doc["CFBundleShortVersionString"] = check_version(
        f'def version : String := "{version}"')
    doc["IDEiLBuildIdentity"] = check_identity(ident, version)
    return doc


def make_plist(committed, out, version, ident):
    """The `plist` command."""
    with open(committed, "rb") as f:
        try:
            have = plistlib.load(f)
        except Exception as e:  # noqa: BLE001 (any parse failure refuses the file)
            raise Refused(f"{committed}: not a property list: {e}") from None
    if have != INFO_PLIST:
        keys = sorted(set(have) ^ set(INFO_PLIST)) if isinstance(have, dict) else ["(not a dictionary)"]
        diff = keys or sorted(k for k in INFO_PLIST if have.get(k) != INFO_PLIST[k])
        raise Refused(f"{committed} is not the bundle description this script writes (keys {diff[:6]})")
    with open(out, "xb") as f:
        plistlib.dump(plist_doc(version, ident), f, fmt=plistlib.FMT_XML, sort_keys=True)


def make_entitlements(program, out):
    """The `entitlements` command: the entitlements plist of a program (by its bundle path)."""
    with open(out, "xb") as f:
        plistlib.dump(SIGNING[program][1], f, fmt=plistlib.FMT_XML, sort_keys=True)


def trusted_tools(base):
    """The `#tool <path>` lines of scripts/trusted-base.txt."""
    out = set()
    with open(base, encoding="utf-8") as f:
        for line in f:
            if line.startswith("#tool "):
                out.add(line.split()[1])
    return out


SEP = re.compile(r"\|\||&&|;;|[|;&{}`()]|\bthen\b|\bdo\b|\belse\b|\bif\b|\belif\b|\bwhile\b|"
                 r"\buntil\b|!|\btime\b")


def segment_command(line, a, b, base, no, out, prefixes=None):
    """The command words of the segment line[a:b] (after its assignments, and after `exec`,
    `command`, `builtin`, `env` and `xargs` with their options) appended to out as (line number,
    word, offset); returns the segment's words. With prefixes (a list), the name of each assignment
    word in front of a command word, and of each `NAME=` argument of `env`, is appended to it as
    (line number, name)."""
    words = [(m.group(), m.start()) for m in re.finditer(r"\S+", line[a:b])]
    lead = []
    while words and re.match(r"[A-Za-z_][A-Za-z0-9_]*(\[[^]]*\])?\+?=", words[0][0]):
        lead.append(re.match(r"[A-Za-z_][A-Za-z0-9_]*", words[0][0]).group())
        words = words[1:]
    if prefixes is not None and words:
        prefixes += [(no, n) for n in lead]
    while words and words[0][0] in ("exec", "command", "builtin", "env", "xargs",
                                    "/usr/bin/env", "/usr/bin/xargs"):
        if words[0][0] not in ("exec", "command", "builtin"):
            out.append((no, words[0][0], base + a + words[0][1]))
        head, words = words[0][0], words[1:]
        while words and (words[0][0].startswith("-") or "=" in words[0][0]):
            takes = (head.endswith("xargs") and words[0][0] in ("-P", "-n", "-I", "-L", "-s", "-E", "-J", "-R")) \
                or (head.endswith("env") and words[0][0] in ("-u", "-P", "-S"))
            m = re.match(r"[A-Za-z_][A-Za-z0-9_]*(?==)", words[0][0])
            if prefixes is not None and head.endswith("env") and m:
                prefixes.append((no, m.group()))
            words = words[2:] if takes else words[1:]
    if words:
        out.append((no, words[0][0], base + a + words[0][1]))
    return words


def substitutions(line, base, no, out, prefixes=None):
    """line with each command substitution or process substitution (`$(...)`, `<(...)`, `>(...)`)
    whose `)` is on the line replaced by one word `$` + `\\x01`s (an argument where it stands, a
    computed command in command position), its own commands appended to out (recursively); an
    unclosed one becomes ` ;` (its commands continue on the next lines)."""
    i = 0
    while True:
        m = re.compile(r"[$<>]\(").search(line, i)
        if not m:
            return line
        k, depth, j = m.start(), 0, m.start() + 1
        close = -1
        while j < len(line):
            if line[j] == "(":
                depth += 1
            elif line[j] == ")":
                depth -= 1
                if depth == 0:
                    close = j
                    break
            j += 1
        if close < 0:
            line = line[:k] + " ;" + line[k + 2:]
            i = k + 2
            continue
        inner = substitutions(line[k + 2:close], base + k + 2, no, out, prefixes)
        cuts = [0] + [p for s in SEP.finditer(inner) for p in (s.start(), s.end())] + [len(inner)]
        for a, b in zip(cuts[0::2], cuts[1::2]):
            segment_command(inner, a, b, base + k + 2, no, out, prefixes)
        line = line[:k] + "$" + "\x01" * (close - k) + line[close + 1:]
        i = close + 1


def shell_commands(text, prefixes=None):
    """(line number, word, offset) for each command word of a bash script: the first word of each
    simple command after assignments and redirections, at the start of a line, after `|`, `;`,
    `&&`, `||`, `(`, `{`, `!`, a backquote, a keyword that starts a command list, inside `$(...)`,
    after the pattern of a `case` arm (also on the line of `case ... in` and after `;;`), and after
    `exec`, `command`, `env` and `xargs` with their options (a line that ends with a backslash
    continues on the next line, as one command). A `$(...)` in command position is the word `$...`
    (a computed command); quoted text stays inside its word (`\\x01`). Comments, heredoc bodies,
    arithmetic (`arith_problems` reads it) and `case` patterns are skipped; the names of functions
    are left to the caller. offset is the word's position in text. With prefixes (a list), the
    names of the assignments in front of a command, and of `env`'s, are appended to it
    (`segment_command`)."""
    out, in_case, base = [], 0, 0
    # a line that ends with a backslash continues on the next one: one logical line, the offsets kept
    code = strip_text(text).replace("\\\n", "  ")
    for line in code.split("\n"):
        no = text.count("\n", 0, base) + 1
        line = re.sub(r"[0-9]*(>>|>&|<&|&>|>|<)(?!\()\s*[^\s;|&()]*", lambda m: " " * len(m.group()), line)
        line = re.sub(r"(\bcase\b.*?\bin\b)([^()]*\))", lambda m: m.group(1) + " " * len(m.group(2)), line)
        # the pattern of an arm after `;;`, `;&` or `;;&` on the same line (alternatives joined by `|`)
        line = re.sub(r"(;;&?|;&)(\s*\(?[^\s();|&]+(?:\s*\|\s*[^\s();|&]+)*\))",
                      lambda m: m.group(1) + " " * len(m.group(2)), line)
        line = re.sub(r"=~.*?\]\]", lambda m: " " * (len(m.group()) - 2) + "]]", line.replace("{}", "__"))
        # a parameter expansion `${...}` is one word whatever it holds (its braces are no group)
        line = re.sub(r"\$\{[^}\n]*\}", lambda m: "$" + "\x01" * (len(m.group()) - 1), line)
        line = substitutions(line, base, no, out, prefixes)
        line = re.sub(r"(\s-(exec|execdir|ok)\s)", lambda m: " ;" + " " * (len(m.group()) - 2), line)
        if in_case and re.match(r"^\s*\(?[^\s()]+\)", line):
            k = line.index(")") + 1
            line = " " * k + line[k:]
        cuts = [0] + [p for m in SEP.finditer(line) for p in (m.start(), m.end())] + [len(line)]
        for a, b in zip(cuts[0::2], cuts[1::2]):
            head = line[a:b].split()[:1]
            if head == ["case"]:
                in_case += 1
                m = re.search(r"\bin\b", line[a:b])
                if m:  # the command of the first arm, on the line of `case ... in`
                    segment_command(line, a + m.end(), b, base, no, out, prefixes)
                continue
            if head == ["esac"]:
                in_case = max(0, in_case - 1)
                continue
            segment_command(line, a, b, base, no, out, prefixes)
        base += len(line) + 1
    return out


def strip_text(text, raw=False, heredocs=None):
    """text with comments, heredoc bodies, arithmetic and the elements of array assignments
    (`name=(...)`) blanked (each removed character becomes a space) and the characters of quoted
    text replaced by `\\x01` (so a quoted part stays inside its word); newlines stay, so lines
    and offsets are those of text; a `$(...)` inside double quotes stays code. With raw, only
    comments, heredoc bodies and single-quoted text are blanked or filled: double-quoted text,
    arithmetic and array elements stay as written (what `arith_problems` reads). With heredocs (a
    list), each here-document is appended to it as (offset of its `<<`, its tag, whether the tag is
    quoted, its body)."""
    out, i, stack, depth = [], 0, [None], [0]
    pending, n = [], len(text)

    def blank(a, b):
        """The blanked form of text[a:b] (newlines kept)."""
        return "".join("\n" if ch == "\n" else " " for ch in text[a:b])

    def fill(a, b):
        """The form of quoted text[a:b]: each character a `\\x01` (newlines kept), so a quoted
        part stays inside its word (`X="$t" bash` runs bash; `"${NAME[@]}"` is one word)."""
        return "".join("\n" if ch == "\n" else "\x01" for ch in text[a:b])
    while i < n:
        c, q = text[i], stack[-1]
        if c == "\n" and q != "'":
            out.append("\n")
            i += 1
            while pending:
                tag, dash, quoted, at = pending.pop(0)
                lines = []
                while i < n:
                    j = text.find("\n", i)
                    j = n if j < 0 else j
                    body = text[i:j]
                    out.append(blank(i, j) + ("\n" if j < n else ""))
                    i = j + 1
                    if (body.lstrip("\t") if dash else body) == tag:
                        break
                    lines.append(body)
                if heredocs is not None:
                    heredocs.append((at, tag, quoted, "\n".join(lines)))
            continue
        if q == "'":
            if c == "'":
                stack.pop()
                depth.pop()
            out.append("'" if c == "'" else fill(i, i + 1))
            i += 1
            continue
        if q == '"':
            if c == "\\":
                out.append(text[i:i + 2] if raw else fill(i, i + 2))
                i += 2
                continue
            if c == '"':
                stack.pop()
                depth.pop()
                out.append('"')
            elif text.startswith("$(", i) and not text.startswith("$((", i):
                out.append("$(")
                stack.append(None)
                depth.append(0)
                i += 2
                continue
            else:
                out.append(text[i] if raw else fill(i, i + 1))
            i += 1
            continue
        if raw and text.startswith("$((", i):
            j, d = i + 3, 2
            while j < n and d:
                d += {"(": 1, ")": -1}.get(text[j], 0)
                j += 1
            out.append(text[i:j])
            i = j
            continue
        if text.startswith("$((", i):
            # arithmetic: blanked, except the command substitutions inside it, which stay code
            j, d = i + 3, 2
            while j < n and d:
                d += {"(": 1, ")": -1}.get(text[j], 0)
                j += 1
            out.append("0")
            k = i + 1
            while k < j:
                if text.startswith("$(", k) and not text.startswith("$((", k):
                    e, d2 = k + 2, 1
                    while e < j and d2:
                        d2 += {"(": 1, ")": -1}.get(text[e], 0)
                        e += 1
                    out.append("$(" + strip_text(text[k + 2:e - 1]) + ")")
                    k = e
                else:
                    out.append("\n" if text[k] == "\n" else "\x01")  # one word with the rest
                    k += 1
            i = j
            continue
        if text.startswith("<<", i) and not text.startswith("<<<", i):
            m = re.match(r"<<(-?)\s*(['\"]?)([A-Za-z_][A-Za-z0-9_]*)\2", text[i:])
            if m:
                pending.append((m.group(3), bool(m.group(1)), bool(m.group(2)), i))
                out.append(blank(i, i + m.end()))
                i += m.end()
                continue
        if c == "\\":
            out.append(text[i:i + 2])
            i += 2
            continue
        if c == "'":
            stack.append("'")
            depth.append(0)
            out.append("'")
        elif c == '"':
            stack.append('"')
            depth.append(0)
            out.append('"')
        elif c == "(":
            depth[-1] += 1
            out.append(c)
        elif c == ")":
            if depth[-1] == 0 and len(stack) > 1:
                stack.pop()
                depth.pop()
            else:
                depth[-1] -= 1
            out.append(c)
        elif c == "#" and (i == 0 or text[i - 1] in " \t;(\n"):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(blank(i, j))
            i = j
            continue
        else:
            out.append(c)
        i += 1
    code = "".join(out)
    if raw:
        return code
    for m in reversed(list(re.finditer(r"[A-Za-z0-9_\]]\+?=\(", code))):
        a, d = m.end(), 1
        for j in range(a, len(code)):
            d += {"(": 1, ")": -1}.get(code[j], 0)
            if d == 0:
                code = code[:a - 1] + "".join("\n" if ch == "\n" else " " for ch in code[a - 1:j + 1]) + code[j + 1:]
                break
    return code


def orig_token(text, off):
    """The shell word of text that starts at offset off, as written: quoted parts (`"..."`, `'...'`),
    `$(...)` and `${...}` kept whole, up to unquoted white space or `;`, `|`, `&`, `<`, `>`, `(` or
    `)` outside them."""
    i, n, depth, q = off, len(text), 0, None
    while i < n:
        c = text[i]
        if q == "'":
            q = None if c == "'" else q
        elif q == '"':
            if c == "\\":
                i += 1
            elif c == '"' and depth == 0:
                q = None
            elif text.startswith("$(", i) or text.startswith("${", i):
                depth += 1
                i += 1
            elif c in ")}" and depth:
                depth -= 1
        elif depth:
            if text.startswith("$(", i) or text.startswith("${", i):
                depth += 1
                i += 1
            elif c in ")}":
                depth -= 1
        elif c in "'\"":
            q = c
        elif text.startswith("$(", i) or text.startswith("${", i):
            depth += 1
            i += 1
        elif c == "\\":
            i += 1
        elif c.isspace() or c in ";|&<>()":
            break
        i += 1
    return text[off:i]


COMMAND_VAR = re.compile(r'"?\$\{?([A-Za-z_][A-Za-z0-9_]*)(\[@\])?\}?"?\Z')
# The places whose programs a script of phases B and C starts, by the variable that names the place
# in the scripts: the pinned toolchain (`tc`, from the user database), the sealed directory (`S`:
# the checker it built and its engine) and the copy of the bundle the product's self-check runs in
# (`V`). A word `"$tc/bin/lake"` is the program `<toolchain>/bin/lake`, which must be on the tool list.
PLACES = {"tc": "<toolchain>", "S": "<sealed>", "V": "<self-check>"}
# The functions that start the program given as an argument ("$@"), with the index of that argument:
# the program each call names is judged as a command word.
WRAPPERS = {"sealed_env": 0, "run": 2, "rl_sandboxed": 8}


# The functions of a phase-B/C script that no release runs, besides the self-tests: product-check.sh's
# launch of a bundle and the guards it sources for it (its `launch` mode, a GUI test; the release
# runs its `static` mode only).
OUTSIDE_RELEASE = {"product-check.sh": ("launch_probe", "launch_isolate", "launch_mode")}


def without_selftests(text, script=""):
    """text with the bodies of its functions named `selftest` or `<word>_selftest`, and of the
    script's `OUTSIDE_RELEASE` functions, blanked (newlines kept): they never run in a release."""
    def blank(m):
        """The blanked form of one function."""
        return "".join("\n" if c == "\n" else " " for c in m.group())
    names = "|".join(re.escape(n) for n in OUTSIDE_RELEASE.get(script, ()))
    pat = r"^(([A-Za-z_][A-Za-z0-9_]*_)?selftest" + (f"|{names}" if names else "") + r")\(\) \{.*?^\}$"
    return re.sub(pat, blank, text, flags=re.M | re.S)


def call_tokens(text, off):
    """The words of the simple command whose first word is at offset off of text, as written
    (`orig_token`), across line continuations, up to an unquoted `;`, `|`, `&`, `)` or newline."""
    toks, i, n = [], off, len(text)
    while i < n:
        while i < n and text[i] in " \t":
            i += 1
        if text.startswith("\\\n", i):
            i += 2
            continue
        if i >= n or text[i] in ";|&)\n":
            break
        tok = orig_token(text, i)
        if not tok:
            break
        toks.append(tok)
        i += len(tok)
    return toks


def command_vars(text, allowed, seen=None):
    """{name: problems} of the bash script text's command variables: each `NAME=(...)` assignment
    whose value starts with an absolute path or with `"${OTHER[@]}"` of another command variable. A variable is a command variable (no problems) when it is assigned
    exactly once and every program its value runs (`shell_commands` of the value: after `env` and
    `xargs` and their options) is an absolute path on the tool list."""
    out = {}
    for m in re.finditer(r"(?:^|(?<=[;\s]))([A-Za-z_][A-Za-z0-9_]*)=\(([^()]*)\)", text, re.M):
        name, value = m.group(1), m.group(2)
        first = value.split()[0] if value.split() else ""
        if not (first.startswith("/") or COMMAND_VAR.match(first)):
            continue
        probs = []
        if len(re.findall(r"(?<![A-Za-z0-9_])" + re.escape(name) + r"\+?=", text)) != 1:
            probs.append(f"{name} is assigned more than once")
        sub = COMMAND_VAR.match(first)
        if sub and sub.group(1) not in out:
            continue  # an array of data (it starts with another array that runs nothing)
        if sub and out[sub.group(1)]:
            probs.append(f"{name} starts with {first}, which is not a command variable of the file")
        for _, w, off in shell_commands(value):
            w = orig_token(value, off) if w[:1] in ('"', "'", "$") else w
            if w.strip("\"'\x01") and not COMMAND_VAR.match(w) and (not w.startswith("/") or w not in allowed):
                probs.append(f"{name} runs {w}, not an absolute path on the tool list")
            elif w.startswith("/") and seen is not None:
                seen.add(w)
        out[name] = probs
    return out


def in_case_pattern(text, off):
    """Whether offset off of text is inside a `case` pattern (a word before `)` on a line of a
    `case ... in` block): a glob there is a pattern, not a command."""
    line_start = text.rfind("\n", 0, off) + 1
    line_end = text.find("\n", off)
    line = text[line_start:line_end if line_end >= 0 else len(text)]
    return bool(re.match(r"\s*\(?[^\s()]+\)", line[off - line_start:])) and "case " in text[max(0, off - 400):off]


def toolchain_program(node):
    """`<toolchain>/bin/NAME` when the ast node is `os.path.join(tc, "bin/NAME")` (the pinned
    toolchain's program, `tc` the toolchain folder build-manifest.py finds), else None."""
    import ast
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr == "join" \
            and ast.unparse(node.func) == "os.path.join" and len(node.args) == 2 \
            and isinstance(node.args[0], ast.Name) and node.args[0].id == "tc" \
            and isinstance(node.args[1], ast.Constant) and isinstance(node.args[1].value, str) \
            and re.fullmatch(r"bin/[A-Za-z0-9_.+-]+", node.args[1].value):
        return "<toolchain>/" + node.args[1].value
    return None


def python_problems(name, text, allowed, seen):
    """The problems of a Python script of phases B and C: every call that starts a process
    (`subprocess.run`, `Popen`, `call`, `check_call`, `check_output`, `os.system`, `os.popen`, the
    `os.exec*`, `os.spawn*` and `os.posix_spawn*` functions, `pty.spawn`) must start a program named
    by an absolute literal on the tool list (or the pinned toolchain's `os.path.join(tc, "bin/X")`):
    its first argument a list literal whose first element is that literal, or a name that is the
    enclosing function's parameter (a wrapper: then each call of the wrapper in the file passes such
    a list) or that the enclosing function assigns once from such a list. `shell=True`,
    `os.system`, `os.popen` and every other form are problems."""
    import ast
    try:
        tree = ast.parse(text)
    except (SyntaxError, ValueError) as e:
        return [f"{name}: a Python program the check cannot parse ({type(e).__name__})"]
    probs = []
    starters = {"subprocess.run", "subprocess.Popen", "subprocess.call", "subprocess.check_call",
                "subprocess.check_output", "pty.spawn"}
    refused = {"os.system", "os.popen"}

    def program(node, no):
        """Check the program a list literal node starts; record it in seen."""
        if not isinstance(node, (ast.List, ast.Tuple)) or not node.elts:
            probs.append(f"{name}:{no}: a process started from {ast.unparse(node)[:60]}, not a list literal")
            return
        first = node.elts[0]
        w = toolchain_program(first)
        if w is None and isinstance(first, ast.Constant) and isinstance(first.value, str):
            w = first.value
        if w is None:
            probs.append(f"{name}:{no}: a process started from {ast.unparse(first)[:60]}, not a literal path")
            return
        seen.add(w)
        if not (w.startswith("/") or w.startswith("<toolchain>/")):
            probs.append(f"{name}:{no}: {w} is run without an absolute path")
        elif w not in allowed:
            probs.append(f"{name}:{no}: {w} is not on the trusted base's tool list")
        # what the list starts through a shell, Python or env: no program text (`-c`), and env's
        # program on the list too
        base = os.path.basename(w)
        consts = [e.value if isinstance(e, ast.Constant) and isinstance(e.value, str) else None for e in node.elts[1:]]
        if (base in SHELLS or base == "python3") and "-c" in consts:
            probs.append(f"{name}:{no}: {base} -c runs a string as code")
        if base == "env":
            k = 0
            while k < len(consts) and consts[k] is not None and (consts[k].startswith("-") or "=" in consts[k]):
                k += 1
            if k < len(consts):
                if consts[k] is None:
                    probs.append(f"{name}:{no}: env starts a program that is not a literal path")
                else:
                    seen.add(consts[k])
                    if consts[k] not in allowed:
                        probs.append(f"{name}:{no}: env starts {consts[k][:40]}, not a program on the tool list")
        # git in the list: each `-c` value of GIT_CONFIG_OK, and a literal subcommand one of
        # GIT_SUBCOMMANDS (a subcommand passed through a wrapper's starred argument is read in review)
        elts = node.elts
        at = next((k for k, e in enumerate(elts) if isinstance(e, ast.Constant) and e.value == "/usr/bin/git"), None)
        k = at + 1 if at is not None else len(elts)
        while k < len(elts):
            e = elts[k]
            v = e.value if isinstance(e, ast.Constant) else None
            if v == "-c":
                c = elts[k + 1] if k + 1 < len(elts) else None
                if not (isinstance(c, ast.Constant) and c.value in GIT_CONFIG_OK):
                    probs.append(f"{name}:{no}: git -c {ast.unparse(c)[:40] if c else ''} is not a configuration "
                                 "value the check takes")
                k += 2
            elif v == "-C":
                k += 2
            elif isinstance(v, str) and v.startswith("-") and v != "--version":
                probs.append(f"{name}:{no}: git {v[:30]} is not a global option the check takes")
                break
            else:
                if isinstance(v, str) and v != "--version" and v not in GIT_SUBCOMMANDS:
                    probs.append(f"{name}:{no}: git {v[:30]} is not a subcommand the check takes")
                break
    funcs = {f.name: f for f in ast.walk(tree) if isinstance(f, ast.FunctionDef)}
    parents = {}
    for f in funcs.values():
        for sub in ast.walk(f):
            parents.setdefault(id(sub), f)
    wrappers = set()
    # the forms that hide a start from the rules below: another name for os, subprocess or pty (an
    # alias, a name imported from them), a call of a name built at run time (getattr on them), and
    # the builtins that run a string as code
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                if a.name in ("os", "subprocess", "pty") and a.asname:
                    probs.append(f"{name}:{node.lineno}: import {a.name} as {a.asname}: another name for a "
                                 "module that starts processes")
        elif isinstance(node, ast.ImportFrom) and node.module in ("os", "subprocess", "pty"):
            for a in node.names:
                if a.name == "*" or a.name in ("system", "popen", "run", "Popen", "call", "check_call",
                                               "check_output", "spawn") or re.match(r"(exec|spawn|posix_spawn)", a.name):
                    probs.append(f"{name}:{node.lineno}: from {node.module} import {a.name}: another name for a "
                                 "function that starts processes")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in ("exec", "eval", "compile", "__import__"):
                probs.append(f"{name}:{node.lineno}: {node.func.id} runs a string as code or imports a module by "
                             "a computed name")
            elif node.func.id == "getattr" and node.args and isinstance(node.args[0], ast.Name) \
                    and node.args[0].id in ("os", "subprocess", "pty"):
                probs.append(f"{name}:{node.lineno}: getattr on {node.args[0].id}: a function chosen at run time")
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        callee = ast.unparse(node.func)
        no = node.lineno
        if callee in refused or (callee.startswith("os.") and re.fullmatch(
                r"os\.(exec|spawn|posix_spawn)[a-z]*", callee)):
            probs.append(f"{name}:{no}: {callee} is refused (a shell or an unchecked start)")
            continue
        if callee not in starters:
            continue
        if any(k.arg == "shell" for k in node.keywords):
            probs.append(f"{name}:{no}: shell= is refused")
        if not node.args:
            probs.append(f"{name}:{no}: {callee} without a program")
            continue
        a = node.args[0]
        if isinstance(a, ast.Name):
            f = parents.get(id(node))
            params = [x.arg for x in f.args.args] if f else []
            assigns = [s for s in ast.walk(f) if isinstance(s, ast.Assign)
                       and any(isinstance(tg, ast.Name) and tg.id == a.id for tg in s.targets)] if f else []
            if f and a.id in params and not assigns:
                wrappers.add(f.name)
                continue
            if len(assigns) == 1:
                program(assigns[0].value, no)
                continue
            probs.append(f"{name}:{no}: a process started from the name {a.id}, neither a wrapper's "
                         "parameter nor assigned once from a list")
            continue
        program(a, no)
    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in wrappers:
            if node.args:
                program(node.args[0], node.lineno)
            else:
                probs.append(f"{name}:{node.lineno}: {node.func.id} without a program")
    return probs


SHELLS = frozenset(("bash", "sh", "zsh", "dash", "ksh", "csh", "tcsh", "fish"))
# The one way a trusted script names another trusted script it runs, sources or hands to Python:
# the folder of the scripts as one of these words, then a plain file name that the trusted base
# lists as `scripts/<name>` (`trusted_names`). No `..`, no other variable, no path computed at run
# time.
TRUSTED_PATH = re.compile(r'\$(?:here|sc)/([A-Za-z0-9_-]+\.(?:sh|py))'
                          r'|\$(?:root|ck|dest)/scripts/([A-Za-z0-9_-]+\.(?:sh|py))'
                          r'|scripts/([A-Za-z0-9_-]+\.(?:sh|py))')
# The programs on the tool list that run another program named in their arguments, with the parse
# of their options: the operand that follows is judged as a command word of its own, by every rule
# (the tool list, the forms). A tool of the list that is none of these, no interpreter (`SHELLS`,
# `python3`, `awk`, `sed`) and not in `LEAF_TOOLS` is a fault: every tool is classified.
LAUNCHERS = {
    "env": ({"-i", "-0", "--"}, {"-u", "-P"}),
    "sandbox-exec": (set(), {"-f", "-n", "-p", "-D"}),
    "xargs": ({"-0", "-r", "-t", "-x", "-o"}, {"-P", "-n", "-L", "-I", "-J", "-s", "-E", "-R", "-S"}),
    "nohup": (set(), set()), "nice": (set(), {"-n"}), "time": ({"-p", "-l"}, set()),
    "caffeinate": ({"-d", "-i", "-m", "-s", "-u"}, {"-t", "-w"}), "timeout": (set(), set()),
    "exec": ({"-c", "-l"}, {"-a"}), "command": ({"-p"}, set()), "builtin": (set(), set()),
    "sudo": (set(), set()), "arch": (set(), set()), "script": ({"-q"}, set()),
    "xcrun": (set(), set()),
}
# The options of xcrun that start no program (they print a path or a version); with any other
# option xcrun is a launcher with an option the check does not read.
XCRUN_QUERIES = frozenset(("--show-sdk-path", "--show-sdk-version", "--version", "-f", "--find"))
# The compilers of the list and the only options a trusted script may give them: a compiler loads
# code through other options (`-fplugin=`, `-Xclang -load`, `-B`), so their options are closed.
COMPILER_OPTIONS = {"cc": frozenset(("-c", "-o", "--version")), "clang": frozenset(("-c", "-o", "--version"))}
# The tools of the list whose arguments the check does not read as a command word. This is a
# classification, not a guarantee: several of them run a program or load code through an option, a
# file or their environment (`lake` and `lean` build and run Lean code, `git` runs what its
# configuration names, `ld` loads plug-ins); what a release passes them is fixed by the trusted-base
# digest and by review. git's options are held to closed sets (`git_problems`). `find` is here
# because its `-exec` and `-ok` start a new command word that the check judges by every rule
# (`shell_commands`).
LEAF_TOOLS = frozenset("""
lake lean leanexport ld64.lld ideil-proofs-check ideil-engine pilean-audit ideil cat chmod cp date ln ls
mkdir mv ps pwd rm rmdir sleep sync basename chflags cmp codesign comm cpio cut diff dirname ditto
dscl du find getconf git grep hdiutil head iconutil id ld mktemp nm openssl otool paste pgrep
readlink seq shasum sort stat sw_vers tail tiffutil touch tr uname uniq wc xattr diskutil
lsof sysctl tee true
""".split())
SED_OPTIONS = frozenset(("-n", "-E", "-e"))
SED_ADDR = r"(?:[0-9]+|\$|/(?:[^/\\]|\\.)*/)"


def sed_program_ok(prog):
    """Whether the sed program prog (the text of one single-quoted literal) is in the closed
    grammar: commands separated by `;` or new lines, each an optional address or address range
    (a line number, `$`, `/regex/`), then `s` with any delimiter and the flags `g`, `p`, `I` or a
    number, or `d`, `p`, `q` or `=`. No other command: `w`, `W`, `r`, `R` (files), `e` (a command),
    `a`, `i`, `c`, `y` and the flags `w` and `e` are outside it."""
    i, n = 0, len(prog)
    while i < n:
        while i < n and prog[i] in " \t\n;":
            i += 1
        if i >= n:
            return True
        m = re.match(SED_ADDR + r"(?:," + SED_ADDR + r")?", prog[i:])
        if m:
            i += m.end()
        while i < n and prog[i] in " \t":
            i += 1
        if i >= n:
            return False
        c = prog[i]
        if c in "dpq=":
            i += 1
        elif c == "s" and i + 1 < n and prog[i + 1] not in "\\\n ":
            d, i, parts = prog[i + 1], i + 2, 0
            while i < n and parts < 2:
                if prog[i] == "\\":
                    i += 2
                    continue
                if prog[i] == d:
                    parts += 1
                i += 1
            if parts < 2:
                return False
            while i < n and (prog[i] in "gpI" or prog[i].isdigit()):
                i += 1
        else:
            return False
        while i < n and prog[i] in " \t":
            i += 1
        if i < n and prog[i] not in ";\n":
            return False
    return True


def shell_option_words(args):
    """The option words of a command's args before its first operand (`--` ends them; `-` is an
    operand, standard input)."""
    out = []
    for a in args:
        if a in ("--", "-") or not a.startswith("-"):
            break
        out.append(a)
    return out


def literal(word):
    """The text of word when it is a literal: one single-quoted text, or a word with no quote,
    expansion, escape or glob character; else None (a word with any expansion is never a literal)."""
    if len(word) >= 2 and word[0] == word[-1] == "'" and "'" not in word[1:-1]:
        return word[1:-1]
    return word if word and not any(c in word for c in "$`\"'\\*?[") else None


def trusted_path(word, names):
    """Whether word names a trusted script in the one allowed way (`TRUSTED_PATH`, a name of
    names)."""
    w = word[1:-1] if len(word) >= 2 and word[0] == word[-1] == '"' else word
    m = TRUSTED_PATH.fullmatch(w)
    return bool(m) and next(g for g in m.groups() if g) in names


def launched(base, args):
    """The command word and arguments that the launcher base (`LAUNCHERS`) starts from its arguments
    args, or None when it starts none (`command -v`) or its options are not ones the check reads."""
    flags, valued = LAUNCHERS[base]
    i = 0
    if base == "timeout":
        i = 1
    if base == "command" and args[:1] in (["-v"], ["-V"]):
        return None
    if base == "xcrun" and args[:1] and args[0] in XCRUN_QUERIES:
        return None
    while i < len(args):
        a = args[i]
        if base == "env" and re.match(r"[A-Za-z_][A-Za-z0-9_]*=", a):
            i += 1
        elif a in flags:
            i += 1
        elif a in valued:
            i += 2
        elif a.startswith("-") and a != "-":
            return ("<unread option>", [a])
        else:
            return (a, args[i + 1:])
    return None


def form_problems(name, text, cvars_text, funcs, names=frozenset()):
    """The problems of the forms that run a string as code or a file named at run time, in the bash
    script text (its self-tests already blanked), as far as this pattern check reads them (it is not
    a parser of bash: a form it does not know is not named), each command judged through the
    launchers it is started by (`launched`: `env`, `sandbox-exec`, `xargs`, `nohup`, ...):

    * a `trap` whose action is not a function of the scripts, `-` or empty;
    * a shell (`SHELLS`) other than `<shell> <trusted script> ARGS` with no option word: the script
      named in the one allowed way (`TRUSTED_PATH`, a name of names, or `"$0"`, the script itself);
      the one exception is the phase-A runner `pa_run`, whose every call passes its script as one
      single-quoted literal, run in the sandbox with `-c "$script"`;
    * `python3` other than with the options `-I` and `-S` (and `-B`) only, then `-` (a quoted
      here-document) or a trusted script, or `--version`;
    * an `awk` program that is not a literal (`literal`), from a file (`-f`), or holding
      `system(`, `getline`, `close(`, `fflush(`, a `|` that is not `||` or a `>` that is not `>=`
      (an output redirection);
    * a `sed` program that is not a literal (`literal`) in the closed grammar of
      `sed_program_ok`, or an option other than `-n`, `-E` and `-e`;
    * a `.` or `source` of anything but a trusted script (`TRUSTED_PATH`), and an assignment of
      `here` or `root` other than the forms of `ANCHORS`.

    A Python program in a quoted here-document (`<<'PY'`) is held to `python_problems` by the
    caller. cvars_text is the text the command variables are read from."""
    probs = []
    arrays = {m.group(1): m.group(2).split() for m in re.finditer(
        r"(?:^|(?<=[;\s]))([A-Za-z_][A-Za-z0-9_]*)=\(([^()]*)\)", cvars_text, re.M)}
    pa_body = re.search(r"^pa_run\(\) \{.*?^\}$", text, re.M | re.S)
    pa_calls_literal = all(len(t) > 2 and t[2].startswith("'") and t[2].endswith("'")
                           for t in (call_tokens(text, m.start()) for m in
                                     re.finditer(r"^\s*pa_run [a-z-]+", text, re.M))
                           for _ in [0] if len(t) > 2) if pa_body else False
    git_wrappers = {}
    for f in re.finditer(r"^\s*([A-Za-z_][A-Za-z0-9_]*)\(\) \{[ \t]*\n(.*?)^\}$|^\s*([A-Za-z_][A-Za-z0-9_]*)\(\) \{([^\n]*)\}$",
                         text, re.M | re.S):
        body_at = f.start(2) if f.group(1) else f.start(4)
        for g in re.finditer(r"/usr/bin/git\b", f.group(2) or f.group(4)):
            gargs = call_tokens(text, body_at + g.start())[1:]
            if gargs[-1:] == ['"$@"']:
                git_wrappers[f.group(1) or f.group(3)] = gargs[:-1]
    for no, w, off in shell_commands(text):
        tok = orig_token(text, off) if (w[:1] in ("$", '"', "'") or
                                        (w[:1] != "\x01" and any(c in w for c in "\\'\"\x01"))) else w
        u = unquoted(tok)
        tok = u if u is not None else tok
        args = call_tokens(text, off)[1:]
        if tok in git_wrappers and not text.startswith(tok + "()", off):
            probs += git_problems(f"{name}:{no}", git_wrappers[tok] + args)
        cm = COMMAND_VAR.match(tok)
        if cm and cm.group(1) in arrays:
            words = [x.strip('"') for x in arrays[cm.group(1)]]
            if words and COMMAND_VAR.match(words[0]) and COMMAND_VAR.match(words[0]).group(1) in arrays:
                words = [x.strip('"') for x in arrays[COMMAND_VAR.match(words[0]).group(1)]] + words[1:]
            tok, args = (words[0], words[1:] + args) if words else (tok, args)
        where = f"{name}:{no}"
        for _ in range(6):  # the command, then what each launcher starts
            base = os.path.basename(tok.strip('"'))
            nxt = None
            if tok == "<unread option>":
                probs.append(f"{where}: a launcher with an option the check does not read ({args[0][:20]})")
            elif base in LAUNCHERS:
                nxt = launched(base, args)
                if base == "env":
                    for a in args:
                        m = re.match(r"([A-Za-z_][A-Za-z0-9_]*)=", a)
                        if m and (m.group(1) not in PREFIX_NAMES or CODE_NAMES.match(m.group(1))):
                            probs.append(f"{where}: env sets {m.group(1)}, not a name of the closed set")
                        elif not m and not a.startswith("-"):
                            break
            elif base == "git":
                if args[-1:] != ['"$@"']:
                    probs += git_problems(where, args)
            elif tok == "trap":
                act = args[0] if args else ""
                if not (act in funcs or act in ("-", "''", '""')):
                    probs.append(f"{where}: trap runs the string {act[:40]} as code")
            elif base in SHELLS:
                inside = pa_body and pa_body.start() <= off < pa_body.end()
                pa_ok = inside and pa_calls_literal and args[-1:] == ['"$script"'] and \
                    all(a.startswith("-") for a in args[:-1])
                if not pa_ok and not (args and (args[0] == '"$0"' or trusted_path(args[0], names))):
                    probs.append(f"{where}: {base} {' '.join(args[:2])[:40]} is not a trusted script run "
                                 "without options (no -c, no option word, no file named at run time)")
            elif base == "python3":
                opts = shell_option_words(args)
                rest = args[len(opts):]
                if opts in (["--version"], ["-V"]) and all(re.fullmatch(r"[0-9]?", r) for r in rest):
                    pass
                elif not (set(opts) <= {"-I", "-S", "-B", "-IS", "-SI"} and "I" in "".join(opts)
                          and "S" in "".join(opts)) or "-" in opts:
                    probs.append(f"{where}: python3 {' '.join(opts)[:30]}: only -I and -S (and -B) are taken")
                elif not rest or not (rest[0] == "-" or trusted_path(rest[0], names)):
                    probs.append(f"{where}: python3 runs {(rest[0] if rest else 'standard input')[:40]}, not "
                                 "a here-document or a trusted script")
                elif rest[0] == "-":
                    end, k = off, off
                    while True:
                        end = text.find("\n", k)
                        end = len(text) if end < 0 else end
                        if text[end - 1:end] != "\\":
                            break
                        k = end + 1
                    line_start = text.rfind("\n", 0, off) + 1
                    if not re.search(r"<<-?'PY'(?:\s|$)", text[off:end]) or "<<<" in text[off:end] or \
                            len(re.findall(r"<<", text[off:end])) != 1 or \
                            re.search(r"\|\s*$", text[line_start:off]):
                        probs.append(f"{where}: python3 reads a program that is not a here-document quoted as "
                                     "<<'PY' (an unquoted one expands variables and commands into the program)")
            elif base == "awk":
                i, prog = 0, None
                while i < len(args):
                    a = args[i]
                    if a in ("-v", "-F"):
                        i += 2
                    elif a.startswith(("-v", "-F")) and len(a) > 2:
                        i += 1
                    elif a.startswith("-f"):
                        probs.append(f"{where}: awk runs a program from a file")
                        break
                    elif a == "--":
                        i += 1
                    else:
                        prog = a
                        break
                if prog is not None:
                    body = literal(prog)
                    if body is None:
                        probs.append(f"{where}: an awk program that is not a literal")
                    else:
                        probs += awk_problems(where, body)
            elif base == "sed":
                i, progs = 0, []
                while i < len(args):
                    a = args[i]
                    if a == "-e" and i + 1 < len(args):
                        progs.append(args[i + 1])
                        i += 2
                    elif a.startswith("-"):
                        if a not in SED_OPTIONS:
                            probs.append(f"{where}: sed {a[:10]} is not an option the check takes")
                        i += 1
                    else:
                        if not progs:
                            progs.append(a)
                        break
                for prog in progs:
                    body = literal(prog)
                    if body is None or not sed_program_ok(body):
                        probs.append(f"{where}: a sed program outside the closed grammar ({prog[:40]})")
            elif base in COMPILER_OPTIONS:
                for a in args:
                    if a.startswith("-") and a not in COMPILER_OPTIONS[base]:
                        probs.append(f"{where}: {base} {a[:30]} is not an option the check takes (a compiler "
                                     "option can load code)")
            elif tok in ("source", "."):
                if not (args and trusted_path(args[0], names) and args[0].strip('"').endswith(".sh")):
                    probs.append(f"{where}: {tok} of {(args[0] if args else '')[:50]}, not a trusted script "
                                 "named as \"$here/<name>\"")
            if nxt is None:
                break
            tok, args = nxt
            tok = tok.strip()
    return probs

def unquoted(word):
    r"""The value of the shell word word after quote removal, when it holds no expansion (no `$`, no
    backquote) and no unclosed quote; else None. `\eval`, `"eval"`, `ev''al` and `e\val` are all
    `eval`."""
    if any(c in word for c in "$`"):
        return None
    out, i, q = [], 0, None
    while i < len(word):
        c = word[i]
        if q == "'":
            if c == "'":
                q = None
            else:
                out.append(c)
        elif q == '"':
            if c == '"':
                q = None
            elif c == "\\" and i + 1 < len(word) and word[i + 1] in '"\\$`':
                i += 1
                out.append(word[i])
            else:
                out.append(c)
        elif c in "'\"":
            q = c
        elif c == "\\":
            i += 1
            if i < len(word):
                out.append(word[i])
        else:
            out.append(c)
        i += 1
    return None if q else "".join(out)


# The builtins that run a string or a file as code, load code, or change what a later word means,
# refused as commands in any quoting: none is a form the trusted scripts need.
REFUSED_BUILTINS = frozenset((
    "eval", "let", "enable", "mapfile", "readarray", "alias", "unalias", "hash", "coproc", "compgen",
    "complete", "fc", "bind"))
# The names whose value the shell or a started program runs or reads as code or as a search path;
# an assignment of one, alone, in front of a command or as an argument of `env`, is refused.
CODE_NAMES = re.compile(r"(BASH_ENV|ENV|PROMPT_COMMAND|PS[0-4]|SHELLOPTS|BASHOPTS|BASH_XTRACEFD|"
                        r"BASH_LOADABLES_PATH|BASH_COMPAT|CDPATH|GLOBIGNORE|EXECIGNORE|FUNCNEST|"
                        r"HISTFILE|INPUTRC|TMOUT|LD_[A-Z_]*|DYLD_[A-Z_]*|PYTHON[A-Z_]*|PERL5?[A-Z_]*|"
                        r"RUBY[A-Z_]*|NODE_[A-Z_]*|GIT_(?!CONFIG_GLOBAL\b|CONFIG_NOSYSTEM\b|ATTR_NOSYSTEM\b|"
                        r"ALLOW_PROTOCOL\b|TERMINAL_PROMPT\b|NO_LAZY_FETCH\b|LITERAL_PATHSPECS\b|"
                        r"COMMITTER_NAME\b|COMMITTER_EMAIL\b|COMMITTER_DATE\b|AUTHOR_NAME\b|AUTHOR_EMAIL\b|"
                        r"AUTHOR_DATE\b|NO_REPLACE_OBJECTS\b|GRAFT_FILE\b)[A-Z_]*)\Z")
# The names a command may be given an assignment of in front of it (`NAME=value cmd`), or as an
# argument of `env`: a closed set, each of which only sets data for the program it starts.
PREFIX_NAMES = frozenset("""
LC_ALL LANG TZ PATH HOME TMPDIR IFS SOURCE_DATE_EPOCH LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN_NUM_THREADS
ELAN_HOME CFFIXED_USER_HOME USER LOGNAME SHELL TERM IDEIL_REAL_HOME IDEIL_CONFIG IDEIL_SEALED_HOME
IDEIL_SEALED_CLEAN IDEIL_RELEASE_CLEAN IDEIL_SUITE_TOOLCHAIN_DIR IDEIL_PHASE_A IDEIL_BOOKS_DIR
IDEIL_GENERATOR_SOURCES IDEIL_SEALED_ROOT IDEIL_SIGN LAKE_NO_CACHE LAKE_ARTIFACT_CACHE RL_TREES GIT_CONFIG_GLOBAL
GIT_CONFIG_NOSYSTEM GIT_ATTR_NOSYSTEM GIT_ALLOW_PROTOCOL GIT_TERMINAL_PROMPT GIT_NO_LAZY_FETCH
GIT_LITERAL_PATHSPECS GIT_NO_REPLACE_OBJECTS GIT_COMMITTER_NAME GIT_COMMITTER_EMAIL GIT_COMMITTER_DATE
GIT_AUTHOR_NAME GIT_AUTHOR_EMAIL GIT_AUTHOR_DATE GIT_GRAFT_FILE
""".split())
# The names of the closed set that name a file a program reads, with the one value each may take
# (`GIT_GRAFT_FILE`: git reads replacement parents from it; /dev/null turns grafts off).
FIXED_VALUES = {"GIT_GRAFT_FILE": "/dev/null"}
# The configuration values a trusted script may give git with `-c`, and its subcommands and their
# options as the scripts use them (an option word is compared up to its `=`; the options of
# `OPTION_VALUES` take the next word as their value). Every other `-c`, every other global option
# (`--exec-path`, `--git-dir`, `--config-env`, `-p`, ...), every other subcommand (an alias among
# them) and every other option is refused: each of these can make git run a program.
GIT_CONFIG_OK = frozenset(("core.hooksPath=/dev/null", "core.fsmonitor=false", "advice.detachedHead=false",
                           "core.attributesFile=/dev/null", "core.untrackedCache=false", "commit.gpgsign=false",
                           "core.autocrlf=false", "core.fileMode=true", "core.symlinks=true",
                           "core.precomposeUnicode=false", "core.quotepath=off", "gc.auto=0",
                           "maintenance.auto=false", "advice.graftFileDeprecated=false",
                           # each of these turns off a program git could start for a fetch
                           "credential.helper=", "core.askPass=", "core.sshCommand=",
                           "core.alternateRefsCommand=", "fetch.recurseSubmodules=false",
                           "submodule.recurse=false"))
GIT_SUBCOMMANDS = {
    "init": {"-q", "--template", "-b"}, "add": {"-A", "-f"}, "commit": {"-q", "--no-verify", "-m"},
    "rev-parse": {"--short", "--verify", "--end-of-options"}, "ls-files": {"-z", "-o", "--others", "--cached",
    "--exclude-standard"}, "ls-tree": {"-r", "--name-only", "-z", "--full-tree"},
    "check-ignore": {"--no-index", "--stdin"}, "diff": {"--quiet"}, "status": {"--porcelain"},
    "log": {"-1", "--format"}, "cat-file": {"-t", "--batch"}, "fsck": {"--no-progress", "--strict", "--no-dangling"},
    "checkout": {"-q", "--detach"}, "remote": set(),
}
GIT_OPTION_VALUES = frozenset(("-b", "-m"))
# The one trusted script that fetches (scripts/fetch-packages.sh, which a reader runs before the
# proofs check) and the subcommands it alone may give git besides `GIT_SUBCOMMANDS`: `fetch` with
# the options it uses (no `--upload-pack`, no other option), and `config` only as `config --get`
# (a read). Every other script that fetches or writes a setting is refused.
GIT_FETCH_SCRIPTS = frozenset(("fetch-packages.sh",))
GIT_FETCH_SUBCOMMANDS = {"fetch": {"-q", "--no-tags", "--no-filter", "--refetch"}, "config": {"--get"}}
# The assignments that may give the variables a trusted path starts from (`TRUSTED_PATH`) their
# value: each assignment of such a variable in a file that names a trusted script through it must
# be one of these, whatever its form (`name=`, `local name=`); `read`, `for`, `printf -v`,
# `declare -n` and every other way to set it are refused. `here` and `root` are assigned once.
ANCHOR_FORMS = {
    "here": frozenset(('"$(cd "$(/usr/bin/dirname "${BASH_SOURCE[0]}")" && pwd -P)"',
                       '"$(cd "$(/usr/bin/dirname "$0")" && /bin/pwd -P)"')),
    "root": frozenset(('"$(cd "$here/.." && pwd -P)"', '"$(cd "$here/.." && /bin/pwd -P)"',
                       '"$(cd "$(/usr/bin/dirname "$0")/.." && pwd -P)"',
                       '"$(cd "$(/usr/bin/dirname "$0")/.." && pwd)"',
                       '"$(cd "$(/usr/bin/dirname "${BASH_SOURCE[0]}")/.." && pwd)"')),
    "ck": frozenset(('"$root"', '"$dest"')),
    "dest": frozenset(('""', '"$1"', '"$(cd "$dest" && pwd -P)"')),
    "sc": frozenset(('"$3"',)),
}
ANCHOR_ONCE = frozenset(("here", "root"))
# The functions that take a folder of the trusted scripts as an argument (`sc` above), with its
# position, and the words a call may pass there.
ANCHOR_PARAMS = {"rl_proofs_stage": (3, frozenset(('"$ck/scripts"', '"$root/scripts"')))}
# The forms whose output a variable used in arithmetic may hold, or that may stand inside it: each
# prints only digits (bash evaluates a variable's value in arithmetic as an expression, and an array
# subscript there runs a command substitution).
ARITH_SOURCES = (
    re.compile(r"[0-9]+\Z"),
    re.compile(r'"?\$\(\((?:[^()]|\([^()]*\))*\)\)"?\Z'),
    re.compile(r'"?\$\(/bin/date \+%s\)"?\Z'),
    re.compile(r'"?\$\(/usr/bin/stat -f %(?:Lp|f|z|u) "\$[A-Za-z_0-9]+"\)"?\Z'),
    re.compile(r'"?\$\(/usr/bin/du -sk "\$[A-Za-z_][A-Za-z0-9_]*" \| /usr/bin/head -n 1 \| /usr/bin/cut -f1\)"?\Z'),
)
# The awk functions and keywords that a program may call or use before `(`.
AWK_CALLS = frozenset("""
if while for print printf return in length substr index split sub gsub match sprintf tolower toupper
int sqrt exp log sin cos atan2 and or not
""".split())


def assignments(raw, code, name):
    """(offset, right-hand side as written, how) of each way a bash script sets the variable name,
    from its raw form raw (`strip_text(..., raw=True)`) and its code (`strip_text`): an assignment
    word (`name=...`, also after `local`, `export`, `declare` or `readonly`, its right-hand side as
    written), and `read`, `for`, `printf -v`, `getopts`, `mapfile`/`readarray` and
    `declare`/`local`/`typeset` with `-n` outside quoted text, which are reported with an empty
    right-hand side and how set to the form."""
    out = []
    for m in re.finditer(r"(?<![A-Za-z0-9_$\[{#/.-])" + re.escape(name) + r"\+?=", raw):
        k = m.end() + (1 if raw.startswith('"$((', m.end()) else 0)
        if raw.startswith("$((", k):
            j, d = k + 3, 2
            while j < len(raw) and d:
                d += {"(": 1, ")": -1}.get(raw[j], 0)
                j += 1
            out.append((m.start(), raw[m.end():j + (1 if k > m.end() else 0)], "assign"))
            continue
        out.append((m.start(), orig_token(raw, m.end()), "assign"))
    for form, pat in (("read", r"\bread\b[^;&|\n]*\b"), ("for", r"\bfor\s+"), ("printf -v", r"\bprintf\s+-v\s*"),
                      ("getopts", r"\bgetopts\b[^;&|\n]*\b"), ("mapfile", r"\b(?:mapfile|readarray)\b[^;&|\n]*\b"),
                      ("nameref", r"\b(?:declare|local|typeset)\s+-[A-Za-z]*n[A-Za-z]*\s+")):
        for m in re.finditer(pat + re.escape(name) + r"\b", code):
            out.append((m.start(), "", form))
    return out


def arith_problems(name, text, raw, funcs):
    """The problems of the arithmetic of the bash script text (raw its `strip_text(text, True)`):
    `let`, `((...))`, `$[...]`, the integer and nameref attributes, and the arithmetic comparisons of
    `[[` are refused; an array subscript is `@`, `*` or digits; and in each `$((...))`, a command
    substitution is one of `ARITH_SOURCES` and every variable (by name, `$name` or `${name}`) is set
    only from those forms (a decimal literal, another arithmetic expansion, the output of a closed
    set of commands that print digits) and never by `read`, `for` and the like, nor from the
    environment."""
    probs = []

    def at(off):
        """The line of offset off."""
        return f"{name}:{text.count(chr(10), 0, off) + 1}"
    code = strip_text(text)
    for m in re.finditer(r"(?:^|(?<=[\s;&|(!{]))\(\(", code):
        probs.append(f"{at(m.start())}: an arithmetic command ((...)) evaluates its variables as code")
    for m in re.finditer(r"\$\[", raw):
        probs.append(f"{at(m.start())}: $[...] arithmetic is refused")
    for m in re.finditer(r"\[\[[^\n]*?\s-(eq|ne|lt|le|gt|ge)\s", raw):
        probs.append(f"{at(m.start())}: [[ ... -{m.group(1)} ... ]] evaluates its operands as arithmetic")
    for m in re.finditer(r"(?:^|(?<=[\s;&|(]))(?:declare|typeset|local|readonly|export)((?:\s+-[A-Za-z]+)+)", code):
        if re.search(r"[inf]", "".join(m.group(1).split()).replace("-", "")):
            probs.append(f"{at(m.start())}: the integer, nameref or function attribute (-i, -n, -f) is refused")
    for m in re.finditer(r"\$\{[!#]?([A-Za-z_][A-Za-z0-9_]*)\[([^\]]*)\]", raw):
        if not re.fullmatch(r"[@*]|[0-9]+", m.group(2)):
            probs.append(f"{at(m.start())}: the subscript [{m.group(2)[:20]}] of {m.group(1)} is arithmetic")
    for m in re.finditer(r"(?<![A-Za-z0-9_$])([A-Za-z_][A-Za-z0-9_]*)\[([^\]]*)\]\+?=", code):
        if not re.fullmatch(r"[0-9]+", m.group(2)):
            probs.append(f"{at(m.start())}: the subscript [{m.group(2)[:20]}] of {m.group(1)} is arithmetic")
    safe, judged = {}, set()

    def var_ok(v):
        """Whether every way raw sets v is one of `ARITH_SOURCES` (and at least one sets it)."""
        if v not in safe:
            sets = assignments(raw, code, v)
            safe[v] = bool(sets) and all(how == "assign" and any(f.match(rhs) for f in ARITH_SOURCES)
                                         for _, rhs, how in sets)
        return safe[v]
    for m in re.finditer(r"\$\(\(", raw):
        j, d = m.end(), 2
        while j < len(raw) and d:
            d += {"(": 1, ")": -1}.get(raw[j], 0)
            j += 1
        expr = raw[m.end():j - 2]
        for sub in re.finditer(r"\$\((?!\()((?:[^()]|\([^()]*\))*)\)", expr):
            if not any(f.match(sub.group()) for f in ARITH_SOURCES):
                probs.append(f"{at(m.start())}: the output of $({sub.group(1)[:30]}) is evaluated as arithmetic; "
                             "only commands that print digits may stand there")
        expr = re.sub(r"\$\((?!\()((?:[^()]|\([^()]*\))*)\)", " 0 ", expr)
        names = set(re.findall(r"\b[0-9]+#\$\{?([A-Za-z_][A-Za-z0-9_]*)\}?", expr))
        expr = re.sub(r"\b[0-9]+#\$\{?[A-Za-z_][A-Za-z0-9_]*\}?", " 0 ", expr)
        names |= set(re.findall(r"\$\{#?([A-Za-z_][A-Za-z0-9_]*)\}", expr)) | \
            set(re.findall(r"\$([A-Za-z_][A-Za-z0-9_]*)", expr))
        rest = re.sub(r"\$\{#?[A-Za-z_][A-Za-z0-9_]*\}|\$[A-Za-z_][A-Za-z0-9_]*", " 0 ", expr)
        rest = re.sub(r"\b[0-9]+#[0-9A-Za-z@_]+|\b0[xX][0-9A-Fa-f]+|\b[0-9]+", " ", rest)
        names |= set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", rest))
        rest = re.sub(r"[A-Za-z_][A-Za-z0-9_]*", " ", rest)
        if not re.fullmatch(r"[\s+\-*/%&|^~!<>=?:,()]*", rest):
            probs.append(f"{at(m.start())}: arithmetic with a form the check does not read ({expr.strip()[:30]})")
        for v in sorted(names):
            if (m.start(), v) not in judged and not var_ok(v):
                judged.add((m.start(), v))
                probs.append(f"{at(m.start())}: {v} is used in arithmetic but is not set only from a literal, "
                             "arithmetic or a command that prints digits")
    return probs


def anchor_problems(name, text, raw, names):
    """The problems of the variables a trusted path starts from (`TRUSTED_PATH`: `here`, `root`,
    `ck`, `dest`, `sc`) in the bash script text (raw its raw form): for each one the file names a
    trusted script through, every way it is set must be an assignment of `ANCHOR_FORMS` (`here` and
    `root` exactly once), and each call of an `ANCHOR_PARAMS` function passes one of its words."""
    probs = []
    used = set()
    for m in re.finditer(r'\$(here|sc|root|ck|dest)/(?:scripts/)?([A-Za-z0-9_-]+\.(?:sh|py))', raw):
        if m.group(2) in names:
            used.add(m.group(1))
    code = strip_text(text)
    for v in sorted(used):
        sets = assignments(raw, code, v)
        for off, rhs, how in sets:
            line = f"{name}:{text.count(chr(10), 0, off) + 1}"
            if how != "assign":
                probs.append(f"{line}: {v} is set by {how}; a trusted path starts only from a fixed assignment")
            elif rhs not in ANCHOR_FORMS[v]:
                probs.append(f"{line}: {v}={rhs[:60]} is not a fixed form of the scripts' folder")
        if v in ANCHOR_ONCE and len(sets) != 1:
            off = sets[1][0] if len(sets) > 1 else raw.find("$" + v + "/")
            probs.append(f"{name}:{text.count(chr(10), 0, max(off, 0)) + 1}: {v} is set {len(sets)} times; a "
                         "trusted path starts from one assignment")
    for fn, (k, ok) in ANCHOR_PARAMS.items():
        for m in re.finditer(r"(?:^|(?<=[\s;&|(]))" + re.escape(fn) + r"\s", strip_text(text)):
            if text.startswith(fn + "()", m.start()):
                continue
            args = call_tokens(text, m.start())[1:]
            if len(args) < k or args[k - 1] not in ok:
                probs.append(f"{name}:{text.count(chr(10), 0, m.start()) + 1}: {fn} is given the scripts' folder "
                             f"{(args[k - 1] if len(args) >= k else '')[:40]}, not one of its fixed forms")
    return probs


def git_problems(where, args):
    """The problems of a git command with the arguments args (as written): its `-c` values in
    `GIT_CONFIG_OK`, `-C` and `--version` the only other global options, its subcommand and each
    option word in `GIT_SUBCOMMANDS`. A word that is not a literal stands only as an operand after
    the subcommand."""
    probs, i = [], 0
    while i < len(args):
        a = unquoted(args[i])
        if a == "-c" and i + 1 < len(args):
            v = unquoted(args[i + 1])
            if v not in GIT_CONFIG_OK:
                probs.append(f"{where}: git -c {args[i + 1][:40]} is not a configuration value the check takes")
            i += 2
        elif a == "-C" and i + 1 < len(args):
            i += 2
        elif a == "--version" and i == 0:
            return probs
        elif a is not None and a.startswith("-"):
            return probs + [f"{where}: git {a[:30]} is not a global option the check takes"]
        else:
            break
    if i >= len(args):
        return probs + [f"{where}: git without a subcommand the check reads"]
    sub = unquoted(args[i])
    subs = GIT_SUBCOMMANDS
    if re.split(r"[:@]", where)[0] in GIT_FETCH_SCRIPTS:
        subs = {**GIT_SUBCOMMANDS, **GIT_FETCH_SUBCOMMANDS}
    if sub not in subs:
        return probs + [f"{where}: git {args[i][:30]} is not a subcommand the check takes"]
    rest, j = args[i + 1:], 0
    if sub == "config" and (not rest or unquoted(rest[0]) != "--get"):
        probs.append(f"{where}: git config without --get first (it may write a setting)")
    while j < len(rest):
        a = unquoted(rest[j])
        if a == "--":
            break
        if a is not None and a.startswith("-") and a != "-":
            if a.split("=")[0] not in subs[sub]:
                probs.append(f"{where}: git {sub} {a[:30]} is not an option the check takes")
            if a in GIT_OPTION_VALUES:
                j += 1
        elif a is None and rest[j].lstrip('"').startswith("-"):
            probs.append(f"{where}: git {sub} {rest[j][:30]}: an option from a variable")
        j += 1
    return probs


def awk_problems(where, body):
    """The problems of the awk program body (a literal): no `system`, `getline`, `close`, `fflush`,
    `function`, no pipe, no output redirection (`>` in a `print` or `printf`, or any `>` that is not
    `>=`), and a call only of `AWK_CALLS`."""
    probs = []
    code = re.sub(r'"(?:[^"\\]|\\.)*"', '""', body)
    if re.search(r"\b(system|getline|close|fflush|function|func)\b", code) or \
            re.search(r"(?<!\|)\|(?!\|)", code) or re.search(r">(?!=)", code) or \
            re.search(r"\bprintf?\b[^;}\n]*>", code):
        probs.append(f"{where}: an awk program that runs a command, reads a file or writes one (system, getline, "
                     "a pipe, an output redirection)")
    for c in re.finditer(r"([A-Za-z_][A-Za-z0-9_]*)\s*\(", code):
        if c.group(1) not in AWK_CALLS:
            probs.append(f"{where}: the awk program calls {c.group(1)}, not a function of the closed list")
    return probs



def defined_functions(full, script=""):
    """The names of the functions a bash script defines where the check reads it: a definition
    `name() {` at a command position of the code (`strip_text`: no here-document body, no quoted
    text, no comment), outside the functions `without_selftests` blanks; and the names of those
    blanked functions themselves."""
    code = strip_text(without_selftests(full, script))
    names = set(re.findall(r"^\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(\)\s*\{", code, re.M))
    blanked = "|".join(re.escape(n) for n in OUTSIDE_RELEASE.get(script, ()))
    names |= set(re.findall(r"^((?:[A-Za-z_][A-Za-z0-9_]*_)?selftest" + (f"|{blanked}" if blanked else "")
                            + r")\(\) \{", full, re.M))
    return names


def shell_state_problems(name, text, funcs):
    """The problems of the forms that change what the shell runs later, in the bash script text
    (its self-tests blanked): a here-document whose tag is not quoted and whose body holds `$(` or
    a backquote (the shell runs the command when it reads the document); `set -a` or `set -o
    allexport` (every later assignment of any form, `read` and `printf -v` among them, is then
    exported, `BASH_ENV` too); and `unset -f` or an `unset` of a function name (a later call then
    runs a program of that name)."""
    probs = []

    def at(off):
        """The line of offset off."""
        return f"{name}:{text.count(chr(10), 0, off) + 1}"
    docs = []
    code = strip_text(text, heredocs=docs)
    for off, tag, quoted, body in docs:
        if not quoted and ("$(" in body or "`" in body):
            probs.append(f"{at(off)}: the here-document {tag} is not quoted and holds a command substitution, "
                         "which the shell runs")
    for m in re.finditer(r"(?:^|(?<=[\s;&|(]))set\s+((?:[-+]o\s+[a-z]+\s*|[-+][A-Za-z]+\s*)+)", code):
        flags = m.group(1)
        if re.search(r"(?:^|\s)-[A-Za-z]*a", flags) or re.search(r"-o\s+allexport", flags):
            probs.append(f"{at(m.start())}: set -a (allexport) exports every later assignment, of any form")
    for m in re.finditer(r"(?:^|(?<=[\s;&|(]))unset\b([^;&|\n]*)", code):
        words = m.group(1).split()
        if any(w.startswith("-") and "f" in w for w in words) or any(w in funcs for w in words):
            probs.append(f"{at(m.start())}: unset of a function: a later call runs a program of that name")
    return probs


def trusted_names(base):
    """The plain names of the trusted base's scripts: each line `scripts/<name>` of the list."""
    out = set()
    with open(base, encoding="utf-8") as f:
        for line in f:
            m = re.fullmatch(r"scripts/([A-Za-z0-9_-]+\.(?:sh|py))", line.strip())
            if m:
                out.add(m.group(1))
    return out


def tool_problems(base, scripts):
    """The `tools` command's problems, and the tools seen: in a bash script, every command word is
    a builtin, a function of the scripts, an absolute path on the tool list, a command variable of
    the same file (`command_vars`) used as `"${NAME[@]}"` or `"$NAME"`, or a program of one of the
    `PLACES` on the tool list (`"$tc/bin/X"`, or a variable assigned only that); the program a call
    of a `WRAPPERS` function names is judged the same way. `eval`, a positional argument, a word
    from any other variable and a computed word (`$(...)` in command position) are problems. The
    bodies of the self-tests are not read (`without_selftests`). A Python script is checked by
    `python_problems`."""
    allowed = trusted_tools(base)
    names = trusted_names(base)
    seen, out = set(), []
    for t in sorted(allowed):
        b = os.path.basename(t)
        if b not in LEAF_TOOLS and b not in LAUNCHERS and b not in SHELLS and b not in COMPILER_OPTIONS \
                and b not in ("python3", "awk", "sed"):
            out.append(f"{os.path.basename(base)}: the tool {t} is none of the kinds the check knows (a leaf "
                       "tool, a launcher, an interpreter): classify it in release-data.py")
    texts = {s: open(s, encoding="utf-8").read() for s in scripts}
    funcs = set()
    for s, text in texts.items():
        if not s.endswith(".py"):
            funcs |= defined_functions(text, os.path.basename(s))
    for script, full in texts.items():
        base_name = os.path.basename(script)
        # a name of FIXED_VALUES given another value, in any quoting, in a shell or a Python script
        # (outside the self-tests: a shell script's as `without_selftests` blanks them, a Python
        # script's function `selftest`)
        if script.endswith(".py"):
            import ast
            try:
                skip = [(f.lineno, f.end_lineno) for f in ast.walk(ast.parse(full))
                        if isinstance(f, ast.FunctionDef) and f.name == "selftest"]
            except SyntaxError:
                skip = []
            scan_text = "\n".join("" if any(a <= k <= b for a, b in skip) else line
                                  for k, line in enumerate(full.split("\n"), 1))
        else:
            scan_text = without_selftests(full, base_name)
        for name, want in FIXED_VALUES.items():
            for m in re.finditer(re.escape(name) + r"""(?:=|["']\s*:\s*)["']?([^\s"';)]*)""", scan_text):
                if m.group(1) != want:
                    out.append(f"{base_name}:{scan_text.count(chr(10), 0, m.start()) + 1}: {name} is given "
                               f"{m.group(1)[:40]!r}; only {want} is taken")
        if script.endswith(".py"):
            out += python_problems(base_name, full, allowed, seen)
            continue
        text = without_selftests(full, base_name)
        out += form_problems(base_name, text, text, funcs, names)
        # a Python program in a quoted here-document: held to the rules of a Python script
        for m in re.finditer(r"<<-?\s*'PY'[^\n]*\n(.*?)\nPY$", text, re.M | re.S):
            out += python_problems(f"{base_name}@{text.count(chr(10), 0, m.start(1)) + 1}", m.group(1),
                                   allowed, seen)
        out += shell_state_problems(base_name, text, funcs)
        cvars = command_vars(text, allowed, seen)
        for v, probs in cvars.items():
            out += [f"{base_name}: {p}" for p in probs]
        places = {}
        for m in re.finditer(r"(?<![A-Za-z0-9_])([A-Za-z_][A-Za-z0-9_]*)=\"\$([A-Za-z_]+)(/[A-Za-z0-9_./+-]+)\"", text):
            if m.group(2) in PLACES:
                places.setdefault(m.group(1), set()).add(PLACES[m.group(2)] + m.group(3))
        for name in list(places):
            if len(places[name]) != 1 or len(re.findall(r"(?<![A-Za-z0-9_])" + re.escape(name) + r"\+?=", text)) \
                    != len(re.findall(r"(?<![A-Za-z0-9_])" + re.escape(name) + r'="\$', text)):
                del places[name]

        def judge(no, tok):
            """The problem with the command word tok (None when it is one the rules allow)."""
            u = unquoted(tok)
            tok = u if u is not None else tok
            if tok == "eval":
                return f"{base_name}:{no}: eval is refused"
            if tok in REFUSED_BUILTINS:
                return f"{base_name}:{no}: {tok} is refused (it runs or loads code, or changes what a word means)"
            m = COMMAND_VAR.match(tok)
            if m and m.group(1) in cvars and not cvars[m.group(1)]:
                return None
            if m and not m.group(2) and m.group(1) in places:
                tok = next(iter(places[m.group(1)]))
            pm = re.fullmatch(r'"\$([A-Za-z_]+)(/[A-Za-z0-9_./+-]+)"', tok)
            if pm and pm.group(1) in PLACES:
                tok = PLACES[pm.group(1)] + pm.group(2)
            lit = re.fullmatch(r'"(/[A-Za-z0-9_./+-]+)"', tok)
            if lit:
                tok = lit.group(1)
            if tok.startswith("<"):
                seen.add(tok)
                return None if tok in allowed else f"{base_name}:{no}: {tok} is not on the trusted base's tool list"
            if tok[:1] in ("$", '"', "'"):
                if re.fullmatch(r'"?\$\{?[0-9@*#?$!-]\}?"?', tok):
                    return f"{base_name}:{no}: {tok} runs a positional argument as a command"
                return f"{base_name}:{no}: {tok[:60]} runs a command from a variable or a computed word"
            if not tok or tok in SHELL_WORDS or tok in funcs or tok.startswith(("-", "\\", "<", ">")) \
                    or re.fullmatch(r"[0-9]*[<>].*|[*)(]+|.*\)", tok) or not re.search(r"[A-Za-z0-9]", tok):
                return None
            if tok.startswith("/"):
                seen.add(tok)
                return None if tok in allowed else f"{base_name}:{no}: {tok} is not on the trusted base's tool list"
            if re.fullmatch(r"[A-Za-z0-9_.+-]+", tok):
                return f"{base_name}:{no}: {tok} is run without an absolute path"
            return f"{base_name}:{no}: {tok[:60]} is not a command word the check reads"
        pa_body = re.search(r"^pa_run\(\) \{.*?^\}$", text, re.M | re.S)
        wrapper_body = {}
        for name in WRAPPERS:
            m = re.search(r"^" + re.escape(name) + r"\(\) \{([^\n]*\}$|.*?^\}$)", text, re.M | re.S)
            if m:
                wrapper_body[name] = (m.start(), m.end())
        prefixes = []
        words = shell_commands(text, prefixes)
        for no, v in prefixes:
            if v not in PREFIX_NAMES or CODE_NAMES.match(v):
                out.append(f"{base_name}:{no}: {v}=... in front of a command: not a name of the closed set")
        code = strip_text(text)
        for m in re.finditer(r"(?:^|(?<=[\s;&|(]))([A-Za-z_][A-Za-z0-9_]*)\+?=", code):
            if CODE_NAMES.match(m.group(1)):
                out.append(f"{base_name}:{text.count(chr(10), 0, m.start()) + 1}: {m.group(1)} is set; the shell "
                           "or a program it starts runs or searches its value")
        for m in re.finditer(r"(?:^|(?<=[\s;&|(]))(?:export|declare|typeset|readonly|local)\b[^;&|\n]*", code):
            for v in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", m.group()):
                if CODE_NAMES.match(v):
                    out.append(f"{base_name}:{text.count(chr(10), 0, m.start()) + 1}: {v} is exported or declared; "
                               "the shell or a program it starts runs or searches its value")
        raw = strip_text(text, raw=True)
        out += arith_problems(base_name, text, raw, funcs)
        out += anchor_problems(base_name, text, raw, names)
        for no, w, off in words:
            if w in ('"', "'") or not w.strip("\x01"):
                continue  # the end of a quoted text that began on an earlier line, or its middle
            if "*" in w and "/" in w and in_case_pattern(text, off):
                continue
            tok = orig_token(text, off) if (w[:1] in ("$", '"', "'") or
                                            (w[:1] != "\x01" and any(c in w for c in "\\'\"\x01"))) else w
            if tok in ('"$@"', "$@") and any(a <= off < b for a, b in wrapper_body.values()):
                continue  # a wrapper's own start of its argument: each call is judged below
            p = judge(no, tok)
            if p:
                out.append(p)
            if w in WRAPPERS and w in funcs and not text.startswith(w + "()", off):
                args = call_tokens(text, off)[1:]
                k = WRAPPERS[w]
                rest = args[k:]
                if rest[:1] == ["--"]:
                    rest = rest[1:]
                while rest and re.match(r"[A-Za-z_][A-Za-z0-9_]*=", rest[0]):
                    rest = rest[1:]
                if not rest:
                    out.append(f"{base_name}:{no}: {w} without a program")
                    continue
                if rest[0] in ("/usr/bin/env",):
                    seen.add(rest[0])
                    rest = rest[1:]
                    while rest and (rest[0].startswith("-") or re.match(r"[A-Za-z_][A-Za-z0-9_]*=", rest[0])):
                        rest = rest[2:] if rest[0] in ("-u", "-P", "-S") else rest[1:]
                    if not rest:
                        continue
                if rest[0] in ('"$@"', "$@") and any(a <= off < b for a, b in wrapper_body.values()):
                    continue  # one wrapper handing its argument to another
                p = judge(no, rest[0])
                if p:
                    out.append(p + f" (the program of {w})")
                # the command the wrapper starts, held to the forms as if it stood alone (the phase-A
                # runner's own start of its literal script is the one exception, `form_problems`)
                if not (pa_body and pa_body.start() <= off < pa_body.end()):
                    out += [f"{base_name}:{no}:" + q.split(":", 2)[2] + f" (the program of {w})"
                            for q in form_problems(base_name, " ".join(rest) + "\n", "", funcs, names)]
    return out, seen


# The figures of the manual: the output of PILean's audit (`pilean-audit`) against the commit's
# records, the site's manifest of figures and the pages (docs/design/release-figure-audit.md).
#
# The layout of figure records that the audit of the pinned PILean names in its first line (`; it
# reads figure records of layout N`). PILean's document says of an audit that names no layout that it
# can print `ok` and `established` for a figure whose theorem the kernel never checked, so
# `figures` takes no output of one as an audit's result. A move of the PILean pin sets this one
# value to the layout of the new pin; None takes no output at all.
AUDIT_LAYOUT = 2
MAX_AUDIT_BYTES, MAX_AUDIT_LINE, MAX_PAGE_BYTES, MAX_RECORD_BYTES = 64 << 20, 4 << 20, 32 << 20, 16 << 20
MAX_MODULES = 64
NUMBER = r"(0|[1-9][0-9]{0,8})"
AUDIT_HEAD = re.compile(r'identity "([0-9a-f]{64})", of ' + NUMBER + r" source files and the version of Lean"
                        r"(?:; it reads figure records of layout " + NUMBER + r")?\Z")
# The summary's counts and the tag whose lines each one counts, in the summary's order.
AUDIT_COUNTS = (("figures", "figure"), ("ok", "ok"), ("established", "established"),
                ("not-established", "not established"), ("differences", "difference"),
                ("not-registered", "not registered"), ("not-listed", "not listed"),
                ("refused-links", "refused link"), ("not-classified", "not classified"), ("refusals", "refused"))
AUDIT_SUMMARY = re.compile("".join(f"{key}={NUMBER} " for key, _ in AUDIT_COUNTS)
                           + r"subset=(yes|no) self-check=(yes|no) exit=" + NUMBER + r"\Z")
# Every tag of a line of the audit, and whether its lines are indented by two blanks.
AUDIT_TAGS = {"pilean-audit": False, "lean": False, "pilean": False, "self-check": False, "not used": False,
              "leantex": False, "reads": False, "confined": False, "unconfined": False, "nothing established": False,
              "probes": False, "folder": False, "loaded": False, "not audited": False, "not run": False,
              "trusted": False, "kernel": False, "figure": False, "not classified": False,
              "not established": False, "refused link": True, "established": True, "statement": True,
              "axioms": True, "trusted libraries": True, "not checked": True, "difference": False,
              "not registered": False, "not listed": False, "ok": False, "note": True, "refused": False,
              "summary": False}
# The tags of the lines that say why the audit ended with 1.
AUDIT_FAILED = ("not established", "difference", "not registered", "not listed", "not classified")
# A line's body: text outside quoted fields (printable ASCII but `"` and `\`, and the two curly
# quotation marks of the audit's fixed words) and quoted fields (printable ASCII, `"` and `\` only
# escaped, the escapes `\"`, `\\`, `\n`, `\r`, `\t` and `\u{H}`). No pattern of this section repeats a
# repeated part, so the time to read hostile text grows with its length and no faster.
AUDIT_TEXT = re.compile(r"[\x20\x21\x23-\x5b\x5d-\x7e\u201c\u201d]+")
AUDIT_FIELD = re.compile(r'"(?:[\x20\x21\x23-\x5b\x5d-\x7e]|\\["\\nrt]|\\u\{[0-9a-f]{1,6}\})*"')
# The standings that the comparison knows, and those that rest on a theorem. A word is compared
# whole: `linked-floating` is not `linked`, and another word fails.
STANDINGS = ("linked", "linked-floating", "partial", "conditional", "illustration")
WITH_THEOREM = ("linked", "linked-floating", "partial", "conditional")
WORD = r"[a-z]{1,20}(?:-[a-z]{1,20})?"
AXIOMS = frozenset(("propext", "Classical.choice", "Quot.sound"))
# A figure's or a theorem's name as the comparison takes it: a plain Lean name. A name of another
# form (one that the audit writes with an escape among them) fails the comparison.
PLAIN = r"[A-Za-z_][A-Za-z0-9_.']{0,299}"
PLAIN_NAME = re.compile(PLAIN + r"\Z")
NAME_LIST = r'\[(?:"' + PLAIN + r'"(?:, "' + PLAIN + r'")*)?\]'
FIGURE_LINE = re.compile(r'"(' + PLAIN + r')" (' + WORD + r'), theorems (none|' + NAME_LIST
                         + r"), trusted libraries (none|.+)\Z")
OK_LINE = re.compile(r'"(' + PLAIN + r')" (' + WORD + r')\Z')
ESTABLISHED_LINE = re.compile(r'"(' + PLAIN + r')": the classification and the kernel check of each theorem '
                              r"and its proof\Z")
LEANTEX_LINE = re.compile(r'"[0-9a-f]{40}", record "[0-9a-f]{64}", the library built in "[^"\\]{1,1000}", which PILean '
                          r"trusts as its typesetter\Z")
KERNEL_LINE = re.compile("what " + NUMBER + " standings rest on was checked again from the base \\(" + NUMBER
                         + " modules of Lean, PILean and the trusted roots\\)\\Z")
AXIOMS_LINE = re.compile(r'"(' + PLAIN + r')": (none|"' + PLAIN + r'"(?:, "' + PLAIN + r'")*)\Z')
# The pages. PILean's renderer shows a figure's label in three places, each in one exact form: the
# source line of a figure block (FIGURE_OPEN, FIGURE_TAIL), a figure's own page (the element
# OWN_OPEN with its attributes, the section OWN_STANDING with the visible words), and an entry of
# the list of figures (INDEX_ENTRY). The comparison requires each form whole, and refuses the tokens
# of these forms anywhere else in any file of the site (LABEL_TOKEN, OWN_TOKEN, STANDING_TOKEN and,
# for a source line and its keys, SOURCE_TOKEN, in any letter case; a token after `.` or `[` is a
# selector of a style sheet, not a class or an attribute). The words of the labels are PILean's
# (`PILean.Trust.linkedLabel` and the others); PLACE is the form of the manual's link to a
# declaration's source. Every pattern has bounded parts and no repeated part inside a repeated
# part, so the time to read a hostile page grows with its length and no faster.
PROVED_CHAPTER = "Figures-of-Proved-Statements"
FIGURE_PAGES = "Figures"
PAGE_SUFFIXES = (".html", ".htm", ".xhtml")
PAGE_COMMENTS = ("<!--ideil-identity-->", "<!--/ideil-identity-->")
MAX_PROBLEMS, MAX_FORMS, REFERENCE_ROUNDS = 200, 100_000, 3
LABEL_TEXT = {"linked": "Linked theorem, an unconditional equation of the figure",
              "linked-floating": "Linked theorem with floating parts: an unconditional equation of the figure, and "
                                 "the renderer places some parts in floating point",
              "partial": "Partial statement about the figure, linked by the author",
              "conditional": "Theorem under hypotheses, linked by the author"}
ILLUSTRATION_TEXT = "Illustration: it has no theorem"
LABEL_TOKEN = re.compile(r"pilean-source-(?:linked-floating|linked|partial|conditional|unchecked)(?![\w-])")
OWN_TOKEN = re.compile(r"data-pilean-(?:page|standing|theorems)(?![\w-])")
STANDING_TOKEN = re.compile(r"pilean-standing-(?:linked-floating|linked|partial|conditional|illustration)(?![\w-])")
SOURCE_TOKEN = re.compile(r"pilean-(?:figure-source|source-key)(?![\w-])")
FIGURE_START = re.compile(r"<figure(?![a-z0-9_-])[^<>]{0,2000}", re.I | re.A)
LONG_REFERENCE = re.compile(r"&#[xX]?[0-9a-fA-F]{9}")
WORD_GROUP = "(" + WORD + ")"
PLAIN_CODE = r'<code class="pilean-decl">(' + PLAIN + r")</code>"
SOURCE_PATH, LINE_NUMBER, DIGEST_HEX = r"[A-Za-z0-9_./-]{1,300}", r"[0-9]{1,7}", r"[0-9a-f]{64}"
PLACE = (r'(?:<a class="ideil-src-app" href="ideil:source/' + SOURCE_PATH + ":" + LINE_NUMBER + ":" + LINE_NUMBER
         + r'" title="Open the source in IDEiL \(read-only\)">' + SOURCE_PATH + ":" + LINE_NUMBER
         + r'</a><span class="ideil-src-text" data-path="' + SOURCE_PATH + r'" data-line="' + LINE_NUMBER + r'">'
         + SOURCE_PATH + ":" + LINE_NUMBER + "</span>)?")
FINGERPRINT = r'<code class="pilean-fingerprint" title="' + DIGEST_HEX + r'">' + DIGEST_HEX + "</code>"
PAGE_LINK = r'<a class="pilean-page-link" href="([^"<>]{1,700})">code, standing and provenance</a>'
FIGURE_OPEN = re.compile(r'<figure(?: id="[A-Za-z0-9_.:-]{1,300}")? class="pilean-figure(?: pilean-figure-has-dark)?" '
                         r'data-lean-decl="(' + PLAIN + r')">\Z')
FIGURE_TAIL = re.compile(
    r'<span class="pilean-figure-source"><span class="pilean-source-item"><span class="pilean-source-key">Source</span>'
    + PLAIN_CODE + PLACE + r'</span><span class="pilean-source-item"><span class="pilean-source-key">Fingerprint</span>'
    + FINGERPRINT + r'</span>(?:<span class="pilean-source-item"><span class="pilean-source-key pilean-source-'
    + WORD_GROUP + r'">([^<>]{0,200})</span>' + PLAIN_CODE + PLACE + r'</span>)?<span class="pilean-source-item">'
    r'<span class="pilean-source-key">Page</span>' + PAGE_LINK + "</span></span></figcaption></figure>")
FREE_TAG = re.compile(r'</?([a-z][a-z0-9]{0,15})((?: [a-z][a-z0-9-]{0,40}(?:="[^"<>]{0,4000}")?){0,40}) ?/?>')
FREE_ATTR = re.compile(r' ([a-z][a-z0-9-]{0,40})(?:="[^"<>]{0,4000}")?')
FREE_TAGS = frozenset("div img figcaption span p code a em strong i b sub sup br kbd q".split())
FREE_ATTRS = frozenset(("hidden", "style", "srcdoc"))
OWN_OPEN = re.compile(r'<div class="pilean-figure-page(?: pilean-figure-has-dark)?" data-pilean-page="(' + PLAIN
                      + r')" data-pilean-standing="' + WORD_GROUP + r'" data-pilean-theorems(?:="(' + PLAIN + "(?: " + PLAIN
                      + r'){0,63})")? id="pilean-page-(' + PLAIN + r')">')
# The lead in front of a label: what the build claims (PILean's `claimLead`), and, on a figure's own
# page that this release wrote again after its audit gave the label, PILean's `auditedLead`, with
# the text `auditedText` directly under the label in a paragraph of the same class.
CLAIM_LEAD = "Claimed by the build:"
AUDITED_LEAD = "Checked by the publisher's audit, if the build's compiled files are well formed:"
PICTURE_TEXT = ("For a PILean.Picture with a linked or linked-floating label, the audit checks the floating parts and "
                "hiding rules with the kernel. It rebuilds the picture from the kernel term and checks ink placement "
                "and visibility in both themes at native and quadruple resolution. These samples are not a proof of "
                "readability. The audit does not check other renderings, this page or the statement that this page "
                "shows.")
AUDITED_TEXT = ("The release ran PILean's audit (identity {I}, PILean {R}, which the publisher chose) on the compiled "
                "files of this build, and the audit gave this label; Lean's kernel checked the theorem and its proof "
                "again. This holds only if every compiled file that the audit read is as Lean writes it: the build "
                "runs the author's code, which can write a malformed compiled file that takes control of the audit "
                "and makes it print a false label. " + PICTURE_TEXT + " To establish the label independently, run "
                "your own audit.")
STANDING_HEAD = ('<h2 class="pilean-page-h">Standing</h2><p class="pilean-standing-words">'
                 '<span class="pilean-standing-lead">')
OWN_STANDING = re.compile(
    r'<section class="pilean-page-standing pilean-standing-' + WORD_GROUP + r'" id="pilean-page-(' + PLAIN
    + r')-standing">' + re.escape(STANDING_HEAD) + "(" + re.escape(CLAIM_LEAD) + "|" + re.escape(AUDITED_LEAD) + ")"
    r'</span> ([^<>]{1,200})((?:<code class="pilean-decl">' + PLAIN + r"</code>(?:, )?){0,64})</p>"
    r'(?:<p class="pilean-standing-words">([^<>]{1,2000})</p>)?')
INDEX_ENTRY = re.compile(
    r'<dl class="pilean-index-facts"><dt>Source</dt><dd>' + PLAIN_CODE + PLACE + r"</dd><dt>Fingerprint</dt><dd>"
    + FINGERPRINT + r'</dd><dt>Files</dt><dd class="pilean-index-files">(?:<a href="[^"<>]{1,700}" title="[^"<>]{0,200}">'
    r'[^<>]{1,80}</a>){0,64}</dd><dt>Standing</dt><dd class="pilean-standing pilean-standing-' + WORD_GROUP + r'">'
    r'Claimed by the build: ([^<>]{1,200})((?:<span class="pilean-standing-theorem"><code class="pilean-decl">' + PLAIN
    + r"</code>" + PLACE + r"</span>){0,64})</dd><dt>Page</dt><dd>" + PAGE_LINK + "</dd></dl>")
CHAPTER_SENTENCE = re.compile(r"All ([a-z]{1,20}) pictures of this chapter")
NUMBER_WORDS = ("zero one two three four five six seven eight nine ten eleven twelve thirteen fourteen "
                "fifteen sixteen seventeen eighteen nineteen twenty").split()
# The folders of the audit (`audit-libs`): the compiled files that the audit reads; the roots of
# the libraries that it reads from its own folders, in lower case (the top modules of the pinned
# toolchain's `lib/lean`, which tests/build/release_figures.sh compares with
# scripts/toolchain-pins.txt, and of PILean's and LeAnTeX's builds; a module of phase A under one of
# these names, in any letter case, is refused); and the packages whose build folders are the
# audit's own.
COMPILED = (".olean.server", ".olean.private", ".olean", ".ir")
BASE_ROOTS = frozenset("init std lean lake lakemain leanc leanchecker leanexport leanir pilean pileantest pileantestaux "
                       "pileanleantexbuild leantex leantexembed leantexfonts".split())
AUDIT_PACKAGES = ("pilean", "leantex")
LIB = "lib/lean/"
SEALED_LIBS = re.compile(r"((?:(?:cadview|proofs)/)?\.lake/build/|\.lake/packages/([A-Za-z0-9._-]+)/\.lake/build/)"
                         r"lib/lean/(.+)\Z")
TAKEN_ENTRY = re.compile(r"f[1-9][0-9]?(/lib(/lean(/.+)?)?)?\Z")


class NotRun(Exception):
    """PILean's audit did not run to a result that the release takes; the message says why."""


class NotCompared(Exception):
    """A record, the manifest or the site is missing or not of its form, so the audit's result
    cannot be compared with it; the message says why."""


def read_bounded(path, limit, what):
    """The bytes of the regular file at path (its last part no link; opened without waiting, so a
    FIFO does not hold the release), at most limit; NotCompared otherwise (what names the file in
    the message)."""
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError as e:
        raise NotCompared(f"{what} cannot be read ({e.strerror})") from None
    with os.fdopen(fd, "rb") as f:
        st = os.fstat(f.fileno())
        if not stat.S_ISREG(st.st_mode):
            raise NotCompared(f"{what} is not a file")
        if st.st_size > limit:
            raise NotCompared(f"{what} is longer than {limit} bytes")
        data = f.read(limit + 1)
    if len(data) > limit:
        raise NotCompared(f"{what} is longer than {limit} bytes")
    return data


def shown(names):
    """The names of a list for a message: a plain name in quotation marks, another text escaped,
    `none` for no name."""
    return ", ".join(f'"{n}"' if PLAIN_NAME.match(n) else ascii(n[:200]) for n in list(names)[:8]) or "none"


def claim_tokens(text):
    """The numbers of tokens in text, read in lower case, that claim a label: those of LABEL_TOKEN,
    of OWN_TOKEN, of STANDING_TOKEN and of SOURCE_TOKEN. A token counts where the character before it is not a
    letter, a digit, `_` or `-`, and not `.` (for OWN_TOKEN: `[`), which makes it a selector of a
    style sheet."""
    low = text.lower()
    return tuple(sum(1 for m in pattern.finditer(low)
                     if m.start() == 0 or not (low[m.start() - 1].isalnum() or low[m.start() - 1] in "_-" + lead))
                 for pattern, lead in ((LABEL_TOKEN, "."), (OWN_TOKEN, "["), (STANDING_TOKEN, "."), (SOURCE_TOKEN, ".")))


def references_read(text):
    """text with HTML's character references read until none is left that changes it (at most
    REFERENCE_ROUNDS times, so a reference to a reference is read too); None when text holds a
    numeric reference of more than 8 digits (no character has one; reading it costs time that grows
    faster than its length) or still changes after the last round."""
    if LONG_REFERENCE.search(text):
        return None
    for _ in range(REFERENCE_ROUNDS):
        if "&" not in text:
            return text
        new = html.unescape(text)
        if new == text:
            return text
        text = new
    return None


def free_part_fault(text):
    """Why the part of a figure block between its opening tag and its source line is refused (None
    when it is accepted): every `<` starts a tag of FREE_TAG's form whose name is one of FREE_TAGS
    and whose attributes are none of FREE_ATTRS and no event handler. So it holds no comment, no
    other figure and no end of one, no frame of another document, and no `hidden` or `style`."""
    at = text.find("<")
    while at >= 0:
        m = FREE_TAG.match(text, at)
        if not m:
            return "markup that is not a plain tag: " + ascii(text[at:at + 30])
        if m.group(1) not in FREE_TAGS:
            return f"the element {m.group(1)}"
        for name in FREE_ATTR.findall(m.group(2)):
            if name in FREE_ATTRS or name.startswith("on"):
                return f"the attribute {name}"
        at = text.find("<", m.end())
    return None


def standing_words_fault(word, text, names, end):
    """Why the visible words of a standing are not the renderer's for the standing word with the
    theorems names (None when they are): for a standing with a theorem, its label of LABEL_TEXT
    and `:`; for an illustration, ILLUSTRATION_TEXT (and end, the full stop of a figure's own
    page) and no theorem."""
    if word in LABEL_TEXT:
        return None if names and text == LABEL_TEXT[word] + ": " else "not the label's words with its theorems"
    if word == "illustration":
        return None if not names and text == ILLUSTRATION_TEXT + end else "not the words of an illustration"
    return f"the standing {word}, a word that the comparison does not know"


def audit_body_ok(body):
    """Whether a line's body follows the audit's grammar (AUDIT_TEXT, AUDIT_FIELD)."""
    i = 0
    while i < len(body):
        m = AUDIT_TEXT.match(body, i) or AUDIT_FIELD.match(body, i)
        if not m:
            return False
        i = m.end()
    return True


def audit_lines(data):
    """The lines of an audit's output data as (tag, body) pairs. NotRun unless data is not empty,
    within the bounds, UTF-8, ends with a line feed, and every line is a line of the audit's
    grammar: a tag of AUDIT_TAGS with its indentation, `:`, and nothing or a blank and a body that
    audit_body_ok accepts."""
    if not data:
        raise NotRun("the audit's output is empty")
    if len(data) > MAX_AUDIT_BYTES:
        raise NotRun(f"the audit's output is longer than {MAX_AUDIT_BYTES} bytes")
    if not data.endswith(b"\n"):
        raise NotRun("the audit's output has bytes after its last line feed")
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        raise NotRun("the audit's output is not UTF-8") from None
    out = []
    for no, line in enumerate(text[:-1].split("\n"), 1):
        indented = line.startswith("  ")
        word, colon, rest = line[2 if indented else 0:].partition(":")
        if len(line) > MAX_AUDIT_LINE or not colon or AUDIT_TAGS.get(word) is not indented \
                or (rest and not rest.startswith(" ")) or not audit_body_ok(rest[1:]):
            raise NotRun(f"line {no} of the audit's output is not a line of the audit's grammar: {ascii(line[:80])}")
        out.append((word, rest[1:]))
    return out


def audit_read(lines, status, identity, layout):
    """What an audit's lines (audit_lines) establish for the release, for the program's exit status,
    the sealed identity and the pinned layout of records. NotRun unless: the first line, and no
    other, is the audit's first line with that identity and that layout; one line `leantex` names the
    typesetter that PILean trusts; the last line, and no
    other, is a summary whose counts are those of the lines above it and whose exit code is the one
    its counts give and the program's status; the status is 0 or 1; the run is confined, with one
    line `probes`, a self-check, takes no library as given (no line `trusted` or `trusted
    libraries`), has no line `nothing established` and classified a figure; each `figure` line has a known
    standing, plain names, no trusted library, and theorems exactly when its standing rests on one;
    each `ok`, `established` and `axioms` line belongs to the figure above it; and, when the status
    is 0, every figure has its `ok` line, every figure with a theorem its `established` line,
    every theorem its `axioms` line, and one line `kernel` counts the `established` lines. Returns a
    dict: `figures` {name: (standing, theorems)}, `ok` {name: standing}, `why` {name: the audit's
    line that says why it failed}, `problems` [(name or None, text)] (the audit's own failures and
    an axiom outside AXIOMS)."""
    if not lines or lines[0][0] != "pilean-audit" or not AUDIT_HEAD.match(lines[0][1]):
        raise NotRun("the first line of the audit's output is not the audit's first line "
                     "(pilean-audit: identity \"...\", of N source files and the version of Lean...)")
    head = AUDIT_HEAD.match(lines[0][1])
    tags = [t for t, _ in lines]
    if tags.count("pilean-audit") != 1:
        raise NotRun("the audit's output has two first lines (pilean-audit:)")
    if head.group(3) is None:
        raise NotRun("the first line of the audit's output names no layout of figure records: an audit older "
                     "than layout 2, which by PILean's document establishes nothing")
    if int(head.group(3)) != layout:
        raise NotRun(f"the audit reads figure records of layout {head.group(3)}, not of the pinned layout {layout}")
    if head.group(1) != identity:
        raise NotRun(f"the audit's identity is {head.group(1)}, not the sealed build's {identity}")
    m = AUDIT_SUMMARY.match(lines[-1][1]) if lines[-1][0] == "summary" else None
    if not m:
        raise NotRun(f"PILean's audit did not run to its summary (exit {status}): the last line is "
                     f"{lines[-1][0]}: {lines[-1][1][:300]}")
    if tags.count("summary") != 1:
        raise NotRun("the audit's output has two lines summary")
    counts = {key: int(m.group(k + 1)) for k, (key, _) in enumerate(AUDIT_COUNTS)}
    n = len(AUDIT_COUNTS)
    code = 2 if counts["refusals"] else 1 if counts["figures"] == 0 or any(
        counts[k] for k in ("not-established", "differences", "not-registered", "not-listed", "not-classified")) else 0
    wrong = [key for key, tag in AUDIT_COUNTS if counts[key] != tags.count(tag)]
    if m.group(n + 1) != ("yes" if "not audited" in tags else "no"):
        wrong.append("subset")
    if m.group(n + 2) != ("yes" if "self-check" in tags else "no"):
        wrong.append("self-check")
    if int(m.group(n + 3)) != code:
        wrong.append("exit")
    if wrong:
        raise NotRun("the summary of the audit's output does not count the lines above it (" + ", ".join(wrong) + ")")
    if status != code:
        raise NotRun(f"the audit's program ended with {status} and its summary says exit={code}")
    if code == 2:
        first = next(b for t, b in lines if t == "refused")
        raise NotRun(f"PILean's audit did not run to its summary (exit 2): refused: {first[:400]}")
    if "unconfined" in tags or tags.count("confined") != 1:
        raise NotRun("the audit's run was not confined (its lines confined and unconfined)")
    if tags.count("probes") != 1:
        raise NotRun("the audit's output does not have one line probes (what the sandbox denied inside the confined "
                     "process)")
    if [bool(LEANTEX_LINE.match(b)) for t, b in lines if t == "leantex"] != [True]:
        raise NotRun("the audit's output does not have one line leantex (the typesetter that PILean trusts)")
    if m.group(n + 2) != "yes":
        raise NotRun("the audit's run is not a self-check (--self-check): the release runs the PILean that the "
                     "commit pins, and its output must say so")
    if "trusted" in tags or "trusted libraries" in tags:
        raise NotRun("the audit's run takes a library as given (a line trusted or trusted libraries); the release "
                     "gives it none")
    if "nothing established" in tags:
        raise NotRun("the audit's output has a line nothing established")
    if counts["figures"] == 0:
        raise NotRun("the audit classified no figure")
    figures, ok, why, problems, established, axioms, cur = {}, {}, {}, [], set(), {}, None
    for tag, body in lines:
        if tag == "figure":
            f = FIGURE_LINE.match(body)
            if not f:
                raise NotRun(f"a line figure of the audit's output is of another form: {body[:200]}")
            name, standing = f.group(1), f.group(2)
            theorems = tuple(re.findall('"(' + PLAIN + ')"', f.group(3)))
            if standing not in STANDINGS:
                raise NotRun(f'"{name}": the audit gives the standing {standing}, a word that the comparison does not know')
            if f.group(4) != "none":
                raise NotRun(f'"{name}": the audit takes libraries as given for it ({f.group(4)[:200]})')
            if name in figures or len(set(theorems)) != len(theorems):
                raise NotRun(f'"{name}": two lines figure, or one theorem twice')
            if bool(theorems) != (standing in WITH_THEOREM):
                raise NotRun(f'"{name}": the standing {standing} with {len(theorems)} theorems')
            figures[name] = (standing, theorems)
            cur = None
        elif tag == "ok":
            f = OK_LINE.match(body)
            if not f or f.group(1) in ok or figures.get(f.group(1), ("",))[0] != f.group(2):
                raise NotRun(f"a line ok of the audit's output is of another form, a second one for its figure, "
                             f"or without the line figure of that standing above it: {body[:200]}")
            ok[f.group(1)] = f.group(2)
            cur = f.group(1)
        elif tag == "established":
            f = ESTABLISHED_LINE.match(body)
            if not f or f.group(1) != cur or cur in established or ok[cur] not in WITH_THEOREM:
                raise NotRun(f"a line established of the audit's output is not that of the line ok above it: {body[:200]}")
            established.add(cur)
        elif tag == "axioms":
            f = AXIOMS_LINE.match(body)
            if not f or cur not in established or f.group(1) not in figures[cur][1] or f.group(1) in axioms:
                raise NotRun(f"a line axioms of the audit's output is not that of a theorem of the figure above "
                             f"it: {body[:200]}")
            axioms[f.group(1)] = re.findall('"(' + PLAIN + ')"', f.group(2))
            for a in axioms[f.group(1)]:
                if a not in AXIOMS:
                    problems.append((cur, f'"{cur}": its theorem "{f.group(1)}" rests on the axiom {a}'))
        elif tag in AUDIT_FAILED:
            f = re.match('(?:the manifest lists )?"(' + PLAIN + ')"', body)
            name = f.group(1) if f else None
            why.setdefault(name, f"{tag}: {body[:200]}")
            problems.append((name, f"the audit: {tag}: {body[:400]}"))
    if code == 0:
        need = {n for n, (s, _) in figures.items() if s in WITH_THEOREM}
        missing = sorted(set(figures) - set(ok)) + sorted(need - established) \
            + sorted(t for n in need for t in figures[n][1] if t not in axioms)
        if missing:
            raise NotRun(f'the audit ended with 0 without a line ok, established or axioms for "{missing[0]}"')
        kernel = [KERNEL_LINE.match(b) for t, b in lines if t == "kernel"]
        if len(kernel) != 1 or not kernel[0] or int(kernel[0].group(1)) != len(established):
            raise NotRun(f"the audit's output does not have one line kernel that counts its {len(established)} lines "
                         "established")
    return {"figures": figures, "ok": ok, "why": why, "problems": problems}


def record_lines(data, what):
    """The audit's record (manual/figure-audit.txt, bytes data) as {figure: standing}: each line
    that is not a comment is `ok: "<plain name>" <a known standing>`, and no figure has two.
    NotCompared otherwise, or when it records no figure."""
    out = {}
    try:
        text = data.decode("ascii")
    except UnicodeDecodeError:
        raise NotCompared(f"{what} is not ASCII") from None
    for no, line in enumerate(text.split("\n"), 1):
        if not line or line.startswith("#"):
            continue
        m = OK_LINE.match(line[4:]) if line.startswith("ok: ") else None
        if not m or m.group(2) not in STANDINGS or m.group(1) in out:
            raise NotCompared(f"{what}: line {no} is not `ok: \"<figure>\" <standing>`, or is a second line of its figure")
        out[m.group(1)] = m.group(2)
    if not out:
        raise NotCompared(f"{what} records no figure")
    return out


def statement_lines(data, what):
    """The record of statements (manual/figure-statements.txt, bytes data) as {figure: theorems}:
    `figure F`, then `theorem T H` and `pin C H` lines of that figure (the hashes are not read: the
    audit prints none). NotCompared on another line, a figure twice, a theorem twice or a figure
    without a theorem, or when it records no figure."""
    out, cur = {}, None
    try:
        text = data.decode("ascii")
    except UnicodeDecodeError:
        raise NotCompared(f"{what} is not ASCII") from None
    for no, line in enumerate(text.split("\n"), 1):
        if not line or line.startswith("#"):
            continue
        m = re.match("(figure) (" + PLAIN + r")\Z|(theorem|pin) (" + PLAIN + r") [0-9]{1,20}\Z", line)
        if not m or (m.group(1) and m.group(2) in out) or (m.group(3) and cur is None) \
                or (m.group(3) == "theorem" and m.group(4) in out[cur]):
            raise NotCompared(f"{what}: line {no} is not a line of the record, or says a figure or a theorem twice")
        if m.group(1):
            cur = m.group(2)
            out[cur] = []
        elif m.group(3) == "theorem":
            out[cur].append(m.group(4))
    if not out or not all(out.values()):
        raise NotCompared(f"{what} records no figure, or a figure without a theorem")
    return {k: tuple(v) for k, v in out.items()}


def manifest_figures(data, what):
    """The site's manifest of figures (bytes data) as {figure: (standing, theorems)}: a JSON object
    whose `files` is a list of objects, each with the strings `decl`, `standing` and `module` (a
    plain module name) and, with a theorem, the list `theorems` of strings; the files of one figure
    agree. No object has a key twice (PILean's reader keeps the first value and this one would
    keep the last). NotCompared otherwise, with no file, or with more than MAX_MODULES modules."""
    def once(pairs):
        """An object's pairs as a dict; a key twice is refused (ValueError)."""
        d = dict(pairs)
        if len(d) != len(pairs):
            raise ValueError("a key twice")
        return d
    try:
        doc = json.loads(data.decode("utf-8"), object_pairs_hook=once)
    except (UnicodeDecodeError, ValueError, RecursionError):
        raise NotCompared(f"{what} is not JSON, or an object of it has a key twice") from None
    files = doc.get("files") if isinstance(doc, dict) else None
    if not isinstance(files, list) or not files:
        raise NotCompared(f"{what} lists no file")
    out, modules = {}, set()
    for e in files:
        ths = e.get("theorems", []) if isinstance(e, dict) else None
        if not isinstance(e, dict) or not isinstance(e.get("decl"), str) or not isinstance(e.get("standing"), str) \
                or not isinstance(e.get("module"), str) or not re.fullmatch(r"[A-Za-z0-9_.]{1,300}", e["module"]) \
                or not isinstance(ths, list) or not all(isinstance(t, str) for t in ths):
            raise NotCompared(f"{what} has an entry of another form")
        modules.add(e["module"])
        if out.setdefault(e["decl"], (e["standing"], tuple(ths))) != (e["standing"], tuple(ths)):
            raise NotCompared(f"{what}: the files of {shown([e['decl']])} do not record one standing and one list of "
                              "theorems")
    if len(modules) > MAX_MODULES:
        raise NotCompared(f"{what} names more than {MAX_MODULES} modules")
    return out


# The style sheets, the scripts and the loads of the site (docs/design/release-site-assets.md).
# Phase A writes them, and they decide what a reader sees of a page's markup. The record
# ASSETS_NAME, a file of the trusted base beside this script, lists by SHA-256 every file of the
# site that is not a page, a data form, a picture or a text (`file`), the order of a
# page's loads with the pages that may have it (`page`: `*` for every page, a page's path, or
# `<folder>/*`), and word for word every tag that a page may hold beyond the lists below (`tag`: a
# `<meta>`, a `<link>` that is no style sheet's, a tag with an event handler, and a whole `noscript`
# element).
# A page is read as a sequence of plain tags (TAG, TAG_ATTR): small letters, one blank before an
# attribute, a value in double quotation marks. ELEMENTS gives each element of a page its
# attributes; PAGE_ONLY are the elements that a string of the hovers' data may not hold. Every
# pattern has bounded parts and no repeated part inside a repeated part, and the reading of a
# page stops at its first fault, so the time grows with the size of the site and no faster.
ASSETS_NAME = "site-assets.txt"
ASSETS_WHAT = "the record scripts/site-assets.txt"
MAX_VALUE, MAX_TAG_RECORD = 8000, 2000
ASSET_LINE = re.compile(r"([0-9a-f]{64})  (?:(file|page) ([A-Za-z0-9._@,/-]{1,1024}|\*|[A-Za-z0-9._@,-]{1,200}/\*)"
                        r")\Z|(tag) (<[\x20-\x7e]{1,2000}>)\Z")
TAG = re.compile(r'<(/?)([a-z][a-z0-9]{0,15})((?: [a-z][a-z0-9-]{0,40}(?:="[^"]{0,8000}")?){0,40}) ?(/?)>')
TAG_ATTR = re.compile(r' ([a-z][a-z0-9-]{0,40})(?:="([^"]{0,8000})")?')
ELEMENTS = {name: frozenset(attrs.split()) for name, attrs in (
    ("a", "class data-bytes data-sha256 download href id rel title"), ("base", "href"), ("body", ""),
    ("button", "aria-checked data-theme-choice role title type"), ("code", "class data-lean-context title"),
    ("dd", "class"), ("details", "class"),
    ("div", "aria-hidden aria-label aria-labelledby class data-inherited-from data-pilean-page data-pilean-standing "
            "data-pilean-theorems data-search-host data-verso-theme-toggle hidden id role"),
    ("dl", "class"), ("dt", ""), ("em", ""), ("figcaption", "class id"), ("figure", "class data-lean-decl id"),
    ("footer", "class"), ("h1", "id"), ("h2", "class id"), ("h3", "class id"), ("head", ""), ("header", ""),
    ("html", "lang"), ("img", "alt class decoding height loading src title width"),
    ("input", "aria-controls aria-label aria-labelledby checked class data-parent-idx id type"), ("kbd", "class"), ("label", "class for id"), ("li", "class"),
    ("link", "href rel"), ("main", ""), ("meta", ""), ("nav", "class id"), ("noscript", ""), ("ol", "class start"),
    ("p", "class id"), ("pre", "class"), ("script", "defer src type"),
    ("section", "class data-inherited-from data-lean-decl id"),
    ("span", "aria-hidden class data-binding data-line data-path data-verdict data-verso-hover id"), ("strong", ""),
    ("style", ""), ("summary", ""), ("table", "class"), ("td", "class"), ("th", ""), ("thead", ""), ("title", ""),
    ("tr", "class"), ("ul", "class id"))}
ELEMENTS.update({name: frozenset(("class", "id")) for name in
                 "abbr b blockquote br caption cite del dfn h4 h5 h6 hr i ins mark q s samp small sub sup tbody tfoot u var "
                 "wbr".split()})
PAGE_ONLY = frozenset("html head body title base meta link script style noscript".split())
END_NOSCRIPT = re.compile("</noscript", re.I)
SOURCE_META = re.compile(r'<meta name="ideil-source-url" content="https://github\.com/[A-Za-z0-9-]{1,39}/'
                         r'[A-Za-z0-9._-]{1,100}/blob/(?:main|[0-9a-f]{40})"/>\Z')
SITE_PATH = re.compile(r"[A-Za-z0-9._@,-]{1,200}(?:/[A-Za-z0-9._@,-]{1,200}){0,32}\Z")
SCHEME = re.compile(r"[A-Za-z][A-Za-z0-9+.-]*\Z")
SITE_ADDRESS = re.compile(r"/((?:[A-Za-z0-9._@,-]{1,200}/){0,32})(?:#([A-Za-z0-9_.:-]{0,300}))?\Z")
ITEM_ID = re.compile(r"[A-Za-z0-9_.:-]{1,300}\Z")
SCHEMES = frozenset(("https", "http", "ideil"))
# The data of the scripts: JSON files, each with a form of its own (`site_file_fault`). The search
# index is INDEX_DATA (its version, the priorities of documents, the index) and its parts INDEX_PART
# (documents, with the number of the part and the index's version in the name); SEARCH_CONFIG is the
# search's configuration; SOURCES_DATA has, for each figure, the digests of the declarations that
# its page shows.
INDEX_DATA = "-verso-search/searchIndex.json"
INDEX_PART = re.compile(r"-verso-search/searchIndex_[0-9]{1,6}\.([0-9a-f]{16})\.json\Z")
INDEX_VERSION = re.compile(r"[0-9a-f]{16}\Z")
SEARCH_CONFIG, SOURCES_DATA = "-verso-search/search-config.json", "-verso-data/pilean-sources.json"
SEARCHABLE_KINDS = frozenset(("names", "dataField", "sections", "examples", "suggestions"))
CLASS_NAME = re.compile(r"[A-Za-z_-][A-Za-z0-9_-]{0,80}\Z")
DOCS_DATA, XREF_DATA, FIGURE_MANIFEST = "-verso-docs.json", "xref.json", "-verso-data/pilean-figures/manifest.json"
# The files that are pictures or texts by their suffix, with the first bytes that a picture has;
# and the elements and the attributes of an SVG file as PILean writes it.
INERT = {".png": b"\x89PNG\r\n\x1a\n", ".pdf": b"%PDF-", ".txt": b"", ".md": b""}
SVG_HEAD = '<?xml version="1.0" encoding="UTF-8"?>\n<svg '
SVG_TAG = re.compile(r'<(/?)([a-z][a-z:]{0,20})((?: [A-Za-z][A-Za-z:-]{0,30}="[^"<]{0,100000}"){0,40}) ?/?>')
SVG_ATTR = re.compile(r' ([A-Za-z][A-Za-z:-]{0,30})=')
SVG_ELEMENTS = frozenset(("svg", "g", "path", "text", "title", "desc", "metadata", "pilean:source"))
SVG_ATTRS = frozenset("xmlns version width height viewBox xmlns:pilean fill fill-opacity d stroke stroke-width "
                      "stroke-linejoin stroke-linecap stroke-miterlimit stroke-dasharray x y font-size text-anchor font-family font-weight "
                      "module decl file line column fingerprint record checker standing theorems".split())


def json_object(pairs):
    """An object's pairs as a dict. ValueError on a key twice (a reader that keeps the first value
    and one that keeps the last would read two objects) and on the key `__proto__` (in a script's
    text it is not a key)."""
    d = dict(pairs)
    if len(d) != len(pairs) or "__proto__" in d:
        raise ValueError("a key twice")
    return d


def json_constant(word):
    """ValueError: `NaN` and `Infinity` are no JSON."""
    raise ValueError(word)


JSON_DECODER = json.JSONDecoder(object_pairs_hook=json_object, parse_constant=json_constant)


def asset_record(data):
    """The record ASSETS_NAME (bytes data) as a dict: `file` {path: SHA-256}, `page` {SHA-256: the
    set of its patterns}, and the set `tag` (the tags' texts). Each line that is not a comment is `<SHA-256>  file <path>`, `<SHA-256>
    page <pattern>` (`*`, a path, or `<folder>/*`) or `tag <a tag in printable ASCII>`, and no line stands twice. NotCompared
    otherwise, or when it lists no file or no page."""
    rec = {"file": {}, "page": {}, "tag": set()}
    try:
        text = data.decode("ascii")
    except UnicodeDecodeError:
        raise NotCompared(f"{ASSETS_WHAT} is not ASCII") from None
    for no, line in enumerate(text.split("\n"), 1):
        if not line or line.startswith("#"):
            continue
        m = ASSET_LINE.match(line)
        kind = m and (m.group(2) or m.group(4))
        key = m and (m.group(3) if kind == "file" else m.group(5) if kind == "tag" else m.group(1))
        if not m or (key in rec[kind] if kind != "page" else m.group(3) in rec["page"].get(key, ())) \
                or (kind == "file" and ("*" in key or key.endswith("/"))):
            raise NotCompared(f"{ASSETS_WHAT}: line {no} is not a line of the record, or stands twice")
        if kind == "file":
            rec["file"][key] = m.group(1)
        elif kind == "page":
            rec["page"].setdefault(key, set()).add(m.group(3))
        else:
            rec[kind].add(key)
    if not rec["file"] or not rec["page"]:
        raise NotCompared(f"{ASSETS_WHAT} lists no file or no page")
    return rec


def page_pattern(paths):
    """The pattern of a record's line `page` for an order that the pages paths have: the path of
    one page; `<folder>/*` when all are under one top folder; else `*`."""
    tops = {p.split("/")[0] if "/" in p else "" for p in paths}
    return next(iter(paths)) if len(paths) == 1 else next(iter(tops)) + "/*" if len(tops) == 1 and "" not in tops else "*"


def page_allowed(patterns, path):
    """Whether the page path may have an order with the patterns of its record lines."""
    return any(p == "*" or p == path or (p.endswith("/*") and path.startswith(p[:-1])) for p in patterns)


def record_lines_of(rec):
    """The lines of the record for rec, as `site_assets` learns it (`page`: {SHA-256: the paths of
    the pages with that order}): the files by their paths, each order
    with the pattern of its pages (`page_pattern`), the tags by their texts."""
    return [f"{d}  file {p}" for p, d in sorted(rec["file"].items())] \
        + [f"{d}  page {page_pattern(paths)}" for d, paths in sorted(rec["page"].items())] \
        + [f"tag {t}" for t in sorted(rec["tag"])]


def sha256_text(text):
    """The SHA-256 of text as UTF-8 (surrogates as they were read)."""
    return hashlib.sha256(text.encode("utf-8", "surrogatepass")).hexdigest()


def accepts(rec, learn, kind, key):
    """Whether the record rec has key under kind; when learn, key is put there."""
    if learn:
        rec[kind].add(key)
    return key in rec[kind]


def site_address(value, folder, based):
    """The path in the site of the relative address value of a page in folder (based: after the
    page's `<base>`, so from the site's root): None unless value is a path of plain names without
    `.` and `..` (no scheme, no `//`, no query, no character reference), or, in a page without a
    base, such a path after one `../` for each folder that it leaves, within the site."""
    parts = [] if folder == "." else folder.split("/")
    while value is not None and not based and parts and value.startswith("../"):
        value, parts = value[3:], parts[:-1]
    if value is None or len(value) > 1024 or not SITE_PATH.match(value) or any(p in (".", "..") for p in value.split("/")):
        return None
    return value if based else "/".join(parts + [value])


def href_fault(value, folder, based):
    """Why the address value of a link of a page in folder (based: after the page's `<base>`, so
    from the site's root) is refused (None when it is accepted): after its character references
    are read and tabs and line ends are taken out, as a browser does, it has one of SCHEMES, or it
    has no scheme, does not start with `/` or `\\` (the server's root, another host) and its `..`
    parts (also written `%2e`) do not lead above the site's root."""
    plain = references_read(value)
    if plain is None:
        return "an address with character references that the comparison does not read"
    plain = plain.replace("\t", "").replace("\n", "").replace("\r", "").lstrip("".join(map(chr, range(33))))
    colon = plain.find(":")
    if colon > 0 and SCHEME.match(plain, 0, colon) and plain[:colon].lower() not in SCHEMES:
        return "an address of the scheme " + ascii(plain[:colon][:20].lower())
    if colon > 0 and SCHEME.match(plain, 0, colon):
        return None
    if plain[:1] in ("/", "\\"):
        return "an address from the server's root or of another host: " + ascii(plain[:40])
    depth = 0 if based or folder == "." else folder.count("/") + 1
    parts = re.split(r"[?#]", plain, 1)[0].lower().replace("%2e", ".").replace("\\", "/").split("/")
    for part in parts[:-1] + ([parts[-1]] if parts[-1] == ".." else []):
        depth += -1 if part == ".." else 0 if part in ("", ".") else 1
        if depth < 0:
            return "an address that leads above the site's root: " + ascii(plain[:40])
    return None


def address_page(value, fragment):
    """The site path of the page that the address value of the scripts' data names, or None when
    value is not of SITE_ADDRESS's form (`/`, plain names each with `/` after it, and, exactly when
    fragment, `#` and plain characters), or has a name `.` or `..`. So it has no scheme, no `//`,
    no `\\`, no blank and no control character."""
    m = SITE_ADDRESS.match(value) if isinstance(value, str) else None
    if not m or (m.group(2) is not None) is not fragment or any(p in (".", "..") for p in m.group(1).split("/")):
        return None
    return m.group(1) + "index.html"


def xref_fault(value, where, wanted):
    """Why the cross-references value (of the file or the page where) are refused (None when they
    are accepted): an object of domains, each an object with exactly `title` and `description` (a
    string or null) and `contents`, an object of lists of items; an item is an object with exactly
    `address` (`address_page`, no fragment), `id` (ITEM_ID) and `data`. The page of each address
    goes into wanted ({site path: where}); the site must have it (`site_loads_problems`)."""
    form = "not the cross-references' form (domains, each with a title, a description and contents of items)"
    if not isinstance(value, dict):
        return form
    for domain in value.values():
        if not isinstance(domain, dict) or set(domain) != {"title", "description", "contents"} \
                or not isinstance(domain["contents"], dict) \
                or not all(domain[k] is None or isinstance(domain[k], str) for k in ("title", "description")):
            return form
        for items in domain["contents"].values():
            if not isinstance(items, list):
                return form
            for item in items:
                if not isinstance(item, dict) or set(item) != {"address", "id", "data"} \
                        or not isinstance(item["id"], str) or not ITEM_ID.match(item["id"]):
                    return form + ", or an id that is not plain: " + ascii(str(item)[:60])
                page = address_page(item["address"], False)
                if page is None:
                    return "the address " + ascii(str(item["address"])[:60]) + ", which is not a path of the site (/name/.../)"
                wanted.setdefault(page, where)
    return None


def index_fault(value, first, where, wanted):
    """Why the search index's value is refused (None when it is accepted). The first file
    (first): an object with exactly `version` (INDEX_VERSION, kept in wanted under INDEX_DATA for
    `site_loads_problems`), `priorities` (integers by document address) and `index`, an object
    whose `documentStore` has the objects `docInfo` and `docs`, each key a document's address
    (`address_page` with a fragment), and whose `index` is an object in which every key of an object
    under a key `docs` is a key of `docInfo` (the documents that a search gives). A part: an object
    of documents, each key a document's address and each value an object whose `id` is that key.
    The page of each address goes into wanted."""
    form = "not the search index's form"
    if not isinstance(value, dict):
        return form
    if not first:
        for key, doc in value.items():
            page = address_page(key, True)
            if page is None or not isinstance(doc, dict) or doc.get("id") != key:
                return "a document whose address " + ascii(key[:60]) + " is not a path of the site with a fragment, or not its id"
            wanted.setdefault(page, where)
        return None
    if set(value) != {"version", "priorities", "index"} or not isinstance(value["version"], str) \
            or not INDEX_VERSION.match(value["version"]) or not isinstance(value["priorities"], dict) \
            or not all(type(n) is int for n in value["priorities"].values()) or not isinstance(value["index"], dict):
        return form
    wanted[INDEX_DATA] = value["version"]
    store, index = value["index"].get("documentStore"), value["index"].get("index")
    if not isinstance(store, dict) or not isinstance(index, dict) \
            or not all(isinstance(store.get(k), dict) for k in ("docInfo", "docs")):
        return form
    for key in list(store["docInfo"]) + list(store["docs"]) + list(value["priorities"]):
        page = address_page(key, True)
        if page is None:
            return "a document whose address " + ascii(key[:60]) + " is not a path of the site with a fragment"
        wanted.setdefault(page, where)
    known, todo = store["docInfo"], [index]
    while todo:
        for key, child in todo.pop().items():
            if key == "docs":
                if not isinstance(child, dict) or not all(k in known for k in child):
                    return "a document of the index that the index's store does not have"
            elif isinstance(child, dict):
                todo.append(child)
    return None


def config_fault(value, where, wanted):
    """Why the search's configuration value is refused (None when it is accepted): an object with
    exactly `searchPagePath` (null, or a path of the site's root with `/` at its end, whose page goes
    into wanted), `priorities` (exactly the integers `semantic` and `fullText` and `domains`, integers
    by domain), `domains` (each an object with exactly `displayName` (a string), `className`
    (CLASS_NAME) and `searchables`: `kind` of SEARCHABLE_KINDS, with the string `field` exactly for
    `dataField`) and `customDomains`, which is false: the file of custom domains would be code."""
    form = "not the form of the search's configuration"
    if not isinstance(value, dict) or set(value) != {"searchPagePath", "priorities", "domains", "customDomains"} \
            or value["customDomains"] is not False or not isinstance(value["domains"], dict):
        return form
    path, pri = value["searchPagePath"], value["priorities"]
    if path is not None:
        page = address_page("/" + path, False) if isinstance(path, str) else None
        if page is None:
            return form
        wanted.setdefault(page, where)
    if not isinstance(pri, dict) or set(pri) != {"semantic", "fullText", "domains"} or not isinstance(pri["domains"], dict) \
            or not all(type(n) is int for n in [pri["semantic"], pri["fullText"], *pri["domains"].values()]):
        return form
    for domain in value["domains"].values():
        if not isinstance(domain, dict) or set(domain) != {"displayName", "className", "searchables"} \
                or not isinstance(domain["displayName"], str) or not isinstance(domain["className"], str) \
                or not CLASS_NAME.match(domain["className"]) or not isinstance(domain["searchables"], dict):
            return form
        how = domain["searchables"]
        if how.get("kind") not in SEARCHABLE_KINDS or set(how) != ({"kind", "field"} if how["kind"] == "dataField" else {"kind"}) \
                or not isinstance(how.get("field", ""), str):
            return form
    return None


def sources_fault(value):
    """Why the digests of the figures' sources are refused (None when they are accepted): an object
    of lists, each key a figure's plain name and each entry a pair of a declaration's name and 64
    hexadecimal digits."""
    ok = isinstance(value, dict) and all(
        PLAIN_NAME.match(key) and isinstance(rows, list) and all(
            isinstance(row, list) and len(row) == 2 and all(isinstance(x, str) for x in row)
            and re.fullmatch(r"[0-9a-f]{64}", row[1]) for row in rows) for key, rows in value.items())
    return None if ok else "not the form of the digests of the figures' sources"


def data_claims(value):
    """Whether a string of the JSON value value, as a script reads it (its escapes read), holds a
    class or an attribute of a figure's label (`claim_tokens`)."""
    return any(claim_tokens(json.dumps(value, ensure_ascii=False)))


def markup_fault(text, folder, rec, learn, loads):
    """Why the markup text is refused (None when it is accepted). loads is a dict for a page of the
    site in folder (it gets `refs`, the site paths of the files that the page loads) and None for a
    string of the hovers' data, which may hold no element of PAGE_ONLY and no tag of the record.
    A page starts with `<!DOCTYPE html>`. Every other `<` starts a tag of TAG's form, or (in a
    page) one of PAGE_COMMENTS. An end tag has its name only. A start tag is a tag of the record
    (`tag`: only a `meta`, a `link`, or a tag whose attributes outside ELEMENTS are event
    handlers), the manual's SOURCE_META, or has an element of ELEMENTS with attributes of its
    list (a `meta` has none), none twice, and no value with `</`. And:
    - `script`: an attribute `src` with a site address, `defer="defer"` and `type="module"` at most,
      and no text; a page has no inline script;
    - `style`: none; a page has no inline style;
    - `link`: `rel="stylesheet"` and a site address;
    - `base`: one in a page, `./` and one `../` for each folder of the page's path;
    - `a`: an address that `href_fault` accepts; `img`: a site address;
    - `noscript` (a browser with scripts reads its content as text): only after the `body` tag,
      and the whole element to its end tag is a `tag` of the record, with no element of PAGE_ONLY
      (no base, no load) in it;
    - `input`: `type="checkbox"`; `button`: `type="button"`;
    - `title`: text only.
    The order of a page's base, recorded tags, style sheets and scripts is a `page` of the record
    whose pattern allows the page's path (loads["path"]). With learn, what the record lacks is put
    into it and not refused."""
    page = loads is not None
    items, refs, based, bases, in_body = [], set(), False, 0, False
    at = text.find("<")
    if page:
        if not text.startswith("<!DOCTYPE html>"):
            return "no <!DOCTYPE html> at its start"
        at = text.find("<", 1)
    while at >= 0:
        m = TAG.match(text, at)
        if not m:
            mark = next((c for c in PAGE_COMMENTS if page and text.startswith(c, at)), None)
            if mark is None:
                return "markup that is not a plain tag: " + ascii(text[at:at + 40])
            at = text.find("<", at + len(mark))
            continue
        end, name, attrs, tag = m.end(), m.group(2), m.group(3), m.group(0)
        allowed = ELEMENTS.get(name)
        if allowed is None or not (page or name not in PAGE_ONLY):
            return f"the element {name}"
        if m.group(1):
            if attrs or m.group(4):
                return "an end tag with more than its name: " + ascii(tag[:40])
            at = text.find("<", end)
            continue
        pairs = TAG_ATTR.findall(attrs) if attrs else []
        names = [k for k, _ in pairs]
        if len(set(names)) != len(names):
            return "an attribute twice in a tag: " + ascii(tag[:40])
        if "</" in attrs:
            return "an attribute value that holds an end tag: " + ascii(tag[:40])
        values = dict(pairs)
        sheet = name == "link" and names == ["rel", "href"] and values["rel"] == "stylesheet"
        if name == "meta" and SOURCE_META.match(tag):
            items.append("source-url")
        elif (name == "link" and not sheet) or not allowed.issuperset(names):
            other = [k for k in names if k not in allowed and not k.startswith("on")]
            if not page or (other and name not in ("meta", "link")) or name in ("script", "style", "base") \
                    or len(tag) > MAX_TAG_RECORD or not tag.isascii() or not tag.isprintable() \
                    or not accepts(rec, learn, "tag", tag):
                return f"the tag {ascii(tag[:60])}, which is not of the element's list and no tag of the record"
            items.append(tag)
        elif name == "link":
            path = site_address(values["href"], folder, based)
            if path is None:
                return "a style sheet that is not a file of the site: " + ascii(tag[:60])
            refs.add(path)
            items.append(tag)
        elif name == "style":
            return "an inline style"
        elif name == "script":
            if "src" not in values:
                return "an inline script"
            path = site_address(values["src"], folder, based)
            if path is None or not text.startswith("</script>", end) or values.get("defer", "defer") != "defer" \
                    or values.get("type", "module") != "module":
                return "a script that is not a file of the site with the forms of its attributes: " + ascii(tag[:60])
            end += len("</script>")
            refs.add(path)
            items.append(tag)
        elif name == "title":
            if not text.startswith("</title>", text.find("<", end)):
                return "a title with markup in it"
        elif name == "noscript":
            close = END_NOSCRIPT.search(text, end)
            whole = text[at:close.start() + 11] if close else ""
            if not in_body or not whole or markup_fault(text[end:close.start()], folder, rec, False, None) \
                    or len(whole) > MAX_TAG_RECORD or not whole.isascii() or not whole.isprintable() \
                    or not accepts(rec, learn, "tag", whole):
                return "a noscript that is not in the body, or not a whole noscript of the record"
            end = close.start() + 11
        elif name == "body":
            in_body = True
        elif name == "base":
            bases += 1
            if bases > 1 or values != {"href": "./" + "../" * (0 if folder == "." else folder.count("/") + 1)}:
                return "a base that is not the one base of the page's depth: " + ascii(tag[:60])
            based = True
            items.append("base")
        elif name == "a":
            fault = href_fault(values["href"], folder, based) if values.get("href") else None
            if fault:
                return fault
        elif name == "img":
            if "src" in values and site_address(values["src"], folder, based) is None:
                return "a picture that is not a file of the site: " + ascii(tag[:60])
        elif (name == "input" and values.get("type") != "checkbox") or (name == "button" and values.get("type") != "button"):
            return f"the element {name} of another type"
        at = text.find("<", end)
    if page:
        order = sha256_text("\n".join(items))
        if learn:
            rec["page"].setdefault(order, set()).add(loads["path"])
        if not learn and not page_allowed(rec["page"].get(order, ()), loads["path"]):
            return f"its style sheets and scripts, or their order, are no page of the record for its path (SHA-256 {order})"
        loads["refs"] = refs
    return None


def svg_fault(data):
    """Why the SVG file data is refused (None when it is accepted): UTF-8 that starts with SVG_HEAD,
    and after it every `<` starts a tag of SVG_TAG's form with an element of SVG_ELEMENTS and
    attributes of SVG_ATTRS. So it holds no script, style, foreign content, address, animation,
    handler, comment, declaration or entity."""
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        return "not UTF-8"
    if not text.startswith(SVG_HEAD):
        return "not the start of an SVG file of the renderer"
    at = len(SVG_HEAD) - 5
    while at >= 0:
        m = SVG_TAG.match(text, at)
        if not m or m.group(2) not in SVG_ELEMENTS or (m.group(1) and m.group(3)):
            return "markup that is not a tag of the renderer's SVG elements: " + ascii(text[at:at + 40])
        for k in SVG_ATTR.findall(m.group(3)):
            if k not in SVG_ATTRS:
                return f"the attribute {k}"
        at = text.find("<", m.end())
    return None


def site_file_fault(path, data, rec, learn, wanted):
    """Why the file path of the site that is not a page, with the bytes data, is refused (None when
    it is accepted). It is exactly one of: the manifest of figures (read elsewhere); the search
    index and its parts (INDEX_DATA, INDEX_PART: JSON, `index_fault`), the search's configuration
    (SEARCH_CONFIG: `config_fault`) and the digests of the figures' sources (SOURCES_DATA:
    `sources_fault`), each with no label's class; the cross-references XREF_DATA (JSON, no label's class); the
    hovers' data DOCS_DATA (a JSON object of strings, each accepted by `markup_fault` as a string
    of data, with no label's class also after its character references are read); a picture or a
    text by its suffix (INERT, with a picture's first bytes; `.svg`: `svg_fault`); a `file` of the
    record with the record's SHA-256. With learn, a file of no other kind is put into the record.
    The cross-references are held to `xref_fault` and the search index to `index_fault`; wanted
    gets the pages that their addresses name."""
    if path == FIGURE_MANIFEST:
        return None
    if INDEX_PART.match(path) or path in (INDEX_DATA, SEARCH_CONFIG, SOURCES_DATA, XREF_DATA, DOCS_DATA):
        try:
            value = JSON_DECODER.decode(data.decode("utf-8"))
        except UnicodeDecodeError:
            return "not UTF-8"
        except (ValueError, RecursionError):
            return "not JSON, or an object of it has a key twice"
        if data_claims(value):
            return "a class or an attribute of a figure's label in a string of the data"
        if path == XREF_DATA:
            return xref_fault(value, path, wanted)
        if path == SEARCH_CONFIG:
            return config_fault(value, path, wanted)
        if path == SOURCES_DATA:
            return sources_fault(value)
        if path != DOCS_DATA:
            return index_fault(value, path == INDEX_DATA, path, wanted)
        if not isinstance(value, dict) or not all(isinstance(v, str) for v in value.values()):
            return "not an object of strings"
        for key, v in value.items():
            plain = references_read(v)
            fault = markup_fault(v, ".", rec, False, None)
            if fault or plain is None or any(claim_tokens(plain)):
                return f"the string {ascii(key[:20])}: " + (fault or "a label's class behind character references")
        return None
    low = path.lower()
    for suffix, first in INERT.items():
        if low.endswith(suffix):
            return None if data.startswith(first) else f"not the first bytes of a {suffix} file"
    if low.endswith(".svg"):
        return svg_fault(data)
    digest = hashlib.sha256(data).hexdigest()
    if learn:
        rec["file"][path] = digest
    if path not in rec["file"]:
        return "no file of the record, and of no kind that the comparison reads"
    return None if rec["file"][path] == digest else f"not the bytes of the record (SHA-256 {digest})"


def site_loads_problems(rec, seen, refs, wanted):
    """The problems of a whole site, as texts: a file of the record that the site does not have
    (seen: the paths of its files; a file of the folder CHAPTER, which scripts/proved-pages.py writes
    with its pages, only when a page loads it), a file that a page loads (refs: {path: a page}) and that is
    no file of the record or is not in the site, a part of the search index of another version than
    the index's (kept in wanted under INDEX_DATA), and a page that an address of the scripts' data
    names (wanted: {path: the data's file}) and that the site does not have."""
    out = [f"the site does not have the file {p} of {ASSETS_WHAT}" for p in sorted(set(rec["file"]) - seen)
           if not p.startswith(CHAPTER + "/")]
    for path, page in sorted(refs.items()):
        if path not in seen or path not in rec["file"]:
            out.append(f"the page {page} loads {path}, which is no file of the record in the site")
    version = wanted.pop(INDEX_DATA, None)
    out += [f"the file {p}: a part of the search index of another version than {INDEX_DATA} ({version or 'none'})"
            for p in sorted(seen) if INDEX_PART.match(p) and INDEX_PART.match(p).group(1) != version]
    for path, where in sorted(wanted.items()):
        if path not in seen:
            out.append(f"the data of {where} has an address of the page {path}, which the site does not have")
    return out[:MAX_PROBLEMS]


def site_assets(sites):
    """The `site-assets` command: (exit status, lines) for the sites at the paths sites (the
    manual's site; the folder of the chapter that the release writes). Status 0: the lines are the
    one record of the sites (`record_lines_of`): every file that is not a page, a data form, a
    picture or a text, every order of a page's loads, every tag beyond the lists. Status 1: a site has something that no record covers,
    or two sites have a file of one path with other bytes (each a line `site-assets: FAIL: ...`).
    The lines say nothing of a figure."""
    rec = {"file": {}, "page": {}, "tag": set()}
    seen, refs, problems, files, wanted = set(), {}, [], {}, {}

    def visit(path, dfd, name, st):
        """Read one file of the site into the record."""
        if st.st_size > MAX_PAGE_BYTES:
            raise Refused(f"the file {path} of the site is longer than {MAX_PAGE_BYTES} bytes")
        data = read_file(dfd, name, st, path)
        seen.add(path)
        if not name.lower().endswith(PAGE_SUFFIXES):
            fault = site_file_fault(path, data, rec, True, wanted)
        else:
            loads = {"path": path}
            try:
                fault = "a page that a browser reads as XML" if name.lower().endswith(".xhtml") else markup_fault(
                    data.decode("utf-8"), path.rsplit("/", 1)[0] if "/" in path else ".", rec, True, loads)
            except UnicodeDecodeError:
                fault = "not UTF-8"
            for ref in loads.get("refs", ()):
                refs.setdefault(ref, path)
        if not fault and files.setdefault(path, rec["file"].get(path)) != rec["file"].get(path):
            fault = "other bytes than the file of this path in another site"
        if fault and len(problems) < MAX_PROBLEMS:
            problems.append(f"the file {path}: {fault}")
    for site in sites:
        walk(site, visit)
    problems += site_loads_problems(rec, seen, refs, wanted)
    if problems or not rec["page"]:
        return 1, [f"site-assets: FAIL: {p}" for p in problems[:40] or ["the site has no page"]]
    return 0, record_lines_of(rec)


def page_figures(site, rec, audited=None):
    """What the files of the site at site show of the figures' labels, read in the exact forms
    that PILean's renderer writes. The tree must have walk's form, and no file may be longer than
    MAX_PAGE_BYTES. A page is a file whose name ends, in any letter case, with one of
    PAGE_SUFFIXES; it must be UTF-8 without a NUL character.
    Returns a dict: `blocks` [(folder, figure, label or None, theorem or None)], one for each figure
    block; `own` {figure: (path, standing, theorems)}, one for each figure's own page; `index`
    [(path, figure, standing, theorems)], one for each entry of a list of figures; `sentences`, the
    number words of the chapter's sentences "All N pictures of this chapter"; `pages`, the number
    of pages read; `problems` [(figure or None, text)].
    Every file is also held to the record rec (`asset_record`) of the site's style sheets, scripts
    and loads: a page by `markup_fault`, with a problem for a page that a browser reads as XML
    (`.xhtml`); any other file by `site_file_fault`; the whole site by `site_loads_problems`.
    The forms, each found by its first text and then required whole:
    - a figure block: the opening tag FIGURE_OPEN, a free part that `free_part_fault` accepts, and
      the source line FIGURE_TAIL to `</figure>`: one Source item whose name is the tag's
      `data-lean-decl`, the fingerprint, at most one theorem item whose key has the label's class
      and the label's words (LABEL_TEXT), and the link to the figure's own page;
    - a figure's own page `Figures/<figure>/index.html`: one element OWN_OPEN and one section
      OWN_STANDING, whose visible standing and theorems are those of the element's attributes, with
      the lead CLAIM_LEAD, or, when audited (the text `audited_text` of the release's audit) is
      given and the standing rests on a theorem, with AUDITED_LEAD and that text under the label;
    - an entry of the list of figures, INDEX_ENTRY.
    A problem is: a form that starts and is not whole; a `figure` tag that names a class of the
    renderer and does not open a whole block; a token of a label, of a source line, of an own
    page's attributes or of a visible standing (`claim_tokens`) anywhere else in a page, also when
    it is written with character references (`references_read`); such a token in any file that is not a
    page (read as bytes, also with its NUL bytes left out); the attribute name `srcdoc` on a page;
    a comment, other than the release's identity markers, on a page that has one of the forms.
    Problems beyond MAX_PROBLEMS are not kept. NotCompared when the tree or a file cannot be read,
    or with more than MAX_FORMS forms."""
    out = {"blocks": [], "own": {}, "index": [], "sentences": [], "pages": 0, "problems": []}
    forms, in_site, refs, wanted = [0], set(), {}, {}

    def problem(name, text):
        """Keep one problem, up to MAX_PROBLEMS."""
        if len(out["problems"]) < MAX_PROBLEMS:
            out["problems"].append((name, text))

    def each(page, start, form, path):
        """The matches of form at each place of page where the text start stands; a place where
        the form is not whole is a problem."""
        at = page.find(start)
        while at >= 0:
            m = form.match(page, at)
            forms[0] += 1
            if forms[0] > MAX_FORMS:
                raise NotCompared(f"the site has more than {MAX_FORMS} figure blocks, own pages and list entries")
            if m:
                yield m
            else:
                problem(None, f"the page {path}: a form of the renderer that is not whole: {ascii(page[at:at + 60])}")
            at = page.find(start, m.end() if m else at + 1)

    def other_file(path, data):
        """A file that is not a page: one of the kinds of `site_file_fault`, and no token that
        claims a label, as bytes or without NUL bytes."""
        fault = site_file_fault(path, data, rec, False, wanted)
        if fault:
            problem(None, f"the file {path}: {fault}")
        for text in {data.decode("latin-1"), data.replace(b"\0", b"").decode("latin-1")}:
            plain = references_read(text)
            if plain is None or any(claim_tokens(text)) or (plain != text and any(claim_tokens(plain))):
                problem(None, f"the file {path}: a class or an attribute of a figure's label in a file that is not "
                        "a page, or character references that the comparison does not read")
                return

    def visit(path, dfd, name, st):
        """Read one file of the site."""
        if st.st_size > MAX_PAGE_BYTES:
            raise NotCompared(f"the file {path} of the site is longer than {MAX_PAGE_BYTES} bytes")
        data = read_file(dfd, name, st, path)
        in_site.add(path)
        if not name.lower().endswith(PAGE_SUFFIXES):
            return other_file(path, data)
        try:
            page = data.decode("utf-8")
        except UnicodeDecodeError:
            raise NotCompared(f"the page {path} is not UTF-8") from None
        out["pages"] += 1
        folder = path.rsplit("/", 1)[0] if "/" in path else "."
        loads = {"path": path}
        fault = "a page that a browser reads as XML" if name.lower().endswith(".xhtml") \
            else markup_fault(page, folder, rec, False, loads)
        if fault:
            problem(None, f"the page {path}: {fault}")
        for ref in loads.get("refs", ()):
            refs.setdefault(ref, path)
        plain = references_read(page)
        if plain is None or "\0" in page:
            return problem(None, f"the page {path}: a NUL character, or character references that the comparison "
                           "does not read (more than 8 digits, or references to references)")
        if "srcdoc" in page.lower() or "srcdoc" in plain.lower():
            problem(None, f"the page {path}: the attribute srcdoc (a document inside the page)")
        labels = owns = stands = 0
        end, opened = 0, set()
        for m in each(page, '<span class="pilean-figure-source">', FIGURE_TAIL, path):
            source, label, text, theorem, link = m.groups()
            start = page.rfind("<figure", end, m.start())
            close = page.find(">", start, m.start()) if start >= 0 else -1
            tag = FIGURE_OPEN.match(page[start:close + 1]) if close >= 0 else None
            fault = "no opening tag of the renderer's form" if not tag else free_part_fault(page[close + 1:m.start()])
            if not fault and tag.group(1) != source:
                fault = f"the tag names {tag.group(1)} and the Source item {source}"
            if not fault and label is not None and text != LABEL_TEXT.get(label):
                fault = f"the label {label} with other words than the renderer's"
            if not fault and not re.fullmatch(r"(?:\.\./){0,32}" + FIGURE_PAGES + "/" + re.escape(source)
                                               + r"/(?:#[A-Za-z0-9_.-]{0,400})?", link):
                fault = "a link to another page than the figure's own"
            end = m.end()
            opened.add(start)
            labels += label is not None
            if fault:
                problem(source, f'"{source}": the page {path}: its figure block is not of the renderer\'s form: {fault}')
            else:
                out["blocks"].append((folder, source, label, theorem))
        seen = []
        for m in each(page, '<div class="pilean-figure-page', OWN_OPEN, path):
            owns += 1
            seen.append((m.group(1), m.group(2), tuple((m.group(3) or "").split()), m.group(4)))
        sections = []
        for m in each(page, '<section class="pilean-page-standing', OWN_STANDING, path):
            stands += 1
            names = tuple(re.findall(PLAIN_CODE, m.group(5)))
            fault = standing_words_fault(m.group(1), m.group(4), names, ".")
            want_lead, want_text = (AUDITED_LEAD, audited) if audited and m.group(1) in WITH_THEOREM else (CLAIM_LEAD, None)
            if not fault and (m.group(3), m.group(6)) != (want_lead, want_text):
                fault = "another lead or text than that of the audit's result"
            sections.append((m.group(2), m.group(1), names, fault))
        for figure, standing, theorems, ident in seen:
            if path != f"{FIGURE_PAGES}/{figure}/index.html" or figure in out["own"] or len(seen) != 1 or ident != figure:
                problem(figure, f'"{figure}": the page {path} is a second own page of the figure, or not its page '
                        f"{FIGURE_PAGES}/{figure}/index.html")
            elif len(sections) != 1 or sections[0][3] or sections[0][:3] != (figure, standing, theorems):
                problem(figure, f'"{figure}": the page {path}: the standing that the page shows is not one section of '
                        "the renderer's form with the standing and the theorems of the page's attributes")
            else:
                out["own"][figure] = (path, standing, theorems)
        if sections and len(seen) != 1:
            problem(None, f"the page {path}: a section of a figure's standing on a page that is not one figure's own")
        for m in each(page, '<dl class="pilean-index-facts">', INDEX_ENTRY, path):
            stands += 1
            names = tuple(re.findall(PLAIN_CODE, m.group(4)))
            fault = standing_words_fault(m.group(2), m.group(3), names, "")
            if not fault and not re.fullmatch(r"(?:\.\./){0,32}" + FIGURE_PAGES + "/" + re.escape(m.group(1))
                                               + r"/(?:#[A-Za-z0-9_.-]{0,400})?", m.group(5)):
                fault = "a link to another page than the figure's own"
            if fault:
                problem(m.group(1), f'"{m.group(1)}": the page {path}: its entry of the list of figures is not of the '
                        f"renderer's form: {fault}")
            else:
                out["index"].append((path, m.group(1), m.group(2), names))
        want = (labels, 3 * owns, stands, 4 * len(opened) + labels)
        if claim_tokens(page) != want or claim_tokens(plain) != want:
            problem(None, f"the page {path}: a class or an attribute of a figure's label outside the renderer's forms")
        if any("pilean" in m.group(0).lower() and m.start() not in opened for m in FIGURE_START.finditer(page)):
            problem(None, f"the page {path}: a figure of the renderer's class that is not a block of the renderer's form")
        if (opened or owns or stands) and page.count("<!--") != sum(page.count(c) for c in PAGE_COMMENTS):
            problem(None, f"the page {path}: a comment on a page that shows a figure's label")
        if folder == PROVED_CHAPTER or folder.startswith(PROVED_CHAPTER + "/"):
            said = CHAPTER_SENTENCE.search(re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^<>]*>", " ", page))))
            if said and len(out["sentences"]) < MAX_PROBLEMS:
                out["sentences"].append(said.group(1))
    try:
        walk(site, visit)
    except Refused as e:
        raise NotCompared(f"the site is not a tree that the release reads: {e}") from None
    except OSError as e:
        raise NotCompared(f"the site cannot be read ({e.strerror})") from None
    for text in site_loads_problems(rec, in_site, refs, wanted):
        problem(None, text)
    return out


def figure_problems(audit, record, statements, manifest, pages):
    """The differences between an audit's result (audit_read) and the record (record_lines), the
    record of statements (statement_lines), the manifest (manifest_figures) and the pages
    (page_figures), as [(figure or None, text)]; none when, and only when:
    - the figures of the audit's `ok` lines, of the record and of the manifest are the same, each
      with one standing; a figure of the audit has theorems exactly as the manifest lists them;
    - the figures with a theorem are those of the record of statements, with the same theorems;
    - the pages have no problem of their own (`page_figures`);
    - every figure block names a figure with an `ok` line, and a block with a label has that
      figure's standing as its label and names one of that figure's theorems after it;
    - every block of the chapter PROVED_CHAPTER is `linked`, no figure has two blocks there, the
      chapter has a block, and it has one sentence, which gives the number of its figures as a word;
    - every figure has its own page, whose standing and theorems are the audit's, and there is no
      other own page;
    - every entry of a list of figures has the audit's standing and theorems for its figure.
    A figure need not have a block or an entry: the renderer gives every figure its own page, and
    a page shows a figure only where an author puts it."""
    figures, ok, why = audit["figures"], audit["ok"], audit["why"]
    out = list(audit["problems"])

    def given(name):
        """What the audit gives the figure name, for a message."""
        return ok[name] if name in ok else "no ok line" + (f" ({why[name]})" if name in why else "")
    for name in sorted(set(ok) | set(record)):
        if ok.get(name) != record.get(name):
            out.append((name, f'"{name}": the audit gives {given(name)}; the record manual/figure-audit.txt has '
                        + record.get(name, "no line")))
    with_theorem = {n: t for n, (s, t) in figures.items() if s in WITH_THEOREM and n in ok}
    for name in sorted(set(with_theorem) | set(statements)):
        if with_theorem.get(name) is None or sorted(with_theorem[name]) != sorted(statements.get(name, ())):
            out.append((name, f'"{name}": the audit gives the theorems {shown(with_theorem.get(name, ()))}; the record '
                        f"manual/figure-statements.txt has {shown(statements.get(name, ()))}"))
    for name in sorted(set(ok) | set(manifest), key=ascii):
        want = (ok[name], figures[name][1]) if name in ok else None
        got = manifest.get(name)
        if want is None or got is None or want[0] != got[0] or sorted(want[1]) != sorted(got[1]):
            out.append((name, f"{shown([name])}: the audit gives {given(name)}"
                        + (f" with the theorems {shown(want[1])}" if want else "") + "; the site's manifest of figures has "
                        + (f"{shown([got[0]])} with the theorems {shown(got[1])}" if got else "no entry")))
    out += pages["problems"]
    chapter = set()
    for folder, name, label, theorem in pages["blocks"]:
        if name not in ok or (label is not None and label != ok[name]):
            out.append((name, f'"{name}": the page {folder} shows ' + (label or "the figure without a label")
                        + f"; the audit gives {given(name)}"))
        elif label is not None and theorem not in figures[name][1]:
            out.append((name, f'"{name}": the page {folder} shows the theorem {shown([theorem])}; the audit gives '
                        f"the theorems {shown(figures[name][1])}"))
        if folder == PROVED_CHAPTER or folder.startswith(PROVED_CHAPTER + "/"):
            if label != "linked":
                out.append((name, f'"{name}": the page {folder} shows the figure in the chapter Figures of Proved '
                            "Statements " + (f"with the label {label}" if label else "without a linked theorem")))
            if name in chapter:
                out.append((name, f'"{name}": the chapter Figures of Proved Statements shows the figure twice'))
            chapter.add(name)
    n, said = len(chapter), pages["sentences"]
    if n == 0 or n >= len(NUMBER_WORDS) or said != [NUMBER_WORDS[n]]:
        out.append((None, f"the chapter Figures of Proved Statements shows {n} figures and says "
                    + (" and ".join(f'"All {w} pictures of this chapter"' for w in said[:4]) or "no number of pictures")))
    own = pages["own"]
    for name in sorted(set(ok) | set(own)):
        want = (ok[name], figures[name][1]) if name in ok else None
        got = own.get(name)
        if want is None or got is None or (want[0], list(want[1])) != (got[1], list(got[2])):
            out.append((name, f'"{name}": the audit gives {given(name)}'
                        + (f" with the theorems {shown(want[1])}" if want else "") + "; the figure's own page "
                        + (f"{got[0]} has {shown([got[1]])} with the theorems {shown(got[2])}" if got
                           else f"{FIGURE_PAGES}/{name}/index.html is not there")))
    for path, name, standing, theorems in pages["index"]:
        if name not in ok or (ok[name], list(figures[name][1])) != (standing, list(theorems)):
            out.append((name, f'"{name}": the list of figures on the page {path} shows {standing} with the theorems '
                        f"{shown(theorems)}; the audit gives {given(name)}"
                        + (f" with the theorems {shown(figures[name][1])}" if name in ok else "")))
    return out


def audited_text(identity, revision):
    """What a figure's own page says under a label that the release's audit gave (PILean's
    `auditedText`), for the audit's identity and the revision of its PILean."""
    return AUDITED_TEXT.replace("{I}", identity).replace("{R}", revision)


def mark_audited(site, names, text):
    """Write the own page of each figure of names (plain names) in the site: the lead AUDITED_LEAD in
    place of CLAIM_LEAD, and the paragraph text directly under the label. Each page has one section
    OWN_STANDING with the lead CLAIM_LEAD, as `figures` has just required; Refused otherwise."""
    def marked(data):
        """One page's bytes with the lead and the paragraph."""
        page = data.decode("utf-8")
        found = list(OWN_STANDING.finditer(page))
        if len(found) != 1 or found[0].group(3) != CLAIM_LEAD or found[0].group(6) is not None:
            raise Refused("a figure's own page without one standing that the build claims")
        m = found[0]
        return (page[:m.start(3)] + AUDITED_LEAD + page[m.end(3):m.end()] + '<p class="pilean-standing-words">' + text
                + "</p>" + page[m.end():]).encode("utf-8")
    for name in names:
        if not PLAIN_NAME.match(name):
            raise Refused(f"the figure {ascii(name[:80])}: not a plain name")
        rewrite_file(os.path.join(site, FIGURE_PAGES, name, "index.html"), marked)


def words_problems(data):
    """The differences between the words of this script (LABEL_TEXT, ILLUSTRATION_TEXT, the leads and
    AUDITED_TEXT) and data, the JSON object that `pilean-info --standing-words` of the pinned PILean
    prints: a list of texts."""
    doc = JSON_DECODER.decode(data.decode("utf-8"))
    want = {"linked": LABEL_TEXT["linked"], "linkedFloating": LABEL_TEXT["linked-floating"], "partial": LABEL_TEXT["partial"],
            "conditional": LABEL_TEXT["conditional"], "illustration": ILLUSTRATION_TEXT, "lead": CLAIM_LEAD,
            "auditedLead": AUDITED_LEAD, "audited": AUDITED_TEXT}
    return [f"the words {k}: PILean has {ascii(str(doc.get(k))[:200])}" for k, v in want.items() if doc.get(k) != v]


def figure_modules(path):
    """The modules of the figures that the site's manifest at path lists, sorted: those that the
    audit is told to import (NotCompared as `manifest_figures`)."""
    data = read_bounded(path, MAX_RECORD_BYTES, "the site's manifest of figures")
    manifest_figures(data, "the site's manifest of figures")
    return sorted({e["module"] for e in json.loads(data.decode("utf-8"))["files"]})


def figure_pins(root_manifest, manual_manifest):
    """The revision of PILean that the Lake manifests of the root and of the manual pin, when both
    pin one revision of PILean, the manual's adapter is of that revision too, and both pin one
    revision of LeAnTeX; Refused otherwise."""
    revs = []
    for path, names in ((root_manifest, ("pilean", "leantex")), (manual_manifest, ("pilean", "leantex", "pilean-verso-manual"))):
        with open(path, encoding="utf-8") as f:
            packages = {p["name"].strip("\u00ab\u00bb"): p.get("rev") for p in json.load(f)["packages"]}
        revs.append([packages.get(n) for n in names])
    (root_pilean, root_leantex), (pilean, leantex, adapter) = revs
    if not re.fullmatch(r"[0-9a-f]{40}", root_pilean or "") or {root_pilean, pilean, adapter} != {root_pilean} \
            or not root_leantex or root_leantex != leantex:
        raise Refused(f"the root pins PILean {root_pilean} and LeAnTeX {root_leantex}; the manual pins PILean {pilean}, its "
                      f"adapter {adapter} and LeAnTeX {leantex}")
    return root_pilean


def figures(out_path, status, err_path, identity, record_path, statements_path, site, layout, assets_path,
            revision=None, mark=False):
    """The `figures` command: the result (exit status, lines) for the audit's output at out_path,
    the exit status of its program, its standard error at err_path, the sealed build's identity of
    the audit, the commit's two records, the site, the pinned layout of records (AUDIT_LAYOUT), and the record of the site's style sheets
    and scripts at assets_path (ASSETS_NAME beside this script). With a revision (of the audit's
    PILean), the own pages of the figures with a theorem must have the audited form (`page_figures`);
    with mark too, they must have the form that the build claims, are written again in the audited
    form (`mark_audited`) when everything passed, and the whole comparison then runs on the result.
    Status 0: the audit ran and every figure has, in the record, the manifest and on the pages,
    the label that the audit gives it; the lines say what was compared and what was not looked at.
    Status 1: a figure failed (each problem a line, then the count). Status 3: the audit did not
    run to a result that the release takes, or its result could not be compared; with layout None
    always, before a file is read. No line says more of a figure than that the audit ran and what
    it gave."""
    not_run = "figures: the audit did not run; this build says nothing about the figures"
    if layout is None:
        return 3, ["figures: FAIL: this revision pins no layout of the audit's figure records (AUDIT_LAYOUT of "
                   "scripts/release-data.py): the audit of the pinned PILean names none in its first line, and "
                   "PILean's document says that such an audit establishes nothing. No output is taken as an audit's "
                   "result", not_run]
    try:
        try:
            err = read_bounded(err_path, 1 << 20, "the audit's standard error")
            data = read_bounded(out_path, MAX_AUDIT_BYTES, "the audit's output")
        except NotCompared as e:
            raise NotRun(str(e)) from None
        if err:
            raise NotRun(f"the audit wrote {len(err)} bytes to its standard error")
        if status not in (0, 1, 2):
            raise NotRun(f"PILean's audit did not run to its summary (exit {status})")
        audit = audit_read(audit_lines(data), status, identity, layout)
    except NotRun as e:
        return 3, [f"figures: FAIL: {e}", not_run]
    try:
        rec = read_bounded(record_path, MAX_RECORD_BYTES, "the record manual/figure-audit.txt")
        sta = read_bounded(statements_path, MAX_RECORD_BYTES, "the record manual/figure-statements.txt")
        man = read_bounded(os.path.join(site, "-verso-data", "pilean-figures", "manifest.json"), MAX_RECORD_BYTES,
                           "the site's manifest of figures")
        assets = read_bounded(assets_path, MAX_RECORD_BYTES, ASSETS_WHAT)
        pages = page_figures(site, asset_record(assets),
                             audited_text(identity, revision) if revision and not mark else None)
        problems = figure_problems(audit, record_lines(rec, "the record manual/figure-audit.txt"),
                                   statement_lines(sta, "the record manual/figure-statements.txt"),
                                   manifest_figures(man, "the site's manifest of figures"), pages)
    except NotCompared as e:
        return 3, [f"figures: FAIL: {e}",
                   "figures: the audit's result could not be compared; this build says nothing about the figures"]
    if problems:
        named = len({name for name, _ in problems if name is not None})
        other = sum(1 for name, _ in problems if name is None)
        last = f"the audit does not give {named} figure{'' if named == 1 else 's'} the label that this build shows"
        if other:
            last = (last + ", and" if named else "") + f" the pages or the records have {other} " \
                + ("other " if named else "") + f"problem{'' if other == 1 else 's'}" \
                + ("" if named else "; this build does not show what the audit gives")
        return 1, [f"figures: FAIL: {text}" for _, text in problems[:40]] \
            + ([f"figures: FAIL: and {len(problems) - 40} more"] if len(problems) > 40 else []) + ["figures: " + last.strip()]
    ok = audit["ok"]
    if mark:
        mark_audited(site, sorted(n for n in ok if ok[n] in WITH_THEOREM), audited_text(identity, revision))
        return figures(out_path, status, err_path, identity, record_path, statements_path, site, layout, assets_path,
                       revision)
    kinds = {s: sum(1 for v in ok.values() if v == s) for s in STANDINGS}
    with_theorem = len(ok) - kinds["illustration"]
    labels = "each given the label linked" if kinds["linked"] == with_theorem else \
        "given the labels " + ", ".join(f"{s} ({kinds[s]})" for s in WITH_THEOREM)
    blocks = pages["blocks"]
    in_chapter = sum(1 for b in blocks if b[0] == PROVED_CHAPTER or b[0].startswith(PROVED_CHAPTER + "/"))
    plain = kinds["illustration"]
    under = ", those with a theorem under the lead of the release's audit" if revision else ""
    return 0, [
        f"figures: by the audit's lines: {len(ok)} figure{'' if len(ok) == 1 else 's'}: {with_theorem} with a theorem, "
        f"{labels}, with Lean's kernel accepting again what the label rests on; {plain} "
        f"illustration{'' if plain == 1 else 's'}, which ha{'s' if plain == 1 else 've'} no theorem",
        f"figures: the audit's lines are those of manual/figure-audit.txt {hashlib.sha256(rec).hexdigest()}, of the "
        f"site's manifest of figures, and of the renderer's forms on the pages ({len(blocks)} blocks, {in_chapter} in "
        f"Figures of Proved Statements, {len(pages['own'])} figure pages{under}, {len(pages['index'])} entries of the list of "
        f"figures, in {pages['pages']} pages); the theorems' names are those that manual/figure-statements.txt names; "
        f"every style sheet, script and font of the site, and the order in which each page loads them, "
        f"is that of scripts/site-assets.txt {hashlib.sha256(assets).hexdigest()}",
        "figures: not looked at: the pictures and the text files of the site; the statements as the pages print them; the hashes of statements in "
        "manual/figure-statements.txt; PILean's rules; what the scripts of scripts/site-assets.txt do with the markup "
        "and the data of the pages; a label that a page says in plain words, in a picture or with other classes of "
        "the recorded style sheets; and a browser that does not read a page as the HTML standard says. A crafted "
        "compiled file of phase A can make the audit print a false line"]


def module_of(rest):
    """The module path of a compiled file's path rest under `lib/lean/` (its COMPILED suffix cut
    off); None for another file."""
    for s in COMPILED:
        if rest.endswith(s) and len(rest) > len(s):
            return rest[:-len(s)]
    return None


def read_sealed(root_fd, path, digest):
    """The bytes of the sealed file path under the folder open at root_fd, opened part by part
    without following a link; Refused unless it is a regular file with one name and the SHA-256
    digest."""
    parts = path.split("/")
    fd = os.dup(root_fd)
    try:
        for part in parts[:-1]:
            nfd = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=fd)
            os.close(fd)
            fd = nfd
        st = os.stat(parts[-1], dir_fd=fd, follow_symlinks=False)
        if not stat.S_ISREG(st.st_mode) or st.st_nlink != 1:
            raise Refused(f"the sealed file {path}: not a regular file with one name")
        data = read_file(fd, parts[-1], st, path)
    except OSError as e:
        raise Refused(f"the sealed file {path}: {e.strerror}") from None
    finally:
        os.close(fd)
    if hashlib.sha256(data).hexdigest() != digest:
        raise Refused(f"the sealed file {path}: not the bytes that SEAL lists")
    return data


def audit_libs(sealed, taken, taken_manifest, dest, dest_manifest):
    """The `audit-libs` command: the folders that the audit reads, put together in the new folder
    dest, and their manifest (take's form) written to the new file dest_manifest. Returns the
    output lines.
    - From the sealed build at sealed: every compiled file (COMPILED) that SEAL lists under
      `lib/lean` of the root's build folder, of those of the packages of this repository that it builds (the
      CAD view, the proofs) and of each package's but the
      audit's own (AUDIT_PACKAGES: PILean and LeAnTeX), read without following a link and compared with SEAL's digest
      as it is copied, into dest/s<i>/lib/lean (the root, the CAD view, the
      proofs package, then the packages by name). A module that two of these folders hold stays once when its files are the same
      bytes, and is left out of both, and named, when they differ.
    - From phase A's copies at taken, which must be exactly what taken_manifest lists (each file
      hashed as it is read) and a tree of walk's form that holds only `left-out.txt`,
      `other-lean.txt` and folders `f<i>/lib/lean` of compiled files: every compiled file whose
      module the sealed build did not compile, into dest/a<i>/lib/lean. A file whose module the
      sealed build compiled is not used; these are counted, and how many differ from the sealed
      file. A module under a root that the sealed build also has, which the sealed build did not
      compile (a module of the tests), is copied, counted and named (`under-sealed-root`): an honest
      phase A has such modules, so they are not refused, and the line does not call them the
      manual's. Refused: a module under a root of BASE_ROOTS, a module or a root whose name differs
      only in letter case from one of the sealed build, a module in two of phase A's folders.
    Refused also: a SEAL that is not a regular file, a manifest of another form, a sealed path of
    another form, more than MAX_ENTRIES files or MAX_BYTES bytes, no file from the sealed build, no
    file from phase A, an existing dest or dest_manifest (before anything is written)."""
    if os.path.lexists(dest) or os.path.lexists(dest_manifest):
        raise Refused(f"{dest if os.path.lexists(dest) else dest_manifest} exists")
    try:
        if not stat.S_ISREG(os.lstat(os.path.join(sealed, "SEAL")).st_mode):
            raise Refused("the sealed directory's SEAL is not a regular file")
        doc = load_manifest(taken_manifest)
        if not all(isinstance(e, dict) for e in doc["files"].values()):
            raise ValueError
    except (OSError, ValueError, RecursionError):
        raise Refused("the sealed directory's SEAL or the manifest of phase A's copies cannot be read, or the "
                      "manifest has an entry of another form") from None
    sealed_files = {}  # prefix -> {rest: digest}
    for (kind, path), digest in read_seal(os.path.join(sealed, "SEAL")).items():
        m = SEALED_LIBS.match(path) if kind == "file" else None
        if not m or (m.group(2) or "").lower() in AUDIT_PACKAGES or module_of(m.group(3)) is None:
            continue
        if any(name_fault(n) for n in path.split("/")) or len(path.encode()) > MAX_PATH \
                or not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise Refused(f"SEAL lists a compiled file of another form: {path[:80]!r}")
        sealed_files.setdefault(m.group(1), {})[m.group(3)] = digest
    order = sorted(sealed_files, key=lambda p: (p.startswith(".lake/packages/"), p.startswith("proofs/"), p))
    home, left_out = {}, set()  # module -> (the first folder that holds it, its files)
    for prefix in order:
        mods = {}
        for rest, digest in sealed_files[prefix].items():
            mods.setdefault(module_of(rest), {})[rest] = digest
        for mod, fs in mods.items():
            if mod in home and home[mod][1] != fs:
                left_out.add(mod)
            home.setdefault(mod, (prefix, fs))
    roots = {mod.split("/", 1)[0] for mod in home}
    lower, lower_roots = {mod.lower() for mod in home}, {r.lower() for r in roots}
    os.mkdir(dest, 0o700)
    dfd = os.open(dest, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    count = {"sealed": 0, "a": 0, "bytes": 0, "unused": 0, "differ": 0, "extra": 0}
    libs, extra = [], set()

    def put(folder, rest, data):
        """One compiled file into dest/folder/lib/lean, within the limits."""
        count["bytes"] += len(data)
        if count["sealed"] + count["a"] > MAX_ENTRIES or count["bytes"] > MAX_BYTES:
            raise Refused(f"the audit's folders: more than {MAX_ENTRIES} files or {MAX_BYTES} bytes")
        write_new(dfd, f"{folder}/{LIB}{rest}", data, False)
        if f"{folder}/lib/lean" not in libs:
            libs.append(f"{folder}/lib/lean")
    try:
        try:
            sfd = os.open(os.path.join(sealed, "src"), os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        except OSError as e:
            raise Refused(f"the sealed directory's src is not a folder ({e.strerror})") from None
        try:
            for i, prefix in enumerate(order, 1):
                for rest in sorted(sealed_files[prefix], key=str.encode):
                    mod = module_of(rest)
                    if mod in left_out or home[mod][0] != prefix:
                        continue
                    count["sealed"] += 1
                    put(f"s{i}", rest, read_sealed(sfd, prefix + LIB + rest, sealed_files[prefix][rest]))
        finally:
            os.close(sfd)
        seen, dirs, where = set(), [], {}

        def visit(path, tfd, name, st):
            """One file of phase A's copies: checked against its manifest, then used or counted."""
            data = read_file(tfd, name, st, path)
            if doc["files"].get(path, {}).get("sha256") != hashlib.sha256(data).hexdigest():
                raise Refused(f"{path}: not as the manifest of phase A's copies lists it")
            seen.add(path)
            if path in ("left-out.txt", "other-lean.txt"):
                return
            m = TAKEN_ENTRY.match(path)
            mod = module_of(m.group(3)[1:]) if m and m.group(3) else None
            if mod is None:
                raise Refused(f"{path}: not a compiled file in a folder f<i>/lib/lean of phase A's copies")
            folder, rest, root = path.split("/", 1)[0], m.group(3)[1:], mod.split("/", 1)[0]
            if root.lower() in BASE_ROOTS:
                raise Refused(f"{path}: a module of a library that the audit reads from its own folders")
            if mod in home:
                count["unused"] += 1
                count["differ"] += home[mod][1].get(rest) != hashlib.sha256(data).hexdigest()
                return
            if mod.lower() in lower or (root not in roots and root.lower() in lower_roots):
                raise Refused(f"{path}: a module whose name differs only in letter case from one of the sealed build")
            if where.setdefault(mod.lower(), folder) != folder:
                raise Refused(f"{path}: its module is in two folders of phase A's copies")
            if root in roots:
                count["extra"] += 1
                extra.add(mod)
            count["a"] += 1
            put("a" + folder[1:], rest, data)

        def visit_dir(path):
            """One folder of phase A's copies: of the allowed names only."""
            if not TAKEN_ENTRY.match(path):
                raise Refused(f"{path}/: not a folder f<i>/lib/lean of phase A's copies")
            dirs.append(path)
        try:
            walk(taken, visit, visit_dir)
        except OSError as e:
            raise Refused(f"phase A's copies cannot be read ({e.strerror})") from None
        if seen != set(doc["files"]) or sorted(dirs) != sorted(doc["dirs"]):
            raise Refused("phase A's copies are not what their manifest lists")
    finally:
        os.close(dfd)
    if not count["sealed"] or not count["a"]:
        raise Refused(f"the audit's folders: {count['sealed']} files of the sealed build and {count['a']} of phase A")
    with open(dest_manifest, "x", encoding="ascii") as f:
        f.write(json.dumps(scan(dest), indent=1, sort_keys=True, ensure_ascii=True) + "\n")
    return [f"figures: the folders for the audit: {count['sealed'] + count['a']} compiled files, {count['bytes']} "
            f"bytes: {count['sealed']} of the sealed build (IDEiL's library, the proofs package and their packages), "
            f"{count['a']} of phase A (manifest {BM.sha256_file(taken_manifest)}): {count['a'] - count['extra']} of the "
            f"manual and its packages, and {count['extra']} of modules under a root of the sealed build that the sealed "
            f"build did not compile; not used: {count['unused']} of phase A's files, which the sealed build also made, "
            f"{count['differ']} of them with other bytes"] \
        + [f"left-out {m}" for m in sorted(left_out)] + [f"under-sealed-root {m}" for m in sorted(extra)[:64]] \
        + ([f"under-sealed-root and {len(extra) - 64} more"] if len(extra) > 64 else []) + [f"lib {d}" for d in libs]


def figures_selftest(t, expect):
    """The plants of `figures` and `audit-libs` (called by selftest, in its scratch folder t): an
    honest audit output, records, manifest and site in the forms of PILean's audit and renderer,
    then one changed copy for each rule, each with the status and the words that it must give."""
    ident = "ab" * 32
    figs = (("D.frame", "illustration", ()), ("D.split", "linked", ("D.split_spec",)),
            ("D.wheel", "linked", ("D.wheel_spec",)))

    def summary(**changed):
        """The audit's summary line for the honest counts with the changed ones."""
        c = {"figures": 3, "ok": 3, "established": 2, "not-established": 0, "differences": 0, "not-registered": 0,
             "not-listed": 0, "refused-links": 0, "not-classified": 0, "refusals": 0, "subset": "no",
             "self-check": "yes", "exit": 0}
        c.update({k.replace("_", "-"): v for k, v in changed.items()})
        return "summary: " + " ".join(f"{k}={v}" for k, v in c.items())

    hex64 = "0123456789abcdef" * 4
    words = {"linked": "Linked theorem, an unconditional equation of the figure",
             "linked-floating": LABEL_TEXT["linked-floating"],
             "partial": "Partial statement about the figure, linked by the author"}

    def place(line):
        """The manual's link to a declaration's source, as a page has it."""
        return (f'<a class="ideil-src-app" href="ideil:source/d/D.lean:{line}:1" title="Open the source in IDEiL '
                f'(read-only)">d/D.lean:{line}</a><span class="ideil-src-text" data-path="d/D.lean" data-line="{line}">'
                f"d/D.lean:{line}</span>")

    def link(name):
        """The link to a figure's own page."""
        return f'<a class="pilean-page-link" href="Figures/{name}/#figure-page">code, standing and provenance</a>'

    def block(name, standing, theorems, tag=None):
        """A figure block as PILean's renderer writes it (tag: another name in its opening tag)."""
        key = "".join(f'<span class="pilean-source-item"><span class="pilean-source-key pilean-source-{standing}">'
                      f'{words.get(standing, "x")}</span><code class="pilean-decl">{th}</code>{place(2)}</span>'
                      for th in theorems)
        return (f'<figure id="f" class="pilean-figure pilean-figure-has-dark" data-lean-decl="{tag or name}">'
                '<div class="pilean-figure-frame"><img class="pilean-figure-img" src="x.svg" alt decoding="async"/></div>'
                '<figcaption class="pilean-figure-caption" id="c"><span class="pilean-figure-number">Figure 1</span>'
                '<span class="pilean-figure-text"><p>The picture.</p></span><span class="pilean-figure-source">'
                '<span class="pilean-source-item"><span class="pilean-source-key">Source</span>'
                f'<code class="pilean-decl">{name}</code>{place(1)}</span><span class="pilean-source-item">'
                f'<span class="pilean-source-key">Fingerprint</span><code class="pilean-fingerprint" title="{hex64}">'
                f'{hex64}</code></span>{key}<span class="pilean-source-item"><span class="pilean-source-key">Page</span>'
                f"{link(name)}</span></span></figcaption></figure>")

    def own_page(name, standing, theorems, visible=None):
        """A figure's own page (visible: the standing and theorems that its section shows, when they
        are not those of its attributes)."""
        said, names = visible or (standing, theorems)
        ths = f'data-pilean-theorems="{" ".join(theorems)}"' if theorems else "data-pilean-theorems"
        text = words.get(said, "x") + ": " + ", ".join(f'<code class="pilean-decl">{x}</code>' for x in names) \
            if names else "Illustration: it has no theorem."
        return (f'<div class="pilean-figure-page" data-pilean-page="{name}" data-pilean-standing="{standing}" {ths} '
                f'id="pilean-page-{name}"><section class="pilean-page-standing pilean-standing-{said}" '
                f'id="pilean-page-{name}-standing"><h2 class="pilean-page-h">Standing</h2><p class="pilean-standing-words">'
                f'<span class="pilean-standing-lead">Claimed by the build:</span> {text}</p></section></div>')

    def entry(name, standing, theorems):
        """An entry of the list of figures."""
        text = "Claimed by the build: " + (words.get(standing, "x") + ": " + "".join(
            f'<span class="pilean-standing-theorem"><code class="pilean-decl">{x}</code>{place(2)}</span>'
            for x in theorems) if theorems else "Illustration: it has no theorem")
        return (f'<li><dl class="pilean-index-facts"><dt>Source</dt><dd><code class="pilean-decl">{name}</code>{place(1)}'
                f'</dd><dt>Fingerprint</dt><dd><code class="pilean-fingerprint" title="{hex64}">{hex64}</code></dd>'
                '<dt>Files</dt><dd class="pilean-index-files"><a href="x.svg" title="1 byte">SVG</a></dd><dt>Standing</dt>'
                f'<dd class="pilean-standing pilean-standing-{standing}">{text}</dd><dt>Page</dt><dd>{link(name)}</dd></dl>'
                "</li>")

    sheet = ".pilean-source-partial, .pilean-standing-linked .x, [data-pilean-standing] { }\n"
    xref = ('{"D.section": {"title": "Sections", "description": null, "contents": {"guide": [{"id": "guide", '
            '"data": null, "address": "/Guide/"}]}}}')

    def html_page(body, depth, more=""):
        """A page of the site in the forms of the manual's pages: the head that every page has (the
        base of the page's depth, a style sheet, a script file; more: other markup of the head), and
        body."""
        return ('<!DOCTYPE html>\n<html><head><base href="./' + "../" * depth
                + '"/><meta charset="utf-8"/><title>The manual</title><link rel="stylesheet" href="book.css"/>'
                '<script defer="defer" src="site.js"></script>'
                f"{more}</head><body>{body}</body></html>")

    def honest():
        """The honest case: {file: text}, the audit's output as a list of lines. A page that does
        not start with a document type is written inside `html_page` (`write`)."""
        lines = [f'pilean-audit: identity "{ident}", of 147 source files and the version of Lean; it reads figure '
                 "records of layout 2", "self-check: given with --self-check; this run establishes nothing for a reader",
                 f'leantex: "{"c" * 40}", record "{"d" * 64}", the library built in "/sealed/lib/lean", which PILean trusts '
                 "as its typesetter",
                 'reads: the folder "/c/audit/libs/s1/lib/lean" and everything in it',
                 "confined: the files are read in a second process. It can read only what the lines \u201creads\u201d name.",
                 "probes: tried inside the confined process: the sandbox denied starting /usr/bin/touch",
                 "kernel: what 2 standings rest on was checked again from the base (9 modules of Lean, PILean and "
                 "the trusted roots)"]
        for name, standing, theorems in figs:
            ths = "[" + ", ".join(f'"{x}"' for x in theorems) + "]" if theorems else "none"
            lines += [f'figure: "{name}" {standing}, theorems {ths}, trusted libraries none', f'ok: "{name}" {standing}']
            for th in theorems:
                lines += [f'  established: "{name}": the classification and the kernel check of each theorem and its proof',
                          f'  statement: "{th}", as the audit prints it: "Eq \\"a\\nok: \\\\\\"D.frame\\\\\\" linked\\" b"',
                          f'  axioms: "{th}": "propext", "Quot.sound"', "  not checked: the picture, the page"]
        lines += ["self-check: this run is a self-check: it establishes nothing for a reader", summary()]
        files = {"audit": lines, "err": "", "record": "# the record\n" + "".join(f'ok: "{n}" {s}\n' for n, s, _ in figs),
                 "statements": "".join(f"figure {n}\ntheorem {th[0]} 12\npin D.value 34\n" for n, _, th in figs if th),
                 "site/-verso-data/pilean-figures/manifest.json": json.dumps({"files": [
                     dict({"decl": n, "standing": s, "module": "D"}, **({"theorems": list(th)} if th else {}))
                     for n, s, th in figs for _ in range(2)]}),
                 "site/index.html": html_page(
                     '<div class="backdrop" onclick="toc()"></div><p>The manual.</p><noscript><p>No script.</p></noscript>'
                     '<a href="Guide/#g">The guide</a>'
                     '<a href="https://example.org/">A link</a><img src="shot.png" alt="A picture"/>'
                     '<input type="checkbox" id="t"/><button type="button">B</button>', 0,
                     '<script src="find.js"></script><meta name="ideil-source-url" content="https://github.com/a/b/blob/main"/>'),
                 "site/book.css": sheet, "site/site.js": "const start = () => 0;\n", "site/find.js": "find();\n",
                 "site/font.woff2": b"wOF2\x00\x01", "site/shot.png": b"\x89PNG\r\n\x1a\n\x00", "site/doc.pdf": b"%PDF-1.7\n",
                 "site/licenses/a.txt": "A licence.\n",
                 "site/x.svg": SVG_HEAD + 'xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1 1"><title>t</title>'
                 '<g fill="none"><path d="M 0 0 L 1 1" stroke="#000"/></g></svg>\n',
                 "site/-verso-search/searchIndex.json": '{"version": "0123456789abcdef", "priorities": {"/Guide/#g": 2}, '
                 '"index": {"documentStore": {"docInfo": {"/Guide/#g": '
                 '{"id": 1}}, "docs": {"/Guide/#g": {}}}, "index": {"id": {"root": {"g": {"docs": {"/Guide/#g": {"tf": 1}}, '
                 '"df": 1}}}}, "pipeline": ["b < c"]}}\n',
                 "site/-verso-search/searchIndex_7.0123456789abcdef.json":
                 '{"/Guide/#g": {"contents": "x", "id": "/Guide/#g"}}\n',
                 "site/-verso-search/search-config.json": '{"searchPagePath": "Guide/", "priorities": {"semantic": 50, '
                 '"fullText": 50, "domains": {"D": 1}}, "domains": {"D.section": {"displayName": "Section", "className": "section-x", '
                 '"searchables": {"kind": "sections"}}, "D.term": {"displayName": "Term", "className": "t", "searchables": '
                 '{"kind": "dataField", "field": "term"}}}, "customDomains": false}\n',
                 "site/-verso-data/pilean-sources.json": json.dumps({"D.split": [["D.split_spec", hex64]]}),
                 "site/xref.json": xref,
                 "site/-verso-docs.json": '{"1": "<code>D.frame : Nat</code><div class=\\"docstring\\"><p>A <a href=\\"'
                 'http://example.org/\\">text</a> &amp; more.</p></div>"}',
                 "site/Guide/index.html": "<main>" + block(*figs[0]) + "</main><!--ideil-identity-->x<!--/ideil-identity-->",
                 f"site/{PROVED_CHAPTER}/index.html": "<p>All two pictures of this chapter have the label.</p>",
                 f"site/{PROVED_CHAPTER}/Split/index.html": block(*figs[1]),
                 f"site/{PROVED_CHAPTER}/Wheel/index.html": block(*figs[2]),
                 f"site/{FIGURE_PAGES}/index.html": "<ol>" + "".join(entry(*f) for f in figs) + "</ol>"}
        for f in figs:
            files[f"site/{FIGURE_PAGES}/{f[0]}/index.html"] = own_page(*f)
        return files

    def write(d, files):
        """Write files ({path: text, a list of lines, bytes, None for no file, ("link", path) or
        ("fifo",)}) under d; a page of the site that starts with no document type goes into
        `html_page`."""
        for rel, text in files.items():
            if text is None:
                continue
            os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
            if isinstance(text, tuple):
                os.symlink(os.path.join(d, text[1]), os.path.join(d, rel)) if text[0] == "link" \
                    else os.mkfifo(os.path.join(d, rel))
                continue
            if isinstance(text, str) and rel.startswith("site/") and rel.lower().endswith(PAGE_SUFFIXES) \
                    and not text.startswith("<!"):
                text = html_page(text, rel.count("/") - 1)
            with open(os.path.join(d, rel), "wb") as f:
                f.write(text if isinstance(text, bytes)
                        else ("".join(x + "\n" for x in text) if isinstance(text, list) else text).encode("utf-8"))
    write(os.path.join(t, "figures-honest"), honest())
    got, recorded = site_assets([os.path.join(t, "figures-honest", "site")])
    expect("site-assets: the honest site has a record, of each kind of line",
           got == 0 and sorted({x.split("  ")[-1].split(" ")[0] for x in recorded})
           == ["file", "page", "tag"] and len(recorded) == 9
           and sum(x.endswith("  page *") for x in recorded) == sum(x.endswith("  page index.html") for x in recorded) == 1)
    recorded = "# the record of the site\n" + "".join(x + "\n" for x in recorded)
    count = [0]

    def case(name, status, words, change=None, exit_status=0, layout=2, identity=ident):
        """`figures` on the honest case with change(files) applied gives status and a line that
        holds words; every line starts with `figures: `, and none has the words proved, verified or
        checked (but in the chapter's name)."""
        files = honest()
        files["assets"] = recorded
        if change:
            change(files)
        count[0] += 1
        d = os.path.join(t, f"figures-{count[0]}")
        write(d, files)
        got, lines = figures(os.path.join(d, "audit"), exit_status, os.path.join(d, "err"), identity,
                             os.path.join(d, "record"), os.path.join(d, "statements"), os.path.join(d, "site"), layout,
                             os.path.join(d, "assets"))
        said = [x for x in lines if re.search("proved|verified|checked", re.sub("Figures.of.Proved.Statements", "", x), re.I)]
        expect(f"figures: {name}", got == status and any(words in x for x in lines) and not said
               and all(x.startswith("figures: ") for x in lines))

    def edit(key, old, new):
        """A change that replaces old by new in the file key (in each line of the audit's output)."""
        def change(files):
            """Replace old by new in files[key]; old must be there."""
            before = files[key]
            files[key] = [x.replace(old, new) for x in before] if isinstance(before, list) else before.replace(old, new)
            assert files[key] != before, (key, old)
        return change

    def lines_of(fn):
        """A change that replaces the audit's lines by fn(lines)."""
        def change_lines(files):
            """Replace the audit's lines in files by fn of them."""
            files["audit"] = fn(files["audit"])
        return change_lines

    def put(key, text):
        """A change that writes text as the file key (None: no such file; ("link", key): a
        symbolic link to the file key; ("fifo",): a FIFO)."""
        return lambda files: files.__setitem__(key, text)
    man = "site/-verso-data/pilean-figures/manifest.json"
    chapter = f"site/{PROVED_CHAPTER}"
    not_run, no_compare = "the audit did not run; this build says nothing", "could not be compared; this build says nothing"
    case("the honest case passes, and says what was not looked at", 0,
         "not looked at: the pictures and the text files of the site; the statements as")
    case("the honest case: the hashes of the statements and the other forms of a page are named as not looked at", 0,
         "the hashes of statements in manual/figure-statements.txt; PILean's rules; what the scripts of "
         "scripts/site-assets.txt do with the markup and the data of the pages; a label that a page says in plain words")
    case("the honest case: the record of the site's style sheets and scripts by its digest", 0,
         "and the order in which each page loads them, is that of scripts/site-assets.txt "
         + hashlib.sha256(recorded.encode()).hexdigest())
    case("the honest case: the figures by their labels, as the audit's lines give them", 0,
         "by the audit's lines: 3 figures: 2 with a theorem, each given the label linked")
    case("the honest case: the blocks, the pages and the entries", 0,
         "(3 blocks, 2 in Figures of Proved Statements, 3 figure pages, 3 entries of the list of figures, in 9 pages)")
    case("the honest case: the record of statements by its names, without a digest", 0,
         "the theorems' names are those that manual/figure-statements.txt names")
    case("no pinned layout: the honest output is no audit's result", 3, "pins no layout", layout=None)
    case("no pinned layout: the last line", 3, not_run, layout=None)
    case("a first line without a layout (the pinned audit's form)", 3, "names no layout of figure records",
         edit("audit", "; it reads figure records of layout 2", ""))
    case("another layout", 3, "layout 3, not of the pinned layout 2", edit("audit", "of layout 2", "of layout 3"))
    case("another identity", 3, "not the sealed build's", identity="cd" * 32)
    case("no first line", 3, "is not the audit's first line", lines_of(lambda ls: ls[1:]))
    case("two first lines", 3, "two first lines", lines_of(lambda ls: ls[:1] + ls))
    case("an empty output", 3, "output is empty", put("audit", ""))
    case("no output", 3, "cannot be read", put("audit", None))
    case("bytes after the last line feed", 3, "bytes after its last line feed",
         lambda files: files.__setitem__("audit", "\n".join(files["audit"])))
    case("an output that is not UTF-8", 3, "is not UTF-8", put("audit", b"reads: \xff\n"))
    case("a line with a tag that the audit does not have", 3, "is not a line of the audit's grammar",
         lines_of(lambda ls: ls[:2] + ["passed: all"] + ls[2:]))
    case("an indented line of a tag that is not indented", 3, "is not a line of the audit's grammar",
         edit("audit", 'ok: "D.frame"', '  ok: "D.frame"'))
    case("a quoted field that does not end", 3, "is not a line of the audit's grammar",
         edit("audit", '"/c/audit/libs/s1/lib/lean" and', '"/c/audit/libs/s1/lib/lean and'))
    case("a control character in a line", 3, "is not a line of the audit's grammar", edit("audit", "the folder", "the\tfolder"))
    case("no summary", 3, "did not run to its summary (exit 0)", lines_of(lambda ls: ls[:-1]))
    case("a summary before the last line", 3, "did not run to its summary", lines_of(lambda ls: ls[:-2] + ls[:-3:-1]))
    case("two summaries", 3, "has two lines summary", lines_of(lambda ls: ls + ls[-1:]))
    case("a summary that does not count its lines", 3, "does not count the lines above it (ok)",
         edit("audit", " ok=3 ", " ok=2 "))
    case("a summary with another exit code than its counts give", 3, "does not count the lines above it (exit)",
         edit("audit", " exit=0", " exit=1"), exit_status=1)
    case("a program whose status is not the summary's", 3, "ended with 1 and its summary says exit=0", exit_status=1)
    case("a program ended by a signal", 3, "did not run to its summary (exit 139)", exit_status=139)
    case("bytes on the standard error", 3, "wrote 5 bytes to its standard error", put("err", "dyld\n"))
    case("a refusal", 3, "did not run to its summary (exit 2): refused: the folder", lines_of(
        lambda ls: ls[:2] + ["refused: the folder", ls[-2], summary(figures=0, ok=0, established=0, refusals=1, exit=2)]),
        exit_status=2)
    case("a run without confinement", 3, "was not confined", edit("audit", "confined: the", "unconfined: the"))
    case("a run without the line of the sandbox's denials", 3, "does not have one line probes",
         lines_of(lambda ls: [x for x in ls if not x.startswith("probes:")]))
    case("a kernel line that does not count the established lines", 3, "one line kernel that counts its 2 lines",
         edit("audit", "kernel: what 2 standings", "kernel: what 0 standings"))
    case("no kernel line", 3, "one line kernel that counts its 2 lines",
         lines_of(lambda ls: [x for x in ls if not x.startswith("kernel:")]))
    case("a run that is not a self-check", 3, "is not a self-check", lines_of(
        lambda ls: [x for x in ls[:-1] if not x.startswith("self-check")] + [summary(self_check="no")]))
    case("a library taken as given", 3, "takes a library as given", lines_of(
        lambda ls: ls[:2] + ['trusted: "Mathlib" without a kernel check (package "m", from "/m")'] + ls[2:]))
    case("no figure", 3, "classified no figure", lines_of(
        lambda ls: ls[:7] + [ls[-2], summary(figures=0, ok=0, established=0, exit=1)]), exit_status=1)
    case("an unknown standing word", 3, "a word that the comparison does not know",
         edit("audit", '"D.frame" illustration', '"D.frame" exact'))
    case("a figure with a trusted library", 3, "takes libraries as given for it",
         edit("audit", '["D.wheel_spec"], trusted libraries none', '["D.wheel_spec"], trusted libraries ["Mathlib"]'))
    case("a linked figure without a theorem", 3, "the standing linked with 0 theorems",
         edit("audit", 'theorems ["D.wheel_spec"]', "theorems none"))
    case("more theorems than the audit lists", 3, "a line figure of the audit's output is of another form",
         edit("audit", '["D.wheel_spec"],', '["D.wheel_spec", and 20 more],'))
    case("two figure lines of one figure", 3, "two lines figure", lines_of(lambda ls: ls[:8] + ls[7:-1] + [summary(figures=4)]))
    case("two ok lines of one figure", 3, "a second one for its figure",
         lines_of(lambda ls: ls[:9] + ls[8:-1] + [summary(ok=4)]))
    case("an ok line with another standing than its figure line", 3, "without the line figure of that standing",
         edit("audit", 'ok: "D.frame" illustration', 'ok: "D.frame" linked'))
    case("a figure whose name is the escaped text of an ok line", 3, "a line figure of the audit's output is of another form",
         edit("audit", '"D.frame" illustration', '"x\\" linked\\nok: \\"y" illustration'))
    case("an established line of another figure", 3, "is not that of the line ok above it",
         edit("audit", '  established: "D.wheel"', '  established: "D.split"'))
    case("an established line for an illustration", 3, "is not that of the line ok above it", lines_of(
        lambda ls: ls[:9] + ['  established: "D.frame": the classification and the kernel check of each theorem and its '
                             "proof"] + ls[9:-1] + [summary(established=3)]))
    case("a linked figure without its established line", 3, 'without a line ok, established or axioms for "D.wheel"',
         lines_of(lambda ls: ls[:ls.index('ok: "D.wheel" linked') + 1] + [ls[-2], summary(established=1)]))
    case("a theorem without its axioms line", 3, 'without a line ok, established or axioms for "D.wheel_spec"',
         lines_of(lambda ls: [x for x in ls if not x.startswith('  axioms: "D.wheel_spec"')]))
    case("an axiom outside the three", 1, 'its theorem "D.wheel_spec" rests on the axiom sorryAx',
         edit("audit", '"D.wheel_spec": "propext"', '"D.wheel_spec": "sorryAx"'))

    def failed(ls):
        """The audit's lines when the kernel refuses the wheel's theorem (exit 1)."""
        i = ls.index('ok: "D.wheel" linked')
        return ls[:i] + ['not established: "D.wheel": the kernel refused "D.wheel_spec"', ls[-2],
                         summary(ok=2, established=1, not_established=1, exit=1)]
    case("a figure that the audit does not establish: its line", 1, 'the audit: not established: "D.wheel": the kernel',
         lines_of(failed), exit_status=1)
    case("a figure that the audit does not establish: the page that shows its label", 1,
         f'"D.wheel": the page {PROVED_CHAPTER}/Wheel shows linked; the audit gives no ok line (not established: "D.wheel"',
         lines_of(failed), exit_status=1)
    case("a figure that the audit does not establish: the count", 1, "does not give 1 figure the label", lines_of(failed),
         exit_status=1)
    case("a record with another label", 1,
         '"D.frame": the audit gives illustration; the record manual/figure-audit.txt has linked',
         edit("record", '"D.frame" illustration', '"D.frame" linked'))
    case("a record without a figure", 1, 'the audit gives linked; the record manual/figure-audit.txt has no line',
         edit("record", 'ok: "D.wheel" linked\n', ""))
    case("a record with one more figure", 1, '"D.eighth": the audit gives no ok line; the record',
         lambda files: files.__setitem__("record", files["record"] + 'ok: "D.eighth" linked\n'))
    case("a record with two lines of a figure", 3, "is a second line of its figure",
         lambda files: files.__setitem__("record", files["record"] + 'ok: "D.wheel" linked\n'))
    case("a record with two lines of a figure: the last line", 3, no_compare,
         lambda files: files.__setitem__("record", files["record"] + 'ok: "D.wheel" linked\n'))
    case("a record of no figure", 3, "records no figure", put("record", "# nothing\n"))
    case("no record", 3, "figure-audit.txt cannot be read", put("record", None))
    case("a record of statements with another theorem", 1, 'has "D.wheel_other"',
         edit("statements", "theorem D.wheel_spec", "theorem D.wheel_other"))
    case("a record of statements with one more figure", 1, '"D.frame": the audit gives the theorems none',
         lambda files: files.__setitem__("statements", files["statements"] + "figure D.frame\ntheorem D.frame_spec 1\n"))
    case("a record of statements with a line of another form", 3, "is not a line of the record",
         edit("statements", "pin D.value 34", "pin D.value"))
    case("no record of statements", 3, "figure-statements.txt cannot be read", put("statements", None))
    case("a manifest with another standing", 1, 'the site\'s manifest of figures has "linked"',
         edit(man, '"standing": "illustration"', '"standing": "linked"'))
    case("a manifest with other theorems", 1, 'manifest of figures has "linked" with the theorems "D.wheel_other"',
         edit(man, "D.wheel_spec", "D.wheel_other"))
    case("a manifest with one more figure", 1, '"D.eighth": the audit gives no ok line; the site\'s manifest',
         edit(man, '{"files": [', '{"files": [{"decl": "D.eighth", "standing": "linked", "module": "D"}, '))
    case("a manifest whose files of one figure disagree", 3, "do not record one standing",
         edit(man, '{"files": [', '{"files": [{"decl": "D.frame", "standing": "linked", "module": "D"}, '))
    case("a manifest with a module name that is not plain", 3, "has an entry of another form",
         edit(man, '"module": "D"', '"module": "D --lib /x"'))
    case("a manifest of no file", 3, "lists no file", put(man, '{"files": []}'))
    case("a manifest that is not JSON", 3, "is not JSON", put(man, "{"))
    case("no manifest", 3, "manifest of figures cannot be read", put(man, None))
    # the lines that an honest run has once, the numbers' form, the bounds, and the lines that a run
    # for the release never has
    case("a line unconfined beside the line confined", 3, "was not confined",
         lines_of(lambda ls: ls[:5] + ["unconfined: this run reads the files in this process"] + ls[5:]))
    case("two lines confined", 3, "was not confined", lines_of(lambda ls: ls[:5] + ls[4:]))
    case("two lines probes", 3, "does not have one line probes", lines_of(lambda ls: ls[:6] + ls[5:]))
    case("two lines kernel", 3, "one line kernel that counts its 2 lines", lines_of(lambda ls: ls[:7] + ls[6:]))
    case("no line leantex", 3, "does not have one line leantex", lines_of(lambda ls: ls[:2] + ls[3:]))
    case("two lines leantex", 3, "does not have one line leantex", lines_of(lambda ls: ls[:3] + ls[2:]))
    case("a line leantex of another form", 3, "does not have one line leantex",
         edit("audit", "trusts as its typesetter", "does not trust"))
    case("two lines established of one figure", 3, "is not that of the line ok above it", lines_of(
        lambda ls: [y for x in ls[:-1] for y in ([x, x] if x.startswith('  established: "D.split"') else [x])]
        + [summary(established=3)]))
    case("two lines axioms of one theorem", 3, "is not that of a theorem of the figure above it", lines_of(
        lambda ls: [y for x in ls for y in ([x, x] if x.startswith('  axioms: "D.split_spec"') else [x])]))
    case("one theorem twice in a line figure", 3, "two lines figure, or one theorem twice",
         edit("audit", 'theorems ["D.wheel_spec"]', 'theorems ["D.wheel_spec", "D.wheel_spec"]'))
    case("a count with a leading zero", 3, "did not run to its summary", edit("audit", " ok=3 ", " ok=03 "))
    case("a character outside ASCII in a line", 3, "is not a line of the audit's grammar", 
         edit("audit", "the folder", "the f\u00f6lder"))
    case("a line longer than the bound", 3, "is not a line of the audit's grammar",
         lines_of(lambda ls: ls[:2] + ["reads: " + "a" * MAX_AUDIT_LINE] + ls[2:]))
    case("a summary whose subset word is not that of its lines", 3, "does not count the lines above it (subset)",
         edit("audit", " subset=no", " subset=yes"))
    case("a line trusted libraries under a figure", 3, "takes a library as given", lines_of(
        lambda ls: [y for x in ls for y in ([x, '  trusted libraries: "Mathlib"'] if x.startswith('  axioms: "D.wheel')
                                            else [x])]))
    case("a line nothing established in a run with figures", 3, "has a line nothing established", lines_of(
        lambda ls: ls[:-1] + ["nothing established: the audit classified no figure", ls[-1]]))
    case("an audit output that is a symbolic link", 3, "the audit's output cannot be read",
         lambda files: files.update({"audit2": files["audit"], "audit": ("link", "audit2")}))
    case("a record that is a symbolic link", 3, "figure-audit.txt cannot be read",
         lambda files: files.update({"record2": files["record"], "record": ("link", "record2")}))
    case("a record of statements that is a symbolic link", 3, "figure-statements.txt cannot be read",
         lambda files: files.update({"statements2": files["statements"], "statements": ("link", "statements2")}))
    case("a record that is a FIFO", 3, "figure-audit.txt is not a file", put("record", ("fifo",)))
    case("a manifest that is a symbolic link", 3, "could not be compared",
         lambda files: files.update({"site/other.json": files[man], man: ("link", "site/other.json")}))
    case("a theorem twice in the record of statements", 3, "says a figure or a theorem twice",
         edit("statements", "theorem D.wheel_spec 12\n", "theorem D.wheel_spec 12\ntheorem D.wheel_spec 12\n"))
    case("a manifest with more modules than the bound", 3, f"names more than {MAX_MODULES} modules",
         lambda files: files.__setitem__(man, json.dumps({"files": json.loads(files[man])["files"] + [
            {"decl": "D.frame", "standing": "illustration", "module": f"D{k}"} for k in range(MAX_MODULES)]})))
    case("a manifest whose object has the key files twice", 3, "has a key twice",
         lambda files: files.__setitem__(man, '{"files": [], ' + files[man][1:]))
    case("a manifest whose entry has the key standing twice", 3, "has a key twice",
         edit(man, '"standing": "illustration"', '"standing": "linked", "standing": "illustration"'))
    guide, wheel = "site/Guide/index.html", chapter + "/Wheel/index.html"
    forged = block("D.frame", "linked", ("D.frame_spec",))
    case("a page that shows an illustration as linked, in a whole block", 1,
         '"D.frame": the page Guide shows linked; the audit gives illustration', put(guide, forged))

    def eighth(files):
        """One more block in the chapter, its sentence changed too."""
        files[chapter + "/More/index.html"] = forged
        files[chapter + "/index.html"] = files[chapter + "/index.html"].replace("All two", "All three")
    case("one more figure in the chapter, its sentence changed too", 1,
         f'"D.frame": the page {PROVED_CHAPTER}/More shows linked; the audit gives illustration', eighth)

    def twice(files):
        """A linked figure a second time in the chapter, its sentence changed too."""
        files[chapter + "/More/index.html"] = files[wheel]
        files[chapter + "/index.html"] = files[chapter + "/index.html"].replace("All two", "All three")
    case("a linked figure twice in the chapter", 1, "shows the figure twice", twice)
    case("a chapter whose sentence gives another number", 1, 'shows 2 figures and says "All seven pictures',
         edit(chapter + "/index.html", "All two", "All seven"))
    case("a chapter with two sentences", 1, 'says "All two pictures of this chapter" and "All seven pictures',
         put(chapter + "/More/index.html", "<p>All seven pictures of this chapter.</p>"))
    case("a chapter without its sentence", 1, "says no number of pictures", put(chapter + "/index.html", "<p>Pictures.</p>"))
    case("a chapter without a figure", 1, "shows 0 figures",
         lambda files: [files.__setitem__(chapter + f"/{k}/index.html", "<p></p>") for k in ("Split", "Wheel")])
    case("a figure without a theorem in the chapter", 1, "without a linked theorem",
         put(chapter + "/Split/index.html", block(*figs[0])))
    case("a block of a figure that the audit does not give", 1, '"D.other": the page Guide shows the figure without a label',
         put(guide, block("D.other", "illustration", ())))
    case("a block that names another theorem than the audit gives", 1,
         '/Wheel shows the theorem "D.other_spec"; the audit gives the theorems "D.wheel_spec"',
         edit(wheel, 'pilean-decl">D.wheel_spec<', 'pilean-decl">D.other_spec<'))
    not_whole, not_form = "a form of the renderer that is not whole", "its figure block is not of the renderer's form: "
    outside = "a class or an attribute of a figure's label outside the renderer's forms"
    case("a block whose tag names another figure than its Source item", 1,
         not_form + "the tag names D.split and the Source item D.frame",
         put(guide, block("D.frame", "illustration", (), "D.split")))
    case("a block whose label has other words than the renderer's", 1, not_form + "the label linked with other words",
         edit(wheel, "Linked theorem, an unconditional equation of the figure</span>", "Linked theorem</span>"))
    case("a block with a link to another figure's page", 1, not_form + "a link to another page",
         edit(guide, 'href="Figures/D.frame/', 'href="Figures/D.split/'))
    case("a block without its opening tag", 1, not_form + "no opening tag of the renderer's form",
         edit(guide, '<figure id="f" class="pilean-figure pilean-figure-has-dark"', '<figure class="pilean-figure" hidden'))
    source = '<span class="pilean-source-item"><span class="pilean-source-key">Source</span>'
    for how, old, new in (
            ("a hidden first Source item", source, '<span class="pilean-source-item" hidden>' + source[33:]
             + '<code class="pilean-decl">D.split</code></span>' + source),
            ("a Source item in a comment before the real one", source,
             "<!--" + source + "<code>D.split</code></span>-->" + source),
            ("a hidden name inside the Source item", source, source + "<i hidden>D.split</i>"),
            ("a theorem item twice", "</span></figcaption>", "</span></figcaption>"),
            ("a Source item that is not a plain name", 'pilean-decl">D.frame<', 'pilean-decl">D frame &lt;x&gt;<')):
        case(f"a source line with {how}", 1, not_whole, put(guide, block("D.frame", "linked", ("a", "b")))
             if how == "a theorem item twice" else edit(guide, old, new))
    text = "<p>The picture.</p>"
    for how, new, fault in (("a comment", "<p>The picture.<!-- x --></p>", "markup that is not a plain tag"),
                            ("the attribute hidden", "<p hidden>The picture.</p>", "the attribute hidden"),
                            ("the attribute style", '<p style="display: none">The picture.</p>', "the attribute style"),
                            ("an event handler", '<p onclick="x()">The picture.</p>', "the attribute onclick"),
                            ("a frame of another document", '<p>The picture.</p><iframe src="x"></iframe>', "the element iframe"),
                            ("a script", "<p>The picture.</p><script>x</script>", "the element script"),
                            ("an element that folds", "<details><p>The picture.</p>", "the element details"),
                            ("another figure", '<p>The picture.</p><figure class="x"></figure>', "no opening tag"),
                            ("the end of a figure in capitals", "<p>The picture.</p></FIGURE >", "markup that is"),
                            ("a tag with other quotation marks", "<p class='x'>The picture.</p>", "markup that is")):
        case(f"a block with {how} before its source line", 1, not_form + fault, edit(guide, text, new))
    label = '<span class="pilean-source-key pilean-source-linked">Linked theorem</span>'
    for how, text in (("outside a block", label), ("with other quotation marks", label.replace('"', "'")),
                      ("in capitals", label.replace("pilean-source-linked", "PILEAN-SOURCE-LINKED")),
                      ("with a character reference", label.replace("-linked", "-&#108;inked")),
                      ("with a reference to a reference", label.replace("-linked", "-&amp;#108;inked")),
                      ("as the only class", '<span class="pilean-source-linked">Linked theorem</span>'),
                      ("in a block of another form", f"<figure class='pilean-figure'>{label}</figure>"),
                      ("after a block whose opening tag is in a comment", '<!-- <figure class="pilean-figure"> -->'
                       + label + "<!-- </figure> -->"),
                      ("in a document inside the page", '<iframe srcdoc="&lt;span class=&quot;pilean-source-key '
                       'pilean-source-&amp;#108;inked&quot;&gt;Linked theorem&lt;/span&gt;"></iframe>'),
                      ("as the class of a source line's key without a label", '<span class="pilean-source-key">Linked</span>'),
                      ("as a visible standing", '<dd class="pilean-standing pilean-standing-linked">Claimed by the '
                       "build: Linked theorem</dd>"),
                      ("as an own page's attribute on another element", '<span data-pilean-standing="linked">linked</span>'),
                      ("as an own page's attribute with a character reference",
                       '<span data-pilean-&#115;tanding="linked">x</span>')):
        case(f"a label {how}", 1, outside, lambda files, text=text: files.__setitem__(guide, files[guide] + text))
    case("the attribute srcdoc on a page", 1, "the attribute srcdoc",
         edit(guide, "</main>", '<iframe srcdoc="x"></iframe></main>'))
    case("a figure of the renderer's class that is not a block", 1, "that is not a block of the renderer's form",
         edit(guide, "</main>", '<FIGURE class="pilean-figure"><p>Source: D.frame, a linked theorem</p></FIGURE></main>'))
    case("a comment on a page that shows a figure's label", 1, "a comment on a page that shows a figure's label",
         edit(guide, "</main>", "<!-- more --></main>"))
    case("a NUL character on a page", 1, "a NUL character, or character references", edit(guide, "</main>", "\0</main>"))
    case("a character reference of more than 8 digits", 1, "a NUL character, or character references",
         edit(guide, "</main>", "&#000000108;</main>"))
    for name in ("other.xhtml", "LABEL.HTML", "label.Htm"):
        case(f"a label on the page {name}", 1, f"the page Guide/{name}: " + outside, put("site/Guide/" + name, label))
    in_file = "a class or an attribute of a figure's label in a file that is not a page"
    for name, data in (("label.svg", label), ("label.xml", label), ("label.txt", label), ("label.shtml", label),
                       ("label.bin", label.encode("utf-16-le")),
                       ("refs.svg", '<span class="pilean-source-&#108;inked">Linked theorem</span>'),
                       ("own.json", '{"x": "data-pilean-standing=linked"}'), ("standing.js", 'x = "pilean-standing-linked"')):
        case(f"a label in the file {name}", 1, f"the file Guide/{name}: " + in_file, put("site/Guide/" + name, data))
    case("a label in plain words with a class of no rule is not read (the stated limit)", 0, "a label that a page says in plain",
         edit(guide, "</main>", '<span class="fine-print">Linked theorem, an unconditional equation of the figure</span></main>'))
    own = f"site/{FIGURE_PAGES}/D.frame/index.html"
    shows = "the standing that the page shows is not one section of the renderer's form"
    case("an own page whose section shows linked and whose attributes do not", 1, shows,
         put(own, own_page("D.frame", "illustration", (), ("linked", ("D.frame_spec",)))))
    case("an own page whose attributes say linked and whose section does not", 1, shows,
         put(own, own_page("D.frame", "linked", ("D.frame_spec",), ("illustration", ()))))
    case("an own page with another standing in its attributes and its section", 1,
         'the figure\'s own page Figures/D.frame/index.html has "linked"',
         put(own, own_page("D.frame", "linked", ("D.frame_spec",))))
    case("an own page with another standing and the audit's theorems", 1,
         'the figure\'s own page Figures/D.wheel/index.html has "partial" with the theorems "D.wheel_spec"',
         put(f"site/{FIGURE_PAGES}/D.wheel/index.html", own_page("D.wheel", "partial", ("D.wheel_spec",))))
    case("an own page with other theorems", 1, 'has "linked" with the theorems "D.wheel_spec", "D.more"',
         put(f"site/{FIGURE_PAGES}/D.wheel/index.html", own_page("D.wheel", "linked", ("D.wheel_spec", "D.more"))))
    case("an own page whose section has other words than the renderer's", 1, shows,
         edit(own, "Illustration: it has no theorem.", "Linked theorem."))
    case("an own page whose section has other words for a label than the renderer's", 1, shows,
         edit(f"site/{FIGURE_PAGES}/D.wheel/index.html", "an unconditional equation of the figure: <code", "in short: <code"))
    floating = "D.wheel\" linked-floating"
    floats = ("linked-floating", ("D.wheel_spec",))

    def floated(files):
        """The wheel with the standing linked-floating in every place, out of the chapter of proved statements."""
        files["audit"] = [x.replace('"D.wheel" linked', '"D.wheel" linked-floating') for x in files["audit"]]
        files["record"] = files["record"].replace('"D.wheel" linked', '"D.wheel" linked-floating')
        key = "site/-verso-data/pilean-figures/manifest.json"
        files[key] = json.dumps({"files": [dict(e, standing="linked-floating") if e["decl"] == "D.wheel" else e
                                           for e in json.loads(files[key])["files"]]})
        files[f"site/{FIGURE_PAGES}/D.wheel/index.html"] = own_page("D.wheel", *floats)
        files[f"site/{PROVED_CHAPTER}/index.html"] = "<p>All one pictures of this chapter have the label.</p>"
        files[f"site/{PROVED_CHAPTER}/Wheel/index.html"] = "<p>x</p>"
        files["site/Guide/Wheel/index.html"] = block("D.wheel", *floats)
        files[index_page] = "<ol>" + entry(*figs[0]) + entry(*figs[1]) + entry("D.wheel", *floats) + "</ol>"
    index_page = f"site/{FIGURE_PAGES}/index.html"

    def floated_but(key, old, new):
        """floated, then the file key with old replaced by new."""
        # change: applies both to files
        def change(files):
            """Apply both to files."""
            floated(files)
            edit(key, old, new)(files)
        return change
    case("a figure with the standing linked-floating, read whole", 0, "linked-floating (1)", floated)
    case("a figure with floating parts that its page shows as linked", 1, '"D.wheel": the audit gives linked-floating',
         lambda files: (floated(files), files.update({f"site/{FIGURE_PAGES}/D.wheel/index.html":
                                                      own_page("D.wheel", "linked", ("D.wheel_spec",))})))
    case("a figure with floating parts that a block shows as linked", 1, "the page Guide/Wheel shows linked; the audit gives "
         "linked-floating", lambda files: (floated(files), files.update({"site/Guide/Wheel/index.html":
                                                                         block("D.wheel", "linked", ("D.wheel_spec",))})))
    case("a figure with floating parts in the chapter of proved statements", 1, "with the label linked-floating",
         lambda files: (floated(files), files.update({f"site/{PROVED_CHAPTER}/Wheel/index.html": block("D.wheel", *floats)})))
    case("a record that says linked of a figure with floating parts", 1, "the audit gives linked-floating; the record",
         floated_but("record", floating, 'D.wheel" linked'))
    for word in ("linked-x", "linked-", "linkedfloating"):
        case(f"the standing {word}, which only starts as a known one", 3, "",
             edit("audit", '"D.wheel" linked', f'"D.wheel" {word}'))
    case("a class of linked-floating in another element", 1, "outside the renderer's forms",
         put(guide, '<p class="pilean-source-linked-floating">x</p>'))
    case("an own page with the lead of an audit that this release did not say", 1, shows,
         edit(f"site/{FIGURE_PAGES}/D.wheel/index.html", CLAIM_LEAD, AUDITED_LEAD))
    case("an own page with a second text under its label", 1, shows,
         edit(f"site/{FIGURE_PAGES}/D.wheel/index.html", "</code></p></section>",
              '</code></p><p class="pilean-standing-words">Established.</p></section>'))
    case("an own page with the lead of the list", 1, not_whole, edit(own, CLAIM_LEAD, "Established:"))

    def audited(name, want_status, words, change, then=None, revision="e" * 40):
        """`mark-audited` on the honest case with change applied, then `figures --pilean` on the result
        with then(site) applied: the last status and a line that holds words."""
        files = honest()
        files["assets"] = recorded
        change(files)
        count[0] += 1
        d = os.path.join(t, f"figures-{count[0]}")
        write(d, files)
        args = [os.path.join(d, "audit"), 0, os.path.join(d, "err"), ident, os.path.join(d, "record"),
                os.path.join(d, "statements"), os.path.join(d, "site"), 2, os.path.join(d, "assets")]
        got, lines = figures(*args, revision, True)
        if then and got == 0:
            then(os.path.join(d, "site"))
            got, lines = figures(*args, revision)
        expect(f"mark-audited: {name}", got == want_status and any(words in x for x in lines))
        return os.path.join(d, "site")

    def own_text(site, name):
        """The text of a figure's own page in site."""
        with open(os.path.join(site, FIGURE_PAGES, name, "index.html"), encoding="utf-8") as f:
            return f.read()
    site = audited("the honest case passes, before and after", 0, "under the lead of the release's audit", lambda files: None,
                   lambda site: None)
    expect("mark-audited: the pages with a theorem have the audit's lead and text, an illustration the build's lead",
           all(AUDITED_LEAD in own_text(site, n) and CLAIM_LEAD not in own_text(site, n)
               and own_text(site, n).count(audited_text(ident, "e" * 40)) == 1 for n in ("D.split", "D.wheel"))
           and CLAIM_LEAD in own_text(site, "D.frame") and AUDITED_LEAD not in own_text(site, "D.frame"))
    site = audited("a problem writes no page", 1, "the audit gives illustration",
                   edit("record", '"D.frame" illustration', '"D.frame" linked'))
    expect("mark-audited: a comparison that fails leaves every page as the build wrote it",
           all(AUDITED_LEAD not in own_text(site, n) for n, _, _ in figs))

    def rewrite(name, old, new):
        """A change of a page of a site on disk."""
        def then(site):
            """Replace old by new in the own page of name."""
            def replaced(data):
                """The page's bytes with old replaced; old must be there."""
                assert old.encode() in data, old
                return data.replace(old.encode(), new.encode())
            rewrite_file(os.path.join(site, FIGURE_PAGES, name, "index.html"), replaced)
        return then
    audited("a page that lost the audit's lead", 1, shows, lambda files: None, rewrite("D.wheel", AUDITED_LEAD, CLAIM_LEAD))
    audited("a page with another revision in the audit's text", 1, shows, lambda files: None,
            rewrite("D.wheel", "PILean " + "e" * 40, "PILean " + "f" * 40))
    audited("an illustration with the audit's lead", 1, shows, lambda files: None, rewrite("D.frame", CLAIM_LEAD, AUDITED_LEAD))
    def pins(name, want, **changed):
        """figure_pins on two manifests with the revisions changed."""
        revs = dict({"rp": "a" * 40, "rl": "b" * 40, "mp": "a" * 40, "ml": "b" * 40, "ma": "a" * 40}, **changed)
        paths = [os.path.join(t, f"pins-{len(os.listdir(t))}-{k}") for k in "rm"]
        for path, names in zip(paths, ((("pilean", "rp"), ("leantex", "rl")),
                                       (("pilean", "mp"), ("leantex", "ml"), ("\u00abpilean-verso-manual\u00bb", "ma")))):
            with open(path, "w", encoding="utf-8") as f:
                json.dump({"packages": [{"name": n, "rev": revs[k]} for n, k in names if revs[k]]}, f)
        expect(f"figure-pins: {name}", (not raises(Refused, lambda: figure_pins(*paths))) == want
               and (not want or figure_pins(*paths) == "a" * 40))
    pins("one revision of PILean, of its adapter and of LeAnTeX", True)
    for key, what in (("rp", "the root's PILean"), ("mp", "the manual's PILean"), ("ma", "the adapter"), ("rl", "the root's LeAnTeX"),
                      ("ml", "the manual's LeAnTeX")):
        pins(f"another revision of {what} is refused", False, **{key: "c" * 40})
        pins(f"no revision of {what} is refused", False, **{key: None})
    good = {"linked": LABEL_TEXT["linked"], "linkedFloating": LABEL_TEXT["linked-floating"], "partial": LABEL_TEXT["partial"],
            "conditional": LABEL_TEXT["conditional"], "illustration": ILLUSTRATION_TEXT, "lead": CLAIM_LEAD,
            "auditedLead": AUDITED_LEAD, "audited": AUDITED_TEXT}
    expect("standing-words: the words of PILean pass, and another word of one is named",
           words_problems(json.dumps(good).encode()) == []
           and len(words_problems(json.dumps(dict(good, audited="x")).encode())) == 1)
    case("an own page with two sections of a standing", 1, shows,
         lambda files: files.__setitem__(own, files[own] + files[own][files[own].index("<section"):-6]))
    case("an own page without its section", 1, shows,
         lambda files: files.__setitem__(own, files[own][:files[own].index("<section")]))
    case("no own page of a figure", 1, "Figures/D.frame/index.html is not there", put(own, "<p></p>"))
    case("a second own page of a figure", 1, "is a second own page of the figure",
         lambda files: files.__setitem__("site/Guide/More/index.html", files[own]))

    def moved(files):
        """The own page of a figure at another path only."""
        files["site/Guide/Frame/index.html"], files[own] = files[own], "<p></p>"
    case("an own page at another path", 1,
         "is a second own page of the figure, or not its page Figures/D.frame/index.html", moved)
    case("an own page of a figure that the audit does not give", 1,
         '"D.other": the audit gives no ok line; the figure\'s own page',
         lambda files: files.__setitem__(f"site/{FIGURE_PAGES}/D.other/index.html", files[own].replace("D.frame", "D.other")))
    case("an own page whose standing is written with other quotation marks", 1, not_whole,
         edit(own, 'data-pilean-standing="illustration"', "data-pilean-standing='linked'"))
    case("an own page with its standing twice", 1, not_whole,
         edit(own, 'data-pilean-standing="illustration"', 'data-pilean-standing="illustration" data-pilean-standing="linked"'))
    case("a section of a standing on a page that is not a figure's own", 1, "on a page that is not one figure's own",
         lambda files: files.__setitem__(guide, files[guide] + files[own][files[own].index("<section"):-6]))
    index = f"site/{FIGURE_PAGES}/index.html"
    listed = "the list of figures on the page Figures/index.html shows "
    case("an entry of the list that shows an illustration as linked", 1, '"D.frame": ' + listed + "linked",
         lambda files: files.__setitem__(index, files[index] + entry("D.frame", "linked", ("D.frame_spec",))))
    case("an entry of the list with another theorem", 1, '"D.wheel": ' + listed + 'linked with the theorems "D.other_spec"',
         edit(index, 'pilean-decl">D.wheel_spec<', 'pilean-decl">D.other_spec<'))
    case("an entry of the list for a figure that the audit does not give", 1, '"D.other": ' + listed + "illustration",
         lambda files: files.__setitem__(index, files[index] + entry("D.other", "illustration", ())))
    case("an entry of the list with other words than the renderer's", 1, "its entry of the list of figures is not of the",
         edit(index, "Claimed by the build: Illustration: it has no theorem", "Claimed by the build: Linked theorem"))
    case("an entry of the list with other words for a label than the renderer's", 1,
         "its entry of the list of figures is not of the renderer's form: not the label's words",
         edit(index, "an unconditional equation of the figure: <span", "in short: <span"))
    case("an entry of the list that is not whole", 1, not_whole,
         edit(index, "<dt>Fingerprint</dt>", "<dt hidden>Fingerprint</dt>"))
    case("a page that is not UTF-8", 3, "the page Guide/index.html is not UTF-8", put(guide, b"\xff"))
    for limit, value, words_ in (("MAX_PAGE_BYTES", 2000, "of the site is longer than 2000 bytes"),
                                 ("MAX_FORMS", 4, "more than 4 figure blocks, own pages and list entries")):
        kept = globals().get(limit)
        globals()[limit] = value
        try:
            case(f"a site beyond the limit {limit}", 3, words_)
        finally:
            globals()[limit] = kept
    # the style sheets, the scripts and the loads of the site (docs/design/release-site-assets.md)
    def head(key, old, new):
        """A change that replaces old by new in the whole page key, its head included."""
        def change(files):
            """Replace old by new in the page files[key] as it is written; old must be there."""
            text = files[key] if files[key].startswith("<!") else html_page(files[key], key.count("/") - 1)
            assert old in text, (key, old)
            files[key] = text.replace(old, new)
        return change
    in_guide, home = "the page Guide/index.html: ", "site/index.html"
    no_tag, no_plain = "which is not of the element's list and no tag of the record", "markup that is not a plain tag"
    no_page = "its style sheets and scripts, or their order, are no page of the record for its path"
    no_noscript = "a noscript that is not in the body, or not a whole noscript of the record"
    no_root, no_above = "an address from the server's root or of another host", "an address that leads above the site's root"
    no_script, no_sheet = "a script that is not a file of the site with the forms", "a style sheet that is not a file of the site"
    for name, markup, fault in (
            ("site-style-lookalike: a style block that gives another element the look of a label",
             "<style>.fine-print { color: green }</style>", "an inline style"),
            ("site-script-block: a script that puts a label into the page",
             "<script>document.body.append('Linked theorem')</script>", "an inline script"),
            ("site-style-attribute: a style attribute", '<p style="display: none">x</p>', no_tag),
            ("site-svg-inline: an SVG with a style in the page", "<svg><style>p { display: none }</style></svg>",
             "the element svg"),
            ("site-handler: an event handler", '<p onclick="label()">x</p>', no_tag),
            ("site-meta-refresh: a meta tag that leads to another page",
             '<meta http-equiv="refresh" content="0; url=https://example.org/"/>', no_tag),
            ("site-link-other: a link of another kind", '<link rel="import" href="book.css"/>', no_tag),
            ("site-link-data: a style sheet from a data address",
             '<link rel="stylesheet" href="data:text/css,p{display:none}"/>', no_sheet),
            ("site-link-network: a style sheet from the network",
             '<link rel="stylesheet" href="https://example.org/x.css"/>', no_sheet),
            ("a style sheet from the folder above the site", '<link rel="stylesheet" href="../book.css"/>', no_sheet),
            ("site-frame: a frame", '<iframe src="x.html"></iframe>', "the element iframe"),
            ("site-object: an object", '<object data="x.html"></object>', "the element object"),
            ("site-embed: an embedded document", '<embed src="x.svg"/>', "the element embed"),
            ("a template", "<template><p>x</p></template>", "the element template"),
            ("a form", '<form action="https://example.org/"></form>', "the element form"),
            ("site-href-javascript: a link that runs a script", '<a href="javascript:label()">x</a>', "an address of the scheme 'javascript'"),
            ("site-href-data: a link to a data address", '<a href="data:text/html,x">x</a>', "an address of the scheme 'data'"),
            ("a link to a blob address", '<a href="blob:x">x</a>', "an address of the scheme 'blob'"),
            ("site-href-reference: a scheme behind a character reference", '<a href="&#106;avascript:label()">x</a>',
             "an address of the scheme 'javascript'"),
            ("site-href-tab: a scheme with a blank before it and a tab inside", '<a href=" java&#9;script:label()">x</a>',
             "an address of the scheme 'javascript'"),
            ("a scheme in capitals", '<a href="JaVaScRiPt:label()">x</a>', "an address of the scheme 'javascript'"),
            ("site-script-network: a script from the network", '<script src="https://example.org/x.js"></script>', no_script),
            ("site-script-data: a script from a data address", '<script src="data:text/javascript,label()"></script>',
             no_script),
            ("site-script-src-text: a script file with a text of its own", '<script src="site.js">label()</script>', no_script),
            ("site-script-type: a script file of another type", '<script type="text/plain" src="site.js"></script>', no_script),
            ("a script file with another value of defer", '<script defer="no" src="site.js"></script>', no_script),
            ("site-script-importmap: an inline script with a type", '<script type="importmap">{"imports": {}}</script>',
             "an inline script"),
            ("a script without its end tag", '<script src="site.js">', no_script),
            ("a script whose end tag has a blank", '<script src="site.js"></script >', no_script),
            ("site-tag-capitals: a tag in capitals", "<P>x</P>", no_plain),
            ("site-attribute-bare: a value without quotation marks", "<p class=x>x</p>", no_plain),
            ("a declaration", "<![CDATA[<p>x</p>]]>", no_plain),
            ("a value longer than the bound", '<p class="' + "a" * (MAX_VALUE + 1) + '">x</p>', no_plain),
            ("site-value-end-tag: an end tag inside a value", '<a title="</title>">x</a>',
             "an attribute value that holds an end tag"),
            ("site-noscript-script: a script of the record inside noscript",
             '<noscript><script src="site.js"></script></noscript>', no_noscript),
            ("site-noscript-other: a noscript with another text than the recorded one", "<noscript><p>Other.</p></noscript>",
             no_noscript),
            ("a noscript without its end tag", "<noscript><p>No script.</p>", no_noscript),
            ("a noscript whose end tag has a blank", "<noscript><p>No script.</p></noscript >", no_noscript),
            ("site-mode-template: a template", "<template><base href='x'/></template>", "the element template"),
            ("site-mode-noembed: noembed", "<noembed><p>x</p></noembed>", "the element noembed"),
            ("site-mode-noframes: noframes", "<noframes><p>x</p></noframes>", "the element noframes"),
            ("site-mode-xmp: xmp", "<xmp><p>x</p></xmp>", "the element xmp"),
            ("site-mode-textarea: a textarea", "<textarea><p>x</p></textarea>", "the element textarea"),
            ("site-mode-plaintext: plaintext", "<plaintext>", "the element plaintext"),
            ("site-mode-listing: listing", "<listing><p>x</p></listing>", "the element listing"),
            ("site-mode-math: math", "<math><mi>x</mi></math>", "the element math"),
            ("site-mode-select: a select", "<select><option>x</option></select>", "the element select"),
            ("site-href-host: a link to another host without a scheme", '<a href="//example.org/x">x</a>', no_root),
            ("a link from the server's root", '<a href="/x/">x</a>', no_root),
            ("a link to another host with backslashes", '<a href="\\\\example.org/x">x</a>', no_root),
            ("site-href-above: a link that leads above the site's root", '<a href="Guide/../../x/">x</a>', no_above),
            ("a link that leads above the site's root with escapes", '<a href="%2E%2e/x">x</a>', no_above),
            ("a link whose last part leads above the site's root", '<a href="..">x</a>', no_above),
            ("an end tag with an attribute", '<p>x</p class="x">', "an end tag with more than its name"),
            ("an attribute twice", '<p class="a" class="b">x</p>', "an attribute twice in a tag"),
            ("site-attribute-tippy: an attribute that the tooltips' script reads", '<span data-tippy-content="x">x</span>',
             no_tag),
            ("site-attribute-links: an attribute that the hovers' script reads", '<span data-verso-links="[]">x</span>', no_tag),
            ("an input that is no checkbox", '<input type="text"/>', "the element input of another type"),
            ("an input without a type", "<input/>", "the element input of another type"),
            ("a button of another type", '<button type="submit">x</button>', "the element button of another type"),
            ("a picture from the network", '<img src="https://example.org/x.png"/>', "a picture that is not a file of the site"),
            ("a picture from the folder above the site", '<img src="../x.png"/>', "a picture that is not a file of the site"),
            ("a tag of the record in another form", '<meta charset="utf-16"/>', no_tag)):
        case(name, 1, fault if fault is no_tag else in_guide + fault, edit(guide, "</main>", markup + "</main>"))
    for name, old, new, fault in (
            ("an inline style in the head", "</head>", "<style></style></head>", "an inline style"),
            ("an inline script in the head", "</head>", "<script></script></head>", "an inline script"),
            ("site-base-other: a base to another place", 'href="./../"', 'href="https://example.org/"',
             "a base that is not the one base of the page's depth"),
            ("a base of another depth", 'href="./../"', 'href="./"', "a base that is not the one base of the page's depth"),
            ("site-base-second: two bases", '<base href="./../"/>', '<base href="./../"/><base href="./../"/>',
             "a base that is not the one base of the page's depth"),
            ("site-base-missing: no base", '<base href="./../"/>', "", no_page),
            ("site-order: the style sheet after the script", '<link rel="stylesheet" href="book.css"/><script defer="defer" '
             'src="site.js"></script>', '<script defer="defer" src="site.js"></script><link rel="stylesheet" href="book.css"/>',
             no_page),
            ("site-load-missing: a page without its script", '<script defer="defer" src="site.js"></script>', "", no_page),
            ("site-load-twice: a style sheet twice", '<link rel="stylesheet" href="book.css"/>',
             '<link rel="stylesheet" href="book.css"/><link rel="stylesheet" href="book.css"/>', no_page),
            ("site-title-markup: markup in the title", "<title>The manual</title>", "<title><b>x</b></title>",
             "a title with markup in it"),
            ("site-noscript-base: the base inside a noscript in the head", '<base href="./../"/>',
             '<noscript><base href="./../"/></noscript>', no_noscript),
            ("site-noscript-sheet: a style sheet inside a noscript in the head", '<link rel="stylesheet" href="book.css"/>',
             '<noscript><link rel="stylesheet" href="book.css"/></noscript>', no_noscript),
            ("the recorded noscript in the head", "</head>", "<noscript><p>No script.</p></noscript></head>", no_noscript),
            ("a page without its document type", "<!DOCTYPE html>", "<!doctype html>", "no <!DOCTYPE html> at its start")):
        case(name, 1, in_guide + fault, head(guide, old, new))
    in_home = "the page index.html: "
    for name, old, new, fault in (
            ("site-comment: a comment on a page without a figure", "<p>The manual.</p>", "<p>The manual.</p><!-- x -->", no_plain),
            ("site-handler-changed: the recorded handler with another text", 'onclick="toc()"', 'onclick="label()"', no_tag),
            ("a Source address of another form", "blob/main", "blob/main/x", no_tag)):
        case(name, 1, fault if fault is no_tag else in_home + fault, edit(home, old, new))
    no_form, no_path = "not the cross-references' form", ", which is not a path of the site (/name/.../)"
    for name, old, new, fault in (
            ("site-xref-address: the cross-references of a page with an address of another site", '"/Guide/"',
             '"https://example.org/"', "the address 'https://example.org/'" + no_path),
            ("a cross-reference address of another host without a scheme", '"/Guide/"', '"//example.org/"',
             "the address '//example.org/'" + no_path),
            ("a cross-reference address with a part that leads up", '"/Guide/"', '"/Guide/../"',
             "the address '/Guide/../'" + no_path),
            ("a cross-reference address with a backslash", '"/Guide/"', '"/\\\\example.org/"',
             "the address '/\\\\example.org/'" + no_path),
            ("a cross-reference address with a fragment", '"/Guide/"', '"/Guide/#x"',
             "the address '/Guide/#x'" + no_path),
            ("a cross-reference address that is no string", '"/Guide/"', '["/Guide/"]', "the address"),
            ("a cross-reference id that is not plain", '"id": "guide"', '"id": "a b"', no_form),
            ("a cross-reference item with another key", '"data": null', '"data": null, "href": "x"', no_form),
            ("a cross-reference domain with another key", '"description": null', '"description": null, "x": 1', no_form),
            ("a cross-reference domain whose title is no string", '"title": "Sections"', '"title": 1', no_form),
            ("cross-reference contents that are no lists of items", '[{"id": "guide", "data": null, "address": "/Guide/"}]',
             "5", no_form)):
        case(name, 1, "the file xref.json: " + fault, edit("site/xref.json", old, new))
    case("a page with the order of another page's path", 1, "the page Guide/More/index.html: " + no_page,
         lambda files: files.__setitem__("site/Guide/More/index.html", files[home].replace('href="./"', 'href="./../../"')))
    case("a Source address with a commit passes", 0, "by the audit's lines", edit(home, "blob/main", "blob/" + "a" * 40))
    not_record, no_kind = "not the bytes of the record", "no file of the record, and of no kind that the comparison reads"
    svg, index_js = honest()["site/x.svg"], honest()["site/-verso-search/searchIndex.json"]
    no_svg, no_index = "markup that is not a tag of the renderer's SVG elements", "not JSON, or an object of it has a key twice"
    no_search, config = "not the form of the search's configuration", honest()["site/-verso-search/search-config.json"]
    sources, first = "site/-verso-data/pilean-sources.json", "site/-verso-search/searchIndex.json"
    in_data, docs = "a class or an attribute of a figure's label in a string of the data", "site/-verso-docs.json"
    for name, key, text, fault in (
            ("site-sheet-changed: a style sheet that hides a name", "site/book.css", sheet + ".pilean-decl { display: none }\n",
             "the file book.css: " + not_record),
            ("site-style-import-data: a style sheet that imports a data address", "site/book.css",
             '@import url("data:text/css,p{display:none}");\n' + sheet, "the file book.css: " + not_record),
            ("site-script-byte: a script file with one other byte", "site/site.js", "const start = () => 1;\n",
             "the file site.js: " + not_record),
            ("site-font-changed: a font with other bytes", "site/font.woff2", b"wOF2\x00\x02", "the file font.woff2: " + not_record),
            ("site-script-extra: a script file that the record does not list", "site/extra.js", "label();\n",
             "the file extra.js: " + no_kind),
            ("site-file-kind: a file of another kind", "site/Guide/data.xml", "<x/>\n", "the file Guide/data.xml: " + no_kind),
            ("a second file of the search index's name in another folder", "site/Guide/searchIndex.json", index_js,
             "the file Guide/searchIndex.json: " + no_kind),
            ("a file of the record that the site does not have", "site/site.js", None,
             "the site does not have the file site.js of the record"),
            ("site-svg-file-style: an SVG file with a style", "site/x.svg",
             svg.replace("<title>", "<style>text { display: none }</style><title>"), "the file x.svg: " + no_svg),
            ("site-svg-file-script: an SVG file with a script", "site/x.svg",
             svg.replace("<title>", "<script>label()</script><title>"), "the file x.svg: " + no_svg),
            ("an SVG file with foreign content", "site/x.svg", svg.replace("<title>", "<foreignObject/><title>"),
             "the file x.svg: " + no_svg),
            ("an SVG file with a comment", "site/x.svg", svg.replace("<title>", "<!-- x --><title>"), "the file x.svg: " + no_svg),
            ("an SVG file with an end tag that has an attribute", "site/x.svg", svg.replace("</g>", '</g fill="x">'),
             "the file x.svg: " + no_svg),
            ("an SVG file with a handler", "site/x.svg", svg.replace("<svg ", '<svg onload="label()" '),
             "the file x.svg: the attribute onload"),
            ("an SVG file with a document type", "site/x.svg", svg.replace("<svg ", '<!DOCTYPE svg [<!ENTITY x "y">]>\n<svg '),
             "the file x.svg: not the start of an SVG file"),
            ("an SVG file that is not UTF-8", "site/x.svg", b"\xff", "the file x.svg: not UTF-8"),
            ("site-png-bytes: a picture's name on a page's bytes", "site/shot.png", b"<html><script>label()</script>",
             "the file shot.png: not the first bytes of a .png file"),
            ("site-pdf-bytes: a PDF's name on a page's bytes", "site/doc.pdf", b"<html>",
             "the file doc.pdf: not the first bytes of a .pdf file"),
            ("site-docs-script: the hovers' data with a script", docs, json.dumps({"1": "<script>label()</script>"}),
             "the string '1': the element script"),
            ("the hovers' data with a style", docs, json.dumps({"1": "<style>p { display: none }</style>"}),
             "the string '1': the element style"),
            ("site-docs-handler: the hovers' data with a handler", docs, json.dumps({"1": '<img src="x" onerror="label()"/>'}),
             "the string '1': the tag"),
            ("the hovers' data with a tag of the record", docs, json.dumps({"1": '<div class="backdrop" onclick="toc()"></div>'}),
             "the string '1': the tag"),
            ("the hovers' data with a link that runs a script", docs, json.dumps({"1": '<a href="javascript:label()">x</a>'}),
             "the string '1': an address of the scheme 'javascript'"),
            ("site-docs-label: the hovers' data with a label's class", docs,
             json.dumps({"1": '<span class="pilean-source-key pilean-source-linked">Linked theorem</span>'}), in_data),
            ("site-docs-escape: the hovers' data with a label's class behind an escape", docs,
             '{"1": "<span class=\\"\\u0070ilean-source-linked\\">Linked theorem</span>"}', in_data),
            ("the hovers' data with a label's class behind a character reference", docs,
             json.dumps({"1": '<span class="&#112;ilean-source-linked">Linked theorem</span>'}),
             "the string '1': a label's class behind character references"),
            ("the hovers' data that is no object of strings", docs, '{"1": ["<b>x</b>"]}', "not an object of strings"),
            ("the hovers' data that is not JSON", docs, "{", "not JSON, or an object of it has a key twice"),
            ("the hovers' data with a key twice", docs, '{"1": "a", "1": "b"}', "not JSON, or an object of it has a key twice"),
            ("the hovers' data that is not UTF-8", docs, b'{"1": "\xff"}', "the file -verso-docs.json: not UTF-8"),
            ("the cross-references with a label's class behind an escape", "site/xref.json",
             '{"a": "data-pilean-\\u0073tanding"}', "the file xref.json: " + in_data),
            ("the cross-references that are not JSON", "site/xref.json", "x = 1", "the file xref.json: not JSON"),
            ("site-index-code: the search index as a script file", "site/-verso-search/searchIndex.js",
             "const index = " + index_js, "the file -verso-search/searchIndex.js: " + no_kind),
            ("site-index-tail: the search index with another text after its value", first, index_js + "label();\n", no_index),
            ("the search index with a constant that is not JSON", first, index_js.replace('"b < c"', "NaN"), no_index),
            ("the search index with another key", first, index_js.replace('"priorities"', '"x": 1, "priorities"'),
             "not the search index's form"),
            ("the search index with a version of another form", first, index_js.replace("0123456789abcdef", "0123456789abcde/"),
             "not the search index's form"),
            ("the search index of another version than its parts", first, index_js.replace("0123456789abcdef", "f" * 16),
             "a part of the search index of another version than -verso-search/searchIndex.json"),
            ("a priority that is no number", first, index_js.replace('{"/Guide/#g": 2}', '{"/Guide/#g": true}'),
             "not the search index's form"),
            ("site-config-code: the search's configuration that names a file of domains", "site/-verso-search/search-config.json",
             config.replace('"customDomains": false', '"customDomains": true'), no_search),
            ("the search's configuration with zero for false", "site/-verso-search/search-config.json",
             config.replace('"customDomains": false', '"customDomains": 0'), no_search),
            ("the search's configuration with a page of another site", "site/-verso-search/search-config.json",
             config.replace('"Guide/"', '"/example.org/"'), no_search),
            ("the search's configuration with a page that the site does not have", "site/-verso-search/search-config.json",
             config.replace('"Guide/"', '"Gone/"'), "has an address of the page Gone/index.html"),
            ("the search's configuration with another kind", "site/-verso-search/search-config.json",
             config.replace('"sections"', '"code"'), no_search),
            ("the search's configuration with a class of markup", "site/-verso-search/search-config.json",
             config.replace('"section-x"', '"x\\"><b"'), no_search),
            ("the digests of the figures' sources with a text", sources, '{"D.split": [["D.split_spec", "Linked"]]}',
             "not the form of the digests"),
            ("the digests of the figures' sources with a label's class", sources, '{"D.split": [["pilean-source-linked", "x"]]}',
             in_data),
            ("site-index-address: the search index with a document of another site", first,
             index_js.replace('"/Guide/#g": {"id": 1}', '"https://example.org/#g": {"id": 1}'),
             "a document whose address 'https://example.org/#g' is not a path of the site with a fragment"),
            ("the search index with a document without a fragment", first,
             index_js.replace('"docs": {"/Guide/#g": {}}', '"docs": {"/Guide/": {}}'),
             "a document whose address '/Guide/' is not a path of the site with a fragment"),
            ("the search index whose words give a document that its store does not have", first,
             index_js.replace('{"/Guide/#g": {"tf": 1}}', '{"javascript:x": {"tf": 1}}'),
             "a document of the index that the index's store does not have"),
            ("the search index without its store", first,
             index_js.replace('"documentStore"', '"store"'), "not the search index's form"),
            ("the search index with a document of a page that the site does not have", first,
             index_js.replace('"/Guide/#g": {"id": 1}', '"/Gone/#g": {"id": 1}'),
             "the data of -verso-search/searchIndex.json has an address of the page Gone/index.html, which the site does not have"),
            ("a part of the search index with a document of another site", "site/-verso-search/searchIndex_7.0123456789abcdef.json",
             '{"//example.org/#g": {"contents": "x", "id": "//example.org/#g"}}',
             "a document whose address '//example.org/#g' is not a path of the site with a fragment, or not its id"),
            ("a part of the search index whose document has another id", "site/-verso-search/searchIndex_7.0123456789abcdef.json",
             '{"/Guide/#g": {"contents": "x", "id": "https://example.org/"}}',
             "a document whose address '/Guide/#g' is not a path of the site with a fragment, or not its id"),
            ("a part of the search index that is no object", "site/-verso-search/searchIndex_7.0123456789abcdef.json",
             '["/Guide/#g"]', "not the search index's form"),
            ("site-xref-file-address: the cross-references' file with an address of another site", "site/xref.json",
             honest()["site/xref.json"].replace('"/Guide/"', '"https://example.org/"'),
             "the file xref.json: the address 'https://example.org/'" + no_path),
            ("the cross-references' file that is no object of domains", "site/xref.json", "[]",
             "the file xref.json: not the cross-references' form"),
            ("the search index with a key twice", first,
             index_js.replace('{"id": 1}', '{"id": 1, "id": 2}'), no_index),
            ("the search index with the key __proto__", first,
             index_js.replace('{"id": 1}', '{"__proto__": {}, "id": 1}'), no_index),
            ("site-data-label: the search index with a label's class behind an escape", first,
             index_js.replace('"b < c"', '"pilean-\\u0073ource-linked"'), in_data),
            ("a part of the search index nested deeper than the reader goes",
             "site/-verso-search/searchIndex_7.0123456789abcdef.json",
             "[" * 200_000 + "]" * 200_000, no_index)):
        case(name, 1, fault, put(key, text))
    case("a site whose parts of the search index have no index", 1, "a part of the search index of another version",
         put(first, None))
    case("a part of the search index with another number passes", 0, "by the audit's lines", lambda files: files.update(
        {"site/-verso-search/searchIndex_12.0123456789abcdef.json": '{"/Guide/#h": {"id": "/Guide/#h"}}'}))
    case("site-asset-link: a file of the record that is a link", 3, "the site is not a tree that the release reads",
         lambda files: files.update({"other.css": sheet, "site/book.css": ("link", "other.css")}))
    case("a page that a browser reads as XML", 1, "the page Guide/p.xhtml: a page that a browser reads as XML",
         put("site/Guide/p.xhtml", "<p>x</p>"))
    case("site-record-missing: no record of the site's files", 3, "the record scripts/site-assets.txt cannot be read",
         put("assets", None))
    case("site-record-link: a record of the site's files that is a link", 3, "the record scripts/site-assets.txt cannot be read",
         lambda files: files.update({"assets2": recorded, "assets": ("link", "assets2")}))
    twice = "the record scripts/site-assets.txt: line 11 is not a line of the record, or stands twice"
    case("site-record-form: a record with a line of another form", 3, twice, put("assets", recorded + "0" * 64 + "  sheet\n"))
    case("a record with a line twice", 3, twice, put("assets", recorded + recorded.split("\n")[1] + "\n"))
    case("a record with a tag twice", 3, twice, put("assets", recorded + recorded.split("\n")[-2] + "\n"))
    case("a record without a page", 3, "lists no file or no page",
         put("assets", "".join(x + "\n" for x in recorded.split("\n") if x and "  page " not in x)))
    pages = [x for x in recorded.split("\n") if "  page " in x]
    case("site-page-path: a record whose order of the first page is that of another path", 1,
         in_home + no_page, put("assets", recorded.replace("  page index.html", "  page Guide/index.html")))
    case("a record whose orders are those of a folder", 1, in_home + no_page,
         put("assets", recorded.replace("  page index.html", "  page Guide/*").replace("  page *", "  page Guide/*")))
    case("a record with an order for a folder and for every page passes", 0, "by the audit's lines",
         put("assets", recorded.replace("  page index.html", "  page *") + pages[0].split("  ")[0] + "  page Guide/*\n"))
    case("a record with one line of an order twice", 3, "line 12 is not a line of the record, or stands twice",
         put("assets", recorded + pages[1].replace("  page ", "  page x/") + "\n" + pages[1].replace("  page ", "  page x/") + "\n"))
    case("a record with a pattern of another form", 3, twice, put("assets", recorded + pages[0].split("  ")[0] + "  page a/b/*\n"))
    case("a record with a file that is a pattern", 3, twice, put("assets", recorded + "0" * 64 + "  file a/*\n"))
    case("a record that is not ASCII", 3, "the record scripts/site-assets.txt is not ASCII", put("assets", recorded + "# é\n"))
    case("the record's lines in another order pass", 0, "by the audit's lines",
         put("assets", "".join(x + "\n" for x in sorted(recorded.split("\n"), reverse=True) if x)))
    # the recorder
    def recorder(name, words, change, more=()):
        """`site-assets` on the honest site with change(files) applied (and on the folders more
        beside it) ends with 1 and a line that holds words; every line is a line of a failure."""
        files = honest()
        change(files)
        count[0] += 1
        d = os.path.join(t, f"figures-{count[0]}")
        write(d, files)
        got, lines = site_assets([os.path.join(d, "site")] + [os.path.join(d, x) for x in more])
        expect(f"site-assets: {name}", got == 1 and any(words in x for x in lines)
               and all(x.startswith("site-assets: FAIL: ") for x in lines))
    recorder("site-script-unlisted-loaded: a page that loads a file of no kind of the record",
             "the page Guide/index.html loads licenses/a.txt, which is no file of the record in the site",
             edit(guide, "</main>", '<script src="licenses/a.txt"></script></main>'))
    recorder("a page that loads a file that the site does not have", "loads gone.js, which is no file of the record in the site",
             edit(guide, "</main>", '<script src="gone.js"></script></main>'))
    recorder("a style attribute is in no record", "the file Guide/index.html: the tag",
             edit(guide, "</main>", '<p style="display: none">x</p></main>'))
    recorder("a tag in characters outside ASCII is in no record", "the file Guide/index.html: the tag",
             edit(guide, "</main>", '<p onclick="é()">x</p></main>'))
    recorder("a script file as a tag of the record is in no record", "the file Guide/index.html: the tag",
             edit(guide, "</main>", '<script onload="x()" src="site.js"></script></main>'))
    recorder("a tag longer than a line of the record is in no record", "the file Guide/index.html: the tag",
             edit(guide, "</main>", '<p onclick="' + "x" * MAX_TAG_RECORD + '">x</p></main>'))
    recorder("a page that loads a part of the search index",
             "loads -verso-search/searchIndex_7.0123456789abcdef.json, which is no file of the record in the site",
             edit(guide, "</main>", '<script src="-verso-search/searchIndex_7.0123456789abcdef.json"></script></main>'))
    recorder("a noscript with a style sheet in it is in no record", "the file Guide/index.html: a noscript that is not in the body",
             edit(guide, "</main>", '<noscript><link rel="stylesheet" href="book.css"/></noscript></main>'))
    recorder("a page that a browser reads as XML is in no record", "the file Guide/p.xhtml: a page that a browser reads as XML",
             put("site/Guide/p.xhtml", "<p>x</p>"))
    recorder("the cross-references of a page that the site does not have",
             "the data of xref.json has an address of the page Gone/index.html, which the site does not have",
             edit("site/xref.json", '"/Guide/"', '"/Gone/"'))
    recorder("two sites with a file of one path and other bytes", "the file book.css: other bytes than the file of this path",
             put("second/book.css", sheet + "\n"), ("second",))
    write(os.path.join(t, "figures-two"), {"site/a/index.html": html_page("<p>x</p>", 0), "site/a/book.css": sheet,
                                           "site/a/site.js": "", "site/b/Chapter/chapter.css": sheet,
                                           "site/a/Guide/index.html": html_page("<p>x</p>", 1),
                                           "site/b/Chapter/index.html": '<!DOCTYPE html>\n<html><head><base href="./../"/>'
                                           '<link rel="stylesheet" href="Chapter/chapter.css"/>'
                                           "</head><body><p>x</p></body></html>"})
    got, lines = site_assets([os.path.join(t, "figures-two", "site", x) for x in "ab"])
    expect("site-assets: two sites have one record, with the lines of both",
           got == 0 and [x.split("  page ")[1] for x in lines if "  page " in x] in (["*", "Chapter/index.html"],
                                                                                    ["Chapter/index.html", "*"])
           and sum("  file " in x for x in lines) == 3)
    expect("site-assets: the pattern of an order is its page, its pages' one top folder, or every page",
           page_pattern({"a/b.html"}) == "a/b.html" and page_pattern({"a/b.html", "a/e/d.html"}) == "a/*"
           and page_pattern({"a/b.html", "e/d.html"}) == "*" and page_pattern({"a/b.html", "index.html"}) == "*"
           and page_allowed({"a/*"}, "a/b/c.html") and not page_allowed({"a/*"}, "ab/c.html") and not page_allowed({"a/*"}, "a")
           and page_allowed({"x", "*"}, "y") and not page_allowed({"a/b.html"}, "a/b.htmlx") and not page_allowed((), "a"))
    # the time: inputs that a reader with a repeated part inside a repeated part does not finish
    case("a page of 300,000 plain tags is read", 0, "by the audit's lines", edit(guide, "</main>", "<b>x</b>" * 150_000 + "</main>"))
    case("400,000 starts of a tag that is not whole", 1, in_guide + no_plain, edit(guide, "</main>", "<a " * 400_000 + "</main>"))
    case("a tag of 40 long values that does not end", 1, in_guide + no_plain,
         edit(guide, "</main>", ("<p" + (' class="' + "a" * MAX_VALUE + '"') * 41) * 20 + "</main>"))
    case("the hovers' data with 200,000 strings of markup is read", 0, "by the audit's lines",
         put(docs, json.dumps({str(k): "<code>x</code>" * 5 for k in range(200_000)})))
    files = honest()
    expect("figures: every line of the honest output is of the audit's grammar, and a changed quotation mark is not",
           len(audit_lines("".join(x + "\n" for x in files["audit"]).encode())) == len(files["audit"])
           and not audit_body_ok('a "b\\q" c') and not audit_body_ok('a "b')
           and audit_body_ok('a "b\\u{1f600}\\"" \u201cc\u201d'))
    # a link in the site: the trusted walk refuses the tree
    d = os.path.join(t, "figures-link")
    os.makedirs(os.path.join(d, "site"))
    os.symlink(t, os.path.join(d, "site", "l"))
    expect("figures: a symbolic link in the site is refused",
           raises(NotCompared, lambda: page_figures(os.path.join(d, "site"), asset_record(recorded.encode()))))

    # audit-libs: stand-ins for a sealed build and for the take of phase A's copies
    def libs(name, sealed_files, copies, plant=None, seal=None):
        """audit_libs on a sealed directory with sealed_files {path under src: bytes} (listed in
        its SEAL, or the SEAL text seal) and on the take of copies {path: bytes}, plant(root)
        applied after the take; the lines, with the folder of the case."""
        r = os.path.join(t, "libs-" + name)
        for base, fs in (("sealed/src", sealed_files), ("pa", copies)):
            for rel, data in fs.items():
                os.makedirs(os.path.dirname(os.path.join(r, base, rel)), exist_ok=True)
                with open(os.path.join(r, base, rel), "wb") as f:
                    f.write(data)
        with open(os.path.join(r, "sealed", "SEAL"), "w") as f:
            f.write(seal if seal is not None else "ideil-seal 1\n" + "".join(
                f"file {hashlib.sha256(data).hexdigest()}  {rel}\n" for rel, data in sealed_files.items()))
        take(os.path.join(r, "pa"), os.path.join(r, "a"), os.path.join(r, "a.manifest"))
        if plant:
            plant(r)
        return audit_libs(os.path.join(r, "sealed"), os.path.join(r, "a"), os.path.join(r, "a.manifest"),
                          os.path.join(r, "libs"), os.path.join(r, "libs.manifest")), r
    lib, pk = ".lake/build/lib/lean/", ".lake/packages/"
    sealed_files = {lib + "Product/Core.olean": b"core", lib + "Product/Core.ir": b"core-ir", lib + "Main.olean": b"main",
                    lib + "Product/Core.ilean": b"not read", "proofs/" + lib + "IdeilProofs.olean": b"proofs",
                    "proofs/" + lib + "Main.olean": b"main", pk + "leantex/" + lib + "LeAnTeX.olean": b"leantex",
                    pk + "pilean/" + lib + "PILean.olean": b"pilean", ".lake/build/bin/ideil": b"program"}
    copies = {"f1/lib/lean/Product/Core.olean": b"cOre", "f1/lib/lean/LeanTests/Unit.olean": b"unit",
              "f3/lib/lean/Manual/Figures.olean": b"figures", "f3/lib/lean/Manual/Figures.olean.server": b"server",
              "f5/lib/lean/Verso.olean": b"verso", "left-out.txt": b"", "other-lean.txt": b"0\n"}
    lines, r = libs("honest", sealed_files, copies)
    held = scan(os.path.join(r, "libs"))["files"]
    expect("audit-libs: the sealed build's files, phase A's other files, the counts and the folders",
           sorted(held) == ["a1/lib/lean/LeanTests/Unit.olean", "a3/lib/lean/Manual/Figures.olean",
                            "a3/lib/lean/Manual/Figures.olean.server", "a5/lib/lean/Verso.olean",
                            "s1/lib/lean/Main.olean", "s1/lib/lean/Product/Core.ir", "s1/lib/lean/Product/Core.olean",
                            "s2/lib/lean/IdeilProofs.olean"]
           and held["s1/lib/lean/Product/Core.olean"]["sha256"] == hashlib.sha256(b"core").hexdigest()
           and "8 compiled files, 43 bytes: 4 of the sealed build" in lines[0] and "4 of phase A" in lines[0]
           and "4 of the manual and its packages, and 0 of modules under a root of the sealed build" in lines[0]
           and "not used: 1 of phase A's files, which the sealed build also made, 1 of them with other bytes" in lines[0]
           and lines[1:] == [f"lib {x}/lib/lean" for x in ("s1", "s2", "a1", "a3", "a5")]
           and compare(held and scan(os.path.join(r, "libs")), load_manifest(os.path.join(r, "libs.manifest"))) == [])
    # the CAD view, which the root requires by path, is taken from the sealed build; the sketcher, of which the
    # sealed build has only the configuration, from phase A
    own = {"cadview/" + lib + "CadView/Scene.olean": b"scene"}
    lines, r = libs("path-packages", dict(sealed_files, **own),
                    dict(copies, **{"f6/lib/lean/CadView/Scene.olean": b"sCene", "f7/lib/lean/Sketch.olean": b"sketch"}))
    held = scan(os.path.join(r, "libs"))["files"]
    expect("audit-libs: the CAD view's files come from the sealed build, the sketcher's from phase A",
           {p: held[p]["sha256"] for p in held if "CadView" in p or "Sketch" in p}
           == {f"{at}/lib/lean/{name}": hashlib.sha256(text).hexdigest()
               for at, name, text in (("s2", "CadView/Scene.olean", b"scene"), ("a7", "Sketch.olean", b"sketch"))}
           and "not used: 2 of phase A's files, which the sealed build also made, 2 of them with other bytes" in lines[0])
    lines, r = libs("two-sealed", dict(sealed_files, **{"proofs/" + lib + "Main.olean": b"other"}), copies)
    expect("audit-libs: a module that two sealed folders hold with different files is in neither, and is named",
           "left-out Main" in lines and not any(p.endswith("Main.olean") for p in scan(os.path.join(r, "libs"))["files"]))

    def libs_refused(name, words, sealed=sealed_files, taken=copies, plant=None, seal=None):
        """The case is refused with words, and no manifest of the folders is written."""
        try:
            libs(name, sealed, taken, plant, seal)
            said = ""
        except Refused as e:
            said = str(e)
        expect(f"audit-libs refuses: {name}",
               words in said and not os.path.exists(os.path.join(t, "libs-" + name, "libs.manifest")))
    core = "sealed/src/" + lib + "Product/Core.olean"
    libs_refused("a symbolic link among phase A's copies", "a symbolic link",
                 plant=lambda r: os.symlink("/etc/hosts", os.path.join(r, "a/f3/lib/lean/Hosts.olean")))
    libs_refused("a file with two names among phase A's copies", "2 hard links",
                 plant=lambda r: os.link(os.path.join(r, "a/f5/lib/lean/Verso.olean"),
                                         os.path.join(r, "a/f5/lib/lean/Twin.olean")))
    libs_refused("a copy changed after its manifest", "not as the manifest of phase A's copies lists it",
                 plant=lambda r: open(os.path.join(r, "a/f5/lib/lean/Verso.olean"), "wb").write(b"other"))
    libs_refused("a copy removed after its manifest", "are not what their manifest lists",
                 plant=lambda r: os.remove(os.path.join(r, "a/f5/lib/lean/Verso.olean")))
    libs_refused("a file that is not a compiled file", "not a compiled file in a folder",
                 taken=dict(copies, **{"f5/lib/lean/notes.txt": b"x"}))
    libs_refused("a compiled file outside lib/lean", "not a compiled file in a folder",
                 taken=dict(copies, **{"f5/X.olean": b"x"}))
    libs_refused("a folder of another name", "not a folder f<i>/lib/lean",
                 taken=dict(copies, **{"extra/lib/lean/X.olean": b"x"}))
    libs_refused("a module of Lean's library", "a library that the audit reads from its own folders",
                 taken=dict(copies, **{"f5/lib/lean/Lean/Elab.olean": b"x"}))
    libs_refused("a module of PILean's library", "a library that the audit reads from its own folders",
                 taken=dict(copies, **{"f5/lib/lean/PILean.olean": b"x"}))
    libs_refused("a module of LeAnTeX, which the audit reads from its own build", "a library that the audit reads from its "
                 "own folders", taken=dict(copies, **{"f5/lib/lean/LeAnTeXFonts/Figure.olean": b"x"}))
    libs_refused("a module in two of phase A's folders", "in two folders of phase A's copies",
                 taken=dict(copies, **{"f5/lib/lean/Manual/Figures.olean": b"other"}))
    libs_refused("a sealed file that is a symbolic link", "not a regular file with one name", plant=lambda r: (
        os.rename(os.path.join(r, core), os.path.join(r, core + ".real")),
        os.symlink(os.path.join(r, core + ".real"), os.path.join(r, core))))
    libs_refused("a sealed file with two names", "not a regular file with one name",
                 plant=lambda r: os.link(os.path.join(r, core), os.path.join(r, core + ".twin")))
    libs_refused("a sealed folder that is a symbolic link", "the sealed file", plant=lambda r: (
        os.rename(os.path.join(r, "sealed/src/.lake/build/lib"), os.path.join(r, "sealed/src/.lake/build/real")),
        os.symlink(os.path.join(r, "sealed/src/.lake/build/real"), os.path.join(r, "sealed/src/.lake/build/lib"))))
    libs_refused("a sealed file with other bytes than SEAL lists", "not the bytes that SEAL lists",
                 plant=lambda r: open(os.path.join(r, core), "wb").write(b"cOre"))
    libs_refused("a sealed file that SEAL lists and that is not there", "the sealed file",
                 plant=lambda r: os.remove(os.path.join(r, core)))
    libs_refused("a sealed path that leaves the sealed tree", "of another form",
                 seal=f"file {'0' * 64}  .lake/build/lib/lean/../../../../x.olean\n")
    libs_refused("no compiled file of the sealed build", "0 files of the sealed build", seal="ideil-seal 1\n")
    libs_refused("no file of phase A that the sealed build did not make", "and 0 of phase A",
                 taken={"f1/lib/lean/Product/Core.olean": b"core"})
    libs_refused("an existing folder for the result", "exists", plant=lambda r: os.mkdir(os.path.join(r, "libs")))
    for name, path in (("of the library Std", "f5/lib/lean/Std/Extra.olean"), ("LakeMain", "f5/lib/lean/LakeMain.olean"),
                       ("under init in small letters", "f5/lib/lean/init/Prelude.olean"),
                       ("of PILean's tests", "f5/lib/lean/PILeanTest/Audit.olean")):
        libs_refused(f"a module {name}", "a library that the audit reads from its own folders",
                     taken=dict(copies, **{path: b"x"}))
    libs_refused("a root that differs only in letter case from a sealed one", "differs only in letter case",
                 taken=dict(copies, **{"f5/lib/lean/product/Extra.olean": b"x"}))
    libs_refused("a module that differs only in letter case from a sealed one", "differs only in letter case",
                 taken=dict(copies, **{"f5/lib/lean/Product/core.olean": b"x"}))
    libs_refused("a manifest of the copies with an entry of another form", "an entry of another form",
                 plant=lambda r: open(os.path.join(r, "a.manifest"), "w").write(
                     '{"schema": "%s", "dirs": [], "files": {"f5/lib/lean/Verso.olean": "x"}}' % SCHEMA))
    libs_refused("a manifest of the copies nested without end", "cannot be read, or the manifest",
                 plant=lambda r: open(os.path.join(r, "a.manifest"), "w").write("[" * 100_000))
    libs_refused("a SEAL that is a symbolic link", "SEAL is not a regular file", plant=lambda r: (
        os.rename(os.path.join(r, "sealed/SEAL"), os.path.join(r, "SEAL.real")),
        os.symlink(os.path.join(r, "SEAL.real"), os.path.join(r, "sealed/SEAL"))))
    libs_refused("a sealed src that is a symbolic link", "src is not a folder", plant=lambda r: (
        os.rename(os.path.join(r, "sealed/src"), os.path.join(r, "src.real")),
        os.symlink(os.path.join(r, "src.real"), os.path.join(r, "sealed/src"))))
    libs_refused("copies whose folder is a symbolic link", "phase A's copies cannot be read", plant=lambda r: (
        os.rename(os.path.join(r, "a"), os.path.join(r, "a.real")), os.symlink(os.path.join(r, "a.real"), os.path.join(r, "a"))))
    try:
        libs("manifest-exists", sealed_files, copies, lambda r: open(os.path.join(r, "libs.manifest"), "w").close())
        said = ""
    except Refused as e:
        said = str(e)
    expect("audit-libs refuses: an existing manifest for the result, before a folder is made",
           said.endswith("libs.manifest exists") and not os.path.exists(os.path.join(t, "libs-manifest-exists", "libs")))
    lines, r = libs("under-sealed-root", sealed_files, dict(copies, **{"f1/lib/lean/Product/Tests/Extra.olean": b"x"}))
    expect("audit-libs: a module of phase A under a root of the sealed build is copied, counted and named",
           "4 of the manual and its packages, and 1 of modules under a root of the sealed build that the sealed build did "
           "not compile" in lines[0] and "under-sealed-root Product/Tests/Extra" in lines
           and os.path.exists(os.path.join(r, "libs/a1/lib/lean/Product/Tests/Extra.olean")))
    lines, r = libs("package-in-capitals", dict(sealed_files, **{pk + "PILEAN/" + lib + "PILean/More.olean": b"more"}), copies)
    expect("audit-libs: the audit's own package is left out in any letter case",
           not any("PILean" in p for p in scan(os.path.join(r, "libs"))["files"]))
    # the limits of the folders together: values that the take of phase A's copies alone keeps (19
    # entries, 28 bytes), lowered after the take, and passed only by the sealed build's files with it
    many = dict(sealed_files, **{lib + f"Many/M{i}.olean": b"m" for i in range(16)})
    for limit, value, sealed in (("MAX_ENTRIES", 19, many), ("MAX_BYTES", 28, sealed_files)):
        kept = globals()[limit]
        try:
            libs_refused(f"more than the limit {limit} in the folders together", "the audit's folders: more than",
                         sealed=sealed, plant=lambda r, limit=limit, value=value: globals().__setitem__(limit, value))
        finally:
            globals()[limit] = kept
    # hostile pages whose reading must take time that grows with their length and no faster: a
    # reader that tries each start against the rest of the page does not end on these
    case("a long page of starts of an own page's element", 1, outside,
         put("site/Guide/long.html", "<div " + 'data-pilean-page="' * 400_000 + "<"))
    case("a long numeric character reference", 1, "a NUL character, or character references",
         put("site/Guide/long.html", "<p>&#" + "9" * 8_000_000 + ";</p>"))
    case("a long chapter page of figures that are not blocks", 1, "that is not a block of the renderer's form",
         put(chapter + "/long.html", '<figure class="pilean-figure"></figure>' * 400_000))
    case("a long page of source lines without a figure", 1, not_whole,
         put("site/Guide/long.html", '<span class="pilean-figure-source">' * 60_000))
    case("many problems are kept up to the bound", 1, "and 160 more",
         put("site/Guide/long.html", '<span class="pilean-figure-source">' * 60_000))
    case("more forms than the bound", 3, "more than 100000 figure blocks, own pages and list entries",
         put("site/Guide/long.html", '<span class="pilean-figure-source">' * 400_000))


def raises(kind, fn):
    """Whether fn() raises an exception of the class kind."""
    try:
        fn()
    except kind:
        return True
    return False


def selftest():
    """Plants for every rule: names and entries refused, the manifest, the copy, the late change,
    the rewriting of listed files only, the version, identity and Info.plist forms, the signature
    policy, the tool check, and the figures (figures_selftest: the audit's output against the
    records, the manifest and the pages; the audit's folders). Returns the exit status."""
    bad = []

    def expect(name, cond):
        """Print one result line; remember a failure."""
        print(("  ok   " if cond else "  FAIL ") + name)
        if not cond:
            bad.append(name)

    def refused(fn):
        """Whether fn() raises Refused."""
        try:
            fn()
        except Refused:
            return True
        return False
    with tempfile.TemporaryDirectory(prefix="release-data-selftest.") as t:
        # the libraries that come with the app: the list's form, and the bundle's folder against SEAL
        lst = os.path.join(t, "libraries.txt")
        with open(lst, "w") as f:
            f.write("leancad libleancad_LeanKernel.dylib LeanKernel -\nview - CadView,Cad leancad\n")
        expect("the list of libraries gives its plugins", lean_lib_plugins(lst) == ["libleancad_LeanKernel.dylib"])
        for bad_line in ("x ../lib.dylib R -", "x libx.dylib R", "x libx.so R -", "x - R,../y -",
                         "x libx.dylib R -\ny libx.dylib S -"):
            with open(lst, "w") as f:
                f.write(bad_line + "\n")
            expect(f"a list with {bad_line!r} is refused", refused(lambda: lean_lib_plugins(lst)))
        app = os.path.join(t, "libapp")
        os.makedirs(os.path.join(app, LEAN_LIBS, "leancad"))
        os.makedirs(os.path.join(app, "Contents", "Frameworks"))
        files = {LEAN_LIBS_LIST: b"leancad libk.dylib LeanKernel -\n", "leancad/LeanKernel.olean": b"olean"}
        for rel, data in files.items():
            with open(os.path.join(app, LEAN_LIBS, rel), "wb") as f:
                f.write(data)
        with open(os.path.join(app, "Contents", "Frameworks", "libk.dylib"), "wb") as f:
            f.write(b"plugin")
        seal = {("file", f"{LEAN_LIBS_BUILD}/{rel}"): hashlib.sha256(data).hexdigest()
                for rel, data in files.items()}
        probs, plugins = lean_libs_problems(app, seal)
        expect("the sealed build's libraries pass", probs == [] and plugins == {"Contents/Frameworks/libk.dylib"})
        expect("a file of the libraries that the sealed build did not make is named",
               any("not a file of the sealed build" in p for p in
                   lean_libs_problems(app, dict(list(seal.items())[:1]))[0]))
        seal2 = dict(seal)
        seal2[("file", f"{LEAN_LIBS_BUILD}/leancad/Other.olean")] = "0" * 64
        expect("a module of the sealed build left out of the bundle is named",
               f"{LEAN_LIBS}/leancad/Other.olean: missing" in lean_libs_problems(app, seal2)[0])
        with open(os.path.join(app, LEAN_LIBS, "leancad/LeanKernel.olean"), "wb") as f:
            f.write(b"changed")
        expect("a changed module is named",
               f"{LEAN_LIBS}/leancad/LeanKernel.olean: not as SEAL lists it" in lean_libs_problems(app, seal)[0])
        os.remove(os.path.join(app, "Contents", "Frameworks", "libk.dylib"))
        expect("a plugin that the list names and the bundle lacks is named",
               "Contents/Frameworks/libk.dylib: missing" in lean_libs_problems(app, seal)[0])

        def tree(name, extra):
            """A small honest tree at t/name, with extra(root) applied."""
            r = os.path.join(t, name)
            os.makedirs(os.path.join(r, "html-multi", "-verso-data"))
            with open(os.path.join(r, "html-multi", "index.html"), "wb") as f:
                f.write(b'<meta name="ideil-source-url" content="https://github.com/o/r/blob/main">'
                        b'<!--ideil-identity-->x<!--/ideil-identity--> <a href="https://github.com/o/r/blob/main/a">')
            with open(os.path.join(r, "logo.png"), "wb") as f:
                f.write(b"png")
            extra(r)
            return r
        honest = tree("honest", lambda r: None)
        n, _ = take(honest, os.path.join(t, "copy"), os.path.join(t, "m.json"))
        expect("an honest tree is taken", n == 4 and os.path.isfile(os.path.join(t, "copy", "logo.png")))
        expect("the copy equals the manifest", compare(scan(os.path.join(t, "copy")),
                                                      load_manifest(os.path.join(t, "m.json"))) == [])

        def plant(name, fn):
            """take() of an honest tree with fn applied refuses it, and writes nothing outside."""
            r = tree(name, fn)
            ok = refused(lambda: take(r, os.path.join(t, name + "-copy"), os.path.join(t, name + ".json")))
            expect(f"refused: {name}", ok and not os.path.exists(os.path.join(t, "victim.html")))
        victim_dir = os.path.join(t, "victimdir")
        os.makedirs(victim_dir)
        plant("newline name", lambda r: os.makedirs(os.path.join(r, "q\n" + victim_dir)))
        plant("tab name", lambda r: open(os.path.join(r, "a\tb.html"), "w").close())
        plant("long name", lambda r: open(os.path.join(r, "x" * 250 + ".html"), "w").close())
        plant("10,000-character path", lambda r: deep(r, ["d" * 200] * 50))
        plant("a path of 1,206 bytes in 6 folders", lambda r: deep(r, ["d" * 200] * 6))
        plant("blank, quote and $( name", lambda r: open(os.path.join(r, "a $(touch x)'.html"), "w").close())
        plant("non-ASCII name", lambda r: open(os.path.join(r, "é.html"), "w").close())
        plant("bidi name", lambda r: open(os.path.join(r, "a‮gnp.html"), "w").close())
        plant("symbolic link", lambda r: os.symlink(victim_dir, os.path.join(r, "html-multi", "l")))
        plant("FIFO", lambda r: os.mkfifo(os.path.join(r, "f")))
        plant("hard link", lambda r: os.link(os.path.join(r, "logo.png"), os.path.join(r, "logo2.png")))
        plant("setuid bit", lambda r: os.chmod(os.path.join(r, "logo.png"), 0o4755))
        plant("fat Mach-O", lambda r: open(os.path.join(r, "fat"), "wb").write(
            struct.pack(">II", 0xCAFEBABE, 1) + bytes(64)))
        expect("a leading dash is accepted (the manual's -verso-data)", name_fault("-verso-data") is None)
        expect("'..' is refused", name_fault("..") is not None)
        # a late change: SRC changes after the copy (the second walk)
        late = tree("late", lambda r: None)
        orig = scan
        globals()["scan"] = lambda root: (open(os.path.join(late, "added"), "w").close(), orig(root))[1]
        try:
            expect("an entry added during the copy is refused",
                   refused(lambda: take(late, os.path.join(t, "late-copy"), os.path.join(t, "late.json"))))
        finally:
            globals()["scan"] = orig
        # check: a changed, an added and a removed file
        c = os.path.join(t, "copy")
        m = os.path.join(t, "m.json")
        with open(os.path.join(c, "extra"), "w") as f:
            f.write("x")
        expect("check names an added file", compare(scan(c), load_manifest(m)) == ["not in the phase-A manifest: extra"])
        os.remove(os.path.join(c, "extra"))
        with open(os.path.join(c, "logo.png"), "wb") as f:
            f.write(b"PNG")
        expect("check names a changed file", compare(scan(c), load_manifest(m)) == ["not the phase-A digest: logo.png"])
        os.symlink(victim_dir, os.path.join(c, "link"))
        expect("check refuses a symbolic link", refused(lambda: scan(c)))
        os.remove(os.path.join(c, "link"))
        # rewriting: only listed files, addressed under the given folder
        res = os.path.join(t, "res")
        os.makedirs(os.path.join(res, "html-multi"))
        with open(os.path.join(res, "html-multi", "index.html"), "wb") as f:
            f.write(b'<meta name="ideil-source-url" content="https://github.com/o/r/blob/main">'
                    b'<!--ideil-identity-->x<!--/ideil-identity--> "https://github.com/o/r/blob/main/a"')
        with open(os.path.join(res, "html-multi", "unlisted.html"), "wb") as f:
            f.write(b"<!--ideil-identity-->x<!--/ideil-identity-->")
        with open(os.path.join(victim_dir, "victim.html"), "wb") as f:
            f.write(b"<!--ideil-identity-->x<!--/ideil-identity-->")
        rewrite_listed(os.path.join(res, "html-multi"), m, "html-multi/", lambda d: stamp_identity(d, b"ID"))
        with open(os.path.join(res, "html-multi", "index.html"), "rb") as f:
            stamped = f.read()
        with open(os.path.join(res, "html-multi", "unlisted.html"), "rb") as f:
            unlisted = f.read()
        with open(os.path.join(victim_dir, "victim.html"), "rb") as f:
            victim = f.read()
        expect("the identity goes into a listed page", b"<!--ideil-identity-->ID<!--/" in stamped)
        expect("an unlisted page and a victim elsewhere are untouched",
               b">x<" in unlisted and b">x<" in victim)
        ref = "blob/" + "a" * 40
        expect("the Source links point at the commit",
               srclinks(os.path.join(res, "html-multi"), m, "html-multi/", ref) == ref
               and b"/blob/" + b"a" * 40 + b"/a" in open(os.path.join(res, "html-multi", "index.html"), "rb").read())
        expect("a rewrite through a symbolic link is refused",
               (os.symlink(os.path.join(victim_dir, "victim.html"), os.path.join(t, "l.html")) or True)
               and raises_os(lambda: rewrite_file(os.path.join(t, "l.html"), lambda d: d + b"!")))
        with open(os.path.join(res, "html-multi", "index.html"), "wb") as f:
            f.write(b'<meta name="ideil-source-url" content="https://evil/$(x)/blob/main">')
        expect("a Source address of another form is refused", refused(lambda: source_url(os.path.join(res, "html-multi"))))
        # values from the repository
        expect("the version 0.1.0 is taken", check_version('def version : String := "0.1.0"\n') == "0.1.0")
        for v in ("0.1/w /tmp/x", "0.1 x", "0.1\";x", "1", "0.1.0-" + "a" * 50, "$(id)"):
            expect(f"the version {v[:20]!r} is refused", refused(lambda v=v: check_version(f'def version : String := "{v}"')))
        expect("two version lines are refused", refused(lambda: check_version(
            'def version : String := "1.0"\ndef version : String := "2.0"\n')))
        expect("the toolchain name is taken", check_toolchain("leanprover/lean4:v4.36.0\n")[1] == "4.36.0")
        expect("a toolchain name with .. is refused", refused(lambda: check_toolchain("leanprover/lean4:v4.36.0/../..\n")))
        good_id = "0.1.0 (commit 0123456789ab, source 0123456789ab, inputs 0123456789ab, Lean 4.36.0, 1970-01-01)"
        expect("an identity of the release's form is taken", check_identity(good_id, "0.1.0") == good_id)
        expect("an identity with another version is refused", refused(lambda: check_identity(good_id, "0.2.0")))
        # Info.plist
        com = os.path.join(t, "Info.plist")
        with open(com, "wb") as f:
            plistlib.dump(INFO_PLIST, f)
        make_plist(com, os.path.join(t, "out.plist"), "0.1.0", good_id)
        with open(os.path.join(t, "out.plist"), "rb") as f:
            got = plistlib.load(f)
        expect("Info.plist is written from the fixed key set", got["CFBundleVersion"] == "0.1.0"
               and got["IDEiLBuildIdentity"] == good_id and set(got) == set(INFO_PLIST) | {"IDEiLBuildIdentity"})
        for key, val in (("LSEnvironment", {"DYLD_INSERT_LIBRARIES": "/tmp/x.dylib"}),
                         ("CFBundleURLTypes", [{"CFBundleURLSchemes": ["x"]}]),
                         ("NSPrincipalClass", "Other")):
            d = dict(INFO_PLIST)
            d[key] = val
            with open(com, "wb") as f:
                plistlib.dump(d, f)
            expect(f"a committed Info.plist with {key} is refused",
                   refused(lambda: make_plist(com, os.path.join(t, key + ".plist"), "0.1.0", good_id)))
        # the signature policy
        expect("an ad hoc GUI must carry adhoc and runtime", signing_policy("-", "Contents/MacOS/IDEiL") == (0x10002, {}))
        expect("the engine launcher may load the toolchain's libraries",
               signing_policy("-", "Contents/MacOS/ideil-engine-rt")[1] == NO_LV)
        # the tool check
        s = os.path.join(t, "s.sh")
        with open(s, "w") as f:
            f.write("f() { :; }\nf; /usr/bin/true | /usr/bin/perl -e 1\nsed -n p x # sed in a comment\n"
                    "echo 'perl in a string'; x=\"$(/bin/ls)\"\n")
        b = os.path.join(t, "tb.txt")
        with open(b, "w") as f:
            f.write("#tool /usr/bin/true\n#tool /bin/ls\n")
        probs, seen = tool_problems(b, [s])
        expect("the tool check names an unlisted tool and a bare name only",
               sorted(p.split(": ", 1)[1] for p in probs) == ["/usr/bin/perl is not on the trusted base's tool list",
                                                               "sed is run without an absolute path"]
               and seen == {"/usr/bin/true", "/usr/bin/perl", "/bin/ls"})
        # every form that hides a command or runs one from a variable is named, line by line
        hidden_forms = ['id="$(X="$t" bash scripts/identity.sh)"', "y=$(A=1 perl -e 1)", 'eval "curl http://x"',
                        "cmd=sed; $cmd -n p", "f() { :; }; f; awk 1 </dev/null", '"$(echo /usr/local/bin/evil)"',
                        "time  perl -e 1", "nice perl", "sudo perl", "/usr/bin/env -i FOO=1 perl -e 1", "coproc perl",
                        "$(echo /usr/local/bin/evil) -x", '"$1" -x', 'p="$tc/bin/perl"; "$p" build',
                        '/usr/bin/true \\\n  && perl -e 1', 'sealed_env() { /usr/bin/env -i "$@"; }',
                        'sealed_env "$lake" x']
        with open(s, "w") as f:
            f.write("\n".join(hidden_forms) + "\n")
        with open(b, "w") as f:
            f.write("#tool /usr/bin/true\n#tool /usr/bin/env\n")
        probs, _ = tool_problems(b, [s])
        lines = {int(p.split(":")[1]) for p in probs}
        want = set(range(1, 16)) | {17, 18}  # line 15 continues on 16; 17 defines the wrapper
        expect("every hidden or computed command form is named on its line",
               want - {17} <= lines and 17 not in lines and "s.sh:3: eval is refused" in probs)
        with open(s, "w") as f:
            f.write('PY=(/usr/bin/true -x)\nRD=("${PY[@]}" "$here/x.py")\n"${RD[@]}" a\n"${PY[@]}" b\n'
                    'lake="$tc/bin/lake"\n"$lake" build\n"$tc/bin/lean" --version\n')
        with open(b, "w") as f:
            f.write("#tool /usr/bin/true\n#tool <toolchain>/bin/lake\n#tool <toolchain>/bin/lean\n")
        probs, seen = tool_problems(b, [s])
        expect("command variables from absolute literals and the toolchain's programs pass",
               probs == [] and {"<toolchain>/bin/lake", "<toolchain>/bin/lean", "/usr/bin/true"} <= seen)
        py = os.path.join(t, "s.py")
        with open(py, "w") as f:
            f.write("import os, subprocess\ndef ok():\n    subprocess.run(['/usr/bin/true'])\n"
                    "def bad(tc, x):\n    subprocess.run([os.path.join(x, 'bin/perl')])\n"
                    "    subprocess.run(['/usr/bin/true'], shell=True)\n    os.system('perl')\n"
                    "    c = x\n    subprocess.run(c)\n    subprocess.Popen([x])\n"
                    "def wrap(cmd):\n    return subprocess.run(cmd)\nwrap(['perl'])\nwrap(['/usr/bin/true'])\n")
        with open(b, "w") as f:
            f.write("#tool /usr/bin/true\n")
        probs, _ = tool_problems(b, [py])
        lines = sorted({int(p.split(":")[1]) for p in probs})
        expect("Python: a computed program, shell=, os.system, a name and a wrapper's bare name are named",
               lines == [5, 6, 7, 9, 10, 13])
        # the forms that run a string as code or a file named at run time (each line one plant), and
        # the accepted forms beside them
        forms = ["trap 'perl -e 1' EXIT", 'bash -c "perl -e 1"', "/bin/sh -ec 'x'",
                 "/usr/bin/python3 -I -S -c \"import os; os.system('x')\"", "/usr/bin/python3 -m json.tool",
                 "/usr/bin/python3 x.py", """/usr/bin/awk 'BEGIN{system("x")}'""",
                 """/usr/bin/awk '{ print | "sh" }'""", """/usr/bin/awk 'BEGIN { "date" | getline d }'""",
                 "/usr/bin/awk -f prog.awk x", ". /tmp/computed", 'source "$x/thing"',
                 'here="$(/usr/bin/mktemp -d)"; source "$here/x.sh"', 'PY=(/usr/bin/python3 -c)',
                 '"${PY[@]}" "print(1)"']
        accepted = ["f() { :; }", "trap f EXIT", "trap - INT", '/usr/bin/python3 -I -S "$here/tree-export.py"',
                    "/usr/bin/python3 --version",
                    "/usr/bin/awk -v k=1 '$1 == k || $2 == k { print $2 }' x",
                    'here="$(cd "$(/usr/bin/dirname "${BASH_SOURCE[0]}")" && pwd -P)"', 'source "$here/release-lib.sh"']
        with open(s, "w") as f:
            f.write("\n".join(forms + accepted) + "\n")
        with open(b, "w") as f:
            f.write("#tool /usr/bin/python3\n#tool /usr/bin/awk\n#tool /bin/sh\nscripts/tree-export.py\nscripts/release-lib.sh\n")
        probs, _ = tool_problems(b, [s])
        flines = {int(p.split(":")[1]) for p in probs if not p.endswith("tool list") and "without an absolute" not in p}
        # (line 14 defines the array that line 15 runs; the accepted forms' own assignment of `here` is its
        # second one in the file, after the planted one on line 13)
        expect("every form that runs a string as code or a file named at run time is named on its line, "
               "and only those", flines == (set(range(1, len(forms) + 1)) - {14}) | {15, len(forms) + 7})
        # the refused forms: what a launcher starts is judged too, a shell or Python runs only a trusted
        # script, sed and awk programs are literals of their closed grammar, a command inside arithmetic
        # is a command, a source names a trusted script (each line one plant)
        closed = ["echo $(( $(/usr/bin/id -u) + 1 ))", "y=$(( $(/usr/bin/id -u) + 1 ))",
                  "[ $(( $(/usr/bin/whoami) )) ]", "/bin/bash -o errexit -c 'x'", "/bin/bash --norc -c 'x'",
                  "/bin/bash /tmp/x.sh", "/usr/bin/sandbox-exec -p '(version 1)' /bin/sh -c 'x'",
                  "/usr/bin/sandbox-exec -f p.sb /bin/bash -c x", "/usr/bin/nohup sh -c x", "/usr/bin/nohup /bin/sh -c x",
                  'source "$here/../x.sh"', 'source "$here/other.sh"', "/usr/bin/python3 -I -S /tmp/evil.py",
                  "/usr/bin/python3 -I -S -- x.py", "/usr/bin/python3 -IS x.py",
                  "/usr/bin/python3 -I -S -X importtime \"$here/tree-export.py\"",
                  "/usr/bin/python3 -I -S -E \"$here/tree-export.py\"", "/usr/bin/python3 -S \"$here/tree-export.py\"",
                  "/usr/bin/sed 'w;p' x", "/usr/bin/sed -e 'e date' x",
                  "/usr/bin/sed 'w /tmp/out' x", "/usr/bin/sed 's/a/b/w /tmp/out' x", "/usr/bin/sed -i '' 's/a/b/' x",
                  '/usr/bin/sed "s|^|$f|" x', "/usr/bin/awk 'BEGIN { print \"x\" > \"/tmp/out\" }'",
                  "/usr/bin/awk -v x=1 'BEGIN { while ((getline l < \"/tmp/f\") > 0) print l }'",
                  '/usr/bin/awk "{ print $1 }" x', "/usr/bin/env -i HOME=/x /bin/bash -c x",
                  "/usr/bin/xargs -0 /bin/sh -c x", "exec /bin/sh -c 'x'", "command -p /bin/sh -c 'x'",
                  "/usr/bin/env -S 'sh -c x'", "/bin/bash"]
        fine = ['here="$(cd "$(/usr/bin/dirname "${BASH_SOURCE[0]}")" && pwd -P)"', 'root="$(cd "$here/.." && pwd -P)"',
                '/bin/bash "$here/release-lib.sh" a', "/bin/bash scripts/release-lib.sh", '/bin/bash "$root/scripts/release-lib.sh"',
                "/usr/bin/python3 -I -S - <<'PY'\nx = 1\nPY", "/usr/bin/sed -n '1s/^# id: //p' m",
                "/usr/bin/sed 's|/|--|g; s|:|---|g' m", "/usr/bin/sed -n '/^a/,/b$/p' m", "/usr/bin/sed '/^$/d' m",
                "/usr/bin/awk '$1 >= 2 { print $1 }' m", 't=$(( $(/bin/date +%s) - 1 ))',
                '/usr/bin/env -i HOME=/x /usr/bin/python3 -I -S "$here/tree-export.py"']
        with open(s, "w") as f:
            f.write("\n".join(closed + fine) + "\n")
        with open(b, "w") as f:
            f.write("#tool /usr/bin/python3\n#tool /usr/bin/awk\n#tool /bin/sh\n#tool /bin/bash\n#tool /usr/bin/env\n"
                    "#tool /usr/bin/xargs\n#tool /usr/bin/sed\n#tool /usr/bin/sandbox-exec\n#tool /usr/bin/nohup\n"
                    "#tool /bin/date\n#tool /usr/bin/perl\n#tool /usr/bin/dirname\nscripts/tree-export.py\n"
                    "scripts/release-lib.sh\n")
        probs, _ = tool_problems(b, [s])
        clines = {int(p.split(":")[1]) for p in probs if p.startswith("s.sh:")}
        expect("every closed-form plant is named on its line (launchers, shells, Python, sed, awk, arithmetic, "
               "source), and no accepted form", clines == set(range(1, len(closed) + 1))
               and [p for p in probs if p.startswith("tb.txt:")] ==
               ["tb.txt: the tool /usr/bin/perl is none of the kinds the check knows (a leaf tool, a launcher, an "
                "interpreter): classify it in release-data.py"])
        # each form that once hid a program from this check, alone in a script, is named, with the rule
        # that names it (the arithmetic of a variable's value, a case arm, an assignment in front of a
        # command or for env, the builtins that run code, git's configuration and subcommands, Python
        # from a here-document that is not quoted, the variables a trusted path starts from, awk's calls)
        sq = "'"
        evasions = [
            ("a command in a variable's value used in arithmetic", "a=(); i=" + sq + "x[$(/tmp/evil)]" + sq +
             "; echo $(( i ))", "i is used in arithmetic"),
            ("let", "let " + sq + "x[$(/tmp/evil)]=1" + sq, "let is refused"),
            ("an awk print with >=", "/usr/bin/awk " + sq + '{print >= "/tmp/x"}' + sq, "an output redirection"),
            ("an awk call of a function outside the list", "/usr/bin/awk " + sq + '{ sy" "stem("x") }' + sq,
             "calls stem"),
            ("BASH_ENV in front of a trusted script", 'BASH_ENV=/tmp/evil /bin/bash "$here/release-lib.sh"',
             "BASH_ENV=... in front of a command"),
            ("a trusted script run with -c after it", '/bin/bash "$here/release-lib.sh" -c x', "here is set 0 times"),
            ("a program in a case arm", "case x in x) /tmp/evil ;; esac", "/tmp/evil is not on"),
            ("enable -f", "enable -f /tmp/evil.dylib evil", "enable is refused"),
            ("BASH_ENV given by env", '/usr/bin/env BASH_ENV=/tmp/evil /bin/bash "$here/release-lib.sh"',
             "env sets BASH_ENV"),
            ("an escaped eval", "\\eval /bin/echo", "eval is refused"),
            ("export -f", "export -f f", "function attribute"),
            ("git -c alias", "/usr/bin/git -c alias.x=" + sq + "!sh -c y" + sq + " x", "git -c alias.x"),
            ("git -c core.pager", "/usr/bin/git -c core.pager=" + sq + "sh -c x" + sq + " log", "git -c core.pager"),
            ("git -c diff.external", "/usr/bin/git -c diff.external=/tmp/evil diff", "git -c diff.external"),
            ("git -c core.hooksPath", "/usr/bin/git -c core.hooksPath=/tmp/h commit -m x", "git -c core.hooksPath"),
            ("here set to another folder", 'here=/tmp/evil\n/bin/bash "$here/release-lib.sh"', "here=/tmp/evil"),
            ("here set to another folder for Python", 'here=/tmp/evil\n/usr/bin/python3 -I -S "$here/release-data.py" x',
             "here=/tmp/evil"),
            ("mapfile -C", "mapfile -C " + sq + "/bin/sh -c x" + sq + " -c 1 a < f", "mapfile is refused"),
            ("PROMPT_COMMAND", "PROMPT_COMMAND=" + sq + "/bin/echo x" + sq, "PROMPT_COMMAND is set"),
            ("Python from an unquoted here-document", "/usr/bin/python3 -I -S - <<PY\nimport os; os.system('$x')\nPY",
             "not a here-document quoted"),
            ("root taken from the working folder", 'cd /tmp/evil\nroot=$PWD\n/bin/bash "$root/scripts/release-lib.sh"',
             "root=$PWD"),
            ("awk's system with a blank before its parenthesis", "/usr/bin/awk " + sq + '{ system ("/tmp/evil") }' + sq,
             "calls system"),
            ("a quoted git", '"/usr/bin/git" -c core.pager=/tmp/evil log', "git -c core.pager"),
            ("eval with an escaped letter", "e\\val /bin/echo x", "eval is refused"),
            ("a subscript assigned from a command", "x[$(/tmp/evil)]=1", "the subscript"),
            ("a subscript inside a quoted expansion", 'a=(1); /bin/echo "${a[$(/tmp/evil)]}"', "the subscript"),
            ("Python from a here-document with another tag", "/usr/bin/python3 -I -S - <<" + sq + "EOF" + sq +
             "\nimport os\nEOF", "not a here-document quoted"),
            ("git -c core.sshCommand", "/usr/bin/git -c core.sshCommand=/tmp/evil status", "git -c core.sshCommand"),
            ("git --exec-path", "/usr/bin/git --exec-path=/tmp/evil status", "git --exec-path"),
            ("a program in the second arm of a one-line case", "case x in a) : ;; b|c) /tmp/evil ;; esac",
             "/tmp/evil is not on"),
            ("a nameref for here", 'declare -n here=x; x=/tmp/evil; /bin/bash "$here/release-lib.sh"', "nameref"),
            ("here read from a file", 'here="$(cd "$(/usr/bin/dirname "${BASH_SOURCE[0]}")" && pwd -P)"\n'
             'read -r here < /tmp/f\n/bin/bash "$here/release-lib.sh"', "here is set by read"),
            ("an arithmetic command", "x=" + sq + "a[$(/tmp/evil)]" + sq + "; (( x ))", "an arithmetic command"),
            ("[[ -eq ]]", "x=" + sq + "a[$(/tmp/evil)]" + sq + "; [[ $x -eq 1 ]]", "evaluates its operands"),
            ("PYTHONSTARTUP given by env",
             '/usr/bin/env PYTHONSTARTUP=/tmp/evil.py /usr/bin/python3 -I -S "$here/release-data.py" x',
             "env sets PYTHONSTARTUP"),
            ("root set by printf -v", 'printf -v root %s /tmp/evil; /bin/bash "$root/scripts/release-lib.sh"',
             "root is set by printf -v"),
            ("git -c alias of a subcommand", "/usr/bin/git -c alias.status=" + sq + "!/tmp/evil" + sq + " status",
             "git -c alias.status"),
            ("a file's text used in arithmetic", 't="$(/bin/cat /tmp/f)"; /bin/echo $(( t + 1 ))',
             "t is used in arithmetic"),
            ("Python fed by a pipe", "/bin/cat /tmp/p.py | /usr/bin/python3 -I -S - <<" + sq + "PY" + sq + "\nPY",
             "not a here-document quoted"),
            ("a loader variable in front of a command", "DYLD_INSERT_LIBRARIES=/tmp/evil.dylib /bin/date",
             "DYLD_INSERT_LIBRARIES=... in front"),
            ("an escaped trap", "\\trap " + sq + "/tmp/evil" + sq + " EXIT", "trap runs the string"),
            ("git clone", "/usr/bin/git -C x clone --upload-pack=/tmp/evil a b", "git clone is not"),
            ("$[...] arithmetic", "x=" + sq + "a[$(/tmp/evil)]" + sq + "; /bin/echo $[ x ]", "$[...]"),
            ("a command substitution in an unquoted here-document", "/bin/cat >/dev/null <<TXT\n$(/tmp/evil)\nTXT",
             "the here-document TXT is not quoted"),
            ("a backquote in an unquoted here-document", "/bin/cat >/dev/null <<TXT\n`/tmp/evil`\nTXT",
             "the here-document TXT is not quoted"),
            ("two here-documents on the line of python3",
             "/usr/bin/python3 -I -S - <<PY 3<<" + sq + "PY" + sq + "\nprint(1)\nPY\nx\nPY", "not a here-document quoted"),
            ("BASH_ENV set by read under set -a", 'set -a\nread -r BASH_ENV <<< /tmp/evil\n/bin/bash "$here/identity.sh"',
             "set -a"),
            ("BASH_ENV set by printf -v under set -o allexport",
             'set -o allexport\nprintf -v BASH_ENV %s /tmp/evil\n/bin/bash "$here/identity.sh"', "set -a"),
            ("BASH_ENV set by a default expansion under set -a",
             'set -ea\n: "${BASH_ENV:=/tmp/evil}"\n/bin/bash "$here/identity.sh"', "set -a"),
            ("a function name read from a here-document", "/bin/cat >/dev/null <<" + sq + "TXT" + sq +
             "\nperl() {\nTXT\nperl -e x", "perl is run without an absolute path"),
            ("a function defined only inside a self-test", "x_selftest() {\n  perl() { :; }\n}\nperl -e x",
             "perl is run without an absolute path"),
            ("unset -f of a function", "perl() { :; }\nunset -f perl\nperl -e x", "unset of a function"),
            ("unset of a function name", "perl() { :; }\nunset perl\nperl -e x", "unset of a function"),
            ("a compiler plug-in", "/usr/bin/cc -fplugin=/tmp/evil.dylib -c -x c /dev/null", "cc -fplugin"),
            ("xcrun starting python3 -c", "/usr/bin/xcrun python3 -c x", "python3 -c"),
            ("a wrapper starting bash -c", "run() { shift 2; \"$@\"; }\nrun a b /bin/bash -c x", "bash -c x"),
            ("a wrapper starting awk's system", "run() { shift 2; \"$@\"; }\nrun a b /usr/bin/awk " + sq +
             'BEGIN{system("x")}' + sq, "an awk program that runs a command"),
            ("a wrapper starting sed's e", "run() { shift 2; \"$@\"; }\nrun a b /usr/bin/sed -n " + sq + "1e x" + sq +
             " f", "a sed program outside"),
            ("a wrapper starting python3 -c", "sealed_env() { /usr/bin/env -i \"$@\"; }\n"
             "sealed_env /usr/bin/python3 -c x", "python3 -c"),
            ("Python: bash -c in a list", "/usr/bin/python3 -I -S - <<" + sq + "PY" + sq +
             "\nimport subprocess\nsubprocess.run(['/bin/bash', '-c', 'x'])\nPY", "bash -c runs a string"),
            ("Python: env starting a program off the list", "/usr/bin/python3 -I -S - <<" + sq + "PY" + sq +
             "\nimport subprocess\nsubprocess.run(['/usr/bin/env', '/usr/bin/perl', '-e', 'x'])\nPY",
             "env starts /usr/bin/perl"),
            ("Python: __import__", "/usr/bin/python3 -I -S - <<" + sq + "PY" + sq +
             "\n__import__('os').system('x')\nPY", "__import__ runs"),
            ("Python: exec", "/usr/bin/python3 -I -S - <<" + sq + "PY" + sq + "\nexec('x')\nPY", "exec runs"),
            ("Python: eval of compile", "/usr/bin/python3 -I -S - <<" + sq + "PY" + sq +
             "\neval(compile('x', 'x', 'exec'))\nPY", "eval runs"),
            ("Python: a name imported from subprocess", "/usr/bin/python3 -I -S - <<" + sq + "PY" + sq +
             "\nfrom subprocess import run\nrun(['/tmp/evil'])\nPY", "from subprocess import run"),
            ("Python: a name imported from os", "/usr/bin/python3 -I -S - <<" + sq + "PY" + sq +
             "\nfrom os import execv\nexecv('/bin/sh', ['sh'])\nPY", "from os import execv"),
            ("Python: getattr on os", "/usr/bin/python3 -I -S - <<" + sq + "PY" + sq +
             "\nimport os\ngetattr(os, 'sys' + 'tem')('x')\nPY", "getattr on os"),
            ("Python: subprocess under another name", "/usr/bin/python3 -I -S - <<" + sq + "PY" + sq +
             "\nimport subprocess as sp\nsp.run(['/tmp/evil'])\nPY", "import subprocess as sp"),
            ("Python: os under another name", "/usr/bin/python3 -I -S - <<" + sq + "PY" + sq +
             "\nimport os as o\no.posix_spawn('/bin/sh', ['sh'], {})\nPY", "import os as o"),
            ("git fetch outside the fetching script", "/usr/bin/git -C x fetch -q --no-tags origin r",
             "git fetch is not a subcommand"),
            ("git config outside the fetching script", "/usr/bin/git -C x config --get remote.origin.url",
             "git config is not a subcommand"),
            ("a graft file other than /dev/null", "GIT_GRAFT_FILE=/tmp/g /usr/bin/git -C x status --porcelain",
             "GIT_GRAFT_FILE is given '/tmp/g'"),
            ("a graft file given by env", "/usr/bin/env GIT_GRAFT_FILE=/tmp/g /usr/bin/git -C x status --porcelain",
             "GIT_GRAFT_FILE is given '/tmp/g'"),
        ]
        missed = []
        for what, body, rule in evasions:
            with open(s, "w") as f:
                f.write("#!/bin/bash\n" + body + "\n")
            probs, _ = tool_problems(os.path.join(HERE, "trusted-base.txt"), [s])
            if not any(rule in p for p in probs):
                missed.append(f"{what}: {probs[:2]}")
        expect(f"each of the {len(evasions)} forms that once hid a program is named by its rule"
               + (f" (missed: {missed})" if missed else ""), not missed)
        # the forms the check does not know: each passes it and runs code. The check is a pattern
        # check over the scripts' own forms, not a parser of bash or Python; what a release runs is
        # fixed by the trusted-base digest and by review (docs/design/proofs-package.md, "What the
        # tool check reads"). A form closed later moves to the list above.
        known_pass = [
            ("a relative trusted path after a cd elsewhere", 'cd /tmp/evil && /bin/bash scripts/identity.sh'),
            ("a trusted script appended to through a redirection",
             'exec 3>>"$here/identity.sh"\nprintf x >&3\n/bin/bash "$here/identity.sh"'),
            ("a function defined after its call", "perl -e x\nperl() { :; }"),
            ("a function defined in a branch that never runs", "if false; then\n  perl() { :; }\nfi\nperl -e x"),
            ("HOME in front of git (its configuration file)", 'HOME=/tmp/evil /usr/bin/git -C x status --porcelain'),
            ("Python: asyncio's shell", "/usr/bin/python3 -I -S - <<" + sq + "PY" + sq +
             "\nimport asyncio\nasyncio.run(asyncio.create_subprocess_shell('x'))\nPY"),
            ("Python: ctypes' system", "/usr/bin/python3 -I -S - <<" + sq + "PY" + sq +
             "\nimport ctypes\nctypes.CDLL(None).system(b'x')\nPY"),
            ("Python: ctypes loading a library", "/usr/bin/python3 -I -S - <<" + sq + "PY" + sq +
             "\nimport ctypes\nctypes.CDLL('/tmp/evil.dylib')\nPY"),
            ("Python: git's options in a starred list", "/usr/bin/python3 -I -S - <<" + sq + "PY" + sq +
             "\nimport subprocess\na = ['-c', 'alias.x=!/tmp/evil']\nsubprocess.run(['/usr/bin/git', *a, 'x'])\nPY"),
            ("Python: importlib", "/usr/bin/python3 -I -S - <<" + sq + "PY" + sq +
             "\nimport importlib\nimportlib.import_module('subprocess').run(['/tmp/evil'])\nPY"),
            ("Python: a trusted script appended to, then run", "/usr/bin/python3 -I -S - <<" + sq + "PY" + sq +
             "\nimport subprocess\nopen('/tmp/s/identity.sh', 'a').write('x')\n"
             "subprocess.run(['/bin/bash', '/tmp/s/identity.sh'])\nPY"),
            ("Python: pickle", "/usr/bin/python3 -I -S - <<" + sq + "PY" + sq +
             "\nimport pickle\npickle.loads(b'x')\nPY"),
            ("Python: a module from a changed search path", "/usr/bin/python3 -I -S - <<" + sq + "PY" + sq +
             "\nimport sys\nsys.path.insert(0, '/tmp/evil')\nimport evilmod\nPY"),
        ]
        caught = []
        for what, body in known_pass:
            with open(s, "w") as f:
                f.write("#!/bin/bash\nhere=\"$(cd \"$(/usr/bin/dirname \"${BASH_SOURCE[0]}\")\" && pwd -P)\"\n"
                        + body + "\n")
            probs, _ = tool_problems(os.path.join(HERE, "trusted-base.txt"), [s])
            if probs:
                caught.append(f"{what}: {probs[:1]}")
        expect(f"each of the {len(known_pass)} forms the check does not know passes it (held by the "
               "trusted-base digest and review; move a form it now names to the list above)"
               + (f" (named: {caught})" if caught else ""), not caught)
        with open(py, "w") as f:
            f.write("import subprocess\ndef f(x):\n    subprocess.run(['/usr/bin/git', '-c', 'core.pager=/tmp/evil', 'log'])\n"
                    "    subprocess.run(['/usr/bin/git', 'clone', x])\n"
                    "    subprocess.run(['/usr/bin/git', '-c', 'core.hooksPath=/dev/null', 'rev-parse', 'HEAD'])\n")
        probs, _ = tool_problems(os.path.join(HERE, "trusted-base.txt"), [py])
        expect("Python: git's -c values and literal subcommands are held to the same closed sets",
               sorted(int(p.split(":")[1]) for p in probs) == [3, 4])
        # and the forms the release's scripts use for these are accepted
        with open(s, "w") as f:
            f.write('#!/bin/bash\nhere="$(cd "$(/usr/bin/dirname "${BASH_SOURCE[0]}")" && pwd -P)"\n'
                    'root="$(cd "$here/.." && pwd -P)"\nt=$(/bin/date +%s); i=0; i=$((i + 1))\n'
                    'echo "$(( $(/bin/date +%s) - t )) s $i"\n'
                    'case "$x" in a) /bin/date ;; b|c) /bin/date ;; esac\n'
                    'LC_ALL=C /usr/bin/sort x; /usr/bin/env -i PATH=/usr/bin:/bin HOME="$root" /bin/date\n'
                    '/usr/bin/git -c core.hooksPath=/dev/null -C "$root" ls-files -z --others -- x\n'
                    '/bin/bash "$here/release-lib.sh" a; /bin/bash "$root/scripts/release-lib.sh"\n'
                    "/usr/bin/python3 -I -S - x <<'PY'\nimport sys\nPY\n"
                    "/usr/bin/awk '$1 >= 2 { print substr($1, 1, 3) }' x\n")
        probs, _ = tool_problems(os.path.join(HERE, "trusted-base.txt"), [s])
        expect("the accepted forms of these rules pass", probs == [] or print(probs))
        # the fetching script alone may fetch and read a setting; even there a write of a setting and
        # a fetch option that names a program are refused, and grafts are turned off only by /dev/null
        fp = os.path.join(t, "fetch-packages.sh")
        with open(fp, "w") as f:
            f.write('#!/bin/bash\n/usr/bin/git -C x fetch -q --no-tags --no-filter --refetch origin r\n'
                    '/usr/bin/git -C x config --get remote.origin.url\n'
                    'GIT_GRAFT_FILE=/dev/null GIT_NO_REPLACE_OBJECTS=1 /usr/bin/git -C x status --porcelain\n'
                    '/usr/bin/git -c credential.helper= -c core.askPass= -C x fetch -q origin r\n')
        probs, _ = tool_problems(os.path.join(HERE, "trusted-base.txt"), [fp])
        expect("the fetching script's fetch, its read of a setting and grafts turned off pass", probs == [] or print(probs))
        with open(fp, "w") as f:
            f.write('#!/bin/bash\n/usr/bin/git -C x config remote.origin.url /tmp/x\n'
                    '/usr/bin/git -C x fetch --upload-pack=/tmp/evil origin r\n'
                    '/usr/bin/git -C x config --add core.sshCommand /tmp/evil\n'
                    '/usr/bin/git -c credential.helper=/tmp/evil -C x fetch -q origin r\n')
        probs, _ = tool_problems(os.path.join(HERE, "trusted-base.txt"), [fp])
        expect("in the fetching script, a write of a setting, a fetch option outside its list and a helper are named",
               sorted({int(p.split(":")[1]) for p in probs}) == [2, 3, 4, 5])
        # a Python program in a quoted here-document is held to the Python rules
        with open(s, "w") as f:
            f.write("/usr/bin/python3 -I -S - <<'PY'\nimport subprocess\nsubprocess.run(['perl'])\nPY\n")
        probs, _ = tool_problems(b, [s])
        expect("a here-document's Python program that starts an unlisted program is named",
               any("s.sh@2" in p and "perl" in p for p in probs))
        # a trusted Python script run as the release runs it (`-I -S`) never imports a module of its
        # own folder: stand-ins for the standard library beside a copy of this script write a marker
        # when imported, and none may be written
        import subprocess
        shadow = os.path.join(t, "shadow")
        os.makedirs(shadow)
        mark = os.path.join(t, "shadow-imported")
        for mod in ("json", "plistlib", "hashlib", "os", "re", "stat", "subprocess", "sitecustomize",
                    "usercustomize", "importlib", "tempfile", "struct"):
            with open(os.path.join(shadow, mod + ".py"), "w") as f:
                f.write(f"open({mark!r}, 'a').write({mod!r})\n")
        with open(os.path.join(shadow, "evil.pth"), "w") as f:
            f.write(f"import os; open({mark!r}, 'a').write('pth')\n")
        os.makedirs(os.path.join(shadow, "__pycache__"))
        with open(os.path.abspath(__file__), "rb") as src, open(os.path.join(shadow, "release-data.py"), "wb") as dst:
            dst.write(src.read())
        subprocess.run(["/usr/bin/python3", "-I", "-S", os.path.join(shadow, "release-data.py"), "version",
                        os.path.join(shadow, "missing.lean")], cwd=shadow, capture_output=True,
                       env={"PYTHONPATH": shadow, "PYTHONSTARTUP": os.path.join(shadow, "os.py")})
        expect("a trusted script run with -I -S imports no module beside it (stand-ins for json, plistlib, "
               "hashlib, sitecustomize, a .pth file)", not os.path.exists(mark))
        # the version the sealed build compiled must be the form-checked literal
        vf = os.path.join(t, "version.txt")
        with open(vf, "w") as f:
            f.write("0.1.0\n")
        expect("the sealed build's version equal to the literal is taken", sealed_version(vf, "0.1.0") == "0.1.0")
        decoy = 'namespace Decoy\ndef version : String := "9.9.9"\nend Decoy\n'
        expect("a decoy literal (another namespace's `def version`) is refused against the compiled one",
               check_version(decoy) == "9.9.9" and refused(lambda: sealed_version(vf, check_version(decoy))))
        with open(vf, "w") as f:
            f.write("0.1.0\n0.2.0\n")
        expect("a version file of two lines is refused", refused(lambda: sealed_version(vf, "0.1.0")))
        # the final verification refuses a symbolic link anywhere in the bundle
        app = os.path.join(t, "app")
        os.makedirs(os.path.join(app, "Contents", "Resources"))
        os.symlink(victim_dir, os.path.join(app, "Contents", "Resources", "link"))
        fseal = os.path.join(t, "SEAL")
        open(fseal, "w").close()
        expect("final refuses a symbolic link in the bundle",
               "Contents/Resources/link: not a file or a folder" in final(app, fseal, m, "-", None))
        # identity-html and srclinks never touch the Proved Properties chapter, in any letter case
        chap = os.path.join(t, "chap")
        os.makedirs(os.path.join(chap, "html-multi", "proved-properties"))
        with open(os.path.join(chap, "html-multi", "proved-properties", "index.html"), "wb") as f:
            f.write(b"<!--ideil-identity-->x<!--/ideil-identity-->")
        n = rewrite_listed(os.path.join(chap, "html-multi"), None, "", lambda d: stamp_identity(d, b"ID"))
        expect("the release rewrites no page of the chapter", n == 0)
        # the removal: no link followed, a read-only folder and an immutable file removed, the victim
        # outside untouched (its mode and its files)
        rt = os.path.join(t, "rmtree")
        os.makedirs(os.path.join(rt, "a", "ro", "deep"))
        with open(os.path.join(rt, "a", "ro", "deep", "f"), "w") as f:
            f.write("x")
        os.symlink(victim_dir, os.path.join(rt, "a", "to-victim"))
        os.mkfifo(os.path.join(rt, "a", "fifo"))
        with open(os.path.join(rt, "a", "locked"), "w") as f:
            f.write("x")
        os.chflags(os.path.join(rt, "a", "locked"), stat.UF_IMMUTABLE)
        os.chmod(os.path.join(rt, "a", "ro", "deep"), 0o500)
        os.chmod(os.path.join(rt, "a", "ro"), 0o500)
        os.chmod(victim_dir, 0o751)
        before = sorted(os.listdir(victim_dir))
        expect("remove takes a tree with read-only folders, an immutable file, a FIFO and a link",
               remove(rt, "a") == [] and not os.path.lexists(os.path.join(rt, "a")))
        expect("remove follows no link: the victim's mode and files are unchanged",
               stat.S_IMODE(os.stat(victim_dir).st_mode) == 0o751 and sorted(os.listdir(victim_dir)) == before)
        expect("remove refuses a path as the name", remove(t, "rmtree/x") != [])
        # a folder swapped for a link to the victim between the look and the open (a process of
        # phase A still running): nothing of the victim changes, the link is left or unlinked
        os.makedirs(os.path.join(rt, "b", "swap"))
        os.chmod(os.path.join(rt, "b", "swap"), 0o500)
        real_stat = os.stat

        def racing_stat(path, *a, **k):
            """os.stat that swaps `swap` for a link to the victim right after looking at it."""
            st = real_stat(path, *a, **k)
            if path == "swap" and not os.path.islink(os.path.join(rt, "b", "swap")):
                os.chmod(os.path.join(rt, "b", "swap"), 0o700)
                os.rename(os.path.join(rt, "b", "swap"), os.path.join(rt, "b", "moved"))
                os.symlink(victim_dir, os.path.join(rt, "b", "swap"))
            return st
        os.stat = racing_stat
        try:
            probs_b = remove(rt, "b")
        finally:
            os.stat = real_stat
        expect("remove raced by a link swapped in: the victim's mode and files are unchanged",
               stat.S_IMODE(os.stat(victim_dir).st_mode) == 0o751 and sorted(os.listdir(victim_dir)) == before
               and any("swap" in x for x in probs_b))
        remove(rt, "b")
        figures_selftest(t, expect)
    print("release-data selftest: " + ("FAIL" if bad else "PASS"))
    return 1 if bad else 0


def deep(root, names):
    """Make the folders names, each inside the last, under root (through folder descriptors, so the
    path may be longer than the system's limit for one path)."""
    fd = os.open(root, os.O_RDONLY | os.O_DIRECTORY)
    for n in names:
        os.mkdir(n, dir_fd=fd)
        nfd = os.open(n, os.O_RDONLY | os.O_DIRECTORY, dir_fd=fd)
        os.close(fd)
        fd = nfd
    os.close(fd)


def raises_os(fn):
    """Whether fn() raises OSError (a refused open)."""
    try:
        fn()
    except OSError:
        return True
    return False


def main(argv):
    """Parse argv and run the command; returns the exit status."""
    try:
        return run(argv)
    except Refused as e:
        print(f"release-data: {e}")
        return 1
    except (OSError, ValueError, KeyError) as e:
        print(f"release-data: {type(e).__name__}: {e}")
        return 1


def run(argv):
    """The commands (see the module docstring)."""
    cmd, rest = (argv[0], argv[1:]) if argv else ("", [])
    if cmd == "take" and len(rest) == 3:
        n, total = take(*rest)
        print(f"release-data: {n} entries, {total} bytes taken from phase A")
        return 0
    if cmd == "check" and len(rest) == 2:
        probs = compare(scan(rest[0]), load_manifest(rest[1]))
        for p in probs:
            print(p)
        return 1 if probs else 0
    if cmd == "digest" and len(rest) == 3 and rest[2] in ("sha256", "normal"):
        e = load_manifest(rest[0])["files"].get(rest[1])
        if not e or not e[rest[2]]:
            return 1
        print(e[rest[2]])
        return 0
    if cmd == "final" and rest:
        opts = dict(zip(rest[1::2], rest[2::2]))
        if set(opts) - {"--seal", "--manifest", "--sign", "--editor"} or len(rest) % 2 != 1 \
                or not {"--seal", "--manifest", "--sign"} <= set(opts):
            return usage()
        probs = final(rest[0], opts["--seal"], opts["--manifest"], opts["--sign"], opts.get("--editor"))
        for p in probs:
            print(p)
        return 1 if probs else 0
    if cmd == "lean-libs" and len(rest) == 1:
        for p in lean_lib_plugins(rest[0]):
            print(p)
        return 0
    if cmd in ("identity-html", "srclinks") and len(rest) in (2, 6):
        opts = dict(zip(rest[2::2], rest[3::2]))
        if len(rest) == 6 and set(opts) != {"--manifest", "--prefix"}:
            return usage()
        if cmd == "srclinks":
            print(srclinks(rest[0], opts.get("--manifest"), opts.get("--prefix", ""), rest[1]))
            return 0
        ident = check_identity(rest[1]).encode()
        if os.path.isfile(rest[0]) and not opts:
            n = rewrite_file(rest[0], lambda d: stamp_identity(d, ident))
        else:
            n = rewrite_listed(rest[0], opts.get("--manifest"), opts.get("--prefix", ""),
                               lambda d: stamp_identity(d, ident))
        print(f"release-data: the identity in {n} pages")
        return 0
    if cmd in ("version", "toolchain") and len(rest) == 1:
        with open(rest[0], encoding="utf-8") as f:
            text = f.read(1 << 16)
        print(check_version(text) if cmd == "version" else " ".join(check_toolchain(text)))
        return 0
    if cmd == "sealed-version" and len(rest) == 2:
        print(sealed_version(rest[0], check_version(f'def version : String := "{rest[1]}"')))
        return 0
    if cmd == "identity" and len(rest) == 1:
        print(check_identity(rest[0]))
        return 0
    if cmd == "plist" and len(rest) == 6 and rest[2] == "--version" and rest[4] == "--identity":
        make_plist(rest[0], rest[1], rest[3], rest[5])
        return 0
    if cmd == "bundle-name" and not rest:
        print(INFO_PLIST["CFBundleName"] + ".app")
        return 0
    if cmd == "entitlements" and len(rest) == 2 and rest[0] in SIGNING:
        make_entitlements(rest[0], rest[1])
        return 0
    if cmd == "tools" and len(rest) >= 2:
        probs, seen = tool_problems(rest[0], rest[1:])
        for p in probs:
            print(p)
        if not probs:
            print(f"release-data: {len(seen)} programs, each by its absolute path or its place, and on the list")
        return 1 if probs else 0
    if cmd == "remove" and len(rest) == 2:
        probs = remove(rest[0], rest[1])
        for p in probs:
            print(p)
        return 1 if probs else 0
    if cmd in ("figures", "mark-audited") and len(rest) in (13, 15):
        opts = dict(zip(rest[1::2], rest[2::2]))
        revision = opts.pop("--pilean", None)
        if set(opts) != {"--exit", "--stderr", "--identity", "--record", "--statements", "--site"} \
                or (revision is None and cmd == "mark-audited") \
                or (revision is not None and not re.fullmatch(r"[0-9a-f]{40}", revision)) \
                or not re.fullmatch(r"[0-9]{1,3}", opts["--exit"]) or not re.fullmatch(r"[0-9a-f]{64}", opts["--identity"]):
            return usage()
        status, lines = figures(rest[0], int(opts["--exit"]), opts["--stderr"], opts["--identity"], opts["--record"],
                                opts["--statements"], opts["--site"], AUDIT_LAYOUT, os.path.join(HERE, ASSETS_NAME),
                                revision, cmd == "mark-audited")
        for line in lines:
            print(line)
        return status
    if cmd == "figure-modules" and len(rest) == 1:
        try:
            print("\n".join(figure_modules(rest[0])))
        except NotCompared as e:
            raise Refused(str(e)) from None
        return 0
    if cmd == "figure-pins" and len(rest) == 2:
        print(figure_pins(*rest))
        return 0
    if cmd == "standing-words" and len(rest) == 1:
        with open(rest[0], "rb") as f:
            probs = words_problems(f.read(1 << 20))
        for p in probs:
            print(f"standing-words: FAIL: {p}")
        return 1 if probs else 0
    if cmd == "site-assets" and rest:
        status, lines = site_assets(rest)
        for line in lines:
            print(line)
        return status
    if cmd == "audit-libs" and len(rest) == 5:
        for line in audit_libs(*rest):
            print(line)
        return 0
    if cmd == "selftest" and not rest:
        return selftest()
    return usage()


def usage():
    """Print the usage lines; exit status 2."""
    print(__doc__.split("\n\n")[1], file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
