#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""The attribute-free export of tracked files: what the sealed build and the published tree read.

    tree-export.py export --repo DIR --dest DIR (--commit REV | --worktree) [--attr-root DIR]
                          [--build-inputs] PATH...
    tree-export.py inputs-check DIR
    tree-export.py selftest

`export` writes the tracked files that the PATHs select into DEST (which must be empty or absent):

  * `--commit REV`: every entry of `git ls-tree -r -z --full-tree REV`, written from its blob as
    `git cat-file --batch` gives it. No attribute, no filter (`clean`, `smudge`, `process`), no
    end-of-line conversion, no `export-ignore` or `export-subst` and no `ident` applies, because
    nothing but the object's own bytes is read: the same commit gives the same files on any
    checkout, whatever its configuration or `info/attributes` says.
  * `--worktree`: every stage-0 entry of the index (`git ls-files -s -z`), read from the disk
    as it is (a regular file; a missing file or a symbolic link is a fault). Each file's blob id
    is computed from its bytes and compared with the index's and with `HEAD`'s, so an
    `assume-unchanged` or `skip-worktree` bit hides nothing. The export is labelled `committed`
    (every file is HEAD's blob), `staged-modified` (the disk is the index, the index differs from
    HEAD: a file changed, added or removed) or `worktree-modified` (some file on disk differs from
    the index).

A PATH is a folder (`Ideil/`), a file (`lakefile.lean`), `*.lean` (the `.lean` files at the top
level) or `.` (every tracked file). A selected entry that is a symbolic link (mode 120000) or a submodule (160000) is a fault.
Every path the export reads from git (each selected entry and each `.gitattributes` file) is
checked before anything is written (`path_fault`): no component may be empty, `.`, `..` or `.git`
in any letter case, or hold a NUL, a backslash or a control character, and no path may start
with `/`; two paths that are equal after case folding and Unicode normalisation (NFD, as this
file system compares names) are a fault. Each file is then written under DEST only: every folder
on its way is made by `os.mkdir` and checked with `lstat` to be a folder and not a symbolic link,
the resolved path must lie under DEST, and the file is opened with `O_EXCL | O_NOFOLLOW`.
Then the attributes: every `.gitattributes` file of the source (the commit's blobs, or the tracked
files on disk with `--worktree`; from `--attr-root` when given, a tree of the same files) is
copied into a new, empty repository, and `git check-attr` there (no global, system or
`info/attributes` file, `core.attributesFile=/dev/null`) must find none of `export-ignore`,
`export-subst`, `filter`, `eol`, `text`, `working-tree-encoding`, `ident` specified on any
exported path: such an attribute makes the developer's checkout differ from the blobs.

With `--build-inputs` (the sealed build's export) every selected path must also pass the
build-input rule (`input_fault`, strict), checked before anything is written, so that nothing
compiled and no file that a build tool reads by itself can enter the sealed build by the commit:

  * refused anywhere: a path component that is, in any letter case, `.lake`, `build` or
    `lake-packages` (a build folder, or a `.lake` file), or that starts with `.` (a hidden
    configuration file: `.clangd`, `.gitmodules`, a hidden folder); a name that ends, in any
    letter case, in a suffix of a compiled artefact or a build record (`COMPILED`: `.olean`,
    `.olean.server`, `.olean.private`, `.ilean`, `.ir`, `.ir.sig`, `.c.o`, `.o`, `.a`, `.dylib`,
    `.so`, `.hash`, `.trace`, `.rsp`, `.pch`, `.gch`, `.hmap`, `.tbd`, `.exp`, `.pyc`), which
    covers a `lakefile.olean`;
  * accepted, and nothing else (`SEALED_FILES` and the two forms after it): a Lean source
    (`*.lean`; a `lakefile.lean` only at the two package roots), a C, header or Objective-C
    source directly in `c/` (`c/<name>.c`, `.h`, `.m`), and the listed files (the manifests,
    the toolchain files, the sketch package's declarative `sketch/lakefile.toml`, `LICENSE` and
    the three pin and symbol lists of `scripts/`), so no other `lakefile.toml`, no other
    manifest or toolchain file, no module map, header, library, response file or Makefile
    anywhere else.

The listed files include the cadview package's three (`cadview/lakefile.toml`,
`cadview/lake-manifest.json`, `cadview/lean-toolchain`): the root requires that package by path,
so Lake reads its configuration, which is TOML that Lake reads as data and does not elaborate.

`inputs-check DIR` applies the rule's refusals (not the allow-list) to every file and folder of
DIR, a pinned package's checkout (its `.git` folder skipped), and the sealed build runs it on each
package it puts in place: their sources are walked code, and no compiled artefact or build folder
may come with them either.

Git runs with no global or system configuration, no hooks, no `fsmonitor`, local transports only
and no lazy fetch; the checkout's own configuration is read by git but nothing in it runs: only
`ls-tree`, `ls-files -s`, `rev-parse` and `cat-file --batch` are called on it, none of which
applies a filter or starts a program. Prints `tree-export: <files> files, <label>` and exits 0;
each fault is a line `tree-export: fault: ...`, exit 1; bad usage exit 2.

Python, not Lean: it runs before any build, in the sealed build and the release, and reads git's
binary stream.
"""
import hashlib
import os
import re
import stat
import subprocess
import sys
import tempfile
import unicodedata
import zlib

ATTRS = ["export-ignore", "export-subst", "filter", "eol", "text", "working-tree-encoding", "ident"]
# The build-input rule (the module docstring; docs/design/proofs-package.md, "The build inputs").
BUILD_DIRS = frozenset((".lake", "build", "lake-packages"))
COMPILED = (".olean", ".olean.server", ".olean.private", ".ilean", ".ir", ".ir.sig", ".c.o", ".o",
            ".a", ".dylib", ".so", ".hash", ".trace", ".rsp", ".pch", ".gch", ".hmap", ".tbd", ".exp",
            ".pyc")
SEALED_FILES = frozenset(("lake-manifest.json", "proofs/lake-manifest.json",
                          "generator/lake-manifest.json", "lean-toolchain", "proofs/lean-toolchain",
                          "sketch/lakefile.toml", "sketch/lake-manifest.json", "sketch/lean-toolchain",
                          "LICENSE", "scripts/c-symbols.txt", "scripts/dependency-pins.txt",
                          "cadview/lakefile.toml", "cadview/lake-manifest.json",
                          "cadview/lean-toolchain", "scripts/toolchain-pins.txt"))
LAKEFILES = frozenset(("lakefile.lean", "proofs/lakefile.lean"))
C_SOURCE = re.compile(r"c/[A-Za-z0-9_]+\.(c|h|m)")


def input_fault(path, strict=True):
    """Why path may not be a build input of the sealed build (None when it may): a build folder's
    name or a hidden name as a component, a compiled artefact's suffix; with strict (the exported
    trees), also anything outside the allow-list (see the module docstring)."""
    parts = path.split("/")
    for part in parts:
        if part.casefold() in BUILD_DIRS:
            return f"the build folder name {part!r} in its path"
        if strict and part.startswith("."):
            return f"the hidden name {part!r} in its path"
    name = parts[-1].casefold()
    for suffix in COMPILED:
        if name.endswith(suffix):
            return f"the suffix {suffix} of a compiled artefact or a build record"
    if not strict or path in SEALED_FILES or C_SOURCE.fullmatch(path):
        return None
    if name.endswith(".lean"):
        if name == "lakefile.lean" and path not in LAKEFILES:
            return "a lakefile outside the package roots"
        return None
    return "not a file the sealed build reads (a Lean source, a source directly in c/ or a listed file)"


def input_faults(paths, strict=True):
    """Fault lines for the paths that input_fault refuses."""
    out = []
    for p in paths:
        why = input_fault(p, strict)
        if why:
            out.append(f"{p}: {why}; the sealed build takes no such input")
    return out


def inputs_check(root):
    """The `inputs-check` command: input_fault's refusals (not strict) on every entry of the tree at
    root, a package checkout (its top `.git` folder skipped), walked without following a link;
    returns the exit status."""
    faults = []
    for d, dirs, files in os.walk(root):
        rel = os.path.relpath(d, root)
        rel = "" if rel == "." else rel + "/"
        if not rel:
            dirs[:] = [x for x in dirs if x != ".git"]
        for n in dirs + files:
            why = input_fault(rel + n, strict=False)
            if why:
                faults.append(f"{rel}{n}: {why}")
    for f in faults:
        print(f"tree-export: fault: {root}: {f}")
    return 1 if faults else 0


def git(repo, *args, data=None):
    """git in repo with no global or system configuration and no replace objects or grafts (no ref
    or file of the repository puts another object in place of the commit's), its stdout as bytes;
    raises on failure."""
    env = {"PATH": "/usr/bin:/bin", "LANG": "C", "LC_ALL": "C", "GIT_CONFIG_GLOBAL": "/dev/null",
           "GIT_CONFIG_NOSYSTEM": "1", "GIT_ATTR_NOSYSTEM": "1", "GIT_ALLOW_PROTOCOL": "file",
           "GIT_TERMINAL_PROMPT": "0", "GIT_NO_LAZY_FETCH": "1", "GIT_NO_REPLACE_OBJECTS": "1",
           "GIT_GRAFT_FILE": "/dev/null", "HOME": "/var/empty"}
    cmd = ["/usr/bin/git", "-C", repo, "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false",
           "-c", "advice.graftFileDeprecated=false",
           "-c", "core.attributesFile=/dev/null", "-c", "core.untrackedCache=false", *args]
    r = subprocess.run(cmd, input=data, capture_output=True, env=env)
    if r.returncode != 0:
        raise RuntimeError(f"git {' '.join(args[:2])}: {r.stderr.decode(errors='replace').strip()}")
    return r.stdout


def selected(path, specs):
    """Whether path is chosen by one of specs (see the module docstring)."""
    for s in specs:
        if s == ".":
            return True
        if s == "*.lean":
            if "/" not in path and path.endswith(".lean"):
                return True
        elif s.endswith("/"):
            if path.startswith(s):
                return True
        elif path == s:
            return True
    return False


def entries(raw):
    """(mode, id, path) for each NUL-terminated `<mode> <type> <id>\\t<path>` or
    `<mode> <id> <stage>\\t<path>` record."""
    out = []
    for rec in raw.split(b"\0"):
        if not rec:
            continue
        head, path = rec.split(b"\t", 1)
        f = head.split()
        out.append((f[0].decode(), f[2].decode() if len(f[1]) < 10 else f[1].decode(),
                    f[2].decode() if len(f[1]) >= 10 else "0", path.decode()))
    return out


def blob_id(data, fmt):
    """The git object id of a blob with these bytes, in the repository's hash format."""
    h = hashlib.sha256() if fmt == "sha256" else hashlib.sha1()
    h.update(b"blob %d\0" % len(data))
    h.update(data)
    return h.hexdigest()


def cat_blobs(repo, ids, fmt):
    """{id: bytes} of the blobs ids, read with one `git cat-file --batch`; each blob's bytes hashed
    again here (`blob_id` in the hash format fmt) and refused when they are not the object its id
    names, so what the object store gives is checked, not trusted."""
    want = list(dict.fromkeys(ids))
    if not want:
        return {}
    raw = git(repo, "cat-file", "--batch", data=("\n".join(want) + "\n").encode())
    out, i = {}, 0
    for _ in want:
        nl = raw.index(b"\n", i)
        oid, typ, size = raw[i:nl].decode().split()
        if typ != "blob":
            raise RuntimeError(f"{oid} is a {typ}, not a blob")
        n = int(size)
        out[oid] = raw[nl + 1:nl + 1 + n]
        if blob_id(out[oid], fmt) != oid:
            raise RuntimeError(f"{oid}: the object store gave bytes that are not this blob")
        i = nl + 1 + n + 1
    return out


def attr_faults(files, paths):
    """The exported paths that a .gitattributes file of files ({path: bytes}) gives one of ATTRS,
    as fault lines; checked by git check-attr in a new, empty repository."""
    gas = {p: d for p, d in files.items() if p == ".gitattributes" or p.endswith("/.gitattributes")}
    if not gas or not paths:
        return []
    with tempfile.TemporaryDirectory(prefix="tree-export-attr.") as t:
        git(t, "init", "-q", "--template=")
        for p, d in gas.items():
            write(t, p, d, "100644")
        out = git(t, "check-attr", "-z", "--stdin", *ATTRS,
                  data=b"".join(p.encode() + b"\0" for p in paths))
    f = out.split(b"\0")
    faults = []
    for k in range(0, len(f) - 2, 3):
        path, attr, val = f[k].decode(), f[k + 1].decode(), f[k + 2].decode()
        if val != "unspecified":
            faults.append(f"{path}: the attribute {attr} ({val}) of a .gitattributes file; the "
                          "export refuses it, as it would make a checkout differ from the commit")
    return faults


def path_fault(path):
    """Why a path read from git may not be written or read under a folder (None when it may): a
    component that is empty, `.`, `..` or `.git` in any letter case, or holds a NUL, a backslash or
    a control character; a path that starts with `/`."""
    if path.startswith("/"):
        return "an absolute path"
    for part in path.split("/"):
        if part in ("", ".", ".."):
            return f"the path component {part!r}"
        if part.casefold() == ".git":
            return "a .git component"
        if any(c in "\\\0" or ord(c) < 0x20 or 0x7F <= ord(c) < 0xA0 for c in part):
            return "a NUL, a backslash or a control character"
    return None


def fold(path):
    """The form under which this file system's default (case-insensitive, normalisation-
    insensitive) comparison takes two names as one."""
    return unicodedata.normalize("NFD", unicodedata.normalize("NFD", path).casefold())


def path_faults(paths):
    """Fault lines for the paths that path_fault refuses and for paths that fold to one."""
    out, seen = [], {}
    for p in paths:
        why = path_fault(p)
        if why:
            out.append(f"{p!r}: {why}; the export refuses it")
            continue
        k = fold(p)
        if k in seen and seen[k] != p:
            out.append(f"{p!r} and {seen[k]!r}: the same name on this file system; the export refuses both")
        seen.setdefault(k, p)
    return out


def write(dest, path, data, mode):
    """data into dest/path, executable when mode is 100755: path must pass path_fault; each folder
    on the way is made under dest and must be a folder, not a symbolic link; the resolved path must
    lie under dest; the file is created new (O_EXCL) and no link is followed (O_NOFOLLOW)."""
    why = path_fault(path)
    if why:
        raise ValueError(f"{path!r}: {why}")
    base = os.path.realpath(dest)
    parts = path.split("/")
    cur = base
    for part in parts[:-1]:
        cur = os.path.join(cur, part)
        try:
            os.mkdir(cur, 0o755)
        except FileExistsError:
            pass
        if not stat.S_ISDIR(os.lstat(cur).st_mode):
            raise ValueError(f"{path!r}: {cur} is not a folder (a symbolic link?)")
    full = os.path.join(cur, parts[-1])
    if os.path.commonpath([base, os.path.realpath(os.path.dirname(full))]) != base:
        raise ValueError(f"{path!r}: resolves outside {dest}")
    fd = os.open(full, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                 0o755 if mode == "100755" else 0o644)
    with os.fdopen(fd, "wb") as f:
        f.write(data)


def export(args):
    """The `export` command (see the module docstring); returns the exit status."""
    repo, dest, specs = args["repo"], args["dest"], args["paths"]
    faults = []
    if os.path.lexists(dest) and (not os.path.isdir(dest) or os.path.islink(dest) or os.listdir(dest)):
        print(f"tree-export: fault: {dest} is not an empty folder")
        return 1
    os.makedirs(dest, exist_ok=True)
    fmt = git(repo, "rev-parse", "--show-object-format").decode().strip()
    if args["commit"]:
        commit = git(repo, "rev-parse", "--verify", args["commit"] + "^{commit}").decode().strip()
        ents = entries(git(repo, "ls-tree", "-r", "-z", "--full-tree", commit))
        faults += path_faults([e[3] for e in ents if selected(e[3], specs)
                               or e[3].endswith(".gitattributes")])
        if args["build_inputs"]:
            faults += input_faults([e[3] for e in ents if selected(e[3], specs)])
        if faults:
            for f in faults:
                print("tree-export: fault: " + f)
            return 1
        chosen = [e for e in ents if selected(e[3], specs)]
        for mode, _, _, path in chosen:
            if mode not in ("100644", "100755"):
                faults.append(f"{path}: mode {mode} (a symbolic link or a submodule) in the export")
        blobs = cat_blobs(repo, [e[1] for e in ents
                                 if e[0] in ("100644", "100755")
                                 and (selected(e[3], specs) or e[3].endswith(".gitattributes"))], fmt)
        files = {e[3]: blobs[e[1]] for e in ents if e[1] in blobs}
        label = "committed"
    else:
        index = entries(git(repo, "ls-files", "-s", "-z"))
        head = {e[3]: e[1] for e in entries(git(repo, "ls-tree", "-r", "-z", "--full-tree", "HEAD"))}
        top = git(repo, "rev-parse", "--show-toplevel").decode().strip()
        files, chosen, worktree, staged = {}, [], False, False
        faults += path_faults([e[3] for e in index if selected(e[3], specs)
                               or e[3].endswith(".gitattributes")])
        if args["build_inputs"]:
            faults += input_faults([e[3] for e in index if selected(e[3], specs)])
        if faults:
            for f in faults:
                print("tree-export: fault: " + f)
            return 1
        for mode, oid, stage, path in index:
            want = selected(path, specs)
            if not want and not path.endswith(".gitattributes"):
                continue
            if stage != "0":
                faults.append(f"{path}: an unmerged index entry")
                continue
            full = os.path.join(top, path)
            if not os.path.lexists(full):
                if want:
                    faults.append(f"{path}: tracked, and missing on disk (a skip-worktree entry?)")
                continue
            if os.path.islink(full) or not os.path.isfile(full):
                faults.append(f"{path}: not a regular file on disk")
                continue
            with open(full, "rb") as f:
                data = f.read()
            files[path] = data
            if not want:
                continue
            if mode not in ("100644", "100755"):
                faults.append(f"{path}: mode {mode} (a symbolic link or a submodule) in the export")
            chosen.append((mode, oid, stage, path))
            disk = blob_id(data, fmt)
            if disk != oid:
                worktree = True
            elif head.get(path) != oid:
                staged = True
        ipaths = {e[3] for e in index}
        staged = staged or any(selected(p, specs) and p not in ipaths for p in head)
        label = "worktree-modified" if worktree else "staged-modified" if staged else "committed"
    if args["attr_root"]:
        files_for_attrs = {}
        for d, _, fs in os.walk(args["attr_root"]):
            for f in fs:
                if f == ".gitattributes":
                    p = os.path.relpath(os.path.join(d, f), args["attr_root"])
                    with open(os.path.join(d, f), "rb") as h:
                        files_for_attrs[p] = h.read()
    else:
        files_for_attrs = files
    faults += attr_faults(files_for_attrs, [e[3] for e in chosen])
    if faults:
        for f in faults:
            print("tree-export: fault: " + f)
        return 1
    for mode, _, _, path in chosen:
        write(dest, path, files[path], mode)
    print(f"tree-export: {len(chosen)} files, {label}")
    return 0


def selftest():
    """Plants in a scratch repository: a smudge filter and export-subst through the repository's
    configuration and info/attributes (no effect, nothing runs), export-ignore in a tracked
    .gitattributes (refused), assume-unchanged and skip-worktree on an edited file (labelled
    worktree-modified), a staged edit (staged-modified), a symbolic link (refused), crafted trees
    with `..`, `.`, `.GiT`, a backslash, a control character and names that fold to one (refused
    before any write), and a write through `..` or a linked folder (refused). Returns the exit
    status."""
    bad = []
    with tempfile.TemporaryDirectory(prefix="tree-export-selftest.") as t:
        r = os.path.join(t, "repo")
        os.makedirs(os.path.join(r, "Lib"))
        git(t, "init", "-q", "--template=", r)
        for p, d in {"Lib/A.lean": b"def a := 1 -- $Format:%H$\n", "B.lean": b"def b := 2\n",
                     "notes/x.md": b"x\n", ".gitattributes": b"notes/** linguist-vendored\n"}.items():
            os.makedirs(os.path.dirname(os.path.join(r, p)) or r, exist_ok=True)
            with open(os.path.join(r, p), "wb") as f:
                f.write(d)
        git(r, "add", "-A")
        env_id = ["-c", "user.name=t", "-c", "user.email=t@example.com"]
        git(r, *env_id, "commit", "-q", "-m", "x")
        marker = os.path.join(t, "MARKER-filter-ran")
        with open(os.path.join(r, ".git", "config"), "a") as f:
            f.write(f'[filter "x"]\n\tsmudge = touch {marker}; cat\n\tclean = touch {marker}; cat\n'
                    '')
        os.makedirs(os.path.join(r, ".git", "info"), exist_ok=True)
        with open(os.path.join(r, ".git", "info", "attributes"), "w") as f:
            f.write("* filter=x export-subst eol=crlf\n")

        def stage(p):
            """Stage p's bytes as they are (the planted filter must not run in the harness)."""
            oid = git(r, "hash-object", "-w", "--no-filters", p).decode().strip()
            git(r, "update-index", "--add", "--cacheinfo", f"100644,{oid},{p}")

        def commit(msg):
            """Commit the index without git commit (which may refresh through the filter)."""
            tree = git(r, "write-tree").decode().strip()
            c = git(r, *env_id, "commit-tree", tree, "-p", "HEAD", "-m", msg).decode().strip()
            git(r, "update-ref", "HEAD", c)

        def run(dest, *a):
            """export into t/dest (from a[0] when given, else the working folder): (status, output);
            a run of the planted filter is recorded."""
            import io
            import contextlib
            buf = io.StringIO()
            if os.path.exists(marker):
                os.remove(marker)
            with contextlib.redirect_stdout(buf):
                rc = export({"repo": r, "dest": os.path.join(t, dest), "commit": a[0] if a else None,
                             "attr_root": None, "build_inputs": False, "paths": ["*.lean", "Lib/"]})
            if os.path.exists(marker):
                bad.append(f"a filter of the repository's configuration ran during the export {dest}")
            return rc, buf.getvalue()

        rc, out = run("c1", "HEAD")
        with open(os.path.join(t, "c1", "Lib", "A.lean"), "rb") as f:
            same = f.read() == b"def a := 1 -- $Format:%H$\n"
        if rc != 0 or not same or "2 files, committed" not in out:
            bad.append(f"commit export with planted filter and export-subst: rc {rc}, {out!r}, same {same}")
        rc, out = run("w1")
        if rc != 0 or "committed" not in out:
            bad.append(f"clean worktree export: {out!r}")
        with open(os.path.join(r, "Lib", "A.lean"), "ab") as f:
            f.write(b"-- edit\n")
        git(r, "update-index", "--assume-unchanged", "Lib/A.lean")
        rc, out = run("w2")
        if "worktree-modified" not in out:
            bad.append(f"assume-unchanged hid an edit: {out!r}")
        rc, out = run("c4", "HEAD")
        with open(os.path.join(t, "c4", "Lib", "A.lean"), "rb") as f:
            if f.read() != b"def a := 1 -- $Format:%H$\n":
                bad.append("a commit export read the edited working file, not the blob")
        git(r, "update-index", "--no-assume-unchanged", "Lib/A.lean")
        git(r, "update-index", "--skip-worktree", "Lib/A.lean")
        rc, out = run("w3")
        if "worktree-modified" not in out:
            bad.append(f"skip-worktree hid an edit: {out!r}")
        git(r, "update-index", "--no-skip-worktree", "Lib/A.lean")
        stage("Lib/A.lean")
        rc, out = run("w4")
        if "staged-modified" not in out:
            bad.append(f"a staged edit: {out!r}")
        with open(os.path.join(r, ".gitattributes"), "a") as f:
            f.write("Lib/A.lean export-ignore\n")
        stage(".gitattributes")
        commit("y")
        rc, out = run("c2", "HEAD")
        if rc != 1 or "export-ignore" not in out:
            bad.append(f"export-ignore on an exported file was not refused: {out!r}")
        rc, out = run("w5")
        if rc != 1 or "export-ignore" not in out:
            bad.append(f"export-ignore (worktree) was not refused: {out!r}")
        git(r, "rm", "-q", "--cached", ".gitattributes")
        os.remove(os.path.join(r, ".gitattributes"))
        os.symlink("B.lean", os.path.join(r, "Lib", "L.lean"))
        oid = git(r, "hash-object", "-w", "--stdin", data=b"B.lean").decode().strip()
        git(r, "update-index", "--add", "--cacheinfo", f"120000,{oid},Lib/L.lean")
        commit("z")
        rc, out = run("c3", "HEAD")
        if rc != 1 or "symbolic link" not in out:
            bad.append(f"a symbolic link was not refused: {out!r}")
        # crafted trees (git mktree accepts these names; ls-tree prints them as paths)
        blob = git(r, "hash-object", "-w", "--stdin", data=b"ESCAPED\n").decode().strip()
        ok_blob = git(r, "hash-object", "-w", "--stdin", data=b"def a := 1\n").decode().strip()

        def tree(*ents):
            """A tree object of (mode, kind, id, name) entries."""
            spec = b"".join(f"{m} {k} {i}\t".encode() + n.encode() + b"\0" for m, k, i, n in ents)
            return git(r, "mktree", "-z", data=spec).decode().strip()

        def crafted(name, inner):
            """A commit whose Lib/ holds the tree inner beside a plain file; the export into t/name
            (status, output), and whether anything was written outside that folder."""
            top = tree(("040000", "tree", inner, "Lib"), ("100644", "blob", ok_blob, "B.lean"))
            c = git(r, *env_id, "commit-tree", top, "-m", name).decode().strip()
            rc, out = run(name, c)
            escaped = [os.path.join(d, f) for d, _, fs in os.walk(t) for f in fs
                       if f == "planted.txt" and not d.startswith(os.path.join(t, name))]
            return rc, out, escaped
        victim = tree(("100644", "blob", blob, "planted.txt"))
        vdir = tree(("040000", "tree", victim, "victimdir"))
        up = tree(("040000", "tree", tree(("040000", "tree", vdir, "..")), ".."))
        for name, inner, word in (
                ("dotdot", tree(("040000", "tree", up, ".."), ("100644", "blob", ok_blob, "A.lean")), ".."),
                ("dot", tree(("040000", "tree", vdir, "."), ("100644", "blob", ok_blob, "A.lean")), "'.'"),
                ("gitdir", tree(("040000", "tree", victim, ".GiT"), ("100644", "blob", ok_blob, "A.lean")), ".git"),
                ("backslash", tree(("100644", "blob", blob, "x\\..\\planted.txt")), "backslash"),
                ("control", tree(("100644", "blob", blob, "x\x1bplanted.txt")), "control"),
                ("casefold", tree(("100644", "blob", ok_blob, "A.lean"), ("100644", "blob", blob, "a.lean")),
                 "same name"),
                ("nfd", tree(("100644", "blob", ok_blob, "\u00e9.lean"), ("100644", "blob", blob, "e\u0301.lean")),
                 "same name")):
            rc, out, escaped = crafted(name, inner)
            if rc != 1 or word not in out or escaped or os.listdir(os.path.join(t, name)):
                bad.append(f"the crafted tree {name} was not refused before any write: rc {rc}, "
                           f"{out!r}, written outside {escaped}")
        try:
            write(os.path.join(t, "w"), "a/../../planted.txt", b"x", "100644")
            bad.append("write accepted a path with ..")
        except ValueError:
            pass
        os.makedirs(os.path.join(t, "lnk"))
        os.symlink(t, os.path.join(t, "lnk", "link"))
        try:
            write(os.path.join(t, "lnk"), "link/planted-through-link.txt", b"x", "100644")
            bad.append("write followed a symbolic link to a folder")
        except ValueError:
            pass
        if os.path.exists(os.path.join(t, "planted-through-link.txt")):
            bad.append("a write went through a symbolic link")
        # the build-input rule: each refusal for its own reason, the honest kinds accepted
        for p, word in (("proofs/.lake/build/lib/lean/Init.olean", "build folder"),
                        ("Ideil/Build/Init.lean", "build folder"), ("lake-packages/p/A.lean", "build folder"),
                        ("Ideil/.lake", "build folder"), ("c/.clangd", "hidden"), (".gitmodules", "hidden"),
                        ("Ideil/.hidden/A.lean", "hidden"), ("Ideil/A.olean", ".olean"),
                        ("Ideil/Init.OLEAN", ".olean"), ("lakefile.olean", ".olean"),
                        ("Ideil/A.olean.private", ".olean.private"), ("Ideil/A.ilean", ".ilean"),
                        ("Ideil/A.ir", ".ir"), ("c/x.o", ".o"), ("c/libx.a", ".a"), ("c/x.dylib", ".dylib"),
                        ("c/x.so", ".so"), ("Ideil/A.olean.hash", ".hash"), ("Ideil/A.trace", ".trace"),
                        ("c/x.rsp", ".rsp"), ("c/x.pch", ".pch"), ("c/x.h.gch", ".gch"), ("c/x.hmap", ".hmap"),
                        ("c/libSystem.tbd", ".tbd"), ("c/x.exp", ".exp"), ("Ideil/x.pyc", ".pyc"),
                        ("Ideil/lakefile.lean", "lakefile outside"), ("lakefile.toml", "not a file"),
                        ("proofs/lakefile.toml", "not a file"), ("Ideil/lake-manifest.json", "not a file"),
                        ("sketch/lakefile.lean", "lakefile outside"), ("Sketch/lakefile.toml", "not a file"),
                        ("Ideil/lean-toolchain", "not a file"), ("c/module.modulemap", "not a file"),
                        ("cadview/lakefile.lean", "lakefile outside"), ("CadView/lakefile.toml", "not a file"),
                        ("cadview/CadView/lean-toolchain", "not a file"),
                        ("c/Foundation/Foundation.h", "not a file"), ("Ideil/stdio.h", "not a file"),
                        ("Makefile", "not a file"), ("Ideil/A.c", "not a file"), ("leanpkg.path", "not a file"),
                        ("compile_commands.json", "not a file"), ("scripts/plistlib.py", "not a file")):
            why = input_fault(p) or ""
            if word not in why:
                bad.append(f"the build-input rule took {p!r} ({why or 'accepted'}; expected: {word})")
        for p in ("Ideil/Core/A.lean", "Main.lean", "lakefile.lean", "proofs/lakefile.lean", "c/ideil_gui.h",
                  "cadview/lakefile.toml", "cadview/lake-manifest.json", "cadview/lean-toolchain",
                  "cadview/CadView/Scene.lean",
                  "c/ideil_gui_bg.m", "c/ideil_io.c", "lake-manifest.json", "proofs/lean-toolchain", "LICENSE",
                  "generator/lake-manifest.json", "scripts/toolchain-pins.txt", "sketch/lakefile.toml",
                  "sketch/lake-manifest.json", "sketch/lean-toolchain", "sketch/Sketch/Plan.lean",
                  "tests/fixtures/proofs/ProofsPlanted/Clean.lean"):
            if input_fault(p):
                bad.append(f"the build-input rule refused the honest {p!r}: {input_fault(p)}")
        if input_fault(".github/workflows/x.yml", strict=False) or input_fault("README.md", strict=False) \
                or not input_fault("build/A.lean", strict=False) or not input_fault("x/A.olean", strict=False):
            bad.append("the package rule (refusals without the allow-list) misjudged a path")
        # end to end: a force-added build folder is refused before any write; inputs-check on a package
        os.makedirs(os.path.join(r, "Lib", ".lake", "build"), exist_ok=True)
        with open(os.path.join(r, "Lib", ".lake", "build", "Init.olean"), "wb") as f:
            f.write(b"stand-in")
        stage("Lib/.lake/build/Init.olean")
        commit("w")
        import io
        import contextlib
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = export({"repo": r, "dest": os.path.join(t, "bi"), "commit": "HEAD", "attr_root": None,
                         "build_inputs": True, "paths": ["*.lean", "Lib/"]})
        if rc != 1 or "build folder" not in buf.getvalue() or os.listdir(os.path.join(t, "bi")):
            bad.append(f"an export with --build-inputs took a tracked .lake folder: {buf.getvalue()!r}")
        pkg = os.path.join(t, "pkg")
        os.makedirs(os.path.join(pkg, ".git"))
        os.makedirs(os.path.join(pkg, "Src"))
        with open(os.path.join(pkg, "README.md"), "w") as f:
            f.write("x\n")
        with contextlib.redirect_stdout(io.StringIO()):
            clean = inputs_check(pkg)
            os.makedirs(os.path.join(pkg, "Src", ".lake", "build"))
            dirty = inputs_check(pkg)
        if clean != 0 or dirty != 1:
            bad.append(f"inputs-check: a clean package {clean}, one with a .lake folder {dirty}")
        os.makedirs(os.path.join(t, "lnk2", "real"))
        os.symlink("real", os.path.join(t, "lnk2", "inner"))
        try:
            write(os.path.join(t, "lnk2"), "inner/x.txt", b"x", "100644")
            bad.append("write followed a symbolic link to a folder inside the destination")
        except ValueError:
            pass
        # an object store that gives other bytes for a blob's id: refused, not exported
        cr = os.path.join(t, "crafted-store")
        git(t, "init", "-q", "--template=", cr)
        with open(os.path.join(cr, "f.lean"), "wb") as f:
            f.write(b"def honest := 1\n")
        oid = git(cr, "hash-object", "-w", "--no-filters", "f.lean").decode().strip()
        fmt = git(cr, "rev-parse", "--show-object-format").decode().strip()
        obj = os.path.join(cr, ".git", "objects", oid[:2], oid[2:])
        os.chmod(obj, 0o644)
        with open(obj, "wb") as f:
            f.write(zlib.compress(b"blob 16\0def forged := 2\n"))
        try:
            cat_blobs(cr, [oid], fmt)
            bad.append("a blob whose bytes are not its id was taken from the object store")
        except RuntimeError:
            pass
    for b in bad:
        print("tree-export selftest: " + b)
    print("tree-export selftest: " + ("FAIL" if bad else "PASS"))
    return 1 if bad else 0


def main(argv):
    """Parse argv and run the command; returns the exit status."""
    if argv[:1] == ["selftest"]:
        return selftest()
    if argv[:1] == ["inputs-check"] and len(argv) == 2:
        return inputs_check(argv[1])
    if argv[:1] != ["export"]:
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    a = {"repo": None, "dest": None, "commit": None, "worktree": False, "attr_root": None,
         "build_inputs": False, "paths": []}
    i = 1
    while i < len(argv):
        k = argv[i]
        if k in ("--repo", "--dest", "--commit", "--attr-root") and i + 1 < len(argv):
            a[k[2:].replace("-", "_")] = argv[i + 1]
            i += 2
        elif k in ("--worktree", "--build-inputs"):
            a[k[2:].replace("-", "_")] = True
            i += 1
        elif k.startswith("--"):
            return 2
        else:
            a["paths"].append(k)
            i += 1
    if not a["repo"] or not a["dest"] or not a["paths"] or bool(a["commit"]) == a["worktree"]:
        return 2
    try:
        return export(a)
    except (RuntimeError, OSError, ValueError) as e:
        print(f"tree-export: fault: {e}")
        return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
