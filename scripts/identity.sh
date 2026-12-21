#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# The build identity of a bundle: one line that the app's binaries, its About panel, the bundled
# manual and the bundled source all carry, so each can be traced to the same sources.
#
#   bash scripts/identity.sh source DIR [--inputs FILE --flavour F --generator 0|1 --books 0|1 [--rsp RSP] [--docs FP]
#                                    [--version V] [--trusted-digest D]
#                                    [--figure-audit SHA256]]
#                                              copy the production source into DIR, write
#                                              DIR/MANIFEST (and the input manifest FILE), print
#                                              the identity
#   bash scripts/identity.sh stamp BIN ID      write identity ID into binary BIN's identity slot
#   bash scripts/identity.sh read BIN          print the identity stamped into BIN (empty: none)
#   bash scripts/identity.sh html DIR ID       put ID into every .html file under DIR (the
#                                              manual's footer and "This Build" page, Credits.html;
#                                              scripts/release-data.py identity-html)
#   bash scripts/identity.sh verify DIR        check DIR/MANIFEST against the files beside it and
#                                              print the identity it records
#   bash scripts/identity.sh srclinks DIR      point the Source links of the manual under DIR at
#                                              the build's commit; print where they point
#                                              (scripts/release-data.py srclinks)
#   bash scripts/identity.sh ref               print where the Source links of a bundle of this
#                                              checkout point: blob/<commit>, or dirty
#   bash scripts/identity.sh links DIR         print where the manual under DIR links its source
#
# The identity: `<version> (commit <12 hex>[-dirty], source <12 hex>[, inputs <12 hex>],
# Lean <toolchain>, <date>)`.
#   version    Ideil.version: V when given (the release passes the version the sealed build
#              compiled), else the form-checked literal of Ideil/Core/Version.lean
#   commit     git rev-parse HEAD, 12 digits; `-dirty` when a tracked file differs from HEAD or a
#              file of the shipped source is not tracked (`dirty`)
#   source     the first 12 digits of the sha256 of DIR/MANIFEST's entry lines: the hash of the
#              shipped source, file by file (so a dirty tree's identity names its actual content)
#   inputs     with --inputs: the first 12 digits of the sha256 of the input manifest FILE
#              (BUILD-INPUTS.json, written by scripts/build-manifest.py inputs: the flavour F, the
#              source, the toolchain, the compilers and SDK, the settings), so the line
#              names every input of the build and not only its source
#   Lean       the version in lean-toolchain (`leanprover/lean4:v4.36.0` → `4.36.0`)
#   date       the build date, UTC, from SOURCE_DATE_EPOCH when set, else today (date only)
# The shipped source (`source`): the tracked and the untracked, not ignored files among the Lean
# sources of Ideil/, IdeilGui/ and IdeilArt/ (the drawing of the app's pictures), the roots
# (Ideil.lean, IdeilGui.lean, Main.lean, ProductMain.lean, EngineMain.lean, EngineProductMain.lean), lakefile.lean, lean-toolchain, lake-manifest.json, LICENSE, the C and
# Objective-C under c/ and mac/ (*.c, *.m, *.h), and the proofs package (proofs/: its Lean files,
# lakefile, toolchain and manifest, which the manual's "Proved Properties" chapter links into), and
# the manual's figure modules (manual/Manual/Figures/, which the figures' source lines open); not
# the tests, the docs or the rest of the manual. MANIFEST is
# `# identity: <ID>`, then one `<sha256>  <bytes>  <path>` line per file, sorted by path.
# The slot (`stamp`, `read`): Ideil.identitySlot, the marker `@ideil-identity@` and 240 bytes of
# `#`, compiled into every IDEiL executable exactly once; `stamp` overwrites those bytes in place
# (the identity, padded with `#`), so the binary must be signed afterwards. `lake build` never
# writes a stamp: the built binaries stay the same for the same sources (scripts/tree-stamp.sh).
# Every file name read from git or from a folder is data: the shipped source's names go through
# git's NUL-separated output into Python (`copy_source`), which refuses a name with a blank, a
# control character, a backslash or a `.`, `..` or `.git` component and copies without following a
# link; `html` and `srclinks` are scripts/release-data.py's exact byte replacements on a tree that
# must hold only files and folders with plain names (the release itself calls release-data.py with
# the phase-A manifest instead, so it rewrites only the listed files). The version and the
# toolchain's Lean version are read by scripts/release-data.py, which checks their form.
# `html`: the text between `<!--ideil-identity-->` and `<!--/ideil-identity-->` becomes ID.
# `srclinks`: the manual is generated with its Source links at
# `<repository>/blob/main` (manual/Main.lean, `<meta name="ideil-source-url">` and the table of
# contents' "Source Code"); in the bundle's copy they become `<repository>/blob/<commit>` (all 40
# digits), the commit the app was built from. A dirty tree has no commit that holds its source, so
# its links stay at `main` rather than claim one. Prints `blob/<commit>`, `blob/main (dirty tree)`
# or `none` (no Source link configured). `links` prints the `blob/...` part the pages link to.
# Exit status: 0 on success, 1 on a failure (no slot, two slots, a bad manifest), 2 on bad usage.
# Shell, not Lean: it runs while scripts/bundle-app.sh assembles the bundle, on files git lists and
# on the bytes of built binaries; the byte patch and the hashing are a few lines of python3.
set -eu
here="$(cd "$(/usr/bin/dirname "$0")" && /bin/pwd -P)"
root="$(cd "$here/.." && /bin/pwd -P)"
cd "$root"
PY=(/usr/bin/python3 -I -S)
# git with no global or system configuration, no replace objects or grafts, no hooks and no lazy
# fetch (it lists and compares; nothing in the checkout's configuration runs, and no replace ref
# puts another object in place of HEAD's)
G=(/usr/bin/env GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_NO_LAZY_FETCH=1 GIT_ALLOW_PROTOCOL=file
   GIT_NO_REPLACE_OBJECTS=1 GIT_GRAFT_FILE=/dev/null
   /usr/bin/git -c core.hooksPath=/dev/null -c core.fsmonitor=false -c advice.graftFileDeprecated=false)
# The shipped source's pathspecs (see the header).
SPECS=(CadEntry.lean 'CadEntry/*.lean' 'cadview/*.lean' 'cadview/CadView/**.lean' cadview/lakefile.toml
  cadview/lean-toolchain cadview/lake-manifest.json Ideil.lean IdeilGui.lean Main.lean ProductMain.lean EngineMain.lean EngineProductMain.lean lakefile.lean
  lean-toolchain lake-manifest.json LICENSE 'Ideil/**.lean' 'IdeilGui/**.lean' 'IdeilArt/**.lean' 'c/*.c' 'c/*.m'
  'c/*.h' 'mac/*.c' 'mac/*.m' 'mac/*.h' 'proofs/*.lean' 'proofs/**.lean' proofs/lean-toolchain
  proofs/lake-manifest.json 'manual/Manual/Figures/*.lean')

# usage: print the header's usage lines and exit 2
usage() { /usr/bin/sed -n '7,25p' "$0" >&2; exit 2; }

# dirty: status 0 when the source is not exactly HEAD's: a tracked file differs from HEAD, or a
# file of the shipped source is untracked (it ships, but no commit holds it)
dirty() {
  "${G[@]}" diff --quiet HEAD -- 2>/dev/null || return 0
  [ -n "$("${G[@]}" ls-files -z --others --exclude-standard -- "${SPECS[@]}" 2>/dev/null | /usr/bin/head -c 1)" ]
}

# identity_of HASH [INPUTS]: the identity line for a source hash (and an input manifest's hash);
# the version and the Lean version as scripts/release-data.py reads and checks them
identity_of() {
  local version commit lean day inputs=""
  if [ -n "${given_version:-}" ]; then version="$given_version"
  else version="$("${PY[@]}" "$here/release-data.py" version Ideil/Core/Version.lean)" || return 1; fi
  lean="$("${PY[@]}" "$here/release-data.py" toolchain lean-toolchain)" || return 1
  lean="${lean#* }"
  commit="$("${G[@]}" rev-parse HEAD | /usr/bin/cut -c1-12)"
  if dirty; then commit="$commit-dirty"; fi
  [ -n "${2:-}" ] && inputs=", inputs $2"
  if [ -n "${SOURCE_DATE_EPOCH:-}" ]; then day="$(/bin/date -u -r "$SOURCE_DATE_EPOCH" +%Y-%m-%d)"
  else day="$(/bin/date -u +%Y-%m-%d)"; fi
  printf '%s (commit %s, source %s%s, Lean %s, %s)\n' "$version" "$commit" "$1" "$inputs" "$lean" "$day"
}

# link_ref: where the bundled manual's Source links point: `blob/<commit>` for a clean tree,
# `dirty` for a dirty one (whose links stay at `blob/main`)
link_ref() {
  if dirty; then echo dirty; else echo "blob/$("${G[@]}" rev-parse HEAD)"; fi
}

# source_url DIR: the manual's Source address (its `ideil-source-url` meta tag in DIR/index.html),
# or nothing
source_url() {
  /usr/bin/sed -n 's/.*<meta name="ideil-source-url" content="\([^"]*\)".*/\1/p' "$1/index.html" 2>/dev/null \
    | /usr/bin/head -1
}

# copy_source DIR: copy the shipped source (the NUL-separated paths of `git ls-files -z` for the
# pathspecs, tracked and untracked, not ignored) into DIR and print the manifest's entry lines
# `<sha256>  <bytes>  <path>`, sorted by path; a name with a blank, a control character, a
# backslash or a `.`, `..` or `.git` component is refused, and no link is followed.
copy_source() {
  "${G[@]}" ls-files -z --cached --others --exclude-standard -- "${SPECS[@]}" >"$1/.files"
  "${PY[@]}" - "$1" <<'PY'
import hashlib, os, stat, sys
dest = sys.argv[1]
names = sorted({n for n in open(os.path.join(dest, ".files"), "rb").read().decode("utf-8").split("\0") if n},
               key=str.encode)
for f in names:
    parts = f.split("/")
    if any(p in ("", ".", "..") or p.casefold() == ".git" for p in parts) or f.startswith("/") \
            or any(c.isspace() or ord(c) < 0x20 or c in "\\\x7f" for c in f):
        sys.exit(f"identity: the shipped source name {f!r} is refused")
for f in names:
    try:
        fd = os.open(f, os.O_RDONLY | os.O_NOFOLLOW)
    except FileNotFoundError:
        continue
    with os.fdopen(fd, "rb") as h:
        if not stat.S_ISREG(os.fstat(h.fileno()).st_mode):
            continue
        data = h.read()
    out = os.path.join(dest, f)
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(os.open(out, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644), "wb") as w:
        w.write(data)
    print(f"{hashlib.sha256(data).hexdigest()}  {len(data)}  {f}")
PY
  /bin/rm -f "$1/.files"
}

# entries DIR: the manifest's entry lines for the files under DIR named by stdin
# (one python3 run for all the files: a shasum and a wc per file took seconds)
entries() {
  # the names come on the caller's standard input, moved to descriptor 3: the program is the
  # here-document on standard input
  "${PY[@]}" - "$1" 3<&0 <<'PY'
import hashlib, os, sys
for f in os.fdopen(3, encoding="utf-8").read().splitlines():
    fd = os.open(os.path.join(sys.argv[1], f), os.O_RDONLY | os.O_NOFOLLOW)
    data = os.fdopen(fd, "rb").read()
    print(f"{hashlib.sha256(data).hexdigest()}  {len(data)}  {f}")
PY
}

case "${1:-}" in
  source)
    [ $# -ge 2 ] || usage
    dir="$2"; shift 2; inputs=""; gen=""; books=""; flavour=""; rsp=""; fp=""; given_version=""; td=""
    while [ $# -gt 0 ]; do
      case "$1" in
        --generator) gen="${2:?}" ;; --books) books="${2:?}" ;;
        --inputs) inputs="${2:?}" ;; --flavour) flavour="${2:?}" ;; --rsp) rsp="${2:?}" ;;
        --docs) fp="${2:?}" ;; --version) given_version="${2:?}" ;; --trusted-digest) td="${2:?}" ;;
        --figure-audit) fa="${2:?}" ;;
        *) usage ;;
      esac; shift 2
    done
    [ -z "$inputs" ] || [ -n "$flavour" ] || usage
    /bin/rm -rf "$dir"; /bin/mkdir -p "$dir"
    body="$(copy_source "$dir")"
    full="$(printf '%s\n' "$body" | /usr/bin/shasum -a 256 | /usr/bin/cut -d' ' -f1)"; hash="$(printf '%s' "$full" | /usr/bin/cut -c1-12)"
    ih=""
    if [ -n "$inputs" ]; then
      d=0; if dirty; then d=1; fi
      lr="$(link_ref)"; [ "$lr" != dirty ] || lr=blob/main
      args=(inputs "$inputs" --flavour "$flavour" --source-hash "$full" --commit "$("${G[@]}" rev-parse HEAD)"
            --dirty "$d" --links "$lr" --generator "$gen" --books "$books")
      [ -n "$rsp" ] && args+=(--rsp "$rsp")
      [ -n "$fp" ] && args+=(--docs-fingerprint "$fp")
      [ -n "$given_version" ] && args+=(--version "$given_version")
      [ -n "$td" ] && args+=(--trusted-digest "$td")
      [ -n "${fa:-}" ] && args+=(--figure-audit "$fa")
      "${PY[@]}" "$here/build-manifest.py" "${args[@]}" || exit 1
      ih="$(/usr/bin/shasum -a 256 "$inputs" | /usr/bin/cut -c1-12)"
    fi
    id="$(identity_of "$hash" "$ih")" || exit 1
    { printf '# identity: %s\n' "$id"; printf '%s\n' "$body"; } >"$dir/MANIFEST"
    /usr/bin/find "$dir" -type f -exec /bin/chmod a-w {} +
    echo "$id" ;;
  stamp)
    [ $# -eq 3 ] || usage
    "${PY[@]}" - "$2" "$3" <<'PY'
import sys
path, ident = sys.argv[1], sys.argv[2].encode()
marker, size = b"@ideil-identity@", 240
data = bytearray(open(path, "rb").read())
at = data.find(marker)
if at < 0 or data.find(marker, at + 1) >= 0:
    sys.exit(f"identity: {path}: expected exactly one identity slot")
if len(ident) > size or b"#" in ident or not ident.isascii():
    sys.exit("identity: the identity must be ASCII, at most 240 bytes, without '#'")
start = at + len(marker)
data[start:start + size] = ident + b"#" * (size - len(ident))
open(path, "wb").write(bytes(data))
PY
    ;;
  read)
    [ $# -eq 2 ] || usage
    "${PY[@]}" - "$2" <<'PY'
import sys
data = open(sys.argv[1], "rb").read()
at = data.find(b"@ideil-identity@")
if at < 0:
    sys.exit(f"identity: {sys.argv[1]}: no identity slot")
print(data[at + 16:at + 256].split(b"#")[0].decode().strip())
PY
    ;;
  html)
    [ $# -eq 3 ] || usage
    "${PY[@]}" "$here/release-data.py" identity-html "$2" "$3" >/dev/null ;;
  verify)
    [ $# -eq 2 ] || usage
    dir="$2"; m="$dir/MANIFEST"
    [ -f "$m" ] || { echo "identity: $m missing" >&2; exit 1; }
    id="$(/usr/bin/sed -n '1s/^# identity: //p' "$m")"
    body="$(/usr/bin/sed '1d' "$m")"
    hash="$(printf '%s\n' "$body" | /usr/bin/shasum -a 256 | /usr/bin/cut -c1-12)"
    case "$id" in *"source $hash,"*) ;; *) echo "identity: the manifest's hash $hash is not the one its identity names ($id)" >&2; exit 1 ;; esac
    now="$(printf '%s\n' "$body" | /usr/bin/awk '{ print $3 }' | entries "$dir")"
    [ "$now" = "$body" ] || { echo "identity: files under $dir differ from MANIFEST" >&2; exit 1; }
    echo "$id" ;;
  srclinks)
    [ $# -eq 2 ] || usage
    "${PY[@]}" "$here/release-data.py" srclinks "$2" "$(link_ref)" ;;
  ref)
    [ $# -eq 1 ] || usage
    link_ref ;;
  links)
    [ $# -eq 2 ] || usage
    url="$(source_url "$2")"
    case "$url" in "") echo none ;; */blob/*) echo "blob/${url##*/blob/}" ;; *) echo "$url" ;; esac ;;
  *) usage ;;
esac
