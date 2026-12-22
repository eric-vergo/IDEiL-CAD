#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# The sealed build: the proofs check and the product's build in one fresh, private directory, so
# that the build the check reads and the build that ships are the same bytes
# (docs/design/proofs-package.md, "The sealed build").
#
#   bash scripts/sealed-build.sh build --result FILE [--root DIR] [--commit REV] [--packages-from DIR]
#                                       [--trusted-digest D]
#   bash scripts/sealed-build.sh scan [--root DIR] [--commit REV] [--packages-from DIR]
#   bash scripts/sealed-build.sh verify SEALED --commit SHA --digest SHA256 [--allow-modified] [FILE...]
#   bash scripts/sealed-build.sh selftest SEALED
#   bash scripts/sealed-build.sh recheck SEALED NAME MODULE...
#   bash scripts/sealed-build.sh figure-audit SEALED WORK MANIFEST MODULES FOLDER...
#   bash scripts/sealed-build.sh packages MANIFEST PACKAGES-DIR FROM-DIR
#   bash scripts/sealed-build.sh toolchain-pins --print | --check
#   bash scripts/sealed-build.sh rules-selftest
#
# build: makes a new directory `<root>/seal.XXXXXX` holding only the files below. The root (default
# `$(getconf DARWIN_USER_TEMP_DIR)ideil-sealed`, the account's own temporary folder) must be a
# folder owned by this account, not a symbolic link, not writable by others, and outside this
# checkout; it is made with mode 0700 when missing. A folder of the root that a killed run left
# (no SEAL, its maker gone) is removed first, by the bounded removal of scripts/release-lib.sh.
#   src/  the tracked files of the walked libraries and of the check (the root's lakefile, manifest,
#         toolchain and LICENSE, the root modules, Ideil/, IdeilGui/, c/, generator/lake-manifest.json,
#         proofs/, the sketch package's lakefile, manifest and toolchain (the root requires it by
#         path, so Lake reads its configuration), scripts/c-symbols.txt,
#         scripts/dependency-pins.txt, scripts/toolchain-pins.txt),
#         written by scripts/tree-export.py: with --commit, each file from its blob (no attribute,
#         filter or conversion applies); without it, the files the index lists as they are on disk,
#         labelled committed, staged-modified or worktree-modified by their blob ids; an attribute
#         that would make a checkout differ from the blobs (export-ignore, export-subst, filter,
#         eol, text, working-tree-encoding, ident) on an exported path is a fault, and so is an
#         untracked .lean file of this checkout (outside every .lake folder) where a search path
#         over the checkout finds it;
#   src/cadview/  the cadview package's lakefile.toml, lake-manifest.json and lean-toolchain, and the
#         sources of its library, measurement program and compiler plugin. The root requires
#         the package by path, so Lake reads its configuration (TOML, read as data), its
#         lean-toolchain must name the root's toolchain, and the app carries its library among the
#         libraries that come with the app (lean-libs);
#   src/.lake/packages/<p>  each git package of the root's manifest at its manifest revision, from
#         the git objects of FROM's .lake/packages/<p> (default: this checkout's): the object files
#         are copied (never the working copy, never an alternates file), checked by `git fsck` (each
#         object's hash) and the revision checked out; no network, no build products;
#   plants/  the tracked tests/fixtures/proofs (the self-test's plants, built only in a copy later);
#   home/, tmp/  the HOME and TMPDIR of every program run in it.
# Then, every program with a clean environment (`env -i`: PATH /usr/bin:/bin:/usr/sbin:/sbin, so the
# C compiler is /usr/bin/cc, which compiles against xcrun's SDK, and the GUI links against the SDK
# that the lakefile chooses from the installed ones (docs/design/mac-bundle.md, "The SDK"; the same
# for either selected developer directory, and with no variable of the builder: the lakefile's
# IDEIL_MACOS_SDK is not in this environment); HOME and TMPDIR inside the directory; git limited
# to local transports, no global or system git configuration; Lake's caches off) and the toolchain
# named by absolute path from the pinned lean-toolchain:
#   0. every file of the toolchain's folder against scripts/toolchain-pins.txt (the exported copy):
#      each listed file has its SHA-256, no other file is there; a difference names the file;
#   1. the dependencies' lakefiles and manifests against scripts/dependency-pins.txt (the exported
#      copy), before any `lake` run;
#   2. the checker (`lake -R build --wfail ideil-proofs-check` in proofs/; it imports only Lean),
#      copied to bin/ (mode 500) and its SHA-256 recorded;
#   3. the source files Lake builds each walked module from (`lake query`: the transitive imports of
#      the program roots and the theorems, and each module's source file; then every .lean file of a
#      source root whose top name is a walked one), and the source scan (`--scan --lake-files`);
#   4. the build: the theorems (`IdeilProofs`, warnings as errors), the program roots, and the product
#      executables ideil-gui-product, ideil-product, ideil-engine, ideil-engine-lib, ideil-engine-rt
#      (dependencies and C objects compiled from source here); then the link inputs of each product
#      executable and library (its .rsp, parsed argument by argument; an argument it cannot classify
#      is a fault, and so is a path with a `.` or `..` component): every path is under src/, the
#      toolchain or the one SDK that the GUI links against, which is in an SDK folder of the
#      system (link_sdk);
#      Then PILean's audit program of the manual's figures (`pilean/pilean-audit`,
#      docs/design/release-figure-audit.md), from the PILean of the root's manifest, its link inputs
#      checked the same way; the identity that it prints (`--identity`) must be the line
#      `audit-identity` of scripts/dependency-pins.txt;
#   5. the verdict (`--out out/`) on the built .olean files;
#   6. the seal manifest SEAL: the commit, the export's kind and label, the exported tree's digest,
#      the toolchain and the digest of its pin file, the system tools (path and version), the C
#      compiler, its SDK and the SDK of the GUI link (each: path, the Version of its
#      SDKSettings.json and that file's SHA-256),
#      the checker's digest, the scan's and the verdict's lines, the result (PASS or
#      FAIL), the SHA-256 of every .olean, .ilean, .ir, .c, .o, archive and library under the build
#      folders, of each product executable and of the audit program, the audit's identity, and each product file's normalised SHA-256
#      (`normal`: signature cut off, identity slot reset; scripts/build-manifest.py normal), which
#      the release compares a signed copy with; then the whole directory is made read-only.
# Every line of a log that is shown is prefixed with `   | `. The caller learns the directory and
# the seal's digest only from FILE (--result: an existing, empty regular file of this account,
# outside the root and this checkout, which the caller made in a private folder of its own):
# when the build has ended, the script writes it once with the lines `directory <dir>`,
# `result PASS|FAIL`, `digest <SHA-256 of SEAL>` (PASS only), `commit`, `exported` and
# `toolchain`. Callers never read control data from the output.
# scan: the steps 0 to 3 of `build` alone (the pins, the checker, the source scan), for a change that
# is not yet built: every fault of the scan printed, no seal and no result for a caller, the directory
# removed at the end; the last line is `sealed-build: scan PASS` or `sealed-build: scan FAIL`. It says
# nothing about compiled code, so it stands for no step of a gate.
# verify: SEALED's manifest has the given digest, says PASS for commit SHA, was exported from that
# commit's files (label committed; or, --allow-modified, from modified tracked files on top of it),
# and each FILE (a path under src/) has the digest the manifest lists; each executable's and
# library's link inputs (the files its .rsp names under src/) too.
# selftest: the check's self-test in a copy of SEALED (see `selftest` below).
# recheck: the second checker on the theorems of SEALED (see `recheck` below).
# figure-audit: runs the sealed audit program (its sealed digest checked) on the folders FOLDER of
# compiled files, the modules that the file MODULES names one a line and the site's manifest of
# figures MANIFEST, with a clean environment whose HOME and TMPDIR are new folders in WORK; writes
# audit.txt, audit.err and audit.exit (the program's exit status) into WORK as new files and fails
# only when the program could not be started. The audit starts a second process of its own under
# the system's sandbox.
# packages: puts the git packages of MANIFEST into PACKAGES-DIR from FROM-DIR's git objects, as
# above (the release checkout's package folders: sources only).
# toolchain-pins --print: the lines of scripts/toolchain-pins.txt for the installed toolchain that
# lean-toolchain names (for a deliberate update: docs/design/proofs-package.md, "Pins"); --check:
# that toolchain against this checkout's scripts/toolchain-pins.txt.
# rules-selftest: the rules above on scratch files, without a build (see rules_selftest).
# Exit status: 0 PASS, 1 a fault or a failed step, 2 usage.
# Shell, not Lean: it makes the directory and runs git, Lake and the checker before any IDEiL
# program exists.
set -u
unset scan_only  # only scan_alone sets it: a build that a variable of the caller cut short would pass
# The script itself runs with a clean environment: it starts again under `env -i` with the system's
# bash (whose start-up the dynamic loader's variables do not reach), keeping only the thread count.
# The toolchain is found under the account's home as the user database gives it (never HOME,
# ELAN_HOME or another variable of the caller): `<home>/.elan/toolchains/<lean-toolchain>`.
if [ -z "${IDEIL_SEALED_CLEAN:-}" ]; then
  _home="$(/usr/bin/dscl . -read "/Users/$(/usr/bin/id -un)" NFSHomeDirectory | /usr/bin/awk '{ print $2 }')"
  exec /usr/bin/env -i IDEIL_SEALED_CLEAN=1 IDEIL_SEALED_HOME="$_home" \
    LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}" PATH=/usr/bin:/bin:/usr/sbin:/sbin LANG=C LC_ALL=C \
    /bin/bash "$0" "$@"
fi
here="$(cd "$(/usr/bin/dirname "${BASH_SOURCE[0]}")" && pwd -P)"; checkout="$(cd "$here/.." && pwd -P)"
# shellcheck source=release-lib.sh
source "$here/release-lib.sh"

# usage: the header's usage lines on stderr, exit 2.
usage() { /usr/bin/sed -n '8,17p' "$0" >&2; exit 2; }
# say <text...>: one line of progress.
say() { echo "sealed-build: $*"; }
# die <text...>: the failure line, the result file written (FAIL) when the build made a directory,
# exit 1.
die() { echo "sealed-build: FAIL ($*)"; report FAIL; exit 1; }
# report RESULT [DIGEST]: writes the result file (build --result) once: the directory, the result,
# the digest, the commit, the export and the toolchain; nothing without a result file or a
# directory, or when it was written already.
report() {
  [ -n "${result_file:-}" ] && [ -n "${S:-}" ] && [ -z "${reported:-}" ] || return 0
  reported=1
  { echo "sealed-build-result 1"; echo "directory $S"; echo "result $1"
    [ -z "${2:-}" ] || echo "digest $2"
    echo "commit ${commit_sha:-}"; echo "exported ${export_kind:-} ${export_label:-}"; echo "toolchain ${tc:-}"
  } >"$result_file"
}
# cleangit <args...>: git with no global or system configuration, no replace objects or grafts, no
# hooks, local transports only (the script's environment is already clean: see its start).
cleangit() {
  /usr/bin/env -u GIT_DIR -u GIT_WORK_TREE -u GIT_INDEX_FILE GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 \
    GIT_ALLOW_PROTOCOL=file GIT_TERMINAL_PROMPT=0 GIT_NO_LAZY_FETCH=1 GIT_NO_REPLACE_OBJECTS=1 \
    GIT_GRAFT_FILE=/dev/null /usr/bin/git -c core.hooksPath=/dev/null -c core.fsmonitor=false \
    -c advice.detachedHead=false -c advice.graftFileDeprecated=false "$@"
}
# sha <file>: its SHA-256.
sha() { /usr/bin/shasum -a 256 "$1" | /usr/bin/cut -d' ' -f1; }
# toolchain_dir FILE: the folder of the toolchain the lean-toolchain FILE names, in elan's folder of
# the account's home (IDEIL_SEALED_HOME, from the user database), printed; fails when it is not
# installed.
toolchain_dir() {
  local t d
  t="$(/usr/bin/tr -d '[:space:]' <"$1")"
  case "$t" in leanprover/lean4:v[0-9]*) ;; *) return 1 ;; esac
  d="$IDEIL_SEALED_HOME/.elan/toolchains/$(printf '%s' "$t" | /usr/bin/sed 's|/|--|g; s|:|---|g')"
  [ -x "$d/bin/lake" ] && [ -x "$d/bin/lean" ] || return 1
  (cd "$d" && pwd -P)
}

# toolchain_files TC: one `<sha256>  <path>` line for each regular file of the toolchain folder TC
# (its path relative to TC), sorted by path, and `other <path>` for anything that is neither a
# regular file nor a folder (a symbolic link, a device).
toolchain_files() {
  (cd "$1" && /usr/bin/find . -type f -print0 | /usr/bin/xargs -0 -P 8 -n 400 /usr/bin/shasum -a 256 \
    | /usr/bin/sed 's|  \./|  |' | LC_ALL=C /usr/bin/sort -k2,2)
  (cd "$1" && /usr/bin/find . ! -type f ! -type d | /usr/bin/sed 's|^\./|other |')
}
# toolchain_check TC PINS NAME: fails, naming each file, unless the toolchain folder TC holds
# exactly the files PINS lists with their digests, and PINS pins the toolchain NAME.
toolchain_check() {
  local got
  /usr/bin/grep -qxF "toolchain $3" "$2" || { echo "sealed-build: $2 does not pin the toolchain $3"; return 1; }
  got="$(toolchain_files "$1")"
  /usr/bin/awk 'NR == FNR { if ($1 ~ /^[0-9a-f]{64}$/) want[$2] = $1; next }
    $1 == "other" { print "sealed-build: toolchain file " $2 ": not a regular file"; bad = 1; next }
    { seen[$2] = 1
      if (!($2 in want)) { print "sealed-build: toolchain file " $2 ": not in the pins"; bad = 1 }
      else if (want[$2] != $1) { print "sealed-build: toolchain file " $2 ": not the pinned digest"; bad = 1 } }
    END { for (f in want) if (!(f in seen)) { print "sealed-build: toolchain file " f ": pinned, missing"; bad = 1 }
      exit bad }' "$2" - <<<"$got"
}
# toolchain_pins MODE: `--print` the pin lines of the installed toolchain this checkout's
# lean-toolchain names; `--check` it against this checkout's scripts/toolchain-pins.txt.
toolchain_pins() {
  local t d
  t="$(/usr/bin/tr -d '[:space:]' <"$checkout/lean-toolchain")"
  d="$(toolchain_dir "$checkout/lean-toolchain")" || { echo "sealed-build: $t is not installed"; return 1; }
  case "${1:-}" in
    --print)
      echo "# Released under Apache 2.0 license as described in the file LICENSE."
      echo "# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)"
      echo "# The SHA-256 of every file of the pinned Lean toolchain's folder, which the sealed build"
      echo "# checks before it runs any of them (docs/design/proofs-package.md, \"Pins\"). Written by"
      echo "# \`bash scripts/sealed-build.sh toolchain-pins --print\`; data, one file a line."
      echo "toolchain $t"
      toolchain_files "$d" ;;
    --check) toolchain_check "$d" "$checkout/scripts/toolchain-pins.txt" "$t" \
      && echo "sealed-build: toolchain $d: every file as pinned" ;;
    *) usage ;;
  esac
}

# materialize MANIFEST PKGDIR FROM: each git package of MANIFEST at its revision in PKGDIR/<dir>,
# from the object files of FROM/<dir>/.git (see the header). Fails on a package that is not a plain
# clone (a .git file, an alternates file), whose objects do not hold the revision or fail fsck.
materialize() {
  local manifest="$1" pkgdir="$2" from="$3" name rev url sub src dst
  /bin/mkdir -p "$pkgdir" || return 1
  while IFS="$(printf '\t')" read -r name rev url sub; do
    [ -n "$name" ] || continue
    src="$from/$name"; dst="$pkgdir/$name"
    [ -d "$src/.git" ] && [ ! -L "$src" ] && [ ! -L "$src/.git" ] \
      || { echo "sealed-build: $src is not a plain git clone of the package $name"; return 1; }
    [ ! -e "$src/.git/objects/info/alternates" ] && [ ! -e "$src/.git/objects/info/http-alternates" ] \
      || { echo "sealed-build: $src borrows objects from another repository (alternates)"; return 1; }
    [ ! -e "$dst" ] || { echo "sealed-build: $dst exists already"; return 1; }
    /bin/mkdir -p "$dst" && cleangit init -q --template= "$dst" || return 1
    # the object files only: packs and loose objects, never info/ (alternates), never the working copy
    (cd "$src/.git/objects" && /usr/bin/find . \( -path ./info -prune \) -o -type f \( -path './pack/*' -o \
      -path './[0-9a-f][0-9a-f]/*' \) -print | /usr/bin/cpio -pdm "$dst/.git/objects" 2>/dev/null) || return 1
    cleangit -C "$dst" fsck --no-progress --strict --no-dangling "$rev" >/dev/null 2>"$dst.fsck" \
      || { echo "sealed-build: the objects of $src fail git fsck at $rev: $(/usr/bin/head -3 "$dst.fsck")"; return 1; }
    /bin/rm -f "$dst.fsck"
    [ "$(cleangit -C "$dst" cat-file -t "$rev" 2>/dev/null)" = commit ] \
      || { echo "sealed-build: $src does not hold the pinned revision $rev of $name"; return 1; }
    cleangit -C "$dst" checkout -q --detach "$rev" && cleangit -C "$dst" remote add origin "$url" \
      || return 1
    [ "$(cleangit -C "$dst" rev-parse HEAD)" = "$rev" ] && [ -z "$(cleangit -C "$dst" status --porcelain)" ] \
      || { echo "sealed-build: $dst is not clean at $rev"; return 1; }
    [ -z "$sub" ] || [ -d "$dst/$sub" ] || { echo "sealed-build: $name has no folder $sub at $rev"; return 1; }
    echo "  $name $rev"
  done < <(/usr/bin/python3 -I -S - "$manifest" <<'PY'
import json, sys
for p in json.load(open(sys.argv[1]))["packages"]:
    if p.get("type") == "git":
        print("\t".join([p["name"].strip("«»"), p["rev"], p["url"], p.get("subDir") or ""]))
PY
)
}

# sealed_env <args...>: runs a program with the sealed build's clean environment (see the header).
sealed_env() {
  /usr/bin/env -i HOME="$S/home" TMPDIR="$S/tmp/" PATH=/usr/bin:/bin:/usr/sbin:/sbin LANG=C LC_ALL=C \
    GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_ALLOW_PROTOCOL=file GIT_TERMINAL_PROMPT=0 \
    GIT_NO_LAZY_FETCH=1 GIT_NO_REPLACE_OBJECTS=1 GIT_GRAFT_FILE=/dev/null LAKE_NO_CACHE=true LAKE_ARTIFACT_CACHE=false \
    LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}" "$@"
}
# shown LOG N: the last N lines of LOG, each prefixed with `   | ` (a log holds text the built code
# wrote, which must never pass for a line of this script).
shown() { /usr/bin/tail -n "$2" "$1" | /usr/bin/sed 's/^/   | /'; }
# judged LOG N: what a log of the checker says: every fault line (`FAIL ...`) and the last N lines, in the
# log's order, prefixed as by `shown`.
judged() {
  /usr/bin/awk -v n="$2" '{ l[NR] = $0 }
    END { for (i = 1; i <= NR; i++) if (i >= NR - n + 1 || l[i] ~ /^FAIL /) print "   | " l[i] }' "$1"
}
# run <name> <dir> <args...>: runs ARGS in DIR (under src/) with the clean environment, its output
# in logs/NAME.log, the last lines printed (prefixed); returns its status.
run() {
  local name="$1" dir="$2" rc; shift 2
  echo "-- $name"
  (cd "$S/src/$dir" && sealed_env "$@") >"$S/logs/$name.log" 2>&1; rc=$?
  if [ $rc = 0 ]; then shown "$S/logs/$name.log" 4; else shown "$S/logs/$name.log" 40; fi
  return $rc
}
# checker_ok: fails unless the checker's copy has the digest recorded when it was built.
checker_ok() { [ "$(sha "$S/bin/ideil-proofs-check")" = "$checker_sum" ]; }
# check <args...>: the checker's copy in src/proofs with the package's search path.
check() {
  checker_ok || { echo "sealed-build: the checker's copy changed after it was built"; return 1; }
  (cd "$S/src/proofs" && sealed_env LEAN_SYSROOT="$tc" LEAN_PATH="$lp" LEAN_SRC_PATH="$lsp" \
    "$S/bin/ideil-proofs-check" --runtime-symbols "$S/scan/runtime-symbols.txt" "$@")
}

# lean_lib_files: the plugins of the libraries that come with the app, as files under src/ (the list
# of the build, read by scripts/release-data.py lean-libs); nothing before the build made the list.
lean_lib_files() {
  local p
  [ -f "$S/src/.lake/build/lean-libs/libraries.txt" ] || return 0
  for p in $(/usr/bin/python3 -I -S "$here/release-data.py" lean-libs "$S/src/.lake/build/lean-libs/libraries.txt"); do
    echo ".lake/build/lib/$p"
  done
}

# The exported paths (see the header).
export_paths=(lakefile.lean lake-manifest.json lean-toolchain LICENSE '*.lean' CadEntry/ Ideil/ IdeilGui/ c/
  generator/lake-manifest.json proofs/ sketch/lakefile.toml sketch/lake-manifest.json
  sketch/lean-toolchain scripts/c-symbols.txt scripts/dependency-pins.txt scripts/toolchain-pins.txt)
# The product executables, as Lake names them, and the files they are, under src/; with the libraries
# that come with the app (lean-libs: their compiled modules and list under .lake/build/lean-libs, each
# plugin that the list names a file of .lake/build/lib, given its normalised digest as a program is).
product_targets=(ideil-gui-product ideil-product ideil-engine ideil-engine-lib ideil-engine-rt lean-libs cadview/cad-measure cad-entry)
product_files=(.lake/build/bin/ideil-gui-product .lake/build/bin/ideil-product .lake/build/bin/ideil-engine
  .lake/build/lib/libideil_engine.dylib .lake/build/bin/ideil-engine-rt .lake/build/bin/cad-entry
  cadview/.lake/build/bin/cad-measure cadview/.lake/build/cad-final/cad-measure .lake/build/bin/cad-measure)
cad_plugins=(libleancad_LeanKernel.dylib libcadview_CadView.dylib)
cad_records=(cadview/CadView/Cad/helper.receipt cadview/.lake/build/ir/MeasureMain.setup.json
  .lake/build/cad-inputs.txt .lake/build/cad-policy.json .lake/build/cad-records.txt
  .lake/build/cad-inventory.json .lake/build/cad-links.json .lake/build/cad-final/plugins.receipt)
for plugin in "${cad_plugins[@]}"; do
  product_files+=(".lake/build/cad-final/$plugin")
  cad_records+=(".lake/build/lib/$plugin.map")
done
# The cadview package's configuration and the sources of its library, exported with the paths above
# (see the header).
export_paths+=(cadview/lakefile.toml cadview/lake-manifest.json cadview/lean-toolchain
  cadview/CadView.lean cadview/CadView/ cadview/CadStartup.lean cadview/MeasureMain.lean)
# PILean's audit program of the manual's figures, under src/.
audit_program=.lake/packages/pilean/.lake/build/bin/pilean-audit
# The program roots whose imports are walked (with every module of proofs/IdeilProofs).
program_roots=(ProductMain Main EngineProductMain EngineTestMain IdeilGui.ProductMain IdeilGui.Main
  CadEntry MeasureMain CadView CadStartup)

# texport DEST ARGS...: scripts/tree-export.py export --build-inputs into DEST from this checkout
# (ARGS: --commit REV or --worktree, then the paths), with the system's Python: every exported path
# must pass the build-input rule (no build folder, hidden name or compiled artefact; only Lean
# sources, the sources directly in c/ and the listed files); its lines printed, the label (the last
# word of its last line) kept in export_label.
texport() {
  local dest="$1" out rc; shift
  out="$(/usr/bin/python3 -I -S "$here/tree-export.py" export --build-inputs --repo "$checkout" --dest "$dest" "$@")"; rc=$?
  printf '%s\n' "$out" | /usr/bin/sed 's/^/  /'
  [ $rc = 0 ] || return 1
  export_label="${out##* }"
}
# export_tree COMMIT: the tracked files of export_paths into src/ and the plants into plants/ (see
# the header); export_label is committed, staged-modified or worktree-modified.
export_tree() {
  local commit="$1" label
  /bin/mkdir -p "$S/scan" || return 1
  if [ -n "$commit" ]; then
    cleangit -C "$checkout" ls-tree -r --name-only "$commit" | /usr/bin/grep '\.lean$' >"$S/scan/tracked-lean.txt"
    texport "$S/plants" --commit "$commit" tests/fixtures/proofs/ || return 1
    texport "$S/src" --commit "$commit" "${export_paths[@]}" || return 1
  else
    # untracked .lean files (ignored ones too), judged once Lake has named the walked names
    cleangit -C "$checkout" ls-files -o -- '*.lean' | /usr/bin/grep -v -e '^\.lake/' -e '/\.lake/' \
      >"$S/scan/untracked-lean.txt" || true
    cleangit -C "$checkout" ls-files -- '*.lean' >"$S/scan/tracked-lean.txt"
    texport "$S/plants" --worktree tests/fixtures/proofs/ || return 1
    label="$export_label"
    texport "$S/src" --worktree "${export_paths[@]}" || return 1
    # the plants' label counts as much as the sources'
    case "$label/$export_label" in *worktree-modified*) export_label=worktree-modified ;;
      *staged-modified*) export_label=staged-modified ;; esac
  fi
}

# tree_digest: the SHA-256 of the sorted lines `<sha256>  <path>` of every exported file (src/ and
# plants/, before any package is put in place or anything is built: no file is left out), printed.
tree_digest() {
  (cd "$S" && /usr/bin/find src plants -type f -print0 | /usr/bin/sort -z | /usr/bin/xargs -0 /usr/bin/shasum -a 256) \
    | /usr/bin/shasum -a 256 | /usr/bin/cut -d' ' -f1
}

# pins_checked: the exported packages' lakefiles and manifests against the exported
# scripts/dependency-pins.txt: every listed file has its digest and every such file is listed.
pins_checked() {
  local pins="$S/src/scripts/dependency-pins.txt" want f bad=0
  while read -r want f; do
    case "$want" in ''|'#'*|audit-identity) continue ;; esac
    [ "$(cd "$S/src" && sha "$f" 2>/dev/null)" = "$want" ] || { echo "sealed-build: $f is not the file pinned in scripts/dependency-pins.txt"; bad=1; }
  done <"$pins"
  for f in "$S"/src/.lake/packages/*/lakefile.lean "$S"/src/.lake/packages/*/lakefile.toml \
      "$S"/src/.lake/packages/*/lake-manifest.json; do
    [ -e "$f" ] || continue
    f="${f#"$S/src/"}"
    /usr/bin/grep -q "  $f\$" "$pins" || { echo "sealed-build: $f is not pinned in scripts/dependency-pins.txt"; bad=1; }
  done
  [ $bad = 0 ]
}

# build_folders_fresh: the build folders the sealed build starts from, made empty by this script:
# no `.lake` (in any letter case) exists under src/ or plants/ but src/.lake/packages (made by
# materialize) and the packages' own; each package checkout passes the refusals of the build-input
# rule (`tree-export.py inputs-check`: no build folder, no compiled artefact); then src/.lake/build,
# src/proofs/.lake/build and each package's .lake/build are made here with mkdir, which fails on a
# path that exists, so each is a new, empty folder (the refusals above already leave none there).
build_folders_fresh() {
  local p d bad=0 extra
  extra="$(cd "$S" && /usr/bin/find src plants -iname .lake ! -path src/.lake -print)"
  [ -z "$extra" ] || { echo "sealed-build: a build folder before the build: $extra"; return 1; }
  [ "$(/bin/ls -A "$S/src/.lake")" = packages ] || { echo "sealed-build: src/.lake holds more than the packages"; return 1; }
  for p in "$S"/src/.lake/packages/*/; do
    /usr/bin/python3 -I -S "$here/tree-export.py" inputs-check "${p%/}" || bad=1
  done
  [ $bad = 0 ] || return 1
  for d in "$S/src/.lake/build" "$S/src/proofs/.lake" "$S/src/proofs/.lake/build"; do
    /bin/mkdir "$d" || { echo "sealed-build: $d could not be made as a new folder"; return 1; }
  done
  for p in "$S"/src/.lake/packages/*/; do
    for d in "${p}.lake" "${p}.lake/build"; do
      /bin/mkdir "$d" || { echo "sealed-build: $d could not be made as a new folder"; return 1; }
    done
  done
}

# toolchain_roots TC: the module roots the toolchain TC ships, one a line (`Init`, `Std`, `Lean`,
# `Lake`, ...: each folder or `<root>.olean` of TC/lib/lean, the name before its first `.`).
toolchain_roots() {
  /usr/bin/python3 -I -S - "$1/lib/lean" <<'PY'
import os, sys
lib = sys.argv[1]
roots = {n.split(".")[0] for n in os.listdir(lib)
         if os.path.isdir(os.path.join(lib, n)) or n.endswith(".olean")}
print("\n".join(sorted(roots)))
PY
}

# searchpath_ok TC SRC PATH...: every entry of each search path PATH (colon-separated: the
# LEAN_PATH Lake gives `lean` and the checker) is TC/lib/lean or a folder under SRC, and no entry
# but TC/lib/lean holds an entry named like a root of the toolchain (toolchain_roots), in any
# letter case (`Init`, `init.olean`, `Lean.olean.server`, ...). Lean takes a module from the first
# entry that holds its root, and Lake puts the packages' build folders before the toolchain's, so
# this is what ties `Init`, `Std`, `Lean` and `Lake` to the pinned toolchain. Prints each fault.
searchpath_ok() {
  local tc="$1" src="$2"; shift 2
  /usr/bin/python3 -I -S - "$tc" "$src" "$(toolchain_roots "$tc")" "$@" <<'PY'
import os, sys
tc, src, roots = sys.argv[1], sys.argv[2].rstrip("/") + "/", sys.argv[3].split()
folded = {r.casefold(): r for r in roots}
lib = os.path.join(tc, "lib", "lean")
bad = []
if not {"Init", "Std", "Lean", "Lake"} <= set(roots):
    bad.append(f"the toolchain's {lib} does not hold the roots Init, Std, Lean and Lake")
for sp in sys.argv[4:]:
    for e in sp.split(":"):
        if not e or os.path.realpath(e) == os.path.realpath(lib):
            continue
        if not os.path.realpath(e).startswith(src):
            bad.append(f"{e}: on the search path, outside the sealed sources and the toolchain")
            continue
        if not os.path.isdir(e):
            continue
        for n in os.listdir(e):
            r = n.split(".")[0].casefold()
            if r in folded:
                bad.append(f"{e}/{n}: named like the toolchain's root {folded[r]}, on the search path "
                           "before the toolchain")
for b in sorted(set(bad)):
    print("sealed-build: " + b)
sys.exit(1 if bad else 0)
PY
}

# root_named_sources TC ROOTS...: each Lean source or folder at the top of a source root ROOTS
# (the folders Lake reads sources from) whose name is a root of the toolchain in any letter case
# (`Init/`, `init.lean`, `Std.lean`): such a module would be looked up in place of the
# toolchain's. Prints each fault; status 1 when there is one. No pinned package provides such a
# module (LeAnTeX and PILean have none).
root_named_sources() {
  local tc="$1"; shift
  /usr/bin/python3 -I -S - "$(toolchain_roots "$tc")" "$@" <<'PY'
import os, sys
roots = {r.casefold(): r for r in sys.argv[1].split()}
bad = []
for root in sys.argv[2:]:
    for n in sorted(os.listdir(root)) if os.path.isdir(root) else []:
        p = os.path.join(root, n)
        stem = n[:-5] if n.endswith(".lean") else n if os.path.isdir(p) else None
        if stem is not None and stem.casefold() in roots:
            bad.append(f"{p}: a source named like the toolchain's root {roots[stem.casefold()]}")
for b in bad:
    print("sealed-build: " + b)
sys.exit(1 if bad else 0)
PY
}

# resolve: Lake's answer for which file each walked module is built from, into scan/map.tsv
# (`module<TAB>path`, `-` when Lake names none), and the source roots into scan/roots.txt.
resolve() {
  local roots=("${program_roots[@]}") m q
  while read -r m; do roots+=("$m"); done < <(cd "$S/src/proofs" && /usr/bin/find IdeilProofs -name '*.lean' \
    | /usr/bin/sed 's/\.lean$//; s|/|.|g' | /usr/bin/sort)
  q=(); for m in "${roots[@]}"; do q+=("+$m:transImports"); done
  (cd "$S/src/proofs" && sealed_env "$lake" query --json "${q[@]}") >"$S/scan/trans.json" 2>"$S/logs/query.log" \
    || { shown "$S/logs/query.log" 20; return 1; }
  printf '%s\n' "$lsp" | /usr/bin/tr ':' '\n' | while read -r r; do
    [ -n "$r" ] || continue
    case "$r/" in "$tc"/*) continue ;; esac
    (cd "$S/src/proofs" && cd "$r" 2>/dev/null && pwd -P)
  done | /usr/bin/sort -u >"$S/scan/roots.txt"
  # the walked modules, then each one's file
  /usr/bin/python3 -I -S - "$S/scan/trans.json" "${roots[@]}" >"$S/scan/modules.txt" <<'PY' || return 1
import json, sys
mods = set(sys.argv[2:])
for line in open(sys.argv[1]):
    if line.strip():
        mods.update(json.loads(line))
print("\n".join(sorted(mods)))
PY
  q=(); while read -r m; do q+=("+$m:lean"); done <"$S/scan/modules.txt"
  (cd "$S/src/proofs" && sealed_env "$lake" query "${q[@]}") >"$S/scan/files.txt" 2>>"$S/logs/query.log" \
    || { shown "$S/logs/query.log" 20; return 1; }
  /usr/bin/paste "$S/scan/modules.txt" "$S/scan/files.txt" >"$S/scan/map.tsv"
  # every other .lean file under a walked top-level name, in the source root Lake builds that name
  # from: Lake's answer for it too (`-` when it names none)
  /usr/bin/python3 -I -S - "$S/scan/map.tsv" "$S/scan/roots.txt" >"$S/scan/more.txt" <<'PY' || return 1
import os, sys
walked = dict(l.rstrip("\n").split("\t") for l in open(sys.argv[1]) if l.strip())
roots = [r.strip() for r in open(sys.argv[2]) if r.strip()]
owners = set()
for m, f in walked.items():
    rs = [r for r in roots if f.startswith(r + "/")]
    if rs:
        owners.add((max(rs, key=len), m.split(".")[0]))
more = set()
for r, top in owners:
    if os.path.isfile(os.path.join(r, top + ".lean")):
        more.add(top)
    for d, dirs, files in os.walk(os.path.join(r, top)):
        dirs[:] = [x for x in dirs if not x.startswith(".") and os.path.join(d, x) not in roots]
        for f in files:
            if f.endswith(".lean"):
                rel = os.path.relpath(os.path.join(d, f), r)[:-5].split(os.sep)
                if all(rel):
                    more.add(".".join(rel))
print("\n".join(sorted(more - set(walked))))
PY
  if [ -s "$S/scan/more.txt" ]; then
    q=(); while read -r m; do q+=("+$m:lean"); done <"$S/scan/more.txt"
    if (cd "$S/src/proofs" && sealed_env "$lake" query "${q[@]}") >"$S/scan/files2.txt" 2>>"$S/logs/query.log"; then
      /usr/bin/paste "$S/scan/more.txt" "$S/scan/files2.txt" >>"$S/scan/map.tsv"
    else  # a module Lake does not know: ask for each one
      while read -r m; do
        f="$(cd "$S/src/proofs" && sealed_env "$lake" query "+$m:lean" 2>/dev/null)" || f=-
        printf '%s\t%s\n' "$m" "${f:--}" >>"$S/scan/map.tsv"
      done <"$S/scan/more.txt"
    fi
  fi
  /bin/cat "$S/scan/modules.txt" "$S/scan/more.txt" >"$S/scan/all.txt"
  # a source named like a root of the toolchain, at the top of any source root (walked or not)
  local sroots=() sr
  while IFS= read -r sr; do sroots+=("$sr"); done <"$S/scan/roots.txt"
  root_named_sources "$tc" "${sroots[@]}" || return 1
  # a tracked .lean file of the checkout under a walked top-level name (in any letter case) that the
  # sealed build does not copy (a root-level IdeilProofs/ beside proofs/IdeilProofs/): another
  # search path over the checkout would find it
  # and an untracked .lean file of the checkout at its top level, or under a walked top-level name
  # at its top level or in proofs/ (the source roots a search path over the checkout would take)
  /usr/bin/touch "$S/scan/untracked-lean.txt"
  /usr/bin/python3 -I -S - "$S/scan/modules.txt" "$S/scan/tracked-lean.txt" "$S/src" \
      "$S/scan/untracked-lean.txt" <<'PY' || return 1
import os, sys
tops = {m.split(".")[0].lower() for m in open(sys.argv[1]).read().split()}
top = lambda p: p.split("/")[0].removesuffix(".lean").lower()
bad = [f"{p}: a tracked file under a walked name, outside the files the sealed build copies"
       for p in open(sys.argv[2]).read().splitlines()
       if top(p) in tops and not os.path.isfile(os.path.join(sys.argv[3], p))]
for p in open(sys.argv[4]).read().splitlines():
    rel = p.removeprefix("proofs/")
    if "/" not in p or top(p) in tops or top(rel) in tops:
        bad.append(f"{p}: an untracked file where a search path over the checkout finds it "
                   "(the sealed build reads tracked files only)")
for b in bad:
    print("sealed-build: " + b)
sys.exit(1 if bad else 0)
PY
  [ "$(/usr/bin/grep -c . "$S/scan/map.tsv")" = "$(/usr/bin/grep -c . "$S/scan/all.txt")" ] || return 1
  echo "  $(/usr/bin/wc -l <"$S/scan/map.tsv" | /usr/bin/tr -d ' ') modules resolved by Lake, $(/usr/bin/wc -l <"$S/scan/roots.txt" | /usr/bin/tr -d ' ') source roots"
}

# rsp_args RSP: the link inputs of a Lake response file, one `input <path>` line each (every path an
# argument names: an object, an archive, a library or framework folder, the sysroot), and a
# `fault <text>` line for an argument it cannot classify. Lake writes one argument a line, in
# double quotes, with `\` and `"` escaped (Lake.mkArgs); a line of another form is a fault, and so
# is a relative path, a path with a `.` or `..` component (it can name a folder outside the one it
# starts with), an unknown option or a `-Wl,` part outside the list below.
rsp_args() {
  /usr/bin/python3 -I -S - "$1" <<'PY'
import re, sys
WL = {"-dead_strip", "-no_fixup_chains", "-export_dynamic"}
FLAGS = {"-rdynamic", "-fuse-ld=lld", "-shared", "-dynamiclib", "-pthread", "-fPIC"}
args, out = [], []
file = sys.argv[1]
plugin = file.endswith(("/lib/libleancad_LeanKernel.dylib.rsp", "/lib/libcadview_CadView.dylib.rsp"))
data = open(file, encoding="utf-8").read()
if not data.endswith("\n"):
    out.append("fault no complete final argument")
for n, line in enumerate(data.split("\n")[:-1], 1):
    m = re.fullmatch(r'"((?:[^"\\]|\\.)*)"', line)
    if not m:
        out.append(f"fault line {n} is not one quoted argument")
        continue
    args.append(re.sub(r"\\(.)", r"\1", m.group(1)))
i = 0
def path(p, what):
    if not p.startswith("/"):
        out.append(f"fault {what} {p!r} is not an absolute path")
    elif any(c in (".", "..") for c in p.split("/")):
        out.append(f"fault {what} {p!r} has a . or .. component")
    else:
        out.append(f"input {p}")
while i < len(args):
    a = args[i]
    nxt = args[i + 1] if i + 1 < len(args) else None
    if plugin and a in ("-nostdlib", "-Wl,-undefined,error"):
        i += 1
        continue
    if plugin and a == "-target" and nxt == "arm64-apple-darwin24.6.0":
        i += 2
        continue
    if plugin and a == "-Wl,-map," + file[:-4] + ".map":
        path(file[:-4] + ".map", "link map")
        i += 1
        continue
    if a in ("-L", "-F", "--sysroot", "-o"):
        if nxt is None:
            out.append(f"fault {a} without its argument")
        else:
            path(nxt, a)
        i += 2
        continue
    if a == "-framework":
        if nxt is None or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", nxt):
            out.append(f"fault -framework {nxt!r}")
        i += 2
        continue
    if a.startswith(("-L", "-F")) or a.startswith("--sysroot="):
        path(a.split("=", 1)[1] if a.startswith("--") else a[2:], a[:2])
    elif re.fullmatch(r"-l[A-Za-z0-9_+.-]+", a) or a in FLAGS or re.fullmatch(r"-mmacosx-version-min=[0-9.]+", a):
        pass
    elif a.startswith("-Wl,"):
        parts = a[4:].split(",")
        if len(parts) == 1 and parts[0] in WL:
            pass
        elif len(parts) == 2 and parts[0] == "-e" and re.fullmatch(r"_[A-Za-z0-9_]+", parts[1]):
            pass
        elif not plugin and parts == ["-undefined", "dynamic_lookup"]:
            pass
        elif len(parts) == 2 and parts[0] == "-install_name" and re.fullmatch(r"@rpath/[A-Za-z0-9_.+-]+", parts[1]):
            pass
        else:
            out.append(f"fault the linker argument {a!r} is not one the check knows")
    elif a.startswith("-"):
        out.append(f"fault the option {a!r} is not one the check knows")
    else:
        path(a, "the input")
    i += 1
print("\n".join(out))
PY
}

# The response files of the product's executables and library and of the audit program (the files
# their link read).
product_rsps=(.lake/build/bin/ideil-gui-product.rsp .lake/build/bin/ideil-product.rsp
  .lake/build/bin/ideil-engine.rsp .lake/build/bin/ideil-engine-rt.rsp .lake/build/lib/libideil_engine.dylib.rsp
  .lake/build/bin/cad-entry.rsp cadview/.lake/build/bin/cad-measure.rsp
  .lake/build/lib/libleancad_LeanKernel.dylib.rsp .lake/build/lib/libcadview_CadView.dylib.rsp
  "$audit_program.rsp")

# The SDK folders of the system: the Command Line Tools', and that of Xcode in the Applications
# folder (the folders the lakefile searches, `macSdkFolders`).
# One text, the folders joined by `:`.
sdk_folders="/Library/Developer/CommandLineTools/SDKs:/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs"

# sdk_place_ok SDK: SDK is a folder named `<name>.sdk` directly in an SDK folder of the system
# (sdk_folders), written without a `.` or `..` component.
sdk_place_ok() {
  local d ds
  case "$1" in */./*|*/../*|*/.|*/..) return 1 ;; esac
  case "$(/usr/bin/basename "$1")" in ?*.sdk) ;; *) return 1 ;; esac
  IFS=: read -r -a ds <<<"$sdk_folders"
  for d in "${ds[@]}"; do [ "$(/usr/bin/dirname "$1")" = "$d" ] && return 0; done
  return 1
}

# sdk_version FILE: the Version of the SDKSettings.json FILE, or `?` when the file gives none in the
# form of a version number.
sdk_version() {
  /usr/bin/python3 -I -S - "$1" <<'PY'
import json, re, sys
try:
    v = json.load(open(sys.argv[1], encoding="utf-8")).get("Version", "")
except (OSError, ValueError, AttributeError):
    v = ""
print(v if isinstance(v, str) and re.fullmatch(r"[0-9]+(\.[0-9]+){0,3}", v) else "?")
PY
}

# sdk_id SDK: `<version> <sha256>` of the SDK folder's SDKSettings.json: its Version (sdk_version)
# and the file's SHA-256; fails without the file.
sdk_id() {
  local v
  [ -f "$1/SDKSettings.json" ] || return 1
  v="$(sdk_version "$1/SDKSettings.json")"
  printf '%s %s\n' "${v:-?}" "$(sha "$1/SDKSettings.json")"
}

# link_sdk: the SDK that the GUI's link names (the folder of the first `-F<sdk>/System/Library/
# Frameworks` of ideil-gui-product's response file), printed; fails when there is none or when it
# is in no SDK folder of the system (sdk_place_ok).
link_sdk() {
  local kind p sdk=""
  while IFS=' ' read -r kind p; do
    case "$kind $p" in "input "*/System/Library/Frameworks) sdk="${p%/System/Library/Frameworks}"; break ;; esac
  done < <(rsp_args "$S/src/.lake/build/bin/ideil-gui-product.rsp")
  [ -n "$sdk" ] && [ -f "$sdk/SDKSettings.json" ] || { echo "sealed-build: the GUI's link names no SDK" >&2; return 1; }
  sdk_place_ok "$sdk" || { echo "sealed-build: the GUI links the SDK $sdk, which is in no SDK folder of the system" >&2; return 1; }
  printf '%s\n' "$sdk"
}

# link_check: every input of each product response file (rsp_args) is under src/, the toolchain or
# the SDK of the GUI's link (link_sdk), and no argument is a fault (a path with a `.` or `..`
# component is one, and is refused here again); the inputs listed in logs/link-inputs.txt.
link_check() {
  local rsp kind p bad=0 sdk parsed
  sdk="$(link_sdk)" || return 1
  : >"$S/logs/link-inputs.txt"
  for rsp in "${product_rsps[@]}"; do
    [ -f "$S/src/$rsp" ] || { echo "sealed-build: no link response file $rsp"; bad=1; continue; }
    parsed="$(rsp_args "$S/src/$rsp")" || { echo "sealed-build: cannot parse $rsp"; bad=1; continue; }
    while IFS=' ' read -r kind p; do
      [ -n "$kind" ] || continue
      if [ "$kind" != input ]; then echo "sealed-build: $(/usr/bin/basename "$rsp" .rsp): $p"; bad=1; continue; fi
      echo "$(/usr/bin/basename "$rsp" .rsp) $p" >>"$S/logs/link-inputs.txt"
      case "$p" in */./*|*/../*|*/.|*/..) echo "sealed-build: $(/usr/bin/basename "$rsp" .rsp) links $p, a path with a . or .. component"; bad=1; continue ;; esac
      case "$p" in "$S/src/"*|"$tc"|"$tc/"*|"$sdk/"*) ;;
        *) echo "sealed-build: $(/usr/bin/basename "$rsp" .rsp) links $p, outside the sealed directory, the toolchain and the SDK"; bad=1 ;;
      esac
    done <<<"$parsed"
  done
  [ $bad = 0 ]
}

# write_seal RESULT: the seal manifest (see the header), its digest printed.
write_seal() {
  local result="$1" f
  {
    echo "ideil-seal 1"
    echo "commit $commit_sha"
    echo "exported $export_kind $export_label"
    echo "tree $tree_sum"
    echo "toolchain $(/usr/bin/tr -d '[:space:]' <"$S/src/lean-toolchain") $tc $(sha "$tc/bin/lean")"
    echo "toolchain-pins $(sha "$S/src/scripts/toolchain-pins.txt")"
    [ -z "${trusted_digest:-}" ] || echo "trusted-base $trusted_digest"
    echo "system /usr/bin/git $(/usr/bin/git --version 2>/dev/null)"
    echo "system /usr/bin/shasum $(/usr/bin/shasum --version 2>/dev/null)"
    echo "system /usr/bin/python3 $(/usr/bin/python3 --version 2>&1)"
    echo "system /usr/bin/xcrun $(/usr/bin/xcrun --version 2>/dev/null)"
    echo "cc $(sealed_env /usr/bin/xcrun -f cc 2>/dev/null) $(sealed_env /usr/bin/cc --version 2>/dev/null | /usr/bin/head -1)"
    f="$(sealed_env /usr/bin/xcrun --show-sdk-path 2>/dev/null)"
    if [ -n "$f" ] && [ -d "$f" ]; then f="$(cd "$f" && /bin/pwd -P)"; echo "sdk $f $(sdk_id "$f" || echo '? no-settings')"
    else echo "sdk none (xcrun names no SDK folder)"; fi
    f="$(link_sdk 2>/dev/null)" && echo "link-sdk $f $(sdk_id "$f")"
    echo "checker $checker_sum"
    echo "audit-identity ${audit_id:-}"
    echo "scan $(/usr/bin/grep '^proofs scan:' "$S/logs/scan.log" 2>/dev/null | /usr/bin/tail -1)"
    echo "verdict $(/usr/bin/grep '^proofs:' "$S/logs/check.log" 2>/dev/null | /usr/bin/tail -1)"
    echo "result $result"
    (cd "$S/src" && /usr/bin/find .lake/build cadview/.lake/build sketch/.lake/build proofs/.lake/build .lake/packages/*/.lake/build -type f \( -name '*.olean' \
        -o -name '*.olean.*' -o -name '*.ilean' -o -name '*.ir' -o -name '*.c' -o -name '*.o' -o -name '*.o.export' \
        -o -name '*.o.noexport' -o -name '*.a' -o -name '*.dylib' -o -path .lake/build/lean-libs/libraries.txt \) -print0 2>/dev/null; \
      printf '%s\0' "${product_files[@]}" "${product_rsps[@]}" "${cad_records[@]}" "$audit_program") | /usr/bin/sort -zu | (cd "$S/src" && /usr/bin/xargs -0 /usr/bin/shasum -a 256 2>/dev/null) \
      | /usr/bin/sed 's/^/file /'
    for f in "${product_files[@]}" $(lean_lib_files); do
      [ -f "$S/src/$f" ] && echo "normal $(/usr/bin/python3 -I -S "$here/build-manifest.py" normal "$S/src/$f")  $f"
    done
  } >"$S/SEAL"
  sha "$S/SEAL"
}

# build ARGS...: the `build` command (see the header).
build() {
  local root="" commit="" from="" rc t0 t1
  while [ $# -gt 0 ]; do
    case "$1" in
      --root) root="${2:?}"; shift 2 ;; --commit) commit="${2:?}"; shift 2 ;;
      --packages-from) from="${2:?}"; shift 2 ;; --result) result_file="${2:?}"; shift 2 ;;
      --trusted-digest) trusted_digest="${2:?}"; shift 2 ;; *) usage ;;
    esac
  done
  [[ "${trusted_digest:-0000000000000000000000000000000000000000000000000000000000000000}" =~ ^[0-9a-f]{64}$ ]] \
    || die "the trusted digest is not 64 hexadecimal digits"
  [ -n "$from" ] || from="$checkout"
  [ -n "${result_file:-}" ] || usage
  [ -n "$root" ] || root="$(rl_user_tmp)/ideil-sealed"
  root="$(rl_root_ok "$root")" || die "$root"
  case "$root/" in "$checkout"/*) die "the root $root is inside this checkout" ;; esac
  # the result file: the caller's, empty, a regular file of this account, outside the root and the checkout
  rl_plain_path "$result_file" && [ -f "$result_file" ] && [ ! -L "$result_file" ] && [ ! -s "$result_file" ] \
    && [ "$(/usr/bin/stat -f %u "$result_file")" = "$(/usr/bin/id -u)" ] || { result_file=""; die "the result file is not an empty regular file of this account"; }
  case "$(cd "$(/usr/bin/dirname "$result_file")" && pwd -P)/" in "$root"/*|"$checkout"/*) result_file=""; die "the result file is inside the root or the checkout" ;; esac
  rl_stale_sweep "$root" | /usr/bin/sed 's/^/sealed-build: /'
  S="$(umask 077 && /usr/bin/mktemp -d "$root/seal.XXXXXX")" || die "mktemp"
  S="$(cd "$S" && pwd -P)"
  rl_marker "$S" || die "the marker"
  /bin/mkdir -p "$S/home" "$S/tmp" "$S/logs" "$S/scan" "$S/bin" "$S/out" || die "mkdir"
  say "directory $S"
  t0=$(/bin/date +%s)
  if [ -n "$commit" ]; then
    commit_sha="$(cleangit -C "$checkout" rev-parse --verify "$commit^{commit}")" || die "no commit $commit"
    export_kind="commit"
  else
    commit_sha="$(cleangit -C "$checkout" rev-parse HEAD)" || die "no HEAD"
    export_kind="worktree"
  fi
  export_tree "$commit" || die "the export"
  tree_sum="$(tree_digest)"
  say "exported $export_kind $export_label at $commit_sha (tree $tree_sum)"
  [ "$(/usr/bin/tr -d '[:space:]' <"$S/src/cadview/lean-toolchain")" = "$(/usr/bin/tr -d '[:space:]' <"$S/src/lean-toolchain")" ] \
    || die "cadview/lean-toolchain differs from lean-toolchain"
  tc="$(toolchain_dir "$S/src/lean-toolchain")" || die "the toolchain $(/bin/cat "$S/src/lean-toolchain") is not installed"
  [ "$(/usr/bin/tr -d '[:space:]' <"$S/src/proofs/lean-toolchain")" = "$(/usr/bin/tr -d '[:space:]' <"$S/src/lean-toolchain")" ] \
    || die "proofs/lean-toolchain differs from lean-toolchain"
  [ "$(/usr/bin/tr -d '[:space:]' <"$S/src/sketch/lean-toolchain")" = "$(/usr/bin/tr -d '[:space:]' <"$S/src/lean-toolchain")" ] \
    || die "sketch/lean-toolchain differs from lean-toolchain"
  lake="$tc/bin/lake"
  say "toolchain $tc"
  # 0. the toolchain's files against their pins, before any of them runs
  t1=$(/bin/date +%s)
  toolchain_check "$tc" "$S/src/scripts/toolchain-pins.txt" "$(/usr/bin/tr -d '[:space:]' <"$S/src/lean-toolchain")" \
    || die "the toolchain is not the pinned one"
  say "toolchain: $(/usr/bin/grep -cE '^[0-9a-f]{64}  ' "$S/src/scripts/toolchain-pins.txt") files as pinned ($(( $(/bin/date +%s) - t1 )) s)"
  materialize "$S/src/lake-manifest.json" "$S/src/.lake/packages" "$from/.lake/packages" \
    || die "the packages"
  pins_checked || die "dependencies"
  say "dependencies: their lakefiles and manifests as pinned"
  build_folders_fresh || die "the build folders"
  # the search paths Lake gives `lean` (both workspaces): the toolchain's roots only from it
  lp="$(cd "$S/src/proofs" && sealed_env "$lake" env printenv LEAN_PATH)" || die "LEAN_PATH"
  lsp="$(cd "$S/src/proofs" && sealed_env "$lake" env printenv LEAN_SRC_PATH)" || die "LEAN_SRC_PATH"
  lpr="$(cd "$S/src" && sealed_env "$lake" env printenv LEAN_PATH)" || die "the root's LEAN_PATH"
  searchpath_ok "$tc" "$S/src" "$lp" "$lpr" || die "the search path before the build"
  say "build folders: made empty here; the toolchain's roots ($(toolchain_roots "$tc" | /usr/bin/tr '\n' ' '| /usr/bin/sed 's/ $//')) only from $tc/lib/lean"
  # 2. the checker, before anything of IDEiL is built
  run checker proofs "$lake" -R build --wfail ideil-proofs-check || die "checker"
  searchpath_ok "$tc" "$S/src" "$lp" "$lpr" || die "the search path after the checker's build"
  /bin/cp "$S/src/proofs/.lake/build/bin/ideil-proofs-check" "$S/bin/ideil-proofs-check" && /bin/chmod 500 "$S/bin/ideil-proofs-check" \
    || die "checker copy"
  checker_sum="$(sha "$S/bin/ideil-proofs-check")"
  /usr/bin/nm -gjU "$tc/lib/lean/libleanshared.dylib" >"$S/scan/runtime-symbols.txt" || die "the runtime's symbols"
  # 3. Lake's source files, and the scan, before anything of IDEiL is built
  echo "-- resolve"
  resolve || die "Lake's source files"
  echo "-- scan"
  t1=$(/bin/date +%s)
  local pmods=() pm
  while IFS= read -r -d '' pm; do pmods+=("$pm"); done < <(rl_proof_modules "$S/src/proofs")
  check --scan --lake-files "$S/scan/map.tsv" --source-roots "$S/scan/roots.txt" "${program_roots[@]}" "${pmods[@]}" \
    >"$S/logs/scan.log" 2>&1; rc=$?
  judged "$S/logs/scan.log" 4
  echo "   ($(( $(/bin/date +%s) - t1 )) s)"
  if [ -n "${scan_only:-}" ]; then
    [ $rc = 0 ] || die "scan"
    say "the scan alone: nothing of IDEiL was built"; report PASS; return 0
  fi
  if [ $rc != 0 ]; then write_seal FAIL >/dev/null; /bin/chmod -R a-w "$S"; die "scan; see $S/logs/scan.log"; fi
  # 4. the build
  t1=$(/bin/date +%s)
  # The first import of the command needs the signed helper. Hosts need both signed plugins.
  run cad-profile . /usr/bin/python3 -I -S "$here/cad-delivery.py" profile product "$tc" || die "CAD profile"
  run measure-link . "$lake" build --wfail cadview/cad-measure || die "measurement link"
  run measure-sign . /usr/bin/python3 -I -S "$here/cad-delivery.py" helper product "$tc" || die "measurement signature"
  run cad-link . "$lake" build --wfail lean-libs || die "CAD links"
  run cad-sign . /usr/bin/python3 -I -S "$here/cad-delivery.py" plugins product "$tc" || die "CAD signatures"
  run build proofs "$lake" build --wfail IdeilProofs || die "build"
  run programs proofs "$lake" build --wfail +IdeilGui.ProductMain +IdeilGui.Main +ProductMain +Main \
    +EngineProductMain +EngineTestMain +CadEntry +MeasureMain +CadView +CadStartup || die "programs"
  run product . "$lake" build --wfail "${product_targets[@]}" || die "product"
  (cd "$S/src" && sealed_env "$lake" env "$tc/bin/lean" --run "$here/CadInventory.lean") \
    >"$S/src/.lake/build/cad-records.txt" || die "compiled CAD identities"
  run cad-audit . /usr/bin/python3 -I -S "$here/cad-delivery.py" audit product "$tc" || die "CAD inventory"
  run audit . "$lake" build --wfail pilean/pilean-audit || die "the audit of the figures"
  audit_id="$(figure_audit_identity)" || die "the audit of the figures: $audit_id"
  say "the audit of the figures: identity $audit_id, as pinned"
  echo "   (build $(( $(/bin/date +%s) - t1 )) s)"
  searchpath_ok "$tc" "$S/src" "$lp" "$lpr" || die "the search path after the build"
  link_check || die "link inputs"
  say "link inputs: every path under the sealed directory, the toolchain or the SDK"
  # 5. the verdict
  echo "-- check"
  t1=$(/bin/date +%s)
  check --out "$S/out" >"$S/logs/check.log" 2>&1; rc=$?
  judged "$S/logs/check.log" 4
  echo "   ($(( $(/bin/date +%s) - t1 )) s)"
  local result=PASS; [ $rc = 0 ] || result=FAIL
  # 6. the seal
  local digest; digest="$(write_seal "$result")"
  /bin/chmod -R a-w "$S"
  say "seal: $(/usr/bin/grep -c '^file ' "$S/SEAL") files; $(( $(/bin/date +%s) - t0 )) s in all"
  [ "$result" = PASS ] || die "verdict; see $S/logs/check.log; directory $S"
  report PASS "$digest"
  say "SEALED $S $digest (the result file holds the directory and the digest)"
}

# scan_alone ARGS...: the `scan` command (see the header): `build` stopped after the scan (scan_only), in a
# shell of its own, then its directory removed by the bounded removal.
scan_alone() {
  local a res d rc
  for a in "$@"; do case "$a" in --result|--trusted-digest) usage ;; esac; done
  res="$(rl_result_new)" || { say "scan FAIL (no result file)"; return 1; }
  (scan_only=1; build --result "$res" "$@"); rc=$?
  d="$(rl_result_get "$res" directory)"
  [ $rc = 0 ] && [ "$(rl_result_get "$res" result)" != PASS ] && rc=1
  rl_result_drop "$res"
  if [ -n "$d" ]; then rl_bounded_remove "${d%/*}" "$d" || rc=1; fi
  if [ $rc = 0 ]; then say "scan PASS"; else say "scan FAIL"; fi
  return $rc
}

# sealed_ok SEALED FILE: fails, saying why, unless FILE (under SEALED/src) has the digest that
# SEALED's manifest lists for it.
sealed_ok() {
  local want
  want="$(/usr/bin/awk -v f="$2" '$1 == "file" && $3 == f { print $2 }' "$1/SEAL")"
  [ -n "$want" ] || { echo "sealed-build: $2 is not in the seal manifest"; return 1; }
  [ "$(sha "$1/src/$2" 2>/dev/null)" = "$want" ] \
    || { echo "sealed-build: $2 does not have the digest the seal manifest lists"; return 1; }
}

# verify SEALED --commit SHA [--digest D] [FILE...]: see the header.
verify() {
  local s="${1:-}" want="" digest="" modified=0; shift || usage
  [ -d "$s" ] && [ -f "$s/SEAL" ] || { echo "sealed-build: no seal manifest in '$s'"; return 1; }
  local files=()
  while [ $# -gt 0 ]; do
    case "$1" in --commit) want="${2:?}"; shift 2 ;; --digest) digest="${2:?}"; shift 2 ;;
      --allow-modified) modified=1; shift ;; *) files+=("$1"); shift ;; esac
  done
  [ -n "$want" ] && [ -n "$digest" ] || usage
  if [ "$(sha "$s/SEAL")" != "$digest" ]; then
    echo "sealed-build: the seal manifest of $s is not the one the sealed build wrote"; return 1
  fi
  /usr/bin/grep -qx 'ideil-seal 1' "$s/SEAL" && /usr/bin/grep -qx 'result PASS' "$s/SEAL" \
    || { echo "sealed-build: the seal manifest of $s does not say PASS"; return 1; }
  /usr/bin/grep -qx "commit $want" "$s/SEAL" || { echo "sealed-build: $s was not sealed at the commit $want"; return 1; }
  /usr/bin/grep -qxE 'exported (commit|worktree) committed' "$s/SEAL" || [ $modified = 1 ] \
    || { echo "sealed-build: $s was sealed from modified files, not from the commit"; return 1; }
  verify_products "$s" "$want" "${files[@]+"${files[@]}"}"
}

# verify_products SEALED COMMIT [FILE...]: require every product and CAD record as well as
# the caller's files. A valid seal header on its own never establishes delivery.
verify_products() {
  local s="$1" want="$2" f bad=0 kind p linked tcdir seen=" " parsed
  shift 2
  local files=("$@")
  tcdir="$(/usr/bin/awk '$1 == "toolchain" { print $3 }' "$s/SEAL")"
  for f in "${cad_records[@]}" "${product_rsps[@]}"; do sealed_ok "$s" "$f" || return 1; done
  (cd "$s/src" && /usr/bin/python3 -I -S "$here/cad-delivery.py" verify product "$tcdir") || return 1
  files+=("${product_files[@]}" .lake/build/lib/libleancad_LeanKernel.dylib .lake/build/lib/libcadview_CadView.dylib)
  for f in "${files[@]}"; do
    case "$seen" in *$'\n'"$f"$'\n'*) continue ;; esac
    seen="$seen"$'\n'"$f"$'\n'
    if ! sealed_ok "$s" "$f"; then bad=1; continue; fi
    # Signed derivatives and the staged helper have no second link.
    linked="$f"
    case "$f" in
      .lake/build/bin/cad-measure|cadview/.lake/build/cad-final/cad-measure) linked=cadview/.lake/build/bin/cad-measure ;;
      .lake/build/cad-final/*.dylib) linked=".lake/build/lib/${f##*/}" ;;
    esac
    if [ "$f" != "$linked" ]; then
      # Each link is also in the mandatory file list. Check the common inputs there.
      case " ${files[*]} " in *" $linked "*) continue ;; esac
      echo "sealed-build: $f has no linked input $linked"; bad=1; continue
    fi
    case "$f" in .lake/build/bin/*|cadview/.lake/build/bin/cad-measure|.lake/build/lib/*.dylib|"$audit_program")
      [ -f "$s/src/$f.rsp" ] || { echo "sealed-build: no link response file for $f"; bad=1; continue; }
      parsed="$(rsp_args "$s/src/$f.rsp")" || { echo "sealed-build: cannot parse $f.rsp"; bad=1; continue; }
      while IFS=' ' read -r kind p; do
        [ -n "$kind" ] || continue
        [ "$kind" = input ] || { echo "sealed-build: $f.rsp: $p"; bad=1; continue; }
        case "$p" in "$s/src/"*) [ -d "$p" ] || sealed_ok "$s" "${p#"$s/src/"}" || bad=1 ;; esac
      done <<<"$parsed"
      ;;
    esac
  done
  [ $bad = 0 ] || return 1
  echo "sealed-build: VERIFIED $s (commit $want, ${#files[@]} files and their link inputs)"
}

# adopt SEALED: sets S, tc, lake, lp, lsp and checker_sum from a sealed directory (its manifest).
adopt() {
  S="$(cd "${1:?}" && pwd -P)" || return 1
  [ -f "$S/SEAL" ] || { echo "sealed-build: no seal manifest in $S"; return 1; }
  tc="$(/usr/bin/awk '$1 == "toolchain" { print $3 }' "$S/SEAL")"; lake="$tc/bin/lake"
  checker_sum="$(/usr/bin/awk '$1 == "checker" { print $2 }' "$S/SEAL")"
}

# figure_audit_identity: the identity that the built audit program prints (64 hexadecimal digits: a
# digest of its PILean's sources, of the record of LeAnTeX and of its Lean), printed when it is the
# one line `audit-identity` of the exported scripts/dependency-pins.txt; else the reason, and status 1.
figure_audit_identity() {
  local id want
  id="$(sealed_env "$S/src/.lake/packages/pilean/.lake/build/bin/pilean-audit" --identity 2>/dev/null)" || { echo "it does not print its identity"; return 1; }
  want="$(/usr/bin/awk '$1 == "audit-identity" { print $2 }' "$S/src/scripts/dependency-pins.txt")"
  [[ "$id" =~ ^[0-9a-f]{64}$ ]] || { echo "its identity is not 64 hexadecimal digits"; return 1; }
  [ "$id" = "$want" ] || { echo "its identity is $id, and scripts/dependency-pins.txt pins ${want:-none}"; return 1; }
  printf '%s\n' "$id"
}

# figure_audit SEALED WORK MANIFEST MODULES FOLDER...: see the header (figure-audit).
figure_audit() {
  local work="$2" manifest="$3" modules="$4" d m args=(); adopt "$1" || return 1; shift 4
  sealed_ok "$S" "$audit_program" || return 1
  for d in "$@"; do args+=(--lib "$d"); done
  while IFS= read -r m; do args+=(--module "$m"); done <"$modules"
  /bin/mkdir "$work/home" "$work/tmp" || return 1
  for d in audit.txt audit.err audit.exit; do [ ! -e "$work/$d" ] || { echo "sealed-build: $work/$d exists"; return 1; }; done
  /usr/bin/env -i HOME="$work/home" TMPDIR="$work/tmp/" PATH=/usr/bin:/bin "$S/src/.lake/packages/pilean/.lake/build/bin/pilean-audit" ${args[@]+"${args[@]}"} \
    --manifest "$manifest" --self-check --wall 1800 >"$work/audit.txt" 2>"$work/audit.err"
  printf '%s\n' "$?" >"$work/audit.exit"
}

# selftest SEALED: the check's self-test in a copy of SEALED (`plants.XXXXXX` beside it, removed at
# the end): the tracked plants copied in, `ProofsPlanted` built there (its metaprograms run in the
# copy, never in SEALED), and the checker's copy (its sealed digest checked) run with --selftest.
selftest() {
  adopt "$1" || return 1
  local P rc
  P="$(umask 077 && /usr/bin/mktemp -d "$(/usr/bin/dirname "$S")/plants.XXXXXX")" || return 1
  rl_marker "$P" || return 1
  /bin/cp -c -R "$S/src" "$P/src" && /bin/chmod -R u+w "$P/src" && /bin/cp -R "$S/plants/tests" "$P/src/" || return 1
  /bin/mkdir -p "$P/home" "$P/tmp" "$P/logs"
  /usr/bin/sed "s|$S/src/|$P/src/|" "$S/scan/map.tsv" >"$P/map.tsv"
  local S_sealed="$S"; S="$P"; checker_sum="$(/usr/bin/awk '$1 == "checker" { print $2 }' "$S_sealed/SEAL")"
  lp="$(cd "$S/src/proofs" && sealed_env "$lake" env printenv LEAN_PATH)" || return 1
  lsp="$(cd "$S/src/proofs" && sealed_env "$lake" env printenv LEAN_SRC_PATH)" || return 1
  searchpath_ok "$tc" "$S/src" "$lp" || { S="$S_sealed"; return 1; }
  # the planted faults carry a `sorry` on purpose: built without --wfail
  run planted proofs "$lake" build ProofsPlanted || { S="$S_sealed"; return 1; }
  searchpath_ok "$tc" "$S/src" "$lp" || { S="$S_sealed"; return 1; }
  # the toolchain's compiler panics (and goes on: a panic does not stop `lean`) when it writes
  # ProofsPlanted.UnsafeRec and ProofsPlanted.UnsafeRecForms, whose metaprograms add a
  # `_unsafe_rec` past the elaborator, so the compiler's tables lack its entries (an assertion of
  # the compiler's export, `getImpureDeclIndices`, when `lean` writes the module); a panic in any
  # other plant fails the self-test
  local panics
  panics="$(/usr/bin/awk '/Built ProofsPlanted/ { m = $4 } /^PANIC/ { print m }' "$S/logs/planted.log" | /usr/bin/sort | /usr/bin/uniq -c)"
  if [ -n "$panics" ]; then
    echo "   the compiler's panics while the plants were written: $(echo $panics)"
    if echo "$panics" | /usr/bin/grep -qvE ' ProofsPlanted\.UnsafeRec(Forms)?$'; then
      echo "sealed-build: a plant other than ProofsPlanted.UnsafeRec and UnsafeRecForms made the compiler panic"
      S="$S_sealed"; return 1
    fi
  fi
  /bin/mkdir -p "$S/bin" "$S/scan" && /bin/cp "$S_sealed/bin/ideil-proofs-check" "$S/bin/" && /bin/cp "$S_sealed/scan/runtime-symbols.txt" "$S/scan/"
  echo "-- selftest"
  check --selftest --lake-files "$P/map.tsv" >"$S/logs/selftest.log" 2>&1; rc=$?
  if [ $rc = 0 ]; then shown "$S/logs/selftest.log" 8; else /usr/bin/grep -v '^ok  ' "$S/logs/selftest.log" | /usr/bin/tail -n 40 | /usr/bin/sed 's/^/   | /'; fi
  # the second checker on the plants: Clean accepted, SkipKernel rejected (the copy's engine is
  # the sealed one: its digest checked)
  if [ $rc = 0 ]; then
    [ "$(sha "$S/src/.lake/build/bin/ideil-engine")" = "$(/usr/bin/awk '$1 == "file" && $3 == ".lake/build/bin/ideil-engine" { print $2 }' "$S_sealed/SEAL")" ] \
      || { echo "sealed-build: the copy's ideil-engine is not the sealed one"; rc=1; }
  fi
  if [ $rc = 0 ]; then
    echo "-- recheck-clean"
    recheck_here recheck-clean ProofsPlanted.Clean || rc=1
  fi
  if [ $rc = 0 ]; then
    echo "-- recheck-refuses"
    local out; out="$(recheck_here recheck-refuses ProofsPlanted.SkipKernel)"; local r=$?
    echo "$out"
    case "$out" in *"con-leche: rejected: "*) [ $r = 1 ] || rc=1 ;; *) rc=1 ;; esac
    [ $rc = 0 ] || echo "sealed-build: ProofsPlanted.SkipKernel was not rejected (exit $r)"
  fi
  S="$S_sealed"
  [ $rc = 0 ] && rl_bounded_remove "$(/usr/bin/dirname "$S")" "$P"
  return $rc
}

# recheck SEALED NAME MODULE...: the constants MODULE... declare (the checker's --names), exported
# with the toolchain's leanexport from SEALED's .olean files and judged by SEALED's ideil-engine
# (`--check-export`, con-leche under the editor's rule), with a scratch HOME; the verdict line
# printed; the engine's status returned (0 accepted, 1 rejected; 9 no export).
recheck() { adopt "$1" || return 1; shift; recheck_here "$@"; }
# recheck_here NAME MODULE...: `recheck` in the directory S already set.
recheck_here() {
  local name="$1" W rc; shift
  W="$(umask 077 && /usr/bin/mktemp -d "$(/usr/bin/dirname "$S")/recheck.XXXXXX")" || return 9
  rl_marker "$W" || return 9
  lp="$(cd "$S/src/proofs" && /usr/bin/env -i HOME="$W" PATH=/usr/bin:/bin "$lake" env printenv LEAN_PATH)" || return 9
  checker_ok || { echo "sealed-build: the checker's copy is not the sealed one"; return 9; }
  searchpath_ok "$tc" "$S/src" "$lp" || { rl_bounded_remove "$(/usr/bin/dirname "$S")" "$W"; return 9; }
  (cd "$S/src/proofs" && /usr/bin/env -i HOME="$W" TMPDIR="$W/" PATH=/usr/bin:/bin LEAN_SYSROOT="$tc" \
    LEAN_PATH="$lp" "$S/bin/ideil-proofs-check" --names "$@") >"$W/names" 2>"$W/names.err" \
    || { /usr/bin/sed 's/^/   | /' "$W/names.err"; rl_bounded_remove "$(/usr/bin/dirname "$S")" "$W"; return 9; }
  # shellcheck disable=SC2046
  (cd "$S/src/proofs" && /usr/bin/env -i HOME="$W" TMPDIR="$W/" PATH=/usr/bin:/bin LEAN_SYSROOT="$tc" LEAN_PATH="$lp" \
    "$tc/bin/leanexport" "$@" -- $(/bin/cat "$W/names")) >"$W/export.ndjson" 2>"$W/export.err" \
    || { shown "$W/export.err" 20; rl_bounded_remove "$(/usr/bin/dirname "$S")" "$W"; return 9; }
  if /usr/bin/grep -q PANIC "$W/export.err"; then /usr/bin/head -n 5 "$W/export.err" | /usr/bin/sed 's/^/   | /'; rl_bounded_remove "$(/usr/bin/dirname "$S")" "$W"; return 9; fi
  # the engine finds con-leche in the toolchain that its own lean-toolchain names, on PATH
  /usr/bin/env -i HOME="$W" TMPDIR="$W/" PATH="$tc/bin:/usr/bin:/bin" IDEIL_CONFIG=off \
    "$S/src/.lake/build/bin/ideil-engine" --check-export "$W/export.ndjson" "$W/names" >"$W/verdict" 2>&1
  rc=$?
  echo "$name: $(/usr/bin/head -1 "$W/verdict")"
  rl_bounded_remove "$(/usr/bin/dirname "$S")" "$W"
  return $rc
}

# rules_selftest: the rules of this script on scratch files, without a build: the toolchain's
# pins (a changed, an extra and a missing file are each named), the response files (a quoted path
# with a blank is one input; a relative path, an unknown option and an unknown linker argument are
# faults, and so is a path with a `.` or `..` component), the place of the SDK that the GUI links
# against (only a folder directly in an SDK folder of the system), the SDK and the inputs of
# stand-in response files (the sealed environment holds no SDK variable of the caller; link_sdk, link_check: an SDK reached through `..`, an input that leaves
# the SDK, the sources or the toolchain through `..`, an input outside the three), an SDK's
# version and digest (sdk_id), the sealed root (a symbolic link and a root writable by others are refused), the result
# file (a symbolic link is refused), the shown logs (a line of built code that reads like this
# script's is prefixed), and that no caller reads control data from the output.
rules_selftest() {
  local T bad=0 out
  T="$(rl_private_dir "$(rl_user_tmp)" ideil-sealed-rules)" || return 1
  /bin/mkdir -p "$T/tc/bin" "$T/tc/lib" && echo a >"$T/tc/bin/lean" && echo b >"$T/tc/lib/x.olean"
  { echo "toolchain t:v1"; toolchain_files "$T/tc"; } >"$T/pins"
  toolchain_check "$T/tc" "$T/pins" t:v1 >/dev/null || { echo "rules selftest: the pinned toolchain failed"; bad=1; }
  echo c >>"$T/tc/lib/x.olean"
  out="$(toolchain_check "$T/tc" "$T/pins" t:v1)" && bad=1
  case "$out" in *"lib/x.olean: not the pinned digest"*) ;; *) echo "rules selftest: a changed toolchain file was not named"; bad=1 ;; esac
  echo b >"$T/tc/lib/x.olean"; echo d >"$T/tc/lib/y.olean"
  out="$(toolchain_check "$T/tc" "$T/pins" t:v1)" && bad=1
  case "$out" in *"lib/y.olean: not in the pins"*) ;; *) echo "rules selftest: an extra toolchain file was not named"; bad=1 ;; esac
  /bin/rm "$T/tc/lib/y.olean" "$T/tc/bin/lean"
  out="$(toolchain_check "$T/tc" "$T/pins" t:v1)" && bad=1
  case "$out" in *"bin/lean: pinned, missing"*) ;; *) echo "rules selftest: a missing toolchain file was not named"; bad=1 ;; esac
  toolchain_check "$T/tc" "$T/pins" t:v2 >/dev/null 2>&1 && { echo "rules selftest: another toolchain's pins passed"; bad=1; }
  printf '"%s"\n' "/a b/c.o" "-L" "/lib dir" "-lfoo" "-Wl,-dead_strip" >"$T/ok.rsp"
  sdk_place_ok /Library/Developer/CommandLineTools/SDKs/MacOSX26.5.sdk \
    && sdk_place_ok /Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk \
    || { echo "rules selftest: an SDK of the system's folders was refused"; bad=1; }
  for a in "$T/MacOSX.sdk" /Library/Developer/CommandLineTools/SDKs/a/MacOSX.sdk /Library/Developer/CommandLineTools/SDKs/lib \
      /Library/Developer/CommandLineTools/SDKs /x/SDKs/MacOSX.sdk /Library/Developer/CommandLineTools/SDKs/../SDKs/MacOSX.sdk \
      /Library/Developer/CommandLineTools/SDKs/./MacOSX.sdk /Library/Developer/CommandLineTools/SDKs/x/../MacOSX.sdk; do
    sdk_place_ok "$a" && { echo "rules selftest: the SDK place $a was accepted"; bad=1; }
  done
  # the environment of the sealed programs holds no variable of the caller: the lakefile's override
  # of the link SDK, SDKROOT and DEVELOPER_DIR are not in it
  out="$(S="$T/se"; /bin/mkdir -p "$S/home" "$S/tmp"; export IDEIL_MACOS_SDK="$T/x.sdk" SDKROOT="$T/y.sdk" DEVELOPER_DIR="$T/dev"; sealed_env /usr/bin/env)"
  case "$out" in *IDEIL_MACOS_SDK*|*SDKROOT*|*DEVELOPER_DIR*|*x.sdk*) echo "rules selftest: a variable of the caller is in the sealed environment"; bad=1 ;; esac
  case "$out" in *"HOME=$T/se/home"*) ;; *) echo "rules selftest: the sealed environment was not read"; bad=1 ;; esac
  # the SDK and the inputs of stand-in response files, with a scratch folder as the system's SDK
  # folder: an honest link passes; an SDK or an input reached through `..` or `.`, and an input
  # outside the SDK, the sources and the toolchain, are refused
  ( S="$T/ls"; tc="$T/ls/tc"; sdk_folders="$T/ls/sdks"; lbad=0
    /bin/mkdir -p "$S/src/.lake/build/bin" "$S/src/.lake/build/lib" "$S/src/cadview/.lake/build/bin" "$S/src/${audit_program%/*}" "$S/logs" "$tc/lib" "$T/ls/sdks/MacOSX26.5.sdk/usr/lib" \
      "$T/ls/sdks/MacOSX27.0.sdk/usr/lib" "$T/ls/evil" "$T/ls/other/MacOSX26.5.sdk"
    printf '{"Version": "26.5"}\n' >"$T/ls/sdks/MacOSX26.5.sdk/SDKSettings.json"
    printf '{"Version": "27.0"}\n' >"$T/ls/sdks/MacOSX27.0.sdk/SDKSettings.json"
    printf '{"Version": "26.5"}\n' >"$T/ls/other/MacOSX26.5.sdk/SDKSettings.json"
    sdk="$T/ls/sdks/MacOSX26.5.sdk"
    # rsps GUI-ARGS...: the product response files, the GUI's with GUI-ARGS, the others with one object
    rsps() {
      local r
      for r in "${product_rsps[@]}"; do printf '"%s"\n' "$S/src/x.o" "-L$tc/lib" >"$S/src/$r"; done
      printf '"%s"\n' "$S/src/x.o" "$@" >"$S/src/${product_rsps[0]}"
    }
    [ "$(sdk_id "$sdk")" = "26.5 $(sha "$sdk/SDKSettings.json")" ] || { echo "rules selftest: an SDK's version and digest: $(sdk_id "$sdk")"; lbad=1; }
    printf '{"Version": "26.5; x"}\n' >"$T/ls/evil/SDKSettings.json"
    [ "$(sdk_id "$T/ls/evil")" = "? $(sha "$T/ls/evil/SDKSettings.json")" ] || { echo "rules selftest: a Version that is no version number was printed"; lbad=1; }
    sdk_id "$T/ls/none" >/dev/null 2>&1 && { echo "rules selftest: an SDK without SDKSettings.json has a version"; lbad=1; }
    rsps "-F$sdk/System/Library/Frameworks" "-L$sdk/usr/lib" "-framework" "Cocoa" "-lobjc"
    [ "$(link_sdk 2>/dev/null)" = "$sdk" ] || { echo "rules selftest: the SDK of an honest link was not found"; lbad=1; }
    link_check >/dev/null 2>&1 || { echo "rules selftest: an honest link was refused: $(link_check 2>&1 | /usr/bin/head -2)"; lbad=1; }
    rsps "-F$sdk/../MacOSX27.0.sdk/System/Library/Frameworks" "-L$sdk/usr/lib"
    link_sdk >/dev/null 2>&1 && { echo "rules selftest: an SDK reached through .. was taken"; lbad=1; }
    link_check >/dev/null 2>&1 && { echo "rules selftest: a link whose SDK is reached through .. passed"; lbad=1; }
    rsps "-F$T/ls/other/MacOSX26.5.sdk/System/Library/Frameworks"
    link_sdk >/dev/null 2>&1 && { echo "rules selftest: an SDK outside the system's folders was taken"; lbad=1; }
    rsps "-L$sdk/usr/lib"
    link_sdk >/dev/null 2>&1 && { echo "rules selftest: a link without an SDK's frameworks named an SDK"; lbad=1; }
    for a in "-L$sdk/../MacOSX27.0.sdk/usr/lib" "-L$sdk/../../evil" "-L$sdk/./usr/lib" "$S/src/../../evil/x.o" "-L$tc/../../evil" \
        "-L$T/ls/evil" "$T/ls/evil/x.o" "-L$sdk/usr/lib/.."; do
      rsps "-F$sdk/System/Library/Frameworks" "$a"
      link_check >/dev/null 2>&1 && { echo "rules selftest: a link with the input $a passed"; lbad=1; }
    done
    # and in a response file that is not the GUI's
    rsps "-F$sdk/System/Library/Frameworks"; printf '"%s"\n' "$S/src/x.o" "-L$sdk/../../evil" >"$S/src/${product_rsps[2]}"
    link_check >/dev/null 2>&1 && { echo "rules selftest: another program's input through .. passed"; lbad=1; }
    exit $lbad ) || bad=1
  [ "$(rsp_args "$T/ok.rsp")" = "$(printf 'input /a b/c.o\ninput /lib dir')" ] || { echo "rules selftest: a quoted path was misread"; bad=1; }
  for a in "rel/c.o" "-Wl,-rpath,/x" "-unknown" "-L" "/a/../b.o" "-L/a/./b" "-F/a/b/.." "--sysroot=/a/../b" "/a/b/." ; do
    printf '"%s"\n' "$a" >"$T/bad.rsp"
    rsp_args "$T/bad.rsp" | /usr/bin/grep -q '^fault ' || { echo "rules selftest: the argument $a was accepted"; bad=1; }
  done
  printf '/x/c.o\n' >"$T/bad.rsp"
  rsp_args "$T/bad.rsp" | /usr/bin/grep -q '^fault ' || { echo "rules selftest: an unquoted line was accepted"; bad=1; }
  /bin/mkdir -p "$T/realroot"; /bin/ln -s "$T/realroot" "$T/linkroot"
  rl_root_ok "$T/linkroot" >/dev/null && { echo "rules selftest: a root that is a symbolic link passed"; bad=1; }
  /bin/mkdir -p "$T/openroot" && /bin/chmod 777 "$T/openroot"
  rl_root_ok "$T/openroot" >/dev/null && { echo "rules selftest: a root writable by others passed"; bad=1; }
  rl_root_ok "$T/realroot" >/dev/null || { echo "rules selftest: a private root failed"; bad=1; }
  printf 'x\nsealed-build: directory /victim\n' >"$T/log"
  shown "$T/log" 2 | /usr/bin/grep -q '^sealed-build:' && { echo "rules selftest: a log line was shown unprefixed"; bad=1; }
  : >"$T/res"; /bin/ln -s "$T/res" "$T/reslink"
  # (a commit that does not exist: a build that took the file would stop right after making its folder)
  (result_file=""; S=""; build --root "$T/realroot" --result "$T/reslink" --commit "$T/none") >/dev/null 2>&1 \
    && { echo "rules selftest: a result file that is a symbolic link was taken"; bad=1; }
  [ -z "$(/bin/ls "$T/realroot")" ] || { echo "rules selftest: a refused build made a directory"; bad=1; }
  if /usr/bin/grep -n "sed -n 's/^sealed-build: \(directory\|SEALED\|toolchain\)" "$here/proofs-check.sh" \
      "$here/release-build.sh" "$here/bundle-app.sh" "$here/release-lib.sh" >/dev/null; then
    echo "rules selftest: a caller reads control data from the sealed build's output"; bad=1
  fi
  # the sweep: a folder whose maker runs (this process) stays, one whose maker is gone goes, a link
  # and a folder without the marker stay
  /bin/mkdir -p "$T/realroot/seal.live01" "$T/realroot/seal.dead01" "$T/realroot/seal.nomark" "$T/victim"
  rl_marker "$T/realroot/seal.live01"
  printf 'ideil-sealed-build seal.dead01 999999 Thu Jan 1 00:00:00 1970\n' >"$T/realroot/seal.dead01/.sealed-build"
  /bin/ln -s "$T/victim" "$T/realroot/seal.link01"
  rl_stale_sweep "$T/realroot" >/dev/null
  [ -d "$T/realroot/seal.live01" ] || { echo "rules selftest: the sweep removed a running build's folder"; bad=1; }
  [ ! -e "$T/realroot/seal.dead01" ] || { echo "rules selftest: the sweep kept a stopped build's folder"; bad=1; }
  [ -d "$T/realroot/seal.nomark" ] && [ -d "$T/victim" ] || { echo "rules selftest: the sweep removed a folder it may not"; bad=1; }
  # verify: a seal from modified files passes only with --allow-modified
  /bin/mkdir -p "$T/fake/src"
  printf 'ideil-seal 1\ncommit c0\nexported worktree staged-modified\nresult PASS\n' >"$T/fake/SEAL"
  # Test the header policy independently of the mandatory product files.
  (
    # Accept only the two expected arguments in this stand-in for the product checks.
    verify_products() { [ "$#" = 2 ] && [ "$1" = "$T/fake" ] && [ "$2" = c0 ]; }
    if verify "$T/fake" --commit c0 --digest "$(sha "$T/fake/SEAL")" >/dev/null; then
      echo "rules selftest: a staged-modified seal passed verify"; exit 1
    fi
    verify "$T/fake" --commit c0 --digest "$(sha "$T/fake/SEAL")" --allow-modified >/dev/null ||
      { echo "rules selftest: --allow-modified refused a modified seal"; exit 1; }
    if verify "$T/fake" --commit c0 --digest 0 --allow-modified >/dev/null; then
      echo "rules selftest: a seal of another digest passed"; exit 1
    fi
  ) || bad=1
  if verify "$T/fake" --commit c0 --digest "$(sha "$T/fake/SEAL")" --allow-modified >"$T/missing" ||
      ! /usr/bin/grep -Fq "${cad_records[0]} is not in the seal manifest" "$T/missing"; then
    echo "rules selftest: missing CAD inputs were not rejected by name"; bad=1
  fi
  # the toolchain's roots on the search path: an honest path passes; a stand-in root in another
  # letter case before the toolchain, a folder named like a root and an entry outside are refused
  /bin/mkdir -p "$T/tcx/lib/lean/Init" "$T/tcx/lib/lean/Lean" "$T/src/a/lib/Ideil" "$T/src/b/Ideil"
  : >"$T/tcx/lib/lean/Std.olean"; : >"$T/tcx/lib/lean/Lake.olean"
  searchpath_ok "$T/tcx" "$T/src" "$T/src/a/lib:$T/tcx/lib/lean" >/dev/null || { echo "rules selftest: an honest search path was refused"; bad=1; }
  : >"$T/src/a/lib/init.olean"
  out="$(searchpath_ok "$T/tcx" "$T/src" "$T/src/a/lib:$T/tcx/lib/lean")" && bad=1
  case "$out" in *"init.olean: named like the toolchain's root Init"*) ;; *) echo "rules selftest: a stand-in init.olean on the search path was not refused"; bad=1 ;; esac
  /bin/rm "$T/src/a/lib/init.olean"; /bin/mkdir "$T/src/a/lib/LEAN"
  searchpath_ok "$T/tcx" "$T/src" "$T/src/a/lib" >/dev/null && { echo "rules selftest: a folder LEAN on the search path was not refused"; bad=1; }
  /bin/rmdir "$T/src/a/lib/LEAN"
  searchpath_ok "$T/tcx" "$T/src" "$T/tcx:$T/src/a/lib" >/dev/null && { echo "rules selftest: a search path entry outside the sources was not refused"; bad=1; }
  # a source named like a root of the toolchain at the top of a source root
  root_named_sources "$T/tcx" "$T/src/b" >/dev/null || { echo "rules selftest: an honest source root was refused"; bad=1; }
  : >"$T/src/b/std.lean"
  root_named_sources "$T/tcx" "$T/src/b" >/dev/null && { echo "rules selftest: a source std.lean was not refused"; bad=1; }
  /bin/rm "$T/src/b/std.lean"; /bin/mkdir "$T/src/b/Init"
  root_named_sources "$T/tcx" "$T/src/b" >/dev/null && { echo "rules selftest: a source folder Init was not refused"; bad=1; }
  # the build folders: made empty here; a .lake folder of the export or a package's compiled
  # artefact is refused
  (S="$T/sb"; /bin/mkdir -p "$S/src/.lake/packages/p/Src" "$S/src/proofs" "$S/plants"
   build_folders_fresh >/dev/null && [ -d "$S/src/proofs/.lake/build" ] && [ -d "$S/src/.lake/packages/p/.lake/build" ]) \
    || { echo "rules selftest: the build folders of an honest export were refused or not made"; bad=1; }
  (S="$T/sb2"; /bin/mkdir -p "$S/src/.lake/packages/p" "$S/src/proofs/.lake" "$S/plants"
   build_folders_fresh >/dev/null) && { echo "rules selftest: an exported proofs/.lake was not refused"; bad=1; }
  (S="$T/sb3"; /bin/mkdir -p "$S/src/.lake/packages/p/x" "$S/src/proofs" "$S/plants"; : >"$S/src/.lake/packages/p/x/A.olean"
   build_folders_fresh >/dev/null) && { echo "rules selftest: a package holding a compiled artefact was not refused"; bad=1; }
  # the build's own order: every rule above is called by `build` (and `resolve`), at its place
  /usr/bin/python3 -I -S - "$here/sealed-build.sh" <<'PY' || bad=1
import re, sys
t = open(sys.argv[1]).read()
def body(name):
    """The text of the shell function name (its definition line to the next line `}`)."""
    m = re.search(r"^" + name + r"\(\) \{\n(.*?)^\}", t, re.S | re.M)
    return m.group(1) if m else ""
marks = {"build": ["toolchain_check \"$tc\"", "pins_checked || die", "build_folders_fresh || die",
                   'searchpath_ok "$tc" "$S/src" "$lp" "$lpr" || die "the search path before the build"',
                   "run checker proofs", "resolve || die", "check --scan", "run build proofs",
                   'searchpath_ok "$tc" "$S/src" "$lp" "$lpr" || die "the search path after the build"',
                   "link_check || die", "check --out"],
         "resolve": ['root_named_sources "$tc" "${sroots[@]}" || return 1']}
for f, ms in marks.items():
    b = body(f)
    at = [b.find(m) for m in ms]
    if -1 in at or at != sorted(at):
        print(f"rules selftest: {f} does not call its rules in their order: "
              + ", ".join(f"{m[:40]}@{a}" for m, a in zip(ms, at)))
        sys.exit(1)
PY
  # what is shown of the checker's log: every fault, wherever it stands, and the last lines
  { echo 'FAIL one'; echo a; echo ' FAIL not a fault line'; echo 'FAIL two'; echo b; echo c; echo 'proofs scan: end'; } >"$T/judged.log"
  [ "$(judged "$T/judged.log" 2 | /usr/bin/tr '\n' '/')" = "   | FAIL one/   | FAIL two/   | c/   | proofs scan: end/" ] \
    || { echo "rules selftest: a fault of the checker is not shown"; bad=1; }
  # the scan alone, on a stand-in of the build: its directory is removed after a pass and after a fault, a
  # build that names no result fails it, and no caller can ask it for a result file
  /bin/mkdir -p "$T/scanroot"
  scan_case() ( # scan_case RESULT STATUS: scan_alone with a build that reports RESULT and ends with STATUS
    build() { S="$T/scanroot/seal.abcdef"; /bin/mkdir -p "$S"; rl_marker "$S"; result_file="$2"; report "$want"; return "$st"; }
    want="$1" st="$2"; scan_alone
  )
  T="$(cd "$T" && pwd -P)"
  [ "$(scan_case PASS 0 | /usr/bin/tail -1)" = "sealed-build: scan PASS" ] && [ ! -e "$T/scanroot/seal.abcdef" ] \
    || { echo "rules selftest: the scan alone did not pass or left its directory"; bad=1; }
  for a in "FAIL 1" "PASS 1" "FAIL 0"; do
    # shellcheck disable=SC2086
    out="$(scan_case $a)" && { echo "rules selftest: the scan alone passed on: $a"; bad=1; }
    [ "$(echo "$out" | /usr/bin/tail -1)" = "sealed-build: scan FAIL" ] && [ ! -e "$T/scanroot/seal.abcdef" ] \
      || { echo "rules selftest: the scan alone, $a: $out"; bad=1; }
  done
  (scan_alone --result "$T/r") >/dev/null 2>&1 && { echo "rules selftest: the scan alone took a result file"; bad=1; }
  # the tree digest covers every exported file, one under a folder named .lake included
  (S="$T/td"; /bin/mkdir -p "$S/src/x/.lake" "$S/plants"; echo a >"$S/src/x/.lake/f"; d1="$(tree_digest)"
   echo b >"$S/src/x/.lake/f"; [ "$(tree_digest)" != "$d1" ]) || { echo "rules selftest: the tree digest left a file out"; bad=1; }
  /bin/chmod 700 "$T/openroot"; /bin/rm -rf "$T"
  if [ $bad = 0 ]; then echo "sealed-build rules selftest: PASS"; return 0; fi
  echo "sealed-build rules selftest: FAIL"; return 1
}

# main ARGS...: see the header. The script is one function called on its last line
# together with `exit`, so bash has read all of it, the exit included, before any step runs: an
# edit of the file while it runs changes nothing.
main() {
  case "${1:-}" in
    build) shift; build "$@" ;;
    scan) shift; scan_alone "$@" ;;
    selftest) shift; [ $# = 1 ] || usage; selftest "$1" ;;
    recheck) shift; [ $# -ge 3 ] || usage; recheck "$@" ;;
    verify) shift; verify "$@" ;;
    figure-audit) shift; [ $# -ge 5 ] || usage; figure_audit "$@" ;;
    packages) shift; [ $# = 3 ] || usage; materialize "$1" "$2" "$3" ;;
    toolchain-pins) shift; [ $# = 1 ] || usage; toolchain_pins "$1" ;;
    rules-selftest) rules_selftest ;;
    *) usage ;;
  esac
}

main "$@"; exit $?  # one line: bash has read the exit before main runs
