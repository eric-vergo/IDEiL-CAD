#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# Prepares the compiled files of the manual's figures for PILean's audit (`pilean-audit`; the
# document TRUST.md of PILean, "Establish a label yourself"), for the manual's build and for a reader who
# establishes the labels of the figures of proved statements from a new clone.
#
#   bash scripts/figure-audit.sh folders OUT [--nul]
#       copies the compiled files that the audit reads into OUT (a new folder) and prints the
#       copies' folders, one a line (each is a `--lib` of the audit). With --nul each folder ends
#       with a zero byte and not with a newline, so a program that reads them also gets a path that
#       holds a newline whole; scripts/docs-build.sh reads that form
#   bash scripts/figure-audit.sh prepare OUT [--site] [--pilean DIR]
#       the reader's preparation: builds the figures' module (`lake build Manual.Figures.Proofs` in
#       manual/, with the toolchain's own Lake, under a scratch home), copies the compiled files into
#       OUT as `folders` does, and prints the command that starts the audit. With --site it builds the
#       whole manual first (scripts/docs-build.sh) and the command also names the site's manifest of
#       figures, so the audit compares every figure of the site. --pilean DIR is the reader's own
#       PILean checkout, whose built program the printed command names (else a placeholder).
#   bash scripts/figure-audit.sh --selftest
#       the copy rules on planted folders (no build, no audit)
#
# A relative OUT starts in the calling folder. The script never starts the audit. PILean's rule is that a reader starts the program that the
# reader built, from a clean shell, and not through a script of the project: `prepare` prints the
# command line for that. It builds the project, which runs the project's code as the caller (PILean:
# do that in a sandbox that cannot read private files), and it copies files.
#
# What the audit cannot take from the build folders as they are, and what the copies do about it:
# - a package that Lake builds in a folder of its checkout (the Verso adapter, `verso/manual` of
#   PILean's repository): `--project` does not find its build folder, so each folder is given with
#   `--lib`;
# - a plain file in .lake/packages (a .DS_Store) makes `--project` refuse: the copies hold compiled
#   files only;
# - a compiled file of another Lean (left by a build before a toolchain change) makes the audit
#   refuse: only files whose header is that of this toolchain's Init.olean are copied, and the
#   number left out is printed;
# - one module in two build folders (the programs' roots are all named `Main`) makes the audit
#   refuse: the first copy stays when the files are the same bytes; when they differ, neither is
#   copied and the module is printed as left out, so an audit that needs it stops with a refusal;
# - the project's own copies of PILean and of LeAnTeX are not copied: the audit uses those that it was
#   built from.
# None of this makes the audit accept more: a file that is not copied can only make it refuse.
# The copies are APFS clones (`cp -c`), never hard links, which the audit refuses.
#
# Exit status: 0 when the copies were made (and, for `prepare`, the build passed), 1 when a step
# failed, 2 on a usage error.
# Shell, not Lean: it runs Lake and copies files of the build folders before any program of this
# checkout is trusted, and a reader must be able to read it in one sitting.
set -eu
unset CDPATH
root="$(cd -P "$(dirname "$0")/.." && printf '%s/' "$PWD")"
root="${root%/}"

# the build folders that hold what the manual's figures import, relative to the checkout: IDEiL's
# own library, the proofs package, the manual, the Verso adapter (a package built in a folder of
# its checkout), the packages of this repository that the root requires by path (the CAD view
# library and the sketcher, each built in its own folder), and the manual's other packages, the
# kernel leancad among them; PILean's own and LeAnTeX's, which the audit reads from its own build,
# are left out (.lake/packages/pilean, .lake/packages/leantex). The self-test checks that every
# package of manual/lake-manifest.json but those two has its folder here.
SOURCES=".lake/build/lib/lean proofs/.lake/build/lib/lean manual/.lake/build/lib/lean
manual/.lake/packages/pilean-verso-manual/verso/manual/.lake/build/lib/lean
manual/.lake/packages/verso/.lake/build/lib/lean manual/.lake/packages/subverso/.lake/build/lib/lean
manual/.lake/packages/MD4Lean/.lake/build/lib/lean manual/.lake/packages/illuminate/.lake/build/lib/lean
manual/.lake/packages/plausible/.lake/build/lib/lean
manual/.lake/packages/Cli/.lake/build/lib/lean
cadview/.lake/build/lib/lean sketch/.lake/build/lib/lean
manual/.lake/packages/leancad/.lake/build/lib/lean"

# header FILE: the first 80 bytes of FILE in hexadecimal (a compiled file starts with its Lean's
# version and build)
header() { head -c 80 "$1" | xxd -p | tr -d '\n'; }

# copy_folders BASE OUT REF [args]: copies the compiled files of each folder of SOURCES under BASE into
# OUT/f<i>/lib/lean by the rules of the header (REF is the header a file must have), prints each
# folder that received a file, and writes OUT/left-out.txt (modules in two folders with different
# files) and OUT/other-lean.txt (the number of files of another Lean); it fails (status 1) when a
# folder cannot be listed in full or a copy fails. With args, print shell-quoted --lib arguments; with
# nul, end each folder with a zero byte.
copy_folders() {
  # copy_batch DIR FILE...: clone one group of files into DIR, or copy when cloning fails.
  copy_batch() {
    local target="$1"; shift
    if [ "$#" -gt 0 ]; then cp -c "$@" "$target" 2>/dev/null || cp "$@" "$target"; fi
  }
  local base="$1" out="$2" ref="$3" i=0 src dst f b prev p mark other=0 dir index rc format="${4:-}"
  mkdir -p "$out/seen" && : >"$out/left-out.txt" || return 1
  for src in $SOURCES; do
    [ -d "$base/$src" ] || continue
    i=$((i+1)); dst="$out/f$i/lib/lean"; mkdir -p "$dst" || return 1
    # A failed find must fail the copy. The lists are files because a sandbox can refuse /dev/fd.
    if ! (cd "$base/$src" && find . -name '*.olean' -print0) >"$out/seen/.list"; then
      echo "figure-audit: cannot list the compiled files of $base/$src" >&2
      return 1
    fi
    # The headers contain zero bytes that shell variables cannot hold. Read them in one pass
    # with the same isolated interpreter as manifest_folders. Sort by bytes for the report.
    if ! python3 -I -S - "$base/$src" "$ref" "$out/seen/.list" >"$out/seen/.keep" <<'PY'
import os, sys
ref = bytes.fromhex(sys.argv[2])
other = 0
with open(sys.argv[3], "rb") as listing:
    os.chdir(sys.argv[1])
    for name in sorted(listing.read().split(b"\0")[:-1]):
        try:
            with open(name, "rb") as f:
                header = f.read(80)
        except OSError:
            header = None
        if header == ref:
            sys.stdout.buffer.write(name + b"\0")
        else:
            other += 1
sys.stdout.buffer.write(str(other).encode() + b"\0")
PY
    then return 1; fi
    # Collect the paths of one destination folder in "$@". Bound the size of a cp command
    # even when many modules have long names. The last entry is the count, never a path.
    dir=""; set --
    while IFS= read -r -d '' f; do
      case "$f" in ./*) ;; ''|*[!0-9]*) return 1 ;; *) other=$((other+f)); break ;; esac
      b="${f%.olean}"; mark="$out/seen/$b.where"
      if [ -f "$mark" ]; then
        # Only a complete marker naming an earlier folder can select copies for removal.
        # An output path may contain newlines, so never store one in a line of a marker.
        IFS= read -r index <"$mark" || return 1
        printf '%s\n' "$index" | cmp -s - "$mark" || return 1
        case "$index" in -) continue ;; ''|0*|*[!0-9]*) return 1 ;; esac
        [ "$index" -lt "$i" ] || return 1
        prev="$out/f$index/lib/lean"
        rc=0
        cmp -s "$base/$src/$f" "$prev/$f" || rc=$?
        if [ "$rc" != 0 ]; then
          [ "$rc" = 1 ] || return 1
          rm -f "$prev/$b.olean" "$prev/$b.olean.server" "$prev/$b.olean.private" "$prev/$b.ir" || return 1
          printf '%s\n' "$b" >>"$out/left-out.txt" && printf '%s\n' "-" >"$mark" || return 1
        fi
        continue
      fi
      if [ "$dir" != "$dst/${f%/*}" ] || [ "$#" -ge 120 ]; then
        copy_batch "$dir" "$@" || return 1
        dir="$dst/${f%/*}"; set --
        mkdir -p "${mark%/*}" "$dir" || return 1
      fi
      printf '%s\n' "$i" >"$mark" || return 1
      for p in "$b.olean" "$b.olean.server" "$b.olean.private" "$b.ir"; do
        if [ -f "$base/$src/$p" ]; then set -- "$@" "$base/$src/$p"; fi
      done
    done <"$out/seen/.keep"
    copy_batch "$dir" "$@" || return 1
    if [ -n "$(find "$dst" -name '*.olean' -print -quit)" ]; then
      case "$format" in
        args) printf ' --lib %q' "$dst" ;;
        nul) printf '%s\0' "$dst" ;;
        *) printf '%s\n' "$dst" ;;
      esac
    fi
  done
  rm -rf "$out/seen" || return 1
  printf '%s\n' "$other" >"$out/other-lean.txt"
}

# manifest_folders MANIFEST: the build folder of the manual and of each package of the manual's Lake
# manifest MANIFEST, relative to the checkout, one a line: a package by path is built in its own
# folder (its `dir`, relative to manual/), a git package in manual/.lake/packages/<name> (and its
# `subDir`); PILean and LeAnTeX, which the audit reads from its own build, are left out
manifest_folders() {
  python3 -I -S - "$1" <<'PY'
import json, os, sys
print("manual/.lake/build/lib/lean")
for p in json.load(open(sys.argv[1], encoding="utf-8"))["packages"]:
    name = p["name"].strip(chr(171) + chr(187))
    if name in ("pilean", "leantex"):
        continue
    if p["type"] == "path":
        d = os.path.normpath(os.path.join("manual", p["dir"]))
    else:
        d = "/".join(x for x in ("manual/.lake/packages", name, p.get("subDir")) if x)
    print("/".join(x for x in (d if d != "." else "", ".lake/build/lib/lean") if x))
PY
}

# new_out OUT: make a fresh leaf and set out to its physical path. The slash keeps a trailing
# newline of the name inside the command substitution.
new_out() {
  local path="$1"
  [ -n "$path" ] || { echo "figure-audit: name the folder for the copies" >&2; return 2; }
  case "$path" in /*) ;; *) path="./$path" ;; esac
  while [ "$path" != / ] && [ "${path%/}" != "$path" ]; do path="${path%/}"; done
  [ ! -e "$path" ] || { echo "figure-audit: $1 exists: name a new folder" >&2; return 2; }
  mkdir -p "${path%/*}/" && mkdir "$path" || return 2
  out="$(cd -P "$path" && printf '%s/' "$PWD")" || return 2
  out="${out%/}"
}

# toolchain_header: the header of this checkout's toolchain's Init.olean, printed
toolchain_header() {
  # shellcheck disable=SC1091
  source "$root/scripts/env.sh" || return 1
  (set -o pipefail; header "$IDEIL_SUITE_TOOLCHAIN_DIR/lib/lean/Init.olean")
}

# selftest: the copy rules on planted build folders in a scratch folder
selftest() {
  local d ok=0 ref got
  d="$(mktemp -d "${TMPDIR:-/tmp}"/ideil-figure-audit-selftest.XXXXXX)"
  mkdir -p "$d/base/.lake/build/lib/lean/A" "$d/base/manual/.lake/build/lib/lean" "$d/base/proofs/.lake/build/lib/lean" "$d/out"
  ref="$(printf 'this-lean%071d' 0 | xxd -p | tr -d '\n')"
  printf 'this-lean%071d one' 0 >"$d/base/.lake/build/lib/lean/A/B.olean"
  printf 'this-lean%071d main of the root' 0 >"$d/base/.lake/build/lib/lean/Main.olean"
  printf 'this-lean%071d main of the manual' 0 >"$d/base/manual/.lake/build/lib/lean/Main.olean"
  printf 'that-lean%071d old' 0 >"$d/base/manual/.lake/build/lib/lean/Old.olean"
  printf 'this-lean%071d same' 0 >"$d/base/proofs/.lake/build/lib/lean/Same.olean"
  printf 'this-lean%071d same' 0 >"$d/base/manual/.lake/build/lib/lean/Same.olean"
  printf 'plain' >"$d/base/manual/.lake/build/lib/lean/.DS_Store"
  got="$(copy_folders "$d/base" "$d/out" "$ref")"
  # check NAME TEST: prints ok or FAIL for the case NAME by the shell test TEST
  check() { if eval "$2"; then echo "  ok   $1"; else echo "  FAIL $1"; ok=1; fi; }
  check "a compiled file of this Lean is copied" '[ -f "$d/out/f1/lib/lean/A/B.olean" ]'
  check "a module in two folders with different files is in neither copy, and is named" \
    '[ -z "$(find "$d/out" -name Main.olean)" ] && [ "$(cat "$d/out/left-out.txt")" = "./Main" ]'
  check "a module in two folders with the same bytes is copied once" \
    '[ "$(find "$d/out" -name Same.olean | wc -l | tr -d " ")" = 1 ]'
  check "a compiled file of another Lean is not copied, and is counted" \
    '[ -z "$(find "$d/out" -name Old.olean)" ] && [ "$(cat "$d/out/other-lean.txt")" = 1 ]'
  check "a plain file is not copied" '[ -z "$(find "$d/out" -name .DS_Store)" ]'
  check "each folder that received a file is printed" '[ "$(printf "%s\n" "$got" | wc -l | tr -d " ")" = 2 ]'
  check "no copy is a second name of a build file" \
    '[ "$(stat -f %l "$d/base/.lake/build/lib/lean/A/B.olean")" = 1 ]'
  # Use the public folders command in a disposable checkout. A truncated output path names a
  # sibling that also holds Main.olean. No part of that sibling may be removed or overwritten.
  local mini="$d/checkout" dest control printed rc
  mkdir -p "$mini/scripts" "$mini/lib/lean" "$mini/.lake/build/lib/lean" "$mini/proofs/.lake/build/lib/lean"
  cp "$root/scripts/figure-audit.sh" "$mini/scripts/"
  printf '%s\n' 'IDEIL_SUITE_TOOLCHAIN_DIR="$root"' >"$mini/scripts/env.sh"
  printf 'this-lean%071d' 0 >"$mini/lib/lean/Init.olean"
  printf 'this-lean%071d root' 0 >"$mini/.lake/build/lib/lean/Main.olean"
  printf 'this-lean%071d proofs' 0 >"$mini/proofs/.lake/build/lib/lean/Main.olean"
  printf 'kept' >"$d/reference"
  for dest in 'control'$'\n''suffix' 'control'$'\n''parent/with spaces' 'control'$'\n'; do
    control="$mini/control"
    mkdir -p "$control"
    cp "$d/reference" "$control/Main.olean"
    cp "$d/reference" "$control/Main.ir"
    rc=0
    printed="$(cd "$mini" && "$BASH" scripts/figure-audit.sh folders "$dest")" || rc=$?
    check "a newline in the path leaves the sibling and its contents alone" \
      'cmp -s "$d/reference" "$control/Main.olean" && cmp -s "$d/reference" "$control/Main.ir" &&
       [ ! -e "$control/f1" ] && [ ! -e "$control/left-out.txt" ]'
    check "a conflict leaves neither copy and gives both reports in the requested folder" \
      '[ "$rc" = 0 ] && [ "$printed" = "$(cd "$mini" && pwd -P)/$dest/f1/lib/lean" ] &&
       [ ! -e "$mini/$dest/f1/lib/lean/Main.olean" ] && [ ! -e "$mini/$dest/f2/lib/lean/Main.olean" ] &&
       [ "$(cat "$mini/$dest/left-out.txt")" = "./Main" ] && [ "$(cat "$mini/$dest/other-lean.txt")" = 0 ]'
  done
  # Relative paths start at the caller. A trailing slash must not let a second run reuse a folder.
  local relative=$'a tab\tand a space/'
  (cd "$d" && "$BASH" "$mini/scripts/figure-audit.sh" folders "$relative") >/dev/null
  rc=0
  (cd "$d" && "$BASH" "$mini/scripts/figure-audit.sh" folders "$relative") >/dev/null 2>&1 || rc=$?
  check "a relative path is made once in the calling folder" \
    '[ "$rc" = 2 ] && [ -f "$d/$relative/left-out.txt" ] && [ ! -d "$mini/$relative" ]'
  # The printed command of prepare must keep the path intact as one argument for each library.
  local argdir="$d/with spaces"$'\n''and a line' quoted
  quoted="$(copy_folders "$mini" "$argdir" "$ref" args)" || return 1
  check "the audit command quotes the whole library path" \
    '[ "$quoted" = "$(printf " --lib %q" "$argdir/f1/lib/lean")" ]'
  # A marker that is incomplete, has extra data, or names no earlier folder stops the copy.
  local invalid
  for invalid in '1' $'-\nextra\n' $'1\n' $'../other\n'; do
    mkdir -p "$d/invalid/seen"
    printf '%s' "$invalid" >"$d/invalid/seen/Main.where"
    rc=0
    (copy_folders "$mini" "$d/invalid" "$ref") >/dev/null 2>&1 || rc=$?
    check "an invalid marker fails the copy" '[ "$rc" = 1 ]'
  done
  rc=0
  (
    # cp: both the clone and its ordinary copy fail in this subshell.
    cp() { return 1; }
    copy_folders "$mini" "$d/copy-failed" "$ref"
  ) >/dev/null 2>&1 || rc=$?
  check "a failed copy is an error" '[ "$rc" = 1 ] && [ ! -e "$d/copy-failed/other-lean.txt" ]'
  # a folder that cannot be listed in full (a folder in it that cannot be read) fails the copy,
  # instead of copying the part that the list holds
  mkdir -p "$d/bad/.lake/build/lib/lean/Hidden" "$d/out-bad"
  printf 'this-lean%071d one' 0 >"$d/bad/.lake/build/lib/lean/A.olean"
  chmod 000 "$d/bad/.lake/build/lib/lean/Hidden"
  local bad_status=0
  (copy_folders "$d/bad" "$d/out-bad" "$ref" >/dev/null 2>&1) || bad_status=$?
  chmod 700 "$d/bad/.lake/build/lib/lean/Hidden"
  check "a folder that cannot be listed in full fails the copy" '[ "$bad_status" != 0 ]'
  # the same copies in a sandbox that refuses every read of /dev/fd, where a process substitution
  # reads nothing; not run when this run cannot start a sandbox (it is in one, or has no sandbox-exec)
  local fdless='(version 1)(allow default)(deny file-read* (regex #"^/dev/fd/"))' got_fdless
  if [ -x /usr/bin/sandbox-exec ] && /usr/bin/sandbox-exec -p '(version 1)(allow default)' /usr/bin/true 2>/dev/null; then
    mkdir -p "$d/out-fdless"
    got_fdless="$(/usr/bin/sandbox-exec -p "$fdless" /bin/bash -c \
      "$(declare -f header copy_folders); $(declare -p SOURCES); copy_folders \"\$@\"" _ "$d/base" "$d/out-fdless" "$ref")"
    check "in a sandbox without /dev/fd the same files are copied, and the same folders printed" \
      '[ "$(cd "$d/out" && find . -name "*.olean" | sort)" = "$(cd "$d/out-fdless" && find . -name "*.olean" | sort)" ] && [ "$(printf "%s\n" "$got_fdless" | sed "s|/out-fdless/|/out/|")" = "$got" ]'
  else
    echo "  --   the copies in a sandbox without /dev/fd: not run (this run is in a sandbox, or has no sandbox-exec)"
  fi
  # More than one cp command in one folder. A collision in another source must remove all
  # companions of the module. A third occurrence must not bring it back.
  local many="$d/many/.lake/build/lib/lean/With spaces" k
  mkdir -p "$many" "$d/many/proofs/.lake/build/lib/lean/With spaces" \
    "$d/many/manual/.lake/build/lib/lean/With spaces"
  for ((k=0; k<320; k++)); do
    printf 'this-lean%071d %s' 0 "$k" >"$many/Part $k.olean"
    printf 'server %s' "$k" >"$many/Part $k.olean.server"
    printf 'private %s' "$k" >"$many/Part $k.olean.private"
    printf 'ir %s' "$k" >"$many/Part $k.ir"
  done
  printf 'this-lean%071d different' 0 >"$d/many/proofs/.lake/build/lib/lean/With spaces/Part 30.olean"
  printf 'this-lean%071d 30' 0 >"$d/many/manual/.lake/build/lib/lean/With spaces/Part 30.olean"
  printf 'short' >"$many/Old.olean"
  local copies="$d/out-many/f1/lib/lean"
  got="$(copy_folders "$d/many" "$d/out-many" "$ref")" || return 1
  check "large folder, with companions, a short header and a module in three sources" \
    '[ "$got" = "$copies" ] && [ "$(cat "$d/out-many/left-out.txt")" = "./With spaces/Part 30" ] &&
     [ "$(cat "$d/out-many/other-lean.txt")" = 1 ] &&
     [ "$(find "$copies" -type f | wc -l)" -eq $((319*4)) ] &&
     [ -z "$(find "$d/out-many" -name "Part 30.*")" ] &&
     cmp -s "$many/Part 319.olean.private" "$copies/With spaces/Part 319.olean.private"'
  # The same folders, each ended by a zero byte, under a path that holds two newlines.
  local nulout="$d/out
nul
line" want_nul="$d/want.nul"
  mkdir -p "$nulout"
  copy_folders "$d/base" "$nulout" "$ref" nul >"$d/got.nul" || return 1
  for k in 1 2 3; do
    if [ -n "$(find "$nulout/f$k" -name '*.olean' 2>/dev/null)" ]; then printf '%s\0' "$nulout/f$k/lib/lean"; fi
  done >"$want_nul"
  check "with --nul each folder is whole, a path with newlines too" '[ -s "$want_nul" ] && cmp -s "$want_nul" "$d/got.nul"'
  rm -rf "$d"
  # the list against the manual's packages: a package whose folder is missing from SOURCES makes
  # the audit refuse every figure whose module reaches it ("unknown module prefix")
  local missing="" folders f
  if folders="$(manifest_folders "$root/manual/lake-manifest.json")" && [ -n "$folders" ]; then
    for f in $folders; do
      case " $(echo $SOURCES) " in *" $f "*) ;; *) missing="$missing $f" ;; esac
    done
  else
    missing=" (manual/lake-manifest.json could not be read)"
  fi
  check "every package of the manual's manifest but PILean and LeAnTeX has its folder in SOURCES" \
    '[ -z "$missing" ] || { echo "  missing:$missing"; false; }'
  [ "$ok" = 0 ] && echo "figure-audit selftest: PASS" || echo "figure-audit selftest: FAIL"
  return "$ok"
}

mode="${1:-}"
case "$mode" in
  --selftest) selftest; exit $? ;;
  folders)
    [ $# = 2 ] || { [ $# = 3 ] && [ "$3" = --nul ]; } || { echo "usage: figure-audit.sh folders OUT [--nul]" >&2; exit 2; }
    new_out "$2" || exit 2
    ref="$(toolchain_header)" || exit 1
    copy_folders "$root" "$out" "$ref" "${3:+nul}"
    ;;
  prepare)
    shift; outarg=""; site=0; pilean=""
    while [ $# -gt 0 ]; do
      case "$1" in
        --site) site=1 ;;
        --pilean) pilean="${2:-}"; shift ;;
        -*) echo "usage: figure-audit.sh prepare OUT [--site] [--pilean DIR]" >&2; exit 2 ;;
        *) [ -z "$outarg" ] || { echo "usage: figure-audit.sh prepare OUT [--site] [--pilean DIR]" >&2; exit 2; }; outarg="$1" ;;
      esac
      shift
    done
    new_out "$outarg" || exit 2
    cd "$root"
    ref="$(toolchain_header)" || exit 1
    # the build runs under a scratch home, with the toolchain's own Lake (never elan's proxy there)
    # shellcheck disable=SC1091
    source scripts/home-isolate.sh >/dev/null
    if [ "$site" = 1 ]; then
      echo "== the whole manual (scripts/docs-build.sh; its own audit is the build's check, not yours)" >&2
      bash scripts/docs-build.sh >&2 || { echo "figure-audit: the manual's build failed" >&2; exit 1; }
    else
      echo "== lake build Manual.Figures.Proofs (manual/)" >&2
      (cd manual && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build Manual.Figures.Proofs) >"$out/build.log" 2>&1 ||
        { grep -v '^✔' "$out/build.log" | tail -30 >&2; echo "figure-audit: the build failed ($out/build.log)" >&2; exit 1; }
    fi
    args="$(copy_folders "$root" "$out" "$ref" args)" || exit 1
    if [ "$site" = 1 ]; then
      man=manual/_out/html-multi/-verso-data/pilean-figures/manifest.json
      [ -s "$man" ] || { echo "figure-audit: no manifest of figures ($man)" >&2; exit 1; }
      cp -c -R "$(dirname "$man")" "$out/figures" 2>/dev/null || cp -R "$(dirname "$man")" "$out/figures"
      for m in $(python3 -I -c 'import json,sys; print("\n".join(sorted({e["module"] for e in json.load(open(sys.argv[1]))["files"]})))' "$out/figures/manifest.json"); do
        case "$m" in *[!A-Za-z0-9_.]*) echo "figure-audit: a module name of the manifest is not a plain name" >&2; exit 1 ;; esac
        args="$args --module $m"
      done
      printf -v args '%s --manifest %q' "$args" "$out/figures/manifest.json"
    else
      args="$args --module Manual.Figures.Proofs"
    fi
    echo "left out, in two folders with different files: $(tr '\n' ' ' <"$out/left-out.txt")" >&2
    echo "left out, compiled by another Lean: $(cat "$out/other-lean.txt") files" >&2
    echo "Start the audit yourself, from a clean shell, with the pilean-audit that you built:" >&2
    printf 'env -i HOME="$HOME" PATH=/usr/bin:/bin %q%s > %q; echo "exit $?"; ' \
      "${pilean:-YOUR-PILEAN}/.lake/build/bin/pilean-audit" "$args" "$out/audit.txt"
    printf 'tail -1 %q\n' "$out/audit.txt"
    ;;
  *) echo "usage: figure-audit.sh folders OUT | prepare OUT [--site] [--pilean DIR] | --selftest" >&2; exit 2 ;;
esac
