#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# The package sketch-proofs/ (what the sketcher's exact checker proves over the real numbers,
# docs/design/sketcher.md): its package folder filled from what is on this machine, and its check.
# Nothing is fetched, and Mathlib is not built: all worktrees of this repository
# read one built copy of it, through links.
#
#   bash scripts/sketch-proofs.sh fill [--replace] [--wait SECS]
#   bash scripts/sketch-proofs.sh check
#   bash scripts/sketch-proofs.sh gate
#   bash scripts/sketch-proofs.sh record
#   bash scripts/sketch-proofs.sh selftest
#
# fill: for each git package of sketch-proofs/lake-manifest.json that has no folder in
#   sketch-proofs/.lake/packages, make it:
#     leancad         a clone (cp -c -R) of this checkout's .lake/packages/leancad, with its build;
#     leancad_proofs  a git clone of that same folder at the manifest's revision, its origin set to
#                     the manifest's URL (leancad's own repository, whose folder proofs/ is the
#                     package; it is built in place by the first gate);
#     any other       (Mathlib and what it needs) a symbolic link to the folder of that name in the
#                     store, <main checkout>-packages/KEY, where KEY comes from the names, the
#                     revisions and the URLs of these packages in the manifest.
#   When the store has no folder KEY, fill makes it first: clones (cp -c -R -p) of the packages of
#   leancad's proofs, <leancad>/proofs/.lake/packages (<leancad>: LEANCAD_DIR, default the folder
#   leancad beside this repository's main checkout), with their builds. That proofs package must
#   have been built there once. Then it takes the write permission of the whole folder away: a
#   command that would change it (lake clean, a Lake command after a move of the pin, rm -rf through
#   a link) stops with an error and changes nothing, neither there nor in leancad's own folder.
#   A clone of sketch-proofs/.lake (scripts/cad-worktree.sh add) copies the links and not Mathlib,
#   whose copies would fill the machine's table of open files. A folder KEY that no worktree links
#   to any more is deleted by hand: chmod -R u+w DIR, then rm -rf DIR.
#   Every source is first compared with the manifest: at another revision or with changed tracked
#   files, it is named with both revisions and nothing at all is made. The two trees are read under
#   their build locks (scripts/build-lock.sh run, waiting at most SECS, default 7200), so do not run
#   fill while you hold the lock of either. A folder or link that is as described is left as it is; when all
#   are, no lock is taken and nothing is written. One at another revision stops fill; with --replace
#   it is removed and made again, unless it has changed tracked files, and so is a copy that stands
#   where a link belongs. A link to another folder than the store's counts as a difference.
#   Removing a link leaves its folder alone. Last, fill runs check.
# check: each git package's folder is a checkout of its own at the manifest's revision and URL
#   without changed tracked files, and `lake build --no-build` says that Mathlib is built and
#   current. It fills and builds nothing.
#   A copy in the place of a link passes; it only takes more files.
# gate: check, then the package's library built, a warning in one of its own files being an error
#   (leancad's proofs have warnings of their own, which are shown and allowed), then the axiom check
#   (sketch-proofs/axioms.lean): every declaration rests on Lean's three standard axioms alone, every
#   statement of SketchProofs/Statements.lean has a theorem, and the statements and the definitions
#   they use are those recorded in sketch-proofs/statements.txt. When check fails, nothing is built.
#   Lake builds the package sketch/ in its own folder, so the gate can write in sketch/.lake/build
#   too. It takes no build lock: scripts/gate.sh runs it under its own; by hand, run it with no other
#   build of this checkout at work.
# record: check and the build as for gate, then sketch-proofs/statements.txt written anew. Run it
#   after a meant change of a statement and read the difference before it is committed.
# selftest: the cases of fill, check and gate on stand-in repositories and a stand-in `lake`; then
#   PASS or FAIL.
# Lake runs with git limited to local transports and without its download of built archives, so a
# package folder that is missing or at another revision ends in an error and not in a fetch.
# Exit status: 0 done; 1 a failed step, a difference or a refusal; 2 a usage error; 4 or 75 from a
# build lock (its holder is gone; the wait ran out).
# SHARED_PACKAGE names another package of this repository with Mathlib that these commands serve
# (default sketch-proofs): scripts/space.sh runs them for space/. Its axioms.lean is its check.
# Shell, not Lean: it drives git, cp and Lake before anything in the package is built.
set -u

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
root="$(dirname "$here")"
name="${SHARED_PACKAGE:-sketch-proofs}"
case "$name" in
  # the libraries whose files may have no warning, and those that axioms.lean reads beside the defaults
  sketch-proofs) libraries="SketchProofs"; whole="" ;;
  space) libraries="SpaceView|SpacePage|Holds|SetCases|Gallery|GalleryPage"; whole="leancad_proofs/Proofs GalleryPage" ;;
  *) echo "$name: there is no package $name" >&2; exit 2 ;;
esac
pkg="$root/$name"
folder="$pkg/.lake/packages"
own="$root/.lake/packages"
WAIT=7200
REPLACE=0

# die STATUS TEXT: print TEXT on stderr and exit with STATUS.
die() { echo "$name: $2" >&2; exit "$1"; }
# usage: print the commands of the header and exit 2.
usage() { sed -n '9,13s/^# \{0,1\}//p' "$0" >&2; exit 2; }

# main_checkout: print the main checkout of this repository.
main_checkout() {
  local gd
  gd="$(git -C "$root" rev-parse --path-format=absolute --git-common-dir)" || return 1
  dirname "$gd"
}

# store_dir: print the store's folder for the packages that the manifest pins (see the header).
store_dir() {
  printf '%s\n' "$MAIN-packages/$(printf '%s\n' "$PINS" | awk '$1 != "leancad" && $1 != "leancad_proofs"' |
    shasum -a 256 | cut -c1-12)"
}

# pins: print name, revision and URL of each git package of the manifest, separated by blanks;
# status 1 for a manifest with a name, revision or URL of another form.
pins() {
  python3 -I - "$pkg/lake-manifest.json" <<'PY'
import json, re, sys
for p in json.load(open(sys.argv[1], encoding="utf-8"))["packages"]:
    if p["type"] != "git":
        continue
    row = (p["name"], p["rev"], p["url"])
    if not all(re.fullmatch(rx, str(v)) for rx, v in
               zip((r"[A-Za-z0-9_][A-Za-z0-9_.-]*", r"[0-9a-f]{40}", r"https://[!-~]+"), row)):
        sys.exit(f"sketch-proofs: the manifest's package {row!r} is not a name, a revision and a URL")
    print(*row)
PY
}

# linked NAME: whether the package NAME is a link into the store and not a copy of its own.
linked() { case "$1" in leancad|leancad_proofs) return 1 ;; esac; }

# source_of NAME: print the folder that the package NAME is copied from or linked to.
source_of() {
  if linked "$1"; then printf '%s\n' "$STORE/$1"; else printf '%s\n' "$own/leancad"; fi
}

# strayed NAME: print why the folder of the package NAME is a link to another place than the store;
# nothing when it is the store's link or no link at all.
strayed() {
  [ ! -L "$folder/$1" ] || [ "$(readlink "$folder/$1")" = "$(source_of "$1")" ] ||
    echo "$folder/$1 is a link to $(readlink "$folder/$1"), not to $(source_of "$1")"
}

# fault DIR REV: print why DIR is not a git checkout of its own at REV with unchanged tracked
# files; nothing when it is.
fault() {
  local top head
  [ -d "$1" ] || { echo "there is no $1"; return; }
  top="$(git -C "$1" rev-parse --show-toplevel 2>/dev/null)"
  [ -n "$top" ] && [ "$(cd "$top" && pwd -P)" = "$(cd "$1" && pwd -P)" ] ||
    { echo "$1 is not a git checkout"; return; }
  head="$(git -C "$1" rev-parse HEAD 2>/dev/null)"
  [ "$head" = "$2" ] || { echo "$1 is at $head, the manifest pins $2"; return; }
  [ -z "$(GIT_OPTIONAL_LOCKS=0 git -C "$1" status --porcelain --untracked-files=no 2>&1 | head -1)" ] ||
    echo "$1 has changed tracked files"
}

# make_store: make the store's folder for the manifest from the packages of leancad's proofs, each
# first compared with the manifest; run by fill under leancad's build lock. The folder is made beside
# its place, loses its write permission and is then renamed, so it is never seen half made; when
# another fill was first, its folder stays. Each index is written again after the files lost their
# permission, because git status reads every file whose times differ from the index.
make_store() {
  local n rev url from bad=0 f tmp
  while read -r n rev url; do
    linked "$n" || continue
    from="$LEANCAD/proofs/.lake/packages/$n"
    f="$(fault "$from" "$rev")"
    [ -n "$f" ] || [ "$(git -C "$from" config --get remote.origin.url)" = "$url" ] ||
      f="$from does not have the origin $url"
    [ -z "$f" ] || { echo "$name: $n: $f" >&2; bad=1; }
  done <<<"$PINS"
  [ "$bad" = 0 ] || die 1 "a source differs from the manifest; nothing was made. Mathlib is not built or fetched here: leancad's proofs package ($LEANCAD/proofs) must be at the revisions of the manifest and built there (in that folder: lake exe cache get, then lake build)"
  mkdir -p "$(dirname "$STORE")" || return 1
  tmp="$(mktemp -d "$STORE.new.XXXXXX")" || return 1
  # shellcheck disable=SC2064
  trap "[ ! -e '$tmp' ] || { chmod -R u+w '$tmp'; rm -rf '$tmp'; }" EXIT
  while read -r n rev url; do
    linked "$n" || continue
    from="$LEANCAD/proofs/.lake/packages/$n"
    cp -c -R -p "$from/" "$tmp/$n" || die 1 "the clone of $n failed"
    chmod -R a-w "$tmp/$n" && chmod u+w "$tmp/$n/.git" &&
      git -C "$tmp/$n" status --porcelain --untracked-files=no >/dev/null || die 1 "the index of $n was not written"
  done <<<"$PINS"
  chmod -R a-w "$tmp" || return 1
  python3 -I -c 'import os, sys; os.rename(sys.argv[1], sys.argv[2])' "$tmp" "$STORE" 2>/dev/null ||
    [ -d "$STORE" ] || die 1 "the new folder could not be put at $STORE"
  echo "$name: made $STORE from $LEANCAD/proofs/.lake/packages, without write permission"
}

# copy_packages NAME...: make each package NAME from its source, first compared with the manifest;
# run by fill, for copies under the build lock of this checkout. Each folder or link is made beside
# its place and moved there when it is whole.
copy_packages() {
  local n src rev url tmp bad=0 f
  for n in "$@"; do
    rev="$(printf '%s\n' "$PINS" | awk -v n="$n" '$1 == n { print $2 }')"
    f="$(fault "$(source_of "$n")" "$rev")"
    [ -z "$f" ] || { echo "$name: $n: $f" >&2; bad=1; }
  done
  [ "$bad" = 0 ] || die 1 "a source differs from the manifest; nothing was made"
  mkdir -p "$folder" || return 1
  tmp="$(mktemp -d "$folder/.new.XXXXXX")" || return 1
  # shellcheck disable=SC2064
  trap "rm -rf '$tmp'" EXIT
  for n in "$@"; do
    read -r rev url <<<"$(printf '%s\n' "$PINS" | awk -v n="$n" '$1 == n { print $2, $3 }')"
    src="$(source_of "$n")"
    if linked "$n"; then
      ln -s "$src" "$tmp/$n" || die 1 "the link for $n failed"
    elif [ "$n" = leancad_proofs ]; then
      git clone -q --no-hardlinks --no-checkout "$src" "$tmp/$n" &&
        git -C "$tmp/$n" remote set-url origin "$url" &&
        git -C "$tmp/$n" checkout -q --detach "$rev" || die 1 "the git clone of $n failed"
    else
      cp -c -R "$src" "$tmp/$n" || die 1 "the clone of $n failed"
    fi
    rm -rf "${folder:?}/$n" && mv -h "$tmp/$n" "$folder/$n" || return 1
    echo "$name: $n at $(printf '%.12s' "$rev"), from $src"
  done
}

# fill: the fill command (see the header).
fill() {
  local n rev url f bad=0 ours="" theirs="" rc
  while read -r n rev url; do
    if [ -e "$folder/$n" ] || [ -L "$folder/$n" ]; then
      f="$(strayed "$n")"; [ -n "$f" ] || f="$(fault "$folder/$n" "$rev")"
      if [ -z "$f" ] && [ "$REPLACE" = 1 ] && linked "$n" && [ ! -L "$folder/$n" ]; then
        f="$folder/$n is a copy where a link belongs"
      fi
      [ -n "$f" ] || continue
      if [ "$REPLACE" = 0 ] || { [ ! -L "$folder/$n" ] &&
          [ -n "$(git -C "$folder/$n" status --porcelain --untracked-files=no 2>&1 | head -1)" ]; }; then
        echo "$name: $f" >&2; bad=1; continue
      fi
      echo "$name: $f; it is made again"
    fi
    case "$n" in leancad|leancad_proofs) ours="$ours $n" ;; *) theirs="$theirs $n" ;; esac
  done <<<"$PINS"
  [ "$bad" = 0 ] || die 1 "a folder of $folder differs from the manifest (fill --replace makes one at another revision again); nothing was made"
  # shellcheck disable=SC2086
  if [ -n "$theirs" ]; then
    if [ ! -d "$STORE" ]; then
      [ -d "$LEANCAD" ] || die 1 "there is no leancad checkout at $LEANCAD: this package needs one there (or at LEANCAD_DIR), its folder proofs/ at the revisions of $pkg/lake-manifest.json and built, because Mathlib is not built or fetched here"
      bash "$here/build-lock.sh" run --tree "$LEANCAD" --wait "$WAIT" --why "copies for $STORE" -- \
        bash "$here/sketch-proofs.sh" make-store
      rc=$?
      [ "$rc" = 0 ] || exit "$rc"
    fi
    bash "$here/sketch-proofs.sh" copy-packages $theirs || exit
  fi
  # shellcheck disable=SC2086
  if [ -n "$ours" ]; then
    bash "$here/build-lock.sh" run --tree "$root" --wait "$WAIT" --why "copies for $pkg" -- \
      bash "$here/sketch-proofs.sh" copy-packages $ours
    rc=$?
    [ "$rc" = 0 ] || exit "$rc"
  fi
  check
}

# check: the check command (see the header).
check() {
  local n rev url f bad=0
  while read -r n rev url; do
    f="$(strayed "$n")"; [ -n "$f" ] || f="$(fault "$folder/$n" "$rev")"
    [ -n "$f" ] || [ "$(git -C "$folder/$n" config --get remote.origin.url)" = "$url" ] ||
      f="$folder/$n does not have the origin $url"
    if [ -n "$f" ]; then echo "$name: $f" >&2; bad=1
    else echo "ok   $n $(printf '%.12s' "$rev")"; fi
  done <<<"$PINS"
  [ "$bad" = 0 ] || die 1 "the package folder is not as the manifest says (bash scripts/$name.sh fill)"
  lake_in build --no-build mathlib/Mathlib >/dev/null ||
    die 1 "Lake would build Mathlib again, which this machine does not do. When Mathlib was not built as fill made $STORE: build it in $LEANCAD/proofs, delete that folder (chmod -R u+w, then rm -rf) and run fill --replace"
  echo "$name: every package is at its revision, and Mathlib is built and current"
}

# lake_in ARG...: the pinned toolchain's lake in the package, with git limited to local transports
# and no download of built archives.
lake_in() { (cd "$pkg" && LAKE_NO_CACHE=true GIT_ALLOW_PROTOCOL=file "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" "$@"); }

# built: check, and the libraries built without a warning in the package's own files.
built() {
  local out rc
  check
  out="$(lake_in build 2>&1)"; rc=$?
  printf '%s\n' "$out"
  [ "$rc" = 0 ] || die 1 "the build failed"
  # `#cad` warns in every process but the app's own that its origin is not confirmed
  ! printf '%s\n' "$out" | grep -E "^warning: ($libraries)(/|\.lean)" |
    grep -qv "The compiler could not confirm the origin of the CAD command" || die 1 "the package's own files have warnings"
  if [ -n "$whole" ]; then
    # shellcheck disable=SC2086
    out="$(lake_in build $whole 2>&1)" || { printf '%s\n' "$out"; die 1 "$whole: not built"; }
  fi
}

# axioms ARG...: the package's axioms.lean on the built library.
axioms() { lake_in env "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" --run axioms.lean "$@"; }

# gate: the gate command (see the header).
gate() {
  built
  axioms || die 1 "the axiom check failed"
  echo "$name: PASS"
}

# record: the record command (see the header).
record() {
  built
  axioms record || die 1 "the record was not written"
}

# selftest: fill, check and gate in a copy of this script beside stand-in repositories, with a
# stand-in `lake` that records its arguments, prints LAKE_SAYS and refuses the arguments that match
# LAKE_REFUSES.
selftest() {
  local t c l bad=0 rev1 rev2 rev3 before out st link=""
  t="$(mktemp -d "${TMPDIR:-/tmp}/ideil-sketch-proofs.XXXXXX")" || exit 1
  t="$(cd "$t" && pwd -P)"
  # shellcheck disable=SC2064
  trap "chmod -R u+w '$t'; rm -rf '$t'" EXIT
  c="$t/checkout"; l="$t/leancad"
  unset LEANCAD_DIR SHARED_PACKAGE
  export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
  # repo DIR URL TEXT: a repository at DIR with the origin URL and one commit of the file f (TEXT)
  repo() {
    mkdir -p "$1" && git -C "$1" init -q && git -C "$1" remote add origin "$2" && change "$1" "$3"
  }
  # change DIR TEXT: one more commit in DIR, with TEXT in f
  change() {
    echo "$2" >"$1/f"
    git -C "$1" add f
    git -C "$1" -c user.name=t -c user.email=t@example.com commit -q -m "$2"
  }
  # manifest LEANCAD_REV MATHLIB_REV: write the stand-in manifest
  manifest() {
    printf '{"packages": [%s, %s, %s, %s]}\n' \
      '{"type": "path", "name": "sketch", "dir": "../sketch"}' \
      '{"type": "git", "name": "leancad", "rev": "'"$1"'", "url": "https://example.com/leancad.git"}' \
      '{"type": "git", "name": "leancad_proofs", "rev": "'"$1"'", "url": "https://example.com/leancad.git"}' \
      '{"type": "git", "name": "mathlib", "rev": "'"$2"'", "url": "https://example.com/mathlib"}' \
      >"$c/sketch-proofs/lake-manifest.json"
  }
  # say TEXT: name a case that failed
  say() { echo "selftest: $1"; bad=1; }
  # run ARG...: the copied script; its output in $out, its status in $st
  run() { : >"$t/lake.log"; out="$(bash "$c/scripts/sketch-proofs.sh" "$@" 2>&1)"; st=$?; }
  # listing: every file of the stand-in package folder with its inode and times
  listing() { (cd "$c/sketch-proofs" && find .lake -name .git -prune -o -exec stat -f '%N %i %m %c' {} + 2>/dev/null | sort); }
  repo "$c" https://example.com/ideil one
  repo "$l" https://example.com/leancad.git one
  repo "$c/.lake/packages/leancad" https://example.com/leancad.git one
  repo "$l/proofs/.lake/packages/mathlib" https://example.com/mathlib one
  mkdir -p "$c/scripts" "$c/sketch-proofs" "$t/tc/bin" "$c/.lake/packages/leancad/.lake/build"
  echo built >"$c/.lake/packages/leancad/.lake/build/o"
  cp "$here/sketch-proofs.sh" "$here/build-lock.sh" "$c/scripts/"
  echo "export IDEIL_SUITE_TOOLCHAIN_DIR='$t/tc'" >"$c/scripts/env.sh"
  printf '%s\n' '#!/usr/bin/env bash' "echo \"\$*\" >>'$t/lake.log'; echo \"\${LAKE_SAYS:-}\"" \
    'case "$*" in ${LAKE_REFUSES:-none}) exit 3 ;; esac' >"$t/tc/bin/lake"
  chmod +x "$t/tc/bin/lake"
  rev1="$(git -C "$c/.lake/packages/leancad" rev-parse HEAD)"
  rev2="$(git -C "$l/proofs/.lake/packages/mathlib" rev-parse HEAD)"
  manifest "$rev1" "$rev2"
  run check
  [ "$st" = 1 ] && [ ! -e "$c/sketch-proofs/.lake" ] || say "check of an empty package folder passed or wrote: $out"
  # a folder to copy at another revision than the manifest's: both are named, nothing is copied
  change "$l/proofs/.lake/packages/mathlib" two
  run fill
  [ "$st" = 1 ] && echo "$out" | grep -q "is at .*, the manifest pins $rev2" &&
    [ -z "$(ls "$c/sketch-proofs/.lake/packages" 2>/dev/null)" ] || say "a differing revision did not stop fill: $out"
  git -C "$l/proofs/.lake/packages/mathlib" checkout -q --detach "$rev2"
  # another origin than the manifest's: Lake would set it, which it cannot do in the store
  git -C "$l/proofs/.lake/packages/mathlib" remote set-url origin https://example.com/other
  run fill
  [ "$st" = 1 ] && echo "$out" | grep -q "does not have the origin" && [ -z "$(ls "$c-packages" 2>/dev/null)" ] || say "another origin did not stop fill: $out"
  git -C "$l/proofs/.lake/packages/mathlib" remote set-url origin https://example.com/mathlib
  # changed tracked files in a folder to copy
  echo changed >"$l/proofs/.lake/packages/mathlib/f"
  run fill
  [ "$st" = 1 ] && echo "$out" | grep -q "changed tracked files" || say "a changed file did not stop fill: $out"
  git -C "$l/proofs/.lake/packages/mathlib" checkout -q f
  run fill
  [ "$st" = 0 ] && [ "$(cat "$c/sketch-proofs/.lake/packages/leancad/.lake/build/o")" = built ] &&
    [ "$(git -C "$c/sketch-proofs/.lake/packages/leancad_proofs" rev-parse HEAD)" = "$rev1" ] &&
    [ "$(git -C "$c/sketch-proofs/.lake/packages/leancad_proofs" remote get-url origin)" = https://example.com/leancad.git ] &&
    [ "$(git -C "$c/sketch-proofs/.lake/packages/mathlib" rev-parse HEAD)" = "$rev2" ] &&
    link="$(readlink "$c/sketch-proofs/.lake/packages/mathlib")" && [ "${link%/*/mathlib}" = "$c-packages" ] &&
    [ "$(cat "$t/lake.log")" = "build --no-build mathlib/Mathlib" ] || say "fill did not fill: $out"
  bash "$c/scripts/build-lock.sh" status --tree "$l" >/dev/null &&
    bash "$c/scripts/build-lock.sh" status --tree "$c" >/dev/null || say "fill left a build lock"
  # a second run changes nothing
  before="$(listing)"
  run fill
  [ "$st" = 0 ] && [ -n "$before" ] && [ "$(listing)" = "$before" ] || say "a second fill changed something: $out"
  # a copy where the link belongs passes check, stays without --replace, and becomes the link with it
  rm "$c/sketch-proofs/.lake/packages/mathlib"
  cp -R "$l/proofs/.lake/packages/mathlib" "$c/sketch-proofs/.lake/packages/mathlib"
  run fill
  [ "$st" = 0 ] && [ ! -L "$c/sketch-proofs/.lake/packages/mathlib" ] || say "fill refused or replaced a copy: $out"
  run fill --replace
  [ "$st" = 0 ] && [ -L "$c/sketch-proofs/.lake/packages/mathlib" ] || say "fill --replace kept a copy where a link belongs: $out"
  # a link that leads nowhere: check names it, and fill --replace makes it again
  ln -shf "$t/nowhere" "$c/sketch-proofs/.lake/packages/mathlib"
  run check; [ "$st" = 1 ] || say "check passed with a link that leads nowhere: $out"
  run fill --replace
  [ "$st" = 0 ] && [ -d "$c/sketch-proofs/.lake/packages/mathlib/.git" ] || say "fill --replace did not mend a link: $out"
  # a link to leancad's own folder is a difference, and becomes the store's link
  ln -shf "$l/proofs/.lake/packages/mathlib" "$c/sketch-proofs/.lake/packages/mathlib"
  run check; [ "$st" = 1 ] && echo "$out" | grep -q "is a link to" || say "check passed a link to leancad's own folder: $out"
  run fill --replace
  [ "$st" = 0 ] && [ "$(readlink "$c/sketch-proofs/.lake/packages/mathlib")" = "$link" ] || say "fill --replace left a link to leancad's own folder: $out"
  # the store is protected: a removal and a new file both fail
  rm -rf "$link" 2>/dev/null
  ! touch "$link/new" 2>/dev/null && [ "$(cat "$link/f")" = one ] && [ -d "$link/.git" ] || say "the store could be changed"
  run fill --replace; [ "$st" = 0 ] || say "fill --replace after a refused removal: $out"
  # leancad's Mathlib moves, or leancad is gone: nothing changes here, because the store stays
  change "$l/proofs/.lake/packages/mathlib" three
  rev3="$(git -C "$l/proofs/.lake/packages/mathlib" rev-parse HEAD)"
  run check; [ "$st" = 0 ] || say "check failed after leancad's Mathlib moved: $out"
  mv "$l" "$l.away"
  run fill --replace; [ "$st" = 0 ] || say "fill needs leancad although the store has the packages: $out"
  # the pin moves: check and fill stop; without leancad one sentence says what is needed
  manifest "$rev1" "$rev3"
  run check; [ "$st" = 1 ] || say "check passed at another revision of Mathlib: $out"
  run fill; [ "$st" = 1 ] || say "fill took a link to another revision: $out"
  run fill --replace; [ "$st" = 1 ] && echo "$out" | grep -q "there is no leancad checkout at" || say "fill without leancad: $st $out"
  # and the old link stays until its new one is ready: without the folder, Lake would fetch Mathlib
  [ "$(readlink "$c/sketch-proofs/.lake/packages/mathlib")" = "$link" ] || say "a refused fill --replace took a link away: $out"
  mv "$l.away" "$l"
  run fill --replace
  [ "$st" = 0 ] && [ "$(git -C "$c/sketch-proofs/.lake/packages/mathlib" rev-parse HEAD)" = "$rev3" ] &&
    [ "$(git -C "$link" rev-parse HEAD)" = "$rev2" ] && [ "$(ls "$c-packages" | wc -l | tr -d ' ')" = 2 ] ||
    say "a moved pin did not get a store folder of its own: $out"
  bash "$c/scripts/build-lock.sh" status --tree "$l" >/dev/null || say "fill left leancad's build lock"
  manifest "$rev1" "$rev2"
  run fill --replace; [ "$st" = 0 ] || say "fill --replace did not go back: $out"
  run gate
  [ "$st" = 0 ] && [ "$(sed -n 2p "$t/lake.log")" = build ] && sed -n 3p "$t/lake.log" | grep -q axioms.lean ||
    say "gate did not check, build and read the axioms in this order: $(cat "$t/lake.log")"
  run record
  [ "$st" = 0 ] && sed -n 3p "$t/lake.log" | grep -q "axioms.lean record" || say "record did not write the record: $(cat "$t/lake.log")"
  # Mathlib not current: nothing is built; a failed build and a failed axiom check fail the gate
  export LAKE_REFUSES="build --no-build*"; run gate
  [ "$st" = 1 ] && [ "$(wc -l <"$t/lake.log" | tr -d ' ')" = 1 ] || say "gate built although Mathlib is not current: $out"
  export LAKE_REFUSES="build"; run gate
  [ "$st" = 1 ] && echo "$out" | grep -q "the build failed" || say "a failed build passed the gate: $out"
  export LAKE_REFUSES="env*"; run gate
  [ "$st" = 1 ] && echo "$out" | grep -q "the axiom check failed" || say "a failed axiom check passed the gate: $out"
  unset LAKE_REFUSES
  # a warning in the package's own files fails the gate, one in leancad's proofs does not
  export LAKE_SAYS="warning: SketchProofs/Check.lean:1:1: planted"; run gate
  [ "$st" = 1 ] || say "a warning in the package passed the gate"
  export LAKE_SAYS="warning: Proofs/Side.lean:1:1: planted"; run gate
  [ "$st" = 0 ] || say "a warning in leancad's proofs failed the gate: $out"
  unset LAKE_SAYS
  # the pin moved: check and fill name the folders, fill --replace makes them again
  change "$c/.lake/packages/leancad" two
  rev1="$(git -C "$c/.lake/packages/leancad" rev-parse HEAD)"
  manifest "$rev1" "$rev2"
  run check; [ "$st" = 1 ] || say "check passed at another revision: $out"
  before="$(listing)"
  run fill; [ "$st" = 1 ] && [ "$(listing)" = "$before" ] || say "fill took a folder at another revision: $out"
  echo changed >"$c/sketch-proofs/.lake/packages/leancad/f"
  run fill --replace; [ "$st" = 1 ] && [ "$(cat "$c/sketch-proofs/.lake/packages/leancad/f")" = changed ] ||
    say "fill --replace removed a folder with changed files: $out"
  git -C "$c/sketch-proofs/.lake/packages/leancad" checkout -q f
  run fill --replace
  [ "$st" = 0 ] && [ "$(git -C "$c/sketch-proofs/.lake/packages/leancad_proofs" rev-parse HEAD)" = "$rev1" ] ||
    say "fill --replace did not make the folders again: $out"
  run bogus; [ "$st" = 2 ] || say "an unknown command must exit 2"
  if [ "$bad" = 0 ]; then echo "sketch-proofs selftest: PASS"; exit 0; fi
  echo "sketch-proofs selftest: FAIL"; exit 1
}

cmd="${1:-}"; [ $# = 0 ] || shift
[ "$cmd" != selftest ] || selftest
PINS="$(pins)" && [ -n "$PINS" ] || die 1 "cannot read $pkg/lake-manifest.json"
MAIN="$(main_checkout)" || die 2 "no repository holds $root"
LEANCAD="${LEANCAD_DIR:-$(dirname "$MAIN")/leancad}"
STORE="$(store_dir)"
case "$cmd" in
  copy-packages) copy_packages "$@"; exit ;;
  make-store) make_store; exit ;;
esac
while [ $# -gt 0 ]; do
  case "$cmd $1" in
    "fill --replace") REPLACE=1 ;;
    "fill --wait") case "${2:-}" in ''|*[!0-9]*) usage ;; esac; WAIT="$2"; shift ;;
    *) usage ;;
  esac
  shift
done
case "$cmd" in fill|check|gate|record) ;; *) usage ;; esac
# shellcheck disable=SC1091
source "$here/env.sh" >/dev/null || die 1 "scripts/env.sh failed"
"$cmd"
