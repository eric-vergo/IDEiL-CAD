#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# The package sketch-proofs/ (what the sketcher's exact checker proves over the real numbers,
# docs/design/sketcher.md): its package folder filled from copies on this machine, and its check.
# Nothing is fetched, and Mathlib is not built: its built folders are copied as APFS clones.
#
#   bash scripts/sketch-proofs.sh fill [--replace] [--wait SECS]
#   bash scripts/sketch-proofs.sh check
#   bash scripts/sketch-proofs.sh gate
#   bash scripts/sketch-proofs.sh selftest
#
# fill: for each git package of sketch-proofs/lake-manifest.json that has no folder in
#   sketch-proofs/.lake/packages, make it:
#     leancad         a clone (cp -c -R) of this checkout's .lake/packages/leancad, with its build;
#     leancad_proofs  a git clone of that same folder at the manifest's revision, its origin set to
#                     the manifest's URL (leancad's own repository, whose folder proofs/ is the
#                     package; it is built in place by the first gate);
#     any other       a clone of the folder of that name in leancad's proofs package,
#                     <leancad>/proofs/.lake/packages (<leancad>: LEANCAD_DIR, default the folder
#                     leancad beside this repository's main checkout), with its build.
#   Every folder to copy is first compared with the manifest: at another revision or with changed
#   tracked files, it is named with both revisions and nothing at all is copied. The two trees are
#   read under their build locks (scripts/build-lock.sh run, waiting at most SECS, default 7200), so
#   do not run fill while you hold the lock of either. A folder that exists and is at its revision
#   is left as it is; when none is missing, no lock is taken and nothing is written. A folder that
#   exists at another revision stops fill; with --replace it is removed and made again, unless it
#   has changed tracked files. Last, fill runs check.
# check: each git package's folder is a checkout of its own at the manifest's revision and URL
#   without changed tracked files, and `lake build --no-build` says that Mathlib is built and
#   current. It fills and builds nothing.
# gate: check, then the package's library built, a warning in one of its own files being an error
#   (leancad's proofs have warnings of their own, which are shown and allowed), then the axiom check
#   (sketch-proofs/axioms.lean): every declaration rests on Lean's three standard axioms alone, and
#   every statement of SketchProofs/Statements.lean has a theorem. When check fails, nothing is built.
# selftest: the cases of fill, check and gate on stand-in repositories and a stand-in `lake`; then
#   PASS or FAIL.
# Lake runs with git limited to local transports, so a package folder that is missing or at
# another revision ends in an error and not in a fetch.
# Exit status: 0 done; 1 a failed step, a difference or a refusal; 2 a usage error; 4 or 75 from a
# build lock (its holder is gone; the wait ran out).
# Shell, not Lean: it drives git, cp and Lake before anything in the package is built.
set -u

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
root="$(dirname "$here")"
pkg="$root/sketch-proofs"
folder="$pkg/.lake/packages"
own="$root/.lake/packages"
WAIT=7200
REPLACE=0

# die STATUS TEXT: print TEXT on stderr and exit with STATUS.
die() { echo "sketch-proofs: $2" >&2; exit "$1"; }
# usage: print the commands of the header and exit 2.
usage() { sed -n '8,11s/^# \{0,1\}//p' "$0" >&2; exit 2; }

# leancad_dir: print leancad's checkout (LEANCAD_DIR, else the folder beside the main checkout).
leancad_dir() {
  local gd
  if [ -n "${LEANCAD_DIR:-}" ]; then printf '%s\n' "$LEANCAD_DIR"; return; fi
  gd="$(git -C "$root" rev-parse --path-format=absolute --git-common-dir)" || return 1
  printf '%s\n' "$(dirname "$(dirname "$gd")")/leancad"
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

# source_of NAME: print the folder that the package NAME is copied from.
source_of() {
  case "$1" in
    leancad|leancad_proofs) printf '%s\n' "$own/leancad" ;;
    *) printf '%s\n' "$LEANCAD/proofs/.lake/packages/$1" ;;
  esac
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

# copy_packages NAME...: copy each package NAME from its source, first compared with the manifest;
# run by fill under the build lock of the tree that holds the sources. Each folder is made beside
# its place and moved there when it is whole.
copy_packages() {
  local n src rev url tmp bad=0 f
  for n in "$@"; do
    rev="$(printf '%s\n' "$PINS" | awk -v n="$n" '$1 == n { print $2 }')"
    f="$(fault "$(source_of "$n")" "$rev")"
    [ -z "$f" ] || { echo "sketch-proofs: $n: $f" >&2; bad=1; }
  done
  [ "$bad" = 0 ] || die 1 "a folder to copy differs from the manifest; nothing was copied"
  mkdir -p "$folder" || return 1
  tmp="$(mktemp -d "$folder/.new.XXXXXX")" || return 1
  # shellcheck disable=SC2064
  trap "rm -rf '$tmp'" EXIT
  for n in "$@"; do
    read -r rev url <<<"$(printf '%s\n' "$PINS" | awk -v n="$n" '$1 == n { print $2, $3 }')"
    src="$(source_of "$n")"
    if [ "$n" = leancad_proofs ]; then
      git clone -q --no-hardlinks --no-checkout "$src" "$tmp/$n" &&
        git -C "$tmp/$n" remote set-url origin "$url" &&
        git -C "$tmp/$n" checkout -q --detach "$rev" || die 1 "the git clone of $n failed"
    else
      cp -c -R "$src" "$tmp/$n" || die 1 "the clone of $n failed"
    fi
    mv "$tmp/$n" "$folder/$n" || return 1
    echo "sketch-proofs: $n at $(printf '%.12s' "$rev"), from $src"
  done
}

# fill: the fill command (see the header).
fill() {
  local n rev url f bad=0 ours="" theirs="" rc
  while read -r n rev url; do
    if [ -e "$folder/$n" ]; then
      f="$(fault "$folder/$n" "$rev")"
      [ -n "$f" ] || continue
      if [ "$REPLACE" = 0 ] ||
          [ -n "$(git -C "$folder/$n" status --porcelain --untracked-files=no 2>&1 | head -1)" ]; then
        echo "sketch-proofs: $f" >&2; bad=1; continue
      fi
      echo "sketch-proofs: $f; it is made again"
      rm -rf "${folder:?}/$n"
    fi
    case "$n" in leancad|leancad_proofs) ours="$ours $n" ;; *) theirs="$theirs $n" ;; esac
  done <<<"$PINS"
  [ "$bad" = 0 ] || die 1 "a folder of $folder differs from the manifest (fill --replace makes one at another revision again); nothing was copied"
  # shellcheck disable=SC2086
  for f in "$LEANCAD:$theirs" "$root:$ours"; do
    [ -n "${f##*:}" ] || continue
    bash "$here/build-lock.sh" run --tree "${f%:*}" --wait "$WAIT" --why "copies for $pkg" -- \
      bash "$here/sketch-proofs.sh" copy-under-lock ${f##*:}
    rc=$?
    [ "$rc" = 0 ] || exit "$rc"
  done
  check
}

# check: the check command (see the header).
check() {
  local n rev url f bad=0
  while read -r n rev url; do
    f="$(fault "$folder/$n" "$rev")"
    [ -n "$f" ] || [ "$(git -C "$folder/$n" config --get remote.origin.url)" = "$url" ] ||
      f="$folder/$n does not have the origin $url"
    if [ -n "$f" ]; then echo "sketch-proofs: $f" >&2; bad=1
    else echo "ok   $n $(printf '%.12s' "$rev")"; fi
  done <<<"$PINS"
  [ "$bad" = 0 ] || die 1 "the package folder is not as the manifest says (bash scripts/sketch-proofs.sh fill)"
  lake_in build --no-build mathlib/Mathlib >/dev/null ||
    die 1 "Lake would build Mathlib again, which this machine does not do"
  echo "sketch-proofs: every package is at its revision, and Mathlib is built and current"
}

# lake_in ARG...: the pinned toolchain's lake in the package, with git limited to local transports.
lake_in() { (cd "$pkg" && GIT_ALLOW_PROTOCOL=file "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" "$@"); }

# gate: the gate command (see the header).
gate() {
  local out rc
  check
  out="$(lake_in build 2>&1)"; rc=$?
  printf '%s\n' "$out"
  [ "$rc" = 0 ] || die 1 "the build failed"
  ! printf '%s\n' "$out" | grep -qE '^warning: SketchProofs(/|\.lean)' || die 1 "the package's own files have warnings"
  lake_in env "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" --run axioms.lean || die 1 "the axiom check failed"
  echo "sketch-proofs: PASS"
}

# selftest: fill, check and gate in a copy of this script beside stand-in repositories, with a
# stand-in `lake` that records its arguments, prints LAKE_SAYS and refuses the arguments that match
# LAKE_REFUSES.
selftest() {
  local t c l bad=0 rev1 rev2 before out st
  t="$(mktemp -d "${TMPDIR:-/tmp}/ideil-sketch-proofs.XXXXXX")" || exit 1
  t="$(cd "$t" && pwd -P)"
  # shellcheck disable=SC2064
  trap "rm -rf '$t'" EXIT
  c="$t/checkout"; l="$t/leancad"
  unset LEANCAD_DIR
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
    [ "$(cat "$t/lake.log")" = "build --no-build mathlib/Mathlib" ] || say "fill did not fill: $out"
  bash "$c/scripts/build-lock.sh" status --tree "$l" >/dev/null &&
    bash "$c/scripts/build-lock.sh" status --tree "$c" >/dev/null || say "fill left a build lock"
  # a second run changes nothing
  before="$(listing)"
  run fill
  [ "$st" = 0 ] && [ -n "$before" ] && [ "$(listing)" = "$before" ] || say "a second fill changed something: $out"
  run gate
  [ "$st" = 0 ] && [ "$(sed -n 2p "$t/lake.log")" = build ] && sed -n 3p "$t/lake.log" | grep -q axioms.lean ||
    say "gate did not check, build and read the axioms in this order: $(cat "$t/lake.log")"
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
LEANCAD="$(leancad_dir)" || die 2 "no repository holds $root"
if [ "$cmd" = copy-under-lock ]; then copy_packages "$@"; exit; fi
while [ $# -gt 0 ]; do
  case "$cmd $1" in
    "fill --replace") REPLACE=1 ;;
    "fill --wait") case "${2:-}" in ''|*[!0-9]*) usage ;; esac; WAIT="$2"; shift ;;
    *) usage ;;
  esac
  shift
done
case "$cmd" in fill|check|gate) ;; *) usage ;; esac
# shellcheck disable=SC1091
source "$here/env.sh" >/dev/null || die 1 "scripts/env.sh failed"
"$cmd"
