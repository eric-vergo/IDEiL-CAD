#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# The second-folder rebuild (docs/design/build-manifests.md): every binary IDEiL's bundle
# ships (the two programs, the engine worker, its launcher, the engine library, CAD programs and plugins, and the blueprint site
# generator's library), built from this checkout's commit in another folder under a scratch home,
# compared with this checkout's own build after the normalisation of BUILD-OUTPUTS.json
# (scripts/build-manifest.py normal: the code signature cut off, the identity slot reset). Identical
# binaries show that the build depends on neither the folder nor the account it ran in; each
# difference is named.
#   bash tests/build/rebuild-compare.sh [--dir DIR] [--keep] [--no-generator]
#       clone HEAD into DIR (default a new /tmp/ideil-rebuild.XXXXXX; local, no network), with copies
#       of this checkout's Lake packages whose build folders are removed (so they are
#       built again there too), build the shipped targets there with HOME a scratch folder, build them
#       here, compare; DIR is removed afterwards unless --keep. The generator (scripts/generator-build.sh,
#       offline) is built here, then in DIR from the same package checkouts with their build folders
#       removed; --no-generator leaves it out of the build and the comparison (a bundle made with
#       bundle-app.sh --no-generator ships none). A full build: heavy (the end batch).
#   bash tests/build/rebuild-compare.sh --compare A B
#       compare the shipped binaries of two checkouts' build folders (A/.lake/build and
#       A/generator/.lake/build against B's) only.
# Exit status: 0 when every program is the same, 1 when one differs or is missing (each named), 2 on
# bad usage.
# Shell, not Lean: it drives git, Lake and the bundle step's normalisation from outside the build.
set -u
root="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$root" || exit 1
# The binaries the bundle ships (scripts/bundle-app.sh, the product flavour), relative to a checkout, and the targets that build those of the main package.
GENLIB=generator/.lake/build/lib/libideil_vbp.dylib
PROGRAMS=(.lake/build/bin/ideil-gui-product .lake/build/bin/ideil-product .lake/build/bin/ideil-engine
  .lake/build/bin/ideil-engine-rt .lake/build/lib/libideil_engine.dylib
  .lake/build/bin/cad-entry .lake/build/bin/cad-measure .lake/build/lib/libcadview_CadView.dylib
  .lake/build/lib/libleancad_LeanKernel.dylib "$GENLIB")
TARGETS=(ideil-gui-product ideil-product ideil-engine ideil-engine-rt ideil-engine-lib cad-entry lean-libs)

# compare A B: one line per shipped binary of the checkouts A and B; status 1 when one differs
compare() {
  local a="$1" b="$2" p ha hb bad=0
  for p in "${PROGRAMS[@]}"; do
    if [ ! -f "$a/$p" ] || [ ! -f "$b/$p" ]; then
      echo "  missing  $p ($( [ -f "$a/$p" ] || echo "not in $1 " )$( [ -f "$b/$p" ] || echo "not in $2" ))"; bad=1; continue
    fi
    ha="$(python3 -I scripts/build-manifest.py normal "$a/$p")"; hb="$(python3 -I scripts/build-manifest.py normal "$b/$p")"
    if [ "$ha" = "$hb" ]; then echo "  same     $p ${ha:0:16}"
    else echo "  differs  $p ${ha:0:16} here, ${hb:0:16} rebuilt"; bad=1; fi
  done
  return "$bad"
}

dir=""; keep=0; gen=1
case "${1:-}" in
  --compare)
    [ $# -eq 3 ] || { echo "usage: $0 --compare A B" >&2; exit 2; }
    echo "== the shipped binaries of $2 against $3"
    if compare "$2" "$3"; then echo "rebuild-compare: PASS (identical)"; exit 0; fi
    echo "rebuild-compare: FAIL (differences above)"; exit 1 ;;
esac
while [ $# -gt 0 ]; do
  case "$1" in
    --dir) dir="${2:?}"; shift ;; --keep) keep=1 ;; --no-generator) gen=0 ;;
    *) echo "usage: $0 [--dir DIR] [--keep] [--no-generator] | --compare A B" >&2; exit 2 ;;
  esac; shift
done
if [ -n "$(git status --porcelain --untracked-files=no)" ]; then
  echo "rebuild-compare: this checkout has uncommitted changes; the clone builds HEAD, so commit first" >&2; exit 2
fi
[ -n "$dir" ] || dir="$(mktemp -d /tmp/ideil-rebuild.XXXXXX)"
[ "$keep" = 1 ] || trap 'chmod -R u+w "$dir" 2>/dev/null; rm -rf "$dir"' EXIT
src="$dir/src"; home="$dir/home"; mkdir -p "$home"
echo "== clone $(git rev-parse --short=12 HEAD) into $src"
git clone --quiet --no-hardlinks "$root" "$src" && git -C "$src" checkout --quiet "$(git rev-parse HEAD)" || exit 1
mkdir -p "$src/.lake" && cp -c -R .lake/packages "$src/.lake/packages" || exit 1
for p in "$src"/.lake/packages/*; do rm -rf "$p/.lake/build"; done
source scripts/env.sh
[ "$gen" = 1 ] || PROGRAMS=("${PROGRAMS[@]:0:${#PROGRAMS[@]}-1}")
echo "== build here: ${TARGETS[*]}"
LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}" lake build "${TARGETS[@]}" 2>&1 | tail -1
if [ "$gen" = 1 ]; then
  echo "== the generator here (scripts/generator-build.sh, offline)"
  bash scripts/generator-build.sh 2>&1 | tail -1
  # the second folder's generator: the same package checkouts, their build folders removed
  mkdir -p "$src/generator/.lake" && cp -c -R generator/.lake/packages "$src/generator/.lake/packages" || exit 1
  for p in "$src"/generator/.lake/packages/*; do rm -rf "$p/.lake/build"; done
fi
echo "== build in $src (HOME=$home)"
(cd "$src" && HOME="$home" LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}" "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build "${TARGETS[@]}" 2>&1 | tail -1)
if [ "$gen" = 1 ]; then
  echo "== the generator in $src (HOME=$home)"
  (cd "$src" && IDEIL_REAL_HOME="${IDEIL_REAL_HOME:-$HOME}" HOME="$home" bash scripts/generator-build.sh 2>&1 | tail -1)
fi
echo "== the shipped binaries, here against the second folder"
if compare "$root" "$src"; then echo "rebuild-compare: PASS (identical)"; exit 0; fi
echo "rebuild-compare: FAIL (differences above)"; exit 1
