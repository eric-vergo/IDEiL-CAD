#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# Result stamps keyed on the tree state (docs/design/testing.md), so a check
# that passed on exactly this tree is not run a second time (mac-smoke reuses gui-smoke's and the bundle
# test's pass; scripts/accept.sh reuses any fresh pass unless --force).
#   bash scripts/tree-stamp.sh key [check]      print the key of the current state (for <check>)
#   bash scripts/tree-stamp.sh write <check> [note]   record a pass of <check> for the current state
#   bash scripts/tree-stamp.sh fresh <check>    exit 0 (printing the stamp's line) when <check> passed on
#                                               the current state, else 1
# The key hashes: the content of the working tree (tracked files as they are now and every untracked,
# not ignored file, written as a git tree through a scratch index: a commit of the same content keeps the
# key), and the built binaries the checks run (.lake/build/bin/ideil,
# ideil-gui, ideil-engine, the three test executables; for `*bundle-test` also the executable of the test
# bundle dist/test/<bundle> (scripts/app_identity.py get bundle), which the other checks do not run). Stamps live in
# .lake/stamps/<check> (ignored by git; per checkout). `write` records IDEIL_STAMP_KEY when set (the key a
# runner took before it started, so a tree changed during the run is not stamped). Exit status: as above; 2 on a usage error.
# Shell, not Lean: it combines git and shasum output for the shell test runners.
set -u
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root" || exit 2
dir="$root/.lake/stamps"

# key [check]: print the sha256 of the tree, the diff, the untracked files and the binaries (the bundle's
# executable for bundle-test only).
key() {
  local extra="" idx; case "${1:-}" in *bundle-test)
    extra="dist/test/$(python3 -I scripts/app_identity.py get bundle)/Contents/MacOS/$(python3 -I scripts/app_identity.py get executable)" ;; esac
  idx="$(mktemp /tmp/ideil-stamp-index.XXXXXX)"
  {
    # the working tree's content as a tree object (a scratch index: HEAD, then every tracked change and
    # untracked file added), so committing a change does not change the key
    GIT_INDEX_FILE="$idx" git read-tree HEAD && GIT_INDEX_FILE="$idx" git add -A -- . 2>/dev/null &&
      GIT_INDEX_FILE="$idx" git write-tree || echo "unkeyed $$ $RANDOM $(date +%s)"  # never matches a stamp
    for b in .lake/build/bin/ideil .lake/build/bin/ideil-gui .lake/build/bin/ideil-engine .lake/build/bin/ideil-test \
      .lake/build/bin/ideil-gui-test .lake/build/bin/ideil-engine-test $extra; do
      if [ -f "$b" ]; then shasum -a 256 "$b"; else echo "missing $b"; fi
    done
  } | shasum -a 256 | cut -d' ' -f1
  rm -f "$idx"
}

case "${1:-}" in
  key) key "${2:-}" ;;
  write)
    [ $# -ge 2 ] || { echo "usage: tree-stamp.sh write <check> [note]" >&2; exit 2; }
    mkdir -p "$dir"; printf '%s %s %s\n' "${IDEIL_STAMP_KEY:-$(key "$2")}" "$(date '+%Y-%m-%d %H:%M:%S')" "${3:-}" >"$dir/$2" ;;
  fresh)
    [ $# -ge 2 ] || { echo "usage: tree-stamp.sh fresh <check>" >&2; exit 2; }
    [ -f "$dir/$2" ] || exit 1
    line="$(cat "$dir/$2")"
    [ "${line%% *}" = "$(key "$2")" ] || exit 1
    echo "${line#* }" ;;
  *) sed -n '5,15p' "$0"; exit 2 ;;
esac
