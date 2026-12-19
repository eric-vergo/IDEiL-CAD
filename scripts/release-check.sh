#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# The release check's entry point (what a published tree must not contain and what it must; the
# rules, and what they let through on purpose, are listed in scripts/release_check.py, which does
# the work).
#   bash scripts/release-check.sh <tree> [--allow FILE]   check a tree exported by release-tree.sh
#   bash scripts/release-check.sh --tracked               check this checkout as it would be
#                                                         published: its tracked files as they are
#                                                         in the working folder (a gate stage);
#                                                         a tracked path that .gitignore ignores
#                                                         is also a finding (release-tree.sh
#                                                         refuses to export such a commit); it also
#                                                         prints the files of the proofs check's
#                                                         trusted base (scripts/trusted-base.txt)
#                                                         that the branch changed since main
#   bash scripts/release-check.sh --selftest              the planted faults, and a planted fault in
#                                                         a tracked file with a non-ASCII name
# Exit status: the checker's (0 pass, 1 findings, 2 usage).
# Shell, not Lean: an entry point for a check that must run on an exported tree without a build;
# for --tracked it asks git for the file list.
set -u
here="$(cd "$(dirname "$0")" && pwd)"; root="$(cd "$here/.." && pwd)"
# tracked_list ROOT OUT: write OUT the tracked files of the checkout ROOT that exist in its working
# folder, as relative paths each ended by a NUL byte (git quotes non-ASCII names in a line list, so
# the list is read with -z).
tracked_list() {
  local r="$1" out="$2" f
  : >"$out"
  while IFS= read -r -d '' f; do
    if [ -e "$r/$f" ]; then printf '%s\0' "$f" >>"$out"; fi
  done < <(git -C "$r" ls-files -z)
}
# list_selftest: a tracked file with a non-ASCII name holding a fault must be reported.
list_selftest() {
  local d list got rc sub
  d="$(mktemp -d "${TMPDIR:-/tmp}"/ideil-release-list.XXXXXX)" || return 1
  list="$d/list"
  sub=docs; git -C "$d" init -q . && mkdir "$d/$sub" || { rm -rf "$d"; return 1; }
  printf 'text\n' >"$d/README.md"; printf 'text\n' >"$d/LICENSE"; printf 'text\n' >"$d/SECURITY.md"
  printf 'see %s/absent.md\n' "$sub" >"$d/$sub/caf"$'\303\251'.md
  git -C "$d" -c user.name=t -c user.email=t@example.org add . >/dev/null
  tracked_list "$d" "$list"
  got="$(python3 -I "$here/release_check.py" "$d" --files-from "$list")"; rc=$?
  rm -rf "$d"
  if [ "$rc" = 1 ] && printf '%s\n' "$got" | grep -q "^dangling: $sub/caf.*:1: "; then
    echo "release-check list selftest: PASS"; return 0
  fi
  echo "release-check list selftest: FAIL (a tracked non-ASCII name was not read): $got"; return 1
}
# ignored_tracked ROOT: print the tracked paths of the checkout ROOT that .gitignore ignores (the
# maintainers' notes and tool state are kept out of the repository that way); status 1 if any.
ignored_tracked() {
  local got
  got="$(git -C "$1" ls-files -ci --exclude-standard)"
  [ -z "$got" ] && return 0
  printf '%s\n' "$got" | sed 's/^/ignored-but-tracked: /'; return 1
}
# ignored_selftest: a tracked path that .gitignore ignores must be reported.
ignored_selftest() {
  local d got
  d="$(mktemp -d "${TMPDIR:-/tmp}"/ideil-release-ignored.XXXXXX)" || return 1
  git -C "$d" init -q . && printf 'notes/\n' >"$d/.gitignore" && mkdir "$d/notes" \
    && printf 'text\n' >"$d/notes/plan.md" && git -C "$d" add .gitignore \
    && git -C "$d" add -f notes/plan.md || { rm -rf "$d"; return 1; }
  got="$(ignored_tracked "$d")"; local rc=$?
  rm -rf "$d"
  if [ "$rc" = 1 ] && [ "$got" = "ignored-but-tracked: notes/plan.md" ]; then
    echo "release-check ignored selftest: PASS"; return 0
  fi
  echo "release-check ignored selftest: FAIL (a tracked ignored path was not reported): $got"
  return 1
}
# trusted_changes ROOT: print each file of the proofs check's trusted base (scripts/trusted-base.txt)
# that the checkout ROOT changed since it left main (committed or not), as a notice for review; it
# changes no exit status.
trusted_changes() {
  local r="$1" base paths
  base="$(git -C "$r" merge-base HEAD main 2>/dev/null)" || return 0
  paths="$(grep -v '^#' "$r/scripts/trusted-base.txt" 2>/dev/null)" || return 0
  # shellcheck disable=SC2086
  git -C "$r" diff --name-only "$base" -- $paths | sed 's/^/trusted base changed (review it as the check): /'
}
if [ "${1:-}" = "--tracked" ]; then
  list="$(mktemp "${TMPDIR:-/tmp}"/ideil-release-files.XXXXXX)"; trap 'rm -f "$list"' EXIT
  tracked_list "$root" "$list"
  python3 -I "$here/release_check.py" "$root" --files-from "$list"; rc=$?
  ignored_tracked "$root" || rc=1
  trusted_changes "$root"
  exit $rc
fi
if [ "${1:-}" = "--selftest" ]; then
  python3 -I "$here/release_check.py" --selftest || exit 1
  list_selftest || exit 1
  ignored_selftest
  exit $?
fi
exec python3 -I "$here/release_check.py" "$@"
