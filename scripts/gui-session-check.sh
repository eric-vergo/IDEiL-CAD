#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# Session restore by mouse: two ideil-gui runs on the same folder through
# scripts/gui-drive.sh (run by scripts/gui-smoke.sh).
#   run 1 (tests/gui/session_mouse_1.txt): the folder proj/ (A.lean, B.lean), two tree rows, the
#     bar's infoview glyph, a sidebar border drag, quit → the session file in $out/sessions.
#   run 2 (tests/gui/session_mouse_2.txt): the same folder: the restored tabs and layout, B's tab
#     ×, View > Reopen Session Tabs, quit.
# PASS: both exit 0, every shot written, and the session file says what run 1 did (two tabs,
# infoview on, sidebar width 252 points) before and after run 2 (B reopened). IDEIL_SESSION points into
# the work dir (gui-drive's default is off); nothing under ~/.config/ideil-cad is touched.
# Usage: bash scripts/gui-session-check.sh [out-dir]   (default /tmp/ideil-gui-smoke.<checkout name>)
# Environment: GUI_SMOKE_TIMEOUT (seconds per run, default 60).
# Exit status: 0 on PASS or SKIP (not macOS), 1 on a failed run, shot or session file, 2 when the
# repository cannot be entered.
# Shell, not Lean: it runs the built app twice from outside and inspects the session file it left.
set -u
source "$(dirname "${BASH_SOURCE[0]}")/home-isolate.sh"  # HOME is a scratch directory
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root" || exit 2
[ "$(uname -s)" = "Darwin" ] || { echo "gui-session-check: SKIP (not macOS)"; exit 0; }
out="${1:-/tmp/ideil-gui-smoke.$(basename "$root")}"
work="$(mktemp -d /tmp/ideil-session-check.XXXXXX)"
mkdir -p "$work/proj"
printf 'def a := 1\n' > "$work/proj/A.lean"
printf 'def b1 := 1\ndef b2 := 2\ndef b3 := 3\n' > "$work/proj/B.lean"
sessions="$work/sessions"
envs="IDEIL_CHROME=on IDEIL_ENGINE=off IDEIL_SESSION=$sessions"
# fail <output> <what>: print the output and `gui-session-check: FAIL (<what>)`, then exit 1.
fail() { echo "$1"; echo "gui-session-check: FAIL ($2)"; exit 1; }
# check_file: find the session file in $sessions and succeed (status 0) only when it records two
# tabs, the infoview on and a sidebar width of 252 points; otherwise print the file and return 1.
check_file() {
  f="$(ls "$sessions"/* 2>/dev/null | head -1)"
  [ -n "$f" ] || { echo "no session file in $sessions"; return 1; }
  n="$(grep -c '^tab = ' "$f")"
  grep -q '^infoview = on$' "$f" && grep -q '^sidebarWidthPt = 252$' "$f" && [ "$n" = 2 ] && return 0
  echo "session file $f:"; cat "$f"; return 1
}
r1="$(GUI_DRIVE_OUT="$out" GUI_DRIVE_WORK="$work" GUI_DRIVE_TIMEOUT="${GUI_SMOKE_TIMEOUT:-60}" \
  GUI_DRIVE_ENV="$envs" bash scripts/gui-drive.sh tests/gui/session_mouse_1.txt "$work/proj")" || fail "$r1" "run 1 exit"
echo "$r1" | grep -q "^shot missing" && fail "$r1" "run 1 shot"
c1="$(check_file)" || fail "$r1"$'\n'"$c1" "run 1 session file"
r2="$(GUI_DRIVE_OUT="$out" GUI_DRIVE_WORK="$work" GUI_DRIVE_TIMEOUT="${GUI_SMOKE_TIMEOUT:-60}" \
  GUI_DRIVE_ENV="$envs" bash scripts/gui-drive.sh tests/gui/session_mouse_2.txt "$work/proj")" || fail "$r2" "run 2 exit"
echo "$r2" | grep -q "^shot missing" && fail "$r2" "run 2 shot"
c2="$(check_file)" || fail "$r2"$'\n'"$c2" "run 2 session file (B reopened)"
echo "$r1"
echo "$r2"
rm -rf "$work"
echo "gui-session-check: PASS"
exit 0
