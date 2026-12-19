#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# IDEiL smoke test on the Mac, one command for a human:
#
#   bash scripts/mac-smoke.sh
#
# Steps, each timed: environment check (elan, Lean 4.36.0, node, python deps, the Metal framework),
# `lake build --wfail`, the TUI for 3 s under the harness (prints its status bar),
# scripts/gui-smoke.sh (the GUI window), scripts/bundle-app.sh --test
# (the test bundle dist/test/IDEiL-CAD.app opened on a file twice; it must also ship the supervised engine's worker
# `ideil-engine`), and scripts/mathlib-check.sh --reuse-preflight when /tmp/ideil-preflight-mathlib exists.
# Ends with a PASS/FAIL/SKIP table. Exit code = number of FAILs.
#
# Parts (docs/design/testing.md): `--part free` runs the steps that need no GUI
# lock (environment, build, TUI, mathlib-check), `--part locked` the others (gui-smoke, the bundle test,
# lights-check, the live-resize check, the uncovered-window check, the bundled worker); the default `all` runs both and takes the GUI
# lock (scripts/gui-lock.sh) only around the steps that activate an app or show a window (bundle test,
# lights-check, live resize, the uncovered window). gui-smoke
# and the bundle test are not run again when they passed on this tree state (scripts/tree-stamp.sh): the
# row says `PASS (reused ...)`; MAC_SMOKE_FORCE=1 runs them anyway; MAC_SMOKE_GIVEN_gui_smoke /
# MAC_SMOKE_GIVEN_bundle_test="PASS|FAIL <log>" (scripts/accept.sh) give the result of this run's own check. mathlib-check holds
# /tmp/ideil-mathlib.lock (the shared /tmp/ideil-preflight-mathlib project, one run at a time).
# The row `bundle ships ideil-engine` passes only when the bundle test passed (run here, or given as PASS):
# a bundle test that failed may have stopped before its worker step.
# Usage: bash scripts/mac-smoke.sh [--part all|free|locked] | --selftest
#   --selftest  the rows a given or reused bundle test leads to, on made-up results (runs no check)
# Full logs: $MAC_SMOKE_LOG (default /tmp/ideil-mac-smoke.<checkout name>). mathlib-check writes
# its screen dumps under .lake/mathlib-check/shots.
# Shell, not Lean: it is the suite runner that chains lake, the harness, the other scripts and the
# built app, and it must work when a build is broken.
set -u
source "$(dirname "${BASH_SOURCE[0]}")/crashpad-off.sh"  # no crash dumps from test children
source "$(dirname "${BASH_SOURCE[0]}")/home-isolate.sh"  # HOME is a scratch directory
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT" || exit 99
# shellcheck disable=SC1091
source scripts/env.sh
PART=all
[ "${1:-}" = --part ] && { PART="${2:-}"; case "$PART" in all|free|locked) ;; *) echo "mac-smoke: --part all|free|locked" >&2; exit 99 ;; esac; }
[ "${1:-}" = --selftest ] && PART=selftest
LOG="${MAC_SMOKE_LOG:-/tmp/ideil-mac-smoke.$(basename "$ROOT")}"
mkdir -p "$LOG"
H=(node "$ROOT/tests/harness/cli.mjs")
ML_DIR=/tmp/ideil-preflight-mathlib

NAMES=(); RESULTS=(); SECS=(); NOTES=()
FAILS=0
# now: print the current time in seconds since the epoch (fractional when python3 is there).
now() { python3 -c 'import time; print("%.1f" % time.time())' 2>/dev/null || date +%s; }
record() {  # name result secs note
  NAMES+=("$1"); RESULTS+=("$2"); SECS+=("$3"); NOTES+=("$4")
  [ "$2" = FAIL ] && FAILS=$((FAILS + 1))
  printf '   -> %s %s (%s s) %s\n' "$2" "$1" "$3" "$4"
}
# elapsed <start>: print the seconds from <start> (a value of `now`) to now, one decimal, or `?`.
elapsed() { python3 -c "import sys; print('%.1f' % (float(sys.argv[2]) - float(sys.argv[1])))" "$1" "$(now)" 2>/dev/null || echo "?"; }
# have <command>: succeed when the command is on PATH.
have() { command -v "$1" >/dev/null 2>&1; }
# section <title...>: print a blank line and `== <title>`.
section() { printf '\n== %s\n' "$*"; }

# free / locked: succeed when this run includes the lock-free / the locked steps.
free() { [ "$PART" = all ] || [ "$PART" = free ]; }
locked() { [ "$PART" = all ] || [ "$PART" = locked ]; }
if free; then
# ------------------------------------------------------------------ 1. environment
section "environment"
t0=$(now); envbad=(); envwarn=()
have elan && echo "   elan: $(elan --version 2>&1 | head -1)" || envbad+=("elan missing (curl https://elan.lean-lang.org/elan-init.sh -sSf | sh)")
if have lean; then
  v="$("$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" --version 2>&1)"; echo "   lean: $v"
  case "$v" in *"4.36.0"*) ;; *) envbad+=("lean is not 4.36.0 (elan toolchain install leanprover/lean4:v4.36.0)") ;; esac
  pfx="$("$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" --print-prefix 2>/dev/null)"
  [ -x "$pfx/bin/con-leche" ] || envwarn+=("toolchain lacks bin/con-leche (check badge reads unavailable)")
else envbad+=("lean not on PATH"); fi
have lake || envbad+=("lake not on PATH")
have node && echo "   node: $(node --version)" || envbad+=("node missing (brew install node@22)")
if have python3; then
  echo "   python3: $(python3 --version 2>&1)"
  python3 -c "import pexpect, pyte" 2>/dev/null || envbad+=("python deps: pip3 install --user --break-system-packages pexpect pyte")
else envbad+=("python3 missing"); fi
[ -d tests/harness/node_modules/node-pty ] || envbad+=("harness deps: (cd tests/harness && npm install), or scripts/bootstrap.sh")
NODE_PATH="$(npm root -g 2>/dev/null)" node -e "require('playwright')" 2>/dev/null || envwarn+=("playwright not resolvable (harness screenshots only; text dumps still work)")
sdk="$(xcrun --show-sdk-path 2>/dev/null)"
[ -d "$sdk/System/Library/Frameworks/Metal.framework" ] && echo "   SDK: $sdk (Metal, AppKit)" || envbad+=("no macOS SDK with Metal (xcode-select --install)")
have timeout || have gtimeout || envwarn+=("no timeout/gtimeout (brew install coreutils); qa.sh runs unbounded")
for w in "${envwarn[@]+"${envwarn[@]}"}"; do echo "   WARN $w"; done
for b in "${envbad[@]+"${envbad[@]}"}"; do echo "   MISSING $b"; done
if [ "${#envbad[@]}" -eq 0 ]; then record environment PASS "$(elapsed "$t0")" "${#envwarn[@]} warnings"
else record environment FAIL "$(elapsed "$t0")" "${#envbad[@]} missing"; fi

# ------------------------------------------------------------------ 2. build
section "lake build --wfail"
t0=$(now)
if "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail >"$LOG/build.log" 2>&1 && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail ideil-engine >>"$LOG/build.log" 2>&1; then
  record "lake build --wfail" PASS "$(elapsed "$t0")" "$(grep 'Build completed' "$LOG/build.log" | head -1)"
else
  tail -20 "$LOG/build.log"
  record "lake build --wfail" FAIL "$(elapsed "$t0")" "see $LOG/build.log"
fi

# ------------------------------------------------------------------ 3. TUI under the harness
section "TUI for 3 s under the harness"
t0=$(now)
if [ -x .lake/build/bin/ideil ]; then
  work="$(mktemp -d /tmp/ideil-smoke.XXXXXX)"
  sed '/^#eval/d' tests/fixtures/ok.lean >"$work/ok.lean"   # no #eval: the embedded engine is used
  "${H[@]}" start --cols 120 --rows 30 --no-browser --env IDEIL_RECOVERY=off -- \
    ./.lake/build/bin/ideil "$work/ok.lean" >"$LOG/tui.log" 2>&1
  sleep 3
  "${H[@]}" text --plain >"$LOG/tui-screen.txt" 2>>"$LOG/tui.log"
  "${H[@]}" status >>"$LOG/tui.log" 2>&1
  bar="$(grep 'IDEiL  ' "$LOG/tui-screen.txt" | tail -1 | sed 's/[[:space:]]*$//')"
  alive=1; grep -q '"exited": *{' "$LOG/tui.log" && alive=0
  "${H[@]}" key C-q >/dev/null 2>&1; "${H[@]}" stop >/dev/null 2>&1
  rm -rf "$work"
  echo "   status bar: $bar"
  if [ -n "$bar" ] && [ "$alive" = 1 ]; then
    case "$bar" in *"idle"*) record "TUI 3 s (harness)" PASS "$(elapsed "$t0")" "engine idle" ;;
                   *) record "TUI 3 s (harness)" PASS "$(elapsed "$t0")" "status bar drawn, engine not idle yet" ;; esac
  else
    cat "$LOG/tui-screen.txt" 2>/dev/null | tail -5
    record "TUI 3 s (harness)" FAIL "$(elapsed "$t0")" "no status bar or app exited; see $LOG/tui.log"
  fi
else
  record "TUI 3 s (harness)" FAIL "$(elapsed "$t0")" "no .lake/build/bin/ideil"
fi

fi  # free
# ------------------------------------------------------------------ 4-6. GUI, bundle, app
step() {  # name logfile command...; PASS on exit 0, SKIP on exit SKIP_RC (if set). TAIL: lines echoed; KEY: regex for the note
  local name=$1 log=$2; shift 2
  section "$name"
  local t0; t0=$(now)
  if "$@" >"$log" 2>&1; then rc=0; else rc=$?; fi
  tail -"${TAIL:-4}" "$log" | sed 's/^/   /'
  local note=""; [ -n "${KEY:-}" ] && note="$(grep -E "$KEY" "$log" | tail -1 | cut -c1-70)"
  if [ "$rc" -eq 0 ]; then record "$name" PASS "$(elapsed "$t0")" "$note"
  elif [ -n "${SKIP_RC:-}" ] && [ "$rc" -eq "$SKIP_RC" ]; then record "$name" SKIP "$(elapsed "$t0")" "$note"
  else record "$name" FAIL "$(elapsed "$t0")" "exit $rc; see $log"; fi
}
# reuse <check> <name>: record a PASS row for a check that passed on this tree state (scripts/tree-stamp.sh);
# fails (status 1) when there is no fresh stamp or MAC_SMOKE_FORCE=1.
reuse() {
  local st given
  # scripts/accept.sh ran the check in this run already: MAC_SMOKE_GIVEN_<check>="PASS|FAIL <log>"
  given="$(eval echo "\${MAC_SMOKE_GIVEN_${1//-/_}:-}")"
  if [ -n "$given" ]; then
    section "$2"; echo "   given by the caller: ${given#* } (${given%% *})"
    record "$2" "${given%% *}" 0 "this accept.sh run: ${given#* }"; return 0
  fi
  [ "${MAC_SMOKE_FORCE:-0}" = 1 ] && return 1
  st="$(bash scripts/tree-stamp.sh fresh "$1")" || return 1
  section "$2"; echo "   reused: $1 passed on this tree state at $st"
  record "$2" PASS 0 "reused (passed $st)"
}
# last_passed: succeed when the row recorded last is a PASS.
last_passed() { [ "${#RESULTS[@]}" -gt 0 ] && [ "${RESULTS[${#RESULTS[@]}-1]}" = PASS ]; }
# reuse_bundle: the bundle test's row from a given or reused result; status 0 when it passed, 1 when it
# was given but did not pass (it may have stopped before its worker step), 2 when it must run here.
reuse_bundle() { reuse bundle-test "bundle-app --test (the test bundle)" || return 2; last_passed; }
# mac_selftest: a bundle test given as PASS, given as FAIL, and neither given nor reused; the bundle is
# taken as tested (the worker row's condition) only for the PASS. Exit 0 iff every case holds.
mac_selftest() {
  local bad=0 c want got
  for c in "PASS 1" "FAIL 0" "- 0"; do
    want="${c#* }"; bundled=0; NAMES=(); RESULTS=(); SECS=(); NOTES=()
    if [ "${c%% *}" = - ]; then unset MAC_SMOKE_GIVEN_bundle_test
    else MAC_SMOKE_GIVEN_bundle_test="${c%% *} /nonexistent/bundle-test.log"; fi
    MAC_SMOKE_FORCE=1 reuse_bundle >/dev/null; got=$?
    [ "$got" = 0 ] && got=1 || got=0
    [ "$got" = "$want" ] || { echo "mac-smoke selftest: given '${c%% *}': bundle tested $got, want $want"; bad=1; }
  done
  unset MAC_SMOKE_GIVEN_bundle_test
  echo "mac-smoke selftest: $([ $bad = 0 ] && echo PASS || echo FAIL)"
  return $bad
}
[ "$PART" = selftest ] && { mac_selftest; exit $?; }
lock=(bash scripts/gui-lock.sh run --why "mac-smoke ($ROOT)")
if locked; then
reuse gui-smoke "gui-smoke (the GUI window)" ||
  TAIL=1 KEY='^gui-smoke' step "gui-smoke (the GUI window)" "$LOG/gui.log" bash scripts/gui-smoke.sh
# a given or reused bundle test counts as tested only when it passed
reuse_bundle; rb=$?
if [ "$rb" != 2 ]; then bundled=0; [ "$rb" = 0 ] && bundled=1; else
  TAIL=4 KEY='^bundle-app' step "bundle-app --test (the test bundle)" "$LOG/bundle.log" bash scripts/bundle-app.sh --test
  bundled=0; grep -q 'worker: PASS' "$LOG/bundle.log" && bundled=1
fi
# the traffic lights (in-process presses + AXPress on the pinned pid) and short
# presses through AppKit (in-process, nothing posted to the system: docs/QA-GUI.md "Safety")
TAIL=2 KEY='^lights-check' step "lights-check (traffic lights, AX)" "$LOG/lights.log" "${lock[@]}" bash tests/gui/mac_lights_check.sh tests/fixtures/ok.lean
# AppKit's live resize from all eight zones, the title row's window drag, the
# frame pacing during a drag and the frames shown during drags, zoom and full screen (in-process presses)
TAIL=8 KEY='^pacing: (OK|FAIL)' step "live-resize (8 zones, pacing)" "$LOG/live-resize.log" "${lock[@]}" bash tests/gui/live_resize_check.sh 8
# the Metal layer: untagged, and a window uncovered shows the frame drawn while it was covered
TAIL=1 SKIP_RC=3 KEY='^uncover: (PASS|FAIL|SKIP)' step "uncover (Metal layer, covered window)" "$LOG/uncover.log" "${lock[@]}" bash tests/gui/uncover_check.sh
# the supervised engine (the default) needs its worker inside the bundle
section "bundle ships ideil-engine"
tb="dist/test/$(python3 -I scripts/app_identity.py get bundle)"  # the test bundle
if [ -x "$tb/Contents/MacOS/ideil-engine" ] && [ "$bundled" = 1 ]; then
  record "bundle ships ideil-engine" PASS 0 "Contents/MacOS/ideil-engine"
else
  record "bundle ships ideil-engine" FAIL 0 "no worker in $tb/Contents/MacOS (or its test failed)"
fi

fi  # locked
# ------------------------------------------------------------------ 7. Mathlib
if ! free; then :
elif [ -d "$ML_DIR" ] && [ -f "$ML_DIR/lake-manifest.json" ]; then
  TAIL=6 KEY='MATHLIB CHECK' step "mathlib-check --reuse-preflight" "$LOG/mathlib.log" \
    env IDEIL_GUI_LOCK_DIR=/tmp/ideil-mathlib.lock bash scripts/gui-lock.sh run --why "mathlib-check ($ROOT)" \
    bash scripts/mathlib-check.sh --reuse-preflight
else
  section "mathlib-check --reuse-preflight"
  echo "   $ML_DIR not found (it lives in /tmp and is gone after a reboot). Create it with"
  echo "   scripts/preflight.sh (about 5 GB download, a few minutes), or run the fresh-project"
  echo "   variant directly: bash scripts/mathlib-check.sh   (creates /tmp/ideil-mathlib-check)"
  record "mathlib-check --reuse-preflight" SKIP 0 "no $ML_DIR"
fi

# ------------------------------------------------------------------ summary
section "mac-smoke summary ($(date '+%Y-%m-%d %H:%M'), $(uname -m), logs in $LOG)"
printf '| %-31s | %-6s | %7s | %s\n' step result seconds note
printf '|%s|%s|%s|%s\n' "---------------------------------" "--------" "---------" "------"
for i in "${!NAMES[@]}"; do
  printf '| %-31s | %-6s | %7s | %s\n' "${NAMES[$i]}" "${RESULTS[$i]}" "${SECS[$i]}" "${NOTES[$i]}"
done
if [ "$FAILS" -eq 0 ]; then echo "MAC SMOKE PASS"; else echo "MAC SMOKE FAIL ($FAILS failed)"; fi
exit "$FAILS"
