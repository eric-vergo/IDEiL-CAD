#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# The whole acceptance of this checkout, in the fastest valid order (parallel tests,
# docs/design/testing.md); what a developer runs before landing a change:
# Two builds of one tree (docs/design/product-build.md): every suite runs on the test build
# (ideil, ideil-gui, the test bundle dist/test/IDEiL-CAD.app), which honours the test hooks; the product
# (ideil-product, ideil-gui-product, dist/IDEiL-CAD.app) is checked statically and with one launch. The
# bundle's name is the app's (scripts/app_identity.py get bundle).
#   1. build: every target once (lake build --wfail, the three test executables, ideil-gui, ideil-engine,
#      the product's ideil-product and ideil-gui-product);
#   2. lock-free, all at once (scripts/par.py): qa.sh (all stages but pty and docs), the pty suite
#      (tests/pty/run_par.py), the engine suite (tests/engine/run.sh), docs-build + the manual's step of a
#      release in phase A's sandbox (tests/build/phase_a_manual.sh) + the assembly of both bundles, gui-smoke and gui-regress (background GUI instances: never active, off-screen), native-view
#      (the native view's own suite, tests/gui/native_view.sh, a hidden window), mac-smoke's
#      lock-free part (environment, TUI, mathlib-check);
#   2b. the parity gate (scripts/parity.sh, after the lock-free checks: their load is not in its figures);
#      th-provenance: the theme designer's paint provenance on every preset (LeanTests/ThProv.lean, its
#      timing check on the quiet machine);
#      product-static: the product bundle holds no test hook (scripts/product-check.sh static);
#      provenance: both bundles match their build manifests, no home path in a shipped binary, the bundled
#      manual's Source links at the build commit (scripts/bundle-app.sh --provenance-only);
#      verify-build: Verify This Build on both fresh bundles (`ideil --verify-build`, the terminal editor
#      beside each app) and on changed copies of a test app (tests/build/verify-build.sh);
#   3. the short locked tail under the GUI lock /tmp/ideil-gui.lock (scripts/gui-lock.sh): bundle-app's
#      two launches of the test bundle, product-launch (the product with every hook set: none honoured,
#      quit by pid), mac-menu-check, mac-smoke's locked part (lights-check; gui-smoke and the bundle test
#      are reused from 2), idle-cpu, pace (tests/gui/pace_check.sh: the display link's pace of a hidden
#      instance, under the timing lock), flicker (tests/gui/flicker_check.sh: real drags of the product's
#      window edge recorded and measured; SKIPPED with the reason without a display or the Screen
#      Recording permission): the checks that activate an app or need its visible window;
#   4. the crash-dump check of the whole run, and the home guard (scripts/home_guard.py): the real
#      ~/.config/ideil-cad, ~/.config/ideil and ~/Library/*/*ideil* must be exactly as before the run (names, sizes, mtimes,
#      hashes). Every check runs with HOME a scratch directory (scripts/home-isolate.sh).
# Then one table: check, result, seconds, crash dumps that appeared while it ran, its summary line and log.
# A check this run wants that cannot run (the build failed; no bundle of this tree because docs-bundle failed)
# gets a row SKIPPED with the reason, and the last line counts it as not passed: ACCEPT PASS only when every
# wanted check ran and passed.
# The user's watch toggle (scripts/watch.sh, off by default) shows one GUI suite on the display;
# its row then starts with `(watched)` (or `(watch slot busy: hidden)`), and a retry of a failed check here
# runs hidden (IDEIL_WATCH=off). A check that failed runs once more alone (scripts/retry_rule.py): its row is
# RETRIED, a counted pass, only when scripts/timing-bound.txt marks it, and FLAKY, not a pass, otherwise.
# A check that passed on exactly this tree state (scripts/tree-stamp.sh: tree, diff, untracked files,
# binaries) is not run again: its row says `PASS (reused <time>)`; --force runs everything.
# Usage: bash scripts/accept.sh [--force] [--serial] [--no-mac] [--no-engine] [--only CHECK,...] | --selftest
#   --serial  every check one after the other, each suite serial (for debugging)
#   --no-mac  leave out the bundles, the product checks, mac-menu-check, mac-smoke and idle-cpu (non-GUI
#             packages)
#   --no-engine  leave out tests/engine/run.sh
#   --only    run just these checks (names as in the table); the checks that run on the bundles (product-static,
#             provenance, verify-build, product-launch, menu-check, mac-locked, idle-cpu, pace, flicker) need docs-bundle
#             in the same selection, or the run stops up front with status 2
#   --selftest  the rows of skipped checks and the last line, on made-up rows, and the stop when the pinned
#             toolchain is missing (runs no check)
# Environment: IDEIL_TEST_JOBS (workers per suite; default min(8, cores / 3)), IDEIL_MATHLIB_DIR (default
# /tmp/ideil-preflight-mathlib when it exists), IDEIL_GUI_LOCK_WAIT (seconds to wait for the lock).
# Logs: .lake/accept/<date-time>/ (.lake/accept/latest links the last run).
# Exit status: 0 when every wanted check ran and passed, 1 when any failed or was skipped (the table names
# it and its log) or when the pinned toolchain is missing (scripts/env.sh: no check runs), 2 on a bad
# argument; --selftest: 0 when its cases pass.
# Shell, not Lean: it is the suite runner around lake and the other test runners.
set -u
source "$(dirname "${BASH_SOURCE[0]}")/crashpad-off.sh"  # no crash dumps from test children
source "$(dirname "${BASH_SOURCE[0]}")/home-isolate.sh"  # HOME is a scratch directory
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root" || exit 2
# shellcheck source=env.sh
source "$root/scripts/env.sh" || {
  echo "accept: FAIL (the pinned toolchain is missing; scripts/env.sh)"
  echo "ACCEPT FAIL (the pinned toolchain is missing: no check ran)"; exit 1; }
# the bundle's folder name, IDEiL-CAD.app (Ideil/Core/AppIdentity.lean)
app_bundle="$(python3 -I scripts/app_identity.py get bundle)" || {
  echo "ACCEPT FAIL (the app's identity cannot be read: scripts/app_identity.py)"; exit 1; }
force=0; serial=0; mac=1; engine=1; only=""; selftest=0
while [ $# -gt 0 ]; do
  case "$1" in
    --force) force=1 ;; --serial) serial=1 ;; --no-mac) mac=0 ;; --no-engine) engine=0 ;;
    --only) only=",$2,"; shift ;;
    --selftest) selftest=1 ;;
    -h|--help) sed -n '5,/^# Shell, not Lean/p' "$0"; exit 0 ;;
    *) echo "accept: unknown argument $1 (--help)" >&2; exit 2 ;;
  esac
  shift
done

NAMES=(); RES=(); SECS=(); NOTE=(); LOGS=(); T_A=(); T_B=()
# row <name> <result> <secs> <note> <log> <start> <end>: one line of the final table.
row() { NAMES+=("$1"); RES+=("$2"); SECS+=("$3"); NOTE+=("$4"); LOGS+=("$5"); T_A+=("$6"); T_B+=("$7"); }
# want <check>: succeed when the check is part of this run (--only, --no-mac, --no-engine).
want() {
  [ -n "$only" ] && { case "$only" in *",$1,"*) ;; *) return 1 ;; esac; }
  case "$1" in engine) [ "$engine" = 1 ] ;; bundle|bundle-test|menu-check|mac-free|mac-locked|idle-cpu|pace|flicker|parity|product-static|product-launch|provenance|verify-build) [ "$mac" = 1 ] ;; *) return 0 ;; esac
}
# skip <why> <check...>: a SKIPPED row, with the reason, for each check this run wants but cannot run.
skip() {
  local why=$1 c; shift
  for c in "$@"; do want "$c" && row "$c" SKIPPED 0 "($why)" "-" 0 0; done
  return 0
}
# The checks that need a bundle of this tree (docs-bundle's), and the locked tail's.
BUNDLE_CHECKS=(product-static provenance verify-build)
TAIL_CHECKS=(bundle-test product-launch menu-check mac-locked idle-cpu pace flicker)
# only_needs_bundles: with --only, name the wanted checks that run on the bundles docs-bundle builds (the product and
# test bundles in dist/) when docs-bundle is not in the selection; prints them space-separated, nothing when none.
# The bundle test builds its own test bundle and is not one of them.
only_needs_bundles() {
  local c out=""
  [ -n "$only" ] || return 0
  case "$only" in *",docs-bundle,"*) return 0 ;; esac
  for c in "${BUNDLE_CHECKS[@]}" "${TAIL_CHECKS[@]}"; do
    [ "$c" = bundle-test ] && continue
    want "$c" && out="$out${out:+ }$c"
  done
  echo "$out"
}
# check_only_bundles: stop with the precondition status (2) and the way out when the selection needs the bundles
# and does not build them.
check_only_bundles() {
  local need; need="$(only_needs_bundles)"
  [ -z "$need" ] && return 0
  local sel="${only#,}"; sel="${sel%,}"
  echo "accept: --only $sel: $need need the product and test bundles that the docs-bundle check builds;" >&2
  echo "accept: add it to the selection (--only docs-bundle,$sel); a bundle left in dist/ by an earlier run is not reused, as nothing shows it matches this tree" >&2
  return 2
}
# verdict: the last line; a SKIPPED or FLAKY row counts as not passed, a RETRIED row (a timing-bound check that
# passed alone, scripts/retry_rule.py) as passed and counted. Exit status 0 only for ACCEPT PASS.
verdict() {
  local f=() k=() y=() r=() i
  for i in "${!NAMES[@]}"; do
    case "${RES[$i]}" in FAIL) f+=("${NAMES[$i]}") ;; SKIPPED) k+=("${NAMES[$i]}") ;; FLAKY) y+=("${NAMES[$i]}") ;;
      RETRIED) r+=("${NAMES[$i]}") ;; esac
  done
  local rn=""; [ ${#r[@]} -gt 0 ] && rn="; ${#r[@]} retried (${r[*]})"
  if [ ${#f[@]} -eq 0 ] && [ ${#k[@]} -eq 0 ] && [ ${#y[@]} -eq 0 ]; then echo "ACCEPT PASS (${#NAMES[@]} checks$rn)"; return 0; fi
  local yn=""; [ ${#y[@]} -gt 0 ] && yn=", ${#y[@]} flaky (${y[*]})"
  echo "ACCEPT FAIL ($(( ${#f[@]} + ${#k[@]} + ${#y[@]} )) of ${#NAMES[@]} checks not passed: ${#f[@]} failed${f[*]:+ (${f[*]})}, ${#k[@]} skipped${k[*]:+ (${k[*]})}$yn$rn)"
  return 1
}
# handover: set `bl`, `bt` and `given`, the shell text that hands mac-smoke this run's gui-smoke and bundle
# test results (phase 2 above, the tail's bundle-test before it, or their reused rows). The bundle test's
# result is handed over only when this run has one; otherwise mac-smoke decides (its own stamp, or a run).
handover() {
  local i c
  given=""; for i in "${!NAMES[@]}"; do [ "${NAMES[$i]}" = gui-smoke ] && given="MAC_SMOKE_GIVEN_gui_smoke=$(printf %q "${RES[$i]} ${LOGS[$i]}") "; done
  bl="$L/tail/bundle-test.log"; bt=""
  for c in ${tail[@]+"${tail[@]}"}; do [ "$c" = bundle-test ] && bt="if grep -q 'worker: PASS' $(printf %q "$bl"); then bt=PASS; else bt=FAIL; fi;"; done
  for i in "${!NAMES[@]}"; do [ "${NAMES[$i]}" = bundle-test ] && bt="bt=PASS; bl=$(printf %q "${LOGS[$i]}");"; done  # reused
  [ -n "$bt" ] && given="${given}MAC_SMOKE_GIVEN_bundle_test=\"\$bt \$bl\" "
  return 0
}
# accept_selftest: made-up rows through skip, verdict and handover; exit 0 iff each case gives the expected line.
accept_selftest() {
  local bad=0 got
  # expect_verdict <case> <status> <line>: the verdict of the rows so far, then clear them
  expect_verdict() {
    local st; got="$(verdict)"; st=$?
    if [ "$st" != "$2" ] || [ "$got" != "$3" ]; then
      echo "accept selftest: $1: got '$got' (exit $st), want '$3' (exit $2)"; bad=1
    fi
    NAMES=(); RES=(); SECS=(); NOTE=(); LOGS=(); T_A=(); T_B=()
  }
  row build PASS 1 "" - 0 0; row qa PASS 1 "" - 0 0
  expect_verdict "all passed" 0 "ACCEPT PASS (2 checks)"
  # a timing-bound check that passed alone is a counted pass; any other check that passed only alone is FLAKY
  row build PASS 1 "" - 0 0; row idle-cpu RETRIED 1 "" - 0 0
  expect_verdict "retried" 0 "ACCEPT PASS (2 checks; 1 retried (idle-cpu))"
  row build PASS 1 "" - 0 0; row gui-smoke FLAKY 1 "" - 0 0; row idle-cpu RETRIED 1 "" - 0 0
  expect_verdict "flaky" 1 "ACCEPT FAIL (1 of 3 checks not passed: 0 failed, 0 skipped, 1 flaky (gui-smoke); 1 retried (idle-cpu))"
  row build PASS 1 "" - 0 0; row docs-bundle FAIL 1 "" - 0 0
  skip "docs-bundle failed: no bundle of this tree" "${BUNDLE_CHECKS[@]}" "${TAIL_CHECKS[@]}"
  [ "${#NAMES[@]}" = 12 ] && [ "${NOTE[2]}" = "(docs-bundle failed: no bundle of this tree)" ] \
    || { echo "accept selftest: docs-bundle failed: ${#NAMES[@]} rows (${NAMES[*]}), want 12"; bad=1; }
  expect_verdict "docs-bundle failed" 1 "ACCEPT FAIL (11 of 12 checks not passed: 1 failed (docs-bundle), 10 skipped (product-static provenance verify-build bundle-test product-launch menu-check mac-locked idle-cpu pace flicker))"
  # the flicker check without a display or the Screen Recording permission: its reason in a SKIPPED row
  row build PASS 1 "" - 0 0; skip "no Screen Recording permission for this terminal" flicker
  expect_verdict "flicker unable" 1 "ACCEPT FAIL (1 of 2 checks not passed: 0 failed, 1 skipped (flicker))"
  row build PASS 1 "" - 0 0; skip "the build failed" idle-cpu
  expect_verdict "only skipped" 1 "ACCEPT FAIL (1 of 2 checks not passed: 0 failed, 1 skipped (idle-cpu))"
  # a check this run does not want gets no row: --no-mac leaves the bundle checks out
  mac=0; row build PASS 1 "" - 0 0; skip "the build failed" "${BUNDLE_CHECKS[@]}" "${TAIL_CHECKS[@]}"
  expect_verdict "--no-mac" 0 "ACCEPT PASS (1 checks)"
  mac=1; only=",qa,"; skip "the build failed" qa pty engine
  expect_verdict "--only qa" 1 "ACCEPT FAIL (1 of 1 checks not passed: 0 failed, 1 skipped (qa))"
  only=""
  # --only on a bundle check without docs-bundle: refused up front with the way out (status 2); with docs-bundle,
  # or on a check that needs no bundle, accepted
  for c in mac-locked flicker; do
    only=",$c,"; got="$(check_only_bundles 2>&1)"; local st=$?
    case "$st|$got" in
      "2|accept: --only $c: $c need"*"--only docs-bundle,$c)"*) ;;
      *) echo "accept selftest: --only $c: exit $st, got '$got'"; bad=1 ;;
    esac
  done
  only=",docs-bundle,mac-locked,"; check_only_bundles >/dev/null 2>&1 || { echo "accept selftest: --only docs-bundle,mac-locked refused"; bad=1; }
  only=",qa,bundle-test,"; check_only_bundles >/dev/null 2>&1 || { echo "accept selftest: --only qa,bundle-test refused"; bad=1; }
  only=""; check_only_bundles >/dev/null 2>&1 || { echo "accept selftest: no --only refused"; bad=1; }
  # the bundle test's result goes to mac-smoke only when this run has one: in the tail, or reused
  local L=/x tail=(mac-locked) given bt bl
  handover
  [ -z "$given" ] && [ -z "$bt" ] || { echo "accept selftest: --only mac-locked handed over '$given'"; bad=1; }
  tail=(bundle-test mac-locked); handover
  case "$given|$bt" in
    "MAC_SMOKE_GIVEN_bundle_test=\"\$bt \$bl\" |if grep -q 'worker: PASS' /x/tail/bundle-test.log;"*) ;;
    *) echo "accept selftest: with bundle-test in the tail: given '$given', bt '$bt'"; bad=1 ;;
  esac
  tail=(mac-locked); row bundle-test PASS 0 "reused" /r/bt.log 0 0; handover
  [ "$bt" = "bt=PASS; bl=/r/bt.log;" ] || { echo "accept selftest: a reused bundle test: bt '$bt'"; bad=1; }
  NAMES=(); RES=(); SECS=(); NOTE=(); LOGS=(); T_A=(); T_B=()
  # the pinned toolchain missing (an empty elan folder): the run stops before its arguments are
  # read, with the FAIL line and status 1 (--help, which would print the usage and exit 0, never
  # runs a check either way)
  local noelan; noelan="$(mktemp -d "${TMPDIR:-/tmp}/accept-noelan.XXXXXX")"
  got="$(ELAN_HOME="$noelan" bash "$root/scripts/accept.sh" --help 2>/dev/null)"; local st=$?
  rm -rf "$noelan"
  case "$st|$got" in
    "1|accept: FAIL (the pinned toolchain is missing; scripts/env.sh)"*) ;;
    *) echo "accept selftest: missing toolchain: exit $st, got '${got%%$'\n'*}'"; bad=1 ;;
  esac
  echo "accept selftest: $([ $bad = 0 ] && echo PASS || echo FAIL)"
  return $bad
}
if [ "$selftest" = 1 ]; then accept_selftest; exit $?; fi
check_only_bundles || exit 2
[ -z "${IDEIL_MATHLIB_DIR:-}" ] && [ -f /tmp/ideil-preflight-mathlib/lake-manifest.json ] && export IDEIL_MATHLIB_DIR=/tmp/ideil-preflight-mathlib
jobs="${IDEIL_TEST_JOBS:-$(python3 -c 'import os; print(max(1, min(8, (os.cpu_count() or 3) // 3)))')}"
[ "$serial" = 1 ] && jobs=1
export IDEIL_TEST_JOBS="$jobs"
stamp="$(date +%Y%m%d-%H%M%S)"; L="$root/.lake/accept/$stamp"; mkdir -p "$L"; ln -sfn "$stamp" "$root/.lake/accept/latest"
# the scratch homes of earlier runs whose holder is gone (never a live run's, never one without an holder record)
python3 -I scripts/home_isolate.py sweep >"$L/home-sweep.log" 2>&1
now() { python3 -c 'import time; print("%.1f" % time.time())'; }  # now: seconds since the epoch, one decimal
START=$(now)
bash scripts/crashdump-check.sh snapshot "$L/crashdump.before" >/dev/null; export IDEIL_CRASHDUMP_ROOT="$root"
python3 -I scripts/home_guard.py snapshot "$L/home.before" >"$L/home-guard.log" 2>&1
dirty=""; git diff --quiet HEAD 2>/dev/null || dirty=" + uncommitted changes"
echo "accept: $root at $(git rev-parse --short HEAD)$dirty; IDEIL_TEST_JOBS=$jobs; logs $L"

# reused <check>: succeed (and add its row) when <check> passed on this tree state and --force is off.
reused() {
  local st; [ "$force" = 1 ] && return 1
  st="$(bash scripts/tree-stamp.sh fresh "accept-$1")" || return 1
  row "$1" "PASS" 0 "reused: passed on this tree state at ${st% *}" "${st##* }" 0 0
}
# summary <check> <log>: the line of a suite's log that says how it went.
summary() {
  local pat
  case "$1" in
    qa) pat='^QA (PASS|FAIL)' ;; pty) pat='^(Ran [0-9]+ tests|OK|FAILED|pty: (RETRIED|FLAKY))' ;; engine) pat='^engine(:| tests:)' ;;
    docs-bundle) pat='^(docs-build:|phase-a-manual:|bundle-app:)' ;; gui-smoke) pat='^gui-smoke: (PASS|FAIL|FLAKY)' ;;
    gui-regress) pat='^gui-regress: (PASS|FAIL|FLAKY)|^golden: ' ;; mac-free|mac-locked) pat='^MAC SMOKE' ;;
    bundle-test) pat='^   (document|argv|worker):' ;; menu-check) pat='^mac-menu-check: (PASS|FAIL)' ;;
    idle-cpu) pat='^idle-cpu: ' ;; pace) pat='^pace-check: (PASS|FAIL|SKIP)' ;; flicker) pat='^flicker: (PASS|FAIL|SKIPPED)' ;; build) pat='Build completed|error' ;;
    native-view) pat='^native view: [0-9]+ passed' ;;
    trust-marker|trust-fsmonitor) pat='^app-flows: (PASS|FAIL)' ;;
    codesite) pat='^app-flows: (PASS|FAIL|codesite .* SKIP)' ;;
    parity) pat='^parity( gate)?: (PASS|FAIL)' ;;
    elan-default) pat='^elan-default: (PASS|FAIL|SKIP)' ;;
    product-static|product-launch) pat='^product-check: |^  [^ ].*(honoured|names the test hook|names the undocumented variable|links the)' ;;
    provenance) pat='^   provenance: |^   build-manifest: ' ;;
    verify-build) pat='^This build |^verify-build: ' ;;
    th-provenance) pat='^(gui stub|provenance timing): ' ;;
  esac
  grep -E "$pat" "$2" 2>/dev/null | sed 's/(exit 0; window shots .*/(shots in the log)/' | tail -3 | tr '\n' ' ' | cut -c1-150
}
# watchnote <log>: `(watched) ` when the suite ran watched (after a retry its first log did),
# `(watch slot busy: hidden) `, or nothing.
watchnote() {
  grep -q '^watch: watched ' "$1" 2>/dev/null && { printf '(watched) '; return; }
  grep -q '^watch: watched ' "${1%.log}.first.log" 2>/dev/null && { printf '(watched, then retried hidden) '; return; }
  grep -q '^watch: watch slot busy' "$1" 2>/dev/null && printf '(watch slot busy: hidden) '
}

# ------------------------------------------------------------------ 1. build
ta=$(now)
if "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail >"$L/build.log" 2>&1 && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail ideil-test ideil-gui-test ideil-engine-test ideil-gui ideil-engine ideil-engine-hooks ideil-features ideil-doc-check ideil-kernel-test ideil-rt-test ideil-interp-test ideil-product ideil-gui-product ideil-native-test >>"$L/build.log" 2>&1; then
  row build PASS "$(python3 -c "print(round($(now) - $ta))")" "$(summary build "$L/build.log")" "$L/build.log" "$ta" "$(now)"; built=1
else
  row build FAIL "$(python3 -c "print(round($(now) - $ta))")" "$(grep -m3 -E 'error' "$L/build.log" | tr '\n' ' ' | cut -c1-150)" "$L/build.log" "$ta" "$(now)"; built=0
fi

KEY="$(bash scripts/tree-stamp.sh key)"  # the state this run checks (a pass is stamped with it)
# ------------------------------------------------------------------ 2. lock-free, at once
P="$L/par"; mkdir -p "$P"; J="$P/jobs.tsv"; : >"$J"; free=()
# job <check> <cmd>: queue a lock-free check (unless excluded or reused).
job() { want "$1" || return 0; reused "$1" && return 0; printf '%s\tcd %q && %s\n' "$1" "$root" "$2" >>"$J"; free+=("$1"); }
ser=""; [ "$serial" = 1 ] && ser=" --serial"
if [ "$built" = 1 ]; then
  job qa "bash scripts/qa.sh --no-pty --no-docs --no-pace$ser"
  if [ "$serial" = 1 ]; then job pty "python3 -m unittest discover -s tests/pty -v"
  else job pty "python3 tests/pty/run_par.py --log-dir $(printf %q "$L/pty")"; fi
  job engine "bash tests/engine/run.sh$ser"
  # the product bundle (dist/) and the test bundle (dist/test/), which the bundle test and the menu check use
  if [ "$mac" = 1 ]; then job docs-bundle "bash scripts/docs-build.sh && bash tests/build/phase_a_manual.sh && bash scripts/bundle-app.sh && bash scripts/bundle-app.sh --flavour test"
  else job docs-bundle "bash scripts/docs-build.sh"; fi
  job gui-smoke "bash scripts/gui-smoke.sh $(printf %q "$L/gui-smoke")$ser"
  job gui-regress "bash scripts/gui-regress.sh $(printf %q "$L/gui-regress") --no-idle$ser"
  job native-view "bash tests/gui/native_view.sh"
  job mac-free "MAC_SMOKE_LOG=$(printf %q "$L/mac-free") bash scripts/mac-smoke.sh --part free"
  # workspace trust on its fixtures (tests/gui/app-flows.sh, hidden instances): the marker project restricted
  # (nothing of it runs: no marker, no .lake, no git call, no lake, git or worker process) and trusted (both markers
  # written); the core.fsmonitor repository restricted (no git call, the monitor never runs) and trusted (git runs,
  # its monitor still does not)
  job trust-marker "bash tests/gui/app-flows.sh $(printf %q "$L/trust-marker") trust"
  job trust-fsmonitor "bash tests/gui/app-flows.sh $(printf %q "$L/trust-fsmonitor") trust-fsmonitor"
  # the blueprint site generated from a project's build (tests/gui/app-flows.sh flow codesite, hidden
  # instances) on APFS clones of the shared test projects (/tmp/rok6, /tmp/noper5, /tmp/pnt7; a missing one is
  # skipped): generated, opened, the graph drawn when the site was generated (its first drawing with no script, its
  # pan and zoom keys, a neighbourhood, on PrimeNumberTheoremAnd the notice for one not drawn and `#node=` from the
  # group view), a node view, the ego view, the search box, a hover in a source excerpt, and on Rokicki freshness
  # after an edit and a build
  # with it the flow replay: the four states of a site's kernel replay (proved, forged, no checker, timed out)
  job codesite "bash tests/gui/app-flows.sh $(printf %q "$L/codesite") codesite replay"
  if [ ${#free[@]} -gt 0 ]; then
    echo "accept: lock-free checks at once: ${free[*]}"
    # the suites are coordinators: their own jobs take the machine-wide test slots (scripts/par.py)
    pj=(python3 -I scripts/par.py --logs "$P" --title accept --first pty,engine,gui-smoke,mac-free,qa --no-slot qa,pty,engine,gui-smoke,gui-regress)
    [ "$serial" = 1 ] && pj+=(--serial)
    IDEIL_QA_LOG_DIR="$L/qa" "${pj[@]}" "$J" >"$P/par.out" 2>&1
    # a check that failed while the others ran: once more, alone and hidden (scripts/retry_rule.py); its row is
    # RETRIED (a counted pass) only when scripts/timing-bound.txt marks it, FLAKY (not a pass) otherwise
    if [ "$serial" = 0 ]; then
      IDEIL_WATCH=off IDEIL_QA_LOG_DIR="$L/qa" python3 -I scripts/retry_rule.py rerun --runner accept --jobs "$J" --logs "$P" >"$P/retry.out" 2>&1
      cat "$P/retry.out"
    fi
  fi
else
  skip "the build failed" qa pty engine docs-bundle gui-smoke gui-regress mac-free trust-marker trust-fsmonitor codesite native-view
fi
# add_rows <dir> <checks...>: the table rows of finished par.py jobs (stamping each pass).
add_rows() {
  local d=$1; shift
  for c in "$@"; do
    local st secs log ta tb
    st="$(awk -F'\t' -v f="$c" '$1 == f { print $2 }' "$d/summary.tsv")"; secs="$(awk -F'\t' -v f="$c" '$1 == f { print $3 }' "$d/summary.tsv")"
    log="$d/$c.log"; tb="$(stat -f %m "$log" 2>/dev/null || echo 0)"; ta="$(python3 -c "print($tb - ${secs:-0})")"
    if [ "$st" = ok ] || [ "$st" = RETRIED ]; then
      local again=""; [ "$st" = RETRIED ] && again="timing-bound, passed alone (first log $d/$c.first.log); "
      row "$c" "$([ "$st" = RETRIED ] && echo RETRIED || echo PASS)" "${secs%.*}" "$(watchnote "$log")$again$(summary "$c" "$log")" "$log" "$ta" "$tb"
      if [ "$c" = bundle-test ]; then bash scripts/tree-stamp.sh write "accept-$c" "$log"  # its key has the bundle
      else IDEIL_STAMP_KEY="$KEY" bash scripts/tree-stamp.sh write "accept-$c" "$log"; fi
    elif [ "$st" = FLAKY ]; then
      row "$c" FLAKY "${secs%.*}" "failed, then passed alone (first log $d/$c.first.log); $(summary "$c" "$log")" "$log" "$ta" "$tb"
    else row "$c" "FAIL" "${secs%.*}" "$(watchnote "$log")$(summary "$c" "$log")" "$log" "$ta" "$tb"; fi
  done
}
[ ${#free[@]} -gt 0 ] && add_rows "$P" "${free[@]}"
# the parity gate on hidden instances (scripts/parity.sh's quick set: M1-M4, M6 and M9 against VS Code's
# numbers; the rows tests/parity/ideil/parity.py MODES marks failing fail it, the others are reported in its table),
# after the lock-free checks so their load is not in the figures; it takes the machine-wide timing lock itself
if [ "$built" = 1 ] && want parity && ! reused parity; then
  ta=$(now)
  if PARITY_HOLDER=accept bash scripts/parity.sh --gate --only feel,launch,big --out "$L/parity" >"$L/parity.log" 2>&1; then pr=PASS; else pr=FAIL; fi
  row parity "$pr" "$(python3 -c "print(round($(now) - $ta))")" "$(summary parity "$L/parity.log")" "$L/parity.log" "$ta" "$(now)"
  [ "$pr" = PASS ] && IDEIL_STAMP_KEY="$KEY" bash scripts/tree-stamp.sh write accept-parity "$L/parity.log"
fi
[ "$built" = 1 ] || skip "the build failed" parity
# paint provenance on every preset of the matrix, the ten sample scenes and the hit-path matrix's
# whole windows (LeanTests/ThProv.lean with IDEIL_THEME_FULL=1, alone), after the lock-free checks so its timing
# check runs on a quiet machine; it takes the machine-wide timing lock itself, and a `not comparable` line (the
# load stayed above 33) fails the row
if [ "$built" = 1 ] && want th-provenance && ! reused th-provenance; then
  ta=$(now)
  if IDEIL_THEME_FULL=1 IDEIL_THEME_SUITES_ONLY=1 .lake/build/bin/ideil-gui-test >"$L/th-provenance.log" 2>&1 &&
      ! grep -q 'not comparable' "$L/th-provenance.log"; then thr=PASS; else thr=FAIL; fi
  row th-provenance "$thr" "$(python3 -c "print(round($(now) - $ta))")" "$(summary th-provenance "$L/th-provenance.log")" "$L/th-provenance.log" "$ta" "$(now)"
  [ "$thr" = PASS ] && IDEIL_STAMP_KEY="$KEY" bash scripts/tree-stamp.sh write accept-th-provenance "$L/th-provenance.log"
fi
[ "$built" = 1 ] || skip "the build failed" th-provenance
# the bundle test and mac-smoke's locked part need a bundle of this tree: assembled above, or reused
for i in "${!NAMES[@]}"; do [ "${NAMES[$i]}" = docs-bundle ] && [ "${RES[$i]}" = FAIL ] && bundle_bad=1; done
# the checks that need that bundle cannot run without it (each still gets its row)
if [ "$built" != 1 ]; then skip "the build failed" "${BUNDLE_CHECKS[@]}" "${TAIL_CHECKS[@]}"
elif [ -n "${bundle_bad:-}" ]; then skip "docs-bundle failed: no bundle of this tree" "${BUNDLE_CHECKS[@]}" "${TAIL_CHECKS[@]}"; fi

# the product bundle holds no test hook: no hook variable's name in its binaries, no symbol of the
# test build's Lean module or of the C test objects (scripts/product-check.sh static, with its self-test on the
# test build); its launch is in the locked tail (product-launch)
if [ "$built" = 1 ] && [ -z "${bundle_bad:-}" ] && want product-static && ! reused product-static; then
  ta=$(now)
  if { bash scripts/product-check.sh static --selftest && bash scripts/product-check.sh static "dist/$app_bundle" dist/ideil; } >"$L/product-static.log" 2>&1; then
    row product-static PASS "$(python3 -c "print(round($(now) - $ta))")" "$(summary product-static "$L/product-static.log")" "$L/product-static.log" "$ta" "$(now)"
    IDEIL_STAMP_KEY="$KEY" bash scripts/tree-stamp.sh write accept-product-static "$L/product-static.log"
  else
    row product-static FAIL "$(python3 -c "print(round($(now) - $ta))")" "$(summary product-static "$L/product-static.log")" "$L/product-static.log" "$ta" "$(now)"
  fi
fi

# the provenance of both fresh bundles (scripts/bundle-app.sh --provenance-only): BUILD-INPUTS.json and
# BUILD-OUTPUTS.json valid and matching the signed bundle and the build's own binaries, no /Users/ path of this
# build in a shipped binary, the bundled manual's Source links at the build commit (main for a dirty tree) while
# manual/_out links main; then the checks' own tests (tests/build/provenance.sh: the manifests' self-test, the
# GUI's system libraries, the identity and the links in a scratch clone)
if [ "$built" = 1 ] && [ "$mac" = 1 ] && [ -z "${bundle_bad:-}" ] && want provenance && ! reused provenance; then
  ta=$(now)
  if { bash scripts/bundle-app.sh --provenance-only && bash scripts/bundle-app.sh --provenance-only --out dist/test \
       && bash tests/build/provenance.sh; } >"$L/provenance.log" 2>&1; then
    row provenance PASS "$(python3 -c "print(round($(now) - $ta))")" "$(summary provenance "$L/provenance.log")" "$L/provenance.log" "$ta" "$(now)"
    IDEIL_STAMP_KEY="$KEY" bash scripts/tree-stamp.sh write accept-provenance "$L/provenance.log"
  else
    row provenance FAIL "$(python3 -c "print(round($(now) - $ta))")" "$(summary provenance "$L/provenance.log")" "$L/provenance.log" "$ta" "$(now)"
  fi
fi

# Verify This Build on both fresh bundles, as a user runs it (the terminal editor beside each app checks
# it: `ideil --verify-build`, the same check as Help ▸ Verify This Build), then on changed copies of a small test
# app (tests/build/verify-build.sh: a flipped byte, a missing and an extra file, a link, damaged manifests)
if [ "$built" = 1 ] && [ "$mac" = 1 ] && [ -z "${bundle_bad:-}" ] && want verify-build && ! reused verify-build; then
  ta=$(now)
  if { IDEIL_CONFIG=off dist/ideil --verify-build && IDEIL_CONFIG=off dist/test/ideil --verify-build \
       && bash tests/build/verify-build.sh; } >"$L/verify-build.log" 2>&1; then
    row verify-build PASS "$(python3 -c "print(round($(now) - $ta))")" "$(summary verify-build "$L/verify-build.log")" "$L/verify-build.log" "$ta" "$(now)"
    IDEIL_STAMP_KEY="$KEY" bash scripts/tree-stamp.sh write accept-verify-build "$L/verify-build.log"
  else
    row verify-build FAIL "$(python3 -c "print(round($(now) - $ta))")" "$(summary verify-build "$L/verify-build.log")" "$L/verify-build.log" "$ta" "$(now)"
  fi
fi

# the suites under a scratch ELAN_HOME whose default is another toolchain than the checkout's
# (scripts/elan-default-check.sh: qa.sh --quick, which runs the pty suite, and the engine suite; the real
# ELAN_HOME only read). After the lock-free checks and alone: it runs the same suites in this checkout (their
# lake builds, the engine suite's output folder).
if [ "$built" = 1 ] && want elan-default && ! reused elan-default; then
  ta=$(now)
  if ELAN_DEFAULT_OUT="$L/elan-default" bash scripts/elan-default-check.sh >"$L/elan-default.log" 2>&1; then
    row elan-default PASS "$(python3 -c "print(round($(now) - $ta))")" "$(summary elan-default "$L/elan-default.log")" "$L/elan-default.log" "$ta" "$(now)"
    IDEIL_STAMP_KEY="$KEY" bash scripts/tree-stamp.sh write accept-elan-default "$L/elan-default.log"
  else
    row elan-default FAIL "$(python3 -c "print(round($(now) - $ta))")" "$(summary elan-default "$L/elan-default.log")" "$L/elan-default.log" "$ta" "$(now)"
  fi
fi
[ "$built" = 1 ] || skip "the build failed" elan-default

# ------------------------------------------------------------------ 3. the locked tail
TL="$L/tail"; mkdir -p "$TL"; TJ="$TL/jobs.tsv"; : >"$TJ"; tail=()
# tjob <check> <cmd>: queue a check of the locked tail.
tjob() { want "$1" || return 0; reused "$1" && return 0; printf '%s\tcd %q && %s\n' "$1" "$root" "$2" >>"$TJ"; tail+=("$1"); }
if [ "$built" = 1 ] && [ -z "${bundle_bad:-}" ]; then
  tjob bundle-test "bash scripts/bundle-app.sh --test-only"  # the test bundle, dist/test/<app_bundle>
  # the product with every test hook set in its environment: none honoured; quit by its pid
  tjob product-launch "bash scripts/product-check.sh launch $(printf %q "dist/$app_bundle")"
  tjob menu-check "bash scripts/mac-menu-check.sh $(printf %q "dist/test/$app_bundle") $(printf %q "$L/menu-shots")"
  handover
  tjob mac-locked "bl=$(printf %q "$bl"); $bt ${given}MAC_SMOKE_LOG=$(printf %q "$L/mac-locked") bash scripts/mac-smoke.sh --part locked"
  tjob idle-cpu "bash tests/gui/idle_cpu.sh"
  tjob pace "bash tests/gui/pace_check.sh"  # the display link's pace (hidden; SKIP above half the cores' load)
  # the resize flicker on the product: real drags recorded on the display (it needs the display and
  # the Screen Recording permission; without them a SKIPPED row says which)
  if want flicker && ! reused flicker; then
    # on a /tmp clone of the product bundle accept.sh built: the check runs no bundle in dist/
    if fl="$(bash tests/gui/flicker_check.sh --can-run)"; then tjob flicker "fa=\$(mktemp -d /tmp/ideil-accept-flicker.XXXXXX) && b=$(printf %q "$app_bundle") && cp -c -R dist/\$b \"\$fa/\$b\" && bash tests/gui/flicker_check.sh \"\$fa/\$b/Contents/MacOS/IDEiL\"; r=\$?; rm -rf \"\$fa\"; exit \$r"
    else skip "$(sed -n 's/^flicker: SKIPPED (\(.*\))$/\1/p' <<<"$fl")" flicker; fi
  fi
fi
lockwait=0; lockheld=0
if [ ${#tail[@]} -gt 0 ]; then
  echo "accept: locked tail under the GUI lock: ${tail[*]} ($(bash scripts/gui-lock.sh status | sed 's/^gui-lock: //'))"
  # the wait is measured by gui-lock.sh around taking the lock (--waited), for the tail and each retry
  bash scripts/gui-lock.sh run --why "accept.sh locked tail ($root)" --waited "$TL/waited.tail" python3 -I scripts/par.py --serial --no-slot '*' --logs "$TL" --title tail "$TJ" >"$TL/par.out" 2>&1
  # a locked check that failed: once more, under the lock again (scripts/retry_rule.py): RETRIED only when
  # scripts/timing-bound.txt marks it (idle-cpu, flicker), FLAKY otherwise
  python3 -I scripts/retry_rule.py rerun --runner accept --jobs "$TJ" --logs "$TL" \
    --prefix "bash scripts/gui-lock.sh run --why $(printf %q "accept.sh: a check once more ($root)") --waited $(printf %q "$TL/waited.retry")" \
    >"$TL/retry.out" 2>&1
  cat "$TL/retry.out"
  sum="$(awk -F'\t' '{ s += $3 } END { print s + 0 }' "$TL/summary.tsv" 2>/dev/null)"
  lockheld="$(python3 -c "print(round($sum))")"
  lockwait="$(cat "$TL"/waited.* 2>/dev/null | awk '{ s += $1 } END { print s + 0 }')"
  add_rows "$TL" "${tail[@]}"
fi

# ------------------------------------------------------------------ 4. crash dumps
bash scripts/crashdump-check.sh compare "$L/crashdump.before" >"$L/crashdump.log" 2>&1; cr=$?
dumps=(); while IFS= read -r p; do dumps+=("$(stat -f %m "$p" 2>/dev/null || echo 0)"); done < <(grep -oE '/[^ ]+\.dmp[^ ]*' "$L/crashdump.log")
row crashdump "$([ $cr = 0 ] && echo PASS || echo FAIL)" 5 "$(tail -1 "$L/crashdump.log" | cut -c1-150)" "$L/crashdump.log" 0 0
# the real home's IDEiL files, unchanged by the whole run (never reused: it is about this run)
python3 -I scripts/home_guard.py compare "$L/home.before" >>"$L/home-guard.log" 2>&1; hg=$?
row home-guard "$([ $hg = 0 ] && echo PASS || echo FAIL)" 1 "$(tail -1 "$L/home-guard.log" | cut -c1-150)" "$L/home-guard.log" 0 0

# ------------------------------------------------------------------ the table
printf '\n| %-12s | %-6s | %7s | %5s | %s\n' check result seconds dumps "summary (log)"
printf '|%s|%s|%s|%s|%s\n' "--------------" "--------" "---------" "-------" "--------"
for i in "${!NAMES[@]}"; do
  n=0; for d in ${dumps[@]+"${dumps[@]}"}; do
    python3 -c "import sys; a, b, d = map(float, sys.argv[1:]); sys.exit(0 if a <= d <= b + 10 else 1)" "${T_A[$i]}" "${T_B[$i]}" "$d" && n=$((n + 1))
  done
  [ "${NAMES[$i]}" = crashdump ] && n="${#dumps[@]}"
  [ "${NAMES[$i]}" = home-guard ] && n=0
  printf '| %-12s | %-6s | %7s | %5s | %s\n' "${NAMES[$i]}" "${RES[$i]}" "${SECS[$i]}" "$n" "${NOTE[$i]}"
  printf '| %-12s | %-6s | %7s | %5s |   %s\n' "" "" "" "" "${LOGS[$i]}"
  done
wall="$(python3 -c "print(round($(now) - $START))")"
echo
echo "accept: wall ${wall} s; GUI lock held ${lockheld} s, waited ${lockwait} s for it; IDEIL_TEST_JOBS=$jobs; logs $L"
verdict
