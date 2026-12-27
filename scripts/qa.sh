#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# IDEiL QA gate: build, unit tests, GUI stub tests, purity ledger, style gate, feature matrix, PTY tests (editor, scenarios, stress).
#   scripts/qa.sh          full run (stress tests take ~70 s)
#   scripts/qa.sh --quick  skips tests/pty/test_stress.py
#   scripts/qa.sh --low-memory  run one heavy stage at a time, the engine suite in serial shards
#   IDEIL_TEST_RESERVE_GIB: free GiB required throughout the split engine suite (default 0)
#   scripts/qa.sh --serial today's order, one stage at a time, the pty suite as one unittest process
#   scripts/qa.sh --no-pty / --no-docs / --no-pace   leave those stages out (scripts/accept.sh runs them itself)
#   IDEIL_QA_DOCS=off      skips the docs gate (scripts/docs-build.sh)
#   scripts/qa.sh --tools-selftest   the pre-flight below on stand-in PATHs (no build, nothing else runs)
# Before any stage runs, the tools the stages need are checked once (the README's "Change the code" names them):
# `timeout` or `gtimeout` (GNU coreutils; every stage is bounded by it), git, python3, clang, and for the pty suite
# the Python modules pexpect and pyte (not with --no-pty). One message names every missing one and the run ends
# with status 1; no stage runs unbounded.
# Parallel runs (docs/design/testing.md): the build stages run first, one after the other;
# then every test stage at once (scripts/par.py, IDEIL_TEST_JOBS workers; logs as before), the pty suite
# sharded (tests/pty/run_par.py: same verbose lines and `Ran N tests` / `OK` lines); a failed `unit`
# stage, or a stub-suite shard `gui-<k>`, `gui-timing`, `unit-timing`, `engine-unit`, is run once more alone
# (scripts/retry_rule.py): when it then passes it is `<stage>=RETRIED(…)`, a counted pass, only when every check that
# failed the first time is timing-bound (scripts/timing-bound.txt), and `<stage>=FLAKY(…)`, a failure, otherwise,
# with the first run's logs kept as `<stage>.first.log` and `<stage>.stderr.first.log`; their stdout and
# stderr go to `<stage>.log` and `<stage>.stderr.log` (a child's stderr cannot split a PASS / FAIL line).
# The stub suite runs as IDEIL_GUI_SHARDS (4) shards `gui-<k>` that share out its units, and its timing checks in
# `gui-timing` under the machine-wide timing lock: a failure there while the load stays above IDEIL_TIMING_MAX_LOAD
# (default: the core count) is `gui-timing=ok(not comparable: <checks>)` (docs/design/gates.md);
# the unit suite's timing checks likewise in `unit-timing`.
# A retry covers a failed check that depends on timing (a wait that ran out under load), not a stage that ran past its
# limit for lack of headroom: every limit is at least 1.5 times the longest run seen beside other gates
# (docs/design/gates.md), so a retry means a check failed. The
# summary line lists the stages in the order of the serial run.
# IDEIL_QA_LOG_DIR: where the per-stage logs go. Prints one PASS/FAIL summary line; exits 0 when
# every stage passed, 1 on any failure, 2 on a bad argument.
# Shell, not Lean: it is the suite runner around lake, the test binaries, pytest and the other
# gates.
set -u
# preflight_tools [--no-pty]: every required tool is on PATH (the README's "Change the code"): prints one message naming
# each missing one and returns 1, else returns 0. It runs first, before anything is sourced or started.
preflight_tools() {
  local missing="" a pty=1
  for a in "$@"; do [ "$a" = --no-pty ] && pty=0; done
  command -v timeout >/dev/null 2>&1 || command -v gtimeout >/dev/null 2>&1 ||
    missing="$missing
  - timeout or gtimeout (GNU coreutils: brew install coreutils; README: Change the code, required)"
  command -v git >/dev/null 2>&1 || missing="$missing
  - git (the Xcode command line tools; README: Build the app, required)"
  command -v clang >/dev/null 2>&1 || missing="$missing
  - clang (the Xcode command line tools; README: Build the app, required)"
  if ! command -v python3 >/dev/null 2>&1; then
    missing="$missing
  - python3 (README: Build the app, required)"
  elif [ $pty = 1 ] && ! python3 -c 'import pexpect, pyte' >/dev/null 2>&1; then
    missing="$missing
  - the Python modules pexpect and pyte (python3 -m pip install pexpect pyte; README: Change the code, required for the
    pty suite; --no-pty leaves that suite out)"
  fi
  [ -z "$missing" ] && return 0
  echo "qa: FAIL (required tools are missing; nothing ran):$missing" >&2
  return 1
}
# tools_selftest: the pre-flight on a PATH of stand-ins: a tool missing is named and fails, a complete set passes.
tools_selftest() {
  local d bad=0 t out rc
  d="$(mktemp -d /tmp/ideil-qa-tools.XXXXXX)" || return 1
  mkdir "$d/none" "$d/all" "$d/nopy"
  for t in git clang; do printf '#!/bin/sh\nexit 0\n' >"$d/all/$t"; chmod +x "$d/all/$t"; cp "$d/all/$t" "$d/none/$t"; done
  printf '#!/bin/sh\nexit 0\n' >"$d/all/python3"; chmod +x "$d/all/python3"; cp "$d/all/python3" "$d/none/python3"
  printf '#!/bin/sh\nexit 1\n' >"$d/nopy/python3"; chmod +x "$d/nopy/python3"; cp "$d/all/git" "$d/all/clang" "$d/nopy/"
  cp "$d/all/git" "$d/all/timeout"; cp "$d/all/git" "$d/nopy/gtimeout"
  # no timeout at all: named, status 1
  out="$(PATH="$d/none" /bin/bash "$0" --tools-check 2>&1)"; rc=$?
  { [ $rc = 1 ] && printf '%s' "$out" | grep -q 'timeout or gtimeout' && printf '%s' "$out" | grep -q 'nothing ran'; } ||
    { echo "tools-selftest: a missing timeout is not named and refused: rc=$rc $out"; bad=1; }
  # python3 present but without the pty modules: named; --no-pty leaves them out
  out="$(PATH="$d/nopy" /bin/bash "$0" --tools-check 2>&1)"; rc=$?
  { [ $rc = 1 ] && printf '%s' "$out" | grep -q 'pexpect and pyte'; } ||
    { echo "tools-selftest: missing Python modules are not named and refused: rc=$rc $out"; bad=1; }
  out="$(PATH="$d/nopy" /bin/bash "$0" --tools-check --no-pty 2>&1)"; rc=$?
  [ $rc = 0 ] || { echo "tools-selftest: --no-pty still asks for the pty modules: rc=$rc $out"; bad=1; }
  # every tool present: passes
  out="$(PATH="$d/all" /bin/bash "$0" --tools-check --no-pty 2>&1)"; rc=$?
  [ $rc = 0 ] || { echo "tools-selftest: a complete set is refused: rc=$rc $out"; bad=1; }
  rm -rf "$d"
  [ $bad = 0 ] && { echo "qa: tools selftest PASS"; return 0; }
  echo "qa: tools selftest FAIL"; return 1
}
case "${1:-}" in
  --tools-selftest) tools_selftest; exit $? ;;
  --tools-check) shift; preflight_tools "$@"; exit $? ;;
esac
preflight_tools "$@" || exit 1
source "$(dirname "${BASH_SOURCE[0]}")/crashpad-off.sh"  # no crash dumps from test children
source "$(dirname "${BASH_SOURCE[0]}")/home-isolate.sh"  # HOME is a scratch directory
HERE="$(cd "$(dirname "$0")/.." && pwd)"
cd "$HERE" || exit 2
# shellcheck source=env.sh
source "$HERE/scripts/env.sh" || { echo "qa: FAIL (the pinned toolchain is missing; scripts/env.sh)"; exit 1; }

QUICK=0; SERIAL=0; LOW_MEMORY=0; PTY=1; DOCS=1; PACE=1
for a in "$@"; do
  case "$a" in
    --quick) QUICK=1 ;;
    --serial) SERIAL=1 ;;
    --low-memory) LOW_MEMORY=1; export IDEIL_TEST_HEAVY=1 ;;
    --no-pty) PTY=0 ;;
    --no-docs) DOCS=0 ;;
    --no-pace) PACE=0 ;;
    -h|--help) sed -n '4,32p' "$0"; exit 0 ;;
    *) echo "qa.sh: unknown argument $a" >&2; exit 2 ;;
  esac
done
export IDEIL_QA_QUICK=$QUICK

LOG_DIR="${IDEIL_QA_LOG_DIR:-$HERE/.lake/qa}"
mkdir -p "$LOG_DIR"
# the scratch homes of earlier runs whose holder is gone (never a live run's, never one without an holder record)
python3 -I scripts/home_isolate.py sweep >"$LOG_DIR/home-sweep.log" 2>&1
# the crashdump stage at the end fails if this run added crash dumps (Crashpad folders)
bash scripts/crashdump-check.sh snapshot "$LOG_DIR/crashdump.before" >/dev/null; export IDEIL_CRASHDUMP_ROOT="$HERE"
START=$(date +%s)
# the stub suite's shards (below), their claims and the last run's unit times
GUI_SHARDS="${IDEIL_GUI_SHARDS:-4}"; GUI_CLAIMS="$LOG_DIR/gui-claims"; GUI_COSTS="$LOG_DIR/gui-unit-costs.tsv"
declare -a RESULTS=()
FAILED=0

if command -v timeout >/dev/null 2>&1; then TIMEOUT=timeout; else TIMEOUT=gtimeout; fi  # one exists: preflight_tools
run_bounded() {  # run_bounded <secs> <cmd...>
  local secs=$1; shift
  "$TIMEOUT" --foreground -k 10 "$secs" "$@"
}

stage() {  # stage <name> <timeout-seconds> <cmd...>
  local name=$1 secs=$2; shift 2
  local log="$LOG_DIR/$name.log"
  echo "== $name: $*"
  if run_bounded "$secs" "$@" >"$log" 2>&1; then
    RESULTS+=("$name=ok")
    tail -n 3 "$log"
  else
    local rc=$?
    FAILED=1
    RESULTS+=("$name=FAIL($rc)")
    tail -n 40 "$log"
    echo "-- $name failed (exit $rc); full log: $log"
  fi
}

stage build 600 "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail
if [ $FAILED -eq 0 ]; then
  stage unit-build 600 "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail ideil-test
fi
# first_failures LOG...: the names of the failed checks in a test binary's logs (its `FAIL: <name>` lines),
# at most three, `; `-separated, each whole ("" when none is named).
first_failures() {
  cat "$@" 2>/dev/null | sed -n 's/^FAIL: //p' | head -3 | awk 'NR > 1 { printf "; " } { printf "%s", $0 }'
}
# the test stages: name, timeout, command (in the serial run's order; between them the build stages)
T=()
# tstage <name> <secs> <cmd...>: queue a test stage (the serial run runs it at once).
tstage() { if [ $SERIAL = 1 ]; then stage "$@"; else T+=("$(printf '%q ' "$@")"); fi; }
if [ $FAILED -eq 0 ]; then
  # the unit suite (LeanTests/Unit.lean, units as the stub suite's): its untimed units, then its timing units in
  # unit-timing, one after the other under the machine-wide timing lock, not comparable above IDEIL_TIMING_MAX_LOAD
  tstage unit 120 env IDEIL_TEST_SHARD=1/1 ./.lake/build/bin/ideil-test
  tstage unit-timing 120 env IDEIL_TEST_SHARD=timing ./.lake/build/bin/ideil-test
  stage gui-test-build 600 "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail ideil-gui-test
  # the 3D pass on the GPU (LeanTests/Pass3DGpu.lean, docs/design/pass3d.md): a test program that draws offscreen
  # and reads its frames back, with no window and no input, under a throwaway home that must stay empty
  stage pass3d-build 600 "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail ideil-pass3d-test
  tstage pass3d 120 bash scripts/home-leak-check.sh ./.lake/build/bin/ideil-pass3d-test --all
  # the stub suite (docs/design/gates.md): GUI_SHARDS shards that share out its untimed units
  # as they go (LeanTests/Support/Units.lean: each unit runs in the shard that claims it first, the costliest
  # first by the last run's unit times), each under a throwaway HOME that must stay empty
  # (scripts/home-leak-check.sh); its timing units in one stage, one after the other, each under the
  # machine-wide timing lock, a failure above load IDEIL_TIMING_MAX_LOAD (the core count) reported not comparable
  # a shard's bound: the costliest unit, the verdict oracle (LeanTests/VerdictOracle.lean: the real loop
  # against stand-in engines, whose waits are real time), takes about 120 s on an idle machine, half of
  # an earlier 240 s bound that cut a shard off beside the other stages; the bound is twice that
  rm -rf "$GUI_CLAIMS"
  for k in $(seq 1 "$GUI_SHARDS"); do
    tstage "gui-$k" 480 bash scripts/home-leak-check.sh env IDEIL_TEST_SHARD="$k/$GUI_SHARDS" \
      IDEIL_TEST_CLAIMS="$GUI_CLAIMS" IDEIL_TEST_COSTS="$GUI_COSTS" IDEIL_TEST_UNIT_TIMES=1 ./.lake/build/bin/ideil-gui-test
  done
  tstage gui-timing 300 bash scripts/home-leak-check.sh env IDEIL_TEST_SHARD=timing IDEIL_TEST_UNIT_TIMES=1 \
    ./.lake/build/bin/ideil-gui-test
  # a test program computes nothing when it starts (a bound on the CPU time of a start with one small unit)
  tstage start-cost 300 bash tests/build/start_cost.sh
  # the theme designer's paint provenance on its quick-gate presets and the designer's other suites run
  # as units of the shards above (LeanTests/Gui.lean: ThProv.runAll and the Th*.runAll lines; their timing checks
  # are units of gui-timing); IDEIL_THEME_SUITES_ONLY=1 runs them alone, and scripts/accept.sh's th-provenance row runs every
  # preset
  tstage purity 60 bash scripts/purity-check.sh
  tstage local-headers 60 bash -c 'bash tests/build/local_headers.sh && bash tests/build/manifest_dep.sh && bash tests/build/sdk_choice.sh'  # the lakefile's header and embedded-file tracking and its SDK choice
  # the SDK choice against the toolchain's linker (the targets and forms of a stub that it reads, the stubs that the
  # GUI's link opens) and as Lake configures it (the same however Lake is started; what a stale configuration says)
  # the sealed build's rules on scratch files (the toolchain's pins, the link's inputs and SDK, the sealed root);
  # the release's comparison of the audit of the figures, and the audit's folders, on planted faults
  tstage sealed-rules 300 bash -c 'bash scripts/sealed-build.sh rules-selftest && bash tests/build/release_figures.sh'
  tstage sdk-link 300 bash -c 'bash tests/build/sdk_linker.sh && bash tests/build/sdk_configure.sh'
  tstage layer 60 bash scripts/layer-check.sh  # imports go down scripts/layers.txt; the UI core imports no Lean.*
  # every suite that starts IDEiL goes through the suites' workspace trust (scripts/home-isolate.sh,
  # the Lean test mains' trustFixtureRoots): the self-test on planted launchers, then the count
  tstage trust-suites 60 bash -c 'python3 -I scripts/trust-suites-check.py --selftest && python3 -I scripts/trust-suites-check.py'
  # no suite can pick up the toolchain `elan default` names (scripts/env.sh pins the checkout's
  # toolchain for every suite): the self-test on planted cases, then the scan and the probe of the set-up
  tstage toolchain-suites 60 bash -c 'python3 -I scripts/toolchain-suites-check.py --selftest && python3 -I scripts/toolchain-suites-check.py'
  # the reach gate (LeanTests/Reach.lean), on the environment and the C objects the build produced: nothing starts
  # a process, loads or elaborates code, opens a file or lists a folder around a permit, the bounded readers and
  # the one tree walk, except the declarations its lists name. Every program of both builds and the native view's
  # test program first (built by the prebuild below when the stages run at once; the default targets by the build
  # stage); then its plants (each must be reported), the trust checks removed one at a time (each must fail to
  # compile), the check, the theorem counts in README.md (counts --check); then the clock rule on every built test module (LeanTests/Reach/Clocks.lean), its plants
  # first
  tstage reach 900 bash -c '"$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail ideil-reach ideil ideil-gui ideil-product ideil-gui-product ideil-engine ideil-engine-hooks ideil-native-test ideil-gui-test ideil-fuzz ideil-pass3d-test cad-entry cadview/cad-measure lean-libs LeanTests &&
    "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" --run tests/build/NativeSignatures.lean &&
    "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" exe ideil-reach selftest && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" exe ideil-reach plants && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" exe ideil-reach check &&
    "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" exe ideil-reach counts --check &&
    "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" exe ideil-reach clocks-selftest && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" exe ideil-reach clocks'
  # Exercise the signed CAD handoffs and incremental build in an isolated copy.
  tstage cad-delivery 1800 bash tests/build/cad_delivery.sh
  # the product honours no test hook, and every IDEIL_ variable it reads is a documented one: on the sources (a
  # new raw read fails until it is documented or made a hook) and on the programs and libraries just built
  # (its limit guards against a hang: the work is about a quarter of a minute of one core, and a loaded
  # run must not fail it)
  tstage product-names 900 bash scripts/product-check.sh built
  # the site generator the bundle ships: built when its inputs (generator/'s manifest, lakefile and
  # toolchain) changed since it was built, and a failure when it cannot be (scripts/generator-build.sh --fresh)
  tstage generator 1800 bash scripts/generator-build.sh --fresh
  tstage merge-markers 60 bash -c 'python3 -I scripts/merge-marker-check.py --selftest && python3 -I scripts/merge-marker-check.py'
  # the tracked files as they would be published (scripts/release_check.py lists the rules)
  tstage release-check 120 bash -c 'bash scripts/release-check.sh --selftest && bash scripts/release-check.sh --tracked'
  # every scripted GUI flow aims at named targets and checks what it does (no window positions, an
  # expect in every flow that acts, mouse-only names honest): the self-test on planted flows, then the scan
  tstage gui-flows 60 bash -c 'python3 -I scripts/gui-flow-check.py --selftest && python3 -I scripts/gui-flow-check.py'
  # the shared lists (generated imports, union-merged lists): two scratch branches append and merge, then the check
  tstage registry 60 bash -c 'python3 -I scripts/gen-registry.py --selftest && python3 -I scripts/gen-registry.py --check'
  tstage gate-selftest 60 bash -c 'bash scripts/gate.sh --selftest && python3 -I scripts/gate-slot.py selftest && bash scripts/fresh-binary.sh --selftest && bash scripts/fetch-packages.sh --selftest && bash scripts/books-build.sh --selftest && bash tests/gui/flicker_check.sh --selftest && python3 -I tests/gui/front_requests.py selftest && bash scripts/qa.sh --tools-selftest && bash tests/build/home_isolate_test.sh && bash tests/gui/pace_check.sh --selftest'
  # a bundle's provenance without building one (tests/build/provenance.sh): the manifests' self-test,
  # the GUI's system libraries, the identity and the manual's Source links in a scratch clone, no home path
  # in the built binaries
  tstage provenance 300 bash tests/build/provenance.sh
  # the product is IDEiL in every tracked text file (historical documents on scripts/brand-allow.txt)
  tstage brand-selftest 60 bash scripts/brand-check.sh --selftest
  tstage brand 60 bash scripts/brand-check.sh
  # the app's own identity: the self-test on planted faults, then the checkout (the module, mac/Info.plist,
  # the release's key set and the About line agree; the code names none of the installed IDEiL's folders)
  tstage app-identity 60 bash -c 'python3 -I scripts/app_identity.py selftest && python3 -I scripts/app_identity.py check-source'
  tstage crashdump-selftest 60 bash scripts/crashdump-check.sh selftest
  # a planted write fails; the sweep removes only homes whose holder is gone, and a run's own home goes with it
  tstage home-guard-selftest 60 bash -c 'python3 -I scripts/home_guard.py selftest && python3 -I scripts/home_isolate.py selftest'
  # a retry names the failed checks; only a timing-bound check passes on its retry (RETRIED), any other is FLAKY
  tstage qa-retry-selftest 120 bash -c 'bash tests/build/qa_first_failures.sh && python3 -I scripts/retry_rule.py selftest'
  tstage par-selftest 60 bash tests/build/par_groups.sh  # par.py ends each job's process group with the job
  tstage docs-selftest 60 bash scripts/docs-build.sh --selftest  # an unresolved {ref}, an example's warning
  tstage accept-selftest 60 bash scripts/accept.sh --selftest  # the acceptance's skip rows and verdict line
  stage engine-unit-build 600 "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail ideil-engine-test ideil-engine-hooks
  # proofs stage begin: the theorems about IDEiL's code (proofs/, its own Lake package): built with
  # warnings as errors, the check's self-test on planted faults, every declaration's axioms against
  # the allow-list, the generated chapter and index current (scripts/proofs-check.sh). A stage of
  # its own, not queued: it runs lake on the root package's build as the build stages do.
  stage proofs 900 bash scripts/proofs-check.sh
  # proofs stage end
  # what the sketcher's exact checker proves over the real numbers (sketch-proofs/, its own Lake package with
  # Mathlib, which scripts/sketch-proofs.sh fill copies and links on this machine and which is never built here). Not queued:
  # it runs lake on the sketch package's build
  stage sketch-proofs 3600 bash -c 'bash scripts/sketch-proofs.sh selftest && bash scripts/sketch-proofs.sh gate'
  # the theorems about the space of the CAD view and what `#cad` says of a set of Mathlib (space/, likewise with
  # Mathlib, filled by scripts/space.sh fill)
  stage space 3600 bash scripts/space.sh gate
  # the engine suite, each of its units with its time in the log (LeanTests/Engine.lean). Its bound: about
  # 1.5 times the sum of the longest times seen. The four units that open many files over the CAD library
  # (LeanTests.DocumentIdentity, FreshImports, TypedBelow, PackageOverrides) took 500 to 1200 s each, about
  # 3300 s together, on a machine with much other work, and all others together about 450 s
  engine_cmd=(env IDEIL_TEST_UNIT_TIMES=1 ./.lake/build/bin/ideil-engine-test --all)
  if [ "$LOW_MEMORY" = 1 ]; then engine_cmd=(python3 -I scripts/par.py --engine ./.lake/build/bin/ideil-engine-test); fi
  tstage engine-unit 5600 "${engine_cmd[@]}"
  # the auto-blueprint extractor on its fixture (it builds small Lake projects with
  # IDEiL's toolchain and, when installed, 4.34.1 and 4.36.0-rc2; LeanTests/AutoBlueprint.lean)
  tstage auto-blueprint 900 ./.lake/build/bin/ideil-engine-test --auto-blueprint
  # the fuzz stage (LeanTests/FuzzMain.lean): the stored cases of tests/fixtures/fuzz replayed, the
  # harness's self-test on planted bugs, the extreme inputs, every target at a fixed seed and count;
  # a failing input is shrunk and written under the log folder (fuzz-found/), never into the tree
  stage fuzz-build 600 "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail ideil-fuzz
  tstage fuzz 300 ./.lake/build/bin/ideil-fuzz --seed 7 --count 2000 --found "$LOG_DIR/fuzz-found"
  # the style gate (docs/STYLE.md): self-tests, then counts per rule / module in the logs; each
  # fails only for the paths listed in scripts/style-enforced.txt
  tstage style 60 bash -c 'bash scripts/style-check.sh --selftest && bash scripts/style-check.sh'
  tstage doc-check 600 bash -c '"$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail ideil-doc-check ideil-features ideil-kernel-test ideil-rt-test ideil-interp-test ideil-product ideil-gui-product ideil-native-test ideil-reach +Ideil.UI.Layout +IdeilGui +LeanTests.Support +LeanTests.CadBridge && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" exe ideil-doc-check --selftest && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" exe ideil-doc-check'
  tstage abbrev-sync 30 python3 -I scripts/gen-abbrev.py --check vendor/vscode-lean4-abbreviations.json Ideil/Lang/AbbrevTable.lean
  tstage casefold-sync 30 python3 -I scripts/gen-casefold.py --check  # Ideil/Core/CaseFold.lean against the Unicode data
  tstage codicon-sync 30 bash -c 'python3 -I scripts/gen-codicons.py vendor/codicons/codicon.css | cmp - Ideil/UI/Codicon.lean'  # Ideil/UI/Codicon.lean against vendor/codicons
  tstage theme-sync 60 python3 -I scripts/gen-theme-vscode.py --check --self-test  # against vendor/vscode-theme, no installed VS Code needed
  # the pictures ideil-art draws with PILean (icon, Welcome mark, disk-image art, file icons) against
  # tests/art/hashes.txt, label plate positions and contrast >= 4.5:1, glyphs, icon rim, face
  # colours and pixel depth. Plants change a pixel and hash, omit a picture and glyph, paint on
  # and beyond the rim, swap tone fractions, remove a top row and blend a pixel.
  tstage art-sync 600 bash -c '"$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build ideil-art && .lake/build/bin/ideil-art check --selftest && .lake/build/bin/ideil-art check'
  # the disk image's window layout (writer read back by its independent reader; a scratch HFS+ image
  # under /tmp) and the designed image built around a small stand-in app by scripts/dmg-build.sh, with planted
  # faults (both attach under /tmp with -nobrowse -noautoopen; Finder is never involved), and the refusal of
  # bundle-app.sh --dmg in this checkout
  tstage dmg-layout 120 python3 -I tests/build/dmg_layout_test.py
  tstage dmg-build 300 python3 -I tests/build/dmg_build_test.py
  # mac-menu-check.sh refuses the installed app (with a fake `open`: nothing is launched)
  tstage menu-check-guard 30 bash tests/gui/menu_check_guard.sh
  # the display link's pace in the running app (tests/gui/pace_check.sh: a hidden instance under the timing
  # lock): the pacing mode is checked at any load; its timing is `ok(not comparable: ...)` above the load limit.
  # scripts/accept.sh runs it itself, in its quiet locked tail (--no-pace here)
  if [ $PACE = 0 ]; then RESULTS+=("pace=skip"); echo "== pace: skipped (--no-pace)"
  else tstage pace 600 bash tests/gui/pace_check.sh; fi
  # docs/FEATURES.md names a row for every command / menu entry / key / setting, and only tests that exist
  tstage feature-coverage 600 bash scripts/feature-coverage.sh
  # 15-minute budget for the whole PTY suite (sharded; --serial: one unittest process)
  if [ $PTY = 0 ]; then RESULTS+=("pty=skip"); echo "== pty: skipped (--no-pty)"
  elif [ $SERIAL = 1 ]; then stage pty 900 python3 -m unittest discover -s tests/pty -v
  else tstage pty 900 python3 tests/pty/run_par.py --log-dir "$LOG_DIR/pty-shards"; fi
  # the manual builds without warnings and its site checks out (IDEIL_QA_DOCS=off skips it;
  # the first run builds verso under manual/.lake, later runs only what changed)
  # the API reference's pages are current (scripts/api-coverage.sh: regenerated into a scratch
  # directory and compared; it prints the allow-list of modules that may still lack docstrings)
  tstage api 300 bash scripts/api-coverage.sh
  if [ "${IDEIL_QA_DOCS:-on}" = off ] || [ $DOCS = 0 ]; then RESULTS+=("docs=skip"); echo "== docs: skipped"
  # then the manual's step of a release in phase A's sandbox (tests/build/phase_a_manual.sh: the whole step in a copy
  # of this checkout that it may write, so a part of it that writes or reads outside that copy fails here)
  else tstage docs 3600 bash -c 'bash scripts/docs-build.sh && bash tests/build/phase_a_manual.sh'; fi
fi
# the queued test stages at once; then their results in queue order (as the serial run lists them).
# The targets some stages build themselves (doc-check, feature-coverage) are built first, with the product
# executables (the doc-check stage reads their modules' build output, so a fresh tree needs them), so no two lake
# builds run in this workspace at once (a failure here shows again in the stage that needs the target).
# Every module is built with the same options whichever target asks for it (the lakefile gives the ideil-gui
# executable the options of the IdeilGui library, which also builds its root module); were they to differ, the
# api stage's `lake build IdeilGui` would rewrite IdeilGui/Main.olean while doc-check reads it.
if [ ${#T[@]} -gt 0 ]; then
  echo "== prebuild: lake build --wfail ideil-features ideil-doc-check ideil-kernel-test ideil-rt-test ideil-interp-test ideil-gui ideil-product ideil-gui-product ideil ideil-engine ideil-engine-hooks ideil-native-test ideil-reach cad-entry cadview/cad-measure lean-libs"
  "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail ideil-features ideil-doc-check ideil-kernel-test ideil-rt-test ideil-interp-test ideil-gui ideil-product ideil-gui-product ideil ideil-engine ideil-engine-hooks ideil-native-test ideil-reach cad-entry cadview/cad-measure lean-libs >"$LOG_DIR/prebuild.log" 2>&1 || tail -n 5 "$LOG_DIR/prebuild.log"
  jobs="$LOG_DIR/stages.tsv"; : >"$jobs"; names=()
  for t in "${T[@]}"; do
    eval "set -- $t"; n=$1 secs=$2; shift 2; names+=("$n")
    cmd="$(printf '%q ' "$@")"
    cmd="$TIMEOUT --foreground -k 10 $secs $cmd"
    # stdout and stderr apart: a child's stderr line cannot split a test binary's PASS / FAIL line
    printf '%s\t%s >%q 2>%q\n' "$n" "$cmd" "$LOG_DIR/$n.log" "$LOG_DIR/$n.stderr.log" >>"$jobs"
    printf '%s\n' "$cmd" >"$LOG_DIR/$n.cmd"  # for a retry (bash 3.2 has no associative arrays)
  done
  echo "== ${#names[@]} test stages at once (scripts/par.py): ${names[*]}"
  # the long stages first; the heavy ones (several processes or builds each) at most IDEIL_TEST_HEAVY at once; gui-timing
  # once every other stage has started and few still run (scripts/par.py)
  python3 -I scripts/par.py --logs "$LOG_DIR/par" --title qa --first pty,docs,auto-blueprint,engine-unit,provenance,doc-check,feature-coverage \
    --heavy pty,docs,auto-blueprint,engine-unit,provenance --late gui-timing,unit-timing,pace --no-slot pty "$jobs" >"$LOG_DIR/par.out" 2>&1
  # every untimed unit of the stub suite ran in a shard (the shards claimed them all), and the unit times for the
  # next run's order
  gui_logs=(); for k in $(seq 1 "$GUI_SHARDS"); do gui_logs+=("$LOG_DIR/gui-$k.log"); done
  gui_units="$(sed -n 's/^units: [0-9]* claimed here of \([0-9]*\) untimed$/\1/p' "${gui_logs[@]}" 2>/dev/null | sort -u)"
  gui_claimed="$(find "$GUI_CLAIMS" -mindepth 1 -maxdepth 1 -type d 2>/dev/null | wc -l | tr -d ' ')"
  cat "${gui_logs[@]}" 2>/dev/null | grep $'^unit\t' >"$GUI_COSTS.new" && mv "$GUI_COSTS.new" "$GUI_COSTS"
  # a failed test-binary stage runs once more alone (scripts/retry_rule.py: a shard runs again exactly the units it
  # claimed, IDEIL_TEST_RERUN); it turns green (RETRIED) only when every check that failed the first time is
  # timing-bound (scripts/timing-bound.txt), else its pass is FLAKY, which fails the run with the first logs kept
  python3 -I scripts/retry_rule.py rerun --runner qa --jobs "$jobs" --logs "$LOG_DIR/par" \
    --only 'unit,unit-timing,gui-[0-9]*,gui-timing,engine-unit' --env IDEIL_TEST_RERUN=1 --checks '^FAIL: (.*)' \
    --keep "$LOG_DIR/{name}.log" --keep "$LOG_DIR/{name}.stderr.log" >"$LOG_DIR/retry.out" 2>&1
  cat "$LOG_DIR/retry.out"
  RETRIED_STAGES=""
  for n in "${names[@]}"; do
    st="$(awk -F'\t' -v f="$n" '$1 == f { print $2 }' "$LOG_DIR/par/summary.tsv")"
    log="$LOG_DIR/$n.log"
    firstfail="$(first_failures "$LOG_DIR/$n.first.log" "$LOG_DIR/$n.stderr.first.log")"
    case "$st" in
      RETRIED) st="RETRIED(${firstfail:+first run failed: $firstfail; }logs $n.first.log, $n.stderr.first.log)"
        RETRIED_STAGES="$RETRIED_STAGES $n" ;;
      FLAKY) st="FLAKY(failed, then passed alone; ${firstfail:+first run failed: $firstfail; }logs $LOG_DIR/$n.first.log, $LOG_DIR/$n.stderr.first.log)" ;;
    esac
    # a failed test binary's result names the checks that failed (its FAIL lines)
    if [ "${st%%(*}" = FAIL ]; then
      failed="$(first_failures "$log" "$LOG_DIR/$n.stderr.log")"
      [ -n "$failed" ] && st="${st%)}; failed: $failed)"
    fi
    # the timing stage: the checks it reported not comparable (the load stayed above the limit), named
    nc="$(sed -n 's/^NOT COMPARABLE: //p' "$LOG_DIR/$n.stderr.log" 2>/dev/null | cut -c1-70 | head -3 | paste -sd ';' - | sed 's/;/; /g')"
    [ "$st" = ok ] && [ -n "$nc" ] && st="ok(not comparable: $nc)"
    # a shard whose run did not end with its unit count, or shards that together did not claim every unit
    case "$n" in gui-[0-9]*)
      if [ "${st%%(*}" = ok ] && { [ "$(echo "$gui_units" | wc -l | tr -d ' ')" != 1 ] || [ -z "$gui_units" ] ||
          [ "$gui_claimed" != "$gui_units" ]; }; then
        st="FAIL(units: $gui_claimed claimed of ${gui_units:-?})"
      fi ;;
    esac
    echo "== $n"
    if [ "${st%%(*}" = ok ] || [ "${st%%(*}" = RETRIED ]; then RESULTS+=("$n=$st"); tail -n 3 "$log"
    elif [ "${st%%(*}" = FLAKY ]; then FAILED=1; RESULTS+=("$n=$st"); echo "-- $n is FLAKY ($st)"
    else FAILED=1; RESULTS+=("$n=FAIL${st#FAIL}"); tail -n 40 "$log"; echo "-- $n failed ($st); full log: $log"; fi
  done
fi
stage crashdump 300 bash scripts/crashdump-check.sh compare "$LOG_DIR/crashdump.before"

# the results in the serial run's order (the build stages ran before the parallel test stages)
ORD=(build unit-build unit unit-timing gui-test-build $(for k in $(seq 1 "$GUI_SHARDS"); do echo "gui-$k"; done) gui-timing purity brand-selftest brand app-identity crashdump-selftest home-guard-selftest qa-retry-selftest par-selftest docs-selftest accept-selftest
  engine-unit-build engine-unit style doc-check abbrev-sync casefold-sync codicon-sync theme-sync art-sync dmg-layout dmg-build menu-check-guard feature-coverage pty docs crashdump)
SORTED=()
for o in "${ORD[@]}"; do for r in "${RESULTS[@]}"; do [ "${r%%=*}" = "$o" ] && SORTED+=("$r"); done; done
for r in "${RESULTS[@]}"; do case " ${ORD[*]} " in *" ${r%%=*} "*) ;; *) SORTED+=("$r") ;; esac; done
RESULTS=("${SORTED[@]}")
ELAPSED=$(( $(date +%s) - START ))
MODE=full; [ $QUICK -eq 1 ] && MODE=quick
RETRIED_NOTE=""; [ -n "${RETRIED_STAGES:-}" ] && RETRIED_NOTE="; retried:${RETRIED_STAGES}"
if [ $FAILED -eq 0 ]; then
  echo "QA PASS ($MODE, ${ELAPSED}s${RETRIED_NOTE}): ${RESULTS[*]}"
  exit 0
else
  echo "QA FAIL ($MODE, ${ELAPSED}s${RETRIED_NOTE}): ${RESULTS[*]}"
  exit 1
fi
