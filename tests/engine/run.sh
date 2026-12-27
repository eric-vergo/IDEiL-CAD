#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# Engine acceptance tests: runs `ideil-engine` in all three engine modes against
# tests/engine/fixtures, diffs against *.expected (whitespace-normalised) and
# diffs embedded vs supervised/external output directly (supervised is the
# embedded engine in an `ideil-engine --serve` worker, so it must agree everywhere).
#
#   tests/engine/run.sh            # run (builds ideil-engine first)
#   tests/engine/run.sh --update   # regenerate *.expected from the embedded engine (one process)
#   tests/engine/run.sh --serial   # one process, every section in order (the run in one process)
# Parallel runs (docs/design/testing.md): the sections are lanes (`lane <name>` blocks: one
# per fixture of the first loop, one per editor-feature mode, then rename, hovergoal, symbols, tokens,
# status, scratch, misc, lakeproj, nested, rok, oldtc, overflow, watchdog, plugins, runtime, bundled, cadhosts, cad, census, cadscan, cadworker, helpers, lakerule, lookup, and the external
# engine's beam436, oldtclsp, oldtc48) run at once by scripts/par.py
# (including a separate cadretire lane for the CAD worker shutdown order)
# (IDEIL_TEST_JOBS workers), each as `ENGINE_LANE=<name> tests/engine/run.sh` writing its own files into
# .lake/engine-test-out (logs in its par/); then the lane `post` (checks that read other lanes' outputs).
# The parent prints every lane's lines in lane order and the summed `engine tests: N passed, M failed`.
# A failed lane is run once more alone (scripts/retry_rule.py): when that run passes, the lane is RETRIED (a
# counted pass, an `engine: RETRIED: <lane> …` line) only when every check that failed the first time is
# timing-bound (scripts/timing-bound.txt: the watchdog's), and FLAKY (an `engine: FLAKY: <lane> …` line and one
# failed check, the first log kept) otherwise; a retry that fails again fails.
# Exit status: 0 when every check passed, 1 when the build failed or any check failed.
# Shell, not Lean: it is the suite runner around the built `ideil-engine` binary and diff.
set -u
source "$(dirname "${BASH_SOURCE[0]}")/../../scripts/crashpad-off.sh"  # no crash dumps from test children
source "$(dirname "${BASH_SOURCE[0]}")/../../scripts/home-isolate.sh"  # HOME is a scratch directory
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"
cd "$root" || exit 1
# shellcheck source=/dev/null
source scripts/env.sh
# Every lane names the suite's toolchain by full path: a bare `lean` or `lake` would be elan's proxy
# when that toolchain is not installed, and the proxy would download it.
if [ -z "${IDEIL_SUITE_TOOLCHAIN_DIR:-}" ]; then
  echo "engine tests: the suite's toolchain ${IDEIL_SUITE_TOOLCHAIN:-} is not installed"
  echo "engine tests: 0 passed, 1 failed"; exit 1
fi
lake="$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake"

# The sketch fixtures are clients of a separate package.
if [ -z "${ENGINE_LANE:-}" ]; then
  "$lake" build sketch/SketchNumeric sketch/SketchSamples || { echo "sketch build failed"; exit 1; }
fi
update=0; serial=0
[ "${1:-}" = "--update" ] && update=1
[ "${1:-}" = "--serial" ] && serial=1

# the shared-runtime worker too (ideil-engine-lib, ideil-engine-rt: the supervised engine's default), and the
# libraries that come with the app (lean-libs)
# (a lane run by hand builds nothing: it refuses an engine library older than its sources, the
# check of the terminal harness, made offline; the lanes the parent starts take its build)
if [ -z "${ENGINE_LANE:-}" ]; then
  "$lake" build ideil-engine ideil-engine-hooks ideil-engine-lib ideil-engine-rt ideil-engine-test lean-libs cad-entry >/dev/null 2>&1 || { echo "build failed"; "$lake" build ideil-engine ideil-engine-hooks ideil-engine-lib ideil-engine-rt ideil-engine-test lean-libs cad-entry; exit 1; }
  export ENGINE_SUITE_BUILT=1
elif [ -z "${ENGINE_SUITE_BUILT:-}" ]; then
  if ! why=$(python3 -I scripts/home_isolate.py engine-lib); then
    echo "FAIL engine library: $why"; echo "engine tests: 0 passed, 1 failed"; exit 1
  fi
fi
# IDEIL_SUITE_BUILD: another folder with the same programs in its bin/ (scripts/native-check.sh: their checked copies)
built="$root/${IDEIL_SUITE_BUILD:-.lake/build}"
bin="$built/bin/ideil-engine"
# the engine program's test build (EngineTestMain.lean): the checks that need a test hook in the engine itself (a
# worker's fault, a worker's memory read from a file) run it; the shipped engine honours none
hbin="$built/bin/ideil-engine-hooks"
tbin="$root/.lake/build/bin/ideil-engine-test"
fx="$here/fixtures"
out="$root/.lake/engine-test-out"
lane_found=""  # not empty once a block of the suite answered to ENGINE_LANE
# lane <name>: succeed when this process runs that lane (every lane when ENGINE_LANE is unset).
lane() { [ -z "${ENGINE_LANE:-}" ] || { [ "$ENGINE_LANE" = "$1" ] && lane_found=1; }; }
# sketch_current LIBRARY: succeed when Lake calls this library of sketch/ and the libraries of the app
# up to date. The private lean reads compiled imports as they are, so the measurement of a module
# older than its source would pass as exact.
sketch_current() {
  local log="$out/sketch-current-$1-${ENGINE_LANE:-all}.log"
  (cd "$root" && "$lake" --no-build build lean-libs "sketch/$1") >"$log" 2>&1 && return 0
  echo "FAIL $1: not up to date; run: lake build lean-libs sketch/$1"
  sed 's/^/    /' "$log" | tail -5
  return 1
}
if [ -z "${ENGINE_LANE:-}" ] && [ $update = 0 ] && [ $serial = 0 ]; then  # the lanes at once
  rm -rf "$out"; mkdir -p "$out/par"; jobs="$out/par/jobs.tsv"; : >"$jobs"; lanes=()
  for f in "$fx"/*.lean; do lanes+=("fx:$(basename "$f" .lean)"); done
  for m in hover goals2 goals2spans def refs complete actions; do lanes+=("feat:$m"); done
  lanes+=(rename hovergoal symbols tokens status scratch misc lakeproj nested rok oldtc overflow watchdog)
  lanes+=(beam436 oldtclsp oldtc48)  # the external engine on lean-beam and on older toolchains
  lanes+=(oldtc43)  # a server that lacks a request (4.3.0 has no rename)
  lanes+=(oldtc435)  # the plain server of the Lean release before IDEiL's own (4.35.0)
  lanes+=(elandefault oldtcstop)  # no lean-toolchain (elan's choice); a worker that stops
  lanes+=(plugins runtime)  # Lake's plugins in the shared-runtime worker; its check and fallback
  lanes+=(bundled)  # the libraries that come with the app
  lanes+=(cadhosts)  # private compiler, Lake and both worker programs
  lanes+=(cad)  # the #cad command of the library that comes with the app
  lanes+=(census)  # the symbols of the programs that run #cad against the rule of #cad
  lanes+=(cadscan)  # the rules of the scan of #cad, the key of its memo, the numbers it refuses, the functions of leancad that its list needs, by data alone
  lanes+=(cadworker)  # the CAD worker and its supervisor
  lanes+=(cadlinks)  # from a face to the source text that made it
  lanes+=(cadfeatures)  # the features of a part, the state of each and the part up to one
  lanes+=(cadedits)  # changes of the features of a part
  lanes+=(cadretire)  # CAD process identity and withdrawal of trust
  lanes+=(helpers)  # a worker whose document starts a process with the default streams
  lanes+=(lakerule)  # Lake only under the project's toolchain; the environment of servers and workers
  lanes+=(lookup)  # a command-line run's Lake lookup runs to its end; no verdict without the project's options
  for l in "${lanes[@]}"; do printf '%s\tENGINE_LANE=%s bash %q\n' "${l/:/_}" "$l" "$here/run.sh" >>"$jobs"; done
  python3 -I "$root/scripts/par.py" --logs "$out/par" --title engine --first rok,beam436,oldtclsp,oldtc48,misc,watchdog,lakeproj,status,feat_complete,feat_actions "$jobs" >"$out/par/par.out" 2>&1
  # a failed lane runs once more alone (scripts/retry_rule.py): RETRIED, a counted pass, only when every check
  # that failed the first time (its `FAIL <name>` lines) is timing-bound (scripts/timing-bound.txt); FLAKY, a
  # failure with the first log kept as <lane>.first.log, otherwise
  python3 -I "$root/scripts/retry_rule.py" rerun --runner engine --jobs "$jobs" --logs "$out/par" --checks '^FAIL (.*)' \
    >"$out/par/retry.out" 2>&1
  # the checks on other lanes' outputs, after them, under the same rule
  mkdir -p "$out/par/post"; printf 'post\tENGINE_LANE=post bash %q\n' "$here/run.sh" >"$out/par/post/jobs.tsv"
  python3 -I "$root/scripts/par.py" -j 1 --logs "$out/par/post" --title engine "$out/par/post/jobs.tsv" >"$out/par/post/par.out" 2>&1
  python3 -I "$root/scripts/retry_rule.py" rerun --runner engine --jobs "$out/par/post/jobs.tsv" --logs "$out/par/post" \
    --checks '^FAIL (.*)' >>"$out/par/retry.out" 2>&1
  cp "$out/par/post/post.log" "$out/par/post.log" 2>/dev/null
  lanes+=(post)
  P=0; F=0
  for l in "${lanes[@]}"; do
    log="$out/par/${l/:/_}.log"
    st="$(awk -F'\t' -v f="${l/:/_}" '$1 == f { print $2 }' "$out/par/summary.tsv" "$out/par/post/summary.tsv" 2>/dev/null | head -1)"
    sed '$d' "$log"
    p=$(tail -1 "$log" | sed -n 's/^engine tests: \([0-9]*\) passed, \([0-9]*\) failed$/\1/p')
    f=$(tail -1 "$log" | sed -n 's/^engine tests: \([0-9]*\) passed, \([0-9]*\) failed$/\2/p')
    [ -n "$p" ] || { echo "FAIL lane $l: no result line (log $log)"; f=1; p=0; }
    # a lane that passed only on its retry and is not timing-bound counts as one failed check
    [ "$st" = FLAKY ] && { echo "FAIL lane $l: FLAKY (failed, then passed alone; first log ${log%.log}.first.log)"; f=$((f + 1)); }
    P=$((P + p)); F=$((F + f)); [ "${f:-1}" = 0 ] || echo "  (lane $l: log $log)"
  done
  grep -E '^engine: (RETRIED|FLAKY|FAIL): ' "$out/par/retry.out"
  echo "engine tests: $P passed, $F failed"
  [ $F -eq 0 ]; exit $?
fi
# a lane shares the parent's directory; a lane run alone (a fresh worktree) makes it
[ -z "${ENGINE_LANE:-}" ] && rm -rf "$out"; mkdir -p "$out"

pass=0; fail=0
# norm <file>: print the file with runs of whitespace squeezed to one space, the edges trimmed and
# empty lines removed, so outputs compare independent of layout.
norm() { sed -e 's/[[:space:]]\+/ /g' -e 's/^ //' -e 's/ $//' "$1" | sed -e '/^$/d'; }
check() { # name expected actual
  if diff <(norm "$2") <(norm "$3") >"$out/diff.${ENGINE_LANE/:/_}.tmp" 2>&1; then
    pass=$((pass+1))
  else
    fail=$((fail+1)); echo "FAIL $1"; sed 's/^/    /' "$out/diff.${ENGINE_LANE/:/_}.tmp"
  fi
}

run_one() { # engine kind(diags|goals) pos file outfile
  local e=$1 kind=$2 pos=$3 f=$4 o=$5 rc
  if [ "$kind" = diags ]; then
    "$bin" --engine "$e" --timeout 60000 --diags "$f" >"$o" 2>"$o.err"; rc=$?
  else
    "$bin" --engine "$e" --timeout 60000 --goals "$pos" "$f" >"$o" 2>"$o.err"; rc=$?
  fi
  if [ $rc -ne 0 ]; then
    fail=$((fail+1)); echo "FAIL $(basename "$o"): exit $rc"; sed 's/^/    /' "$o.err"
  fi
}

# the fixture has a `sorry` and a `where` helper (Lean's only `function` token)
expect_line() { # name extended-regex file
  if grep -Eq -- "$2" "$3" 2>/dev/null; then
    pass=$((pass+1))
  else
    fail=$((fail+1)); echo "FAIL $1 (want /$2/)"; sed 's/^/    /' "$3" 2>/dev/null | head -30
  fi
}
expect_proj() { # name expected-substring-or-empty actual-file
  if { [ -z "$2" ] && [ ! -s "$3" ]; } || { [ -n "$2" ] && grep -qF -- "$2" "$3"; }; then
    pass=$((pass+1))
  else
    fail=$((fail+1)); echo "FAIL $1 (want ${2:-no output})"; sed 's/^/    /' "$3" "$3.err" 2>/dev/null
  fi
}
for f in "$fx"/*.lean; do
  b="$(basename "$f" .lean)"
  lane "fx:$b" || continue  # one lane per fixture
  # diagnostics
  for e in embedded supervised external; do
    run_one "$e" diags "" "$f" "$out/$b.diags.$e"
  done
  if [ $update = 1 ]; then cp "$out/$b.diags.embedded" "$fx/$b.diags.expected"; fi
  for e in embedded supervised external; do
    check "$b.diags [$e]" "$fx/$b.diags.expected" "$out/$b.diags.$e"
  done
  check "$b.diags [embedded vs supervised]" "$out/$b.diags.embedded" "$out/$b.diags.supervised"
  check "$b.diags [embedded vs external]" "$out/$b.diags.embedded" "$out/$b.diags.external"
  # goals: one expected file per queried position, named <b>.goals.<L>_<C>.expected
  for g in "$fx/$b".goals.*.expected; do
    [ -e "$g" ] || continue
    tag="${g#"$fx/$b".goals.}"; tag="${tag%.expected}"
    pos="${tag/_/:}"
    for e in embedded supervised external; do
      run_one "$e" goals "$pos" "$f" "$out/$b.goals.$tag.$e"
    done
    if [ $update = 1 ]; then cp "$out/$b.goals.$tag.embedded" "$g"; fi
    for e in embedded supervised external; do
      check "$b.goals@$pos [$e]" "$g" "$out/$b.goals.$tag.$e"
    done
    check "$b.goals@$pos [embedded vs supervised]" "$out/$b.goals.$tag.embedded" "$out/$b.goals.$tag.supervised"
    check "$b.goals@$pos [embedded vs external]" "$out/$b.goals.$tag.embedded" "$out/$b.goals.$tag.external"
  done
done

# editor-feature modes are embedded-only (the external engine prints
# `unavailable`); one expected file per mode and position,
# <b>.<mode>.<L>_<C>.expected, compared against the embedded engine and the
# supervised engine, which must also agree with each other.
# Rename files are <b>.rename.<L>_<C>_<NEW>.expected (NEW without `_`), the
# outline is <b>.symbols.expected, semantic tokens <b>.tokens.expected;
# completion is <b>.complete.<L>_<C>.expected (top 20 items).
# goals2spans is --goals-structured --spans (run with IDEIL_SPANS_CHECK=1; a
# `stripTags != pretty` report on stderr fails the case).
feature_flag() { # mode -> ideil-engine flag
  case "$1" in
    hover) echo --hover ;;
    goals2|goals2spans) echo --goals-structured ;;
    def) echo --def ;;
    refs) echo --refs ;;
    complete) echo --complete ;;
    actions) echo --code-actions ;;
    *) echo "" ;;
  esac
}
for mode in hover goals2 goals2spans def refs complete actions; do
  lane "feat:$mode" || continue  # one lane per mode
  flag="$(feature_flag "$mode")"
  extra=(); [ "$mode" = goals2spans ] && extra=(--spans)
  for g in "$fx"/*."$mode".*.expected; do
    [ -e "$g" ] || continue
    name="$(basename "$g" .expected)"; b="${name%%."$mode".*}"; tag="${name#"$b.$mode".}"
    pos="${tag/_/:}"
    for e in embedded supervised; do
      o="$out/$b.$mode.$tag.$e"
      IDEIL_SPANS_CHECK=1 "$bin" --engine "$e" --timeout 60000 "$flag" "$pos" "$fx/$b.lean" ${extra[@]+"${extra[@]}"} >"$o" 2>"$o.err"; rc=$?
      if [ $rc -ne 0 ]; then
        fail=$((fail+1)); echo "FAIL $b.$mode@$pos [$e]: exit $rc"; sed 's/^/    /' "$o.err"; continue
      fi
      if grep -q IDEIL_SPANS_CHECK "$o.err"; then
        fail=$((fail+1)); echo "FAIL $b.$mode@$pos [$e]: span text differs from pretty"; sed 's/^/    /' "$o.err"
      fi
      if [ $update = 1 ] && [ "$e" = embedded ]; then cp "$o" "$g"; fi
      check "$b.$mode@$pos [$e]" "$g" "$o"
    done
    check "$b.$mode@$pos [embedded vs supervised]" "$out/$b.$mode.$tag.embedded" "$out/$b.$mode.$tag.supervised"
  done
done
if lane rename; then
for g in "$fx"/*.rename.*.expected; do
  [ -e "$g" ] || continue
  name="$(basename "$g" .expected)"; b="${name%%.rename.*}"; tag="${name#"$b.rename".}"
  new="${tag##*_}"; pos="${tag%_*}"; pos="${pos/_/:}"
  for e in embedded supervised; do
    o="$out/$b.rename.$tag.$e"
    "$bin" --engine "$e" --timeout 60000 --rename "$pos" "$new" "$fx/$b.lean" >"$o" 2>"$o.err"; rc=$?
    if [ $rc -ne 0 ]; then
      fail=$((fail+1)); echo "FAIL $b.rename@$pos [$e]: exit $rc"; sed 's/^/    /' "$o.err"; continue
    fi
    if [ $update = 1 ] && [ "$e" = embedded ]; then cp "$o" "$g"; fi
    check "$b.rename@$pos->$new [$e]" "$g" "$o"
  done
  check "$b.rename@$pos->$new [embedded vs supervised]" "$out/$b.rename.$tag.embedded" "$out/$b.rename.$tag.supervised"
done
fi  # rename
if lane hovergoal; then
# hover inside goals, <b>.hovergoal.<L>_<C>_<G>_<P>_<LINE>_<COL>.expected
# (`--hover-goal L:C G P LINE:COL`, P = t | h<i> | v<i>; LINE:COL 0-based into the part)
for g in "$fx"/*.hovergoal.*.expected; do
  [ -e "$g" ] || continue
  name="$(basename "$g" .expected)"; b="${name%%.hovergoal.*}"; tag="${name#"$b.hovergoal".}"
  IFS=_ read -r hl hc hg hp hline hcol <<<"$tag"
  for e in embedded supervised; do
    o="$out/$b.hovergoal.$tag.$e"
    "$bin" --engine "$e" --timeout 60000 --hover-goal "$hl:$hc" "$hg" "$hp" "$hline:$hcol" "$fx/$b.lean" >"$o" 2>"$o.err"; rc=$?
    if [ $rc -ne 0 ]; then
      fail=$((fail+1)); echo "FAIL $b.hovergoal@$tag [$e]: exit $rc"; sed 's/^/    /' "$o.err"; continue
    fi
    if [ $update = 1 ] && [ "$e" = embedded ]; then cp "$o" "$g"; fi
    check "$b.hovergoal@$tag [$e]" "$g" "$o"
  done
  check "$b.hovergoal@$tag [embedded vs supervised]" "$out/$b.hovergoal.$tag.embedded" "$out/$b.hovergoal.$tag.supervised"
done
fi  # hovergoal
if lane symbols; then
for g in "$fx"/*.symbols.expected; do
  [ -e "$g" ] || continue
  b="$(basename "$g" .symbols.expected)"
  for e in embedded supervised; do
    o="$out/$b.symbols.$e"
    "$bin" --engine "$e" --timeout 60000 --symbols "$fx/$b.lean" >"$o" 2>"$o.err"; rc=$?
    if [ $rc -ne 0 ]; then
      fail=$((fail+1)); echo "FAIL $b.symbols [$e]: exit $rc"; sed 's/^/    /' "$o.err"; continue
    fi
    if [ $update = 1 ] && [ "$e" = embedded ]; then cp "$o" "$g"; fi
    check "$b.symbols [$e]" "$g" "$o"
  done
  check "$b.symbols [embedded vs supervised]" "$out/$b.symbols.embedded" "$out/$b.symbols.supervised"
  # the external engine answers `textDocument/documentSymbol` with the same outline
  o="$out/$b.symbols.external"
  if "$bin" --engine external --timeout 60000 --symbols "$fx/$b.lean" >"$o" 2>"$o.err"; then
    check "$b.symbols [external]" "$g" "$o"
  else
    fail=$((fail+1)); echo "FAIL $b.symbols [external]: exit $?"; sed 's/^/    /' "$o.err"
  fi
done
fi  # symbols
if lane tokens; then
for g in "$fx"/*.tokens.expected; do
  [ -e "$g" ] || continue
  b="$(basename "$g" .tokens.expected)"
  for e in embedded supervised; do
    o="$out/$b.tokens.$e"
    "$bin" --engine "$e" --timeout 60000 --tokens "$fx/$b.lean" >"$o" 2>"$o.err"; rc=$?
    if [ $rc -ne 0 ]; then
      fail=$((fail+1)); echo "FAIL $b.tokens [$e]: exit $rc"; sed 's/^/    /' "$o.err"; continue
    fi
    if [ $update = 1 ] && [ "$e" = embedded ]; then cp "$o" "$g"; fi
    check "$b.tokens [$e]" "$g" "$o"
  done
  check "$b.tokens [embedded vs supervised]" "$out/$b.tokens.embedded" "$out/$b.tokens.supervised"
done
fi  # tokens
if lane status; then
# declaration status, <b>.status.expected (embedded only)
for g in "$fx"/*.status.expected; do
  [ -e "$g" ] || continue
  b="$(basename "$g" .status.expected)"
  for e in embedded supervised; do
    o="$out/$b.status.$e"
    "$bin" --engine "$e" --timeout 60000 --decl-status "$fx/$b.lean" >"$o" 2>"$o.err"; rc=$?
    if [ $rc -ne 0 ]; then
      fail=$((fail+1)); echo "FAIL $b.status [$e]: exit $rc"; sed 's/^/    /' "$o.err"; continue
    fi
    if [ $update = 1 ] && [ "$e" = embedded ]; then cp "$o" "$g"; fi
    check "$b.status [$e]" "$g" "$o"
  done
  check "$b.status [embedded vs supervised]" "$out/$b.status.embedded" "$out/$b.status.supervised"
done
fi  # status
if lane scratch; then
# the scratchpad. <b>.scratch.in holds the commands evaluated after <b>.lean's last
# command (`--scratch "$(cat in)"`), <b>.scratch.expected the `L:C severity: message` lines; the
# embedded and supervised engines must agree, the external engine prints `unavailable: <why>`.
for g in "$fx"/*.scratch.in; do
  [ -e "$g" ] || continue
  b="$(basename "$g" .scratch.in)"; exp="$fx/$b.scratch.expected"
  for e in embedded supervised; do
    o="$out/$b.scratch.$e"
    "$bin" --engine "$e" --timeout 60000 --scratch "$(cat "$g")" "$fx/$b.lean" >"$o" 2>"$o.err"; rc=$?
    if [ $rc -ne 0 ]; then
      fail=$((fail+1)); echo "FAIL $b.scratch [$e]: exit $rc"; sed 's/^/    /' "$o.err"; continue
    fi
    if [ $update = 1 ] && [ "$e" = embedded ]; then cp "$o" "$exp"; fi
    check "$b.scratch [$e]" "$exp" "$o"
  done
  check "$b.scratch [embedded vs supervised]" "$out/$b.scratch.embedded" "$out/$b.scratch.supervised"
done
"$bin" --engine external --scratch "#eval 1" "$fx/scratch.lean" >"$out/external-scratch.out" 2>"$out/external-scratch.err"; rc=$?
# a feature the route's server does not offer prints `unavailable: <why>` (the external engine on
# plain `lean --server`: the scratchpad needs lean-beam), one line, exit 0
if [ $rc -eq 0 ] && [ "$(wc -l <"$out/external-scratch.out" | tr -d ' ')" = 1 ] &&
    grep -Eq '^unavailable: The scratchpad needs lean-beam \(a project on Lean [0-9.]+ or newer\)' "$out/external-scratch.out"; then
  pass=$((pass+1))
else
  fail=$((fail+1)); echo "FAIL external --scratch prints unavailable with its reason: exit $rc"
  sed 's/^/    /' "$out/external-scratch.out" "$out/external-scratch.err"
fi
fi  # scratch
if lane post; then  # checks on other lanes' outputs (run after them)
expect_line "features.tokens lists a sorryLike token" '^[0-9]+:[0-9]+\+[0-9]+ sorryLike$' "$out/features.tokens.embedded"
expect_line "features.tokens lists a function token" '^[0-9]+:[0-9]+\+[0-9]+ function$' "$out/features.tokens.embedded"
expect_line "features.tokens ends with covered/complete" '^covered=[0-9]+ complete=true$' "$out/features.tokens.embedded"
# `Nat.su|`: Lean labels the item relative to the typed namespace (`succ`)
expect_line "features.complete@37:24 lists Nat.succ with a type in the top 20" \
  "^(Nat\.)?succ"$'\t'"function"$'\t'".+" "$out/features.complete.37_24.embedded"
# transitive sorry, unused variable, goalsAccomplished, mutual members
expect_line "status: viaHoled is sorry" ' viaHoled( .*)? sorry( |$)' "$out/status.status.embedded"
expect_line "status: dropsArg is warning" ' dropsArg( .*)? warning( |$)' "$out/status.status.embedded"
expect_line "status: fine is accomplished" ' fine( .*)? accomplished( |$)' "$out/status.status.embedded"
expect_line "status: isOdd is ok" ' isOdd( .*)? ok( |$)' "$out/status.status.embedded"
expect_line "status: complete" 'complete=true' "$out/status.status.embedded"
expect_line "features.goals2@21:17 is accomplished" '^accomplished$' "$out/features.goals2.21_17.embedded"
expect_line "actions@2:3 offers Try this: exact Nat.add_comm a b" "^Try this: exact Nat.add_comm a b"$'\t' "$out/actions.actions.2_3.embedded"
expect_line "actions@3:17 inserts _" "^  3:17-3:17 -> _$" "$out/actions.actions.3_17.embedded"
# `Try exact? here` on the sorry runs exact? and offers its suggestion
expect_line "sorryaction@1:46 offers Try this: exact Nat.add_comm a b" "^Try this: exact Nat.add_comm a b"$'\t' "$out/sorryaction.actions.1_46.supervised"
expect_line "sorryterm@3:3 says exact? found nothing" "unavailable: exact\\? found nothing$" "$out/sorryterm.actions.3_3.embedded"
# the file's `two` is in scope; `#check` prints the signature; `(1 : Nat) / 0` is 0
expect_line "scratch: #eval two + two is 4" '^1:1 info: 4$' "$out/scratch.scratch.embedded"
expect_line "scratch: #check Nat.add_comm" '^2:1 info: Nat.add_comm' "$out/scratch.scratch.supervised"
expect_line "scratch: #eval (1 : Nat) / 0" '^3:1 info: 0$' "$out/scratch.scratch.embedded"
expect_line "features.hovergoal@18:24 n m : Nat is a const defined in Init/Prelude.lean" \
  '^def \$SYSROOT/src/lean/Init/Prelude\.lean ' "$out/features.hovergoal.18_24_0_h1_0_0.embedded"
fi  # post
if lane misc; then  # audit, comparator, unavailable modes, scenarios, failures
# the usage text names every mode the module docstring lists
"$bin" --no-such-flag >"$out/usage.out" 2>&1
for m in --diags --watch --then --export --serve --header-cycles --check --hover-goal; do
  expect_line "usage names $m" "(^|[^-a-z])$m " "$out/usage.out"
done
# a message of the checked file that holds control sequences (ESC, BEL, the C1 control CSI, CR) reaches
# the terminal with each control as its picture: no control byte on standard output or error
printf '%s\n' '#print "a\x1b[2Jb\x07c\u009bd\re"' >"$out/printed-controls.lean"
for e in embedded supervised; do
  o="$out/printed-controls.$e"
  "$bin" --engine "$e" --timeout 60000 --diags "$out/printed-controls.lean" >"$o" 2>"$o.err"; rc=$?
  # the bytes as hexadecimal on one line: a C0 control but a line break or tab, DEL, or C1 (c2 8x, c2 9x)
  hexes=" $(LC_ALL=C od -An -v -tx1 "$o" "$o.err" | tr -s ' \n' '  ') "
  if [ $rc -eq 0 ] && grep -qF 'a␛[2Jb␇c' "$o" \
      && ! printf '%s' "$hexes" | grep -Eq ' (0[1-8]|0[b-f]|1[0-9a-f]|7f) | c2 [89][0-9a-f] '; then
    pass=$((pass+1))
  else
    fail=$((fail+1)); echo "FAIL printed controls: a message's control sequences shown as pictures [$e] (exit $rc)"
    LC_ALL=C od -c "$o" | head -5 | sed 's/^/    /'
  fi
done
# the same on standard error: the failure line for a file that is not there names it with its picture
o="$out/printed-controls.missing"
"$bin" --engine embedded --diags "$out/missing-$(printf '\033')[2J.lean" >"$o" 2>"$o.err"; rc=$?
hexes=" $(LC_ALL=C od -An -v -tx1 "$o.err" | tr -s ' \n' '  ') "
if [ $rc -ne 0 ] && grep -qF 'missing-␛[2J.lean' "$o.err" \
    && ! printf '%s' "$hexes" | grep -Eq ' (0[1-8]|0[b-f]|1[0-9a-f]|7f) | c2 [89][0-9a-f] '; then
  pass=$((pass+1))
else
  fail=$((fail+1)); echo "FAIL printed controls: a failure line on standard error names a file with its picture (exit $rc)"
  LC_ALL=C od -c "$o.err" | head -5 | sed 's/^/    /'
fi
# --export prints NDJSON to standard output: a string that holds DEL and C1 controls (the first and the
# last, CSI, NEL) is written with JSON's \u escapes, so the terminal gets none of those bytes and a JSON
# reader the same text
printf '%s\n' 'def printedExport : String := "a\x7fb\u009b2Jc\u0085d\u0080e\u009ff"' >"$out/printed-export.lean"
o="$out/printed-export.ndjson"
"$bin" --export "$out/printed-export.lean" >"$o" 2>"$o.err"; rc=$?
hexes=" $(LC_ALL=C od -An -v -tx1 "$o" | tr -s ' \n' '  ') "
if [ $rc -eq 0 ] && grep -qF 'a\u007fb\u009b2Jc\u0085d\u0080e\u009ff' "$o" \
    && ! printf '%s' "$hexes" | grep -Eq ' 7f | c2 [89][0-9a-f] '; then
  pass=$((pass+1))
else
  fail=$((fail+1)); echo "FAIL printed controls: --export writes DEL and C1 controls as JSON escapes (exit $rc)"
  grep -F 'printedExport' "$o" | head -3 | LC_ALL=C od -c | head -5 | sed 's/^/    /'
fi
# Comparator audit, <b>.audit.expected (embedded only; external prints unavailable)
for g in "$fx"/*.audit.expected; do
  [ -e "$g" ] || continue
  b="$(basename "$g" .audit.expected)"; o="$out/$b.audit.embedded"
  "$bin" --engine embedded --timeout 60000 --audit "$fx/$b.lean" >"$o" 2>"$o.err"; rc=$?
  if [ $rc -ne 0 ]; then
    fail=$((fail+1)); echo "FAIL $b.audit: exit $rc"; sed 's/^/    /' "$o.err"; continue
  fi
  if [ $update = 1 ]; then cp "$o" "$g"; fi
  check "$b.audit [embedded]" "$g" "$o"
done
expect_line "audit: viaHoled has sorry via sorryAx" 'viaHoled[[:space:]].*sorry=true.*axioms=.*sorryAx' "$out/status.audit.embedded"
expect_line "audit: fine has no sorry" '^fine'$'\t''theorem'$'\t''1'$'\t''sorry=false' "$out/status.audit.embedded"
"$bin" --engine external --audit "$fx/ok.lean" >"$out/external-audit.out" 2>"$out/external-audit.err"; rc=$?
if [ $rc -eq 0 ] && [ "$(cat "$out/external-audit.out")" = "unavailable" ]; then
  pass=$((pass+1))
else
  fail=$((fail+1)); echo "FAIL external --audit prints unavailable: exit $rc"
  sed 's/^/    /' "$out/external-audit.out" "$out/external-audit.err"
fi
# the Comparator pair (fixtures/comparator/<b>.audit.expected) under embedded and
# supervised; the Solution matches the Challenge except for one sorry
for g in "$fx"/comparator/*.audit.expected; do
  [ -e "$g" ] || continue
  b="$(basename "$g" .audit.expected)"
  for e in embedded supervised; do
    o="$out/comparator-$b.audit.$e"
    "$bin" --engine "$e" --timeout 60000 --audit "$fx/comparator/$b.lean" >"$o" 2>"$o.err"; rc=$?
    if [ $rc -ne 0 ]; then
      fail=$((fail+1)); echo "FAIL comparator/$b.audit [$e]: exit $rc"; sed 's/^/    /' "$o.err"; continue
    fi
    if [ $update = 1 ] && [ "$e" = embedded ]; then cp "$o" "$g"; fi
    check "comparator/$b.audit [$e]" "$g" "$o"
  done
done
expect_line "comparator: Solution's double_even has sorry" '^double_even'$'\t''theorem'$'\t''9'$'\t''sorry=true' "$out/comparator-Solution.audit.embedded"
expect_line "comparator: Solution's double_eq has no sorry" '^double_eq'$'\t''theorem'$'\t''6'$'\t''sorry=false' "$out/comparator-Solution.audit.supervised"
# (`--symbols` works with the external engine, checked above and below)
# the features only IDEiL's own engines have are refused by the external engine; the server answers
# the others (`double` at 6:5 of ok.lean, through IDEiL's own `lean --server` for a loose file)
for flag in "--decl-status" "--audit" "--hover-goal 2:3 0 t 0:0"; do
  # shellcheck disable=SC2086
  "$bin" --engine external $flag "$fx/ok.lean" >"$out/external-feature.out" 2>"$out/external-feature.err"; rc=$?
  if [ $rc -eq 0 ] && [ "$(cat "$out/external-feature.out")" = "unavailable" ]; then
    pass=$((pass+1))
  else
    fail=$((fail+1)); echo "FAIL external $flag prints unavailable: exit $rc"
    sed 's/^/    /' "$out/external-feature.out" "$out/external-feature.err"
  fi
done
for flag in "--hover 6:5" "--def 6:5" "--refs 6:5"; do
  # shellcheck disable=SC2086
  "$bin" --engine external --timeout 120000 $flag "$fx/ok.lean" >"$out/external-feature.out" 2>"$out/external-feature.err"; rc=$?
  if [ $rc -eq 0 ] && [ -s "$out/external-feature.out" ] && ! grep -q '^unavailable' "$out/external-feature.out" && ! grep -qx none "$out/external-feature.out"; then
    pass=$((pass+1))
  else
    fail=$((fail+1)); echo "FAIL external $flag answers: exit $rc"
    sed 's/^/    /' "$out/external-feature.out" "$out/external-feature.err"
  fi
done
fi  # misc
if lane post; then
# the toolchain target of `Nat.add_comm` is a real file under the sysroot
sysroot="${IDEIL_SUITE_TOOLCHAIN_DIR:-}"  # the pinned toolchain (scripts/env.sh)
defo="$out/features.def.15_61.embedded"
deffile="$(awk 'NR==1 {print $1}' "$defo" 2>/dev/null)"; deffile="${deffile/\$SYSROOT/$sysroot}"
if grep -q '^\$SYSROOT/src/lean/Init/' "$defo" 2>/dev/null && [ -f "$deffile" ]; then
  pass=$((pass+1))
else
  fail=$((fail+1)); echo "FAIL features.def@15:61 resolves to an existing \$SYSROOT/src/lean/Init file (got '$deffile')"
fi
fi  # post

if lane misc; then
# edit / header change / restart sequence (both engines must agree)
for sc in "$fx"/*.scenario.expected; do
  [ -e "$sc" ] || continue
  b="$(basename "$sc" .scenario.expected)"
  for e in embedded supervised external; do
    "$bin" --engine "$e" --scenario "$fx/$b.lean" >"$out/$b.scenario.$e" 2>"$out/$b.scenario.$e.err" \
      || { fail=$((fail+1)); echo "FAIL $b.scenario [$e]: exit $?"; sed 's/^/    /' "$out/$b.scenario.$e.err"; }
  done
  if [ $update = 1 ]; then cp "$out/$b.scenario.embedded" "$sc"; fi
  for e in embedded supervised external; do check "$b.scenario [$e]" "$sc" "$out/$b.scenario.$e"; done
  check "$b.scenario [embedded vs supervised]" "$out/$b.scenario.embedded" "$out/$b.scenario.supervised"
done

# a server that dies immediately must surface as exit 2 with a lastError (IDEiL never runs a
# `lean` from PATH, so the dying server is a project's toolchain: a scratch elan home whose v4.30.0 is
# a script that exits at once). In a project without a manifest IDEiL asks its Lake first, to write one,
# and it is Lake that dies.
fake="$out/fakeelan"; ftc="$fake/elan/toolchains/leanprover--lean4---v4.30.0"; rm -rf "$fake"
mkdir -p "$ftc/bin" "$ftc/lib/lean" "$fake/p/P"
printf '#!/bin/sh\necho "simulated crash" >&2\nexit 3\n' >"$ftc/bin/lean"; cp "$ftc/bin/lean" "$ftc/bin/lake"; chmod +x "$ftc/bin/lean" "$ftc/bin/lake"
printf 'version = "12"\n' >"$fake/elan/settings.toml"; printf 'name = "p"\n' >"$fake/p/lakefile.toml"
printf 'leanprover/lean4:v4.30.0\n' >"$fake/p/lean-toolchain"; printf 'def x := 1\n' >"$fake/p/P/A.lean"
for dead in "lake env failed (3)" "lean --server exited (exit code 3)"; do
  ELAN_HOME="$fake/elan" "$bin" --engine external --timeout 5000 --diags "$fake/p/P/A.lean" >"$out/crash.out" 2>"$out/crash.err"
  rc=$?
  if [ $rc -eq 2 ] && grep -qF "$dead: simulated crash" "$out/crash.err"; then
    pass=$((pass+1))
  else
    fail=$((fail+1)); echo "FAIL dead-server handling: $dead: exit $rc"; sed 's/^/    /' "$out/crash.err"
  fi
  printf '{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "p"}\n' >"$fake/p/lake-manifest.json"
done

# a worker that dies mid-request surfaces as exit 2 with its exit code in lastError
IDEIL_FAULT=worker-exit-on-goals IDEIL_WORKER_EXE="$hbin" "$hbin" --engine supervised --timeout 60000 --goals 3:5 "$fx/ok.lean" \
  >"$out/worker-crash.out" 2>"$out/worker-crash.err"
rc=$?
if [ $rc -eq 2 ] && grep -q "worker exited (exit code 3)" "$out/worker-crash.err"; then
  pass=$((pass+1))
else
  fail=$((fail+1)); echo "FAIL worker crash handling: exit $rc"; sed 's/^/    /' "$out/worker-crash.err"
fi
# a folder command whose work fails (TMPDIR names a missing folder, in a built and trusted project) ends with one
# `engine failure:` line and exit status 2, never an uncaught exception
tdp="$out/tmpdir-proj"; rm -rf "$tdp"; cp -R "$root/tests/fixtures/autobp" "$tdp"
(cd "$tdp" && "$lake" build >/dev/null 2>&1)
IDEIL_TRUST=off TMPDIR="$out/no-such-folder" "$hbin" --auto-blueprint "$tdp" >"$out/tmpdir.out" 2>"$out/tmpdir.err"
rc=$?
if [ $rc -eq 2 ] && grep -q "^engine failure: cannot make a temporary folder in $out/no-such-folder" "$out/tmpdir.err" \
    && ! grep -q "uncaught exception" "$out/tmpdir.err" "$out/tmpdir.out"; then
  pass=$((pass+1))
else
  fail=$((fail+1)); echo "FAIL a missing TMPDIR: exit $rc"; sed 's/^/    /' "$out/tmpdir.err"
fi
# the second checker's verdict comes only from the checker program this build was made with: under a LEAN_SYSROOT
# whose bin/con-leche is another program that prints an acceptance (a stand-in of another size, then a copy of the
# real one with one byte changed), --check gives no verdict (`unavailable`, with the reason) and never `accepted`
fsr="$out/fake-sysroot"; rm -rf "$fsr"; mkdir -p "$fsr/bin"
for d in lib include src; do ln -s "$IDEIL_SUITE_TOOLCHAIN_DIR/$d" "$fsr/$d"; done
for b in "$IDEIL_SUITE_TOOLCHAIN_DIR"/bin/*; do [ "$(basename "$b")" = con-leche ] || ln -s "$b" "$fsr/bin/$(basename "$b")"; done
printf '#!/bin/sh\necho "con-leche: accepted 99 declarations"\n' >"$fsr/bin/con-leche"; chmod +x "$fsr/bin/con-leche"
LEAN_SYSROOT="$fsr" "$bin" --check "$fx/ok.lean" >"$out/fake-checker.out" 2>&1; rc1=$?
cp "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/con-leche" "$fsr/bin/con-leche"
printf 'X' | dd of="$fsr/bin/con-leche" bs=1 seek=4096 conv=notrunc 2>/dev/null
LEAN_SYSROOT="$fsr" "$bin" --check "$fx/ok.lean" >"$out/fake-checker2.out" 2>&1; rc2=$?
"$bin" --check "$fx/ok.lean" >"$out/real-checker.out" 2>&1; rc3=$?
if [ $rc1 -ne 0 ] && [ $rc2 -ne 0 ] && [ $rc3 -eq 0 ] \
    && grep -q "unavailable: .*is not the con-leche this IDEiL was built with (.* bytes" "$out/fake-checker.out" \
    && grep -q "unavailable: .*is not the con-leche this IDEiL was built with (its sha256 differs)" "$out/fake-checker2.out" \
    && ! grep -q "accepted" "$out/fake-checker.out" "$out/fake-checker2.out" && grep -q "accepted" "$out/real-checker.out"; then
  pass=$((pass+1))
else
  fail=$((fail+1)); echo "FAIL a checker that is not the build's gave a verdict: exits $rc1 $rc2 $rc3"
  sed 's/^/    /' "$out/fake-checker.out" "$out/fake-checker2.out" "$out/real-checker.out"
fi
# the shipped engine honours no fault: with the same variable set it answers the goals (exit 0)
IDEIL_FAULT=worker-exit-on-goals "$bin" --engine supervised --timeout 60000 --goals 3:5 "$fx/ok.lean" \
  >"$out/worker-nofault.out" 2>"$out/worker-nofault.err"
rc=$?
if [ $rc -eq 0 ] && ! grep -q "worker exited" "$out/worker-nofault.err"; then
  pass=$((pass+1))
else
  fail=$((fail+1)); echo "FAIL the shipped engine honoured IDEIL_FAULT: exit $rc"; sed 's/^/    /' "$out/worker-nofault.err"
fi
# a missing worker executable is an engine failure (exit 2), not a hang: a copy of ideil-engine alone in a
# folder, with no worker beside it and none on the PATH (IDEIL_WORKER_EXE is a test-build hook the shipped
# ideil-engine does not read)
mkdir -p "$out/alone"; rm -f "$out/alone/engine-alone"; cp -c "$bin" "$out/alone/engine-alone"
PATH=/usr/bin:/bin "$out/alone/engine-alone" --engine supervised --diags "$fx/ok.lean" \
  >"$out/worker-missing.out" 2>"$out/worker-missing.err"
rc=$?
if [ $rc -eq 2 ]; then
  pass=$((pass+1))
else
  fail=$((fail+1)); echo "FAIL missing worker: exit $rc"; sed 's/^/    /' "$out/worker-missing.err"
fi
fi  # misc

if lane lakeproj; then  # the Lake package fixture and what builds on it
# imports of a Lake package resolve in both engines (tests/fixtures/lakeproj).
# `lake build` exits 1 there on purpose (Lakeproj/Bad.lean), but A and B get built.
proj="$root/tests/fixtures/lakeproj"
(cd "$proj" && "$lake" build >"$out/lakeproj-build.log" 2>&1)
for e in embedded supervised external; do
  run_one "$e" diags "" "$proj/Lakeproj/B.lean" "$out/lakeproj-B.diags.$e"
  expect_proj "lakeproj B.diags [$e]" "" "$out/lakeproj-B.diags.$e"
  run_one "$e" goals "8:3" "$proj/Lakeproj/B.lean" "$out/lakeproj-B.goals.$e"
  expect_proj "lakeproj B.goals@8:3 [$e]" "⊢ m + m = 2 * m" "$out/lakeproj-B.goals.$e"
  run_one "$e" diags "" "$proj/Lakeproj/Bad.lean" "$out/lakeproj-Bad.diags.$e"
  expect_proj "lakeproj Bad.diags [$e]" "6:9-6:20 error: Unknown identifier" "$out/lakeproj-Bad.diags.$e"
done
# go-to-definition across modules of the package (`double_eq` is in A)
"$bin" --engine embedded --timeout 60000 --def 8:9 "$proj/Lakeproj/B.lean" >"$out/lakeproj-B.def" 2>"$out/lakeproj-B.def.err"
expect_proj "lakeproj B.def@8:9 [embedded]" '$ROOT/Lakeproj/A.lean 5:1-5:56 sel 5:9-5:18 Lakeproj.A' "$out/lakeproj-B.def"
# the worker gets the parent's Lake search path and source roots as arguments
"$bin" --engine supervised --timeout 60000 --def 8:9 "$proj/Lakeproj/B.lean" >"$out/lakeproj-B.def.sup" 2>"$out/lakeproj-B.def.sup.err"
check "lakeproj B.def@8:9 [embedded vs supervised]" "$out/lakeproj-B.def" "$out/lakeproj-B.def.sup"
# go-to-definition on an import line lands on the imported module's file: a plain `import`, and each
# import form of the module system (`public`, `meta`, `public meta`, `all`, `meta … all`)
for at in "B.lean 1:10" "ModForms.lean 3:20" "ModForms.lean 4:18" "ModForms.lean 5:25" \
    "ModForms.lean 6:15" "ModForms.lean 7:20"; do
  set -- $at
  want='$ROOT/Lakeproj/A.lean 1:1-1:1'; [ "$1" = B.lean ] || want='$ROOT/Lakeproj/ModTarget.lean 1:1-1:1'
  "$bin" --engine embedded --timeout 60000 --def "$2" "$proj/Lakeproj/$1" >"$out/lakeproj-import.$1.$2" \
    2>"$out/lakeproj-import.$1.$2.err"
  expect_proj "lakeproj $1.def@$2, an import line [embedded]" "$want" "$out/lakeproj-import.$1.$2"
done
# optional: a Mathlib target resolves into .lake/packages (scripts/mathlib-check.sh project)
if [ -n "${IDEIL_MATHLIB_DIR:-}" ] && [ -f "$IDEIL_MATHLIB_DIR/Check/Basic.lean" ]; then
  "$bin" --engine embedded --timeout 180000 --def 13:9 "$IDEIL_MATHLIB_DIR/Check/Basic.lean" \
    >"$out/mathlib.def" 2>"$out/mathlib.def.err"
  expect_proj "mathlib Basic.def@13:9 (le_antisymm) [embedded]" \
    '$ROOT/.lake/packages/mathlib/Mathlib/Order/Defs/PartialOrder.lean' "$out/mathlib.def"
else
  echo "SKIP mathlib --def (IDEIL_MATHLIB_DIR not set)"
fi
fi  # lakeproj
if lane lookup; then
# A file named on the command line is elaborated with the options its project sets, as `lean` run by
# Lake elaborates it, in a folder no trust record covers (the suite's scratch home has none: the engine
# program reads no test hook). Projects made here:
#   slow   its lakefile keeps every Lake run busy for 1.2 s (a target that sleeps) and sets
#          warn.sorry=false; Open.lean has a `sorry`. Lean under Lake reports nothing for it. An engine
#          whose lookup was cut short elaborated it without the option and reported the warning.
#   lost   autoImplicit=false; B.lean elaborates only with autoImplicit on. Built, the engine reports
#          Lean's error. With its import A.lean edited and not rebuilt Lake gives no answer for B: the
#          engine says so on standard error, exits 3, and --check gives no verdict.
#   spell  (below) one file, each spelling of its path.
#   quit   (below) the engine program ends while it asks Lake.
#   roots  (below) the inputs a check lists.
lk="$(cd "$(mktemp -d /tmp/ideil-lookup.XXXXXX)" && pwd -P)"
mkdir -p "$lk/slow/Slow" "$lk/lost/Lost"
cp "$root/lean-toolchain" "$lk/slow/lean-toolchain"; cp "$root/lean-toolchain" "$lk/lost/lean-toolchain"
cat >"$lk/slow/lakefile.lean" <<'LAKEFILE'
import Lake
open Lake DSL

package slowlookup where
  leanOptions := #[⟨`warn.sorry, false⟩]

/-- Keeps every Lake run of this project busy for a while. -/
target slow : Unit := Job.async do
  IO.sleep 1200

@[default_target]
lean_lib Slow where
  extraDepTargets := #[`slow]
LAKEFILE
printf 'theorem Slow.base : True := trivial\n' >"$lk/slow/Slow/Base.lean"
printf 'import Slow.Base\n\ntheorem Slow.open : 1 + 1 = 2 := sorry\n' >"$lk/slow/Slow/Open.lean"
printf 'import Slow.Base\nimport Slow.Open\n' >"$lk/slow/Slow.lean"
(cd "$lk/slow" && "$lake" build >"$out/lookup-slow-build.log" 2>&1) || { echo "lookup: the slow project did not build"; cat "$out/lookup-slow-build.log"; }
# the fixture tells the two apart: Lean with the project's options is silent, Lean without them warns
(cd "$lk/slow" && "$lake" lean Slow/Open.lean >"$out/lookup-slow.lean" 2>&1)
(cd "$lk/slow" && "$lake" env lean Slow/Open.lean >"$out/lookup-slow.plain" 2>&1)
expect_proj "lookup: Lean under Lake reports nothing for the slow project's file" "" "$out/lookup-slow.lean"
expect_line "lookup: Lean without the project's options reports the sorry (the fixture's control)" "warning: declaration uses .sorry." "$out/lookup-slow.plain"
t0=$(date +%s); (cd "$lk/slow" && "$lake" --no-build setup-file Slow/Open.lean >/dev/null 2>&1); t1=$(date +%s)
if [ $((t1 - t0)) -ge 1 ]; then pass=$((pass+1)); else fail=$((fail+1)); echo "FAIL lookup: the slow project's lookup took under a second (the fixture no longer outlasts a trust re-check)"; fi
for e in embedded supervised; do
  o="$out/lookup-slow.diags.$e"
  "$bin" --engine "$e" --timeout 60000 --diags "$lk/slow/Slow/Open.lean" >"$o" 2>"$o.err"; rc=$?
  if [ $rc -eq 0 ] && [ ! -s "$o" ] && ! grep -q '^project:' "$o.err"; then pass=$((pass+1))
  else fail=$((fail+1)); echo "FAIL lookup: a command-line run's diagnostics equal Lean's with the project's options [$e] (exit $rc)"; sed 's/^/    /' "$o" "$o.err"; fi
done
printf 'name = "lost"\ndefaultTargets = ["Lost"]\n\n[leanOptions]\nautoImplicit = false\n\n[[lean_lib]]\nname = "Lost"\n' >"$lk/lost/lakefile.toml"
printf 'def Lost.a : Nat := 1\n' >"$lk/lost/Lost/A.lean"
printf 'import Lost.A\ntheorem Lost.len_eq (xs : List α) : xs.length = xs.length := rfl\n' >"$lk/lost/Lost/B.lean"
printf 'import Lost.A\n' >"$lk/lost/Lost.lean"
(cd "$lk/lost" && "$lake" build >"$out/lookup-lost-build.log" 2>&1) || { echo "lookup: the options project did not build"; cat "$out/lookup-lost-build.log"; }
for e in embedded supervised; do
  o="$out/lookup-lost.built.$e"
  "$bin" --engine "$e" --timeout 60000 --diags "$lk/lost/Lost/B.lean" >"$o" 2>"$o.err"; rc=$?
  if [ $rc -eq 0 ] && grep -q '^2:[0-9-]*:[0-9]* error' "$o" && ! grep -q '^project:' "$o.err"; then pass=$((pass+1))
  else fail=$((fail+1)); echo "FAIL lookup: with its import built, the file gets Lean's error under autoImplicit=false [$e] (exit $rc)"; sed 's/^/    /' "$o" "$o.err"; fi
done
printf 'def Lost.a : Nat := 1\n-- edited, not rebuilt\n' >"$lk/lost/Lost/A.lean"
for e in embedded supervised; do
  o="$out/lookup-lost.stale.$e"
  "$bin" --engine "$e" --timeout 60000 --diags "$lk/lost/Lost/B.lean" >"$o" 2>"$o.err"; rc=$?
  if [ $rc -eq 3 ] && grep -q '^project: .*not built' "$o.err" && grep -q "^project: the project's settings" "$o.err"; then pass=$((pass+1))
  else fail=$((fail+1)); echo "FAIL lookup: an import edited and not rebuilt: the answer says it was made without the project's settings, exit 3 [$e] (exit $rc)"; sed 's/^/    /' "$o" "$o.err"; fi
  o="$out/lookup-lost.check.$e"
  "$bin" --engine "$e" --timeout 60000 --check "$lk/lost/Lost/B.lean" >"$o" 2>"$o.err"; rc=$?
  if [ $rc -eq 3 ] && [ ! -s "$o" ] && grep -q "^project: the project's settings" "$o.err"; then pass=$((pass+1))
  else fail=$((fail+1)); echo "FAIL lookup: an import edited and not rebuilt: --check gives no verdict, exit 3 [$e] (exit $rc)"; sed 's/^/    /' "$o" "$o.err"; fi
done
# spell   autoImplicit=false; Doc.lean imports the app's CAD library, which an engine gives only the settings
#         that Lake confirmed for the open file. It has a block of the sides 2, 3 and 4, and a theorem that needs
#         autoImplicit. The engine runs in the project's folder and is given the file by each spelling of its path
#         (relative, with a dot, with two dots, through the system's link /tmp, through a link to the project, through
#         a link to the file): each shows the exact sizes (24 and 52) and Lean's error, and nothing is said on
#         standard error. Aside.lean is beside the project and is named through it: it is a loose file, without
#         the project's options.
mkdir -p "$lk/spell/sub"
cp "$root/lean-toolchain" "$lk/spell/lean-toolchain"
printf 'name = "spell"\n\n[leanOptions]\nautoImplicit = false\n\n[[lean_lib]]\nname = "Doc"\n' >"$lk/spell/lakefile.toml"
printf 'import CadView\nopen LeanKernel Solid\n#cad block (vec 0 0 0) (vec 2 3 4)\ntheorem free (x : α) : x = x := rfl\n' >"$lk/spell/Doc.lean"
cp "$lk/spell/Doc.lean" "$lk/Aside.lean"
ln -s Doc.lean "$lk/spell/Alias.lean"; ln -s spell "$lk/linked"
for e in embedded supervised; do
  n=0
  for f in Doc.lean ./Doc.lean sub/../Doc.lean "${lk#/private}/spell/Doc.lean" ../linked/Doc.lean Alias.lean ../Aside.lean; do
    n=$((n+1)); o="$out/lookup-spell.$n.$e"
    (cd "$lk/spell" && "$bin" --engine "$e" --timeout 60000 --diags "$f" >"$o" 2>"$o.err"); rc=$?
    want=1; [ "$f" = ../Aside.lean ] && want=0
    if [ $rc -eq 0 ] && [ ! -s "$o.err" ] && [ "$(wc -l <"$o")" -eq $((1 + want)) ] &&
       grep -q '^3:[0-9-]*:[0-9]* info: volume 24, exact, not proved⏎.*⏎area 52, exact, not proved⏎' "$o" &&
       [ "$(grep -c '^4:[0-9-]*:[0-9]* error: Unknown identifier `α`' "$o")" -eq $want ]; then pass=$((pass+1))
    else fail=$((fail+1)); echo "FAIL lookup: a file has its own settings and sizes when it is named $f [$e] (exit $rc)"; sed 's/^/    /' "$o" "$o.err"; fi
  done
done
# quit    its lakefile writes the process id of each Lake run to `pids`, and keeps every run after the first
#         busy. Doc.lean imports the app's CAD library, so an engine asks Lake when it opens the file and again
#         before the import. The engine program is killed during the second question: its Lake ends too.
mkdir -p "$lk/quit"
cp "$root/lean-toolchain" "$lk/quit/lean-toolchain"
cat >"$lk/quit/lakefile.lean" <<'LAKEFILE'
import Lake
open Lake DSL

package quit

/-- Records each Lake run of this project, and keeps every run after the first busy. -/
target held : Unit := Job.async do
  let h ← IO.FS.Handle.mk "pids" .append
  h.putStrLn (toString (← IO.Process.getPID))
  h.flush
  if (← IO.FS.lines "pids").size > 1 then IO.sleep 120000

lean_lib Doc where
  extraDepTargets := #[`held]
LAKEFILE
printf 'import CadView\nopen LeanKernel Solid\n#cad block (vec 0 0 0) (vec 2 3 4)\n' >"$lk/quit/Doc.lean"
for e in embedded supervised; do
  rm -f "$lk/quit/pids"; o="$out/lookup-quit.$e"
  "$bin" --engine "$e" --timeout 60000 --diags "$lk/quit/Doc.lean" >"$o" 2>"$o.err" & app=$!
  n=0; asked=""
  while [ -z "$asked" ] && [ $n -lt 600 ] && kill -0 "$app" 2>/dev/null; do
    sleep 0.1; n=$((n+1)); asked="$(sed -n 2p "$lk/quit/pids" 2>/dev/null)"
  done
  kill -9 "$app" 2>/dev/null; wait "$app" 2>/dev/null
  n=0; while [ -n "$asked" ] && kill -0 "$asked" 2>/dev/null && [ $n -lt 200 ]; do sleep 0.1; n=$((n+1)); done
  if [ -n "$asked" ] && ! kill -0 "$asked" 2>/dev/null; then pass=$((pass+1))
  else fail=$((fail+1)); echo "FAIL lookup: no Lake is left when the engine program ends during a question to it [$e] (Lake: ${asked:-not asked twice})"
    sed 's/^/    /' "$o" "$o.err"; [ -n "$asked" ] && kill "$asked" 2>/dev/null; fi
done
# roots   the project's own modules named under a toolchain library's name (`Lean.`) and under the
#         name of a package Mathlib depends on (`LeanSearchClient.`): the engine's answer about the
#         inputs of its check counts both, each with its `.olean` and Lake's record of its build (a
#         module is the toolchain's by the folder its build product is in, not by its name); a loose file that imports only the toolchain's library
#         has no inputs to list. A header whose imports did not load (one names no module there
#         is) lists what it looked for, the project's module under `Lean.` among it; a header
#         that was not read (`import` with no module name) gives an answer that is not complete,
#         with its reason, never `unchanged`.
#   mods   a plain file that imports a `module` file: every part of its build product that the
#          import reads is listed (`.olean`, `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`),
#          with Lake's record of its build (`.trace`).
#   cache  the same project with Lake's artifact cache on (the cache in this lane's scratch folder,
#          `LAKE_CACHE_DIR`), built first in a seed checkout so that the project's build takes `A`
#          from the cache and its build folder holds no `.olean` of `A`: the file is checked clean
#          from the files Lake names in the cache, which are listed with Lake's record of the build
#          of `A` (five files and `A.trace`); `A` changed and taken from the cache again, a new check
#          reads the new files and reports the error.
mkdir -p "$lk/roots/Lean" "$lk/roots/LeanSearchClient" "$lk/loose"
cp "$root/lean-toolchain" "$lk/roots/lean-toolchain"
printf 'name = "roots"\ndefaultTargets = ["Roots"]\n[[lean_lib]]\nname = "Roots"\nroots = ["Lean.LocalProbe", "LeanSearchClient.LocalProbe", "Main"]\n' >"$lk/roots/lakefile.toml"
printf 'def localProbeN : Nat := 1\n' >"$lk/roots/Lean/LocalProbe.lean"
printf 'def searchProbeN : Nat := 1\n' >"$lk/roots/LeanSearchClient/LocalProbe.lean"
printf 'import Lean.LocalProbe\nimport LeanSearchClient.LocalProbe\ntheorem probe : localProbeN = searchProbeN := rfl\n' >"$lk/roots/Main.lean"
printf 'import Std.Data.HashMap\ntheorem loose : (1 : Nat) = 1 := rfl\n' >"$lk/loose/Loose.lean"
printf 'import Lean.LocalProbe\nimport NoSuchPackage.Module\ntheorem lost : localProbeN = 1 := rfl\n' >"$lk/roots/Lost.lean"
printf 'import\n\ntheorem unread : True := trivial\n' >"$lk/loose/Unread.lean"
(cd "$lk/roots" && "$lake" build >"$out/lookup-roots-build.log" 2>&1) || { echo "lookup: the roots project did not build"; cat "$out/lookup-roots-build.log"; }
mkdir -p "$lk/mods"
cp "$root/lean-toolchain" "$lk/mods/lean-toolchain"
printf 'name = "mods"\ndefaultTargets = ["Mods"]\n[[lean_lib]]\nname = "Mods"\nroots = ["A", "Main"]\n' >"$lk/mods/lakefile.toml"
printf 'module\n\npublic def f : Nat := 1\n' >"$lk/mods/A.lean"
printf 'import A\n\ntheorem fb : f = 1 := rfl\n' >"$lk/mods/Main.lean"
(cd "$lk/mods" && "$lake" build >"$out/lookup-mods-build.log" 2>&1) || { echo "lookup: the mods project did not build"; cat "$out/lookup-mods-build.log"; }
for d in seed cache; do
  mkdir -p "$lk/cache-$d"; cp "$root/lean-toolchain" "$lk/cache-$d/lean-toolchain"
  printf 'name = "mods"\ndefaultTargets = ["Mods"]\nenableArtifactCache = true\n[[lean_lib]]\nname = "Mods"\nroots = ["A", "Main"]\n' >"$lk/cache-$d/lakefile.toml"
  printf 'module\n\npublic def f : Nat := 1\n' >"$lk/cache-$d/A.lean"
  printf 'import A\n\ntheorem fb : f = 1 := rfl\n' >"$lk/cache-$d/Main.lean"
  (cd "$lk/cache-$d" && LAKE_CACHE_DIR="$lk/lakecache" GIT_ALLOW_PROTOCOL=file "$lake" build >"$out/lookup-cache-$d-build.log" 2>&1) || { echo "lookup: the $d project with the artifact cache did not build"; cat "$out/lookup-cache-$d-build.log"; }
done
if [ -e "$lk/cache-cache/.lake/build/lib/lean/A.olean" ]; then fail=$((fail+1)); echo "FAIL lookup: the project's build did not take A from Lake's artifact cache (the case does not arise)"; else pass=$((pass+1)); fi
for e in embedded supervised; do
  o="$out/lookup-roots.inputs.$e"
  "$bin" --engine "$e" --timeout 60000 --inputs "$lk/roots/Main.lean" >"$o" 2>"$o.err"; rc=$?
  if [ $rc -eq 0 ] && grep -qx 'inputs: unchanged 4' "$o"; then pass=$((pass+1))
  else fail=$((fail+1)); echo "FAIL lookup: the project's modules under Lean. and LeanSearchClient. are inputs of the check [$e] (exit $rc)"; sed 's/^/    /' "$o" "$o.err"; fi
  o="$out/lookup-loose.inputs.$e"
  "$bin" --engine "$e" --timeout 60000 --inputs "$lk/loose/Loose.lean" >"$o" 2>"$o.err"; rc=$?
  if [ $rc -eq 0 ] && grep -qx 'inputs: unchanged 0' "$o"; then pass=$((pass+1))
  else fail=$((fail+1)); echo "FAIL lookup: the toolchain's own library is not listed among the inputs [$e] (exit $rc)"; sed 's/^/    /' "$o" "$o.err"; fi
  o="$out/lookup-lost.inputs.$e"
  "$bin" --engine "$e" --timeout 60000 --inputs "$lk/roots/Lost.lean" >"$o" 2>"$o.err"; rc=$?
  if [ $rc -eq 0 ] && grep -qx 'inputs: unchanged 1' "$o"; then pass=$((pass+1))
  else fail=$((fail+1)); echo "FAIL lookup: a header whose imports did not load lists the project's module under Lean. it looked for [$e] (exit $rc)"; sed 's/^/    /' "$o" "$o.err"; fi
  o="$out/lookup-mods.inputs.$e"
  "$bin" --engine "$e" --timeout 60000 --inputs "$lk/mods/Main.lean" >"$o" 2>"$o.err"; rc=$?
  if [ $rc -eq 0 ] && grep -qx 'inputs: unchanged 6' "$o"; then pass=$((pass+1))
  else fail=$((fail+1)); echo "FAIL lookup: every part of a module file's build product that the import reads is an input [$e] (exit $rc)"; sed 's/^/    /' "$o" "$o.err"; fi
  o="$out/lookup-cache.diags.$e"
  LAKE_CACHE_DIR="$lk/lakecache" GIT_ALLOW_PROTOCOL=file "$bin" --engine "$e" --timeout 60000 --diags "$lk/cache-cache/Main.lean" >"$o" 2>"$o.err"; rc=$?
  if [ $rc -eq 0 ] && [ ! -s "$o" ] && ! grep -q '^project:' "$o.err"; then pass=$((pass+1))
  else fail=$((fail+1)); echo "FAIL lookup: a module Lake takes from its artifact cache is imported from the files Lake names there [$e] (exit $rc)"; sed 's/^/    /' "$o" "$o.err"; fi
  o="$out/lookup-cache.inputs.$e"
  LAKE_CACHE_DIR="$lk/lakecache" GIT_ALLOW_PROTOCOL=file "$bin" --engine "$e" --timeout 60000 --inputs "$lk/cache-cache/Main.lean" >"$o" 2>"$o.err"; rc=$?
  if [ $rc -eq 0 ] && grep -qx 'inputs: unchanged 6' "$o"; then pass=$((pass+1))
  else fail=$((fail+1)); echo "FAIL lookup: the files of a module from Lake's artifact cache and the record of its build are inputs [$e] (exit $rc)"; sed 's/^/    /' "$o" "$o.err"; fi
  o="$out/lookup-unread.inputs.$e"
  "$bin" --engine "$e" --timeout 60000 --inputs "$lk/loose/Unread.lean" >"$o" 2>"$o.err"; rc=$?
  if [ $rc -eq 0 ] && grep -qx "inputs: incomplete its engine did not read the file's header" "$o"; then pass=$((pass+1))
  else fail=$((fail+1)); echo "FAIL lookup: a header that was not read gives an answer that is not complete [$e] (exit $rc)"; sed 's/^/    /' "$o" "$o.err"; fi
done
# A changed in the seed and in the project, the project's build taking the new A from the cache
for d in seed cache; do
  printf 'module\n\npublic def f : Nat := 2\n' >"$lk/cache-$d/A.lean"
  (cd "$lk/cache-$d" && LAKE_CACHE_DIR="$lk/lakecache" GIT_ALLOW_PROTOCOL=file "$lake" build A >>"$out/lookup-cache-$d-build.log" 2>&1) || echo "lookup: A of the $d project with the artifact cache did not build again"
done
for e in embedded supervised; do
  o="$out/lookup-cache.rebuilt.$e"
  LAKE_CACHE_DIR="$lk/lakecache" GIT_ALLOW_PROTOCOL=file "$bin" --engine "$e" --timeout 60000 --diags "$lk/cache-cache/Main.lean" >"$o" 2>"$o.err"; rc=$?
  if grep -q '^3:[0-9-]*:[0-9]* error' "$o" && [ ! -e "$lk/cache-cache/.lake/build/lib/lean/A.olean" ]; then pass=$((pass+1))
  else fail=$((fail+1)); echo "FAIL lookup: a module taken again from Lake's artifact cache after a change is read anew [$e] (exit $rc)"; sed 's/^/    /' "$o" "$o.err"; fi
done
rm -rf "$lk"
fi  # lookup
if lane nested; then
# a file of a path package (tests/fixtures/nestedpkg/Sub, its own lakefile, required by the root
# like Noperthedron's `Noperthedron/`) uses the ROOT workspace: Lake runs in the root, never with the nested cwd
# (which would resolve the package's own manifest and download into Sub/.lake/packages). `Other/` is a nested project
# the root does not require whose manifest names a package never downloaded: no Lake runs at all (the "dependencies
# not downloaded" warning instead of a fetch; external: its server's `lake` runs from `/`, outside any workspace). Every `lake` is a logging wrapper: the
# bin of ELAN_HOME's stand-in IDEiL toolchain (embedded, supervised: `Project.binDir`; external: the server runs that toolchain's
# `lean` with LEAN_SYSROOT at it, so its workers' `lake setup-file` is the wrapper too; an inherited LAKE is not passed on).
np="$(cd "$(mktemp -d /tmp/ideil-nested.XXXXXX)" && pwd -P)"; cp -R "$root/tests/fixtures/nestedpkg/." "$np/proj"
(cd "$np/proj" && "$lake" build >"$out/nestedpkg-build.log" 2>&1)
realbin="${IDEIL_SUITE_TOOLCHAIN_DIR:-}/bin"; tcb="$np/elan/toolchains/leanprover--lean4---v4.36.0/bin"; mkdir -p "$tcb"
ln -s "$realbin/lean" "$tcb/lean"; ln -s "$realbin/../lib" "$tcb/../lib"
printf '#!/bin/sh\necho "$PWD|$*" >>"%s/lake.log"\nexec "%s/lake" "$@"\n' "$np" "$realbin" >"$tcb/lake"; chmod +x "$tcb/lake"
for e in embedded supervised external; do
  : >"$np/lake.log"
  ELAN_HOME="$np/elan" "$bin" --engine "$e" --timeout 60000 --diags "$np/proj/Sub/Sub/B.lean" \
    >"$out/nestedpkg-B.diags.$e" 2>"$out/nestedpkg-B.diags.$e.err"
  if [ ! -s "$out/nestedpkg-B.diags.$e" ] && grep -q "^$np/proj|" "$np/lake.log" && ! grep -q "^$np/proj/Sub|" "$np/lake.log" \
      && [ ! -e "$np/proj/Sub/.lake/packages" ]; then
    pass=$((pass+1))
  else
    fail=$((fail+1)); echo "FAIL nestedpkg Sub/B.lean [$e]: want no diagnostics and Lake only in the root"
    sed 's/^/    /' "$out/nestedpkg-B.diags.$e" "$out/nestedpkg-B.diags.$e.err" "$np/lake.log"
  fi
  : >"$np/lake.log"
  ELAN_HOME="$np/elan" "$bin" --engine "$e" --timeout 60000 --diags "$np/proj/Other/Other.lean" \
    >"$out/nestedpkg-Other.diags.$e" 2>"$out/nestedpkg-Other.diags.$e.err"
  # (the external server still runs `lake setup-file` from `/`, where no lakefile is: Lake exits 2, nothing fetched)
  if ! grep -qv "^/|" "$np/lake.log" && grep -q "dependencies not downloaded in Other (ghost)" "$out/nestedpkg-Other.diags.$e.err" \
      && [ ! -e "$np/proj/Other/.lake/packages" ]; then
    pass=$((pass+1))
  else
    fail=$((fail+1)); echo "FAIL nestedpkg Other/Other.lean [$e]: want no Lake run and the not-downloaded warning"
    sed 's/^/    /' "$out/nestedpkg-Other.diags.$e.err" "$np/lake.log"
  fi
done
rm -rf "$np"
fi  # nested
if lane rok; then
# a real project whose manifest names a package with guillemets (`«verso-slides»`, Lake's
# directory `verso-slides`): the supervised engine opens a Rokicki file with ZERO diagnostics (no `unknown module
# prefix`), and a scratch file in the project gets Mathlib's `norm_num` answer. On an APFS clone of /tmp/rok6 (never
# the original); skipped when /tmp/rok6 is absent.
if [ -f /tmp/rok6/lake-manifest.json ] && [ -d /tmp/rok6/.lake/packages/verso-slides ]; then
  rk="$(cd "$(mktemp -d /tmp/ideil-rok.XXXXXX)" && pwd -P)"
  cp -c -R /tmp/rok6 "$rk/rok" 2>/dev/null || cp -R /tmp/rok6 "$rk/rok"
  "$bin" --engine supervised --timeout 300000 --diags "$rk/rok/RokickiConstant/Defs.lean" >"$out/rok-defs.diags" 2>"$out/rok-defs.diags.err"
  if [ ! -s "$out/rok-defs.diags" ] && ! grep -q "not downloaded" "$out/rok-defs.diags.err"; then pass=$((pass+1)); else
    fail=$((fail+1)); echo "FAIL rok Defs.lean [supervised]: want zero diagnostics"; sed 's/^/    /' "$out/rok-defs.diags" "$out/rok-defs.diags.err" | head -20; fi
  printf 'import Mathlib.Tactic.NormNum\nimport RokickiConstant.Defs\n\nexample : (2 : Nat) + 2 = 5 := by norm_num\n' >"$rk/rok/RokickiConstant/F3Scratch.lean"
  "$bin" --engine supervised --timeout 300000 --diags "$rk/rok/RokickiConstant/F3Scratch.lean" >"$out/rok-scratch.diags" 2>"$out/rok-scratch.diags.err"
  if grep -q "^4:" "$out/rok-scratch.diags" && ! grep -qi "unknown module\|import" "$out/rok-scratch.diags"; then pass=$((pass+1)); else
    fail=$((fail+1)); echo "FAIL rok scratch [supervised]: want norm_num's error on line 4 and no import error"; sed 's/^/    /' "$out/rok-scratch.diags" "$out/rok-scratch.diags.err" | head -20; fi
  # Verso documents (tests/fixtures/verso-doc: lists first, last and nested, an ordered list, code
  # blocks, a table, headers) and the project's own chapter are wholly seen: every command
  # finished, no item the re-check leaves out (a list opens with an atom without a position)
  vd="$rk/rok/blueprint/RokickiBlueprint"
  for f in "$root"/tests/fixtures/verso-doc/*.lean "$vd/Introduction.lean"; do
    b="$(basename "$f" .lean)"; [ -e "$vd/$b.lean" ] || cp "$f" "$vd/$b.lean"
    o="$out/rok-verso-$b.status"
    "$bin" --timeout 300000 --decl-status "$vd/$b.lean" >"$o" 2>"$o.err"; rc=$?
    if [ $rc -eq 0 ] && grep -q 'complete=true' "$o" && ! grep -q 'unjudged=' "$o"; then pass=$((pass+1)); else
      fail=$((fail+1)); echo "FAIL rok verso $b: want every command seen (exit $rc)"; sed 's/^/    /' "$o" "$o.err" | head -20; fi
  done
  rm -rf "$rk"
else
  echo "SKIP rok (real project: /tmp/rok6 absent)"
fi
fi  # rok
if lane oldtc; then
# a project on another toolchain (tests/fixtures/oldtc, pinned to 4.34.1: the editor uses
# the external engine there) copied to a path with a space and an apostrophe: symbols, diagnostics
# and an import of the package through that toolchain's `lean --server` / `lake setup-file`
if ideil_toolchain_dir "$(cat "$root/tests/fixtures/oldtc/lean-toolchain")" >/dev/null; then  # its own toolchain, installed
  odir="$out/ideil one's proj"; rm -rf "$odir"; cp -R "$root/tests/fixtures/oldtc" "$odir"
  printf 'import Oldtc.Outline\n\ndef q : Oldtc.Pair := default\n#check (q.fst : Nat)\n' >"$odir/Oldtc/Imp.lean"
  "$bin" --engine external --verbose --timeout 180000 --symbols "$odir/Oldtc/Outline.lean" >"$out/oldtc.symbols" 2>"$out/oldtc.symbols.err"
  check "oldtc Outline.symbols [external, 4.34.1, path with space and apostrophe]" "$root/tests/fixtures/oldtc/Outline.symbols.expected" "$out/oldtc.symbols"
  expect_proj "oldtc runs its own toolchain" "toolchain=leanprover/lean4:v4.34.1" "$out/oldtc.symbols.err"
  "$bin" --engine external --timeout 180000 --diags "$odir/Oldtc/Imp.lean" >"$out/oldtc-imp.diags" 2>"$out/oldtc-imp.diags.err"
  expect_proj "oldtc Imp.diags imports Oldtc.Outline [external, 4.34.1]" "4:1-4:7 info: q.fst : Nat" "$out/oldtc-imp.diags"
else
  echo "SKIP oldtc (leanprover/lean4:v4.34.1 not installed)"
fi
fi  # oldtc
# The external engine's LSP client against real servers (LeanTests/ExternalProbe.lean): lean-beam on
# the 4.36 fixture, plain `lean --server` on the 4.34.1 fixture and on 4.8.0. Each run: the route,
# diagnostics, goals at a position, a killed file worker (the request answers without a goal within
# its deadline, the document is re-sent and checked again), the server killed and restarted, shutdown. A fixture whose
# toolchain is not installed is skipped with its name.
# suite_rows <name> <file>: count the probe's PASS / FAIL lines; print the failures.
suite_rows() {
  local p f; p=$(grep -c '^PASS ' "$2"); f=$(grep -c '^FAIL ' "$2")
  pass=$((pass + p)); fail=$((fail + f)); grep '^FAIL ' "$2"
  if ! grep -q '^external-suite: ' "$2"; then fail=$((fail + 1)); echo "FAIL $1: no result line"; tail -5 "$2" | sed 's/^/    /'; fi
}
# probe_lane <lane> <fixture> <file in it> <probe args...>: copy the fixture, run the probe on the file.
probe_lane() {
  local l="$1" f="$2" file="$3"; shift 3
  local tc; tc="$(cat "$root/tests/fixtures/$f/lean-toolchain")"
  if ! ideil_toolchain_dir "$tc" >/dev/null; then echo "SKIP $l ($tc not installed)"; return 0; fi
  local d="$out/$l-proj"; rm -rf "$d"; cp -R "$root/tests/fixtures/$f" "$d"
  [ "$l" = oldtclsp ] && printf 'import Oldtc.Outline\n\ntheorem t (n : Nat) (h : 0 < n) : 0 < n + n := by\n  omega\n\ndef bad : Oldtc.Pair := 3\n' >"$d/Oldtc/Probe.lean"
  "$tbin" --external-suite "$d/$file" "$@" >"$out/$l.suite" 2>&1
  suite_rows "$l" "$out/$l.suite"
}
if lane beam436; then
  probe_lane beam436 beam436 Beam436/Uses.lean --route beam --diag "9:9 warning declaration uses" --goal 9:2 --want "0 < double n"
  # the two errors of Broken.lean, as `lake env lean` reports them
  if ideil_toolchain_dir "$(cat "$root/tests/fixtures/beam436/lean-toolchain")" >/dev/null; then
    "$bin" --engine external --timeout 300000 --diags "$out/beam436-proj/Beam436/Broken.lean" >"$out/beam436-broken.diags" 2>&1
    expect_line "beam436 Broken.diags: the type error [external, beam]" '^5:20-.* error: [Tt]ype mismatch' "$out/beam436-broken.diags"
    expect_line "beam436 Broken.diags: the failing decide [external, beam]" '^8:3-.* error: .*decide' "$out/beam436-broken.diags"
  fi
fi
if lane oldtclsp; then
  probe_lane oldtclsp oldtc Oldtc/Probe.lean --route plain --diag "6:25 error failed to synthesize" --goal 3:2 --want "0 < n + n"
  # the pool join through the editor's bridge: one server for the project, a worker per open file
  if ideil_toolchain_dir "$(cat "$root/tests/fixtures/oldtc/lean-toolchain")" >/dev/null; then
    pdir="$out/oldtcpool-proj"; rm -rf "$pdir"; cp -R "$root/tests/fixtures/oldtc" "$pdir"
    "$tbin" --external-pool "$pdir" >"$out/oldtcpool.suite" 2>&1
    suite_rows oldtcpool "$out/oldtcpool.suite"
  fi
fi
if lane oldtc48; then
  probe_lane oldtc48 oldtc48 Oldtc48/Basic.lean --route plain --diag "9:20 error type mismatch" --goal 5:2 --want "0 < double n"
fi
# Projects on different routes in one window, through the editor's bridge (LeanTests/ExternalProbe.lean,
# `--external-routes`): a 4.34.1 project (plain server) and a 4.36 one (lean-beam); after every switch the
# tab's route tag, check item and banner are its own project's.
if lane beam436; then
  tcp="$(cat "$root/tests/fixtures/oldtc/lean-toolchain")"; tcb="$(cat "$root/tests/fixtures/beam436/lean-toolchain")"
  if ideil_toolchain_dir "$tcp" >/dev/null && ideil_toolchain_dir "$tcb" >/dev/null; then
    rp="$out/routes-plain"; rb="$out/routes-beam"; rm -rf "$rp" "$rb"
    cp -R "$root/tests/fixtures/oldtc" "$rp"; cp -R "$root/tests/fixtures/beam436" "$rb"
    "$tbin" --external-routes "$rp" "$rb" >"$out/routes.suite" 2>&1
    suite_rows routes "$out/routes.suite"
  else echo "SKIP routes ($tcp or $tcb not installed)"; fi
fi
# The external engine's navigation requests against real servers (LeanTests/ExternalNav.lean), on both
# routes: lean-beam on the 4.36 fixture, plain `lean --server` on 4.34.1, 4.8.0 and 4.35.0 (the release
# before IDEiL's own, made from the 4.8.0 fixture), and 4.3.0 (made from the 4.8.0 fixture too), whose
# server has no rename: hover, definition, references (other files included:
# the copy is built first, as the server reads the other files' uses from their `.ilean`), completion,
# rename, semantic tokens, code actions; on Beam also the removed goals, `Try exact? here` through
# `runAt` and the scratchpad; on the plain route the scratchpad's and the goals' fallbacks. A fixture
# whose toolchain is not installed is skipped with its name.
# nav_rows <name> <file>: count the probe's PASS / FAIL lines; print the failures.
nav_rows() {
  local p f; p=$(grep -c '^PASS ' "$2"); f=$(grep -c '^FAIL ' "$2")
  pass=$((pass + p)); fail=$((fail + f)); grep '^FAIL ' "$2"
  if ! grep -q '^external-nav: ' "$2"; then fail=$((fail + 1)); echo "FAIL $1: no result line"; tail -5 "$2" | sed 's/^/    /'; fi
}
# nav_copy <lane> <fixture dir> [toolchain]: a built copy of the fixture in $out/<lane>-nav (its own
# toolchain's lake, by full path; a module with errors may fail to build); prints the copy's path, or
# nothing when the toolchain is not installed.
nav_copy() {
  local d="$out/$1-nav" tc
  rm -rf "$d"; cp -R "$2" "$d"; [ -n "${3:-}" ] && printf '%s\n' "$3" >"$d/lean-toolchain"
  tc="$(ideil_toolchain_dir "$(cat "$d/lean-toolchain")")" || { echo "SKIP $1 ($(cat "$d/lean-toolchain") not installed)" >&2; return 1; }
  (cd "$d" && "$tc/bin/lake" build >"$out/$1-nav-build.log" 2>&1) || true
  echo "$d"
}
if lane beam436 && d="$(nav_copy beam436 "$root/tests/fixtures/beam436")"; then
  printf 'import Beam436.Basic\n\ntheorem e (n : Nat) (h : 0 < n) : 0 < n + n := by\n  sorry\n' >"$d/Beam436/Nav.lean"
  "$tbin" --external-nav "$d/Beam436/Uses.lean" --hover 11:34 "Twice a natural number" --def 11:34 Basic.lean:5 \
    --refs 11:34 3 Basic.lean --complete "#check dou" double --rename 11:5 quad 1 --tokens \
    --actions 9:7 "Try exact? here" --goals-removed 6:2 --scratch "#eval double 2" 4 >"$out/beam436.nav" 2>&1
  nav_rows beam436-nav "$out/beam436.nav"
  "$tbin" --external-nav "$d/Beam436/Nav.lean" --exact 3:2 "Try this: exact" >"$out/beam436-exact.nav" 2>&1
  nav_rows beam436-exact "$out/beam436-exact.nav"
fi
if lane oldtclsp && d="$(nav_copy oldtclsp "$root/tests/fixtures/oldtc")"; then
  printf 'import Oldtc.Outline\n\ntheorem e (n : Nat) (h : 0 < n) : 0 < n + n := by\n  exact?\n\ndef p : Oldtc.Pair := ⟨1, 2⟩\n\ndef q : Nat := p.fst\n' >"$d/Oldtc/Nav.lean"
  "$tbin" --external-nav "$d/Oldtc/Nav.lean" --hover 5:14 "Pair" --def 5:14 Outline.lean:4 --refs 5:14 2 Outline.lean \
    --complete "#check Oldtc.pair_" pair_fst --rename 5:4 p2 2 --tokens --actions 3:8 "Try this" \
    --no-goals 3:2 --no-scratch >"$out/oldtclsp.nav" 2>&1
  nav_rows oldtclsp-nav "$out/oldtclsp.nav"
fi
for l in oldtc48 oldtc43 oldtc435; do
  lane "$l" || continue
  tc=""; [ "$l" = oldtc43 ] && tc="leanprover/lean4:v4.3.0"; [ "$l" = oldtc435 ] && tc="leanprover/lean4:v4.35.0"
  d="$(nav_copy "$l" "$root/tests/fixtures/oldtc48" $tc)" || continue
  printf 'theorem e (n : Nat) (h : 0 < n) : 0 < n + n := by\n  exact?\n' >"$d/Oldtc48/Nav.lean"
  ren=(--rename 2:5 twice 3); [ "$l" = oldtc43 ] && ren=(--lacks-rename 2:5)
  "$tbin" --external-nav "$d/Oldtc48/Basic.lean" --hover 4:48 "double" --def 4:48 Basic.lean:2 --refs 4:48 2 Basic.lean \
    --complete "#check dou" double "${ren[@]}" --tokens --no-goals 5:2 --no-scratch >"$out/$l.nav" 2>&1
  nav_rows "$l-nav" "$out/$l.nav"
  if [ "$l" = oldtc48 ]; then
    "$tbin" --external-nav "$d/Oldtc48/Nav.lean" --actions 1:8 "Try this" >"$out/$l-actions.nav" 2>&1
    nav_rows "$l-actions" "$out/$l-actions.nav"
  fi
done
# Go to Symbol in Workspace over the external engine (LeanTests/WorkspaceSymbolsEngine.lean): the server's own
# `workspace/symbol` on lean-beam (4.36) and on plain `lean --server` (4.34.1), on the built copies the
# external-engine navigation flows of gui-smoke made, asked from one file for a declaration of another file that was never opened.
# ws_row <name> <file>: one check from the probe's PASS / FAIL line.
ws_row() {
  if grep -q '^PASS ' "$2"; then pass=$((pass + 1)); else fail=$((fail + 1)); echo "FAIL $1:"; tail -5 "$2" | sed 's/^/    /'; fi
}
if lane beam436 && [ -d "$out/beam436-nav" ]; then
  "$tbin" --workspace-symbols-server "$out/beam436-nav/Beam436/Uses.lean" double_eq double_eq Basic.lean >"$out/beam436.ws" 2>&1
  ws_row beam436-ws "$out/beam436.ws"
fi
if lane oldtclsp && [ -d "$out/oldtclsp-nav" ]; then
  "$tbin" --workspace-symbols-server "$out/oldtclsp-nav/Oldtc/Nav.lean" pair_fst Oldtc.pair_fst Outline.lean >"$out/oldtclsp.ws" 2>&1
  ws_row oldtclsp-ws "$out/oldtclsp.ws"
fi
# A Lake project without `lean-toolchain` takes the toolchain elan picks for its folder,
# read from three scratch elan homes whose toolchains are links to the installed ones
# (read only; the real ELAN_HOME is never written), on a project in /tmp: the default is IDEiL's version (`stable`, the
# newest release installed), another installed version (4.34.1: the plain server, its diagnostics,
# its lake for the builds), or none (no engine, no build, one message). Then a file whose imports
# do not build on the old toolchains: their server stops the file's worker (a `fatalError`); the
# requests answer at once, the engine reports no error (LeanTests/OtherToolchains.lean).
# route_rows <name> <file> <line>...: each line must be one of the probe's output lines.
route_rows() {
  local n="$1" f="$2"; shift 2
  for w in "$@"; do
    if grep -qxF -- "$w" "$f"; then pass=$((pass+1)); else fail=$((fail+1)); echo "FAIL $n (want '$w')"; sed 's/^/    /' "$f"; fi
  done
}
if lane elandefault; then
  # outside the checkout: elan would take the checkout's own lean-toolchain, above the project
  ed="$(mktemp -d /tmp/ideil-elandefault.XXXXXX)"; mkdir -p "$ed/p/P"
  own="$(cat "$root/lean-toolchain")"; old="leanprover/lean4:v4.34.1"
  if ! ideil_toolchain_dir "$old" >/dev/null; then echo "SKIP elandefault ($old not installed)"; else
    printf 'name = "p"\ndefaultTargets = ["P"]\n\n[[lean_lib]]\nname = "P"\n' >"$ed/p/lakefile.toml"
    printf 'def wrong : Nat := "not a number"\n' >"$ed/p/P/Basic.lean"
    # elan_home <dir> <default or -> <toolchain>...: settings and links to the installed toolchains
    elan_home() {
      local h="$1" d="$2" t s; shift 2; mkdir -p "$h/toolchains"
      if [ "$d" = - ]; then printf 'version = "12"\n' >"$h/settings.toml"
      else printf 'default_toolchain = "%s"\nversion = "12"\n' "$d" >"$h/settings.toml"; fi
      for t in "$@"; do s="$(ideil_toolchain_dir "$t")" && ln -s "$s" "$h/toolchains/$(basename "$s")"; done
    }
    elan_home "$ed/own" "leanprover/lean4:stable" "$own"
    elan_home "$ed/old" "$old" "$own" "$old"
    elan_home "$ed/none" - "$own" "$old"
    for c in own old none; do ELAN_HOME="$ed/$c" "$tbin" --toolchain-route "$ed/p" >"$ed/$c.route" 2>&1; done
    route_rows "elan default is IDEiL's version" "$ed/own.route" "route own" "toolchain $own" "origin elan elan's default" "refusal none"
    route_rows "elan default is another installed version" "$ed/old.route" "route plain" "toolchain $old" \
      "origin elan elan's default" "lake $ed/old/toolchains/leanprover--lean4---v4.34.1/bin/lake" "problem none" "refusal none"
    route_rows "elan has no default" "$ed/none.route" "route unresolved" "toolchain none" "origin unresolved elan has no default toolchain"
    expect_line "elan has no default: no engine, no build" '^refusal No lean-toolchain file, and elan has no default toolchain: no engine or build' "$ed/none.route"
    expect_line "elan has no default: builds refuse" '^problem No lean-toolchain file' "$ed/none.route"
    # the old toolchain's own server checks the file
    ELAN_HOME="$ed/old" "$bin" --engine external --timeout 180000 --diags "$ed/p/P/Basic.lean" >"$ed/old.diags" 2>&1
    expect_line "elan default 4.34.1: its server's diagnostics [external, plain]" '^1:20-.* error: [Tt]ype mismatch' "$ed/old.diags"
    cp "$ed"/*.route "$ed/old.diags" "$out/" 2>/dev/null
  fi
  rm -rf "$ed"
fi
if lane oldtcstop; then
  for tc in leanprover/lean4:v4.34.1 leanprover/lean4:v4.8.0 leanprover/lean4:v4.3.0; do
    t="$(ideil_toolchain_dir "$tc")" || { echo "SKIP oldtcstop ($tc not installed)"; continue; }
    d="$out/oldtcstop-${tc##*:}"; rm -rf "$d"; cp -R "$root/tests/fixtures/oldtc48" "$d"; printf '%s\n' "$tc" >"$d/lean-toolchain"
    printf 'import Oldtc48.Basic\n\ntheorem e (n : Nat) (h : 0 < n) : 0 < n + n := by\n  exact?\n' >"$d/Oldtc48/Stop.lean"
    (cd "$d" && "$t/bin/lake" build >"$d.build.log" 2>&1) || true  # Basic.lean has an error: its build fails
    "$tbin" --toolchain-crash "$d/Oldtc48/Stop.lean" 3:8 >"$d.crash" 2>&1
    p=$(grep -c '^PASS ' "$d.crash"); f=$(grep -c '^FAIL ' "$d.crash"); pass=$((pass + p)); fail=$((fail + f)); grep '^FAIL ' "$d.crash"
    if ! grep -q '^toolchain-crash: ' "$d.crash"; then fail=$((fail + 1)); echo "FAIL oldtcstop ${tc##*:}: no result line"; tail -5 "$d.crash" | sed 's/^/    /'; fi
    expect_line "oldtcstop ${tc##*:}: the stopped worker is said once" 'stopped with a fatal error' "$d.crash"
  done
fi
if lane lakeproj; then
# control: the same file outside the package cannot import Lakeproj.A
mkdir -p "$out/noproj"; cp "$proj/Lakeproj/B.lean" "$out/noproj/B.lean"
"$bin" --engine embedded --timeout 60000 --diags "$out/noproj/B.lean" >"$out/noproj.diags" 2>&1
expect_proj "B.lean outside the package [embedded]" "error" "$out/noproj.diags"

# a Comparator pair in a Lake package whose Challenge imports nothing of the
# package and whose Solution imports the package's library. Opening the Challenge first and then
# the Solution in one engine must still find the package's own `.lake/build/lib/lean` (the
# search path was the Challenge's `setup-file` roots only). Also on a copy whose `.lake` is a
# symlink, opened through `/tmp` (realpath `/private/tmp`).
cmp="$out/cmpproj"; mkdir -p "$cmp/Cmp" "$cmp/Comparator"
printf 'name = "cmp"\ndefaultTargets = ["Cmp"]\n\n[[lean_lib]]\nname = "Cmp"\n' >"$cmp/lakefile.toml"
cp "$proj/lean-toolchain" "$cmp/lean-toolchain"
printf 'def double (n : Nat) : Nat := n + n\n' >"$cmp/Cmp.lean"
cp "$fx/comparator/Challenge.lean" "$cmp/Comparator/Challenge.lean"
printf 'import Cmp\n\ntheorem double_eq (n : Nat) : double n = 2 * n := by\n  unfold double; omega\n' \
  >"$cmp/Comparator/Solution.lean"
(cd "$cmp" && "$lake" build >"$out/cmpproj-build.log" 2>&1) || { echo "cmpproj build failed"; cat "$out/cmpproj-build.log"; }
cmplink="$(mktemp -d /tmp/ideil-cmp.XXXXXX)"
cp -R "$cmp/lakefile.toml" "$cmp/lean-toolchain" "$cmp/Cmp.lean" "$cmp/Comparator" "$cmplink/"
[ -f "$cmp/lake-manifest.json" ] && cp "$cmp/lake-manifest.json" "$cmplink/"
ln -s "$cmp/.lake" "$cmplink/.lake"
for where in "$cmp" "$cmplink"; do
  for e in supervised embedded; do
    o="$out/cmp-then.$e.$(basename "$where")"
    "$bin" --engine "$e" --timeout 60000 --diags "$where/Comparator/Challenge.lean" \
      --then "$where/Comparator/Solution.lean" >"$o" 2>"$o.err"; rc=$?
    if [ $rc -eq 0 ] && ! grep -q "unknown module prefix\|error" "$o"; then
      pass=$((pass+1))
    else
      fail=$((fail+1)); echo "FAIL Challenge then Solution [$e, $where]: exit $rc"; sed 's/^/    /' "$o" "$o.err" | head -8
    fi
  done
done
rm -rf "$cmplink"

# memory section: six header changes on B.lean (each imports again). The supervised engine
# imports in a new worker each time, so the parent stays small; the embedded run is printed
# for the report only (it grows by about 0.4 GB per import).
for e in supervised embedded; do
  "$bin" --engine "$e" --timeout 120000 --header-cycles 6 "$proj/Lakeproj/B.lean" \
    >"$out/header-cycles.$e" 2>"$out/header-cycles.$e.err"
  echo "header cycles [$e] (exit $?):"; sed 's/^/    /' "$out/header-cycles.$e"
done
hc="$out/header-cycles.supervised"
last=$(tail -1 "$hc" | sed -n 's/.*parentRss=\([0-9]*\).*/\1/p')
pids=$(sed -n 's/.*workerPid=\([0-9]*\).*/\1/p' "$hc" | sort -u | wc -l | tr -d ' ')
if [ "$(wc -l <"$hc" | tr -d ' ')" -eq 6 ] && [ -n "$last" ] && [ "$last" -lt 400 ] && [ "$pids" -eq 6 ]; then
  pass=$((pass+1))
else
  fail=$((fail+1)); echo "FAIL header cycles [supervised]: last parentRss=${last:-?} MB, $pids worker pids"
  sed 's/^/    /' "$hc.err"
fi
fi  # lakeproj

if lane plugins; then  # Lake's plugins in the shared-runtime worker (tests/fixtures/pluginproj)
# `Plug` is precompiled: `lake setup-file` lists its library as a plugin for Native.lean and Crash.lean. The
# default worker loads it and runs `#plug_mode` natively ("native 42", as `lean --plugin` does); the built-in
# engine interprets the library and stops where the C-only function is called (as `lean` without the plugin
# does). A crash in the plugin ends that file's worker only: the supervisor reports it and exits normally.
# These two lanes are about the default worker: they clear IDEIL_WORKER_RUNTIME, so a run of the suite on
# the fallback (IDEIL_WORKER_RUNTIME=builtin) still checks the default here.
pp="$(cd "$(mktemp -d /tmp/ideil-engine-plug.XXXXXX)" && pwd -P)"; cp -R "$root/tests/fixtures/pluginproj/." "$pp/proj"
(cd "$pp/proj" && "$lake" build && "$lake" setup-file Native.lean) >"$out/pluginproj-build.log" 2>&1
env -u IDEIL_WORKER_RUNTIME "$bin" --engine supervised --timeout 120000 --diags "$pp/proj/Native.lean" >"$out/plugin-native.diags" 2>"$out/plugin-native.err"
if grep -qx '3:1-3:11 info: native 42' "$out/plugin-native.diags"; then pass=$((pass+1)); else
  fail=$((fail+1)); echo "FAIL plugins: the default worker runs the plugin natively"
  sed 's/^/    /' "$out/plugin-native.diags" "$out/plugin-native.err" | head -8; fi
IDEIL_WORKER_RUNTIME=builtin "$bin" --engine supervised --timeout 120000 --diags "$pp/proj/Native.lean" \
  >"$out/plugin-builtin.diags" 2>"$out/plugin-builtin.err"
if grep -q "Could not find native implementation of external declaration 'nativeAnswer'" "$out/plugin-builtin.err"; then
  pass=$((pass+1)); else
  fail=$((fail+1)); echo "FAIL plugins: the built-in engine interprets the library"
  sed 's/^/    /' "$out/plugin-builtin.diags" "$out/plugin-builtin.err" | head -8; fi
env -u IDEIL_WORKER_RUNTIME "$bin" --engine supervised --timeout 120000 --diags "$pp/proj/Crash.lean" >"$out/plugin-crash.diags" 2>"$out/plugin-crash.err"
rc=$?
if [ $rc -eq 2 ] && grep -q '^engine error: worker exited (exit code 139)' "$out/plugin-crash.err"; then
  pass=$((pass+1)); else
  fail=$((fail+1)); echo "FAIL plugins: a crash in a plugin ends the worker, not the supervisor (exit $rc)"
  sed 's/^/    /' "$out/plugin-crash.err" | head -5; fi
rm -rf "$pp"
fi  # plugins

# Compare the sketcher in the matching private compiler with the development
# sketch modules after the bundled libraries. The focused selector needs no worker.
if lane sketchcad || [ "${ENGINE_LANE:-}" = cad ] || [ "${ENGINE_LANE:-}" = cadvalues ]; then
  sketch_path="$root/sketch/.lake/build/lib/lean"
  sketch_stage=$(mktemp -d /tmp/ideil-sketch-cad.XXXXXXXX) || exit 1
  sketch_dist="$sketch_stage/compiler"
  plain_path="$sketch_dist/lean-libs/leancad:$sketch_dist/lean-libs/cadview"
  if ! sketch_current SketchNumeric; then
    fail=$((fail+1))
  elif (cd "$root" && bash scripts/cad-distribution.sh "$sketch_dist") >"$out/sketch-build" 2>&1 &&
      (cd "$root/tests/fixtures/cad" && LEAN_PATH="$plain_path:$sketch_path" \
      "$sketch_dist/bin/lean" --json NumericSketch.lean) \
      >"$out/sketch.raw" 2>&1 && /usr/bin/jq -r \
      '"\(.pos.line):\(.pos.column + 1) \(.severity): \(.data | gsub("\n"; "⏎") | sub("⏎+$"; ""))"' \
      "$out/sketch.raw" >"$out/sketch.diags"; then
    check "cad: the numeric sketch extrusion is approximate because it uses floating point" \
      "$root/tests/fixtures/cad/NumericSketch.expected" "$out/sketch.diags"
  else
    echo "FAIL numeric sketch: private Lean did not return diagnostics"
    cat "$out/sketch-build" "$out/sketch.raw"
    fail=$((fail+1))
  fi
  rm -rf "$sketch_stage"
fi

if lane bundled; then  # the libraries that come with the app (tests/fixtures/bundled, Ideil.Project.Bundled)
# The build of the suite stages them beside the engine (lean-libs: .lake/build/lean-libs, the plugin in
# .lake/build/lib), where the engine finds them as the app finds them in its bundle. Each case is a file a
# user opens, in a folder of its own outside this repository:
#   Volume.lean   a loose file that imports LeanKernel and evaluates a volume: the exact closed form, in
#                 every engine; the shared-runtime worker loads the plugin (its record of loaded
#                 libraries names it), the built-in engine and the embedded one interpret the library.
#   Plain.lean    a loose file that imports nothing of the app: the shared-runtime worker does not load
#                 the kernel's plugin for it.
#   SketchSlot.lean  a loose file that imports SketchView and CadView: #sketch says what is fixed and free,
#                 and #cad gives the solid of the sketch the label that it has with the sketcher's modules
#                 of a project (tests/fixtures/cad/sketched). The sketcher has no plugin.
#   ownkernel     a project with its own module LeanKernel: its file imports the project's copy, never
#                 the app's; before the project is built, the failed import has a note that says why.
#   othertc       a project on a release candidate of IDEiL's version: no library of the app, and the
#                 failed import has a note that names the two toolchains. A plain file there is checked
#                 by IDEiL's own engines, with the core modules of the toolchain that they run.
bl="$root/.lake/build/lean-libs/libraries.txt"
if [ ! -f "$bl" ]; then
  fail=$((fail+1)); echo "FAIL bundled: the libraries of the app are not built ($bl; lake build lean-libs)"
else
bd="$(cd "$(mktemp -d /tmp/ideil-bundled.XXXXXX)" && pwd -P)"; cp -R "$root/tests/fixtures/bundled/." "$bd/"
vol='5:1-5:6 info: "1 + 7/6·π"'
"$bin" --engine embedded --timeout 180000 --loaded-libs --diags "$bd/Volume.lean" >"$out/bundled-emb.diags" 2>"$out/bundled-emb.err"
check "bundled: a loose file gets the app's kernel [embedded, interpreted]" <(printf '%s\n' "$vol") "$out/bundled-emb.diags"
env -u IDEIL_WORKER_RUNTIME "$bin" --engine supervised --timeout 180000 --loaded-libs --diags "$bd/Volume.lean" \
  >"$out/bundled-sup.diags" 2>"$out/bundled-sup.err"
expect_proj "bundled: a loose file gets the app's kernel [shared-runtime worker]" "$vol" "$out/bundled-sup.diags"
expect_line "bundled: the shared-runtime worker loaded the kernel's plugin" \
  "^loaded: .*/lib/libleancad_LeanKernel\\.dylib\$" "$out/bundled-sup.diags"
env -u IDEIL_WORKER_RUNTIME "$bin" --engine supervised --timeout 120000 --loaded-libs --diags "$bd/Plain.lean" \
  >"$out/bundled-plain.diags" 2>"$out/bundled-plain.err"
expect_proj "bundled: a loose file that does not import the kernel runs [shared-runtime worker]" \
  "2:1-2:6 info: 2" "$out/bundled-plain.diags"
if grep -q "libleancad_LeanKernel" "$out/bundled-plain.diags"; then
  fail=$((fail+1)); echo "FAIL bundled: a file that does not import the kernel does not load its plugin"
  sed 's/^/    /' "$out/bundled-plain.diags"
else pass=$((pass+1)); fi
IDEIL_WORKER_RUNTIME=builtin "$bin" --engine supervised --timeout 180000 --loaded-libs --diags "$bd/Volume.lean" \
  >"$out/bundled-builtin.diags" 2>"$out/bundled-builtin.err"
check "bundled: a loose file gets the app's kernel [built-in worker, interpreted, no plugin]" \
  <(printf '%s\n' "$vol") "$out/bundled-builtin.diags"
for e in embedded shared builtin; do
  case "$e" in
    embedded) "$bin" --engine embedded --timeout 300000 --loaded-libs --diags "$bd/SketchSlot.lean" ;;
    shared) env -u IDEIL_WORKER_RUNTIME "$bin" --engine supervised --timeout 300000 --loaded-libs --diags "$bd/SketchSlot.lean" ;;
    builtin) IDEIL_WORKER_RUNTIME=builtin "$bin" --engine supervised --timeout 300000 --loaded-libs --diags "$bd/SketchSlot.lean" ;;
  esac >"$out/bundled-sketch-$e.diags" 2>"$out/bundled-sketch-$e.err"
  expect_line "bundled: a loose file gets the app's sketcher, and a solved sketch says so [$e]" \
    "^44:9-44:13 info: Sketch solved: 11 entities, 9 constraints, nothing left free" "$out/bundled-sketch-$e.diags"
  expect_line "bundled: a sketch with a free point says how much is left [$e]" \
    "^45:9-45:14 info: Sketch free: 1 degree of freedom left \\(N\\)" "$out/bundled-sketch-$e.diags"
  expect_line "bundled: the solid of the app's sketcher is exact, not proved [$e]" \
    "^54:6-54:15 info: volume 600 \\+ 50·π, exact, not proved \(≈ [0-9.]*\)" "$out/bundled-sketch-$e.diags"
  if grep -q "^loaded: .*[sS]ketch" "$out/bundled-sketch-$e.diags"; then
    fail=$((fail+1)); echo "FAIL bundled: the sketcher has no plugin [$e]"
  else pass=$((pass+1)); fi
done
# the CAD worker of the same file, as the view asks it: its solids and sketches in the order of the text, a sketch,
# and a move of its free point, which stays 30 from the fixed one
env -u IDEIL_WORKER_RUNTIME IDEIL_HOME="$bd/home" "$hbin" --cad-session "$bd/SketchSlot.lean" list sketch:1 drag:1:1:1:0:50 \
  >"$out/bundled-worker.out" 2>"$out/bundled-worker.err"
expect_line "bundled: the CAD worker lists a sketch as a sketch, at its term" \
  "^solid 1 .* 45:9-45:14 result=false sketch=true$" "$out/bundled-worker.out"
expect_line "bundled: the CAD worker lists the solid after the sketches" \
  "^solid 2 .* 54:6-54:15 result=(true|false)$" "$out/bundled-worker.out"
expect_line "bundled: the CAD worker gives a sketch with its variables, states and places" \
  '^sketch .* v=0 free=1 exact=.* entities=m:fixed,n:free places=1@42:11-42:13,42:14-42:15$' "$out/bundled-worker.out"
expect_line "bundled: the CAD worker moves a free point where its constraints let it" \
  "^drag v=0 values=0,0,0,30000 note=" "$out/bundled-worker.out"
# the project's own copy: not built yet, then built
"$bin" --engine supervised --timeout 120000 --diags "$bd/ownkernel/Use.lean" >"$out/bundled-own-unbuilt.diags" 2>"$out/bundled-own-unbuilt.err"
expect_line "bundled: a project's own copy, not built, is not replaced by the app's" \
  "^1:1-1:1 error: unknown module prefix 'LeanKernel'" "$out/bundled-own-unbuilt.diags"
expect_line "bundled: the failed import says the project has its own copy" \
  "^1:1-1:1 info: LeanKernel \\(package leancad\\) comes with IDEiL, but this project has its own LeanKernel" "$out/bundled-own-unbuilt.diags"
(cd "$bd/ownkernel" && "$lake" build) >"$out/bundled-own-build.log" 2>&1
for e in embedded supervised; do
  env -u IDEIL_WORKER_RUNTIME "$bin" --engine $e --timeout 120000 --loaded-libs --diags "$bd/ownkernel/Use.lean" \
    >"$out/bundled-own-$e.diags" 2>"$out/bundled-own-$e.err"
  check "bundled: a project with its own copy gets its own [$e]" \
    <(printf '%s\n' "3:1-3:6 info: \"the project's copy\"") "$out/bundled-own-$e.diags"
done
# another toolchain: IDEiL's own engine (the command line keeps it when asked) and the external engine
for e in embedded external; do
  "$bin" --engine $e --timeout 180000 --diags "$bd/othertc/Use.lean" >"$out/bundled-tc-$e.diags" 2>"$out/bundled-tc-$e.err"
  expect_line "bundled: a project on another toolchain does not get the app's kernel [$e]" \
    "^1:1-1:1 error: unknown module prefix 'LeanKernel'" "$out/bundled-tc-$e.diags"
  expect_line "bundled: the failed import names the two toolchains [$e]" \
    "comes with IDEiL for leanprover/lean4:v4.36.0 only .* this project uses leanprover/lean4:v4.36.0-rc2" \
    "$out/bundled-tc-$e.diags"
done
printf '#eval 1 + 1\n' >"$bd/othertc/Plain.lean"
for e in embedded supervised; do
  "$bin" --engine $e --timeout 180000 --diags "$bd/othertc/Plain.lean" >"$out/bundled-tcp-$e.diags" 2>"$out/bundled-tcp-$e.err"
  expect_proj "bundled: a plain file of a project on another toolchain is checked [$e]" \
    "1:1-1:6 info: 2" "$out/bundled-tcp-$e.diags"
done
rm -rf "$bd"
fi
fi  # bundled

if lane cadhosts; then
  if python3 -I tests/engine/cad_hosts.py; then
    pass=$((pass+1))
  else
    fail=$((fail+1)); echo "FAIL cadhosts: private compiler or engine worker"
  fi
fi

# ENGINE_LANE=cadvalues runs the ordinary CAD examples and data checks independently.
# The complete cad lane includes these same checks and the compiler-specific cases.
if lane cad || lane cadvalues; then  # the #cad command of the library cadview (tests/fixtures/cad, samples)
# Each fixture is a loose file that imports CadView, in a folder of its own outside this repository, as
# a user opens it; the expected messages are in tests/fixtures/cad/<name>.expected:
#   Labels.lean   values with the label "exact, not proved" (the cube and the ball), "approximate" with
#                 the reason at the part that made the values so (two rings), refusals at the refused part
#                 (in a term over two lines after text that is not ASCII; inside a definition, one level
#                 down), a failure of the boundary at the whole term, the result of an operation, a term
#                 that is not a solid, theorems linked to the solid (one with sorry, one that rests on
#                 compiled code), the link check refusing a theorem about something else and a
#                 definition, and the record of each #cad. A mention only in plate = plate is
#                 refused. A disjunction with True is shown, and a long statement cut and marked;
#                 values with a nested root whose coefficient is negative, in the last and first term,
#                 also from rational numbers alone, before integrals, and one with a logarithm;
#   Labels.lean   (cont.) the label from leancad's mark, with the signs of floating point in a boundary
#                 as the warnings' places (ends known approximately, with a warning on a part of the
#                 term; a pair that leancad traces, on the part that holds it; traced edges, checked on
#                 the boundary); a curve split at points on two surfaces, exact by leancad's mark; a
#                 failed boundary whose reason names a surface, with an error at the part that makes
#                 it; a scan that stopped at its budget, not evaluated; and a boundary made by hand
#                 that leancad marks exact with ends known only approximately, which the certain signs
#                 keep inexact;
#   Weaker.lean   one #cad for each function of CadView.Cad.weakerList: each makes the label
#                 approximate with a warning that names it; solids that leancad reports exact although
#                 they are not (a round made from a boundary the term builds, sizes from a float and from
#                 a series cut short, a size computed in floating point by the file's own code); a
#                 term whose code a csimp lemma resting on sorry acts on is not evaluated, with an error
#                 that names the lemma; no function of leancad that returns a solid, is given a
#                 boundary or works in floating point is left out of the list; a call of degrees in the
#                 term whose angle leancad marks exact (47.25°) is exact, one in a definition or with an
#                 angle from a definition is approximate, and one it marks rounded (20°) is approximate
#                 with leancad's mark in the warning; while a csimp lemma (resting on sorry, or proved
#                 and routing to a definition with implemented_by) replaces leancad's mark, or a proved
#                 one replaces degrees, no angle is asked about, the label is approximate and the warning
#                 names the lemma; a result computed while a proved lemma was in force is not shown once
#                 it is out of force (after its section); definitions with implemented_by, or compiled
#                 while a lemma no longer in force was, make the label approximate; one solid with its
#                 parts in both orders has one label, and the scans of three pairs of terms that differ
#                 only in order are the same; a function of the list reached through two definitions
#                 has a warning at each; partial definitions (also a where helper, a mutual block,
#                 behind an instance, made by a macro) and opaque constants are approximate, except an
#                 opaque constant whose type fixes its value, and well-founded recursion is exact; a
#                 lemma on leancad's bounds leaves the comparison as it is; lemmas on the functions of
#                 Lean behind the operators and literals of rationals leave the values exact; a twin
#                 that the file declares for a definition (c._unsafe_rec) makes the label approximate,
#                 and a twin declared for the next definition that #cad adds, or for the one of
#                 leancad's mark of an angle, changes nothing;
#   Labels.lean   (cont.) numbers that leancad's exact arithmetic does not cover (the root of a negative
#                 number or of 0, roots out of order), in the term, by a definition, in a part, in a moved
#                 solid: an error at the term and at the part that names the number, no value; the numbers
#                 that leancad makes are covered, and each number of each kind of surface is looked at;
#   VolumeBounds.lean  a reported volume against the bounds that leancad computes for its recipe
#                 (cad.boundsDepth): outside them, or a negative volume, is an error with the numbers and
#                 no value; the same solid at a lower depth shows its values (the depth is part of the
#                 memo's key); a recipe with no box has a warning; the comparison is exact (10^-30 is
#                 seen) and one that does not decide is a warning; a box given by hand (prim with a box,
#                 mapped; in the term, a definition, a let, an instance) makes the label approximate,
#                 with the warning at the part that gives it, and a match on prim of any shape does not;
#                 so does a surface given by hand, one of each kind that leancad does not check or
#                 measure in full, and none of the six other kinds; surfaces that leancad refuses, and
#                 surfaces taken out of a solid that leancad made, in a part of their own;
#   Walls.lean    a solid whose boundary leancad finds and does not measure (a ring cut along its tube): the
#                 counts of the boundary, also where the number of faces is not told, and the reason; a shell
#                 whose wall leaves no hollow has a warning at the call, in the term, or at the term when a
#                 definition makes it, and one with a hollow, or in a branch, has none;
#   ErasedProofs.lean  terms that rest on sorry or on an axiom of the file through a proof that
#                 compiled code relies on (a case that cannot happen, an index out of bounds, in the
#                 term, in a definition, in a theorem, in a Fin value, in a Decidable instance, in a
#                 termination proof, by native_decide, in a lemma of a definition, in the body of a
#                 partial definition, also one that a macro makes, in the function that implemented_by
#                 names, in a twin that the file declares, in a csimp lemma): no values, an error at the
#                 part that brings the proof in; under a scan budget of 1, an error at the whole term;
#                 the same terms with real proofs are exact, not proved;
#   KernelRecheck.lean  terms that rely on a declaration that Lean's kernel does not accept now (a theorem
#                 admitted with debug.skipKernelTC, behind a csimp lemma, two theorems below it, on a
#                 function of leancad, as an index past the end, in the term, a theorem that a
#                 metaprogram adds, unsafe code behind implemented_by, a cycle, a missing name, a
#                 reach over the budget): no values, an error that names it; the same recipes with
#                 true proofs are exact, not proved, and a partial definition's body is checked as a
#                 safe definition; an opaque constant of Lake is approximate;
#   CompilerNames.lean  while the environment holds a declaration under a name of the compiler's own
#                 code, no term is evaluated and the error names it; a term elaborated with one that
#                 was dropped again leaves no result behind;
#   ConstructorIndex.lean  the constructor index that Lean generates for a type of the file, with its
#                 compiled code, keeps the label (derived equality, order and BEq, compare, ==,
#                 .ctorIdx; a type with indices, with a universe, in a mutual block, from a macro,
#                 nested, private; a pair the file writes with the same content); every other form is
#                 approximate, or not evaluated where it runs unsafe code that Lean did not make
#                 (an index of the file with its own code, a body or value not Lean's,
#                 implemented_by put on a generated index, also set back to Lean's code, on a
#                 structure, on the compiled code, on a constructor, a twin, extern, the tag read by
#                 code of the file, a value written with OfNat literals) or, under a lemma that rests
#                 on sorry, not evaluated; a result computed while the index ran other code is not
#                 shown again once it runs Lean's, also when the attribute ends at the same value;
#   Exported.lean  a declaration exported under a symbol (a definition, the compiled code of an index
#                 with Lean's content, a generated one given the attribute afterwards), a definition
#                 under whose symbol another is exported, and a name exported when an earlier #cad of
#                 the process reached it: approximate, with the values that the code computes;
#   HeldCode.lean  a definition named under Lake, under the exporter of declarations or under another
#                 part of Lean's toolchain, one compiled in a package of the app's programs, and a
#                 name that an earlier #cad saw compiled in such a package, and a private name and a
#                 name with macro scopes of a module under Lake: approximate; definitions compiled in
#                 packages whose symbols can be those of an app's package (cadview_, ideil-tools):
#                 approximate; one in ideil_extra or cadviewx: exact;
#   held/         definitions named as functions that Lake's library and the app's programs hold, a
#                 module of a project named as the app's own package, a module of a project in the
#                 package cadview_ under the symbol of a private function of CadView, in both engines
#                 and plain lean: approximate; a copy of leancad other than the app's, in plain lean
#                 with and without the app's leancad library loaded: approximate (the census of the
#                 symbols of the programs is the lane census);
#   imported/     modules of a project built by plain lean: a theorem built without the kernel's check,
#                 a declaration under a name of the compiler's own code, a false theorem under a name
#                 of the compiled code of Lean's library, a declaration that the kernel refused with
#                 its error not shown, constructor indices that Lean generates (one run as other code
#                 and set back), declarations exported under a symbol (one under the symbol of a
#                 definition of the file that imports it);
#   sketched/     a solid that the sketcher makes, in the private lean with the sketcher's modules;
#   Approximate.lean  threads, pipes and smooth outlines: approximate in every line, and the refusals
#   Bodies.lean   a part of several bodies: the sum, a line for each body, their labels, colors and refusals
#   Pieces.lean   a cube split from several sides in one feature, and pieces kept: exact, and with one rounded number not
#   Patterns.lean copies of tools and bodies: exact where every angle is, and weaker for a place taken without its mark
#   ClosedForms.lean  reads closed forms back and compares what they stand for with the value: a family
#                 made in the program, the values of round parts, and each one in the messages of this
#                 run with its decimal;
#   Memo.lean     the memo shows a result again at once; a solid not computed in time is shown as such;
#                 a definition and an opaque constant given new values in one process give new values
#                 (the values of the opaque constant approximate);
#   reimport/     two documents of one project in one embedded engine, a module rebuilt between them;
#   BorrowedRoots.lean, borrowed/  modules of a project under the first components of leancad and Lean;
#   initialized/  constants of an imported module that an initialization sets (@[init], initialize).
# Labels and Weaker run in the embedded engine (the library interpreted), in the shared-runtime worker
# (the library's plugin loaded) and in the matching verified private compiler. Completed calculations
# with the same imports, options and permissions have the same messages at the same places.
# The stock control checks the approximate result and reason. Memo leaves a calculation running when the file
# ends, which the command-line run of the embedded engine waits for as it exits, so it runs in the
# worker and in the private compiler only. The samples of samples/ run in the worker; DegenerateParts.lean
# has leancad's refusals of degenerate shapes, each at the refused shape.
bl="$root/.lake/build/lean-libs/libraries.txt"
if ! grep -q "^cadview libcadview_CadView.dylib CadView leancad$" "$bl" 2>/dev/null; then
  fail=$((fail+1)); echo "FAIL cad: the app's libraries do not list CadView ($bl; lake build lean-libs)"
else
cd_="$(cd "$(mktemp -d /tmp/ideil-cad.XXXXXX)" && pwd -P)"
cp "$root"/tests/fixtures/cad/*.lean "$root"/samples/*.lean "$cd_/"
# Compare with the compiler of the matching distribution. Deliberately different
# roots below, and the independent symbol census, still use the stock toolchain.
# plain_lean, and "plain lean" in the name of a check that runs it, is that private
# compiler run outside the engines. It checks no import: each block compiles the
# modules of a project in the same run, or asks Lake first (sketch_current).
cad_dist="$cd_/compiler"
if ! (cd "$root" && bash scripts/cad-distribution.sh "$cad_dist") >"$out/cad-distribution.log" 2>&1; then
  cat "$out/cad-distribution.log" >&2
  rm -rf "$cd_"
  exit 1
fi
plain_lean="$cad_dist/bin/lean"
plain_path="$cad_dist/lean-libs/leancad:$cad_dist/lean-libs/cadview"
rm -f "$out"/cad-*.diags  # ClosedForms.lean reads the messages of this run only
# engine_cad ENGINE NAME: the messages of the engine for NAME.lean, without the lines of loaded libraries.
engine_cad() {
  local e=$1 n=$2 rc
  if [ "$e" = builtin ]; then
    IDEIL_WORKER_RUNTIME=builtin "$bin" --engine supervised --timeout 900000 --diags "$cd_/$n.lean" \
      >"$out/cad-$n-$e.raw" 2>"$out/cad-$n-$e.err"
  elif [ "$e" = supervised ]; then
    env -u IDEIL_WORKER_RUNTIME "$bin" --engine supervised --timeout 300000 --loaded-libs --diags "$cd_/$n.lean" \
      >"$out/cad-$n-$e.raw" 2>"$out/cad-$n-$e.err"
  else
    "$bin" --engine "$e" --timeout 300000 --diags "$cd_/$n.lean" >"$out/cad-$n-$e.raw" 2>"$out/cad-$n-$e.err"
  fi
  rc=$?
  if [ "$rc" != 0 ]; then
    fail=$((fail+1)); echo "FAIL cad: $n [$e] exit $rc"; cat "$out/cad-$n-$e.err"
  fi
  grep -v '^loaded: ' "$out/cad-$n-$e.raw" >"$out/cad-$n-$e.diags"
}
# plain_cad NAME: the messages of the private `lean` for NAME.lean (its --json output, read by the system's
# jq) in the form of the engine's, start only (line, 1-based column), the lines of a message joined by
# ⏎, sorted; the engine's file the same way.
plain_cad() {
  local n=$1 rc expected=0
  (cd "$cd_" && LEAN_PATH="$plain_path" "$plain_lean" --json "$n.lean") \
    >"$out/cad-$n-plain.raw" 2>&1
  rc=$?
  if grep -q ' error: ' "$out/cad-$n-supervised.diags"; then expected=1; fi
  if [ "$rc" != "$expected" ]; then
    fail=$((fail+1)); echo "FAIL cad: $n [plain] exit $rc, expected $expected"
  fi
  if ! /usr/bin/jq -r '"\(.pos.line):\(.pos.column + 1) \(if .severity == "information" then "info"
    else .severity end): \(.data | gsub("\n"; "⏎") | sub("⏎+$"; ""))"' "$out/cad-$n-plain.raw" \
    >"$out/cad-$n-plain.unsorted"; then
    fail=$((fail+1)); echo "FAIL cad: $n [plain] invalid diagnostics"
  fi
  LC_ALL=C sort "$out/cad-$n-plain.unsorted" >"$out/cad-$n-plain.diags"
  sed -E 's/^([0-9]+:[0-9]+)-[0-9]+:[0-9]+ /\1 /; s/⏎*$//' "$out/cad-$n-supervised.diags" | LC_ALL=C sort \
    >"$out/cad-$n-supervised.starts"
}
# cad_fixture NAME WHAT: NAME.lean in the embedded engine and the worker against NAME.expected, and in
# plain `lean` against the worker; the checks are named by WHAT.
cad_fixture() {
  local n=$1 e
  for e in embedded supervised builtin; do
    engine_cad $e $n
    check "$2 [$e]" "${3:-$root/tests/fixtures/cad/$n.expected}" "$out/cad-$n-$e.diags"
  done
  expect_line "cad: the shared-runtime worker loaded the plugin of CadView [$n.lean]" \
    "^loaded: .*/lib/libcadview_CadView\\.dylib\$" "$out/cad-$n-supervised.raw"
  plain_cad $n
  check "$2, the same in plain lean" "$out/cad-$n-supervised.starts" "$out/cad-$n-plain.diags"
}
cad_fixture Labels "cad: values with their labels, refusals at the refused part, linked theorems and the link check"
if lane cad; then
cad_fixture Weaker "cad: each function of the weakening list, and floating point, make the label approximate; none is left out"
fi
cad_fixture Bodies "cad: a part of several bodies: the sum under the weakest label, each body under the label that it has alone, colors and refusals"
cad_fixture Patterns "cad: parts with copies: exact where every angle is, rounded where the kernel marks one so, approximate where a file takes the places without their marks"
cad_fixture Pieces "cad: a cube split from two sides in one feature and the pieces kept are exact; with a rounded number, axis or tool nowhere"
# The private compiler waits for the volumes of shapes in floating point; in the engines they come by
# themselves in a later run of the command.
(cd "$cd_" && LEAN_PATH="$plain_path" "$plain_lean" --json Approximate.lean) >"$out/cad-Approximate.raw" 2>&1
/usr/bin/jq -r '"\(.pos.line):\(.pos.column + 1) \(if .severity == "information" then "info"
  else .severity end): \(.data | gsub("\n"; "⏎") | sub("⏎+$"; ""))"' "$out/cad-Approximate.raw" 2>&1 \
  | LC_ALL=C sort >"$out/cad-Approximate.diags"
check "cad: threads, pipes and smooth outlines: a volume with the word approximate, beside an exact body, and refusals" \
  "$root/tests/fixtures/cad/Approximate.expected" "$out/cad-Approximate.diags"
cad_fixture VolumeBounds "cad: a reported volume outside its bounds or negative shows an error and no value; a box or a surface given by hand weakens the label"
# The whole messages for lofts, in both workers: LoftWords.expected has the words of the theorem.
for e in supervised builtin; do
  # Bounds that take over 2 s come in a later run of the command, and --diags can end before that.
  for _ in 1 2 3 4; do
    engine_cad $e LoftWords
    grep -q 'has not finished this loft yet' "$out/cad-LoftWords-$e.diags" || break
  done
  check "cad: the whole message for each kind of loft, with the word of its theorem [$e]" \
    "$root/tests/fixtures/cad/LoftWords.expected" "$out/cad-LoftWords-$e.diags"
done
cad_fixture Walls "cad: a solid that leancad does not measure shows the counts of its boundary; a shell that leaves no hollow has a warning at its call"
if lane cad; then
cad_fixture ErasedProofs "cad: a term that rests on sorry or on an axiom of the file is not evaluated, with an error at the part that brings the proof in"
fi
cad_fixture ProofsAndTypes "cad: a box given by hand, floating point or a function of the weakening list only in a proof or a type, which compiled code erases, keeps the label"
if lane cad; then
cad_fixture KernelRecheck "cad: a term that relies on a declaration that Lean's kernel does not accept now is not evaluated; true proofs admitted the same way keep the label"
cad_fixture CompilerNames "cad: no term is evaluated while the environment holds a declaration under a name of the compiler's own code"
cad_fixture ConstructorIndex "cad: the constructor index that Lean generates keeps the label; every index with other compiled code, or set to it and back, is approximate or not evaluated"
cad_fixture Exported "cad: a declaration exported under a symbol, one under whose symbol another is exported, and a name exported when an earlier #cad reached it are approximate"
cad_fixture HeldCode "cad: a name under which a process can hold code of a part of Lean's toolchain or of a package of the app's programs is approximate, and so is one that an earlier #cad saw so"
elif lane cadvalues; then
# Keep positions and compare the original assertions verbatim. Only these ranges
# contain the ordinary examples. The full fixtures run separately in the cad lane.
ordinary_cad() {
  local n=$1 ranges=$2 rows=$3
  awk -v ranges="$ranges" '
    BEGIN {
      count = split(ranges, parts, " ")
      for (i=1; i<=count; i++) {
        split(parts[i], interval, "-")
        for (j=interval[1]; j<=interval[2]; j++) keep[j] = 1
      }
    }
    FNR==NR { print (FNR in keep ? $0 : ""); next }
    { split($0, position, ":"); if (position[1] in keep) print > expected }
  ' expected="$cd_/$n.expected" "$root/tests/fixtures/cad/$n.lean" "$root/tests/fixtures/cad/$n.expected" >"$cd_/$n.lean" || exit 1
  if ! test "$(wc -l <"$cd_/$n.expected")" -eq "$rows"; then
    echo "FAIL cad: ordinary selection for $n must retain $rows diagnostic rows" >&2
    exit 1
  fi
  cad_fixture "$n" "cad: ordinary examples in $n" "$cd_/$n.expected"
}
ordinary_cad Weaker "1-193 220-243 274-274 288-288 337-344 355-371 529-676 804-811 849-849 855-941 967-1010" 211
ordinary_cad ConstructorIndex "1-129" 11
ordinary_cad ErasedProofs "1-34 58-59 172-187" 1
ordinary_cad KernelRecheck "1-23 75-75 148-157 160-165 214-218 251-259" 11
ordinary_cad CompilerNames "1-22" 1
fi
engine_cad supervised Memo
check "cad: the memo shows a result again at once; a solid not computed in time says so; an edit gives the new value" \
  "$root/tests/fixtures/cad/Memo.expected" "$out/cad-Memo-supervised.diags"
plain_cad Memo
# (plain lean does not elaborate a command again by itself, and says so in the place of the engine's words)
# There it is a warning, since nothing comes by itself.
sed -i '' -E 's/(info|warning): (leancad has not finished this solid after 0 ms).*/\2/' "$out/cad-Memo-supervised.starts" "$out/cad-Memo-plain.diags"
check "cad: the memo, the same in plain lean" "$out/cad-Memo-supervised.starts" "$out/cad-Memo-plain.diags"
# (no message may depend on how long the check of a recipe takes)
sed -i '' '16s/$/ set_option cad.timeout 600000/' "$cd_/BoundaryChecks.lean"
engine_cad supervised BoundaryChecks
check "cad: open solids and invalid outlines have specific refusals, a flat triangle turns to part of a cone" \
  "$root/tests/fixtures/cad/BoundaryChecks.expected" "$out/cad-BoundaryChecks-supervised.diags"
# the samples: an exact part with a linked theorem, the README's sponge, a refused part, a traced curve
for n in PlateWithHoles Sponge RefusedPart TracedCurve DegenerateParts; do engine_cad supervised $n; done
expect_line "cad: the plate with holes is exact, not proved" \
  "^28:6-28:11 info: volume 4 - 1/16·π, exact, not proved \(≈ 3\\.803650\)⏎" "$out/cad-PlateWithHoles-supervised.diags"
expect_line "cad: the plate names its linked theorem" \
  "Theorems linked to this solid⏎.*⏎plate_holds_centre : plate\.holds .* = true" "$out/cad-PlateWithHoles-supervised.diags"
expect_line "cad: the sponge in the ball is exact, not proved" \
  "^45:6-45:20 info: volume -1582/27 \\+ .*, exact, not proved \(≈ [0-9.]+\)⏎" "$out/cad-Sponge-supervised.diags"
expect_line "cad: the refused part has the error at the refused cylinder" \
  "^20:3-20:49 error: leancad refused this part: a cylinder with no radius or no length" "$out/cad-RefusedPart-supervised.diags"
expect_line "cad: the traced curve is approximate" \
  "^22:6-22:11 info: volume (about 19\\.739209, approximate|[0-9.]* ± [0-9.]*, guaranteed(, for a recipe [a-z ]*)?)" "$out/cad-TracedCurve-supervised.diags"
expect_line "cad: the traced curve has its reason as a warning" \
  "^22:6-22:11 warning: Not exact here, .* its tracer decides in floating point whether and where they meet\\.\$" \
  "$out/cad-TracedCurve-supervised.diags"
expect_line "cad: the ring with tube crossings has leancad's reason as an error, with the surface it names" \
  "^29:6-29:13 warning: leancad did not measure the boundary of this solid: a torus's face with a crossing for an edge is not measured, .*\. It is about a torus \\(about \\(0, 0, 0\\) along \\(0, 0, 1/4\\), 2 and 1/2\\)\." \
  "$out/cad-TracedCurve-supervised.diags"
expect_line "cad: a rib of no thickness is refused at the rib" \
  "^21:14-21:49 error: leancad refused this part: a block with a side of no length" "$out/cad-DegenerateParts-supervised.diags"
expect_line "cad: a ring whose disc does not reach its axis is refused at the ring" \
  "^23:14-23:49 error: leancad refused this part: a torus \\(about \\(2, 1, 0\\) along \\(0, 0, 1\\), -2 and 1\\) whose numbers are not those of a surface of its kind" \
  "$out/cad-DegenerateParts-supervised.diags"
expect_line "cad: an outline of three points on a line is refused at the outline" \
  "^25:14-25:50 error: leancad refused this part: an outline whose signed area is zero" "$out/cad-DegenerateParts-supervised.diags"
if lane cad; then
# two documents of one project in one embedded engine, with the project's module rebuilt between
# them (tests/fixtures/cad/reimport): the first fills the memo and collects the imported theorems of
# its import, then puts the rebuilt module in place; the second, a new import of the same module
# names, is served nothing of the first's: its sponge is still being computed, and its sizes,
# compiled while a lemma that rests on sorry was in force, are not evaluated, with errors that name
# the rebuilt module's lemma.
ri="$(cd "$(mktemp -d /tmp/ideil-cad-reimport.XXXXXX)" && pwd -P)"; fxr="$root/tests/fixtures/cad/reimport"
for v in first rebuilt; do
  mkdir -p "$ri/$v"; cp "$fxr/lakefile.toml" "$fxr/lean-toolchain" "$ri/$v/"
done
cp "$fxr/Helper.lean" "$ri/first/Helper.lean"; cp "$fxr/HelperRebuilt.lean" "$ri/rebuilt/Helper.lean"
for v in first rebuilt; do
  (cd "$ri/$v" && "$lake" build >"$out/cad-reimport-$v.log" 2>&1) || { echo "cad: reimport build $v failed"; cat "$out/cad-reimport-$v.log"; }
done
cp "$fxr/Second.lean" "$ri/first/Second.lean"
{ cat "$fxr/First.lean"
  printf '\n#eval show IO Unit from do\n  IO.FS.rename "%s" "%s"\n  IO.FS.rename "%s" "%s"\n' \
    "$ri/first/.lake" "$ri/first-lake" "$ri/rebuilt/.lake" "$ri/first/.lake"
  printf '  IO.FS.writeFile "%s" (← IO.FS.readFile "%s")\n' "$ri/first/Helper.lean" "$ri/rebuilt/Helper.lean"
} >"$ri/first/First.lean"
"$bin" --engine embedded --timeout 300000 --diags "$ri/first/First.lean" --then "$ri/first/Second.lean" \
  >"$out/cad-reimport.diags" 2>"$out/cad-reimport.err"
expect_line "cad: a new import in the same process is served nothing of the memo of the one before" \
  "^[0-9]+:[0-9]+-[0-9]+:[0-9]+ info: leancad has not finished this solid after 0 ms" "$out/cad-reimport.diags"
expect_line "cad: a size compiled under a sorry lemma of a rebuilt module, imported again in the same process, is not evaluated" \
  "^[0-9]+:[0-9]+-[0-9]+:[0-9]+ error: #cad does not evaluate this solid: bentSize uses the lemma same_eq_inv \(it can put Rat\.inv in the place of same in compiled code\), which rests on sorry" "$out/cad-reimport.diags"
expect_line "cad: the same through a function of the rebuilt module" \
  "^[0-9]+:[0-9]+-[0-9]+:[0-9]+ error: #cad does not evaluate this solid: bentSame uses the lemma same_eq_inv \(it can put Rat\.inv in the place of same in compiled code\), which rests on sorry" "$out/cad-reimport.diags"
if grep -q "volume about [12]\.500000" "$out/cad-reimport.diags"; then
  fail=$((fail+1)); echo "FAIL cad: no size compiled under the rebuilt module's lemma is measured"; sed 's/^/    /' "$out/cad-reimport.diags"
else pass=$((pass+1)); fi
if grep -q "exact, not proved" "$out/cad-reimport.diags"; then
  fail=$((fail+1)); echo "FAIL cad: no value of the second document is exact"; sed 's/^/    /' "$out/cad-reimport.diags"
else pass=$((pass+1)); fi
rm -rf "$ri"
# modules under the first components of leancad's kernel and of Lean's own library that are none of
# theirs (tests/fixtures/cad/borrowed): a folder with copies of leancad's and of Lean's modules and one
# module more under each root, in plain lean. #cad trusts only the modules its package was built
# with, so it looks into both, and neither size, compiled under a sorry lemma, is evaluated.
br="$(cd "$(mktemp -d /tmp/ideil-cad-roots.XXXXXX)" && pwd -P)"
cp -c -R "$root/.lake/build/lean-libs/leancad/"* "$IDEIL_SUITE_TOOLCHAIN_DIR/lib/lean/Lean" \
  "$IDEIL_SUITE_TOOLCHAIN_DIR/lib/lean/Lean."* "$br/"
for m in LeanKernel/Borrowed Lean/Borrowed; do
  (cd "$root/tests/fixtures/cad/borrowed" && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" -o "$br/$m.olean" "$m.lean") \
    >>"$out/cad-borrowed-build.log" 2>&1
done
(cd "$cd_" && LEAN_PATH="$br:$root/.lake/build/lean-libs/cadview" "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" BorrowedRoots.lean) \
  >"$out/cad-borrowed.out" 2>&1
# The same file through the private compiler, which gives the stock compiler's result while another
# folder holds the root of one of the libraries that it verifies.
(cd "$cd_" && LEAN_PATH="$br:$cad_dist/lean-libs/cadview" "$plain_lean" BorrowedRoots.lean) \
  >"$out/cad-borrowed-private.out" 2>&1
for o in "$out/cad-borrowed.out" "$out/cad-borrowed-private.out"; do
  expect_line "cad: a module under leancad's first component that is not leancad's is looked into [$(basename "$o" .out)]" \
    "error: #cad does not evaluate this solid: kernelLikeSize uses the lemma kernelLikeSame_eq \(it can put Rat\.inv" "$o"
  expect_line "cad: a module under Lean's first component that is not Lean's is looked into [$(basename "$o" .out)]" \
    "error: #cad does not evaluate this solid: leanLikeSize uses the lemma leanLikeSame_eq \(it can put Rat\.inv" "$o"
done
# Both solids are refused, so no number may appear under any label. The stock compiler never shows the
# exact label, so a search for that label alone would accept a size that was evaluated.
if grep -qE "exact, not proved|(volume|area) (about )?[0-9]" "$out/cad-borrowed.out" "$out/cad-borrowed-private.out"; then
  fail=$((fail+1)); echo "FAIL cad: no size of a borrowed root is exact"
  sed 's/^/    /' "$out/cad-borrowed.out" "$out/cad-borrowed-private.out"
else pass=$((pass+1)); fi
rm -rf "$br"
# modules of a project (tests/fixtures/cad/imported), each built by plain lean into a folder of its own,
# and a file that imports one, in the private lean: a theorem built with the kernel's check turned off is
# checked again and the term that relies on it is not evaluated, while a true bound keeps the label;
# a declaration of an imported module under a name of the compiler's own code stops every #cad; a
# false theorem of the project under a name of the compiled code of Lean's library is checked again
# like any other declaration of the project, not trusted as the library's; the constructor indices of
# an imported module are approximate, since a module keeps only the last value of implemented_by (one
# ran other code while a size was compiled); a declaration exported under a symbol, and a definition
# of the file under whose symbol an imported one is exported, are approximate.
im="$(cd "$(mktemp -d /tmp/ideil-cad-imported.XXXXXX)" && pwd -P)"
for m in UncheckedBound CodeNamed LibraryCodeNamed RefusedHidden GeneratedIndex ExportedCode; do
  (cd "$root/tests/fixtures/cad/imported" && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" -o "$im/$m.olean" "$m.lean") \
    >>"$out/cad-imported-build.log" 2>&1
done
for c in UsesUnchecked UsesCodeNamed UsesLibraryCodeNamed UsesRefusedHidden UsesGeneratedIndex UsesExportedCode; do
  (cd "$root/tests/fixtures/cad/imported" && LEAN_PATH="$im:$plain_path" "$plain_lean" "$c.lean") \
    >"$out/cad-imported-$c.out" 2>&1
done
expect_line "cad: a theorem of an imported module that the kernel did not check is checked again" \
  "error: #cad does not evaluate this solid: Lean's kernel does not accept a proof in importedFiveLtTwo" \
  "$out/cad-imported-UsesUnchecked.out"
expect_line "cad: a true bound of the same imported module keeps the label" \
  "volume 1/2 = 0\\.500000, exact, not proved" "$out/cad-imported-UsesUnchecked.out"
expect_line "cad: an imported declaration under a name of the compiler's code stops every #cad" \
  "error: #cad does not evaluate this solid: the environment holds helperSize._closed_2" \
  "$out/cad-imported-UsesCodeNamed.out"
if grep -q "exact, not proved" "$out/cad-imported-UsesCodeNamed.out"; then
  fail=$((fail+1)); echo "FAIL cad: no term is evaluated beside an imported compiler name"
  sed 's/^/    /' "$out/cad-imported-UsesCodeNamed.out"
else pass=$((pass+1)); fi
expect_line "cad: a theorem of the project under a name of the compiled code of Lean's library is checked again" \
  "error: #cad does not evaluate this solid: Lean's kernel does not accept Std\.DTreeMap\.Raw\.maxEntry\?\._boxed\._proof_1_1:" \
  "$out/cad-imported-UsesLibraryCodeNamed.out"
if grep -q "exact, not proved" "$out/cad-imported-UsesLibraryCodeNamed.out"; then
  fail=$((fail+1)); echo "FAIL cad: no term is evaluated on a false theorem under a name of the library's code"
  sed 's/^/    /' "$out/cad-imported-UsesLibraryCodeNamed.out"
else pass=$((pass+1)); fi
expect_line "cad: a declaration of an imported module that the kernel refused, its error not shown, is not relied on" \
  "error: #cad does not evaluate this solid: the term rests on the axiom importedRefusedFalse\." \
  "$out/cad-imported-UsesRefusedHidden.out"
expect_line "cad: a size of an imported module that compares values of its enumeration is approximate" \
  "warning: Not exact here, .*: hourSize uses Hour\.ctorIdx, which is the constructor index that Lean generates for its type, but" \
  "$out/cad-imported-UsesGeneratedIndex.out"
expect_line "cad: a size of an imported module compiled while the index ran other code is approximate" \
  "warning: Not exact here, .*: turnSize uses Turn\.ctorIdx, which is the constructor index that Lean generates for its type, but" \
  "$out/cad-imported-UsesGeneratedIndex.out"
if grep -q "exact, not proved" "$out/cad-imported-UsesGeneratedIndex.out"; then
  fail=$((fail+1)); echo "FAIL cad: no term that uses a constructor index of an imported module is exact"
  sed 's/^/    /' "$out/cad-imported-UsesGeneratedIndex.out"
else pass=$((pass+1)); fi
expect_line "cad: a size of an imported module that uses a definition exported under a symbol is approximate" \
  "warning: Not exact here, .*: importedSize uses importedOneMore, which is exported under the symbol l_Nat_nextPowerOfTwo \(export\)" \
  "$out/cad-imported-UsesExportedCode.out"
expect_line "cad: a definition under whose symbol an imported constant is exported is approximate" \
  "warning: Not exact here, .*: victimSize is compiled under the symbol l_victimSize, under which importedNinety is exported \(export\)" \
  "$out/cad-imported-UsesExportedCode.out"
if grep -q "exact, not proved" "$out/cad-imported-UsesExportedCode.out"; then
  fail=$((fail+1)); echo "FAIL cad: no term that reaches a declaration exported under a symbol is exact"
  sed 's/^/    /' "$out/cad-imported-UsesExportedCode.out"
else pass=$((pass+1)); fi
rm -rf "$im"
# names under whose symbols the app's programs and Lake's library hold code (tests/fixtures/cad/held):
# definitions of the file named as a function of Lake and as one of the exporter of declarations, and
# a module of a project whose package is named as the app's own, with a function named as one of the
# app's, each in the embedded engine, the shared-runtime worker, the built-in worker and plain lean:
# approximate, with the reason (the engines compute other values than Lean's logic gives); and a
# module of a project in the package `cadview_`, whose symbols begin with those of `cadview`, with a
# definition under the symbol of a private function of CadView, the same, and in plain lean with the
# app's leancad and CadView libraries loaded too. The census of the symbols is the lane `census`.
hd_="$(cd "$(mktemp -d /tmp/ideil-cad-held.XXXXXX)" && pwd -P)"
cp -R "$root/tests/fixtures/cad/held/." "$hd_/"
(cd "$hd_/project" && "$lake" build Probe) >"$out/cad-held-project-build.log" 2>&1
for n in LakeName ExporterName project/Use; do
  o="$out/cad-held-$(basename "$n")"
  "$bin" --engine embedded --timeout 300000 --diags "$hd_/$n.lean" >"$o-embedded.out" 2>&1
  env -u IDEIL_WORKER_RUNTIME "$bin" --engine supervised --timeout 300000 --diags "$hd_/$n.lean" \
    >"$o-supervised.out" 2>&1
  IDEIL_WORKER_RUNTIME=builtin "$bin" --engine supervised --timeout 300000 --diags "$hd_/$n.lean" \
    >"$o-builtin.out" 2>&1
  (cd "$(dirname "$hd_/$n.lean")" && LEAN_PATH="$hd_/project/.lake/build/lib/lean:$plain_path" \
    "$plain_lean" "$(basename "$n").lean") >"$o-plain.out" 2>&1
done
for e in embedded supervised builtin plain; do
  expect_line "cad: a definition named as a function of Lake is approximate [$e]" \
    "warning: Not exact here, .*: padSize uses Lake\.zpad, which is compiled under the symbol l_Lake_zpad, under which" \
    "$out/cad-held-LakeName-$e.out"
  expect_line "cad: a definition named as a function of the exporter of declarations is approximate [$e]" \
    "warning: Not exact here, .*: runSize uses LeanExport\.M\.run, which is compiled under the symbol l_LeanExport_M_run, under which" \
    "$out/cad-held-ExporterName-$e.out"
  expect_line "cad: a module of a project named as the app's own package is approximate [$e]" \
    "warning: Not exact here, .*: widthSize uses String\.displayWidth, which is compiled under the symbol lp_ideil_String_displayWidth, under which" \
    "$out/cad-held-Use-$e.out"
done
if grep -l "exact, not proved" "$out"/cad-held-{LakeName,ExporterName,Use}-{embedded,supervised,builtin,plain}.out; then
  fail=$((fail+1)); echo "FAIL cad: no name under a symbol of code that a process holds is exact"
else pass=$((pass+1)); fi
o="$out/cad-held-aliased"
(cd "$hd_/aliased" && "$lake" build Probe) >"$o-build.log" 2>&1
"$bin" --engine embedded --timeout 300000 --diags "$hd_/aliased/Use.lean" >"$o-embedded.out" 2>&1
env -u IDEIL_WORKER_RUNTIME "$bin" --engine supervised --timeout 300000 --diags "$hd_/aliased/Use.lean" \
  >"$o-supervised.out" 2>&1
IDEIL_WORKER_RUNTIME=builtin "$bin" --engine supervised --timeout 300000 --diags "$hd_/aliased/Use.lean" \
  >"$o-builtin.out" 2>&1
(cd "$hd_/aliased" && LEAN_PATH="$hd_/aliased/.lake/build/lib/lean:$plain_path" \
  "$plain_lean" Use.lean) >"$o-plain.out" 2>&1
(cd "$hd_/aliased" && LEAN_PATH="$hd_/aliased/.lake/build/lib/lean:$plain_path" \
  "$plain_lean" --load-dynlib="$cad_dist/plugins/libleancad_LeanKernel.dylib" \
  --load-dynlib="$cad_dist/plugins/libcadview_CadView.dylib" Use.lean) >"$o-loaded.out" 2>&1
for e in embedded supervised builtin plain loaded; do
  expect_line "cad: a module of a package whose symbols begin with those of cadview is approximate [$e]" \
    "warning: Not exact here, .*: probeSize uses private\.CadView\.Scene\.Decode\.0\.CadView\.Scene\.le32, which is compiled under the symbol lp_cadview___private_CadView_Scene_Decode_0__CadView_Scene_le32, under which" \
    "$o-$e.out"
done
if grep -l "exact, not proved" "$o"-{embedded,supervised,builtin,plain,loaded}.out; then
  fail=$((fail+1)); echo "FAIL cad: no size of a package whose symbols begin with those of cadview is exact"
else pass=$((pass+1)); fi
# copies of leancad other than the app's, each with leancad's modules and its own LeanKernel.Draw,
# compiled in the package leancad (held/OtherKernel.lean: Draw.four writes five bytes, so the
# declarations differ; held/OtherKernelCode.lean: adler runs crc, implemented_by, the declarations as
# the app's); in plain lean, and in plain lean with the app's leancad library loaded, as the worker
# loads it: approximate, with the module named.
for v in OtherKernel OtherKernelCode; do
  kc="$hd_/kernel-$v"; mkdir -p "$kc/src/LeanKernel"; cp -Rc "$root/.lake/build/lean-libs/leancad" "$kc/olean"
  if [ "$v" = OtherKernel ]; then
    sed 's/^def four (n : UInt32) : ByteArray := ⟨#\[\(.*\), n\.toUInt8\]⟩$/def four (n : UInt32) : ByteArray := ⟨#[\1, n.toUInt8, 0]⟩/' \
      "$root/.lake/packages/leancad/LeanKernel/Draw.lean" >"$kc/src/LeanKernel/Draw.lean"
    changed="n\.toUInt8, 0\]⟩$"
  else
    sed 's/^def four (n : UInt32)/attribute [implemented_by crc] adler\
def four (n : UInt32)/' "$root/.lake/packages/leancad/LeanKernel/Draw.lean" >"$kc/src/LeanKernel/Draw.lean"
    changed="^attribute \[implemented_by crc\] adler$"
  fi
  printf '{"name":"LeanKernel.Draw","package":"leancad","isModule":false,"importArts":{},"dynlibs":[],"plugins":[],"options":{}}' \
    >"$kc/setup.json"
  if ! grep -q "$changed" "$kc/src/LeanKernel/Draw.lean"; then
    fail=$((fail+1)); echo "FAIL cad: the test's change to leancad's LeanKernel.Draw did not apply [$v]"
    continue
  fi
  (cd "$kc/src" && LEAN_PATH="$kc/olean" "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" --setup "$kc/setup.json" \
    -o "$kc/olean/LeanKernel/Draw.olean" LeanKernel/Draw.lean) >"$out/cad-held-$v-build.log" 2>&1
  kp="$kc/olean:$root/.lake/build/lean-libs/cadview"
  (cd "$hd_" && LEAN_PATH="$kp" "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" "$v.lean") >"$out/cad-held-$v-plain.out" 2>&1
  (cd "$hd_" && LEAN_PATH="$kp" "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" \
    --load-dynlib="$root/.lake/build/lib/libleancad_LeanKernel.dylib" "$v.lean") >"$out/cad-held-$v-loaded.out" 2>&1
  # The same through the private compiler, which gives the stock compiler's result while another folder
  # holds leancad's root.
  kq="$kc/olean:$cad_dist/lean-libs/cadview"
  (cd "$hd_" && LEAN_PATH="$kq" "$plain_lean" "$v.lean") >"$out/cad-held-$v-private.out" 2>&1
  (cd "$hd_" && LEAN_PATH="$kq" "$plain_lean" \
    --load-dynlib="$cad_dist/plugins/libleancad_LeanKernel.dylib" "$v.lean") >"$out/cad-held-$v-private-loaded.out" 2>&1
  for e in plain loaded private private-loaded; do
    expect_line "cad: a copy of leancad other than the app's is approximate [$v, $e]" \
      "warning: Not exact here, .*: LeanKernel\.Draw is a module of leancad that differs here from the one" \
      "$out/cad-held-$v-$e.out"
  done
  if grep -q "exact, not proved" "$out/cad-held-$v"-{plain,loaded,private,private-loaded}.out; then
    fail=$((fail+1)); echo "FAIL cad: no term over a copy of leancad other than the app's is exact [$v]"
  else pass=$((pass+1)); fi
done
rm -rf "$hd_"
fi
# a solid that the sketcher makes (tests/fixtures/cad/sketched), in the private lean with the sketcher's
# modules on the search path, which #cad looks into as a project's own: exact, not proved.
sk="$root/sketch/.lake/build/lib/lean"
if ! sketch_current SketchSamples; then
  fail=$((fail+1))
else
  (cd "$root/tests/fixtures/cad/sketched" && LEAN_PATH="$sk:$plain_path" "$plain_lean" SketchedSlot.lean) \
    >"$out/cad-sketched.out" 2>&1
  expect_line "cad: the sketcher's slot is exact, not proved" \
    "^volume 600 \+ 50·π, exact, not proved \(≈ 757\.079633\)" "$out/cad-sketched.out"
  # features made of sketches: each value is exact, and the sketch with freedom left has its remark
  (cd "$root/tests/fixtures/cad/sketched" && LEAN_PATH="$sk:$plain_path" "$plain_lean" SketchedParts.lean) \
    >"$out/cad-sketched-parts.out" 2>&1
  expect_line "cad: a sketched circle, revolved, is exact, not proved" \
    "^volume 40·π\^2, exact, not proved \(≈ 394\.784176\)" "$out/cad-sketched-parts.out"
  expect_line "cad: a quarter turn of it is exact, not proved" \
    "^volume 10·π\^2, exact, not proved \(≈ 98\.696044\)" "$out/cad-sketched-parts.out"
  expect_line "cad: a sketched plate with a hole is exact, not proved" \
    "^volume 24 - 2·π, exact, not proved \(≈ 17\.716815\)" "$out/cad-sketched-parts.out"
  if [ "$(grep -c "^volume .* exact, not proved" "$out/cad-sketched-parts.out")" = 4 ] &&
     [ "$(grep -c "has 2 degrees of freedom left: its places as drawn are taken" "$out/cad-sketched-parts.out")" = 1 ]; then
    pass=$((pass+1))
  else
    fail=$((fail+1)); echo "FAIL cad: four exact parts, and one remark on the sketch with freedom left"
    sed 's/^/    /' "$out/cad-sketched-parts.out" | head -40
  fi
  for test in MeasureBinding MeasurePipe ClosedForms ReportWords SplitLabels LoftChecks LoftKinds FeatureWrite; do
    case "$test" in
      MeasurePipe) args=(--run "$test.lean" "$cad_dist/bin/cad-measure") ;;
      ClosedForms)
        args=(--run "$test.lean")
        if ! lane cad && lane cadvalues; then args+=(--ordinary); fi
        args+=("$out"/cad-*.diags) ;;
      ReportWords) args=(--run "$test.lean") ;;
      SplitLabels) args=(--run "$test.lean" "$out"/cad-Bodies-*.diags) ;;
      *) args=("$test.lean") ;;
    esac
    if ! (cd "$cd_" && LEAN_PATH="$sk:$plain_path" "$plain_lean" "${args[@]}") \
      >"$out/cad-$test.out" 2>&1; then
      fail=$((fail+1)); echo "FAIL cad: $test"; cat "$out/cad-$test.out"
    fi
  done
  expect_line "cad: the binding checks every candidate" "^CAD measurement bindings passed$" "$out/cad-MeasureBinding.out"
  # bounds on the volume (tests/fixtures/cad/Bounds.lean). The private compiler waits for them. That
  # they come by themselves in the engines is tested in LeanTests/LeftRunning.lean.
  (cd "$cd_" && LEAN_PATH="$plain_path" "$plain_lean" --json Bounds.lean) >"$out/cad-Bounds.json" 2>&1
  if (cd "$cd_" && LEAN_PATH="$plain_path" "$plain_lean" --run BoundsText.lean Bounds.lean "$out/cad-Bounds.json") \
      >"$out/cad-BoundsText.out" 2>&1; then
    pass=$((pass+1))
  else
    fail=$((fail+1)); echo "FAIL cad: each printed bound holds the known volume"; cat "$out/cad-BoundsText.out"
  fi
  expect_line "cad: bounds beside an exact value, alone, and for a solid without a boundary" \
    "^Bounds.lean: 16 volumes lie within the bounds as they are printed" "$out/cad-BoundsText.out"
  expect_line "cad: Lean's kernel accepts the recipe of each kind of loft, and the view draws it" "^CAD lofts passed$" "$out/cad-LoftChecks.out"
  expect_line "cad: a loft is not read as a solid, and its faces have no links" "^CAD lofts keep their type$" "$out/cad-LoftChecks.out"
  expect_line "cad: each kind of loft has the word of the theorem that is about it, or none" "^CAD lofts of each kind have their word$" "$out/cad-LoftChecks.out"
  expect_line "cad: a loft with a number from floating point says that it can hold rounded numbers" "^CAD lofts from floating point have their note$" "$out/cad-LoftChecks.out"
  expect_line "cad: each choice for a loft changes one argument of the call and is then in force" "^CAD loft kinds passed$" "$out/cad-LoftKinds.out"
  expect_line "cad: each change of a feature gives the expected text, and random changes go back byte for byte" "^CAD features passed: " "$out/cad-FeatureWrite.out"
  (cd "$cd_" && LEAN_PATH="$plain_path" "$plain_lean" --json Lofts.lean) >"$out/cad-Lofts.json" 2>&1
  expect_line "cad: a loft has bounds on its volume" \
    '"data":"volume 81680\.7[0-9]* ± 0\.0[0-9]*, guaranteed for the places joined as computed' "$out/cad-Lofts.json"
  expect_line "cad: a refused loft has leancad's reason" \
    '"data":"leancad refused this loft: a loft with a straight skin whose direction at an end is given' "$out/cad-Lofts.json"
  expect_line "cad: one-shot measurements" "^CAD measurement pipes passed$" "$out/cad-MeasurePipe.out"
  expect_line "cad: each closed form, read back, stands for its value" "^CAD closed forms passed: " "$out/cad-ClosedForms.out"
fi
if lane cad; then
# constants of an imported module of a project whose compiled values an initialization gives at
# import (tests/fixtures/cad/initialized: @[init] and initialize), in the embedded engine, the
# shared-runtime worker and plain lean: each label is approximate, with a warning that names the
# constant, also when the term reaches it through a definition.
ip="$(cd "$(mktemp -d /tmp/ideil-cad-init.XXXXXX)" && pwd -P)"
cp "$root"/tests/fixtures/cad/initialized/* "$ip/"
(cd "$ip" && "$lake" build >"$out/cad-init-build.log" 2>&1) || { echo "cad: initialized build failed"; cat "$out/cad-init-build.log"; }
"$bin" --engine embedded --timeout 300000 --diags "$ip/Initialized.lean" >"$out/cad-init-embedded.out" 2>"$out/cad-init-embedded.err"
env -u IDEIL_WORKER_RUNTIME "$bin" --engine supervised --timeout 300000 --diags "$ip/Initialized.lean" \
  >"$out/cad-init-supervised.out" 2>"$out/cad-init-supervised.err"
(cd "$ip" && LEAN_PATH="$ip/.lake/build/lib/lean:$plain_path" "$plain_lean" Initialized.lean) \
  >"$out/cad-init-plain.out" 2>&1
for w in embedded supervised plain; do
  expect_line "cad: a definition that an init attribute gives its compiled value is approximate [$w]" \
    "warning: Not exact here, .*: initDefSize is given its compiled value by an initialization" "$out/cad-init-$w.out"
  expect_line "cad: a constant that initialize sets is approximate [$w]" \
    "warning: Not exact here, .*: initSize is given its compiled value by an initialization" "$out/cad-init-$w.out"
  expect_line "cad: the same through a definition [$w]" \
    "warning: Not exact here, .*: initThrough uses initDefSize, which is given its compiled value" "$out/cad-init-$w.out"
  if grep -q "exact, not proved" "$out/cad-init-$w.out"; then
    fail=$((fail+1)); echo "FAIL cad: no size that an initialization sets is exact [$w]"; sed 's/^/    /' "$out/cad-init-$w.out"
  else pass=$((pass+1)); fi
done
rm -rf "$ip"
fi
rm -rf "$cd_"
fi
fi  # cad

if lane census; then  # the symbols of the programs that run #cad (tests/fixtures/cad/held/Census.lean)
# Every symbol of compiled Lean code in the programs that run #cad and in the libraries that they
# load, read against the environment of `import CadView` and the rule of CadView.Cad.codeUnder?: a
# symbol of a package must begin with the prefix of one of the app's packages, a symbol without a
# package must read back as a name, and each name that a file can declare under one must give the
# weaker label; planted symbols first, each reported or passed as it must be. The engine's programs
# and libraries are required; with CAD_CENSUS_ALL=1 (the gate's step engine-census) the editor's,
# the terminal's and the shipped programs are required too, otherwise they are read when they are
# built (the lane writes what it read to census-read.txt).
# Require a successful read of every image, before sorting any names. Keep the
# original diagnostic and the path even when the last image is readable.
census_read() {
  local dst=$1 image
  shift
  : >"$dst.raw" || return 1
  for image in "$@"; do
    if ! nm -gjU "$image" >>"$dst.raw"; then
      echo "census: cannot read $image into $dst.raw" >&2
      return 1
    fi
  done
  LC_ALL=C sort -u "$dst.raw" >"$dst" || return 1
}
# Check every collected name with the same Lean program, including the negative control.
census_check() {
  (cd "$cs_" && CAD_HELD_SYMBOLS="$1" \
    LEAN_PATH="$root/.lake/build/lean-libs/leancad:$root/.lake/build/lean-libs/cadview" \
    "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" Census.lean)
}
progs=("$bin" "$root/.lake/build/bin/ideil-engine-rt" "$root/.lake/build/lib/libideil_engine.dylib"
  "$root/.lake/build/lib/libcadview_CadView.dylib" "$root/.lake/build/lib/libleancad_LeanKernel.dylib")
others=(ideil ideil-gui ideil-product ideil-gui-product)
missing=""
for p in "${progs[@]}"; do [ -f "$p" ] || missing="$missing $p"; done
if [ "${CAD_CENSUS_ALL:-0}" = 1 ]; then
  for p in "${others[@]}"; do [ -f "$root/.lake/build/bin/$p" ] || missing="$missing $root/.lake/build/bin/$p"; done
fi
if [ -n "$missing" ]; then
  fail=$((fail+1))
  echo "FAIL census: the census of held symbols needs$missing (lake build ideil-engine ideil-engine-rt ideil-engine-lib lean-libs ${others[*]})"
else
  for p in "${others[@]}"; do
    [ -f "$root/.lake/build/bin/$p" ] && progs+=("$root/.lake/build/bin/$p")
  done
  progs+=("$IDEIL_SUITE_TOOLCHAIN_DIR"/lib/lean/*.dylib)
  printf '%s\n' "${progs[@]}" >"$out/census-read.txt"
  cs_="$(cd "$(mktemp -d /tmp/ideil-census.XXXXXX)" && pwd -P)"
  cp "$root/tests/fixtures/cad/held/Census.lean" "$cs_/"
  if census_read "$cs_/invalid" "$root/lean-toolchain" "$bin" 2>"$out/census-invalid.err" ||
     ! grep -Fq "census: cannot read $root/lean-toolchain into " "$out/census-invalid.err"; then
    fail=$((fail+1)); echo "FAIL census: a non-object before a readable image must fail the census"
  else pass=$((pass+1)); fi
  if ! census_read "$cs_/symbols.txt" "${progs[@]}"; then
    fail=$((fail+1)); echo "FAIL census: incomplete symbol list $cs_/symbols.txt"
  else
    if ! { cat "$cs_/symbols.txt" && echo _lp_mathlib_Foo_bar; } >"$cs_/unknown" ||
       census_check "$cs_/unknown" >"$out/census-unknown.out" 2>&1 ||
       ! grep -Fq '_lp_mathlib_Foo_bar: a symbol of a package' "$out/census-unknown.out"; then
      fail=$((fail+1)); echo "FAIL census: a symbol of an unknown package must fail the census"
    else pass=$((pass+1)); fi
    if ! census_check "$cs_/symbols.txt" >"$out/census.out" 2>&1; then
      fail=$((fail+1)); echo "FAIL census: could not verify $cs_/symbols.txt"
    fi
    expect_line "census: the census reads its planted symbols as it must" \
      "^the census reads its [0-9]+ planted symbols as it must$" "$out/census.out"
    expect_line "census: every symbol of code that the app's programs hold is one of the app's packages or a name that gives the weaker label" \
      "^[0-9]+ names are compiled under symbols of code that these programs hold, and each that a file can declare gives the weaker label$" \
      "$out/census.out"
    if grep -q "error" "$out/census.out"; then
      fail=$((fail+1)); echo "FAIL census: the census of held symbols reports an error"
      sed 's/^/    /' "$out/census.out" | head -10
    else pass=$((pass+1)); fi
  fi
  rm -rf "$cs_"
fi
fi  # census

if lane cadscan; then  # the rules of the scan of #cad, the key of its memo, the numbers it refuses (tests/fixtures/cad/ScanRules.lean, MoreRules.lean, Recursors.lean, MemoKeys.lean, NumberForms.lean), the functions of leancad that its list needs (KernelFunctions.lean), those beside which it trusts a mark (AllowedList.lean)
# Each file asks the functions of CadView.Cad about small terms, one rule at a time, in copies of the
# environment that it throws away: no #cad command runs and no term is evaluated. The suite's own `lean`
# reads it with the app's two libraries and nothing else on the path; it must end with its last message
# and no error. First a copy with one expectation made wrong, which must fail with that entry's name.
dl_="$root/.lake/build/lean-libs"
if ! [ -d "$dl_/leancad" ] || ! [ -d "$dl_/cadview" ]; then
  fail=$((fail+1)); echo "FAIL cadscan: the app's libraries are not built (lake build lean-libs)"
else
  dt_="$(cd "$(mktemp -d /tmp/ideil-cadscan.XXXXXX)" && pwd -P)"
  # scan_data NAME: NAME.lean of $dt_ read by lean, its messages in $out/cadscan-NAME.out
  scan_data() {
    (cd "$dt_" && LEAN_PATH="$dl_/leancad:$dl_/cadview" "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" "$1.lean") >"$out/cadscan-$1.out" 2>&1
  }
  # scan_rule FILE MESSAGE ENTRY FROM TO: FILE.lean passes with MESSAGE; with FROM replaced by TO in its
  # entry ENTRY it fails, names the entry and does not give MESSAGE
  scan_rule() {
    local file="$root/tests/fixtures/cad/$1.lean" text
    text="$(cat "$file")"
    printf '%s\n' "${text/"$4"/$5}" >"$dt_/Wrong$1.lean"
    if cmp -s "$file" "$dt_/Wrong$1.lean" || scan_data "Wrong$1" || ! grep -Fq "error: $3: " "$out/cadscan-Wrong$1.out" ||
        grep -Fq "$2" "$out/cadscan-Wrong$1.out"; then
      fail=$((fail+1)); echo "FAIL cadscan: a wrong expectation in $1.lean must fail with its name"
      sed 's/^/    /' "$out/cadscan-Wrong$1.out" | head -10
    else pass=$((pass+1)); fi
    cp "$file" "$dt_/"
    if scan_data "$1" && grep -Fq "$2" "$out/cadscan-$1.out"; then pass=$((pass+1)); else
      fail=$((fail+1)); echo "FAIL cadscan: $1.lean"; sed 's/^/    /' "$out/cadscan-$1.out" | head -30
    fi
  }
  scan_rule ScanRules "CAD scan controls passed" "control: a plain term" \
    '"control: a plain term" []' '"control: a plain term" ["a reason"]'
  scan_rule MemoKeys "CAD memo key controls passed" "another depth" '(depth := 7)' '(depth := 8)'
  scan_rule MoreRules "more CAD controls passed" "control: the budget" \
    '"control: the budget" []' '"control: the budget" ["a reason"]'
  scan_rule Recursors "CAD recursion controls passed" "recursion by a measure" \
    '"recursion by a measure" ``measured []' '"recursion by a measure" ``measured ["a reason"]'
  scan_rule NumberForms "CAD number controls passed" "failed" '("0·√2", .flat ⟨[(2, 0)]⟩)' '("0·√2", raw)'
  # the walk over leancad's functions; the wrong copy leaves out the reason of one of them
  scan_rule KernelFunctions "CAD kernel function controls passed" "LeanKernel.Solid.turn" '[``Solid.turn]' '[]'
  # a walk that goes on through what the scan leaves out comes from a wrapper to all that makes a boundary
  scan_rule KernelFunctions "CAD kernel function controls passed" "LeanKernel.Brep.measure" '!leftOut n k && ' ""
  # the functions beside which a mark is trusted; the wrong copy takes one on the list that takes marks off
  scan_rule AllowedList "CAD allowed list controls passed" "LeanKernel.Solid.bare" 'allowed.toList' 'allowed.toList ++ [``Solid.bare]'
  # the same for a frame from a face, among the functions below which the scan leaves something out
  scan_rule AllowedList "CAD allowed list controls passed" "LeanKernel.Solid.faceFrame" ':= ownMark' ':= ownMark ++ [(``Solid.faceFrame, [])]'
  rm -rf "$dt_"
fi
fi  # cadscan

# Processes that a document's code starts with the default streams of IO.Process.spawn, and that outlive the worker.
# moved: the worker as the app runs it, which moves the pipes of its protocol off fd 0 and 1; kept: the hooks' worker
# with the protocol kept there (a test fault), the control that shows what the move is for.
moved() { "$@"; }
kept() { IDEIL_FAULT=worker-keep-stdio IDEIL_WORKER_EXE="$hbin" "$@"; }
# helper_doc PIDFILE [CODE]: a command of a document that starts such a process (it writes its id to PIDFILE and
# sleeps for 120 s), waits for that file, then runs CODE (lines of a `do` block).
helper_doc() {
  printf '\n#eval show IO Unit from do\n'
  printf '  discard <| IO.Process.spawn { cmd := "/bin/sh", args := #["-c", "echo $$ >\\"%s.new\\"; mv \\"%s.new\\" \\"%s\\"; exec /bin/sleep 120"] }\n' "$1" "$1" "$1"
  printf '  for _ in [0:6000] do\n    if ← System.FilePath.pathExists "%s" then break\n    IO.sleep 10\n%s\n' "$1" "${2:-}"
}
# helper_lives PIDFILE: the process of PIDFILE still sleeps.
helper_lives() { [ -s "$1" ] && [ "$(ps -o command= -p "$(cat "$1")" 2>/dev/null)" = "/bin/sleep 120" ]; }
# helper_end PIDFILE: ends the process of PIDFILE, when it still sleeps, and removes the file.
helper_end() { if helper_lives "$1"; then kill "$(cat "$1")"; fi; rm -f "$1"; }
# helper_watch PIDFILE LOG REGEX: waits until the last background job wrote a line that matches REGEX to LOG, or
# ended. Sets `lives` to 1 when the process of PIDFILE still ran then. Ends that process and waits for the job (a
# run can wait at its own end for the streams that the process holds).
helper_watch() {
  local job=$!
  while kill -0 $job 2>/dev/null && ! grep -Eqs -- "$3" "$2"; do sleep 0.1; done
  lives=0; if helper_lives "$1"; then lives=1; fi
  helper_end "$1"; wait $job
}
# expect_lives NAME LOG: the line that helper_watch waited for came before the end of the process that the document's
# code started. The line comes within seconds of that process's start, and the process lives for 120 s, well under
# the elaboration bound (300 s): a busy machine does not fail the check, and an end that only that bound notices does.
expect_lives() {
  if [ "$lives" = 1 ]; then pass=$((pass+1)); else
    fail=$((fail+1)); echo "FAIL $1 (the process of the document's code had ended)"; sed 's/^/    /' "$2" | head -30; fi
}
# streams_script FILE: a script that such a process runs. It writes to its argument what its standard streams are:
# whether stdin is /dev/null, and whether stdout is the stream that stderr is. When both hold, it also reads stdin to
# its end and writes a line to stdout. It neither reads nor writes a stream that is something else.
streams_script() {
  cat >"$1" <<'SH'
exec 3>&1 4>&2
in=other; out=other
[ "$(stat -f '%HT %r' <&0)" = "$(stat -f '%HT %r' </dev/null)" ] && in=null
[ "$(stat -f '%HT %d %i' <&3)" = "$(stat -f '%HT %d %i' <&4)" ] && out=stderr
line="stdin=$in stdout=$out"
if [ "$line" = "stdin=null stdout=stderr" ]; then
  line="$line read=$(wc -c <&0 | tr -d ' ')"
  echo "a line of the document's process" >&3
fi
echo "$line" >"$1.new"; mv "$1.new" "$1"
SH
}
# streams_doc SCRIPT OUT: a command of a document that runs SCRIPT with the default streams and waits for OUT.
streams_doc() {
  printf '\n#eval show IO Unit from do\n'
  printf '  discard <| IO.Process.spawn { cmd := "/bin/sh", args := #["%s", "%s"] }\n' "$1" "$2"
  printf '  for _ in [0:6000] do\n    if ← System.FilePath.pathExists "%s" then break\n    IO.sleep 10\n' "$2"
}

if lane cadlinks; then  # which source text made each face, asked of the CAD worker (LeanTests/CadLinks.lean)
  cl="$(cd "$(mktemp -d /tmp/ideil-cadlinks.XXXXXX)" && pwd -P)"
  mkdir -p "$cl/docs"
  if env -u IDEIL_WORKER_RUNTIME IDEIL_HOME="$cl/home" "$tbin" --cad-links "$cl/docs" >"$out/cadlinks.out" 2>&1; then
    pass=$((pass+1))
  else
    fail=$((fail+1)); echo "FAIL cadlinks: the links from faces to the source"; sed 's/^/    /' "$out/cadlinks.out" | head -40
  fi
  rm -rf "$cl"
fi

if lane cadfeatures; then  # the features of a part, asked of the CAD worker (LeanTests/CadFeatures.lean)
  cf="$(cd "$(mktemp -d /tmp/ideil-cadfeatures.XXXXXX)" && pwd -P)"
  mkdir -p "$cf/docs"
  if env -u IDEIL_WORKER_RUNTIME IDEIL_HOME="$cf/home" "$tbin" --cad-features "$cf/docs" >"$out/cadfeatures.out" 2>&1; then
    pass=$((pass+1))
  else
    fail=$((fail+1)); echo "FAIL cadfeatures: the features of a part"; sed 's/^/    /' "$out/cadfeatures.out" | head -40
  fi
  rm -rf "$cf"
fi

if lane cadedits; then  # changes of the features of a part, asked of the CAD worker (LeanTests/CadEdits.lean)
  ce="$(cd "$(mktemp -d /tmp/ideil-cadedits.XXXXXX)" && pwd -P)"
  mkdir -p "$ce/docs"
  if env -u IDEIL_WORKER_RUNTIME IDEIL_HOME="$ce/home" "$tbin" --cad-edits "$ce/docs" >"$out/cadedits.out" 2>&1; then
    pass=$((pass+1))
  else
    fail=$((fail+1)); echo "FAIL cadedits: the changes of the features of a part"; sed 's/^/    /' "$out/cadedits.out" | head -40
  fi
  rm -rf "$ce"
fi

# ENGINE_LANE=cadgeometry limits this lane to ordinary geometry, edits and workspace trust.
if lane cadworker || lane cadgeometry; then  # the CAD worker and its supervisor (Ideil.Project.CadWorker, Ideil.Engine.CadAnswer)
# The engine program's test build drives a document's CAD session as the GUI does (--cad-session, the steps in
# EngineTestMain.lean), behind the trust decision of the process; the samples of samples/ are files a user
# opens, in a folder of its own outside this repository:
#   PlateWithHoles  the list of solids with the source range of each, the scene decoded (16 edges, the plate's box),
#                   the picture read as a PNG with its frame; the same range and scene for the file with CRLF line
#                   endings; a definition of the file that no #cad names has a scene, and one of a
#                   library is not evaluated; an answer is current until an edit;
#   Erased          three solids that rest on sorry (a case that does not exist, a read far past the end of an array,
#                   a case that does not exist in the body of a partial definition that a macro makes): listed, no
#                   scene and no picture of any, #cad's words instead, the worker runs on;
#   Sponge          a picture that takes seconds: an edit meanwhile ends the worker at once (stale), and a bound
#                   ends it when no answer comes in time (late); the next request starts a new worker and is answered;
#   trust           a folder that trust refuses gets no worker (the record of starts) and no geometry; Stop Trusting
#                   ends a running worker;
#   files           a file whose bytes do not match the answer's hash is refused; a file that never appears is asked
#                   for a bounded number of times, then the request fails with a plain message; a name that is not a
#                   hash (a path, upper case, the wrong length) is refused before anything is opened;
#   start window    a close, or Stop Trusting, while the worker's process starts (a test fault pauses the session
#                   there) ends that worker;
#   ended worker    a document whose code stops its own process (SIGSTOP) holds a text handed over to it: the worker is
#                   ended after the write bound and the request says why, and a close meanwhile ends it at once; the
#                   close also with a process that the document's code starts with the default streams and that
#                   outlives the worker (40 s): the worker keeps the pipes of its protocol from it, so the text's write
#                   fails when the worker ends, and with them kept on fd 0 and 1 (a test fault, the hooks' worker) the
#                   close still returns at once; a worker that the document's code ends while it is idle is replaced by
#                   the next request. A worker that ends while it works has a block of its own (cadends).
# A time is compared with a limit only where the two sides are far apart, so that a busy machine does not fail the
# check: a close that returns at once (under 20 or 30 s) or waits for a write (60 s, or 40 s for the process above).
# A wait for an event (gone, wait-file, wait-picture) has a bound that costs time only when the event does not come.
cw="$(cd "$(mktemp -d /tmp/ideil-cadworker.XXXXXX)" && pwd -P)"
mkdir -p "$cw/docs" "$cw/trusted"
cp "$root/samples/PlateWithHoles.lean" "$root/samples/Sponge.lean" "$cw/docs/"
sed 's/$/\r/' "$cw/docs/PlateWithHoles.lean" >"$cw/docs/PlateCRLF.lean"
{ cat "$cw/docs/Sponge.lean"; printf '\n#cad sponge 2\n'; } >"$cw/Sponge2.lean"
cp "$root/samples/PlateWithHoles.lean" "$cw/trusted/"
# cadrun NAME ARGS...: the session's lines in $out/cadw-NAME.out (the shared-runtime worker, as the app runs it)
cadrun() {
  local n=$1
  shift
  env -u IDEIL_WORKER_RUNTIME IDEIL_HOME="$cw/home" "$hbin" --cad-session "$@" \
    >"$out/cadw-$n.out" 2>"$out/cadw-$n.err"
}
plate="$cw/docs/PlateWithHoles.lean"
cadrun plate "$plate" list scene:0 scene:0:100000000 picture:0:1,-2,1:64 current edit:"$plate" current scene:@plate scene:@LeanKernel.Solid.unions starts
expect_line "cadworker: the list names the plate's solid at its range in the document" \
  "^solid 0 .*\._cad_1 28:6-28:11 result=false$" "$out/cadw-plate.out"
expect_line "cadworker: the plate's scene decodes with its 16 edges, eight meshed faces and a bound" \
  "^scene v=0 edges=16 faces=8 box=0\.000000,0\.000000,0\.000000\.\.4\.000000,2\.000000,0\.500000 edgeLabels=approximate:16,exact:0 faceLabels=approximate:8,exact:0 triangles=[1-9][0-9]* meshed=true deviation=0\.00[1-4][0-9]* " "$out/cadw-plate.out"
expect_line "cadworker: a requested mesh that exceeds the budget is refused" \
  "^error: the requested deviation would exceed the scene budget" "$out/cadw-plate.out"
cp "$root/samples/TracedCurve.lean" "$cw/docs/"
cadrun slant "$cw/docs/TracedCurve.lean" list scene:2
expect_line "cadworker: a traced cut has triangles on every face and states no bound" \
  "^scene .*meshed=true deviation=0\.000000 .*No bound on this drawing is stated.*traced curve" "$out/cadw-slant.out"
printf 'import CadView\nopen LeanKernel Solid\n#cad halfSpace (vec 1 0 0) 0\n' >"$cw/docs/Endless.lean"
cadrun endless "$cw/docs/Endless.lean" list picture:0:0,0,-1,0,1,0:64
expect_line "cadworker: a picture of an open part is refused" \
  "^error: .*not shown to have an end" "$out/cadw-endless.out"
cadrun traced "$cw/docs/TracedCurve.lean" list scene:1
expect_line "cadworker: a tube cut has triangles on every face and states its bound" \
  "^scene .*edges=2 faces=2 .*triangles=[1-9][0-9]* meshed=true deviation=0\.00[1-9][0-9]* .*Mesh bound derived" "$out/cadw-traced.out"
printf 'import CadView\nopen LeanKernel Solid\n#cad quadric (-1) 0 1 2 3\n' >"$cw/docs/TwoSheets.lean"
cadrun sheets "$cw/docs/TwoSheets.lean" list scene:0
expect_line "cadworker: a two-sheeted quadric is named with its missing triangles and no bound" \
  "^scene .*meshed=false deviation=0\.000000 .*kind quadric has no triangles" "$out/cadw-sheets.out"
# A number written as leancad's data that is no number: the root of -1 beside 2, as a radius.
printf 'import CadView\nopen LeanKernel Solid\n#cad cylinder (vec 0 0 0) (vec 0 0 1) (.ext 2 1 (-1))\n' \
  >"$cw/docs/RootOfNegative.lean"
cadrun number "$cw/docs/RootOfNegative.lean" list scene:0 picture:0:1,-2,1:64
grep -c "^error: the recipe has the number .* because it takes the root of -1" "$out/cadw-number.out" >"$out/cadw-number-refused.out"
expect_line "cadworker: a radius with the root of a negative number has no scene and no picture" "^2$" "$out/cadw-number-refused.out"
# Two presentations of r² = 3 - z² must give the same poles after exact reduction.
cat >"$cw/docs/Profiles.lean" <<'LEAN'
import CadView
open LeanKernel Solid
def o := vec 0 0 0
def z := vec 0 0 1
def part (s : Surf) := Solid.prim [(s, false)] (some ((Box.point o).grow 2))
#cad part (.quad (vec 0 0 (-100000000)) z (-9999999999999997) 200000000 (-1))
#cad part (.quad o z 3 0 (-1))
#cad part (.husk o (vec 3 0 0) (vec 0 3 0) (vec 0 0 5) true (-9/25))
#cad Solid.prim [(.bead o (vec 2 0 0) (vec 0 1 0) z false, false),
    (.plane z (3/5), false), (.plane (-z) 0, false)] (some ((Box.point o).grow 10))
def shell (n : Int) := ball o (Surd.ofRat (mkRat n 100)) \
  ball o (Surd.ofRat (mkRat (n - 1) 100))
#cad shell 100 ∪ shell 98 ∪ shell 96 ∪ shell 94 ∪ shell 92
LEAN
cadrun profiles "$cw/docs/Profiles.lean" list scene:0 scene:1 scene:2 scene:3 scene:4:5000
expect_line "cadworker: five shells exceed the grid budget before sampling" \
  "^error: the requested deviation would exceed the scene budget" "$out/cadw-profiles.out"
expect_line "cadworker: a rolling radius beyond the tightest bend is refused" \
  "^error: a round along an ellipse whose numbers are not those of a surface of its kind" "$out/cadw-profiles.out"
expect_line "cadworker: the exact inward offset limit has no triangles" \
  "^scene .*meshed=false deviation=0\.000000 .*ellipse offset where normals meet" "$out/cadw-profiles.out"
for i in 1 2; do
  grep '^scene ' "$out/cadw-profiles.out" | sed -n "${i}p" >"$out/cadw-profile-$i.out"
  expect_line "cadworker: a reduced sphere has the model radius" \
    "^scene .*box=.*,-1\.732051\.\..*,1\.732051 .*meshed=true deviation=0\.000522 " "$out/cadw-profile-$i.out"
done
# Scaled heights must preserve the equator, the outer rim and the clipped cubic.
cat >"$cw/docs/Scaled.lean" <<'LEAN'
import CadView
open LeanKernel Solid
def o := vec 0 0 0
def z := vec 0 0 1
def a := Surd.ofRat (mkRat 25 (10^163))
def k := Surd.ofRat (mkRat (-3) (10^308))
def big := Surd.ofRat (mkRat (10^200) 1)
def tiny := Surd.ofRat (mkRat 1 (10^200))
def box := some ((Box.point o).grow 5)
def part (r : Surf) := Solid.prim [(r, false)] box
#cad part (.quad o (vec 0 0 a) 3 0 k)
#cad part (.quad o z 3 0 (k / (a * a)))
#cad part (.spun o (vec 0 0 tiny) ⟨9, 0, 1, -12 * Surd.sqrtRat 3, 0, 9⟩)
#cad part (.spun o (vec 0 0 a) ⟨1, 0, 1, -6, 0, 8⟩)
#cad part (.spun o (vec 0 0 big) ⟨1, 0, big * big, -6, 0, 8⟩)
def cubic (m : Surd) := Solid.prim
  [(.lathe o (vec 0 0 m) (2, 0) (-1, 0) (0, 1 / m) 1, false),
    (.plane z 2, false), (.plane (-z) 2, false)] box
#cad cubic tiny
#cad cubic big
def r := 10000000000000000 * Surd.sqrtRat 2 - 14142135623730949
#cad part (.husk (vec r 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 2) true (1 / 10))
#cad part (.husk o (vec r 0 0) (vec 0 r 0) (vec 0 0 3) true (1 / 10))
#cad part (.spun o (vec 0 0 tiny) ⟨1, 0, 1, 0, 0, -3⟩)
LEAN
cadrun scaled "$cw/docs/Scaled.lean" list scene:0:100 scene:1:100 scene:2:100 scene:3:100 \
  scene:4:100 scene:5:100 scene:6:100 scene:7:100 scene:8:100 scene:9:100
expect_line "cadworker: a conic equal to its reflection is refused" \
  "^error: .*turned conic whose numbers are not those of a surface of its kind" "$out/cadw-scaled.out"
for i in 1 2 3 4 5 6 7 8 9; do
  grep '^scene ' "$out/cadw-scaled.out" | sed -n "${i}p" >"$out/cadw-scale-$i.out"
  case "$i" in
    1|2|3) extent='-1[.]732051,-1[.]732051,.*[.][.]1[.]732051,1[.]732051,' ;;
    4|5) extent='-4[.]000000,-4[.]000000,.*[.][.]4[.]000000,4[.]000000,' ;;
    # (the corners of the triangles, within the stated deviation)
    6|7) extent='.*,-2[.]000000[.][.]1[.]99[0-9]*,.*,2[.]000000 ' ;;
    8) extent='0[.]288017,.*[.][.]2[.]688017,' ;;
    9) extent='-1[.]788017,.*[.][.]1[.]788017,' ;;
  esac
  expect_line "cadworker: the scaled profile has its model dimensions" \
    "^scene .*box=$extent.*meshed=true deviation=0[.][0-9]*[1-9]" "$out/cadw-scale-$i.out"
done
# Two distinct angular ends can round to the same absolute angle. Check the
# emitted box even for a partial scene, which the viewer can still draw.
cat >"$cw/docs/Arcs.lean" <<'LEAN'
import CadView
open LeanKernel Solid
def o := vec 0 0 0
def x := vec 1 0 0
def z := vec 0 0 1
def t := (Surd.sqrtRat 2 - Surd.ofRat (mkRat 141421356237309504 (10^17))) / 5
def v := (1 - t*t) / (1 + t*t)
def cyl := cylinder o z 1
def oval := ellipticCylinder 2 1 0 1
#cad cyl ∩ halfSpace x (-v)
#cad cyl ∩ halfSpace (-x) (-v)
#cad oval ∩ halfSpace x (-2*v)
#cad oval ∩ halfSpace (-x) (-2*v)
#cad cyl ∩ halfSpace (-x) v
#cad oval ∩ halfSpace (-x) (2*v)
#cad cyl ∩ halfSpace x (-999999/1000001)
#cad cyl
LEAN
cadrun arcs "$cw/docs/Arcs.lean" list scene:0 scene:1:100 scene:2:100 scene:3:100 \
  scene:4:100 scene:5:100 scene:6:100 scene:7:100
for i in 1 2 3 4 5 6 7 8; do
  grep '^scene ' "$out/cadw-arcs.out" | sed -n "${i}p" >"$out/cadw-arc-$i.out"
done
for i in 1 2 3 4; do
  case "$i" in 1) radius=-1;; 2) radius=1;; 3) radius=-2;; 4) radius=2;; esac
  end="${radius}[.]000000,-?0[.]000000"
  expect_line "cadworker: a narrow slice has local edges and no cylindrical wall" \
    "^scene .*edges=6 faces=4 box=$end,0[.]000000[.][.]$end,1[.]000000 .*triangles=0 meshed=false deviation=0[.]000000 .*cylinder has no triangles" "$out/cadw-arc-$i.out"
done
for i in 5 6; do
  radius=$((i - 4))
  expect_line "cadworker: the opposite cut keeps the long arc and its wall" \
    "^scene .*box=-$radius[.]000000,-1[.]000000,.*[.][.]$radius[.]000000,1[.]000000,.*triangles=[1-9]" "$out/cadw-arc-$i.out"
done
expect_line "cadworker: a resolved slice keeps the small curved face" \
  "^scene .*box=-1[.]000000,-0[.]002000,.*[.][.]-0[.]999998,0[.]002000,.*meshed=true" "$out/cadw-arc-7.out"
expect_line "cadworker: a full cylinder has two closed edges and a mesh" \
  "^scene .*edges=2 faces=3 box=-1[.]000000,-1[.]000000,.*[.][.]1[.]000000,1[.]000000,.*meshed=true" "$out/cadw-arc-8.out"
expect_line "cadworker: the plate's picture reads as a PNG of 64 by 64 pixels, with its frame" \
  "^picture v=0 png=64x64 frame=13 current=true marks=[1-9][0-9]* hidden=[1-9][0-9]*$" "$out/cadw-plate.out"
cadrun axes "$plate" list scene:0 picture:0:0,0,-1:48 scene:0 picture:0:0,1,0,1,0,0:56 \
  picture:0:0,0,1,0,0,1:32 picture:0:1,0:32
for side in 48 56; do
  expect_line "cadworker: a top or rolled picture has a camera frame and edge marks" \
    "^picture v=0 png=${side}x${side} frame=13 current=true marks=[1-9][0-9]* hidden=[1-9][0-9]*$" "$out/cadw-axes.out"
done
expect_line "cadworker: parallel camera axes are refused" \
  "^error: invalid picture size or camera axes" "$out/cadw-axes.out"
expect_line "cadworker: a short camera is refused" \
  "^error: a picture needs a direction and an up vector" "$out/cadw-axes.out"
expect_line "cadworker: an answer is current while the document is at its version" "^current=true$" "$out/cadw-plate.out"
expect_line "cadworker: an answer is not current after an edit" "^current=false$" "$out/cadw-plate.out"
expect_line "cadworker: a constant that is not of the file is not evaluated" \
  "^error: .*LeanKernel\.Solid\.unions.*not a definition of this file" "$out/cadw-plate.out"
expect_line "cadworker: a definition of the file that no #cad names has a scene" \
  "^scene v=1 edges=16 faces=8 " "$out/cadw-plate.out"
expect_line "cadworker: the worker started once, on the first request" "^starts=1 " "$out/cadw-plate.out"
cadrun crlf "$cw/docs/PlateCRLF.lean" list scene:0
expect_line "cadworker: a document with CRLF line endings has the same range (offsets of Lean's LF text)" \
  "^solid 0 .*\._cad_1 28:6-28:11 result=false$" "$out/cadw-crlf.out"
expect_line "cadworker: a document with CRLF line endings has the same scene" "^scene v=0 edges=16 faces=8 " "$out/cadw-crlf.out"
if lane cadworker; then
# erased proofs: a solid from a case that does not exist (pick 5 sorry), one read far past the end of an
# array (sizes[1000000]'sorry) and one from a case that does not exist in the body of a partial definition
# whose name has macro scopes, which #cad refuses to evaluate: the worker lists them, draws no scene and no
# picture of any, says why in #cad's words, and runs on
{ printf 'import CadView\n\nopen LeanKernel Solid\n\n'
  printf 'def pick (n : Nat) (h : n < 2) : Rat :=\n  match n, h with\n  | 0, _ => 1 / 3\n  | 1, _ => 1 / 2\n\n'
  printf 'def pickedSize : Rat := pick 5 sorry\n\n#cad block (vec 0 0 0) (vec (Surd.ofRat pickedSize) 1 1)\n\n'
  printf "def sizes : Array Rat := #[1 / 3]\n\ndef farSize : Rat := sizes[1000000]'sorry\n\n"
  printf '#cad block (vec 0 0 0) (vec (Surd.ofRat farSize) 1 1)\n\n'
  printf 'macro "partial_pick " n:ident : command => `(\n'
  printf '  partial def helper (k : Nat) : Rat := if k ≥ 3 then pick 5 sorry else helper (k + 1)\n'
  printf '  def $n : Rat := helper 0)\n\npartial_pick pickedByMacro\n\n'
  printf '#cad block (vec 0 0 0) (vec (Surd.ofRat pickedByMacro) 1 1)\n'; } >"$cw/docs/Erased.lean"
cadrun erased "$cw/docs/Erased.lean" list scene:0 picture:0:1,-2,1:64 scene:1 picture:1:1,-2,1:64 \
  scene:2 picture:2:1,-2,1:64 list starts
expect_line "cadworker: the solids that rest on sorry are listed" "^solids v=0 n=3$" "$out/cadw-erased.out"
n=$(grep -c "^error: #cad does not evaluate this solid: pickedSize rests on sorry\. Compiled code relies on proofs without checking them" "$out/cadw-erased.out")
if [ "$n" = 2 ]; then pass=$((pass+1)); else fail=$((fail+1)); echo "FAIL cadworker: a solid from a case that does not exist gets no scene and no picture, with #cad's words ($n of 2)"; sed 's/^/    /' "$out/cadw-erased.out"; fi
n=$(grep -c "^error: #cad does not evaluate this solid: farSize rests on sorry\. " "$out/cadw-erased.out")
if [ "$n" = 2 ]; then pass=$((pass+1)); else fail=$((fail+1)); echo "FAIL cadworker: a solid read past the end of an array gets no scene and no picture, with #cad's words ($n of 2)"; sed 's/^/    /' "$out/cadw-erased.out"; fi
n=$(grep -c "^error: #cad does not evaluate this solid: pickedByMacro uses the body of helper, which rests on sorry\. " "$out/cadw-erased.out")
if [ "$n" = 2 ]; then pass=$((pass+1)); else fail=$((fail+1)); echo "FAIL cadworker: a solid from the body of a partial definition that a macro makes gets no scene and no picture, with #cad's words ($n of 2)"; sed 's/^/    /' "$out/cadw-erased.out"; fi
expect_line "cadworker: the worker runs on after the refusals, with one start" "^starts=1 " "$out/cadw-erased.out"
if grep -q '^scene \|^picture ' "$out/cadw-erased.out"; then
  fail=$((fail+1)); echo "FAIL cadworker: no scene or picture of a solid that rests on sorry"; sed 's/^/    /' "$out/cadw-erased.out"
else pass=$((pass+1)); fi
fi
# stale: the picture of the sponge in a ball (seconds), the document edited while it is computed
cadrun stale "$cw/docs/Sponge.lean" list async-picture:2:1,-2,1:512 wait-picture:60000 sleep:500 edit:"$cw/Sponge2.lean" gone:60000 await list starts
expect_line "cadworker: an edit while a picture is computed ends the worker at once" \
  "^ended pid=[1-9][0-9]* gone=true why=the document moved on$" "$out/cadw-stale.out"
expect_line "cadworker: the request whose document moved on fails as stale" "^error: the document changed while this was computed" "$out/cadw-stale.out"
expect_line "cadworker: the next request is answered for the new version" "^solids v=1 n=4$" "$out/cadw-stale.out"
expect_line "cadworker: the next request started a new worker" "^starts=2 " "$out/cadw-stale.out"
if grep -q '^picture v=0' "$out/cadw-stale.out"; then
  fail=$((fail+1)); echo "FAIL cadworker: no picture of the old version is given after the edit"; sed 's/^/    /' "$out/cadw-stale.out"
else pass=$((pass+1)); fi
# late: the same picture with a bound of 2 s
cadrun late --late-ms 2000 "$cw/docs/Sponge.lean" list picture:2:1,-2,1:512 gone:60000 list starts
expect_line "cadworker: no answer within the bound fails as late" "^error: the CAD worker gave no picture within 2000 ms" "$out/cadw-late.out"
expect_line "cadworker: the supervisor ends the late worker" "^ended pid=[1-9][0-9]* gone=true why=no picture within 2000 ms$" "$out/cadw-late.out"
expect_line "cadworker: after a late answer the next request is answered by a new worker" "^starts=2 " "$out/cadw-late.out"
# trust: an empty trust store refuses the folder; a store with the folder trusts it until Stop Trusting
: >"$cw/none.trust"; (cd "$cw/trusted" && pwd -P) >"$cw/folder.trust"
IDEIL_TRUST="$cw/none.trust" IDEIL_SPAWN_LOG="$cw/restricted.starts" cadrun restricted "$cw/trusted/PlateWithHoles.lean" list scene:@x pid starts
expect_line "cadworker: a restricted folder gets no list of solids" "^error: Restricted mode" "$out/cadw-restricted.out"
expect_line "cadworker: a restricted folder gets no scene" "^error: Restricted mode" "$out/cadw-restricted.out"
expect_line "cadworker: a restricted folder has no worker" "^worker none$" "$out/cadw-restricted.out"
if grep -qs 'ideil-engine' "$cw/restricted.starts"; then
  fail=$((fail+1)); echo "FAIL cadworker: a restricted folder starts no process"; sed 's/^/    /' "$cw/restricted.starts"
else pass=$((pass+1)); fi
IDEIL_TRUST="$cw/folder.trust" IDEIL_SPAWN_LOG="$cw/revoke.starts" cadrun revoke "$cw/trusted/PlateWithHoles.lean" list pid revoke:"$cw/trusted" gone:60000 list pid
expect_line "cadworker: a trusted folder gets its solids" "^solids v=0 n=1$" "$out/cadw-revoke.out"
expect_line "cadworker: Stop Trusting closes the session" "^revoked=true closed=1$" "$out/cadw-revoke.out"
expect_line "cadworker: Stop Trusting ends the running worker" "^ended pid=[1-9][0-9]* gone=true why=workspace trust refuses the folder" "$out/cadw-revoke.out"
expect_line "cadworker: after Stop Trusting no worker runs" "^worker none$" "$out/cadw-revoke.out"
n=$(grep -c 'ideil-engine' "$cw/revoke.starts" 2>/dev/null); n=${n:-0}
if [ "$n" = 1 ]; then pass=$((pass+1)); else fail=$((fail+1)); echo "FAIL cadworker: one worker start before Stop Trusting and none after ($n)"; fi
if lane cadworker; then
# files: the test faults of the reading (Ideil.Project.CadWorker.readFile)
IDEIL_FAULT=cad-file-alter cadrun alter "$plate" list scene:0 picture:0:1,-2,1:64
n=$(grep -c "^error: the CAD worker's file does not match its hash, so it is not shown$" "$out/cadw-alter.out")
if [ "$n" = 2 ]; then pass=$((pass+1)); else fail=$((fail+1)); echo "FAIL cadworker: a scene and a picture whose bytes do not match the hash are refused ($n of 2)"; sed 's/^/    /' "$out/cadw-alter.out"; fi
IDEIL_FAULT=cad-file-vanish cadrun vanish --reasks 3 "$plate" list scene:0
expect_line "cadworker: a file that never appears is asked for 3 more times, then the request fails plainly" \
  "^error: the CAD worker's file did not appear after 4 requests, so no geometry is shown$" "$out/cadw-vanish.out"
h64=0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef
cadrun names "$plate" read:../x read:/etc/passwd read:"$(printf %s "$h64" | tr a-f A-F)" read:"${h64%?}" read:"${h64}0" read:"$h64"
n=$(grep -c "refused: the CAD worker named its file with something other than a hash$" "$out/cadw-names.out")
if [ "$n" = 5 ]; then pass=$((pass+1)); else fail=$((fail+1)); echo "FAIL cadworker: a file name that is not 64 lower-case hex digits is refused ($n of 5)"; sed 's/^/    /' "$out/cadw-names.out"; fi
expect_line "cadworker: a hash with no file is missing" "^read $h64: missing$" "$out/cadw-names.out"
# the start window: the session pauses for 1.5 s after the worker's process started
IDEIL_FAULT=cad-start-pause IDEIL_FAULT_HANG_MS=1500 IDEIL_SPAWN_LOG="$cw/startclose.starts" cadrun startclose "$plate" \
  async-scene:@x sleep:700 close await gone:60000 pid
expect_line "cadworker: a close while the worker starts fails the request" "^error: the CAD view of this document is closed$" "$out/cadw-startclose.out"
expect_line "cadworker: a close while the worker starts ends that worker" \
  "^ended pid=[1-9][0-9]* gone=true why=the CAD view closed while its worker started$" "$out/cadw-startclose.out"
expect_line "cadworker: after a close while the worker starts no worker runs" "^worker none$" "$out/cadw-startclose.out"
(cd "$cw/trusted" && pwd -P) >"$cw/folder2.trust"
IDEIL_FAULT=cad-start-pause IDEIL_FAULT_HANG_MS=1500 IDEIL_TRUST="$cw/folder2.trust" cadrun startrevoke "$cw/trusted/PlateWithHoles.lean" \
  async-scene:@x sleep:700 revoke:"$cw/trusted" await gone:60000 pid
expect_line "cadworker: Stop Trusting while the worker starts closes the session" "^revoked=true closed=1$" "$out/cadw-startrevoke.out"
expect_line "cadworker: Stop Trusting while the worker starts ends that worker" \
  "^ended pid=[1-9][0-9]* gone=true why=the CAD view closed while its worker started$" "$out/cadw-startrevoke.out"
# ended workers: a document whose code marks that it is about to stop its own process, and one whose code ends it
stopdoc() { cat "$plate"; printf '\n#eval show IO Unit from do\n  IO.FS.writeFile "%s" ""\n  discard <| IO.Process.output { cmd := "/bin/kill", args := #["-STOP", toString (← IO.Process.getPID)] }\n' "$cw/stopped.mark"; }
stopdoc >"$cw/docs/Stop.lean"
{ stopdoc; for _ in $(seq 3000); do printf -- '-- a line of a long comment, so that the text is larger than the buffer of a pipe\n'; done; } >"$cw/Big.lean"
rm -f "$cw/stopped.mark"
cadrun stopwrite --write-ms 2000 "$cw/docs/Stop.lean" async-scene:@x wait-file:"$cw/stopped.mark":120000 sleep:300 \
  edit:"$cw/Big.lean" await gone:60000
expect_line "cadworker: a text that a stopped worker does not read returns after the write bound" "^edit v=1 ms=([1-9][0-9]{3}|[1-5][0-9]{4})$" "$out/cadw-stopwrite.out"
expect_line "cadworker: the request says that the worker stopped reading its input" \
  "^(error: the CAD worker stopped: .*|IDEiL: worker )stopped reading its input \(a message waited 2000 ms\)" "$out/cadw-stopwrite.out"
expect_line "cadworker: the worker that stopped reading is gone" "^ended pid=[1-9][0-9]* gone=true why=the CAD worker stopped$" "$out/cadw-stopwrite.out"
rm -f "$cw/stopped.mark"
cadrun stopclose --write-ms 60000 "$cw/docs/Stop.lean" async-scene:@x wait-file:"$cw/stopped.mark":120000 sleep:300 \
  async-edit:"$cw/Big.lean" sleep:500 close gone:60000 await
expect_line "cadworker: a close while a text waits for a stopped worker ends it at once" "^closed ms=([0-9]{1,4}|[12][0-9]{4})$" "$out/cadw-stopclose.out"
expect_line "cadworker: the stopped worker is gone after the close" "^ended pid=[1-9][0-9]* gone=true why=the CAD view closed$" "$out/cadw-stopclose.out"
expect_line "cadworker: the request waiting behind the text fails as closed" "^error: the CAD view of this document is closed$" "$out/cadw-stopclose.out"
# a process that the document's code starts with the default streams, and that lives on for 40 s
gcdoc() { cat "$plate"; printf '\n#eval show IO Unit from do\n  discard <| IO.Process.spawn { cmd := "/bin/sleep", args := #["40"] }\n%s\n' "$1"; }
gcdoc "$(printf '  IO.FS.writeFile "%s" ""\n  discard <| IO.Process.output { cmd := "/bin/kill", args := #["-STOP", toString (← IO.Process.getPID)] }' "$cw/gcstopped.mark")" \
  >"$cw/docs/GcStop.lean"
{ cat "$cw/docs/GcStop.lean"; for _ in $(seq 3000); do printf -- '-- a line of a long comment, so that the text is larger than the buffer of a pipe\n'; done; } >"$cw/GcBig.lean"
# gcrun MODE: the document with the worker of the app (moved) or with its protocol kept on fd 0 and 1 (kept)
gcrun() {
  rm -f "$cw/gcstopped.mark"
  $1 cadrun gcstop-$1 --write-ms 60000 "$cw/docs/GcStop.lean" async-scene:@x \
    wait-file:"$cw/gcstopped.mark":120000 sleep:300 async-edit:"$cw/GcBig.lean" sleep:500 close gone:60000 await
}
gcrun moved
expect_line "cadworker: with a process of the document's code holding its streams, a close while a text waits returns at once" \
  "^closed ms=([0-9]{1,4}|1[0-9]{4})$" "$out/cadw-gcstop-moved.out"
expect_line "cadworker: with a process of the document's code holding its streams, the stopped worker is gone after the close" \
  "^ended pid=[1-9][0-9]* gone=true why=the CAD view closed$" "$out/cadw-gcstop-moved.out"
gcrun kept
expect_line "cadworker: with the protocol kept on fd 0 and 1, a close while a text waits returns at once" \
  "^closed ms=([0-9]{1,4}|1[0-9]{4})$" "$out/cadw-gcstop-kept.out"
expect_line "cadworker: with the protocol kept on fd 0 and 1, the stopped worker is gone after the close" \
  "^ended pid=[1-9][0-9]* gone=true why=the CAD view closed$" "$out/cadw-gcstop-kept.out"
expect_line "cadworker: the process of the document's code does not hold the worker's input, so the text's write fails at the end" \
  "^waited ms=([0-9]{1,4}|1[0-9]{4})$" "$out/cadw-gcstop-moved.out"
cat >"$cw/docs/IdleKill.lean" <<EOF
$(cat "$plate")

#eval show IO Unit from do
  unless ← System.FilePath.pathExists "$cw/idlekill.mark" do
    IO.FS.writeFile "$cw/idlekill.mark" ""
    let pid ← IO.Process.getPID
    discard <| IO.Process.spawn { cmd := "/bin/sh", args := #["-c", s!"sleep 2; kill -9 {pid}"],
      stdin := .null, stdout := .null, stderr := .null }
EOF
cadrun idle "$cw/docs/IdleKill.lean" list scene:0 sleep:4500 list picture:0:0,0,-1:48 starts
expect_line "cadworker: the new worker can mark the old scene of the same document" \
  "^picture v=0 png=48x48 frame=13 current=true marks=[1-9][0-9]* hidden=[1-9][0-9]*$" "$out/cadw-idle.out"
# With the same declaration but a different tessellation the regenerated hash must disagree.
rm -f "$cw/idlekill.mark"
cadrun idlecustom "$cw/docs/IdleKill.lean" list scene:0:100 sleep:4500 list picture:0:0,0,-1:48
expect_line "cadworker: a replacement worker refuses a different tessellation" \
  "^error: the scene for this picture changed$" "$out/cadw-idlecustom.out"
n=$(grep -c '^solids v=0 n=1$' "$out/cadw-idle.out")
if [ "$n" = 2 ]; then pass=$((pass+1)); else fail=$((fail+1)); echo "FAIL cadworker: the request after a worker ended while idle is answered ($n of 2)"; sed 's/^/    /' "$out/cadw-idle.out"; fi
expect_line "cadworker: a worker that ended while idle is replaced by the next request" "^starts=2 " "$out/cadw-idle.out"
fi
rm -rf "$cw"
fi  # cadworker

# Also exercise the shutdown order in the ordinary geometry selection.
if lane cadretire || [ "${ENGINE_LANE:-}" = cadgeometry ]; then
cr="$(mktemp -d /tmp/ideil-cad-retire.XXXXXX)" || exit 1
cr="$(cd "$cr" && pwd -P)" || exit 1
mkdir "$cr/trusted"
plate="$cr/trusted/PlateWithHoles.lean"
cp "$root/samples/PlateWithHoles.lean" "$plate"
{ echo 'import Std'; cat "$plate"; } >"$cr/edited.lean"
# Each run opens a new trust store. Compare the exact process ids with the ones the session
# reports gone. A change of imports replaces the process inside the same supervised engine.
for order in detached pending stale refused; do
  log="$out/cad-retire-$order.out"
  store="$cr/$order.trust"
  echo "$cr/trusted" >"$store"
  before=(); after=(); starts=1; workers=1
  case "$order" in
    detached)
      workers=2
      before=(edit:"$cr/edited.lean" list scene:0 pid withdraw:"$cr/trusted" shutdown pid) ;;
    pending)
      before=(async-picture:0:1,-2,1:512 wait-picture:60000)
      after=(await) ;;
    stale)
      workers=2; starts=2
      before=(async-picture:0:1,-2,1:512 wait-picture:60000 edit:"$cr/edited.lean" await list scene:0 pid) ;;
    refused)
      before=(withdraw:"$cr/trusted" restart pid) ;;
  esac
  if ! env -u IDEIL_WORKER_RUNTIME -u IDEIL_WORKER_RESPAWN_ON_HEADER IDEIL_TRUST="$store" IDEIL_SPAWN_LOG="$cr/$order.starts" \
    IDEIL_HOME="$cr/$order" "$hbin" --cad-session "$plate" list scene:0 current pid "${before[@]}" \
    revoke:"$cr/trusted" gone:60000 current ${after[@]+"${after[@]}"} list scene:0 pid starts >"$log" 2>"$log.err"; then
    echo "FAIL cadretire: $order session"; cat "$log.err"; fail=$((fail+1)); continue
  fi
  expect_line "cadretire: $order begins with current geometry" '^current=true$' "$log"
  expect_line "cadretire: $order closes the session" '^revoked=true closed=1$' "$log"
  expect_line "cadretire: $order invalidates the scene" '^current=false$' "$log"
  expect_line "cadretire: $order session starts" "^starts=$starts " "$log"
  if [ "$workers" = 2 ]; then
    expect_line "cadretire: $order recovers after edit" '^scene v=1 .* current=true ' "$log"
  fi
  case "$order" in
    pending|stale) expect_line "cadretire: $order has a picture in flight" '^pending=true$' "$log" ;;
    detached)
      expect_line "cadretire: withdraw trust before shutdown" '^withdrawn=true$' "$log"
      expect_line "cadretire: engine shutdown precedes session close" '^engine shutdown$' "$log" ;;
    refused)
      expect_line "cadretire: withdraw trust before restart" '^withdrawn=true$' "$log"
      expect_line "cadretire: a refused restart has no process id" '^ended pid=unknown gone=false ' "$log" ;;
  esac
  if [ "$order" = stale ]; then
    expect_line "cadretire: edit refuses the pending picture" '^error: the document changed while' "$log"
  fi
  if [ "$(grep -c 'ideil-engine' "$cr/$order.starts")" = "$workers" ] &&
    awk -v mode="$order" -v count="$workers" '
      /^worker pid=[1-9][0-9]*$/ { pid[++n] = substr($2,5); if (closed) bad=1 }
      /^worker none$/ { if (closed) stopped=1; else detached=1 }
      /^revoked=/ { closed=1 }
      /^picture / || (closed && /^(scene |solids |current=true)/) { bad=1 }
      closed && /^error:/ { refused++ }
      /^ended / {
        ends++
        if (mode!="refused" && ($2!="pid=" pid[mode=="stale" ? ends : n] || $3!="gone=true")) bad=1
      }
      END {
        if (mode=="detached" || mode=="refused") { if (!detached) bad=1 }
        if (n!=count || (n==2 && pid[1]==pid[2]) || ends!=(mode=="stale" ? 2 : 1)) bad=1
        exit (bad || !stopped || refused!=(mode=="pending" ? 3 : 2))
      }' "$log"; then
    pass=$((pass+1))
  else
    echo "FAIL cadretire: $order retirement, no restart or stale answer"
    cat "$log"; fail=$((fail+1))
  fi
done
# A real edit replaces the process either before the signal or during asynchronous cleanup.
# Keep the parent alive until both exit probes have finished. The plate also releases the edit.
for order in overlap cleanup; do
  log="$out/cad-retire-$order.out"
  store="$cr/$order.trust"
  echo "$cr/trusted" >"$store"
  if ! env -u IDEIL_WORKER_RUNTIME -u IDEIL_WORKER_RESPAWN_ON_HEADER IDEIL_TRUST="$store" IDEIL_SPAWN_LOG="$cr/$order.starts" \
    IDEIL_HOME="$cr/$order" "$hbin" --cad-session "$plate" list scene:0 current pid \
    "$order:$cr/edited.lean:$plate" gone:60000 current pid list scene:0 starts >"$log" 2>"$log.err"; then
    echo "FAIL cadretire: $order session"; cat "$log.err"; fail=$((fail+1)); continue
  fi
  expect_line "cadretire: $order starts with a current scene" '^current=true$' "$log"
  expect_line "cadretire: $order invalidates the scene" '^current=false$' "$log"
  expect_line "cadretire: $order detaches the live worker" '^worker none$' "$log"
  expect_line "cadretire: $order has one session start" '^starts=1 ' "$log"
  if [ "$(grep -c 'ideil-engine' "$cr/$order.starts")" = 2 ] &&
    awk -F= '
      /^worker pid=[1-9][0-9]*$/ { old=$2 }
      /^observed-before=.* live-before-(signal|shutdown)=[1-9][0-9]*$/ { replacement=$3 }
      /^ended / { ids[++n]=$2 }
      replacement && /^(scene |solids |picture |current=true|worker pid=)/ { bad=1 }
      /^error: the CAD view of this document is closed$/ { errors++ }
      END {
        if (!old || !replacement || old==replacement || n!=2 || errors!=2) bad=1
        exit (bad || ids[1]!=old " gone" || ids[2]!=replacement " gone")
      }' "$log" &&
    [ "$(grep -cE '^ended pid=[1-9][0-9]* gone=true why=the CAD view closed$' "$log")" = 2 ]; then
    pass=$((pass+1))
  else
    echo "FAIL cadretire: $order close checks both processes and refuses publication"
    cat "$log"; fail=$((fail+1))
  fi
done
# A failed edit must still close the session. Fetch a scene so the instance has a folder to remove.
log="$out/cad-retire-missing.out"
echo "$cr/trusted" >"$cr/missing.trust"
missing="$cr/trusted/Missing.lean"
scenes="$cr/missing/cad-scenes"
if command -v timeout >/dev/null 2>&1; then bound=timeout; else bound=gtimeout; fi
rc=0
env -u IDEIL_WORKER_RUNTIME -u IDEIL_WORKER_RESPAWN_ON_HEADER IDEIL_TRUST="$cr/missing.trust" \
  IDEIL_HOME="$cr/missing" "$bound" 30 "$hbin" --cad-session "$plate" list scene:0 pid \
  "overlap:$missing:$plate" starts >"$log" 2>"$log.err" || rc=$?
expect_line "cadretire: a missing edit follows a successful list" '^solids v=0 n=1$' "$log"
expect_line "cadretire: a missing edit follows a current scene" '^scene v=0 .* current=true ' "$log"
if [ "$rc" = 1 ] && grep -Fq "$missing: no such file or directory" "$log.err" &&
  grep -Eq '^worker pid=[1-9][0-9]*$' "$log" && ! grep -q '^starts=' "$log" &&
  [ -d "$scenes" ] && contents=$(ls -A "$scenes") && [ -z "$contents" ]; then
  pass=$((pass+1))
else
  echo "FAIL cadretire: a missing edit reports the error and clears the session (exit $rc)"
  cat "$log" "$log.err"; fail=$((fail+1))
fi
rm -rf "$cr"
fi

# ENGINE_LANE=cadends limits the lane cadworker to these cases: a CAD worker that ends by itself, and its streams.
if lane cadworker || lane cadends; then
#   overflow   a document whose code overflows the stack: the request fails with that reason, not with a bare code;
#   exit       a document whose code ends the worker while it elaborates: the request fails with why, and long before
#              the elaboration bound (300 s);
#   gcexit     the same while a process of the document's code holds its streams: the request fails with why while that
#              process still runs, also with the pipes kept on fd 0 and 1, where only the exit code tells of the end;
#   inflight   the worker ends while a picture is computed and such a process runs: the end of the output fails the
#              request at once; with the pipes kept, that process holds the output and the request waits for its bound;
#   idle       the worker ends after its answer while such a process runs: a request 300 ms later, before the report of
#              the end (up to 1 s), is answered by a second worker;
#   streams    what such a process has as its streams.
ce="$(cd "$(mktemp -d /tmp/ideil-cadends.XXXXXX)" && pwd -P)"
mkdir "$ce/docs"; rm -f "$out"/cade-*
plate="$ce/docs/PlateWithHoles.lean"
cp "$root/samples/PlateWithHoles.lean" "$plate"
# cadend NAME ARGS...: the lines of a CAD session in $out/cade-NAME.out
cadend() {
  local n=$1
  shift
  env -u IDEIL_WORKER_RUNTIME IDEIL_HOME="$ce/home" "$hbin" --cad-session "$@" \
    >"$out/cade-$n.out" 2>"$out/cade-$n.err"
}
cp "$root/tests/fixtures/faults/deep_recursion.lean" "$ce/docs/Deep.lean"
cadend overflow "$ce/docs/Deep.lean" scene:@x gone:60000
expect_line "cadworker: a worker that overflows the stack fails the request with that reason" \
  "^error: the CAD worker stopped: worker exited \(exit code 134\): Stack overflow detected" "$out/cade-overflow.out"
{ cat "$plate"; printf '\n#eval show IO Unit from IO.Process.exit 3\n'; } >"$ce/docs/Exit.lean"
cadend exit "$ce/docs/Exit.lean" scene:@x gone:60000
expect_line "cadworker: a worker that ends while it elaborates fails the request with why" \
  "^error: the CAD worker stopped: worker exited \(exit code 3\)" "$out/cade-exit.out"
expect_line "cadworker: a worker that ends while it elaborates is noticed at once, not at the elaboration bound" \
  "^took ms=([0-9]{1,5}|1[0-4][0-9]{4})$" "$out/cade-exit.out"
{ cat "$plate"; helper_doc "$ce/helper.pid" '  IO.Process.exit 3'; } >"$ce/docs/GcExit.lean"
moved cadend gcexit-moved "$ce/docs/GcExit.lean" scene:@x gone:60000 &
helper_watch "$ce/helper.pid" "$out/cade-gcexit-moved.out" '^took '
expect_line "cadworker: with a process of the document's code holding its streams, an exit fails the request with why" \
  "^error: the CAD worker stopped: worker exited \(exit code 3\)" "$out/cade-gcexit-moved.out"
expect_lives "cadworker: with a process of the document's code holding its streams, the exit is noticed at once" \
  "$out/cade-gcexit-moved.out"
kept cadend gcexit-kept "$ce/docs/GcExit.lean" scene:@x gone:60000 &
helper_watch "$ce/helper.pid" "$out/cade-gcexit-kept.out" '^took '
expect_line "cadworker: with the protocol kept on fd 0 and 1, an exit fails the request with why" \
  "^error: the CAD worker stopped: worker exited \(exit code 3\)" "$out/cade-gcexit-kept.out"
expect_lives "cadworker: with the protocol kept on fd 0 and 1, the exit is noticed at once by its code" \
  "$out/cade-gcexit-kept.out"
# the worker ends when the lane writes the file `go`, which it does once the picture is in flight
{ cat "$root/samples/Sponge.lean"; helper_doc "$ce/helper.pid" "$(printf '  discard <| IO.asTask (prio := .dedicated) do\n    while !(← System.FilePath.pathExists "%s") do IO.sleep 20\n    (IO.Process.exit 3 : IO Unit)' "$ce/go")"; } >"$ce/docs/InFlight.lean"
# inflight MODE LATE-MS
inflight() {
  rm -f "$ce/go" "$out/cade-inflight-$1.out"
  $1 cadend inflight-$1 --late-ms "$2" "$ce/docs/InFlight.lean" list async-picture:2:1,-2,1:512 \
    wait-picture:60000 await &
  while kill -0 $! 2>/dev/null && ! grep -qs '^pending=' "$out/cade-inflight-$1.out"; do sleep 0.1; done
  : >"$ce/go"
  helper_watch "$ce/helper.pid" "$out/cade-inflight-$1.out" '^(error|picture)'
}
inflight moved 240000
expect_line "cadworker: a picture is in flight when the worker ends" "^pending=true$" "$out/cade-inflight-moved.out"
expect_line "cadworker: with a process of the document's code holding its streams, an exit fails the picture in flight" \
  "^error: the CAD worker ended without an answer: worker exited \(exit code 3\)" "$out/cade-inflight-moved.out"
expect_lives "cadworker: with a process of the document's code holding its streams, the picture in flight fails at once" \
  "$out/cade-inflight-moved.out"
inflight kept 15000
expect_line "cadworker: with the protocol kept on fd 0 and 1, the picture in flight waits for its bound" \
  "^error: the CAD worker gave no picture within 15000 ms" "$out/cade-inflight-kept.out"
expect_lives "cadworker: with the protocol kept on fd 0 and 1, the process of the document's code runs at the picture's bound" \
  "$out/cade-inflight-kept.out"
# the first worker ends when the lane writes `go`; the second one finds `dead` and starts no process
rm -f "$ce/go" "$ce/dead"
{ cat "$plate"; helper_doc "$ce/helper.pid" "$(printf '  discard <| IO.asTask (prio := .dedicated) do\n    while !(← System.FilePath.pathExists "%s") do IO.sleep 20\n    IO.FS.writeFile "%s" ""\n    (IO.Process.exit 3 : IO Unit)' "$ce/go" "$ce/dead")" |
  awk -v guard="  if ← System.FilePath.pathExists \"$ce/dead\" then return" '{ print } /^#eval show IO Unit/ { print guard }'
} >"$ce/docs/Idle.lean"
moved cadend idle "$ce/docs/Idle.lean" list scene:0 "wait-file:$ce/dead:60000" sleep:300 scene:0 starts &
while kill -0 $! 2>/dev/null && ! grep -qs '^scene ' "$out/cade-idle.out"; do sleep 0.1; done
: >"$ce/go"
helper_watch "$ce/helper.pid" "$out/cade-idle.out" '^starts='
expect_line "cadworker: with a process of the document's code holding its streams, a worker that ended while idle is replaced" \
  "^starts=2 " "$out/cade-idle.out"
echo "scenes=$(grep -c '^scene v=0 edges=16 faces=8 ' "$out/cade-idle.out")" >>"$out/cade-idle.out"
expect_line "cadworker: with a process of the document's code holding its streams, the request after an idle end is answered" \
  "^scenes=2$" "$out/cade-idle.out"
expect_lives "cadworker: the process of the document's code runs when that request is answered" "$out/cade-idle.out"
streams_script "$ce/streams.sh"
{ cat "$plate"; streams_doc "$ce/streams.sh" "$ce/streams.out"; } >"$ce/docs/Streams.lean"
for mode in moved kept; do
  rm -f "$ce/streams.out"
  $mode cadend streams-$mode "$ce/docs/Streams.lean" list scene:0
  cp "$ce/streams.out" "$out/cade-streams-$mode.txt" 2>/dev/null || : >"$out/cade-streams-$mode.txt"
done
expect_line "cadworker: a process of the document's code reads an empty input and writes to the worker's stderr" \
  "^stdin=null stdout=stderr read=0$" "$out/cade-streams-moved.txt"
expect_line "cadworker: the answer after such a process wrote a line is right" \
  "^scene v=0 edges=16 faces=8 " "$out/cade-streams-moved.out"
expect_line "cadworker: with the protocol kept on fd 0 and 1, such a process has the protocol's streams" \
  "^stdin=other stdout=other$" "$out/cade-streams-kept.txt"
rm -rf "$ce"
fi  # cadends

if lane helpers; then  # the worker of a document whose code starts a process with the default streams
# The process outlives the worker (see helper_doc above). moved: the worker as the app runs it; kept: the control with
# the pipes of the protocol on fd 0 and 1, where the process holds them.
#   exit     the document's code ends the worker: its end is reported with why while that process still runs (kept: the
#            supervisor hears of the end only when that process has ended);
#   streams  such a process reads an empty input and writes to the worker's stderr; after it wrote a line, the
#            document's diagnostics and the next answer (goals) are right.
hw="$(cd "$(mktemp -d /tmp/ideil-helpers.XXXXXX)" && pwd -P)"; rm -f "$out"/helpers-*
mainrun() { # NAME ARGS...: the supervised engine on a document, its output in $out/helpers-NAME.out and .err
  local n=$1
  shift
  env -u IDEIL_WORKER_RUNTIME IDEIL_HOME="$hw/home" "$hbin" --engine supervised "$@" \
    >"$out/helpers-$n.out" 2>"$out/helpers-$n.err"
}
{ printf 'theorem before : 1 = 1 := rfl\n'; helper_doc "$hw/helper.pid" '  IO.Process.exit 3'; } >"$hw/Exit.lean"
moved mainrun exit-moved --timeout 240000 --diags "$hw/Exit.lean" &
helper_watch "$hw/helper.pid" "$out/helpers-exit-moved.err" '^engine '
expect_line "helpers: the end of the worker is reported with why" \
  "^engine error: worker exited \(exit code 3\)" "$out/helpers-exit-moved.err"
expect_lives "helpers: the end of the worker is reported while a process of the document's code runs" \
  "$out/helpers-exit-moved.err"
kept mainrun exit-kept --timeout 240000 --diags "$hw/Exit.lean" &
# (the 15 s start when the worker is up and its document's code runs)
while kill -0 $! 2>/dev/null && ! [ -s "$hw/helper.pid" ]; do sleep 0.1; done
sleep 15
{ echo "lives=$(helper_lives "$hw/helper.pid" && echo 1) reports=$(grep -c '^engine ' "$out/helpers-exit-kept.err")"
  cat "$out/helpers-exit-kept.err"; } >"$out/helpers-exit-kept.15s"
expect_line "helpers: with the protocol kept on fd 0 and 1, the end of the worker is not reported while that process runs" \
  "^lives=1 reports=0$" "$out/helpers-exit-kept.15s"
helper_end "$hw/helper.pid"; wait $!
expect_line "helpers: with the protocol kept on fd 0 and 1, the end of the worker is reported after that process ended" \
  "^engine error: worker exited \(exit code 3\)" "$out/helpers-exit-kept.err"
streams_script "$hw/streams.sh"
{ printf 'theorem two (h : 1 = 1) : 1 = 1 := by\n  exact h\n\nexample : Nat := "x"\n'
  streams_doc "$hw/streams.sh" "$hw/streams.txt"; } >"$hw/Streams.lean"
for mode in moved kept; do
  rm -f "$hw/streams.txt"
  $mode mainrun streams-$mode --timeout 240000 --diags "$hw/Streams.lean"
  cp "$hw/streams.txt" "$out/helpers-streams-$mode.txt" 2>/dev/null || : >"$out/helpers-streams-$mode.txt"
done
rm -f "$hw/streams.txt"
moved mainrun streams-goals --timeout 240000 --goals 2:3 "$hw/Streams.lean"
expect_line "helpers: a process of the document's code reads an empty input and writes to the worker's stderr" \
  "^stdin=null stdout=stderr read=0$" "$out/helpers-streams-moved.txt"
expect_line "helpers: the document's diagnostics are right after such a process wrote a line" \
  "^4:18-4:21 error: " "$out/helpers-streams-moved.out"
expect_line "helpers: the next answer is right after such a process wrote a line" "h : 1 = 1" "$out/helpers-streams-goals.out"
expect_line "helpers: with the protocol kept on fd 0 and 1, such a process has the protocol's streams" \
  "^stdin=other stdout=other$" "$out/helpers-streams-kept.txt"
rm -rf "$hw"
fi  # helpers

if lane runtime; then  # the runtime check against stand-in toolchain folders
# A stand-in toolchain is a folder of links to the suite's toolchain (which is only read), with one runtime
# library left out (`missing`) or another library in its place (`swapped`). With LEAN_SYSROOT at it, the
# supervised engine falls back to the built-in engine, says so once (`engine note:`: the toolchain, what is
# wrong, what is lost) and reports the same diagnostics; `--runtime-check` names the problem and exits 1.
real="$IDEIL_SUITE_TOOLCHAIN_DIR"
st="$(cd "$(mktemp -d /tmp/ideil-engine-rt.XXXXXX)" && pwd -P)"
# standin DIR MODE: the stand-in toolchain at DIR (MODE missing or swapped).
standin() {
  mkdir -p "$1/lib/lean"
  for e in "$real"/*; do [ "$(basename "$e")" = lib ] || ln -s "$e" "$1/"; done
  for e in "$real"/lib/*; do [ "$(basename "$e")" = lean ] || ln -s "$e" "$1/lib/"; done
  for e in "$real"/lib/lean/*; do ln -s "$e" "$1/lib/lean/"; done
  case "$2" in
    missing) rm "$1/lib/lean/libleanshared_2.dylib" ;;
    swapped) rm "$1/lib/lean/libLake_shared.dylib"; ln -s "$real/lib/lean/libInit_shared.dylib" "$1/lib/lean/libLake_shared.dylib" ;;
  esac
}
mkdir -p "$st/loose"; cp "$root/tests/fixtures/type_error.lean" "$st/loose/"
env -u IDEIL_WORKER_RUNTIME "$bin" --engine supervised --timeout 60000 --diags "$st/loose/type_error.lean" >"$out/rt-default.diags" 2>"$out/rt-default.err"
"$bin" --runtime-check >"$out/rt-check.out" 2>&1; rc=$?
if [ $rc -eq 0 ] && head -1 "$out/rt-check.out" | grep -q '^verdict=ok hashed=true' \
    && sed -n 2p "$out/rt-check.out" | grep -q '^verdict=ok hashed=false' && ! grep -q 'engine note' "$out/rt-default.err"; then
  pass=$((pass+1)); else fail=$((fail+1)); echo "FAIL runtime: the installed toolchain passes, once"; sed 's/^/    /' "$out/rt-check.out" "$out/rt-default.err"; fi
for mode in missing swapped; do
  standin "$st/$mode" "$mode"
  case "$mode" in
    missing) want="the runtime library libleanshared_2.dylib is missing" ;;
    swapped) want="the runtime library libLake_shared.dylib is not the one IDEiL was built with" ;;
  esac
  env -u IDEIL_WORKER_RUNTIME LEAN_SYSROOT="$st/$mode" "$bin" --engine supervised --timeout 60000 --diags "$st/loose/type_error.lean" \
    >"$out/rt-$mode.diags" 2>"$out/rt-$mode.err"
  if grep -qF "engine note: leanprover/lean4:v4.36.0 ($st/$mode/lib/lean): $want" "$out/rt-$mode.err" \
      && grep -qF "using IDEiL's built-in engine: Lake's plugins are not loaded" "$out/rt-$mode.err" \
      && [ -s "$out/rt-$mode.diags" ] && cmp -s "$out/rt-default.diags" "$out/rt-$mode.diags"; then
    pass=$((pass+1)); else
    fail=$((fail+1)); echo "FAIL runtime $mode: the built-in engine, the message, the same diagnostics"
    sed 's/^/    /' "$out/rt-$mode.err" | head -5; fi
  "$bin" --runtime-check "$st/$mode/lib/lean" >"$out/rt-check-$mode.out" 2>&1; rc=$?
  if [ $rc -eq 1 ] && grep -qF "$want" "$out/rt-check-$mode.out"; then pass=$((pass+1)); else
    fail=$((fail+1)); echo "FAIL runtime --runtime-check $mode (exit $rc)"; sed 's/^/    /' "$out/rt-check-$mode.out"; fi
done
rm -rf "$st"
fi  # runtime

# Lake runs only under the project's own toolchain, whichever engine starts it, and nothing inherited from
# IDEiL's environment changes which toolchain a project's server, worker or Lake is (LeanTests/ProjectToolchain.lean
# has the unit checks). 1: a lean-toolchain naming a toolchain that is not installed (v4.99.0; nothing is ever
# fetched): every engine leaves .lake as it was (a built copy and a fresh one), the external engine reports the
# import error and what to do. 2: LEAN_SYSROOT, LAKE and LEAN_WORKER_PATH pointing at IDEiL's toolchain: the 4.34.1
# project still gets its own worker (its type error, not a header error) and its own Lake (the .olean it writes is
# 4.34.1's). 3: IDEiL's own toolchain (a project, one with a dependency not downloaded, a loose file): its `lean` by
# full path, never a `lean` or `lake` first on PATH. 4: the shared-runtime worker starts without the inherited
# DYLD_LIBRARY_PATH (a decoy runtime library there), and the launcher refuses to run with one set.
# snapshot <dir>: every file under <dir>/.lake with its size and modification time, sorted (nothing without .lake).
snapshot() { if [ -d "$1/.lake" ]; then find "$1/.lake" -type f -exec stat -f '%N %z %m' {} + | sort; fi; }
# olean_version <file>: the Lean version in an .olean's header (`olean <format> <version> <githash>`).
olean_version() { head -c 64 "$1" 2>/dev/null | LC_ALL=C tr -c '[:alnum:].' ' ' | awk '{print $2}'; }
if lane lakerule; then
  lr="$(cd "$(mktemp -d /tmp/ideil-lakerule.XXXXXX)" && pwd -P)"
  old="$(ideil_toolchain_dir v4.34.1)" || old=""
  uses='import Oldtc.Outline\nopen Oldtc\nexample : Nat := "x"\n'
  for c in built fresh; do
    cp -R "$root/tests/fixtures/oldtc" "$lr/$c"; printf "$uses" >"$lr/$c/Oldtc/Uses.lean"
    if [ "$c" = built ] && [ -n "$old" ]; then (cd "$lr/$c" && "$old/bin/lake" build >"$lr/$c.build.log" 2>&1) || true; fi
    printf 'leanprover/lean4:v4.99.0\n' >"$lr/$c/lean-toolchain"
    snapshot "$lr/$c" >"$lr/$c.before"
    for e in external embedded supervised; do
      "$bin" --engine "$e" --timeout 120000 --diags "$lr/$c/Oldtc/Uses.lean" >"$out/lakerule-$c.$e" 2>"$out/lakerule-$c.$e.err"
      cat "$out/lakerule-$c.$e" "$out/lakerule-$c.$e.err" >"$out/lakerule-$c.$e.all"
    done
    snapshot "$lr/$c" >"$lr/$c.after"
    # the built copy has its .lake (when 4.34.1 is installed), the fresh one none
    if cmp -s "$lr/$c.before" "$lr/$c.after" && { [ "$c" = fresh ] || [ -z "$old" ] || [ -s "$lr/$c.before" ]; } \
        && { [ "$c" = built ] || [ ! -e "$lr/$c/.lake" ]; }; then pass=$((pass+1)); else
      fail=$((fail+1)); echo "FAIL lakerule: a toolchain that is not installed ($c copy): nothing under .lake changes"
      diff "$lr/$c.before" "$lr/$c.after" | head -10 | sed 's/^/    /'; ls -R "$lr/$c/.lake" 2>/dev/null | head -10 | sed 's/^/    /'; fi
  done
  expect_line "lakerule: not installed: the import error [external]" "^1:.* error: unknown module prefix 'Oldtc'" "$out/lakerule-fresh.external.all"
  expect_line "lakerule: not installed: what happened and what to do [external]" \
    'toolchain v4\.99\.0 is not installed .*elan toolchain install v4\.99\.0.*IDEiL does not install toolchains.*outside the project' "$out/lakerule-fresh.external.all"
  if [ -n "$old" ]; then
    cp -R "$root/tests/fixtures/oldtc" "$lr/env"; printf "$uses" >"$lr/env/Oldtc/Uses.lean"
    own="$IDEIL_SUITE_TOOLCHAIN_DIR"
    LEAN_SYSROOT="$own" LAKE="$own/bin/lake" LEAN_WORKER_PATH="$own/bin/lean" "$bin" --engine external --timeout 120000 \
      --diags "$lr/env/Oldtc/Uses.lean" >"$out/lakerule-env" 2>"$out/lakerule-env.err"
    expect_line "lakerule: an inherited LEAN_SYSROOT, LAKE, LEAN_WORKER_PATH: the 4.34.1 worker checks the file" \
      '^3:18-3:21 error: Type mismatch' "$out/lakerule-env"
    v="$(olean_version "$lr/env/.lake/build/lib/lean/Oldtc/Outline.olean")"
    if [ "$v" = 4.34.1 ]; then pass=$((pass+1)); else
      fail=$((fail+1)); echo "FAIL lakerule: an inherited environment: the import is built by Lean 4.34.1 (got '$v')"; sed 's/^/    /' "$out/lakerule-env.err" | head -5; fi
  else
    echo "SKIP lakerule environment and built copy (leanprover/lean4:v4.34.1 not installed)"
  fi
  stub="$lr/stub"; mkdir -p "$stub"; : >"$lr/path.log"
  for p in lean lake elan; do printf '#!/bin/sh\necho "%s $*" >>"%s/path.log"\nexit 1\n' "$p" "$lr" >"$stub/$p"; chmod +x "$stub/$p"; done
  for d in own owndep; do
    mkdir -p "$lr/$d/P"; cp "$root/lean-toolchain" "$lr/$d/lean-toolchain"; printf 'def wrong : Nat := "x"\n' >"$lr/$d/P/Basic.lean"
  done
  printf 'name = "p"\n\n[[lean_lib]]\nname = "P"\n' >"$lr/own/lakefile.toml"
  printf 'name = "q"\n\n[[require]]\nname = "ghost"\ngit = "https://example.invalid/ghost"\n\n[[lean_lib]]\nname = "P"\n' >"$lr/owndep/lakefile.toml"
  printf 'def wrong : Nat := "x"\n' >"$lr/loose.lean"
  for f in own/P/Basic.lean owndep/P/Basic.lean loose.lean; do
    n="${f%%/*}"; n="${n%.lean}"
    PATH="$stub:$PATH" "$bin" --engine external --timeout 120000 --diags "$lr/$f" >"$out/lakerule-own.$n" 2>"$out/lakerule-own.$n.err"
    expect_line "lakerule: IDEiL's toolchain ($n): its server checks the file" '^1:20-1:23 error: Type mismatch' "$out/lakerule-own.$n"
  done
  if [ ! -s "$lr/path.log" ]; then pass=$((pass+1)); else
    fail=$((fail+1)); echo "FAIL lakerule: IDEiL's toolchain: a lean, lake or elan on PATH was run"; sed 's/^/    /' "$lr/path.log"; fi
  rt="$root/.lake/build/bin/ideil-engine-rt"; mkdir -p "$lr/decoy"
  cp -c "$IDEIL_SUITE_TOOLCHAIN_DIR/lib/lean/libleanshared.dylib" "$lr/decoy/" 2>/dev/null \
    || ln -s "$IDEIL_SUITE_TOOLCHAIN_DIR/lib/lean/libleanshared.dylib" "$lr/decoy/libleanshared.dylib"
  DYLD_LIBRARY_PATH="$lr/decoy" "$rt" "$IDEIL_SUITE_TOOLCHAIN_DIR/lib/lean" "$lr/none.dylib" --serve >"$out/lakerule-rt" 2>&1; rc=$?
  if [ $rc -eq 70 ] && grep -q 'refusing to run with DYLD_LIBRARY_PATH set' "$out/lakerule-rt"; then pass=$((pass+1)); else
    fail=$((fail+1)); echo "FAIL lakerule: the launcher refuses DYLD_LIBRARY_PATH (exit $rc)"; sed 's/^/    /' "$out/lakerule-rt"; fi
  cp "$root/tests/fixtures/type_error.lean" "$lr/te.lean"
  env -u IDEIL_WORKER_RUNTIME "$bin" --engine supervised --timeout 60000 --diags "$lr/te.lean" >"$out/lakerule-dyld0" 2>"$out/lakerule-dyld0.err"
  env -u IDEIL_WORKER_RUNTIME DYLD_LIBRARY_PATH="$lr/decoy" "$bin" --engine supervised --timeout 60000 --diags "$lr/te.lean" \
    >"$out/lakerule-dyld" 2>"$out/lakerule-dyld.err"
  if [ -s "$out/lakerule-dyld" ] && cmp -s "$out/lakerule-dyld0" "$out/lakerule-dyld" \
      && ! grep -q 'engine note' "$out/lakerule-dyld0.err" "$out/lakerule-dyld.err"; then pass=$((pass+1)); else
    fail=$((fail+1)); echo "FAIL lakerule: DYLD_LIBRARY_PATH in IDEiL's environment: the shared-runtime worker starts without it"
    sed 's/^/    /' "$out/lakerule-dyld.err" | head -5; fi
  rm -rf "$lr"
fi  # lakerule

if lane overflow; then
# a stack overflow in the worker is named as such (not by a backtrace frame)
"$bin" --engine supervised --timeout 60000 --diags "$root/tests/fixtures/faults/deep_recursion.lean" \
  >"$out/overflow.out" 2>"$out/overflow.err"
rc=$?
if [ $rc -eq 2 ] && grep -q "^engine error: worker exited (exit code 134): Stack overflow detected" "$out/overflow.err"; then
  pass=$((pass+1))
else
  fail=$((fail+1)); echo "FAIL worker stack overflow message: exit $rc"; head -3 "$out/overflow.err" | sed 's/^/    /'
fi
fi  # overflow

if lane watchdog; then
# the watchdog (fake RSS growth, runaway #eval deleted)
# shellcheck source=/dev/null
source "$here/watchdog.sh"
fi  # watchdog

# a name that no lane has (a typing error) would else pass with no check run
if [ -n "${ENGINE_LANE:-}" ] && [ -z "$lane_found" ]; then
  fail=$((fail+1)); echo "FAIL lane $ENGINE_LANE: the suite has no lane of this name"
fi
echo "engine tests: $pass passed, $fail failed"
[ $fail -eq 0 ]
