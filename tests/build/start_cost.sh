#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# The cost of starting a test program: `ideil-test`, `ideil-gui-test` and `ideil-engine-test`, each
# started with one small unit selected (IDEIL_TEST_UNITS), and `ideil-fuzz --list` (the targets'
# names, no input run), must each use at most BOUND seconds of CPU time (user and system, the
# program and its children). A module of LeanTests that computes a value when the
# program starts (a constant without parameters whose value is a search or a large table) makes
# every start pay for it, and some units start their own program a hundred times
# (LeanTests/SharedSettingsFolder.lean); such a value is a function of `()` that its check calls.
# The bound is on CPU time, which the load of the machine changes little, and it is many times a
# good start (0.1 to 0.4 s), so it finds a start that computes, not a small drift. The first start
# after a link also pays for reading a program of more than 200 MB in, two seconds of CPU time on a
# loaded machine, so each program is started once without a measurement and then measured: a value
# computed at the start costs the same at every start. Each program is built first (nothing to do
# after a gate's build).
#   bash tests/build/start_cost.sh
# Exit status: 0 when every start is under the bound, 1 otherwise (the times printed), 2 when a
# program cannot be built or its start does not run.
# Shell, not Lean: it measures the whole process from outside, the initialisers of every module
# included, which run before any Lean code of a test can read a clock.
set -u
root="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$root" || exit 2
source scripts/crashpad-off.sh
source scripts/home-isolate.sh
BOUND=1.0
"$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build ideil-test ideil-gui-test ideil-engine-test ideil-fuzz >/dev/null 2>&1 \
  || { echo "start_cost: the test programs do not build"; exit 2; }

# cpu_of PROG UNIT ARGS...: the CPU seconds (user and system) of PROG run with ARGS and with only
# UNIT selected (`-`: no unit selected), printed; fails when the run fails.
cpu_of() {
  local t prog="$1" unit="$2" TIMEFORMAT='%U %S'
  shift 2
  if [ "$unit" = - ]; then t="$( { time "$prog" "$@" >/dev/null 2>&1; } 2>&1; echo "status $?" )"
  else t="$( { time IDEIL_TEST_UNITS="$unit" "$prog" "$@" >/dev/null 2>&1; } 2>&1; echo "status $?" )"; fi
  case "$t" in *"status 0") ;; *) return 1 ;; esac
  printf '%s\n' "$t" | awk 'NR == 1 { printf "%.3f\n", $1 + $2 }'
}

fail=0
while read -r prog unit args; do
  what="$unit"; [ "$unit" = - ] && what="$args"
  # the start that reads the program in, not measured; a start that fails is reported by the next one
  # shellcheck disable=SC2086
  cpu_of "./.lake/build/bin/$prog" "$unit" $args >/dev/null
  # shellcheck disable=SC2086
  cpu="$(cpu_of "./.lake/build/bin/$prog" "$unit" $args)" || { echo "start_cost: $prog did not run $what"; exit 2; }
  if awk -v c="$cpu" -v b="$BOUND" 'BEGIN { exit !(c <= b) }'; then
    echo "start_cost: $prog starts and runs $what in $cpu s of CPU time (bound $BOUND s)"
  else
    echo "start_cost: FAIL $prog needs $cpu s of CPU time to start and run $what (bound $BOUND s): a module computes a value when the program starts"
    fail=1
  fi
done <<'UNITS'
ideil-test coreChecks
ideil-gui-test MacMenuBar.run
ideil-engine-test tagTests
ideil-fuzz - --list
UNITS
[ "$fail" = 0 ] && echo "start_cost: PASS" || { echo "start_cost: FAIL"; exit 1; }
