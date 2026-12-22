#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# The supervised engine's watchdog, driven through `ideil-engine --watch`.
#   1. RSS (faked with IDEIL_WORKER_RSS_FAKE, which only the engine program's test build reads: the supervisor
#      here is ideil-engine-hooks, $hbin, its worker the shipped ideil-engine): no respawn below baseline + growth, one respawn on
#      growth (note `worker restarted at N MB (baseline M MB)`), none again inside the gap.
#   2. a runaway `#eval` deleted by an update: the worker is replaced
#      (`worker restarted (previous elaboration did not stop)`); then, a check of its own, its CPU goes idle.
# Sourced by tests/engine/run.sh (needs $bin, $hbin, $fx, $out, pass/fail counters) or run alone.
# Exit status: sourced, it adds to the caller's pass/fail counters; alone, 0 when every check
# passed.
# Shell, not Lean: it runs the built engine as a black box next to ps and kill, timing its worker
# processes.
set -u
if [ -z "${bin:-}" ]; then
  source "$(dirname "${BASH_SOURCE[0]}")/../../scripts/crashpad-off.sh"
  source "$(dirname "${BASH_SOURCE[0]}")/../../scripts/home-isolate.sh"  # HOME is a scratch directory
  here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"; root="$(cd "$here/../.." && pwd)"
  cd "$root" || exit 1
  # shellcheck source=/dev/null
  source scripts/env.sh
  # the suite's toolchain by full path, never elan's proxy (scripts/env.sh)
  [ -n "${IDEIL_SUITE_TOOLCHAIN_DIR:-}" ] || { echo "watchdog: the suite's toolchain is not installed"; exit 1; }
  "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build ideil-engine ideil-engine-hooks ideil-engine-lib ideil-engine-rt >/dev/null 2>&1 || exit 1  # the supervised default too
  bin="$root/.lake/build/bin/ideil-engine"; hbin="$root/.lake/build/bin/ideil-engine-hooks"
  fx="$here/fixtures"; out="$root/.lake/engine-test-out"
  mkdir -p "$out"; pass=0; fail=0; standalone=1
fi
# wd_ok, wd_fail: wd_ok counts a passed check; wd_fail <name> <file> counts a failure and prints
# `FAIL <name>` with the file's lines indented.
wd_ok() { pass=$((pass+1)); }
wd_fail() { fail=$((fail+1)); echo "FAIL $1"; sed 's/^/    /' "$2"; }

# 1. RSS rule
rss="$out/wd.rss"; echo 500 >"$rss"
# emptied here: the redirection of a background command can come after the first look at the file, and
# the lines of an earlier run would then count as this one's
: >"$out/wd.rss.out"; : >"$out/wd.work.out"
IDEIL_WORKER_RSS_FAKE="$rss" IDEIL_WORKER_RSS_POLL_MS=200 IDEIL_WORKER_GRACE_MS=500 \
IDEIL_WORKER_RESPAWN_GAP_MS=30000 IDEIL_WORKER_GROWTH_MB=1000 IDEIL_WORKER_MAX_RSS_MB=100000 \
  "$hbin" --engine supervised --timeout 60000 --watch 9 "$fx/ok.lean" >"$out/wd.rss.out" 2>&1 &
wpid=$!
# wait until the watch loop runs (the first line), then: below the limit, above it, far above
for _ in $(seq 1 120); do [ -s "$out/wd.rss.out" ] && break; sleep 0.25; done
sleep 1.5; echo 1400 >"$rss"   # baseline 500 + growth 1000: no respawn
sleep 2;   echo 1600 >"$rss"   # above: one respawn (the new worker's baseline becomes 1600)
sleep 2.5; echo 9000 >"$rss"   # above the new limit, but inside the 30 s gap: none
wait $wpid
pids=$(sed -n 's/.* pid=\([0-9]*\) .*/\1/p' "$out/wd.rss.out" | sort -u | wc -l | tr -d ' ')
notes=$(grep -c 'note=worker restarted at 1600 MB (baseline 500 MB)' "$out/wd.rss.out")
first=$(sed -n '1s/.* pid=\([0-9]*\) .*/\1/p' "$out/wd.rss.out")
# the pid of the line printed while the fake RSS was 1400 (no kill below the limit)
if [ "$pids" -eq 2 ] && [ "$notes" -eq 1 ] && [ -n "$first" ]; then wd_ok
else wd_fail "watchdog RSS rule: $pids worker pids, $notes notes (want 2, 1)" "$out/wd.rss.out"; fi

# 1b. growth while the worker elaborates (an `exact?` building its cache) is not
#     held against it: the first idle poll after the work re-measures; idle growth still kills
slow="$out/wd-slow.lean"; printf '#eval IO.sleep 2500\ntheorem wd_slow : True := trivial\n' >"$slow"
echo 500 >"$rss"
IDEIL_WORKER_RSS_FAKE="$rss" IDEIL_WORKER_RSS_POLL_MS=200 IDEIL_WORKER_GRACE_MS=500 \
IDEIL_WORKER_RESPAWN_GAP_MS=30000 IDEIL_WORKER_GROWTH_MB=1000 IDEIL_WORKER_MAX_RSS_MB=100000 \
IDEIL_WATCH_THEN_MS=1500 \
  "$hbin" --engine supervised --timeout 60000 --watch 10 "$fx/ok.lean" --then "$slow" >"$out/wd.work.out" 2>&1 &
wpid=$!
for _ in $(seq 1 200); do grep -q 'busy=true' "$out/wd.work.out" 2>/dev/null && break; sleep 0.1; done
echo 1600 >"$rss"   # grown by 1100 (> 1000) while elaborating: no respawn after it
for _ in $(seq 1 200); do tail -1 "$out/wd.work.out" | grep -q 'busy=false' && break; sleep 0.1; done
sleep 1.5
nb=$(sed -n 's/.* pid=\([0-9]*\) .*/\1/p' "$out/wd.work.out" | sort -u | wc -l | tr -d ' ')
echo 2700 >"$rss"   # idle growth over the new reference 1600 + 1000: one respawn
wait $wpid
pids=$(sed -n 's/.* pid=\([0-9]*\) .*/\1/p' "$out/wd.work.out" | sort -u | wc -l | tr -d ' ')
early=$(grep -c 'note=worker restarted at 1600' "$out/wd.work.out")
notes=$(grep -c 'note=worker restarted at 2700 MB (baseline 500 MB)' "$out/wd.work.out")
if [ "$nb" -eq 1 ] && [ "$early" -eq 0 ] && [ "$pids" -eq 2 ] && [ "$notes" -eq 1 ]; then wd_ok
else wd_fail "watchdog work rule: $nb pid(s) after the work (want 1), $early early notes, $pids pids, $notes notes (want 2, 1)" "$out/wd.work.out"; fi

# 2. runaway #eval deleted
loop="$out/wd-loop.lean"; fixed="$out/wd-fixed.lean"
sed 's/^-- #eval loop 0/#eval loop 0/' "$fx/../../fixtures/faults/infinite_loop.lean" >"$loop"
sed 's/^-- #eval loop 0//' "$fx/../../fixtures/faults/infinite_loop.lean" >"$fixed"
# The update waits until the worker elaborates the `#eval` line (IDEIL_WATCH_THEN_LINE: on a loaded
# machine the 2 s idle wait can end before the elaborator reaches it, and then nothing runs away).
evline=$(grep -n '^#eval loop 0' "$loop" | cut -d: -f1)
IDEIL_WORKER_RSS_POLL_MS=1000 IDEIL_WATCH_THEN_LINE="$evline" \
  "$bin" --engine supervised --timeout 2000 --watch 15 "$loop" --then "$fixed" >"$out/wd.loop.out" 2>&1
pids=$(sed -n 's/.* pid=\([0-9]*\) .*/\1/p' "$out/wd.loop.out" | sort -u | wc -l | tr -d ' ')
notes=$(grep -c 'note=worker restarted (previous elaboration did not stop)' "$out/wd.loop.out")
# CPU of the last worker once it is idle (from its first idle line after its last busy one to the
# end, at least 2 s): it replays the fixed file first, which takes longer on a loaded machine
lastpid=$(tail -1 "$out/wd.loop.out" | sed -n 's/.* pid=\([0-9]*\) .*/\1/p')
idle=$(grep " pid=$lastpid " "$out/wd.loop.out" | awk '/busy=true/{n=0; next} {a[++n]=$0} END{for(i=1;i<=n;i++) print a[i]}')
c0=$(echo "$idle" | head -1 | sed -n 's/.* cpu=\([0-9]*\) .*/\1/p')
c1=$(echo "$idle" | tail -1 | sed -n 's/.* cpu=\([0-9]*\) .*/\1/p')
n=$(echo "$idle" | grep -c . )
# two checks: the replacement (a state: two workers, one note) and the idle CPU (a CPU budget over a
# wall-clock window, the only one scripts/timing-bound.txt lists)
if [ "$pids" -eq 2 ] && [ "$notes" -eq 1 ]; then wd_ok
else wd_fail "watchdog stuck rule: $pids pids, $notes notes (want 2, 1)" "$out/wd.loop.out"; fi
if [ -n "$c0" ] && [ -n "$c1" ] && [ "$n" -ge 8 ] && [ $((c1 - c0)) -lt 500 ]; then wd_ok
else wd_fail "watchdog idle CPU: $n idle lines (want 8), cpu ${c0:-?}→${c1:-?} ms (want under 500 ms more)" "$out/wd.loop.out"; fi

if [ -n "${standalone:-}" ]; then
  echo "watchdog tests: $pass passed, $fail failed"; [ $fail -eq 0 ]
fi
