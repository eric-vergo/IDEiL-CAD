#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# scripts/par.py ends each job's process group with the job: a process a job left running in its group (a
# background child of a job that exited; the grandchild of a wrapper that `timeout --foreground` killed, as a
# test binary under scripts/home-leak-check.sh) is gone when par.py returns, and a process outside the job's
# group (started by this script) is untouched. Every process here is a `sleep` started by this script, recorded
# by pid, and killed by pid at the end.
#   bash tests/build/par_groups.sh
# Exit status: 0 when every case holds, 1 otherwise.
# The split engine runner checks the inventory, check counts, deadline and free space on stand-in shards.
# Shell, not Lean: it drives a Python runner with shell jobs and watches their processes.
set -u
root="$(cd "$(dirname "$0")/../.." && pwd)"
d="$(mktemp -d /tmp/ideil-par-groups.XXXXXX)"
mine=()
# cleanup: kill the recorded pids of this run (only those), then remove the scratch folder
cleanup() {
  for f in "$d"/*.pid; do [ -f "$f" ] && kill -9 "$(cat "$f")" 2>/dev/null; done
  for p in ${mine[@]+"${mine[@]}"}; do kill -9 "$p" 2>/dev/null; done
  rm -rf "$d"
}
trap cleanup EXIT
TO="$(command -v timeout || command -v gtimeout || true)"
ok=0
# alive PIDFILE: whether the process whose pid the file holds still runs (a zombie counts as gone)
alive() {
  local p; p="$(cat "$1" 2>/dev/null)"; [ -n "$p" ] || return 1
  local st; st="$(ps -o stat= -p "$p" 2>/dev/null | tr -d ' ')"
  [ -n "$st" ] && [ "${st#Z}" = "$st" ]
}
# report NAME COND...: one result line
report() {
  local name=$1; shift
  if "$@"; then echo "  ok   $name"; else echo "  FAIL $name"; ok=1; fi
}
# a process outside every job's group, which must survive
sleep 300 & mine+=("$!"); echo "$!" >"$d/outside.pid"; disown
{
  printf 'left\tsleep 300 & echo $! >%s/left.pid; exit 0\n' "$d"
  if [ -n "$TO" ]; then
    printf 'orphan\t%s --foreground -k 1 1 bash -c %q\n' "$TO" "sleep 300 & echo \$! >$d/orphan.pid; wait"
  fi
  printf 'plain\ttrue\n'
} >"$d/jobs.tsv"
python3 -I "$root/scripts/par.py" -j 2 --no-slot '*' --logs "$d/logs" --title par-groups "$d/jobs.tsv" \
  >"$d/out" 2>&1
rc=$?
report "par.py reports the timed-out job and the others" \
  test "$(awk -F'\t' '{print $1 "=" $2}' "$d/logs/summary.tsv" | tr '\n' ' ')" = \
  "left=ok $([ -n "$TO" ] && echo 'orphan=FAIL(124) ')plain=ok "
report "par.py exits 1 when a job failed" test "$rc" = "$([ -n "$TO" ] && echo 1 || echo 0)"
report "the job recorded its background child" test -s "$d/left.pid"
alive "$d/left.pid" && { echo "  FAIL the job's background child still runs"; ok=1; } || echo "  ok   the job's background child is gone"
if [ -n "$TO" ]; then
  report "timeout's child recorded its grandchild" test -s "$d/orphan.pid"
  alive "$d/orphan.pid" && { echo "  FAIL the killed wrapper's grandchild still runs"; ok=1; } \
    || echo "  ok   the killed wrapper's grandchild is gone"
else
  echo "  skip timeout / gtimeout not found: the orphan case"
fi
# Each engine unit prints its index and check count. The timing selector runs separately.
cat > "$d/engine" <<'ENGINE'
#!/bin/bash
set -eu
if [ "${1-}" = --list-units ]; then
  if [ "$plant" = truncated ]; then exit 0; fi
  if [ "$plant" = duplicate ]; then printf '0\tplain\tFirst\n1\tplain\tFirst\nunits\t2\n'; exit 0; fi
  printf '0\tplain\tFirst\n1\ttiming\tSecond.timing\nunits\t2\n'
  exit 0
fi
[ -z "${IDEIL_TEST_CLAIMS+x}${IDEIL_TEST_COSTS+x}${IDEIL_TEST_RERUN+x}${IDEIL_TEST_UNITS+x}${IDEIL_TEST_PART+x}" ]
[ "$IDEIL_TEST_UNIT_TIMES" = 1 ]
n=0
case "$IDEIL_TEST_SHARD" in
  1/8)
    if [ "$plant" = empty ]; then printf 'unit\t0\tFirst\t1\t0\nengine-unit: 0 passed, 0 failed\n'; exit 0; fi
    printf 'unit\t0\tFirst\t2\t2\n'; n=2
    case "$plant" in
      twice) printf 'unit\t0\tFirst\t2\t2\n'; n=4 ;;
      mismatch) n=3 ;;
      fail) exit 1 ;;
      warning) echo "ordinary diagnostic" >&2 ;;
      contradiction) echo "FAIL: rejected check" >&2 ;;
      unavailable) echo "NOT COMPARABLE: busy" >&2 ;;
      hung|hangup)
        sleep 30 & echo $! >"$0.$plant.pid"
        if [ "$plant" = hangup ]; then kill -HUP "$PPID"; fi
        wait ;;
    esac ;;
  2/8)
    if [ "$plant" = duplicate ]; then printf 'unit\t1\tFirst\t1\t1\n'; n=1; fi ;;
  timing)
    case "$plant" in
      duplicate|skipped) ;;
      wrong) printf 'unit\t1\tOther\t1\t1\n'; n=1 ;;
      inconclusive) printf 'unit\t1\tSecond.timing\t1\t1\nengine-unit: 0 passed, 0 failed, 1 not comparable\n'; exit 0 ;;
      *) printf 'unit\t1\tSecond.timing\t1\t1\n'; n=1 ;;
    esac ;;
esac
printf 'engine-unit: %d passed, 0 failed\n' "$n"
ENGINE
chmod +x "$d/engine"
for plant in complete warning contradiction unavailable duplicate hangup truncated empty twice mismatch fail hung skipped wrong inconclusive; do
  limit=10; [ "$plant" = hung ] && limit=2
  env plant="$plant" IDEIL_TEST_RESERVE_GIB=0 IDEIL_TEST_CLAIMS="$d" IDEIL_TEST_COSTS=x IDEIL_TEST_RERUN=1 IDEIL_TEST_UNITS=x IDEIL_TEST_PART=x \
    python3 -I "$root/scripts/par.py" --engine "$d/engine" --seconds "$limit" > "$d/$plant" 2>"$d/$plant.err"
  rc=$?
  if [ "$plant" = complete ] || [ "$plant" = warning ]; then
    report "engine split covers ordinary and timing units" test "$rc" = 0
    report "engine split checks both totals" grep -q '^engine-unit: 3 passed, 0 failed$' "$d/$plant"
  else
    report "engine split rejects $plant" test "$rc" = 1
  fi
done
report "a hangup interrupts the engine suite" grep -q "engine suite: interrupted" "$d/hangup.err"
report "ordinary diagnostics reach stderr" grep -qx 'ordinary diagnostic' "$d/warning.err"
report "contradictory diagnostics reach stderr" grep -qx 'FAIL: rejected check' "$d/contradiction.err"
report "inconclusive diagnostics reach stderr" grep -qx 'NOT COMPARABLE: busy' "$d/unavailable.err"
for plant in hung hangup; do
  report "engine $plant reached the stand-in" test -s "$d/engine.$plant.pid"
  alive "$d/engine.$plant.pid" && { echo "  FAIL the engine child still runs after $plant"; ok=1; } \
    || echo "  ok   the engine child is gone after $plant"
done
env plant=complete IDEIL_TEST_RESERVE_GIB=999999999 python3 -I "$root/scripts/par.py" --engine "$d/engine" > "$d/space" 2>&1
report "a depleted reserve fails the suite" test "$?" = 1
report "the engine split enforces the disk reserve" grep -q 'disk reserve' "$d/space"
alive "$d/outside.pid" && echo "  ok   a process outside the jobs' groups is untouched" \
  || { echo "  FAIL a process outside the jobs' groups was killed"; ok=1; }
[ "$ok" = 0 ] && echo "par_groups: PASS" || { echo "par_groups: FAIL"; cat "$d/out"; }
exit "$ok"
