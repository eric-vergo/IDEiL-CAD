#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# The build lock of a build tree (a checkout whose build folders new worktrees are cloned from).
# One holder at a time either writes the tree's build folders (a build, a gate, a fetch into them)
# or copies them (scripts/cad-worktree.sh, for the length of its clone). So no worktree is cloned
# from half-written build output, and no build starts while a clone is being taken. Whoever builds
# a build tree runs every command that writes its build folders under run, or between take and
# free; nothing else is needed to build in a worktree of one's own.
#
#   bash scripts/build-seat.sh run [--tree DIR] [--wait SECS] --why TEXT -- CMD [ARG...]
#        take the lock, run CMD, and free the lock when CMD has ended, also when it fails. INT,
#        TERM or HUP sent to this script are passed on to CMD as TERM, and the lock is kept until
#        CMD has ended. Exit status: CMD's, or as for take when the lock was not taken.
#   bash scripts/build-seat.sh take [--tree DIR] [--wait SECS] [--pid PID | --hold SECS] --why TEXT
#        take the lock and return. The lock lasts while its holder process lives: PID when given
#        (the caller frees it with free --pid PID before PID ends), else a keeper process (sleep)
#        that this command starts and that ends after SECS (default 21600) or at free.
#   bash scripts/build-seat.sh free [--tree DIR] [--pid PID]
#        free the lock held by PID (with --pid) or by a keeper (without; a live keeper is ended).
#        A free lock is no error. Any other holder's lock is refused (exit 5) and kept.
#   bash scripts/build-seat.sh status [--tree DIR]
#        print the holder (kind, pids, alive or gone, since, folder, reason); exit 0 when free,
#        1 when held by a live holder (or being taken), 4 when held by a holder that is gone
#   bash scripts/build-seat.sh break [--tree DIR]
#        remove a lock whose holder is gone and print its record; refused (exit 5) while the
#        holder lives or the lock is being taken
#   bash scripts/build-seat.sh selftest
#        the cases of the lock on a scratch repository, then PASS or FAIL
#
# DIR is a checkout's top folder (default: the main checkout of the repository that holds this
# script). The lock is the folder build-seat.lock in DIR's git folder (git rev-parse
# --absolute-git-dir), made with mkdir, which is atomic; it is never tracked and never copied with
# the build folders. Its file owner records the kind (run, pid or keeper), the holder's pid with its
# start time (ps -o lstart=, so that a reused pid is not taken for the holder), for run also CMD's
# pid and start time, a token, the taker's current folder, the start (date) and the reason. A
# holder lives while one of its recorded processes runs with its recorded start time.
# Waiting (take, run): a try every 2 s, a line that names the holder every 60 s, at most SECS
# (default 7200) and then exit 75. A lock whose holder is gone (its processes ended without freeing
# it, or a lock folder without an owner file for more than 60 s) is never removed by a waiter: the
# waiter prints its record and stops with exit 4. Only break removes such a lock, run by someone who
# has checked that no build or clone is running on the tree.
# BUILD_SEAT_LOCK overrides the lock's path.
# Exit status: as above; 2 on a usage error (also a DIR that is not a checkout's top folder or a PID
# that does not run).
# Shell, not Lean: it wraps builds and clones of any checkout and must run without a build.
set -u
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
WAIT=7200
HOLD=21600
TREE=""
WHY=""
PID=""
TOKEN=""
START=""
LOCK=""

# die STATUS TEXT: print TEXT on stderr and exit with STATUS.
die() { echo "build-seat: $2" >&2; exit "$1"; }
# started PID: print the start time of a running PID (nothing when it does not run).
started() { [ -n "$1" ] && /bin/ps -o lstart= -p "$1" 2>/dev/null | sed 's/^ *//; s/ *$//'; }
# lives PID START: succeed when PID runs and started at START.
lives() { [ -n "$1" ] && [ -n "$2" ] && [ "$(started "$1")" = "$2" ]; }
# field NAME: print a field of the lock's owner file (nothing when it is absent).
field() { sed -n "s/^$1=//p" "$LOCK/owner" 2>/dev/null | head -1; }

# state: print free, alive, taking (a lock folder without an owner file, at most 60 s old) or gone.
state() {
  local m
  [ -d "$LOCK" ] || { echo free; return; }
  if [ ! -f "$LOCK/owner" ]; then
    m="$(stat -f %m "$LOCK" 2>/dev/null)" || { echo free; return; }
    if [ $(($(date +%s) - m)) -le 60 ]; then echo taking; else echo gone; fi
    return
  fi
  if lives "$(field pid)" "$(field pidstart)" || lives "$(field child)" "$(field childstart)"; then
    echo alive
  elif [ -d "$LOCK" ]; then
    echo gone
  else
    echo free
  fi
}

# settled: like state, but a holder seen as gone is looked at again after a second, so that a lock
# freed while it was read is not reported as left behind.
settled() {
  local s
  s="$(state)"
  [ "$s" = gone ] || { echo "$s"; return; }
  sleep 1
  state
}

# alive_word PID START: print alive or gone for one recorded process.
alive_word() { if lives "$1" "$2"; then echo alive; else echo gone; fi; }

# holder: one line that describes the lock's holder (or free).
holder() {
  local line
  [ -d "$LOCK" ] || { echo free; return; }
  [ -f "$LOCK/owner" ] || { echo "a lock folder without an owner file (being taken, or left by a taker that was killed)"; return; }
  line="$(field kind) lock, pid $(field pid) ($(alive_word "$(field pid)" "$(field pidstart)"))"
  [ -n "$(field child)" ] && line="$line, command pid $(field child) ($(alive_word "$(field child)" "$(field childstart)"))"
  echo "$line, since $(field start), from $(field worktree): $(field why)"
}

# write_owner KIND PID [CHILD]: write the owner file atomically (a new file moved into place).
write_owner() {
  {
    echo "kind=$1"; echo "pid=$2"; echo "pidstart=$(started "$2")"
    if [ -n "${3:-}" ]; then echo "child=$3"; echo "childstart=$(started "$3")"; fi
    echo "token=$TOKEN"; echo "worktree=$PWD"; echo "start=$START"; echo "why=$WHY"
  } >"$LOCK/owner.$$" && mv -f "$LOCK/owner.$$" "$LOCK/owner"
}

# try_take KIND PID: make the lock folder and write the owner file; succeed when the lock is ours.
try_take() {
  mkdir "$LOCK" 2>/dev/null || return 1
  TOKEN="$$-$(date +%s)-$RANDOM"
  START="$(date '+%Y-%m-%d %H:%M:%S %Z')"
  write_owner "$1" "$2"
}

# release: remove the lock when its owner file carries our token.
release() {
  [ -n "$TOKEN" ] && [ "$(field token)" = "$TOKEN" ] || return 0
  rm -f "$LOCK/owner"; rmdir "$LOCK" 2>/dev/null
  TOKEN=""
}

# gone_report: print the record of a lock whose holder is gone and how to remove it.
gone_report() {
  echo "build-seat: $LOCK is held by a holder that is gone: $(holder)" >&2
  echo "build-seat: nothing was removed. When no build or clone runs on $TREE, remove it with" >&2
  echo "build-seat:   bash $here/build-seat.sh break --tree $TREE" >&2
}

# acquire KIND PID: wait for the lock and take it; status 4 when its holder is gone, 75 when the
# wait ran out.
acquire() {
  local t0 next now s
  t0=$(date +%s); next=$t0
  while ! try_take "$1" "$2"; do
    s="$(settled)"
    if [ "$s" = gone ]; then gone_report; return 4; fi
    now=$(date +%s)
    if [ $((now - t0)) -ge "$WAIT" ]; then
      echo "build-seat: gave up after $WAIT s; $LOCK is held: $(holder)" >&2; return 75
    fi
    if [ "$now" -ge "$next" ]; then echo "build-seat: waiting for $LOCK: $(holder)" >&2; next=$((now + 60)); fi
    sleep 2
  done
  echo "build-seat: taken $LOCK ($WHY)" >&2
}

# set_tree: check TREE (default: this repository's main checkout) and set LOCK.
set_tree() {
  local top gd
  if [ -z "$TREE" ]; then
    gd="$(git -C "$here" rev-parse --path-format=absolute --git-common-dir 2>/dev/null)" \
      || die 2 "no repository holds $here"
    TREE="$(dirname "$gd")"
  fi
  [ -d "$TREE" ] || die 2 "no folder $TREE"
  TREE="$(cd "$TREE" && pwd -P)"
  top="$(git -C "$TREE" rev-parse --show-toplevel 2>/dev/null)" || die 2 "$TREE is not a git checkout"
  [ "$(cd "$top" && pwd -P)" = "$TREE" ] || die 2 "$TREE is not the top folder of its checkout ($top)"
  gd="$(git -C "$TREE" rev-parse --absolute-git-dir)" || die 2 "no git folder for $TREE"
  LOCK="${BUILD_SEAT_LOCK:-$gd/build-seat.lock}"
}

# cmd_run CMD...: the run command.
cmd_run() {
  local child rc
  [ "$#" -gt 0 ] || die 2 "run needs a command after --"
  acquire run $$ || exit $?
  trap release EXIT
  "$@" <&0 &
  child=$!
  write_owner run $$ "$child"
  trap 'kill -TERM "$child" 2>/dev/null' INT TERM HUP
  rc=0; wait "$child" || rc=$?
  while kill -0 "$child" 2>/dev/null; do rc=0; wait "$child" || rc=$?; done
  exit "$rc"
}

# cmd_take: the take command.
cmd_take() {
  local keeper
  if [ -n "$PID" ]; then
    [ -n "$(started "$PID")" ] || die 2 "no process $PID runs"
    acquire pid "$PID" || exit $?
    return 0
  fi
  acquire keeper $$ || exit $?
  /bin/sleep "$HOLD" >/dev/null 2>&1 &
  keeper=$!
  write_owner keeper "$keeper"
  echo "build-seat: held by the keeper pid $keeper for at most $HOLD s; free it with: bash $here/build-seat.sh free --tree $TREE" >&2
}

# cmd_free: the free command.
cmd_free() {
  local pid
  [ "$(state)" = free ] && { echo "build-seat: $LOCK is free" >&2; return 0; }
  [ -f "$LOCK/owner" ] || die 5 "refused: $(holder)"
  pid="$(field pid)"
  if [ -n "$PID" ]; then
    [ "$pid" = "$PID" ] || die 5 "refused: the lock is not held by $PID: $(holder)"
  else
    [ "$(field kind)" = keeper ] || die 5 "refused: the lock is not held by a keeper: $(holder)"
    if lives "$pid" "$(field pidstart)"; then kill "$pid" 2>/dev/null; fi
  fi
  rm -f "$LOCK/owner"; rmdir "$LOCK" 2>/dev/null
  echo "build-seat: freed $LOCK" >&2
}

# cmd_status: the status command.
cmd_status() {
  local s
  s="$(settled)"
  echo "$TREE: $(holder)"
  case "$s" in free) return 0 ;; gone) return 4 ;; *) return 1 ;; esac
}

# cmd_break: the break command.
cmd_break() {
  case "$(settled)" in
    free) echo "build-seat: $LOCK is free" >&2; return 0 ;;
    gone) echo "build-seat: removing $LOCK: $(holder)" >&2
          [ -f "$LOCK/owner" ] && sed 's/^/build-seat:   /' "$LOCK/owner" >&2
          rm -f "$LOCK"/owner*; rmdir "$LOCK" || die 1 "could not remove $LOCK" ;;
    *) die 5 "refused: the holder lives: $(holder)" ;;
  esac
}

# selftest: the lock's cases on a scratch repository; print PASS or FAIL.
selftest() {
  local T bad=0 bg rc sp out
  local -a me
  T="$(mktemp -d "${TMPDIR:-/tmp}/build-seat-selftest.XXXXXX")" || return 1
  git init -q "$T/repo" || return 1
  me=(env -u BUILD_SEAT_LOCK bash "$here/build-seat.sh")
  # check WHAT EXPECTED GOT: record a failed case.
  check() { if [ "$2" != "$3" ]; then echo "selftest: $1: expected $2, got $3"; bad=1; fi; }
  # st: the status command's exit status on the scratch tree.
  st() { "${me[@]}" status --tree "$T/repo" >/dev/null 2>&1; echo $?; }
  # held_soon: wait until the lock is held (at most 10 s).
  held_soon() { for _ in $(seq 1 50); do [ "$(st)" = 1 ] && return 0; sleep 0.2; done; return 1; }
  # A second caller waits while the lock is held, gives up with 75, and the lock is free afterwards.
  "${me[@]}" run --tree "$T/repo" --why first -- sleep 8 >/dev/null 2>&1 &
  bg=$!
  held_soon || { echo "selftest: run did not take the lock"; bad=1; }
  out="$("${me[@]}" take --tree "$T/repo" --pid $$ --wait 3 --why second 2>&1)"; rc=$?
  check "a second taker" 75 "$rc"
  case "$out" in *"waiting for"*"run lock"*first*) ;; *) echo "selftest: the waiter did not name the holder: $out"; bad=1 ;; esac
  wait "$bg"; check "run's status" 0 $?
  check "the lock after run" 0 "$(st)"
  # A failing command frees the lock too, and run returns its status.
  "${me[@]}" run --tree "$T/repo" --why fails -- sh -c 'exit 7' >/dev/null 2>&1; check "run of a failing command" 7 $?
  check "the lock after a failing run" 0 "$(st)"
  # A killed holder is detected and reported, never removed by a waiter; break removes it.
  /bin/sleep 60 >/dev/null 2>&1 &
  sp=$!
  "${me[@]}" take --tree "$T/repo" --pid "$sp" --why killed >/dev/null 2>&1; check "take --pid" 0 $?
  check "the lock with a live pid holder" 1 "$(st)"
  kill -9 "$sp"; wait "$sp" 2>/dev/null
  check "the lock after its holder was killed" 4 "$(st)"
  out="$("${me[@]}" take --tree "$T/repo" --pid $$ --wait 30 --why after 2>&1)"; rc=$?
  check "a taker after a killed holder" 4 "$rc"
  case "$out" in *"holder that is gone"*killed*) ;; *) echo "selftest: the report does not name the gone holder: $out"; bad=1 ;; esac
  [ -d "$T/repo/.git/build-seat.lock" ] || { echo "selftest: a waiter removed the lock"; bad=1; }
  "${me[@]}" free --tree "$T/repo" >/dev/null 2>&1; check "free of a pid lock without --pid" 5 $?
  "${me[@]}" break --tree "$T/repo" >/dev/null 2>&1; check "break of a gone holder" 0 $?
  check "the lock after break" 0 "$(st)"
  # A keeper holds the lock until free, which ends it.
  "${me[@]}" take --tree "$T/repo" --hold 60 --why keeper >/dev/null 2>&1; check "take with a keeper" 0 $?
  check "the lock held by a keeper" 1 "$(st)"
  sp="$(sed -n 's/^pid=//p' "$T/repo/.git/build-seat.lock/owner")"
  "${me[@]}" break --tree "$T/repo" >/dev/null 2>&1; check "break of a live holder" 5 $?
  "${me[@]}" free --tree "$T/repo" --pid 1 >/dev/null 2>&1; check "free by another pid" 5 $?
  "${me[@]}" free --tree "$T/repo" >/dev/null 2>&1; check "free of a keeper" 0 $?
  sleep 0.3
  if [ -n "$(started "$sp")" ]; then echo "selftest: free left the keeper $sp running"; bad=1; kill "$sp"; fi
  check "the lock after free" 0 "$(st)"
  # A run whose own shell is killed is held while its command runs, and gone after it.
  "${me[@]}" run --tree "$T/repo" --why orphan -- sleep 4 >/dev/null 2>&1 &
  bg=$!
  held_soon || { echo "selftest: run did not take the lock"; bad=1; }
  sleep 0.5
  sp="$(sed -n 's/^child=//p' "$T/repo/.git/build-seat.lock/owner")"
  kill -9 "$bg"; wait "$bg" 2>/dev/null
  check "the lock while the command of a killed run runs" 1 "$(st)"
  for _ in $(seq 1 40); do [ -n "$(started "$sp")" ] || break; sleep 0.25; done
  check "the lock after that command ended" 4 "$(st)"
  "${me[@]}" break --tree "$T/repo" >/dev/null 2>&1; check "break after the killed run" 0 $?
  # TERM to run reaches the command; the lock is freed when the command has ended.
  "${me[@]}" run --tree "$T/repo" --why term -- sleep 30 >/dev/null 2>&1 &
  bg=$!
  held_soon || { echo "selftest: run did not take the lock"; bad=1; }
  sleep 0.5
  sp="$(sed -n 's/^child=//p' "$T/repo/.git/build-seat.lock/owner")"
  kill -TERM "$bg"; wait "$bg"; rc=$?
  [ "$rc" -ne 0 ] || { echo "selftest: run of a command ended by TERM returned 0"; bad=1; }
  if [ -n "$(started "$sp")" ]; then echo "selftest: TERM did not reach the command $sp"; bad=1; kill "$sp"; fi
  check "the lock after TERM" 0 "$(st)"
  # Usage errors.
  "${me[@]}" take --tree "$T" --why x >/dev/null 2>&1; check "a tree that is not a checkout" 2 $?
  "${me[@]}" take --tree "$T/repo" >/dev/null 2>&1; check "take without --why" 2 $?
  rm -rf "$T"
  if [ "$bad" = 0 ]; then echo "build-seat: selftest PASS"; return 0; fi
  echo "build-seat: selftest FAIL"; return 1
}

cmd="${1:-}"
[ "$#" -gt 0 ] && shift
[ "$cmd" = selftest ] && { selftest; exit $?; }
case "$cmd" in
  run|take|free|status|break) ;;
  *) sed -n '11,29s/^# \{0,1\}//p' "$0" >&2; exit 2 ;;
esac
while [ "$#" -gt 0 ]; do
  case "$1" in
    --tree) TREE="${2:?}"; shift 2 ;;
    --wait) WAIT="${2:?}"; shift 2 ;;
    --hold) HOLD="${2:?}"; shift 2 ;;
    --pid) PID="${2:?}"; shift 2 ;;
    --why) WHY="$(printf '%s' "${2:?}" | tr '\n' ' ')"; shift 2 ;;
    --) shift; break ;;
    *) die 2 "unknown argument $1" ;;
  esac
done
case "$WAIT$HOLD$PID" in *[!0-9]*) die 2 "--wait, --hold and --pid take whole numbers" ;; esac
set_tree
case "$cmd" in
  run|take) [ -n "$WHY" ] || die 2 "$cmd needs --why TEXT" ;;
esac
case "$cmd" in
  run) cmd_run "$@" ;;
  take) cmd_take ;;
  free) cmd_free ;;
  status) cmd_status ;;
  break) cmd_break ;;
esac
