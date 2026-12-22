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
#   bash scripts/build-lock.sh run [--tree DIR] [--wait SECS] [--grace SECS] --why TEXT -- CMD [ARG...]
#        take the lock, run CMD in a process group of its own, and free the lock when no process
#        of that group is left, also when CMD fails. INT, TERM or HUP sent to this script end the
#        whole group: TERM at once, KILL to what is left of it (CMD's own process included) once
#        the grace has passed (SECS, default 30; counted in whole seconds, so up to a second
#        more), or at once on a second INT, TERM or HUP. When CMD ends by itself and leaves
#        processes in its group, they get the grace to end, then TERM, then KILL after another
#        grace. A signal that comes while the lock is being taken stops run before CMD starts.
#        Exit status: CMD's; 128+N after the signal N (130 INT, 143 TERM, 129 HUP); as for take
#        when the lock was not taken. CMD runs in the background of the terminal, so it must not
#        read the terminal (use take and free then). KILL sent to this script, or to the process
#        group of its caller, does not reach CMD: CMD runs on in its own group and the lock stays
#        held while it runs. To stop a run, send TERM or INT to the run process itself.
#   bash scripts/build-lock.sh take [--tree DIR] [--wait SECS] [--pid PID | --hold SECS] --why TEXT
#        take the lock and return. Its token is the one line printed on stdout. The lock lasts
#        while its holder process lives: PID when given (the caller frees it with free --pid PID
#        before PID ends), else a keeper process (sleep) that this command starts and that ends
#        after SECS (default 21600) or at free. A keeper that ends by its time leaves the lock
#        behind (status exits 4, every waiter stops with 4) until break removes it.
#   bash scripts/build-lock.sh free [--tree DIR] --token TOKEN | --pid PID
#        free the lock that take gave: TOKEN is the line take printed (it frees any lock that
#        take gave and ends a live keeper), PID the process given to take with --pid (only for
#        such a lock: the keeper's pid, which status shows to everyone, does not free a keeper's
#        lock). A free lock is no error. Refused (exit 5, the lock kept): no --token and no
#        --pid, another token or pid, --pid for a keeper's lock, and a run's lock (its run frees
#        it). A holder that lost the token of its keeper ends the keeper (a process it started)
#        by its pid; the lock is then left behind, and break removes it after the check.
#   bash scripts/build-lock.sh status [--tree DIR]
#        print the holder (kind, pids, alive or gone, since, folder, reason); exit 0 when free,
#        1 when held by a live holder (or being taken), 4 when held by a holder that is gone
#   bash scripts/build-lock.sh break [--tree DIR]
#        the one way to remove a lock that one did not take: only a lock whose holder is gone,
#        after the check that no build or clone runs on the tree; it prints the lock's record.
#        Refused (exit 5) while the holder lives or the lock is being taken.
#   bash scripts/build-lock.sh selftest
#        the cases of the lock on a scratch repository, then PASS or FAIL
#
# DIR is a checkout's top folder (default: the main checkout of the repository that holds this
# script). The lock is the folder build.lock in DIR's git folder (git rev-parse
# --absolute-git-dir), made with mkdir, which is atomic; it is never tracked and never copied with
# the build folders. Its file record holds the kind (run, pid or keeper), the holder's pid with its
# start time (ps -o lstart=, so that a reused pid is not taken for the holder), for run also CMD's
# pid with its start time and CMD's process group, the token, the taker's current folder, the
# start (date) and the reason. A holder lives while one of its recorded processes runs with its
# recorded start time, or while a process of the recorded group runs.
# Waiting (take, run): a try every 2 s, a line that names the holder every 60 s, at most SECS
# (default 7200) and then exit 75. A lock whose holder is gone (its processes ended without freeing
# it, or a lock folder without a record file for more than 60 s) is never removed by a waiter: the
# waiter prints its record and stops with exit 4. Only break removes such a lock.
# Signals: INT, TERM and HUP that reach run or take while they make the lock folder, write its
# record, or start CMD and record its group are held until that step is done and acted on then
# (the lock is freed again, or CMD's group is ended as above); a waiter stops within 2 s. What
# cannot be closed, and what break is for: KILL, or another signal that this script does not catch
# (QUIT, PIPE), ends it at once. A run killed so keeps
# its record, and the lock counts as held while a process of CMD's group runs, then as left
# behind; killed between making the lock folder and writing its record, run or take leaves a
# folder without a record (being taken for 60 s, then left behind); killed between starting CMD
# and recording it, run leaves a record without CMD's group. A process of CMD that leaves the
# group (a session or a group of its own) is not followed. A group id is the pid of the group's
# first process, so a group that the system makes later with the same id keeps a left-behind run
# lock held while it lives. A shell cannot catch a signal that was ignored when it started: a run
# started in the background of a script without job control ignores INT (send TERM instead).
# BUILD_LOCK_PATH overrides the lock's path. BUILD_LOCK_PAUSE (seconds), for the self-test only,
# pauses between making the lock folder and writing its record.
# Exit status: as above; 2 on a usage error (also a DIR that is not a checkout's top folder or a PID
# that does not run).
# Shell, not Lean: it wraps builds and clones of any checkout and must run without a build.
set -u
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
WAIT=7200
HOLD=21600
GRACE=30
TREE=""
WHY=""
PID=""
GIVEN=""
TOKEN=""
START=""
LOCK=""
MINE=0
PENDING=""
KEEPER=""
TAKEN=0
TERMED=0
KILLED=0
KILL_AT=0
SIGS=0

# die STATUS TEXT: print TEXT on stderr and exit with STATUS.
die() { echo "build-lock: $2" >&2; exit "$1"; }
# started PID: print the start time of a running PID (nothing when it does not run).
started() { [ -n "$1" ] && /bin/ps -o lstart= -p "$1" 2>/dev/null | sed 's/^ *//; s/ *$//'; }
# lives PID START: succeed when PID runs and started at START.
lives() { [ -n "$1" ] && [ -n "$2" ] && [ "$(started "$1")" = "$2" ]; }
# group_lives G: succeed when a process of the process group G runs.
group_lives() { [ -n "$1" ] && kill -0 -- "-$1" 2>/dev/null; }
# field NAME: print a field of the lock's record file (nothing when it is absent).
field() { sed -n "s/^$1=//p" "$LOCK/record" 2>/dev/null | head -1; }
# new_token: print a fresh random token (16 hexadecimal digits).
new_token() { od -An -N8 -tx1 /dev/urandom | tr -d ' \n'; }
# hold_signals: from here on INT, TERM and HUP only set PENDING (to 128 + the first signal's
# number) and count the signals in SIGS; the steps below act on them when they are done.
hold_signals() {
  trap 'PENDING=${PENDING:-130}; SIGS=$((SIGS + 1))' INT
  trap 'PENDING=${PENDING:-143}; SIGS=$((SIGS + 1))' TERM
  trap 'PENDING=${PENDING:-129}; SIGS=$((SIGS + 1))' HUP
}

# state: print free, alive, taking (a lock folder without a record file, at most 60 s old) or gone.
state() {
  local m
  [ -d "$LOCK" ] || { echo free; return; }
  if [ ! -f "$LOCK/record" ]; then
    m="$(stat -f %m "$LOCK" 2>/dev/null)" || { echo free; return; }
    if [ $(($(date +%s) - m)) -le 60 ]; then echo taking; else echo gone; fi
    return
  fi
  if lives "$(field pid)" "$(field pidstart)" || lives "$(field child)" "$(field childstart)" \
      || group_lives "$(field group)"; then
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
  local line g
  [ -d "$LOCK" ] || { echo free; return; }
  [ -f "$LOCK/record" ] || { echo "a lock folder without a record file (being taken, or left by a taker that was killed)"; return; }
  line="$(field kind) lock, pid $(field pid) ($(alive_word "$(field pid)" "$(field pidstart)"))"
  [ -n "$(field child)" ] && line="$line, command pid $(field child) ($(alive_word "$(field child)" "$(field childstart)"))"
  g="$(field group)"
  if [ -n "$g" ]; then
    if group_lives "$g"; then line="$line, its group $g (alive)"; else line="$line, its group $g (gone)"; fi
  fi
  echo "$line, since $(field start), from $(field worktree): $(field why)"
}

# write_record KIND PID [CHILD GROUP]: write the record file atomically (a new file moved into place).
write_record() {
  {
    echo "kind=$1"; echo "pid=$2"; echo "pidstart=$(started "$2")"
    if [ -n "${3:-}" ]; then echo "child=$3"; echo "childstart=$(started "$3")"; echo "group=$4"; fi
    echo "token=$TOKEN"; echo "worktree=$PWD"; echo "start=$START"; echo "why=$WHY"
  } >"$LOCK/record.$$" && mv -f "$LOCK/record.$$" "$LOCK/record"
}

# try_take KIND PID: make the lock folder and write the record file; succeed when the lock is ours.
try_take() {
  mkdir "$LOCK" 2>/dev/null || return 1
  [ -z "${BUILD_LOCK_PAUSE:-}" ] || sleep "$BUILD_LOCK_PAUSE"
  MINE=1
  START="$(date '+%Y-%m-%d %H:%M:%S %Z')"
  write_record "$1" "$2"
}

# release: remove the lock when this process made it (its record carries our token, or it has no
# record yet), at the end of this script. From here on INT, TERM and HUP are ignored: a terminal
# sends them to `rm` and `rmdir` as well, which would end and leave the lock behind.
release() {
  [ "$MINE" = 1 ] || return 0
  trap '' INT TERM HUP
  if [ ! -f "$LOCK/record" ] || [ "$(field token)" = "$TOKEN" ]; then
    rm -f "$LOCK/record" "$LOCK/record.$$"; rmdir "$LOCK" 2>/dev/null
  fi
  MINE=0
}

# gone_report: print the record of a lock whose holder is gone and how to remove it.
gone_report() {
  echo "build-lock: $LOCK is held by a holder that is gone: $(holder)" >&2
  echo "build-lock: nothing was removed. When no build or clone runs on $TREE, remove it with" >&2
  echo "build-lock:   bash $here/build-lock.sh break --tree $TREE" >&2
}

# acquire KIND PID: wait for the lock and take it; status 4 when its holder is gone, 75 when the
# wait ran out. A held signal (PENDING) ends the wait: exit with its status.
acquire() {
  local t0 next now s
  TOKEN="$(new_token)"
  [ -n "$TOKEN" ] || die 1 "no token could be made"
  t0=$(date +%s); next=$t0
  while ! try_take "$1" "$2"; do
    [ -z "$PENDING" ] || exit "$PENDING"
    s="$(settled)"
    if [ "$s" = gone ]; then gone_report; return 4; fi
    now=$(date +%s)
    if [ $((now - t0)) -ge "$WAIT" ]; then
      echo "build-lock: gave up after $WAIT s; $LOCK is held: $(holder)" >&2; return 75
    fi
    if [ "$now" -ge "$next" ]; then echo "build-lock: waiting for $LOCK: $(holder)" >&2; next=$((now + 60)); fi
    sleep 2
  done
  echo "build-lock: taken $LOCK ($WHY)" >&2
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
  LOCK="${BUILD_LOCK_PATH:-$gd/build.lock}"
}

# leader_runs PID: succeed when PID runs and has not ended (a process that ended and that this
# script has not reaped yet is a zombie, and counts as ended).
leader_runs() { case "$(/bin/ps -o stat= -p "$1" 2>/dev/null)" in ''|Z*) return 1 ;; esac; }

# term_group G: send TERM to the process group G, once, and set KILL_AT (in SECONDS) to the end of
# the grace, after which what is left of the group gets KILL.
term_group() {
  [ "$TERMED" = 0 ] || return 0
  echo "build-lock: ending the process group $1 of the command (TERM; KILL after $GRACE s, or at a second signal)" >&2
  kill -TERM -- "-$1" 2>/dev/null
  TERMED=1; KILL_AT=$((SECONDS + GRACE + 1))
}

# kill_group G: send KILL to the process group G, once.
kill_group() {
  [ "$KILLED" = 0 ] || return 0
  echo "build-lock: sending KILL to what is left of the process group $1 of the command" >&2
  kill -KILL -- "-$1" 2>/dev/null
  KILLED=1
}

# kill_due: succeed when what is left of the command's group is due for KILL: the grace after TERM
# has passed, or a second signal came.
kill_due() { [ "$TERMED" = 1 ] && { [ "$SECONDS" -ge "$KILL_AT" ] || [ "$SIGS" -ge 2 ]; }; }

# wait_group G END: wait until the process group G has ended, at most until SECONDS is END;
# status 0 when it ended, 1 when the time ran out or KILL is due before it was sent, 2 when a
# signal arrived before TERM was sent.
wait_group() {
  while group_lives "$1"; do
    [ "$SECONDS" -lt "$2" ] || return 1
    [ -z "$PENDING" ] || [ "$TERMED" = 1 ] || return 2
    [ "$KILLED" = 1 ] || ! kill_due || return 1
    sleep 0.2
  done
}

# end_group G: see that no process of the group G is left: the grace for what a command that
# ended by itself left, then TERM (unless it was sent), then KILL once the grace after TERM has
# passed or a second signal came; status 1 when processes are left 10 s after KILL.
end_group() {
  local g="$1"
  group_lives "$g" || return 0
  if [ -z "$PENDING" ]; then
    echo "build-lock: the command ended and left processes in its group $g; waiting at most $GRACE s for them" >&2
    wait_group "$g" $((SECONDS + GRACE + 1)) && return 0
  fi
  term_group "$g"
  if [ "$KILLED" = 0 ]; then
    wait_group "$g" "$KILL_AT" && return 0
    kill_group "$g"
  fi
  wait_group "$g" $((SECONDS + 10))
}

# cmd_run CMD...: the run command.
cmd_run() {
  local child own pg w rc
  [ "$#" -gt 0 ] || die 2 "run needs a command after --"
  hold_signals
  trap release EXIT
  acquire run $$ || exit $?
  [ -z "$PENDING" ] || exit "$PENDING"
  set -m
  "$@" <&0 &
  child=$!
  set +m
  write_record run $$ "$child" "$child"
  pg="$(/bin/ps -o pgid= -p "$child" 2>/dev/null | tr -d ' ')"
  own="$(/bin/ps -o pgid= -p $$ 2>/dev/null | tr -d ' ')"
  if [ -n "$pg" ] && { [ "$pg" != "$child" ] || [ "$pg" = "$own" ]; }; then
    kill -TERM "$child" 2>/dev/null; wait "$child"
    die 1 "the command did not get a process group of its own (its group $pg, ours $own); it was ended"
  fi
  # Wait for CMD's own process. After a signal, the wait is bounded: TERM to the group at once,
  # then KILL to it once the grace has passed or a second signal came, whether or not CMD's own
  # process ends on TERM.
  rc=0
  while :; do
    if [ -n "$PENDING" ]; then
      term_group "$child"
      while leader_runs "$child" && ! kill_due; do sleep 0.2; done
      leader_runs "$child" && kill_group "$child"
      wait "$child"; rc=$?
      break
    fi
    wait "$child"; w=$?
    kill -0 "$child" 2>/dev/null && continue
    rc=$w; break
  done
  if ! end_group "$child"; then
    MINE=0
    echo "build-lock: processes of the group $child are still there after KILL; the lock stays held while they run, then break removes it" >&2
  fi
  [ -z "$PENDING" ] || exit "$PENDING"
  exit "$rc"
}

# take_abort: on the exit of a take that did not complete, end its keeper and free the lock.
take_abort() {
  [ "$TAKEN" = 1 ] && return 0
  [ -z "$KEEPER" ] || kill "$KEEPER" 2>/dev/null
  release
}

# cmd_take: the take command.
cmd_take() {
  if [ -n "$PID" ]; then
    [ -n "$(started "$PID")" ] || die 2 "no process $PID runs"
  fi
  hold_signals
  trap take_abort EXIT
  if [ -n "$PID" ]; then
    acquire pid "$PID" || exit $?
  else
    acquire keeper $$ || exit $?
    /bin/sleep "$HOLD" >/dev/null 2>&1 &
    KEEPER=$!
    write_record keeper "$KEEPER"
  fi
  [ -z "$PENDING" ] || exit "$PENDING"
  TAKEN=1
  echo "$TOKEN"
  if [ -n "$PID" ]; then
    echo "build-lock: held while pid $PID runs; free it with: bash $here/build-lock.sh free --tree $TREE --pid $PID" >&2
  else
    echo "build-lock: held by the keeper pid $KEEPER for at most $HOLD s; free it with: bash $here/build-lock.sh free --tree $TREE --token $TOKEN" >&2
  fi
}

# cmd_free: the free command.
cmd_free() {
  local pid
  [ -n "$GIVEN$PID" ] || die 5 "refused: free needs --token TOKEN (the line take printed) or --pid PID (the process given to take --pid); a lock whose holder is gone is removed with break"
  [ "$(state)" = free ] && { echo "build-lock: $LOCK is free" >&2; return 0; }
  [ -f "$LOCK/record" ] || die 5 "refused: $(holder)"
  [ "$(field kind)" != run ] || die 5 "refused: a run's lock is freed by that run when its command's group has ended: $(holder)"
  pid="$(field pid)"
  if [ -n "$GIVEN" ] && [ "$(field token)" != "$GIVEN" ]; then die 5 "refused: that is not this lock's token: $(holder)"; fi
  if [ -n "$PID" ]; then
    [ "$(field kind)" = pid ] || die 5 "refused: --pid frees only a lock that take --pid gave; a keeper's lock is freed with its token: $(holder)"
    [ "$pid" = "$PID" ] || die 5 "refused: the lock is not held by $PID: $(holder)"
  fi
  if [ "$(field kind)" = keeper ] && lives "$pid" "$(field pidstart)"; then kill "$pid" 2>/dev/null; fi
  rm -f "$LOCK/record"; rmdir "$LOCK" 2>/dev/null
  echo "build-lock: freed $LOCK" >&2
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
    free) echo "build-lock: $LOCK is free" >&2; return 0 ;;
    gone) echo "build-lock: removing $LOCK: $(holder)" >&2
          [ -f "$LOCK/record" ] && sed 's/^/build-lock:   /' "$LOCK/record" >&2
          rm -f "$LOCK"/record*; rmdir "$LOCK" || die 1 "could not remove $LOCK" ;;
    *) die 5 "refused: the holder lives: $(holder)" ;;
  esac
}

# selftest: the lock's cases on a scratch repository; print PASS or FAIL.
selftest() {
  local T R bad=0 bg rc sp out tok g t0
  local -a me
  T="$(mktemp -d "${TMPDIR:-/tmp}/build-lock-selftest.XXXXXX")" || return 1
  git init -q "$T/repo" || return 1
  R="$T/repo"
  me=(env -u BUILD_LOCK_PATH -u BUILD_LOCK_PAUSE bash "$here/build-lock.sh")
  # check WHAT EXPECTED GOT: record a failed case.
  check() { if [ "$2" != "$3" ]; then echo "selftest: $1: expected $2, got $3"; bad=1; fi; }
  # st: the status command's exit status on the scratch tree.
  st() { "${me[@]}" status --tree "$R" >/dev/null 2>&1; echo $?; }
  # held_soon: wait until the lock is held (at most 10 s).
  held_soon() { for _ in $(seq 1 50); do [ "$(st)" = 1 ] && return 0; sleep 0.2; done; return 1; }
  # rec NAME: a field of the scratch lock's record.
  rec() { sed -n "s/^$1=//p" "$R/.git/build.lock/record" 2>/dev/null; }
  # members G: the pids of the processes of the process group G (none for an empty G).
  members() { [ -n "$1" ] && /bin/ps -A -o pid=,pgid= | awk -v g="$1" '$2 == g { print $1 }'; }
  # A second caller waits while the lock is held, gives up with 75, and the lock is free afterwards.
  "${me[@]}" run --tree "$R" --why first -- sleep 8 >/dev/null 2>&1 &
  bg=$!
  held_soon || { echo "selftest: run did not take the lock"; bad=1; }
  out="$("${me[@]}" take --tree "$R" --pid $$ --wait 3 --why second 2>&1)"; rc=$?
  check "a second taker" 75 "$rc"
  case "$out" in *"waiting for"*"run lock"*first*) ;; *) echo "selftest: the waiter did not name the holder: $out"; bad=1 ;; esac
  wait "$bg"; check "run's status" 0 $?
  check "the lock after run" 0 "$(st)"
  # A failing command frees the lock too, and run returns its status.
  "${me[@]}" run --tree "$R" --why fails -- sh -c 'exit 7' >/dev/null 2>&1; check "run of a failing command" 7 $?
  check "the lock after a failing run" 0 "$(st)"
  # A killed holder is detected and reported, never removed by a waiter; break removes it.
  /bin/sleep 60 >/dev/null 2>&1 &
  sp=$!
  "${me[@]}" take --tree "$R" --pid "$sp" --why killed >/dev/null 2>&1; check "take --pid" 0 $?
  check "the lock with a live pid holder" 1 "$(st)"
  kill -9 "$sp"; wait "$sp" 2>/dev/null
  check "the lock after its holder was killed" 4 "$(st)"
  out="$("${me[@]}" take --tree "$R" --pid $$ --wait 30 --why after 2>&1)"; rc=$?
  check "a taker after a killed holder" 4 "$rc"
  case "$out" in *"holder that is gone"*killed*) ;; *) echo "selftest: the report does not name the gone holder: $out"; bad=1 ;; esac
  [ -d "$R/.git/build.lock" ] || { echo "selftest: a waiter removed the lock"; bad=1; }
  "${me[@]}" free --tree "$R" >/dev/null 2>&1; check "free of a pid lock without --pid" 5 $?
  "${me[@]}" break --tree "$R" >/dev/null 2>&1; check "break of a gone holder" 0 $?
  check "the lock after break" 0 "$(st)"
  # A keeper holds the lock until its holder frees it with the token that take printed; a free
  # without the token, with another token or with another pid is refused and keeps the lock.
  tok="$("${me[@]}" take --tree "$R" --hold 60 --why keeper 2>/dev/null)"; check "take with a keeper" 0 $?
  case "$tok" in ''|*[!0-9a-f]*) echo "selftest: take printed no token: '$tok'"; bad=1 ;; esac
  check "the lock held by a keeper" 1 "$(st)"
  sp="$(rec pid)"
  "${me[@]}" break --tree "$R" >/dev/null 2>&1; check "break of a live holder" 5 $?
  "${me[@]}" free --tree "$R" >/dev/null 2>&1; check "free without a token by a non-holder" 5 $?
  check "the lock after a free without a token" 1 "$(st)"
  "${me[@]}" free --tree "$R" --token 0123456789abcdef >/dev/null 2>&1; check "free with another token" 5 $?
  "${me[@]}" free --tree "$R" --pid 1 >/dev/null 2>&1; check "free by another pid" 5 $?
  "${me[@]}" free --tree "$R" --pid "$sp" >/dev/null 2>&1; check "free of a keeper's lock by the keeper's pid" 5 $?
  check "the lock after refused frees" 1 "$(st)"
  "${me[@]}" free --tree "$R" --token "$tok" >/dev/null 2>&1; check "free of a keeper with its token" 0 $?
  sleep 0.3
  if [ -n "$(started "$sp")" ]; then echo "selftest: free left the keeper $sp running"; bad=1; kill "$sp"; fi
  check "the lock after free" 0 "$(st)"
  # A signal that reaches take between making the lock folder and writing its record is acted on
  # after the record: the lock is freed again, not left without a record.
  env -u BUILD_LOCK_PATH BUILD_LOCK_PAUSE=2 bash "$here/build-lock.sh" take --tree "$R" --pid $$ --why pause >/dev/null 2>&1 &
  bg=$!
  for _ in $(seq 1 50); do [ -d "$R/.git/build.lock" ] && break; sleep 0.1; done
  kill -TERM "$bg"; wait "$bg"; rc=$?
  check "take ended by TERM while taking" 143 "$rc"
  check "the lock after TERM while taking" 0 "$(st)"
  [ "$(st)" = 0 ] || "${me[@]}" break --tree "$R" >/dev/null 2>&1 || rm -rf "$R/.git/build.lock"
  # A signal that reaches run while it takes the lock stops it before the command starts.
  env -u BUILD_LOCK_PATH BUILD_LOCK_PAUSE=2 bash "$here/build-lock.sh" run --tree "$R" --why pause -- \
    touch "$T/started" >/dev/null 2>&1 &
  bg=$!
  for _ in $(seq 1 50); do [ -d "$R/.git/build.lock" ] && break; sleep 0.1; done
  kill -TERM "$bg"; wait "$bg"; rc=$?
  check "run ended by TERM while taking" 143 "$rc"
  [ ! -e "$T/started" ] || { echo "selftest: run started its command after a signal that came while it took the lock"; bad=1; }
  check "the lock after TERM to run while taking" 0 "$(st)"
  [ "$(st)" = 0 ] || "${me[@]}" break --tree "$R" >/dev/null 2>&1 || rm -rf "$R/.git/build.lock"
  # A run whose own shell is killed is held while a process of its command's group runs (here a
  # process the command left when it ended at once), and gone after it.
  "${me[@]}" run --tree "$R" --why orphan -- bash -c 'sleep 4 >/dev/null 2>&1 & exit 0' >/dev/null 2>&1 &
  bg=$!
  held_soon || { echo "selftest: run did not take the lock"; bad=1; }
  sleep 0.5
  g="$(rec group)"
  kill -9 "$bg"; wait "$bg" 2>/dev/null
  check "the lock while the group of a killed run lives" 1 "$(st)"
  for _ in $(seq 1 40); do [ -n "$(members "$g")" ] || break; sleep 0.25; done
  check "the lock after that group ended" 4 "$(st)"
  "${me[@]}" break --tree "$R" >/dev/null 2>&1; check "break after the killed run" 0 $?
  # A command that ends and leaves a process in its group: the lock is held until that process has
  # ended, and run returns the command's status.
  "${me[@]}" run --tree "$R" --grace 20 --why leftover -- bash -c 'sleep 3 >/dev/null 2>&1 & exit 0' >/dev/null 2>&1 &
  bg=$!
  held_soon || { echo "selftest: run did not take the lock"; bad=1; }
  sleep 1
  g="$(rec group)"
  check "the lock while a process the command left runs" 1 "$(st)"
  wait "$bg"; check "run of a command that left a process" 0 $?
  [ -z "$(members "$g")" ] || { echo "selftest: run ended while its group ran: $(members "$g")"; bad=1; }
  check "the lock after the left process ended" 0 "$(st)"
  # TERM to run ends the command's whole group; a grandchild that ignores TERM keeps the lock held
  # until it has ended; free does not free a run's lock.
  "${me[@]}" run --tree "$R" --grace 20 --why grandchild -- \
    bash -c 'bash -c "trap \"\" TERM; sleep 4" >/dev/null 2>&1 & wait' >/dev/null 2>&1 &
  bg=$!
  held_soon || { echo "selftest: run did not take the lock"; bad=1; }
  sleep 1
  g="$(rec group)"
  [ -n "$(members "$g")" ] || { echo "selftest: no process of the command's group '$g' runs"; bad=1; }
  "${me[@]}" free --tree "$R" --pid "$bg" >/dev/null 2>&1; check "free of a run's lock" 5 $?
  kill -TERM "$bg"
  sleep 1
  check "the lock while a grandchild that ignores TERM runs" 1 "$(st)"
  wait "$bg"; check "run ended by TERM" 143 $?
  [ -z "$(members "$g")" ] || { echo "selftest: run ended while its group ran: $(members "$g")"; bad=1; }
  check "the lock after the grandchild ended" 0 "$(st)"
  # TERM to run reaches the whole group at once: a grandchild that does not ignore TERM is gone
  # within a second, long before the grace ends.
  "${me[@]}" run --tree "$R" --grace 20 --why group -- bash -c 'sleep 20 >/dev/null 2>&1 & wait' >/dev/null 2>&1 &
  bg=$!
  held_soon || { echo "selftest: run did not take the lock"; bad=1; }
  sleep 0.5
  g="$(rec group)"
  kill -TERM "$bg"
  sleep 1.5
  [ -z "$(members "$g")" ] || { echo "selftest: TERM to run did not reach the command's group: $(members "$g")"; bad=1; }
  wait "$bg"; check "run ended by TERM, its group gone" 143 $?
  check "the lock after the group ended on TERM" 0 "$(st)"
  # A command whose own process ignores TERM gets KILL once the grace has passed (here 1 s), not
  # when it ends by itself (30 s), and then the lock is freed.
  "${me[@]}" run --tree "$R" --grace 1 --why stubborn -- bash -c 'trap "" TERM; sleep 30' >/dev/null 2>&1 &
  bg=$!
  held_soon || { echo "selftest: run did not take the lock"; bad=1; }
  sleep 0.5
  g="$(rec group)"
  t0=$SECONDS
  kill -TERM "$bg"; wait "$bg"; check "run of a command that ignores TERM" 143 $?
  [ $((SECONDS - t0)) -le 6 ] || { echo "selftest: a command that ignores TERM got no KILL after the grace of 1 s (run took $((SECONDS - t0)) s)"; bad=1; }
  [ -z "$(members "$g")" ] || { echo "selftest: KILL after the grace left $(members "$g")"; bad=1; kill -9 -- "-$g"; }
  check "the lock after KILL" 0 "$(st)"
  # A second signal sends KILL at once, whatever the grace.
  "${me[@]}" run --tree "$R" --grace 60 --why second -- bash -c 'trap "" TERM; sleep 30' >/dev/null 2>&1 &
  bg=$!
  held_soon || { echo "selftest: run did not take the lock"; bad=1; }
  sleep 0.5
  g="$(rec group)"
  t0=$SECONDS
  kill -TERM "$bg"; sleep 1; kill -TERM "$bg"; wait "$bg"; check "run after two signals" 143 $?
  [ $((SECONDS - t0)) -le 6 ] || { echo "selftest: a second signal did not send KILL at once (run took $((SECONDS - t0)) s)"; bad=1; }
  [ -z "$(members "$g")" ] || { echo "selftest: KILL after the second signal left $(members "$g")"; bad=1; kill -9 -- "-$g"; }
  check "the lock after the second signal" 0 "$(st)"
  # Usage errors.
  "${me[@]}" take --tree "$T" --why x >/dev/null 2>&1; check "a tree that is not a checkout" 2 $?
  "${me[@]}" take --tree "$R" >/dev/null 2>&1; check "take without --why" 2 $?
  rm -rf "$T"
  if [ "$bad" = 0 ]; then echo "build-lock: selftest PASS"; return 0; fi
  echo "build-lock: selftest FAIL"; return 1
}

cmd="${1:-}"
[ "$#" -gt 0 ] && shift
[ "$cmd" = selftest ] && { selftest; exit $?; }
case "$cmd" in
  run|take|free|status|break) ;;
  *) sed -n '11,46s/^# \{0,1\}//p' "$0" >&2; exit 2 ;;
esac
while [ "$#" -gt 0 ]; do
  case "$1" in
    --tree) TREE="${2:?}"; shift 2 ;;
    --wait) WAIT="${2:?}"; shift 2 ;;
    --hold) HOLD="${2:?}"; shift 2 ;;
    --grace) GRACE="${2:?}"; shift 2 ;;
    --pid) PID="${2:?}"; shift 2 ;;
    --token) GIVEN="${2:?}"; shift 2 ;;
    --why) WHY="$(printf '%s' "${2:?}" | tr '\n' ' ')"; shift 2 ;;
    --) shift; break ;;
    *) die 2 "unknown argument $1" ;;
  esac
done
case "$WAIT$HOLD$PID$GRACE" in *[!0-9]*) die 2 "--wait, --hold, --grace and --pid take whole numbers" ;; esac
case "$GIVEN" in *[!0-9a-f-]*) die 2 "--token takes the line that take printed" ;; esac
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
