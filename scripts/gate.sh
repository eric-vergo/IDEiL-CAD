#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# The one gate a change runs before it lands, on its branch with main
# merged in (it builds, runs the change's own tests, and runs the fast static and documentation
# checks of `qa.sh --quick`):
#
#   bash scripts/gate.sh --id <ID> [--targets "<exe> ..."] [--units <a,b,...>]
#        [--test "<command>"]... [--manual] [--frames] [--proofs] [--no-build]
#   bash scripts/gate.sh --selftest
# <ID> names the log folder /tmp/<ID>-gate: letters, digits, `.`, `_` and `-`, not starting with `.`, at most
# 64 characters (anything else exits 2 before a folder is made or moved).
#
# 1. The build with warnings as errors: `lake build --wfail` and the executables of --targets
#    (`ideil-gui-test ideil-test ideil-engine-test ideil-fuzz`, the product executables when the
#    change touched what they contain), LEAN_NUM_THREADS=8. The test programs the gate's own steps
#    run (GATE_PROGRAMS: `ideil-gui-test` for the stub units and the stub suite, `ideil-test` too
#    for tmp-leak) are always built. With --no-build there is no build step, and the gate refuses to
#    start (exit 2, the programs named) when Lake would build one of those or of --targets again
#    (`lake build --no-build <program>` fails). That asks Lake's trace, which compares the hashes of
#    the program's inputs with those recorded at its build; it does not read the program file, so
#    a file put in its place by other means is not seen.
#    Before it, every time, the source scan of the proofs' sealed build (step source-scan,
#    `scripts/sealed-build.sh scan`), which needs no build of IDEiL. When it finds a fault (a pin that is
#    missing, a construct that the scan refuses) the gate ends there: the proofs step would fail on the same
#    fault, after everything else.
# 2. The change's own tests: --units runs those stub-suite units by name (IDEIL_TEST_UNITS, under a
#    scratch home; a timing unit too), with the units that pin recorded values across themes
#    (PINNED_UNITS) always added. Every time, also the whole stub suite (step stub-suite): its
#    untimed units in STUB_SHARDS shards side by side that claim them as they go, as qa.sh's
#    `gui-<k>` stages run them, each under a home that must stay empty; the step fails when a shard
#    fails or the claims do not cover every untimed unit (no retry: a shard holds no timing unit).
#    Each shard runs with a TMPDIR of its own, which must hold no `ideil-<digits>-<digits>` folder
#    (Ideil.Rt.IO.createTempDir's), no private folder of a re-check (`ideil-check-<pid>-…`) and no file of
#    one process (`ideil-stderr-<pid>.log` and the like) when the shards end. Every time, also the step tmp-leak: the test
#    mains that end with a failed check or an error leave no such folder either (tmp_leak).
#    Each --test is one shell command run from the checkout (a unit-suite selector, a
#    terminal scenario, a hidden GUI flow, an engine-suite flag), in order, with pipefail (a command
#    piped into `tail` still fails when the command fails), each with a private TMPDIR of its own. After them, the
#    step leftovers: no folder that scripts/gui-drive.sh made for them is left (GUI_DRIVE_MADE records each), and
#    the tests' private TMPDIRs hold no temporary folder and no file of one process. The shared per-user temporary
#    folder is not read: another checkout's run may write there at the same time.
#    A flow of tests/gui/app-flows.sh takes its output folder first: --test "bash tests/gui/app-flows.sh
#    /tmp/<ID>-app replay codesite" (the runner refuses a flow's name in that place).
#    Every time, also the engine suite's `lookup` lane (step engine-lookup): `ideil-engine` on the
#    command line looks a file up to the end and applies its project's options. And, after the reach
#    step, its `census` lane (step engine-census): every symbol of compiled Lean code in the programs
#    that run `#cad` and the libraries they load is one that the rule of `#cad` weakens or that no
#    file can declare; and its `cadscan` lane (step engine-cadscan): each rule by which the scan of
#    `#cad` gives the weaker label or refuses a term, each field of the memo's key, each place of a number
#    that leancad's exact arithmetic does not cover, and each function of leancad that rounds or reads a
#    boundary without an entry in the scan's list, by data alone.
# 3. Every fast static and documentation check of `qa.sh --quick`, every time (STATIC_STAGES: the
#    checks and their self-tests, the syncs, doc-check with the builds it reads, feature-coverage,
#    the API pages, docs-coverage). The proofs (scripts/proofs-check.sh: the sealed build, the
#    check on it, con-leche's check and the generated manual page; never this checkout's build
#    folders) run every time, beside the steps after the reach step, as the self-tests of the tools
#    do (beside, joined): what decides their result (the walked
#    modules, the lakefiles, manifests and pins, .gitattributes, the toolchain, the trusted base,
#    the generated files) is most of the tree, so no list of paths is kept; --proofs is accepted
#    and changes nothing. Every time too, what the sketcher's exact checker proves over the
#    real numbers (step sketch-proofs, scripts/sketch-proofs.sh gate: the package sketch-proofs/, whose
#    package folder with Mathlib must have been filled on this machine by scripts/sketch-proofs.sh fill). And every time what the package
#    space/ proves about the space of the CAD view (step space, scripts/space.sh gate, likewise filled).
# 4. --frames (the change alters what a frame draws): the stub units that guard the recorded digests
#    (tests/digests/hit-digests.txt, tests/digests/frame-digests.txt, tests/digests/screen-digests.txt) must pass on
#    the merged head; re-record a file whose guard fails.
# 5. --manual (the change touched the manual): the full manual build, scripts/docs-build.sh, which
#    takes a gate place first (scripts/gate-slot.py, at most two heavy runs at once) and fails
#    without building when none is free after 40 waits; then the manual's step of a release in
#    phase A's sandbox (tests/build/phase_a_manual.sh), in the same place.
#
# After a source scan that passed every step runs; the summary lists each with ok or FAIL and the log under /tmp/<ID>-gate/ (a folder that a gate
# still running owns is refused; one left by an earlier run is moved aside to /tmp/<ID>-gate.old-<date-time>), then the
# `qa.sh --quick` stages this run did not cover (`not run: ...`), and the
# last line is `GATE PASS` (exit 0) or `GATE FAIL` (exit 1). A gate that is told to stop (a signal INT, TERM or
# HUP to its process) ends every program of its steps, and only those, before it ends (stop_steps). Start it as an ordinary
# command of your shell (in the background if it is long), never under nohup or a detached `&`.
# --selftest checks the argument parsing, the summary, the exit status on stand-in steps, and that
# every stage of scripts/qa.sh is named here as run or as left to a full `qa.sh --quick` run.
set -u
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root" || exit 2

id=""; targets=""; units=""; tests=(); manual=0; frames=0; build=1; selftest=0; proofs=0
while [ $# -gt 0 ]; do
  case "$1" in
    --id) id="${2:-}"; shift ;;
    --targets) targets="${2:-}"; shift ;;
    --units) units="${2:-}"; shift ;;
    --test) tests+=("${2:-}"); shift ;;
    --manual) manual=1 ;;
    --frames) frames=1 ;;
    --proofs) proofs=1 ;;
    --no-build) build=0 ;;
    --selftest) selftest=1 ;;
    *) echo "gate: unknown argument $1" >&2; exit 2 ;;
  esac
  shift
done

# the digests' guard units (`IDEIL_TEST_UNITS` names)
FRAME_UNITS="PixelHitPath.run,ThCompose.runAll,ThProv.runAll"
# stub units that pin a recorded value another change can move (the Normal themes' digests)
PINNED_UNITS="ThFixes.run"
# the stages of `qa.sh --quick` this gate runs every time (step 3), by their qa.sh names
STATIC_STAGES="pass3d-build purity local-headers sdk-link sealed-rules layer trust-suites toolchain-suites reach product-names merge-markers release-check gui-flows registry
gate-selftest brand-selftest brand app-identity crashdump-selftest home-guard-selftest qa-retry-selftest
par-selftest docs-selftest accept-selftest style doc-check abbrev-sync casefold-sync codicon-sync theme-sync art-sync
dmg-layout menu-check-guard feature-coverage api generator start-cost"
# the stages it runs when asked or when the branch needs them (the builds by --targets, proofs, docs)
COND_STAGES="build unit-build gui-test-build engine-unit-build fuzz-build proofs sketch-proofs space docs"
# the stub suite's shards, run every time (step stub-suite), and how many run side by side
SUITE_STAGES="gui-<k>"
STUB_SHARDS="${IDEIL_GUI_SHARDS:-4}"
# the stages left to a full `qa.sh --quick` run (whole suites, slow or machine-wide checks)
LEFT_STAGES="unit unit-timing gui-timing engine-unit auto-blueprint fuzz pty provenance pace
dmg-build crashdump pass3d cad-delivery"
# the test executables doc-check reads the modules of (their build output must be current), and the
# umbrella modules and the test module that no executable imports
DOC_TARGETS="ideil-test ideil-gui-test ideil-engine-test ideil-fuzz ideil-doc-check ideil-features ideil-reach
ideil-kernel-test ideil-rt-test ideil-interp-test ideil-product ideil-gui-product ideil-native-test
+Ideil.UI.Layout +IdeilGui +LeanTests.Support +LeanTests.CadBridge"

# what the reach gate reads: every program of both builds and the native view's test program (their modules'
# environments, every object of c/), the binaries for NativeSignatures, and every test module (the clock rule on the built environment)
REACH_TARGETS="ideil-reach ideil ideil-gui ideil-product ideil-gui-product ideil-engine ideil-engine-hooks
ideil-native-test ideil-gui-test ideil-fuzz ideil-pass3d-test cad-entry cadview/cad-measure lean-libs LeanTests"

# the runs of the step tmp-leak (tmp_leak): a test program of .lake/build/bin and the selector it ends on
TMP_LEAK_RUNS=("ideil-gui-test IDEIL_TEST_UNITS=NoUnitOfThisName" "ideil-gui-test IDEIL_TEST_SHARD=0/0"
  "ideil-test IDEIL_TEST_UNITS=NoUnitOfThisName")
# the test programs the gate's own steps run (stub-units, stub-suite, tmp-leak: TMP_LEAK_RUNS), which the
# build step builds whatever --targets names (with --no-build the gate refuses to start when Lake would build
# one of them, or of --targets, again)
GATE_PROGRAMS="ideil-gui-test ideil-test"

names=(); results=(); logs=""; covered=""

# gate_targets <targets>: the programs of the build step, <targets> with each of GATE_PROGRAMS added
gate_targets() {
  local t="$1" p
  for p in $GATE_PROGRAMS; do
    case " $t " in *" $p "*) ;; *) t="$t $p" ;; esac
  done
  echo "$t"
}

# stale_programs <program>...: the programs that Lake would build again (`$lake build --no-build <program>`
# fails: its trace, the hashes of the program's inputs against those recorded at its build; the program file
# itself is not read), space-separated (empty: Lake would build none of them)
stale_programs() {
  local p out=""
  for p in "$@"; do "$lake" build --no-build "$p" >/dev/null 2>&1 || out="$out $p"; done
  echo "${out# }"
}

# start <log> <command…>: start a command as a job of this shell, its output in <log>, its process in $job. The
# job is a process group of its own, and this shell waits for it with `wait`, which a signal interrupts: so a
# gate that is told to stop does so at once, whatever step runs (stop_steps).
start() {
  local log="$1"; shift
  set -m; "$@" >"$log" 2>&1 </dev/null & job=$!; set +m
}

# step <name> <command…>: run one step, its output in $logs/<name>.log; record ok or FAIL. A function runs in a
# subshell here, so it can set nothing for the steps after it.
step() {
  local name="$1"; shift
  local log="$logs/$name.log"
  echo "gate: $name ..."
  start "$log" "$@"
  if wait "$job"; then results+=("ok"); else results+=("FAIL"); tail -20 "$log" | sed 's/^/    /'; fi
  names+=("$name")
}

beside_names=(); beside_pids=()
# beside <name> <command…>: start one step beside the steps that follow, its output in $logs/<name>.log;
# `joined <name>` waits for it and records it. Only a step that builds nothing in this checkout and changes
# nothing in its build folders may run so, and it may read there only what no step beside it builds: a step that
# builds would change the rest under it. (The self-test of scripts/fresh-binary.sh reads .lake/build/bin/ideil-gui
# and changes copies of it; the reach step built that program, and no later step builds it again.)
beside() {
  local name="$1"; shift
  echo "gate: $name (beside the next steps) ..."
  start "$logs/$name.log" "$@"
  beside_names+=("$name"); beside_pids+=("$job")
}

# joined <name>: wait for the step that `beside <name>` started; record ok or FAIL as `step` does. A name
# that was not started is recorded as failed.
joined() {
  local i rc=1
  for i in "${!beside_names[@]}"; do
    [ "${beside_names[$i]}" = "$1" ] || continue
    wait "${beside_pids[$i]}"; rc=$?
    unset "beside_names[$i]" "beside_pids[$i]"
    break
  done
  if [ "$rc" = 0 ]; then results+=("ok"); else results+=("FAIL"); echo "gate: $1 failed"; tail -20 "$logs/$1.log" | sed 's/^/    /'; fi
  names+=("$1")
}

# under <known>: the processes of <known> that still run and every process under them, one line `<pid> <start
# time>` for each. A line of <known> has the same form, or is a pid alone: a job that this shell has not waited
# for, whose id no other process can have. A pid with another start time is another process. A process is under
# another when its parent is, or when it is in the process group of one that is (never this shell's own group).
under() {
  { ps -o pgid= -p "$$"; printf '%s\n' "$1"; echo ==; LC_ALL=C ps -axo pid=,ppid=,pgid=,stat=,lstart=; } | awk '
    NR == 1 { own = $1; next }
    $1 == "==" { body = 1; next }
    ! body { p = $1; $1 = ""; sub(/^ +/, ""); known[p] = $0; next }
    $4 !~ /^Z/ { p = $1; parent[p] = $2; group[p] = $3; $1 = $2 = $3 = $4 = ""; sub(/^ +/, ""); start[p] = $0 }
    END {
      for (p in known) if (p in start && (known[p] == "" || known[p] == start[p])) in_it[p] = 1
      do {
        more = 0
        for (p in in_it) if (group[p] != own) groups[group[p]] = 1
        for (p in start) if (!(p in in_it) && ((parent[p] in in_it) || (group[p] in groups))) { in_it[p] = 1; more = 1 }
      } while (more)
      for (p in in_it) print p, start[p]
    }'
}

stop_grace=30  # the seconds that a step's programs have to end by themselves (their cleanup) after TERM
place=""       # the id under which this gate holds or waits for a place (scripts/gate-slot.py)
# stop_steps: at the end of the gate, end every process of the steps that still run and only those, by their ids
# (`under`): programs in a session of their own too. Each is sent TERM once, so that a script removes its folders;
# what is there after stop_grace seconds is killed. When no step runs there is nothing to do. What this cannot
# reach: a program that was in a session of its own and whose parent had ended before the gate was stopped (nothing
# links it to the gate), and the steps of a gate that was itself ended by KILL, which no program sees.
stop_steps() {
  local known now p rest end killed=0
  # neither a second signal, which a terminal sends to `ps` and `awk` too, nor a reader of the gate's output that
  # has ended (`gate.sh … | tee log`) ends the cleanup; each line is said by a subshell, so that bash 3.2 does not
  # keep a line that it could not write and put it before the output of `under`
  trap '' INT TERM HUP PIPE
  known="$(jobs -pr)"
  if [ -n "$known" ]; then
    (echo "gate: ending the programs of the steps that still run") 2>/dev/null
    known="$(under "$known")"
    while read -r p rest; do kill -TERM "$p" 2>/dev/null; done <<<"$known"
    end=$((SECONDS + stop_grace))
    while now="$(under "$known")"; [ -n "$now" ]; do
      known="$now"
      if [ "$SECONDS" -ge "$((end + 10))" ]; then (echo "gate: these programs did not end: $now") >&2 2>/dev/null; break; fi
      if [ "$SECONDS" -ge "$end" ]; then
        [ "$killed" = 1 ] || (echo "gate: killed after $stop_grace s: $(echo "$now" | cut -d' ' -f1 | tr '\n' ' ')") 2>/dev/null
        killed=1
        while read -r p rest; do kill -KILL "$p" 2>/dev/null; done <<<"$now"
      fi
      sleep 0.1
    done
  fi
  [ -z "$place" ] || python3 -I scripts/gate-slot.py free "$place"
}
trap stop_steps EXIT
trap 'exit 129' HUP; trap 'exit 130' INT; trap 'exit 143' TERM

# cover <stage>…: record qa.sh stages this run covered
cover() { covered="$covered $*"; }

# stub_suite <shards> <dir> <binary>: the stub suite's untimed units in <shards> shards side by side, each the
# binary under scripts/home-leak-check.sh with IDEIL_TEST_SHARD=k/<shards> and the claims folder <dir>/claims
# (LeanTests/Support/Units.lean: a unit runs in the shard that claims it first, the costliest first by the unit
# times of the checkout's last qa.sh run when it left them), shard k's output in <dir>/shard-k.log; status 0 when
# every shard passed and the claims cover every untimed unit the shards counted
stub_suite() {
  local n="$1" dir="$2" bin="$3" k bad=0 total claimed costs=.lake/qa/gui-unit-costs.tsv
  local pids=()
  rm -rf "$dir/claims"; mkdir -p "$dir"
  [ -f "$costs" ] || costs=""
  for k in $(seq 1 "$n"); do
    # each shard's own TMPDIR (made here, removed below), so a folder left there is the shard's
    rm -rf "$dir/tmp-$k"; mkdir -m 700 "$dir/tmp-$k"
    # the scratch home and its trust records first (as qa.sh), then the home that must stay empty
    bash -c 'source scripts/home-isolate.sh >/dev/null && "$@"' _ bash scripts/home-leak-check.sh env \
      TMPDIR="$dir/tmp-$k/" IDEIL_TEST_SHARD="$k/$n" IDEIL_TEST_CLAIMS="$dir/claims" \
      ${costs:+IDEIL_TEST_COSTS="$costs"} IDEIL_TEST_UNIT_TIMES=1 "$bin" >"$dir/shard-$k.log" 2>&1 &
    pids+=("$!")
  done
  for k in $(seq 1 "$n"); do
    if ! wait "${pids[$((k - 1))]}"; then
      bad=1; echo "stub-suite: shard $k/$n failed:"; grep -E '^(FAIL|  )' "$dir/shard-$k.log" | head -40
    fi
    left="$(tmp_left "$dir/tmp-$k")"
    [ -z "$left" ] || { bad=1; echo "stub-suite: shard $k/$n left temporary folders in its TMPDIR: $left"; }
    rm -rf "$dir/tmp-$k"
  done
  total="$(sed -n 's/^units: [0-9]* claimed here of \([0-9]*\) untimed$/\1/p' "$dir"/shard-*.log | sort -u)"
  claimed="$(find "$dir/claims" -mindepth 1 -maxdepth 1 -type d 2>/dev/null | wc -l | tr -d ' ')"
  if [ -z "$total" ] || [ "$(echo "$total" | wc -l | tr -d ' ')" != 1 ] || [ "$claimed" != "$total" ]; then
    bad=1; echo "stub-suite: the shards claimed $claimed units of ${total:-an unknown number of} untimed"
  fi
  [ "$bad" = 0 ] && echo "stub-suite: $n shards, $claimed units, every check passed"
  return "$bad"
}

# tmp_left <dir>: the names of the folders `ideil-<digits>-<digits>` (Ideil.Rt.IO.createTempDir's),
# `ideil-check-<pid>-<digits>-<digits>` (a re-check's own, Ideil.Kernel.Verify.checkDirPid?) and
# `ideil-gui-drive.XXXXXX` with its `.run` (scripts/gui-drive.sh's own), and of the files of one process
# (`ideil-stderr-<pid>.log`, `ideil-gui-stderr-<pid>.log`, `ideil-gui-targets-<pid>.txt`, `ideil-gui-geometry-<pid>.txt`,
# a log also `…-<pid>-<k>.log`: Ideil.UI.Launch.processFilePid?) directly in <dir>, space-separated (empty: none)
tmp_left() {
  { find "$1" -mindepth 1 -maxdepth 1 -type d -name 'ideil-*' 2>/dev/null | sed 's|.*/||' |
      grep -E '^ideil-((check-[0-9]+-)?[0-9]+-[0-9]+|gui-drive\.[A-Za-z0-9]{6}(\.run)?)$'
    find "$1" -mindepth 1 -maxdepth 1 -type f -name 'ideil-*' 2>/dev/null | sed 's|.*/||' |
      grep -E '^ideil-((gui-)?stderr-[0-9]+(-[0-9]+)?\.log|gui-(targets|geometry)-[0-9]+\.txt)$'
  } | tr '\n' ' ' | sed 's/ $//'
}

# left_after <record> <dir>...: status 1 when a folder that <record> lists still exists, or when one of the private
# TMPDIRs <dir> that the gate gave its tests holds a temporary folder or a file of one process (tmp_left). The shared
# per-user temporary folder is not read: another checkout's run can leave files there at any time, and every test
# the gate runs has a TMPDIR of its own (the one test that unsets TMPDIR on purpose checks that folder itself)
left_after() {
  local bad=0 f d n
  while IFS= read -r f; do
    [ -n "$f" ] && [ -e "$f" ] && { echo "leftovers: a runner's folder is left: $f"; bad=1; }
  done < "$1"
  shift
  for d in "$@"; do
    for n in $(tmp_left "$d"); do
      echo "leftovers: a test left this in its private temporary folder: $d/$n"; bad=1
    done
  done
  [ "$bad" = 0 ] && echo "leftovers: none"
  return "$bad"
}

# tmp_leak <dir>: the test mains that end with a failed check (a unit name that names no unit) or an error (a
# malformed shard), each with a TMPDIR of its own under <dir> (made here, removed after), must leave no
# `ideil-<digits>-<digits>` folder there (LeanTests/Support/Check.lean, withScratch); status 0 when none did
tmp_leak() {
  local dir="$1" bad=0 i=0 bin sel left run
  for run in "${TMP_LEAK_RUNS[@]}"; do
    i=$((i + 1)); bin="${run%% *}"; sel="${run#* }"
    rm -rf "$dir/tmp-$i"; mkdir -p -m 700 "$dir/tmp-$i"
    if bash -c 'source scripts/home-isolate.sh >/dev/null && "$@"' _ env TMPDIR="$dir/tmp-$i/" "$sel" \
        ".lake/build/bin/$bin" >"$dir/run-$i.log" 2>&1; then
      bad=1; echo "tmp-leak: $bin $sel passed, a failure was wanted"
    elif ! grep -q 'IDEIL_TEST_' "$dir/run-$i.log"; then
      bad=1; echo "tmp-leak: $bin $sel did not end on its selector: $(tail -2 "$dir/run-$i.log")"
    fi
    left="$(tmp_left "$dir/tmp-$i")"
    if [ -n "$left" ]; then bad=1; echo "tmp-leak: $bin $sel left $left"
    else echo "tmp-leak: $bin $sel left no temporary folder"; fi
    rm -rf "$dir/tmp-$i"
  done
  return "$bad"
}

# qa_stages: the stage names of scripts/qa.sh (a shard stage `gui-$k` as `gui-<k>`; the helper's
# own `stage "$@"` left out), one per line
qa_stages() {
  grep -v '^[[:space:]]*#' "${QA_SH:-scripts/qa.sh}" | grep -oE '(^|[^a-z_])t?stage [a-z0-9"$-]+' |
    sed -E 's/.*stage //; s/"//g; s/\$k/<k>/' | grep -v '^\$' | sort -u
}

# not_run: the qa.sh stages not in $covered, space-separated
not_run() {
  local s out=""
  for s in $(qa_stages); do
    case " $covered " in *" $s "*) ;; *) out="$out $s" ;; esac
  done
  echo "${out# }"
}

# summary: the table, the stages not run and the last line; the exit status
summary() {
  local fail=0 i
  echo "gate summary ($id):"
  for i in "${!names[@]}"; do
    printf '  %-16s %s\n' "${names[$i]}" "${results[$i]}"
    [ "${results[$i]}" = ok ] || fail=1
  done
  for i in "${!beside_names[@]}"; do printf '  %-16s %s\n' "${beside_names[$i]}" "not joined"; fail=1; done
  echo "  logs: $logs"
  echo "  not run (qa.sh --quick stages): $(not_run)"
  if [ "$fail" = 0 ] && [ "${#names[@]}" -gt 0 ]; then echo "GATE PASS"; return 0; fi
  echo "GATE FAIL"; return 1
}

# main_branch: the branch of the main checkout (the first worktree)
main_branch() {
  git worktree list --porcelain | sed -n 's|^branch refs/heads/||p' | head -1
}

# claim_logs <dir>: make <dir> this run's log folder, its holder file (`.gate-holder`: this shell's pid and its start
# time) inside. A folder whose holder still runs is refused (status 1, nothing changed); any other is moved aside to
# `<dir>.old-<date-time>` (never deleted), then made afresh.
claim_logs() {
  local d="$1" old
  if [ -f "$d/.gate-holder" ] && python3 -I scripts/home_isolate.py alive "$d/.gate-holder"; then
    echo "gate: $d belongs to a gate that still runs (pid $(cut -d' ' -f1 "$d/.gate-holder")); choose another --id" >&2
    return 1
  fi
  if [ -e "$d" ]; then
    old="$d.old-$(date +%Y%m%d-%H%M%S)"; [ -e "$old" ] && old="$old-$$"
    mv "$d" "$old" || return 1
    echo "gate: the logs of an earlier run of this id are in $old"
  fi
  mkdir -p "$d" || return 1
  printf '%s %s\n' "$$" "$(ps -o lstart= -p "$$" | sed 's/^ *//; s/ *$//')" >"$d/.gate-holder"
}

if [ "$selftest" = 1 ]; then
  logs="$(mktemp -d /tmp/gate-selftest.XXXXXX)"; id=selftest; bad=0
  # a log folder of a live run is refused and kept; one of a finished run is moved aside, not deleted
  cl="$logs/claim"; mkdir -p "$cl"; echo keep >"$cl/x.log"
  printf '%s %s\n' "$$" "$(ps -o lstart= -p "$$" | sed 's/^ *//; s/ *$//')" >"$cl/.gate-holder"
  ( claim_logs "$cl" ) 2>/dev/null && { echo "selftest: a live run's log folder was taken"; bad=1; }
  [ -f "$cl/x.log" ] || { echo "selftest: a live run's logs were changed"; bad=1; }
  printf '1 Thu Jan  1 00:00:00 1970\n' >"$cl/.gate-holder"
  ( claim_logs "$cl" ) >/dev/null 2>&1 || { echo "selftest: a finished run's log folder was refused"; bad=1; }
  ls "$cl".old-*/x.log >/dev/null 2>&1 || { echo "selftest: a finished run's logs were not kept aside"; bad=1; }
  [ -d "$cl" ] && [ ! -e "$cl/x.log" ] || { echo "selftest: the log folder was not made afresh"; bad=1; }
  rm -rf "$cl" "$cl".old-*
  step good true; step bad false; step good2 bash -c 'echo hi'
  out="$(summary)"; st=$?
  echo "$out" | grep -q "^  bad *FAIL$" || { echo "selftest: the failed step is not listed"; bad=1; }
  echo "$out" | grep -q "^  good *ok$" || { echo "selftest: the passed step is not listed"; bad=1; }
  [ "$st" = 1 ] && [ "$(echo "$out" | tail -1)" = "GATE FAIL" ] || { echo "selftest: a failed step must fail the gate"; bad=1; }
  names=(); results=(); step only true; out="$(summary)"; st=$?
  [ "$st" = 0 ] && [ "$(echo "$out" | tail -1)" = "GATE PASS" ] || { echo "selftest: all ok must pass"; bad=1; }
  names=(); results=(); out="$(summary)"; st=$?
  [ "$st" = 1 ] || { echo "selftest: a gate that ran nothing must not pass"; bad=1; }
  # a step beside the others: it runs while the next step does, its result is recorded when it is joined, a
  # failure fails the gate with its log shown, and so does a join of a step that was never started
  names=(); results=()
  beside slow bash -c 'for _ in $(seq 1 600); do [ -e "$1" ] && exit 0; sleep 0.1; done; exit 1' _ "$logs/next-ran"
  step next touch "$logs/next-ran"; joined slow; out="$(summary)"; st=$?
  [ "$st" = 0 ] && [ "${names[*]}" = "next slow" ] || { echo "selftest: a step beside the next one: $out"; bad=1; }
  beside broken bash -c 'echo the reason; exit 3'; joined broken >"$logs/joined.out"; out="$(summary)"; st=$?
  [ "$st" = 1 ] && echo "$out" | grep -q "^  broken *FAIL$" && grep -q 'the reason' "$logs/joined.out" ||
    { echo "selftest: a failed step beside the others did not fail the gate: $out"; bad=1; }
  names=(); results=(); joined never >/dev/null 2>&1; summary >/dev/null &&
    { echo "selftest: a join of a step that was not started passed"; bad=1; }
  # a step that was started beside the others and never joined fails the gate
  names=(); results=(); step only true; beside lost true; summary >/dev/null &&
    { echo "selftest: a step that was not joined passed"; bad=1; }
  joined lost
  # each step that the main path starts beside the others is joined there
  main_steps="$(awk '/^\[ -n "\$id" \]/ { m = 1 } m' "$0" | grep -v '^[[:space:]]*#')"
  [ "$(echo "$main_steps" | sed -n 's/^ *beside \([a-z-]*\) .*/\1/p' | sort)" = "$(echo "$main_steps" | grep -o 'joined [a-z-]*' | cut -d' ' -f2 | sort -u)" ] ||
    { echo "selftest: the steps started beside the others are not those joined"; bad=1; }
  # the whole stub suite's step on a stand-in for the test binary that claims what is left of three units:
  # all shards passing with every unit claimed passes; a failed shard, or a unit no shard claimed, fails
  sb="$logs/stub-bin"
  printf '%s\n' '#!/usr/bin/env bash' 'mkdir -p "$IDEIL_TEST_CLAIMS"; n=0' \
    'for u in 0 1 2; do [ "${PLANT_SKIP:-}" = "$u" ] && continue' \
    '  mkdir "$IDEIL_TEST_CLAIMS/$u" 2>/dev/null && n=$((n + 1)); done' \
    'echo "units: $n claimed here of 3 untimed"' \
    '[ "${PLANT_FAIL:-}" = "${IDEIL_TEST_SHARD%/*}" ] && { echo "FAIL: planted"; exit 1; }; exit 0' >"$sb"
  chmod +x "$sb"
  ( stub_suite 2 "$logs/suite-ok" "$sb" ) >/dev/null || { echo "selftest: a passing stub suite was failed"; bad=1; }
  ( export PLANT_FAIL=2; stub_suite 2 "$logs/suite-fail" "$sb" ) >/dev/null &&
    { echo "selftest: a failed shard must fail the stub suite"; bad=1; }
  ( export PLANT_SKIP=1; stub_suite 2 "$logs/suite-gap" "$sb" ) >/dev/null &&
    { echo "selftest: a unit no shard claimed must fail the stub suite"; bad=1; }
  # the leftovers of a TMPDIR: a temporary folder and the files of a process are named, other names are not
  lt="$logs/left"; mkdir -p "$lt/ideil-12-34" "$lt/ideil-x-1" "$lt/ideil-gui-drive.aB3dE9" "$lt/ideil-gui-drive.aB3dE9.run" \
    "$lt/ideil-gui-drive.short" "$lt/ideil-check-41-12-0" "$lt/ideil-check-41-12"
  touch "$lt/ideil-stderr-77.log" "$lt/ideil-stderr-77-2.log" "$lt/ideil-gui-geometry-5.txt" "$lt/ideil-stderr-x.log" \
    "$lt/ideil-gui-stderr-8-1.log" "$lt/other.log"
  [ "$(tmp_left "$lt" | tr ' ' '\n' | sort | tr '\n' ' ')" = \
    "ideil-12-34 ideil-check-41-12-0 ideil-gui-drive.aB3dE9 ideil-gui-drive.aB3dE9.run ideil-gui-geometry-5.txt ideil-gui-stderr-8-1.log ideil-stderr-77-2.log ideil-stderr-77.log " ] ||
    { echo "selftest: the leftovers of a TMPDIR are not named exactly: $(tmp_left "$lt")"; bad=1; }
  # a runner's recorded folder that is gone passes, one that is left fails; a file left in a test's private TMPDIR
  # fails, a clean one passes; a file of an unrelated process in the shared folder is not read, even when that
  # process ends while the step runs
  printf '%s\n' "$lt/no-such-folder" > "$lt/made.txt"
  left_after "$lt/made.txt" >/dev/null || { echo "selftest: a removed runner's folder was reported"; bad=1; }
  echo "$lt/ideil-x-1" >> "$lt/made.txt"
  left_after "$lt/made.txt" >/dev/null && { echo "selftest: a runner's folder left was not reported"; bad=1; }
  : > "$lt/made.txt"
  left_after "$lt/made.txt" "$lt" >/dev/null && { echo "selftest: a file left in a private TMPDIR was not reported"; bad=1; }
  mkdir -m 700 "$lt/clean"
  left_after "$lt/made.txt" "$lt/clean" >/dev/null || { echo "selftest: a clean private TMPDIR was reported"; bad=1; }
  # (a stand-in for the shared folder, also the caller's TMPDIR; a process that ends while the step runs)
  mkdir -m 700 "$lt/shared"; sleep 1 & other=$!; : >"$lt/shared/ideil-stderr-$other.log"
  TMPDIR="$lt/shared" left_after "$lt/made.txt" "$lt/clean" >/dev/null ||
    { echo "selftest: another process's file in the shared folder was reported"; bad=1; }
  wait "$other"
  TMPDIR="$lt/shared" left_after "$lt/made.txt" "$lt/clean" >/dev/null ||
    { echo "selftest: another ended process's file in the shared folder was reported"; bad=1; }
  # every test program a step of the gate runs from .lake/build/bin (read from the gate's own main path, and the runs
  # of tmp-leak) is built by a gate without --targets: a program of the build step's (gate_targets), of the reach
  # step's (REACH_TARGETS) or one a step builds itself (`lake" build <program>`); a program left out runs as an
  # earlier tree built it, and its step judges that tree
  main_text="$(awk '/^\[ -n "\$id" \]/ { m = 1 } m' "$0" | grep -v '^[[:space:]]*#')"
  built=" $(echo $(gate_targets "") $REACH_TARGETS $(echo "$main_text" | grep -oE 'bin/lake" build [a-z0-9 -]+' | sed 's/.*build //')) "
  # The subpackage links the helper. lean-libs stages it in the app's bin directory.
  case "$built" in *" cadview/cad-measure "*)
    case "$built" in *" lean-libs "*) built="$built cad-measure " ;; esac
  esac
  [ "$(echo "$main_text" | grep -c '\.lake/build/bin/ideil-gui-test')" -ge 1 ] ||
    { echo "selftest: the programs of the gate's main path were not read"; bad=1; }
  for p in $({ echo "$main_text"; sed -n '/^built_check()/,/^}/p' scripts/product-check.sh; } |
      grep -oE '\.lake/build/bin/[a-z0-9-]+' | sed 's|.*/||') "${TMP_LEAK_RUNS[@]%% *}"; do
    case "$built" in *" $p "*) ;; *) echo "selftest: the gate runs $p and a gate without --targets does not build it"; bad=1 ;; esac
  done
  # NativeSignatures reads these binaries before the documentation and fuzz stages.
  qa_reach="$(sed -n '/^  tstage reach /s/.*build --wfail \(.*\) &&$/\1/p' scripts/qa.sh)"
  for p in ideil-gui ideil-gui-product ideil-gui-test ideil-fuzz ideil-pass3d-test cad-entry cadview/cad-measure lean-libs; do
    case " $(echo $REACH_TARGETS) " in *" $p "*) ;; *) echo "selftest: gate reach must build $p"; bad=1 ;; esac
    case " $qa_reach " in *" $p "*) ;; *) echo "selftest: qa reach must build $p"; bad=1 ;; esac
  done
  # a program Lake would build again is named, a built one is not (a stand-in for lake that refuses ideil-test)
  lake="$logs/lake"; printf '%s\n' '#!/usr/bin/env bash' '[ "$3" = ideil-test ] && exit 3; exit 0' >"$lake"; chmod +x "$lake"
  [ "$(stale_programs ideil-gui-test ideil-test)" = ideil-test ] ||
    { echo "selftest: the programs Lake would build again are not named exactly: $(stale_programs ideil-gui-test ideil-test)"; bad=1; }
  # the main path itself, in a copy of this script in a scratch tree whose scripts/env.sh names a stand-in toolchain
  # (its lake answers `build --no-build <program>` with 3 for the programs in GATE_STALE, `all` for every one) and
  # stops the gate at its first step after the source scan (`step: <name> <command>`): the build step builds gate_targets' programs;
  # with --no-build, every program of the build's list that Lake would build again is named and the gate exits 2
  # before any step, and a gate whose programs are built starts its first step
  tree="$logs/tree"
  mkdir -p "$tree/scripts" "$tree/tc/bin" && cp "$0" "$tree/scripts/gate.sh"
  printf '%s\n' "export IDEIL_SUITE_TOOLCHAIN_DIR='$tree/tc'" \
    'step() { echo "step: $*"; [ "$1" = source-scan ] || exit 0; }' >"$tree/scripts/env.sh"
  scan="step: source-scan bash scripts/sealed-build.sh scan"
  printf '%s\n' '#!/usr/bin/env bash' '[ "$2" = --no-build ] || exit 0' '[ "${GATE_STALE:-}" = all ] && exit 3' \
    'case " ${GATE_STALE:-} " in *" $3 "*) exit 3 ;; esac; exit 0' >"$tree/tc/bin/lake"
  chmod +x "$tree/tc/bin/lake"
  # entry <name> <argument>...: the copy's output (exit status kept); its log folder removed
  entry() {
    local i="${logs##*/}-$1" s; shift
    bash "$tree/scripts/gate.sh" --id "$i" "$@" 2>&1; s=$?
    rm -rf "/tmp/$i-gate"; return "$s"
  }
  # refused: the programs a refusal of --no-build names (standard input: the gate's output)
  refused() { sed -n 's/^gate: --no-build, and Lake would build these programs again: \([^;]*\);.*/\1/p'; }
  for t in "" "ideil-engine-test ideil-fuzz"; do
    out="$(entry build --targets "$t")"
    want="$scan"$'\n'"step: build $tree/tc/bin/lake build --wfail $(echo $(gate_targets "$t"))"
    [ "$(echo "$out" | grep '^step: ')" = "$want" ] ||
      { echo "selftest: the build step of a gate with --targets '$t' is not: $want ($out)"; bad=1; }
    out="$(GATE_STALE=all entry stale --no-build --targets "$t")"; st=$?
    [ "$st" = 2 ] && [ "$(echo "$out" | refused)" = "$(echo $(gate_targets "$t"))" ] && ! echo "$out" | grep -q '^step: ' ||
      { echo "selftest: --no-build with --targets '$t' and every program stale did not refuse naming each: $out"; bad=1; }
  done
  out="$(GATE_STALE=ideil-fuzz entry one --no-build --targets "ideil-engine-test ideil-fuzz")"; st=$?
  [ "$st" = 2 ] && [ "$(echo "$out" | refused)" = ideil-fuzz ] ||
    { echo "selftest: --no-build did not name exactly the one stale program of --targets: $out"; bad=1; }
  out="$(GATE_STALE= entry fresh --no-build)"; st=$?
  [ "$st" = 0 ] && [ "$(echo "$out" | grep '^step: ' | cut -d' ' -f2 | tr '\n' ' ')" = "source-scan stub-units " ] ||
    { echo "selftest: --no-build with every program built did not start its first step: $out"; bad=1; }
  # a source scan that finds a fault ends the gate before the build, as a failed gate
  # (it has no step beside the others: a gate that went on would start this self-test again)
  printf '%s\n' "export IDEIL_SUITE_TOOLCHAIN_DIR='$tree/tc'" 'beside() { exit 3; }' >"$tree/scripts/env.sh"
  printf '%s\n' 'echo "FAIL a planted fault"; exit 1' >"$tree/scripts/sealed-build.sh"
  out="$(entry scan)"; st=$?
  [ "$st" = 1 ] && [ "$(echo "$out" | tail -1)" = "GATE FAIL" ] && echo "$out" | grep -q 'a planted fault' &&
    ! echo "$out" | grep -q '^gate: build' || { echo "selftest: a fault of the source scan did not end the gate: $out"; bad=1; }
  echo 'exit 0' >"$tree/scripts/sealed-build.sh"
  # a gate that is stopped by a signal to its own process ends every program of its steps, of the one that it waits
  # for and of the one beside it, and no other: in the same copy, whose scripts/env.sh starts the program `long`
  # beside the steps and whose lake is `long` too. `long` has a child, a program under a child, one whose parent has
  # ended, and one in a session of its own that takes no notice of TERM, which is killed; it writes a file when it is
  # told to end. The third time INT goes to the gate's process group, twice, as Ctrl-C at a terminal does, while a
  # `ps` takes its time, and the program that read the gate's output has ended. The gate holds the place `held` in
  # the queue and gives it back (a stand-in for scripts/gate-slot.py writes its arguments to the file `freed`)
  printf '%s\n' '#!/usr/bin/env bash' 'd="$(dirname "$0")"; trap '"'"'sleep 0.3; echo x >>"$d/cleaned"; exit 1'"'"' TERM' \
    'sleep 600 & echo $! >>"$d/pids"' 'bash -c '"'"'sleep 600 & echo $! >>"$1"; wait'"'"' _ "$d/pids" & echo $! >>"$d/pids"' \
    '( sleep 600 & echo $! >>"$d/pids" )' 'python3 -I -c "import os, signal, sys, time; signal.signal(signal.SIGTERM, signal.SIG_IGN); os.setsid()
print(os.getpid(), file=open(sys.argv[1], \"a\")); time.sleep(600)" "$d/pids" &' 'wait' >"$tree/tc/bin/long"
  chmod +x "$tree/tc/bin/long"; cp "$tree/tc/bin/long" "$tree/tc/bin/lake"
  printf '%s\n' "export IDEIL_SUITE_TOOLCHAIN_DIR='$tree/tc'" 'stop_grace=2' 'place=held' "beside other '$tree/tc/bin/long'" >"$tree/scripts/env.sh"
  echo 'import sys; print(*sys.argv[1:], file=open("freed", "a"))' >"$tree/scripts/gate-slot.py"
  mkdir "$tree/bin"; printf '%s\n' '#!/bin/bash' 'sleep 0.5; exec /bin/ps "$@"' >"$tree/bin/ps"; chmod +x "$tree/bin/ps"
  mkfifo "$tree/out"
  # signalled <command>…: the command with TERM, HUP and INT at their defaults: a shell cannot trap a signal that was
  # ignored when it started (HUP under `nohup`, INT in a script's `&`)
  signalled() {
    exec python3 -I -c 'import os, signal, sys
for s in signal.SIGTERM, signal.SIGHUP, signal.SIGINT: signal.signal(s, signal.SIG_DFL)
os.execvp(sys.argv[1], sys.argv[1:])' "$@"
  }
  sleep 600 & other=$!
  for sig in TERM HUP "INT twice"; do
    pids="$tree/tc/bin/pids"; : >"$pids"; : >"$tree/tc/bin/cleaned"; : >"$tree/freed"
    if [ "$sig" = "INT twice" ]; then
      cat "$tree/out" >"$logs/stop.out" & reader=$!
      set -m; PATH="$tree/bin:$PATH" signalled bash "$tree/scripts/gate.sh" --id "${logs##*/}-stop" >"$tree/out" 2>&1 & gate=$!; set +m
    else
      signalled bash "$tree/scripts/gate.sh" --id "${logs##*/}-stop" >"$logs/stop.out" 2>&1 & gate=$!
    fi
    for _ in $(seq 1 200); do [ "$(wc -l <"$pids")" -ge 10 ] && break; sleep 0.1; done
    if [ "$sig" = "INT twice" ]; then
      kill "$reader"; wait "$reader" 2>/dev/null
      kill -INT -- "-$gate"; sleep 0.2; kill -INT -- "-$gate" 2>/dev/null
    else kill -"$sig" "$gate"; fi
    wait "$gate" 2>/dev/null; st=$?
    case "$sig" in TERM) want=143 ;; HUP) want=129 ;; *) want=130 ;; esac
    [ "$(wc -l <"$pids" | tr -d ' ')" = 10 ] && [ "$st" = "$want" ] ||
      { echo "selftest: a gate that was sent $sig ended with $st, its programs: $(tr '\n' ' ' <"$pids"); $(cat "$logs/stop.out")"; bad=1; }
    for p in $(cat "$pids"); do
      kill -0 "$p" 2>/dev/null && { echo "selftest: the program $p of a gate that was sent $sig still runs"; bad=1; kill -KILL "$p"; }
    done
    [ "$(wc -l <"$tree/tc/bin/cleaned" | tr -d ' ')" = 2 ] ||
      { echo "selftest: the steps of a gate that was sent $sig did not clean up"; bad=1; }
    [ "$(cat "$tree/freed")" = "free held" ] ||
      { echo "selftest: a gate that was sent $sig did not give its place in the queue back"; bad=1; }
    rm -rf "/tmp/${logs##*/}-stop-gate"
  done
  kill -0 "$other" 2>/dev/null || { echo "selftest: a gate that was stopped ended a program that it did not start"; bad=1; }
  # with a program in this shell's own process group, no other of that group is taken (this shell is one)
  [ "$(under "$other" | cut -d' ' -f1)" = "$other" ] ||
    { echo "selftest: this shell's own process group was followed: $(under "$other")"; bad=1; }
  kill "$other" 2>/dev/null; wait "$other" 2>/dev/null
  # a pid that belongs to another process than the one that was seen is no program of the gate
  [ -z "$(under "$$ Thu Jan 1 00:00:00 1970")" ] || { echo "selftest: a pid with another start time was taken"; bad=1; }
  bash "$0" --bogus >/dev/null 2>&1; [ $? = 2 ] || { echo "selftest: an unknown argument must exit 2"; bad=1; }
  bash "$0" >/dev/null 2>&1; [ $? = 2 ] || { echo "selftest: --id is required"; bad=1; }
  # an id names a folder under /tmp: one that could reach another folder, or a hidden or overlong name, is refused
  # before anything is made or moved (exit 2)
  for badid in "../x" "a/b" ".." ".hidden" "a b" "x;y" "$(printf 'x%.0s' $(seq 1 65))"; do
    bash "$0" --id "$badid" --no-build >/dev/null 2>&1; [ $? = 2 ] || { echo "selftest: the id '$badid' was taken"; bad=1; }
  done
  # every qa.sh stage is named here, as run every time, run when needed or left to a full `qa.sh --quick` run
  known=" $(echo $STATIC_STAGES $COND_STAGES $SUITE_STAGES $LEFT_STAGES) "
  for s in $(qa_stages); do
    case "$known" in *" $s "*) ;; *) echo "selftest: qa.sh stage $s is not named in gate.sh"; bad=1 ;; esac
  done
  # the generator of each qa.sh sync stage runs in a step here (a stage named as run that no step
  # runs would let a stale generated file pass the gate)
  for g in $(grep -E '^[[:space:]]*t?stage [a-z-]+-sync ' scripts/qa.sh | grep -oE 'scripts/gen-[a-z-]+\.py' | sort -u); do
    grep -v '^[[:space:]]*#' "$0" | grep -q "^[[:space:]]*\(step syncs.*\)\?python3 -I $g " ||
      { echo "selftest: qa.sh runs $g in a sync stage and no gate step does"; bad=1; }
  done
  [ "$(qa_stages | wc -l)" -ge 30 ] || { echo "selftest: qa.sh's stages were not read"; bad=1; }
  # a planted stage in a copy of qa.sh is found
  QA_SH="$logs/qa.sh"; { cat scripts/qa.sh; echo '  tstage planted-check 60 true'; } >"$QA_SH"
  qa_stages | grep -qx planted-check || { echo "selftest: a new qa.sh stage is not found"; bad=1; }
  unset QA_SH
  # the summary names what it did not cover
  names=(); results=(); covered="$STATIC_STAGES $SUITE_STAGES"; step only true; out="$(summary)"
  echo "$out" | grep -q "^  not run (qa.sh --quick stages): .*pty" || { echo "selftest: the summary must name the stages not run"; bad=1; }
  echo "$out" | grep "^  not run" | grep -q " feature-coverage" && { echo "selftest: a covered stage is named as not run"; bad=1; }
  echo "$out" | grep "^  not run" | grep -qF "gui-<k>" && { echo "selftest: the stub suite's shards are named as not run"; bad=1; }
  rm -rf "$logs"
  if [ "$bad" = 0 ]; then echo "gate selftest: PASS"; exit 0; fi
  echo "gate selftest: FAIL"; exit 1
fi

[ -n "$id" ] || { echo "gate: --id <ID> is required" >&2; exit 2; }
# the id names the log folder /tmp/<ID>-gate: letters, digits, `.`, `_` and `-` only, not starting with `.`,
# at most 64 characters, so it can name no other folder
case "$id" in .*|*[!A-Za-z0-9._-]*) echo "gate: --id must be letters, digits, '.', '_' or '-', not starting with '.': $id" >&2; exit 2 ;; esac
[ "${#id}" -le 64 ] || { echo "gate: --id is longer than 64 characters" >&2; exit 2; }
logs="/tmp/$id-gate"; claim_logs "$logs" || exit 2
# shellcheck disable=SC1091
source scripts/env.sh >/dev/null || { echo "gate: scripts/env.sh failed" >&2; exit 2; }
export LEAN_NUM_THREADS=8

lake="$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake"
targets="$(gate_targets "$targets")"
if [ "$build" = 0 ]; then
  # no step runs a program of the build's list (GATE_PROGRAMS and --targets) whose inputs changed since Lake built it
  # shellcheck disable=SC2086
  stale="$(stale_programs $targets)"
  if [ -n "$stale" ]; then
    echo "gate: --no-build, and Lake would build these programs again: $stale; their inputs changed since they were built (lake build $stale, or run the gate without --no-build)" >&2
    exit 2
  fi
fi
step source-scan bash scripts/sealed-build.sh scan
if [ "${results[0]:-ok}" != ok ]; then
  echo "gate: the source scan found a fault, which the proofs step would find too; nothing else was run"
  summary; exit 1
fi
if [ "$build" = 1 ]; then
  # shellcheck disable=SC2086
  step build "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail $targets
  cover build
  for t in $targets; do
    case "$t" in
      ideil-test) cover unit-build ;; ideil-gui-test) cover gui-test-build ;;
      ideil-engine-test) cover engine-unit-build ;; ideil-fuzz) cover fuzz-build ;;
    esac
  done
fi
sel="${units:+$units,}$PINNED_UNITS"; [ "$frames" = 1 ] && sel="$sel,$FRAME_UNITS"
step stub-units bash -c 'source scripts/home-isolate.sh >/dev/null && IDEIL_TEST_UNITS="$1" .lake/build/bin/ideil-gui-test' _ "$sel"
# the whole stub suite, every time: a change to the loop, the reducer or the input path can break a check
# in any module, which the units a change names do not reach
step stub-suite stub_suite "$STUB_SHARDS" "$logs/stub-suite" ./.lake/build/bin/ideil-gui-test
step tmp-leak tmp_leak "$logs/tmp-leak"
# a test program computes nothing when it starts (the CPU time of a start with one small unit)
step start-cost bash tests/build/start_cost.sh
cover "$SUITE_STAGES"
# the engine program on the command line, every time: a file's Lake lookup runs to its end in a folder no
# trust record covers and the project's options apply; a file Lake gives no answer for gets no verdict
# (the engine suite's `lookup` lane, well under a minute: the whole engine suite is the full run's, and a
# change that broke every command-line lookup once landed between two of its runs). Its output folder
# is removed first, so the lane runs as in a fresh worktree and must make that folder itself.
step engine-lookup bash -c '"$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build ideil-engine ideil-engine-lib ideil-engine-rt >/dev/null &&
  rm -rf .lake/engine-test-out && ENGINE_LANE=lookup bash tests/engine/run.sh'
# the change's own tests, each with a private TMPDIR of its own (made here); every folder scripts/gui-drive.sh makes
# for them is recorded (GUI_DRIVE_MADE)
export GUI_DRIVE_MADE="$logs/gui-drive-made.txt"; : > "$GUI_DRIVE_MADE"
n=0; test_tmps=()
for t in "${tests[@]+"${tests[@]}"}"; do
  n=$((n + 1)); rm -rf "$logs/tmp-test-$n"; mkdir -m 700 "$logs/tmp-test-$n"; test_tmps+=("$logs/tmp-test-$n")
  step "test-$n" env TMPDIR="$logs/tmp-test-$n" bash -o pipefail -c "$t"
done
# no runner's folder left after the tests (a failed run keeps its own, named in its log, and fails its step too), and
# nothing left in the tests' private TMPDIRs; the shared per-user temporary folder is not read (left_after)
step leftovers left_after "$GUI_DRIVE_MADE" "${test_tmps[@]+"${test_tmps[@]}"}"
step style bash -c 'bash scripts/style-check.sh --selftest && bash scripts/style-check.sh'
step brand bash -c 'bash scripts/brand-check.sh --selftest && bash scripts/brand-check.sh'
step app-identity bash -c 'python3 -I scripts/app_identity.py selftest && python3 -I scripts/app_identity.py check-source'
step purity bash scripts/purity-check.sh
step layers bash scripts/layer-check.sh
step headers bash -c 'bash tests/build/local_headers.sh && bash tests/build/manifest_dep.sh && bash tests/build/sdk_choice.sh'
step sdk-link bash -c 'bash tests/build/sdk_linker.sh && bash tests/build/sdk_configure.sh'
# the reach gate on what the build produced (LeanTests/Reach.lean): every program and C object built first, then
# its plants (each must be reported), the trust checks removed one at a time (each must fail to compile), the check,
# the theorem counts in README.md against the inventory (counts --check);
# then the clock rule on the built test modules (LeanTests/Reach/Clocks.lean): its plants, then the check
# shellcheck disable=SC2086
step reach bash -c '"$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail $1 &&
  "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" --run tests/build/NativeSignatures.lean &&
  "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" exe ideil-reach selftest &&
  "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" exe ideil-reach plants && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" exe ideil-reach check &&
  "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" exe ideil-reach counts --check &&
  "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" exe ideil-reach clocks-selftest && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" exe ideil-reach clocks' _ "$(echo $REACH_TARGETS)"
# the symbols of the programs that run #cad, every time (the engine suite's `census` lane, with the editor's, the
# terminal's and the shipped programs required, which the reach step built): a library that one of them comes to
# link can bring code under symbols that a file's constants can have, and the lane fails on a symbol of a package
# that #cad's rule does not list and on a name that a file can declare and the rule leaves exact
step engine-census bash -c '"$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build ideil-engine ideil-engine-lib ideil-engine-rt lean-libs \
  ideil ideil-gui ideil-product ideil-gui-product >/dev/null && CAD_CENSUS_ALL=1 ENGINE_LANE=census bash tests/engine/run.sh'
# the rules of #cad's scan, the key of its memo and the numbers that it refuses, every time (the engine suite's
# `cadscan` lane): no #cad command runs and no term is evaluated, and a rule, a field or a place of a number that is
# no longer looked at fails its entry; so does a function of leancad that needs an entry in the scan's list and has none
step engine-cadscan bash -c '"$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build lean-libs >/dev/null && ENGINE_LANE=cadscan bash tests/engine/run.sh'
# From here two steps run beside the rest: the proofs, every time (scripts/proofs-check.sh works in a sealed
# directory of its own and reads no build folder of this checkout; $proofs is kept for the callers that still
# pass --proofs), and the self-tests of the tools (scratch folders of their own). The steps that read a clock,
# the change's own tests among them, have ended.
beside proofs bash scripts/proofs-check.sh
beside selftests bash -c 'bash scripts/gate.sh --selftest && python3 -I scripts/gate-slot.py selftest && bash scripts/qa.sh --tools-selftest &&
  bash scripts/fresh-binary.sh --selftest && bash scripts/release-build.sh --selftest && bash scripts/fetch-packages.sh --selftest &&
  bash scripts/books-build.sh --selftest &&
  bash scripts/sealed-build.sh rules-selftest && bash tests/build/release_figures.sh &&
  /usr/bin/python3 -I -S scripts/tree-export.py selftest &&
  bash scripts/crashdump-check.sh selftest &&
  python3 -I scripts/home_guard.py selftest && python3 -I scripts/home_isolate.py selftest &&
  bash tests/build/qa_first_failures.sh && python3 -I scripts/retry_rule.py selftest &&
  bash tests/build/par_groups.sh && bash scripts/docs-build.sh --selftest && bash scripts/accept.sh --selftest &&
  bash tests/gui/menu_check_guard.sh && bash tests/gui/flicker_check.sh --selftest &&
  python3 -I tests/gui/front_requests.py selftest &&
  bash tests/build/home_isolate_test.sh && bash tests/gui/pace_check.sh --selftest'
# (also the stage of this name of scripts/qa.sh: one list of programs, built_check)
step product-names bash scripts/product-check.sh built
step merge-markers bash -c 'python3 -I scripts/merge-marker-check.py --selftest && python3 -I scripts/merge-marker-check.py'
step release-check bash -c 'bash scripts/release-check.sh --selftest && bash scripts/release-check.sh --tracked'
step gui-flows bash -c 'python3 -I scripts/gui-flow-check.py --selftest && python3 -I scripts/gui-flow-check.py'
step registry bash -c 'python3 -I scripts/gen-registry.py --selftest && python3 -I scripts/gen-registry.py --check'
step trust-suites bash -c 'python3 -I scripts/trust-suites-check.py --selftest && python3 -I scripts/trust-suites-check.py'
step toolchain bash -c 'python3 -I scripts/toolchain-suites-check.py --selftest && python3 -I scripts/toolchain-suites-check.py'
# the generated files against their generators (the qa.sh stages *-sync, each named in STATIC_STAGES)
step syncs bash -c 'python3 -I scripts/gen-abbrev.py --check vendor/vscode-lean4-abbreviations.json Ideil/Lang/AbbrevTable.lean &&
  python3 -I scripts/gen-casefold.py --check &&
  python3 -I scripts/gen-codicons.py vendor/codicons/codicon.css | cmp - Ideil/UI/Codicon.lean &&
  python3 -I scripts/gen-theme-vscode.py --check --self-test && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build ideil-art &&
  .lake/build/bin/ideil-art check --selftest && .lake/build/bin/ideil-art check &&
  python3 -I tests/build/dmg_layout_test.py'
# shellcheck disable=SC2086
step doc-check bash -c '"$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail $1 && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" exe ideil-doc-check --selftest && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" exe ideil-doc-check' _ "$(echo $DOC_TARGETS)"
# the site generator the bundle ships, built when its inputs changed (a library built at other pins says
# "proved" by other rules: a stale one once passed every other check)
step generator bash scripts/generator-build.sh --fresh
# what the sketcher's exact checker proves over the real numbers (the package sketch-proofs/, with Mathlib), every
# time: a change to the sketch package, to leancad's pin or to the package itself can break it, and Lake finds
# which; when none of them changed, nothing is built and the axioms are read again. Its package folder is
# filled on this machine beforehand (scripts/sketch-proofs.sh fill); without it the step fails and names that command
step sketch-proofs bash -c 'bash scripts/sketch-proofs.sh selftest && bash scripts/sketch-proofs.sh gate'
cover sketch-proofs
# the theorems about the space of the CAD view and what `#cad` says of a set of Mathlib (the package space/, with
# Mathlib); its package folder is filled on this machine beforehand (scripts/space.sh fill)
step space bash scripts/space.sh gate
cover space
step features bash scripts/feature-coverage.sh
step api bash scripts/api-coverage.sh
step docs-coverage bash scripts/docs-coverage.sh
# shellcheck disable=SC2086
cover $STATIC_STAGES
if [ "$manual" = 1 ]; then
  # the full manual build is a heavy run: it starts only with a gate place, and fails without one
  slot=0; place="$id"
  for _ in $(seq 1 40); do
    start "$logs/gate-place.log" python3 -I scripts/gate-slot.py take "$id"
    if wait "$job"; then slot=1; break; fi
  done
  if [ "$slot" = 1 ]; then
    step manual bash scripts/docs-build.sh
    # the self-tests end first: one of them lists the account's folders of releases before and after a run
    joined selftests
    # and the manual's step of a release, in phase A's sandbox, on this checkout's build folders
    step release-manual bash tests/build/phase_a_manual.sh
    python3 -I scripts/gate-slot.py free "$id"; place=""
  else
    step manual bash -c 'echo "gate: no gate place after 40 waits (scripts/gate-slot.py status); the manual was not built" >&2; exit 1'
  fi
  cover docs
fi
case " ${beside_names[*]+"${beside_names[*]}"} " in *" selftests "*) joined selftests ;; esac
joined proofs
cover proofs
summary
