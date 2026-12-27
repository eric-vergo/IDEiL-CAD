# Testing: isolation, parallel suites and the harnesses

How IDEiL's suites are kept away from the machine of the person who runs them, how they run side by
side, how each names its toolchain and gets its workspace trust, how the scripted GUI asserts on the
app's state, and how golden images, fuzzing, timing checks and the generated Mathlib project are
built. The test layers themselves (unit, stub, engine, pty, scripted GUI, fuzz) and the gate's
stages are described in the manual's chapter "The Test System"
(`manual/Manual/Architecture/Testing.lean`) and "Testing the GUI"
(`manual/Manual/Architecture/GuiTesting.lean`); the static gates are in `gates.md`.

Where it lives: `scripts/crashpad-off.sh` and `scripts/crashpad_off.py` (crash ports),
`scripts/home-isolate.sh` and its Python twin `scripts/home_isolate.py` (scratch home, toolchain,
trust), `scripts/env.sh` (the toolchain on `PATH`), `scripts/home_guard.py` (the real home is
unchanged), `scripts/crashdump-check.sh`; `c/ideil_gui_bg.m` (background instances),
`c/ideil_gui_watch.m` and `scripts/watch.sh` (watch mode), `scripts/gui-lock.sh` (the real-input
lock), `scripts/mac-drive.sh` with `scripts/mac-drive.js` (the guarded real-input tool),
`c/ideil_gui_inject.m` (in-process input), `c/ideil_aeguard.c` (the Apple Event guard);
`scripts/par.py`, `tests/pty/run_par.py`, `tests/engine/run.sh`, `scripts/qa.sh`,
`scripts/accept.sh`, `scripts/tree-stamp.sh` (runners); `scripts/gui-drive.sh`,
`IdeilGui/Script.lean`, `IdeilGui/Probe.lean`, `IdeilGui/WebTest.lean`, `c/ideil_gui_webtest.m`
(scripted GUI); `tests/gui/golden.sh`, `tests/gui/golden_cmp.py`, `tests/gui/golden/` (goldens);
`LeanTests/Fuzz/`, `LeanTests/FuzzMain.lean`, `scripts/fuzz-long.sh` (fuzzing);
`LeanTests/Support/` (the test mains' shared set-up, units and timing); `scripts/mathlib-check.sh`.

## The problem

1. A test run must not change anything that belongs to the person at the machine: their settings
   folder, caches, preferences, clipboard, the focused application, the keys they type, the pointer
   they move, or the machine's power state. That must hold even when the product under test has a
   defect that writes to the wrong place.
2. A test child that dies on purpose (the crash and overflow fixtures) must not leave a memory dump
   in the folder of whatever crash handler the terminal running the tests installed.
3. Suites from several checkouts must run at the same time on one machine without changing each
   other's results, and without oversubscribing it so that timing checks measure the load.
4. A suite's result must not depend on which toolchain `elan default` names, nor on the trust file of
   the person running it.
5. A scripted GUI run must be able to assert on state (the active tab, the cursor, an overlay, a web
   page's content), not only act.
6. Parsers of input IDEiL did not write must be exercised beyond the hand-written cases.
7. A check that bounds a time must fail for a slow IDEiL, not for a busy machine.

## The design

### Isolation from the machine

**Crash ports first.** Every test entry script sources `scripts/crashpad-off.sh` as its first command.
On macOS it re-executes the script once under `scripts/crashpad_off.py`, which sets the process's
`EXC_CRASH`, `EXC_RESOURCE` and `EXC_GUARD` task exception ports back to `MACH_PORT_NULL` and then
`exec`s. Task exception ports survive `fork` and `exec`, so every descendant then falls through to the
system's reporter, which writes a small `.ips` report, as for a program started from the Finder.
`IDEIL_CRASHPAD_OFF=1` marks the tree so nested scripts skip the re-exec; `IDEIL_CRASHPAD_KEEP=1`
keeps the inherited handler on purpose. The pty harness calls `crashpad_off.detach()` itself. A test
whose child crashes on purpose installs `QuietCrashes`, a handler of its own that answers the
children's crashes as handled, so the system writes no report and shows no dialog. The product does
the same reset for every child it starts, under any inherited handler (`c/ideil_spawn.c`, described
in `Ideil/Rt/IO.lean`). `scripts/crashdump-check.sh` (stages `crashdump-selftest` and `crashdump`)
snapshots the crash folders read-only and fails when a new dump's strings name this checkout; it is
keyed by file name, so a dump moving between the handler's folders is not counted as new.

**A scratch home for every run.** `scripts/home-isolate.sh` is sourced right after
`crashpad-off.sh` by every script that launches IDEiL or a test executable; `scripts/home_isolate.py`
does the same for the pty harness and the Python tools. It points `HOME` and `CFFIXED_USER_HOME` at a
fresh scratch folder `ideil-home.<random>` in the system's temporary folder, one per run.
`CFFIXED_USER_HOME` is what AppKit and Foundation read instead of
`HOME` for `NSHomeDirectory`, the Caches and Application Support folders and WebKit's data store. What
needs the real home is passed explicitly: `ELAN_HOME` (and the toolchain's `bin`, below),
`PYTHONUSERBASE`, `PLAYWRIGHT_BROWSERS_PATH`; `IDEIL_REAL_HOME` keeps the real home for the read-only
tools. Nested scripts keep the scratch home they got. A home records its holder (`.ideil-home-holder`:
the pid of the shell or Python process that made it and that pid's start time; `.ideil-home-group`: its
process group when it leads one) and is removed when that process exits (an EXIT trap set when the shell
has none, `ideil_home_done`, which a script with its own EXIT trap calls there; `atexit` in Python, only in the
process that made it, with SIGTERM turned into a normal exit when nothing else handles it), unless a process it started still runs
(a descendant of the holder) or a running process's environment names the home (`ps -E`, which shows the
environment of processes that are not the system's own): a removal under a running child would take its
settings, trust file and caches away. Such a home is left to the sweep. No run removes another's home:
`home_isolate.py sweep` (run first by `qa.sh` and `accept.sh`) removes only homes whose holder is gone,
the pid not running or running with another start time, and that no running process may still use (its
environment names the home, or it is a member of the recorded group), and keeps every home whose holder
cannot be told (no record, an empty or unreadable one, one without a start time), which an older
checkout's run may still use. A script that re-runs itself under the GUI lock (`exec … "$0"`) goes through
`ideil_home_reexec`, which releases the home first and starts the new run under the real home, so the new
run makes and removes its own. `IDEIL_HOME_ROOT` (made absolute) names the folder homes are made in and swept
from, so `tests/build/home_isolate_test.sh` plants foreign homes in a private folder; it also refuses any
removal of `ideil-*` folders by a name pattern. An age rule was rejected: a long run's home is old and still in use. The script finds its own folder
before it changes anything (`BASH_SOURCE` in bash, `%x` in zsh) and refuses with status 1 where it
cannot.
`open -n` does not pass the shell's environment to the app it starts, so launches through it add the
`--env` arguments in `IDEIL_OPEN_ISOLATE`. There is no switch to turn the isolation off.

The product side of the same rule: every per-user file derives from one settings directory
(`Ideil.Project.ConfigDir`): `IDEIL_HOME=<dir>` (or `off`: no per-user file at all), else the
directory of `IDEIL_CONFIG`, else `~/.config/ideil-cad`; each file's own variable still overrides its path
or switches it off (`project-settings.md`). The test mains' shared set-up switches every settings
module off (`disableHomeFiles` in `LeanTests/Support/Check.lean`).

**The home guard.** Preferences written through `NSUserDefaults` go through the preferences daemon to
the real `~/Library/Preferences` whatever the environment says, so the environment does not redirect them;
the guard watches them instead. `scripts/home_guard.py snapshot` records, before `accept.sh` runs anything,
the real settings folders of this app and of IDEiL (`~/.config/ideil-cad`, `~/.config/ideil`) recursively
and every entry whose name contains `ideil` (so both apps' caches and identifiers) in eight folders of
`~/Library` (Caches, Application Support, Preferences, WebKit, HTTPStorages, Cookies, Containers,
Saved Application State): path, kind, size, modification time and SHA-256. `compare` at the end fails
and names every added, removed or changed path. It only reads and prints paths, never contents. Its
self-test (stage `home-guard-selftest`) plants a write, an edit and a removal in a fake home and
requires each to fail. Separately, each shard of the stub suite runs under a throwaway home that must
stay empty (`scripts/home-leak-check.sh`), and with a `TMPDIR` of its own that must hold no
`ideil-<digits>-<digits>` folder (`Ideil.Rt.IO.createTempDir`'s) and no private folder of a re-check
(`ideil-check-<pid>-<digits>-<digits>`) when the shard ends (the gate's `stub-suite` step). A Lean
test main keeps its trust file and its recovery folder in one scratch folder (`scratchRoot`,
`LeanTests/Support/Check.lean`), and runs its body in `withScratch`, which removes that
folder when the main ends, also after a failed check or an error; the gate's `tmp-leak` step runs the
stub and unit mains on a unit name that names no unit and on a malformed shard, each with a `TMPDIR` of
its own, and fails when one leaves such a folder.

The gate builds every test program that its steps run without building it themselves (`GATE_PROGRAMS`
in `scripts/gate.sh`: `ideil-gui-test` and `ideil-test`; `start-cost` builds the programs it runs)
whatever `--targets` names: a program left from an earlier build would judge the tree it was built
from, not the checkout's. With `--no-build` it refuses to start when Lake would build one of those
programs or of `--targets` again (`lake build --no-build <program>`). That check reads Lake's trace,
the hashes of the program's inputs against those recorded when Lake built it; it does not read the
program file, so a file put in its place by other means passes it. The self-test runs the gate's main
path in a copy of the script with a stand-in toolchain, and reads the programs the main path runs from
`.lake/build/bin` from the script itself.

A process that is killed still leaves its one folder; the settings writer that the settings files' checks kill on purpose runs before the folder is
made. The gate compares only the folders of its own `TMPDIR`s and removes only those; the folders other
runs left in the user's temporary folder are not touched. The same holds for the gate's own tests
(`--test`): each runs with a private `TMPDIR` (`/tmp/<ID>-gate/tmp-test-<n>`), and the `leftovers`
step fails when one of those folders holds a temporary folder or a file of one process, or when a
folder `scripts/gui-drive.sh` recorded is left. The shared per-user temporary folder is not read
(the alternative, a new file there whose process ended, failed a gate at random when another
checkout ran its terminal or crash tests at the same time). The terminal harness gives every
process a test starts a private `TMPDIR` too (`private_tmpdir` in `tests/pty/harness_py.py`: the
test file's folder under `tests/pty/run_par.py`, else the scratch home's `tmp/`), whatever its
settings folder; the one test that unsets `TMPDIR` on purpose (the stderr logs without a
`TMPDIR`, `tests/pty/test_crash.py`) removes what it makes in the shared folder itself.

**Background instances.** With `IDEIL_GUI_BACKGROUND=1`, which `scripts/gui-drive.sh`,
`scripts/reference-shots.sh` and `tests/gui/golden.sh` set, `c/ideil_gui_bg.m` replaces at load time, through
the Objective-C runtime:

- the activation methods of `NSApplication` and `NSRunningApplication` by no-ops, and the two
  methods through which AppKit asks the window server to be in front by its own decision
  (`_activateWithInfo:` and `_activateUnconditionally`: the request at the end of the launch, and its
  retry when a window is ordered in after a refusal) by no-ops that count the request. AppKit makes
  the launch request in every run; when a regular app is frontmost the window server drops it without a
  line, but when the login window is frontmost (the screen locked) it logs `Denying … the right to be
  in front`, and AppKit then keeps the refusal and retries it, so the hidden instance's state differs
  from the usual one. Without the request there is nothing to refuse, and `tests/gui/native_view.sh`
  fails when the system log shows any front request of its program's pid
  (`tests/gui/front_requests.py`);
- the activation policy by Prohibited, always (no Dock tile, no menu bar; an Accessory app started from a
  terminal of the frontmost application is made frontmost for a moment, and the user's keys and the input
  methods then reach it; a watched instance stays Accessory);
- the ordering of a window: before it is ordered in it is made transparent (`alphaValue` 0),
  click-through (`ignoresMouseEvents`) and moved to x, y < -20000, again on every update, with
  AppKit's constraint of a frame to a screen switched off;
- the general pasteboard by a private pasteboard of the process, so a copy in one run never reaches
  another run or the user's clipboard;

and it holds an activity that keeps App Nap off (an inactive app with no visible window would have its
timers coalesced). The window is ordered in, so the GL drawable exists and the app draws, composes and
takes screenshots from its own frame, but it is never on a screen and never key in an active app: keys
typed at the machine go to the active application, which it never is. Scripted input is injected into the
event loop at frame
boundaries and never goes through the window server; shots are read from the offscreen frame. These
hooks are honoured by the test build only; the product build ignores them (`product-build.md`).

**The real-input lock.** Only checks that activate an app, post real input or need a visible
frontmost window take the GUI lock (the directory `ideil-gui.lock` in the temporary folder), through
`scripts/gui-lock.sh run`: the menu-bar
check, the traffic-light, first-click, tap and live-resize checks, `bundle-app.sh --test`'s two
LaunchServices launches, the idle-CPU check (a parked window is occluded and paced differently, so its
idle CPU is not the user's) and any stretch of `scripts/mac-drive.sh`. The holder writes a file inside
the lock
(pid, the pid's start time, a token, worktree, start, reason). A lock whose pid is gone or was reused
is stale and is retaken with a message; a lock is released only by its own `run`, also on Ctrl-C or
kill. `run` inside a `run` with the same token just runs the command. `--wait` bounds the wait (exit
75 when it runs out) and `--waited FILE` records how long it waited.

**The guarded input tool.** `scripts/mac-drive.sh` (with `scripts/mac-drive.js` under JXA) drives
the real app from outside. `IDEIL_PID` is required and names the instance under test; it is refused
unless it is a running process whose executable is a build of this repository or a worktree, the test
bundle, or in the temporary folder. Every key and pointer event is posted to that pid only
(`CGEventPostToPid`), and is refused (exit 3, nothing posted) when the pid is not frontmost, when a
pointer point is not on one of its windows, for a key code off the allow-list (no power, eject, media,
brightness or globe codes; the helper has no system-defined events at all), for Ctrl+Option+Cmd
together, Cmd-Q with Shift, Option or Ctrl, Cmd-Option-Esc, Cmd-Tab, Cmd-Space, Ctrl-Space and
Ctrl-arrows. Text is typed as Unicode key events to the pid. `menu` clicks only IDEiL's own menus,
never the Apple menu or a power or session item. Accessibility presses act only on elements of the
pinned pid. `selftest` prints the events the helpers would post and checks the refusals without
posting anything. One verb, `edgedrag`, posts through the HID event stream because a window resize
starts only for a press that comes through the window server; it runs only under the GUI lock, after
two seconds without mouse or keyboard use, while the pinned pid is frontmost and its window topmost
at the press, for at most ten seconds, with no key ever, and it releases the button and puts the
pointer back on every exit path. Presses that must take AppKit's own event path into IDEiL's GL view
are injected inside the process (`IDEIL_GUI_INJECT=<file>`, `c/ideil_gui_inject.m`, verb `itap`):
they are posted into the app's own queue, never to the system.

**The stale-binary guard.** The drivers refuse a binary that is not the content of a fresh build of
the checkout (`scripts/fresh-binary.sh`: Lake's trace for a build's binary; the normalised hash of a
fresh GUI build for a copy; the bundle's source and output manifests for a bundle's program). A fresh
verdict is cached under a key of every source the build can read that `git diff` does not report: the
commit and the diff, the content of untracked Lean, C and Objective-C sources and of ignored ones at
the checkout's top and in the folders that hold its tracked sources, outside the `.lake` folders, the
content of files the index marks assume-unchanged or skip-worktree, and per package of
`.lake/packages` its revision, diff, untracked sources and marked files. Its self-test
changes each of these in a scratch repository and requires a new key.

**No Apple Events from test instances.** The checks that start a real visible instance
(`tests/gui/mac_tap_check.sh`, `tests/gui/mac_lights_check.sh`, `tests/gui/first_click_check.sh`)
build `c/ideil_aeguard.c` into a dynamic library and start the instance with it inserted. It
interposes `AESendMessage`: every Apple Event the process would send is logged with its class, id and
a backtrace, and refused, so a request of a test instance to shut down, restart, log out or sleep never
reaches
the login window. IDEiL's own code sends no Apple Event; it only handles the open-documents event.

**Watch mode, the user's toggle.** `bash scripts/watch.sh on [--suite NAME]` shows one scripted GUI
suite (`gui-smoke` by default; `app-flows`, `gui-regress`, `golden`, `docs-shots`) on the display while
every other suite stays hidden and parallel; `off` and `status` do what they say. It is off by default
and is the user's switch: test tooling honours it and never changes it. The state is one file,
`<git common dir>/ideil-watch` (shared by the repository's worktrees, outside every tracked tree and
the watched home folders); `IDEIL_WATCH=on|off` overrides it for one run. One watched run at a time,
machine-wide: the slot (the directory `ideil-watch.slot` in the temporary folder) is claimed without
waiting, and a runner that finds it
taken runs its suite hidden and says `watch slot busy`. A watched flow is a background instance whose
windows `c/ideil_gui_watch.m` leaves where AppKit puts them instead of parking them: still never
active, click-through, private pasteboard, raised once without taking focus (not at all once another
app was brought to the front, `IDEIL_WATCH_NORAISE=1`), with a one-line caption in a click-through
panel. Each watched flow takes the GUI lock without waiting and only when nobody else wants it;
otherwise that flow runs hidden. `IDEIL_WATCH_PACE_MS` (default 400) adds idle time after each `shot`
and `expect` step and before `quit`, points at which the script has already waited for its state, so
no step changes. With the toggle off, a suite's only extra step is one `watch.sh want` call that
prints nothing.

### Running in parallel

- **Per-run names.** Every flow, test and lane makes its own work directory, configuration and
  settings files (`mktemp`), and output folders carry the checkout's name. Shot names are unique
  across `tests/gui/*.txt`. The in-process blueprint and docs servers pick a port from the hash of
  their root and fall back to a free one.
- **`scripts/par.py`** runs a job list on N workers (`IDEIL_TEST_JOBS`, default min(8, cores / 3)),
  each job in its own process group with its own log, results printed in list order; `--first`
  starts the longest jobs first. While the 1-minute load average is above the core count it allows
  fewer jobs (N × cores / load, at least 2), re-read before each start. Before starting a job it
  takes one of `IDEIL_TEST_SLOTS` machine-wide slots (default cores / 2): an exclusive `flock` on
  one of the files `ideil-test-slots/slot-<k>` in the temporary folder, held by `par.py`, shared by every
  runner of every checkout and
  released by the kernel if a runner dies; coordinators take none, so nothing can deadlock. When a
  job's own process exits, every process still in its group gets SIGKILL before the job counts as
  done; on macOS the exit is seen through kqueue before the reap, so the group id cannot have been
  reused. Only that group is signalled, never a process chosen by name (stage `par-selftest`).
- **The suites as jobs.** `scripts/gui-smoke.sh` and `scripts/gui-regress.sh` run each flow as a
  job; `tests/pty/run_par.py` shards the pty suite longest-first onto the lightest shard, by the
  weights of a durations file (deterministic for a given file and N), keeping class fixtures and the
  Mathlib tests in one group
  each, and prints unittest's lines as the serial run does; `tests/engine/run.sh` runs its sections
  as lanes, then a `post` lane that reads the others' outputs; `scripts/qa.sh` builds first, one
  target after another, then runs its test stages through `par.py`. `--serial` is kept everywhere.
- **A build runs no checks.** The checks that elaborate the text of a user's file are units of the
  stub suite too (`LeanTests/Support/Header.lean`). The test program imports the modules that such a
  file imports and calls the checks as compiled code, so the shards share them out like all others,
  one of them can be picked by name, and a build only checks types. In a `run_cmd` of the test module
  the same checks ran in the interpreter, again at each change of a module below it, and before any
  other work of that build could go on. `scripts/gen-registry.py --check` refuses a `run_cmd` in a
  test module, a function of such checks without a unit, and such a unit without its line in
  `LeanTests/StubUnits.lean`: a build that passes says nothing about these checks, and the gate's
  step `stub-suite` runs them every time.
- **What stays serial**, and why: the locked tail (activation, accessibility, LaunchServices
  launches, the visible window's idle CPU); golden's two math runs (the second shows the settings the
  first leaves); the engine lanes that build or import Mathlib twice; the Mathlib pty tests (one
  Mathlib process per run); `tests/pty/test_crash.py`, a serial pass after the shards so its signals
  and aborting fixtures never compete with them; `scripts/mathlib-check.sh` under its own lock.
- **A pass on a retry is green only for a timing-bound check.** A pty test, an engine lane, a GUI
  flow, a test binary's stage or an acceptance check that fails beside other work runs once more alone,
  through one rule (`scripts/retry_rule.py`: the shell runners hand it par.py's job list and summary,
  the pty runner calls its verdict). When the retry passes, the result is RETRIED, a counted pass, only
  when every check that failed the first time is a row of `scripts/timing-bound.txt` (runner, check
  glob, reason: the check asserts only a time, CPU or memory bound, and a test that also checks a state
  is split so that the bound is a test of its own); otherwise it is FLAKY, a failure of the stage and the
  run with the first log kept and named. A first run that crashed, was killed by a signal, timed out or
  ended with another status than the runner's "checks failed" one (`--fail-codes`, default 1) is never
  RETRIED, whatever `FAIL` lines it printed: the job itself is then among its failed checks. In the pty
  runner a listed test is RETRIED only when its first run's word is FAIL and each failure in it starts
  with `load_bound`'s words (`time bound exceeded: `): an error, a dead shard or another assertion is
  FLAKY. A failed subtest makes its test FAIL (or ERROR) in the pty runner, as in the serial run, and a
  later failure of the same test is added to its record, never put in its place, so a state check that
  failed in a subtest still counts when a bound fails after it. A retry that fails again fails. Only the
  checks that were retried before are retried; the retry is kept for the others because it tells a
  flaky check (an intermittent defect, to be found) from a broken one. A per-runner allow-list of
  retried checks was rejected for one list with a reason per row, read by every runner.
- **Result stamps.** `scripts/tree-stamp.sh` keys a pass on a hash of the working tree's content
  (tracked and untracked files written as a git tree through a scratch index) and of the built
  binaries the checks run, so `accept.sh` and `mac-smoke.sh` do not run a check that already passed on
  exactly this tree.

### The toolchain of the suites

`scripts/env.sh`, sourced by `home-isolate.sh`, reads the checkout's `lean-toolchain`, finds that
toolchain in `$ELAN_HOME/toolchains` by name without asking elan, and puts its `bin` first on `PATH`,
elan's proxies after it (`home_isolate.pin_toolchain` is the Python twin). A bare `lean` or `lake` is
therefore IDEiL's toolchain wherever a suite runs, and so is the `lean` the app under test finds on
`PATH` for a project without `lean-toolchain`. A fixture on another toolchain names it in its own
`lean-toolchain` and is run by full path or through elan's proxy by its folder; a test skips, naming
the toolchain, when it is not installed (`ideil_toolchain_dir`, `home_isolate.toolchain_dir`). The
variables are `IDEIL_SUITE_TOOLCHAIN` and `IDEIL_SUITE_TOOLCHAIN_DIR`, not `IDEIL_TOOLCHAIN`, which the
product reads for its checkers' folder; exporting `ELAN_TOOLCHAIN` for every suite was rejected because
it would override every fixture's own `lean-toolchain`. The product resolves toolchains by folder
(`Ideil.Rt.sysroot`, `Ideil.Project.binDir`) and is not affected.

`scripts/toolchain-suites-check.py` (stage `toolchain-suites`) fails, statically over `tests/` and
`scripts/`, on a bare `lean` or `lake` in a file that does not go through the set-up or that runs under
a scratch HOME (such a file runs `"$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake"` by its full path, a stage
runner's or `bash -c`'s command included), a bare `elan`
other than `elan --version`, elan's proxies put ahead of the pinned toolchain, a fixture Lake project
without a `lean-toolchain`, and a script that writes a lakefile but no `lean-toolchain`; it probes the
set-up under a fake elan whose default is another toolchain. `scripts/elan-default-check.sh` (an
`accept.sh` row) runs `qa.sh --quick` and the engine suite under a scratch `ELAN_HOME` whose default is
another installed toolchain, with the real toolchains linked in read-only folders, and fails if
anything under the real `ELAN_HOME` changed.

### Workspace trust of the suites

IDEiL starts no program in an opened folder before it is trusted (`workspace-trust.md`), so every app a
suite starts would stop at the trust prompt unless the suite names a trust file. The set-up every
launching script goes through sets it: `home-isolate.sh` and `home_isolate.trust()` export
`IDEIL_TRUST=<scratch home>/.ideil-suite-trust` unless the caller named one, a file that trusts the
fixture roots (the system's temporary folder, `$TMPDIR` and the checkout under test, each by its real
path); the Lean test mains
set `Trust.override` to such a file in the main's scratch folder (`trustFixtureRoots` in
`LeanTests/Support/Check.lean`), so an in-process check never reads or writes the user's trust file. A
test of trust itself names its own file (an empty one for a restricted folder). It is never "trust
everything", and never a folder outside the temporary folders and the code under test.
`scripts/trust-suites-check.py` (stage `trust-suites`) counts every script that starts `ideil`,
`ideil-gui` or the bundled app and every Lean test main, and fails naming each that does not go
through the set-up. The check is static because a launch without a trust file would only show in a
hidden instance as a timeout.

### The scripted GUI harness: expect, probe, web

The reference runner copies the step file and collects images in a private folder for each
launch. Each shot uses a file name without a directory. The runner publishes the images only
after a successful process exit, the full count of successful expectations, and a log entry
from the real driver at the final `quit` step. A timeout fails the run. The collector tests
these conditions with `bash scripts/reference-shots.sh --selftest` and no GUI process.
The smoke log records the script name and expectation count for a completed reference run.

The app reads a step script from `IDEIL_GUI_SCRIPT` (`IdeilGui/Script.lean`); the step language is
listed in the manual. Three steps assert or act inside pages without any new input path:

- `expect [ms] <key…> <op> <pattern>` waits (default 10 s) until the probe `key` satisfies `op`
  (`~` contains, `!~`, `=`, `!=`; both sides trimmed for `=`); otherwise the app prints
  `ideil-gui script: expect failed (step n, ms): … got: <value>` and exits 3. It is evaluated only in
  a frame in which no script event was injected, so it sees the state after the steps before it.
  Waiting for a state replaces most fixed `wait`s.
- `probe <key…>` prints the value.
- `web <id> <verb> [arg]` acts inside web tab `id`'s page as JavaScript evaluated in its `WKWebView`
  (`click`, `clicktext`, `type`, `key`, `scroll`, `eval`), or as a native verb on its window
  (`find`, `button`, `close`).

Probes (`IdeilGui/Probe.lean`) read the state and the composed screen of the last presented frame,
which the shell keeps in two references; a normal run does no work for them. The module's docstring
lists every probe key. Three read an open dialog: `overlay` (its title and buttons), `quit-discard`
(the Tab presses from the selected button to the one that quits without a save) and `dialogrows`
(the body lines the box shows, as the GUI draws them, so a flow such as
`tests/gui/quit_names_apart.txt` sees where a long name is cut). Page queries
(`IdeilGui/WebTest.lean`) go through `c/ideil_gui_webtest.m`, and the answer returns on the web event
queue, filtered out of the reducer's events; a waiting `expect page` asks again every 150 ms. A state
dump file per frame was rejected (I/O every frame and a parser in the shell); synthesized key events
into the web view were rejected because key routing into WebKit depends on window focus, which a
background instance does not have. JavaScript clicks follow the same navigation path as real clicks.
`scripts/gui-flow-check.py` keeps flows honest from their text (`gates.md`).

### Golden images

`tests/gui/golden.sh` drives fixed chrome states (`tests/gui/golden_*mouse.txt`, among them an input
method's composition at the caret, and `tests/gui/golden_pane_math.txt`), each shot preceded by an `expect` for the state it shows, so a golden
never compares a frame still being drawn. The fixture is copied to a fixed path, so the side bar's
root, the command centre and the status bar's path are the same in every run and need no mask.
`tests/gui/golden_cmp.py` stores goldens at point resolution (the Retina shot averaged over 2 × 2
pixels), which also removes most sub-pixel antialiasing noise. Two pixels match when every channel is
within ±8; a shot passes when at most 0.5 % of the unmasked pixels differ in the whole image and in
every 64 × 64 point tile (a tile needs 20 differing pixels to fail), so a change confined to a small
region is not diluted by the rest of the window. Masks are rectangles in points or named targets;
the status card and the text cursor are masked. On failure a diff image shows differing pixels in
magenta and masks in blue. Rejected: full-resolution images (four times the size, sensitive to glyph
placement), perceptual metrics (more code for a deterministic renderer), masking the folder name
(a mask hides regressions in its region). Switching the editor font on the same cell grid
(`GOLDEN_ENV=IDEIL_GUI_FONT=/System/Library/Fonts/SFNSMono.ttf`) must make the comparison fail.

### Fuzzing

`ideil-fuzz` (`LeanTests/FuzzMain.lean`, targets in `LeanTests/Fuzz/`) feeds the code that reads
outside input random inputs and checks each against an oracle; the manual's "Fuzzing" section lists
the kinds of oracle. The design choices:

- **Inputs are byte strings.** A target that needs parameters reads them from the input's first
  bytes, zero past the end, so every byte string is an input of every target, one shrinker (chunk
  deletion, then byte simplification) and one fixture format serve all of them, and no generator
  library enters the test build. A change to how a target reads its bytes invalidates its stored
  cases.
- **Panics are caught in the process**: an out-of-range index prints on Lean's standard error and
  continues with a default value, so the harness points that stream at a buffer around each check.
- **A fixed count at a fixed seed in the gate** (`--seed 7 --count 2000` in `scripts/qa.sh`), so the
  stage sees the same inputs on a quiet and a loaded machine and a failure reproduces from the log.
  `scripts/fuzz-long.sh` runs fresh random seeds with inputs four times as long for a given time
  (600 s by default) and prints every seed.
- **Found inputs** of the gate go to the log folder, never into the tree; the long run writes
  shrunk cases to `tests/fixtures/fuzz/<target>/`, where they are reviewed before they are kept.
  Every run replays the stored cases first. A case named `open-<hash>.bin` is a known defect: it is
  replayed and reported but does not fail the run, and its target's `knownOpen` predicate counts the
  random inputs that show it.
- **Extreme inputs** (deep nesting, a megabyte of one delimiter, very many terminal parameters) run
  once each with generous time limits: they catch a stack overflow (the process dies, the stage
  fails) and a scan gone quadratic, without failing on a loaded machine.
- A target whose oracle refuses most random inputs before its real check states which inputs reach
  the check and the smallest share that must (`Target.reaches`, `Target.minReachPct`), so a
  generator that drifts away from the grammar cannot pass by testing nothing.

### Timing checks that are load-proof

- A check that bounds the time of IDEiL's own work measures the test process's CPU time
  (`LeanTests/Support/Timing.lean`, from `ps -o cputime=`), or a wall time against a reference measured in
  the same run (the large-file units, `LeanTests/LargeFileKeys.lean`); either way it is a timing unit.
- A unit whose function's last name component contains `timing` runs in a timing stage of its own,
  one unit after the other, under the machine-wide timing lock (`ideil-timing.lock` in the temporary folder)
  (`LeanTests/Support/Units.lean`). When one of its checks fails while the 1-minute load average is
  above `IDEIL_TIMING_MAX_LOAD` (default: the core count), or without the lock, the unit runs once
  more; failing again so, each failed check is reported `NOT COMPARABLE` instead of failed. At or
  below that load under the lock, a failure fails the gate. The same rule applies wherever the unit
  runs.
- A timing unit gets a measured time only as a `Span` (`LeanTests/Support/Timing.lean`: `Stamp.now`
  and `Stamp.span`, `timeOf`, `timeOfPure`, `timed`, `timedPure`, `cpuNow`). Its value is private to
  that module: a test can add, subtract (a span less a longer one is no time), scale, share out over
  runs and sum spans, take their median, a percentile, the least or the largest; each result is a
  `Span` again. A span shows only as a `SpanText` (`msText`, `usText`, `msFloatText` and the like:
  its value rounded to three significant digits), and a `SpanText` goes only into a `Note` (`note!`,
  an interpolated string; `++`; a `String`), which goes only to a check's detail (`checkNote`, a
  bound's `detail`) or to standard output (`say`, which returns nothing). Each of `Span`, `Stamp`,
  `SpanText` and `Note` is the carrier of an `opaque` constant (`NonemptyType`, as Lean's `ST.Ref`):
  it has no constructor, no field, no recursor and no `casesOn`, and the kernel cannot unfold it. The
  maps between a value and its number or string are private `opaque` constants of the support module,
  compiled as the identity (`implemented_by` an `unsafeCast`). **What the types guarantee:** outside
  the support module no expression whose value depends on a measured time has a type a program can
  inspect (a `Bool`, a `Nat`, a `String`), except through the support module's comparisons. A
  comparison of a span, of its text, of a note, or of any value made from them (a difference, the
  largest of two, a share over runs) does not compile, whatever the operations before it; and no
  instance written outside the module can decide anything about one: a derived instance (`deriving
  instance Ord`, `DecidableEq`, `Hashable`, `BEq`, `Repr`, `ToString`, `Inhabited`, `Nonempty`,
  `TypeName`, `ToExpr`, `ToJson` for any of the four) fails, because the handler looks through the definition and
  finds no instance of the carrier; `cases`, `match`, a structure update and `Subsingleton` by `rfl`
  do not elaborate; a decision made with `Classical.propDecidable` does not compile to code; `decide`
  and `rfl` cannot reduce the carrier. Only the support module compares: `boundCheck` (one bound),
  `boundCheckAll` (many rows as one check), `Measured.report` (a record's bounds and its slow-run
  bounds), `loadBoundTime` (a latency bound outside the timing stages), `floorCheck` (the floor of a
  wait, an ordinary check: load only lengthens a wait). **What the types do not cover** is code that names a private constant of the support module (by
  its mangled name, from an `elab`) and code the compiler takes from something else than the Lean it
  reads (`unsafe`, `unsafeCast`, `ptrAddrUnsafe`, an `implemented_by`, `extern` or `csimp`
  declaration), which reaches a carrier's value past its type: the clock rule on the built environment
  below refuses both. A failed bound is named
  `time bound exceeded: <name>`, as the terminal suite's `load_bound` words it, and a state of the
  same run (a count, a cursor, a text) is an ordinary check of its own; a bound on a count or a size
  goes through `countBound`. `measureTwice` and `measureTries` measure again while a bound of the last
  try failed; a state holds only when it held in every try. So the retry rule decides on the checks
  themselves: a failed `unit-timing` or `gui-timing` stage is RETRIED only when every failed check of
  its first run carries that prefix (`scripts/timing-bound.txt`), never by the stage's name. Deciding
  by a list of stage names was rejected: a state check of a timing unit that failed once passed on
  its retry.
- **The clock rule on the built environment** (`lake exe ideil-reach clocks`,
  `LeanTests/Reach/Clocks.lean`, in the reach stage of `scripts/gate.sh` and `scripts/qa.sh`, its plants
  first: `ideil-reach clocks-selftest`) is the check that decides. It imports the environment `lake
  build` wrote for each test program's root (each in a process of its own, since each declares `main`)
  and, together, the test modules no root imports; then it reads every constant that a module of
  `LeanTests` other than `LeanTests.Support.Timing` declares: the declarations written in the source and
  every one the elaborator made from them (a `where` helper, a matcher, a lambda, the unsafe twin of a
  `partial def`, a declaration a macro or an `elab` made, a command elaborated from a string literal).
  So no macro, `elab`, string or alias hides a use. Each finding is named by the declaration of the
  source that holds the constant (`World.owners`). Its rules:
  * **private**: no constant refers to a private constant of the support module
    (`_private.LeanTests.Support.Timing.0.…`). The coercion from `String` to `Note` unfolds to the public
    `Note.ofString`, so a note made from a string names none.
  * **native**: no constant is `unsafe`, carries `implemented_by`, `extern` or `csimp` data (a `csimp`
    replacement a test module declares, whatever constant it replaces), or refers to `unsafeCast`,
    `ptrAddrUnsafe`, `lcProof`, `unsafeIO`, `unsafeBaseIO`, `unsafeEIO` or an evaluator of `Lean` (every
    constant of the toolchain under `Lean` named `evalConst`, `evalConstCheck`, `evalExpr`, `evalExpr'`,
    `evalDecl` or `evalTerm`), unless `scripts/native-allow.txt` names the module; then no constant of
    that module refers to a constant whose type names `Span`, `Stamp`, `SpanText` or `Note`, and none of
    its native code takes a type as a parameter (`overAnyType`: a measured time could instantiate it
    from another module). The one code
    Lean makes unsafe by itself in a test module, the run-time constructor index of an inductive type of
    that module (`I.ctorIdx._impl`, `fun x => getObjTagNat x`, referring to nothing else), is not a
    finding. A row whose module holds no native code is stale.
  * **instance**: no constant's type is an instance of a class (any class an imported module declares)
    for one of the four types, a local instance too.
  * **clock**: no constant refers to a clock source unless `scripts/clock-allow.txt` names its
    declaration (file and fully qualified name) with the reason.
  * **timer**: no constant refers to a timer source (a sleep, a timer, an observer of a task's end:
    `IO.sleep`, `dbgSleep`, libuv's timers, `IO.hasFinished`, `IO.getTaskState`, `IO.waitAny`) unless
    `scripts/clock-allow.txt` names its declaration. A sleep in a task beside the work is a timer without
    a clock read (the task sets a flag after the sleep; the test reads the flag after the work), and so is
    a task that only spins, raced against the work with an observer, so every such reference outside the
    support module is named and its reason read. A row that names no declaration with a clock or a timer
    is stale.
  * **record**: each row records, in its fourth column, the clock and timer sources that its
    declaration refers to and how many times (`<source>*<count>`, by name, summed over every constant
    the declaration holds: `refCounts`, `refsOf`), and the rule fails when the record and the
    declaration differ. So a new reference in a declaration that has a row (to a clock or a sleep, or
    a call of code that reaches one), or one taken away, is reported until the declaration is read
    again and `lake exe ideil-reach clocks --record` writes the column. The record counts
    references, not how many times they run: a reference that a change makes run more often (in a
    loop) is not reported. A reference is counted where the
    declaration's value names the source; a use outside the value (an `implemented_by` target)
    counts one. The alternative of a row per reference was rejected: a row is the unit a reviewer
    reads, and its reason says what the declaration takes from all of its sources.
  The clock sources come from the environment, not from a list of names: they are every constant, of
  the toolchain and of IDEiL alike, from which a clock primitive is reachable through values
  (`ClockSources.of`, `reachingFrom`), whatever its name and whatever its type gives back, and the
  timer sources are the same for the timer primitives. The search stops at the test modules (each test
  helper has a row of its own) and at two exclusions, each with its reason (`exclusions`:
  `Recovery.storedHostIdWhy`, whose pause spaces its tries for a lock and whose count of tries is a time
  limit of about 0.2 s that matters only while another process holds the lock; it gives back an id or
  why none is kept, never a reading; `Rt.IO.writeDurable`, whose clock only names its own temporary
  file).
  The primitives are a short list. The clock primitives are the constants bound to the C functions that
  read a clock and give the reading back (the toolchain's `lean_io_mono_ms_now`,
  `lean_io_mono_nanos_now`, `lean_get_current_time`, `lean_io_get_num_heartbeats`, `lean_io_timeit`,
  `lean_uv_hrtime`, `lean_uv_uptime`, `lean_uv_getrusage`; IDEiL's `ideil_sys_mono_ns`,
  `ideil_proc_start_us`, `ideil_proc_sample` and `ideil_native_stamps`), the fields of a toolchain
  structure whose type is a file time (`IO.FS.Metadata.accessed`, `modified`) and IDEiL's fields of a
  file time (`Rt.IO.Stat.mtimeSec`, `mtimeNsec`). The timer primitives are the constants bound to
  `lean_dbg_sleep` and libuv's timer functions, to the observers of a task's end
  (`lean_io_get_task_state`, `lean_io_wait_any`) and to IDEiL's wait with a time limit
  (`ideil_pty_poll`). The C functions were found by a call graph of the native code: `objdump -d -r` of
  the toolchain's `lib/lean/libleanrt.a`, `lib/lean/libleancpp.a` and `lib/libuv.a` and of the objects
  built from `c/`, the calls read from the branch and page relocations, and every exported function from
  which a clock of the system (`clock_gettime`, `mach_absolute_time`, `gettimeofday`, `std::chrono`
  `now`, `uv_hrtime`, `uv_uptime`, `getrusage`, `proc_pidinfo`, `stat`) or a timed wait (`usleep`,
  `nanosleep`, `poll`, `kevent`, `pthread_cond_timedwait`, `alarm`) is reachable, each read; kept are
  those that give a reading or a wait's outcome back: a native wait is kept only when its outcome
  (whether it ended by its time limit) is given back to the caller. Not kept: `lean_task_get` and
  `lean_io_wait` (they bound a wait of their own), `ideil_gui_begin` and `ideil_gui_init` (a stamp kept
  for the frame trace), `ideil_sig_install` and `ideil_term_enable_raw` (a handler that waits at the
  process's exit), `ideil_gui_pace_wait` (the frame's pace: it gives nothing back; the GUI's frame
  loop is a source already, through its own `IO.monoMsNow`). The graph does not see a reading that one function keeps in memory and another gives back:
  `ideil_native_stamps` (the event queue's stamps) is listed by hand for that reason. So
  `Std.Time.Timestamp.since`, `Std.Async.System.getHighResolutionTime` and `getUpTime`,
  `Std.Async.Sleep.mk` and `wait`, a wait of the product that gives back a `Bool`, an `Option` or a
  structure (`Rt.IO.runUngated`, `Embedded.waitIdle`, `AutoBlueprint.waitFor`), the GUI's frame loop
  and a file's identity (`Rt.IO.Stat.fileId`, which holds its modification time) are sources: a test
  declaration that refers to one has a row (305 of the 418 rows say which code their declaration
  reaches a clock or a timer through). The self-test requires every symbol to be bound in its environment (which imports `Std.Time` and
  libuv's modules), so a renamed runtime function fails it. Its plants, each compiled into a module of
  its own in a scratch folder, never part of the suite (`LeanTests/Reach/ClockPlants.lean`): a private
  constant of the support module named by its mangled name in an `elab`; an `unsafe` def and an
  `implemented_by` elaborated from string literals; an `extern`, a hand-written `_unsafe_rec` twin, a
  `csimp` replacement, an evaluation; an instance and a local instance for the measured types; a clock
  behind a name, inside an interpolated string, through a macro, `Std.Time`'s wall clock, the runtime's
  clock, the heartbeats, libuv's clock, `Recovery.procStart`; a file's modification time; a sleeping
  task as a timer; a listed module that names a measured time; the toolchain's wrappers that the
  reachability finds (`Timestamp.since`, `getHighResolutionTime`, `getUpTime`, `Sleep.mk` and `wait`),
  a product wait whose result is no number, the native view's event times, a private declaration, an
  instance that Lean names, a race of a spinning task against the work (`IO.hasFinished`,
  `IO.waitAny`), native code over any type in a listed module; a second reference to a clock in a
  declaration whose row records one; a stale row of each list. Each must be reported, and a control module (the measuring functions, a bound, a note from a string, `note!`, the
  waits, a `partial def`, an inductive type with data, a `where` helper) must give nothing.
- **The text rule** (`scripts/retry_rule.py`, `lean_clocks_outside_support`, in its self-test and so in
  every gate) is the fast first line over the source text, with string literals (raw ones too) and
  comments blanked. It refuses, in a def outside the support module, a clock read that the
  `clock-allow.txt` row does not cover (`IO.monoMsNow` and the toolchain's and IDEiL's clocks by name, a
  process that prints the time, `cmd := "date"`, a file's `modified.sec`, a loop that counts its sleeps on
  one line); in every def a timing unit reaches, any clock read, row or not (the environment rule does
  not hold this one); the support module's random bit used other than bound to a name; a span text made
  a string to compare or parse; a recursor or a cast that opens a span; a derived or written instance
  whose header names one of the four types (except the guarded derive the build must refuse,
  `LeanTests/OpaqueTimes.lean`); and `unsafe`, `implemented_by` or `extern` outside the files of
  `native-allow.txt`. Whether a row of either list is stale is the environment rule's to say: the text
  sees fewer clocks. The self-test also requires the reach stages of `scripts/gate.sh` and `scripts/qa.sh`
  to run `ideil-reach clocks-selftest` and `ideil-reach clocks`. The comparisons of a span, of its text
  and of a note are `LeanTests/OpaqueTimes.lean`'s `#check_failure` lines, which fail the build if one
  elaborates; beside each, the same term on a number that is not a time elaborates. The derived
  instances of the four types, `cases` on a span, and a classical decision are under `#guard_msgs`,
  which fails the build unless the command gives its error. A wait's outcome as a `Bool` (`let ok ←
  waitUntil …`) is a `#check_failure` too.
- **What the clock rules do not cover.** What another program does: a test that starts a process (a
  shell, `date`, the product, `lean`) gets whatever that process prints, a time too (the text rule finds
  the one exact form `cmd := "date"`), and the time of a whole process can be measured from outside it.
  What a test reads back from a file it wrote, from its own output or from a log. A count the test keeps
  itself (how often its wait's condition was asked, how many times a loop ran, or a counter that a task
  increments while the work runs and that the test reads after it, with no observer of the task's end).
  A flag that a task sets after its work, a channel's `tryRecv` or a child's `tryWait`, read as the
  signal of a race between the work and a spinning task: none of them observes a task's end or reads a
  clock, so the rule does not see such a race.
  A wait of the support module used as a timer (the work in a task, `waitUntil`, then the state read),
  which is the documented form of a wait for a state: a slow machine makes it fail as an ordinary check,
  never retried. What a declaration that `clock-allow.txt` names takes from a source that its row
  records: the record names each source and counts the references, but not what the declaration does
  with a source's result, so a time limit that it sets on a wait of the product is read in the row's
  reason, not found (the known limits below). A check callback of the test's own handed to a
  bound, to `checkNote` or to `waitCheck`, or whether `measureTwice` retried. A polymorphic function
  outside `LeanTests` compiled from unsafe code (the toolchain's safe functions are parametric; IDEiL's
  native code is the reach gate's). A clock reading that native code keeps in memory and another
  function gives back, when it is not listed by hand, and a wait that native code makes through
  Objective-C messages: the call graph does not see them. The objects of `c/` that import a clock, a
  timed wait or a selector of a time (33 of them, by `scripts/c-symbols.txt`) were read once, by the
  call graph and by hand, not by a check that a new import or export of them must pass. The window's
  event poll (`ideil_gui_poll_events`) gives nothing back: the events it takes reach Lean through the
  event queue, whose arrival times are a listed source (`ideil_native_stamps`). Each takes a deliberate step that a review sees; the types and the rules refuse the accidental
  bound in an ordinary check.
- **The start of a test program computes nothing** (`tests/build/start_cost.sh`, the `start-cost` stage of
  `scripts/qa.sh` and step of `scripts/gate.sh`). A constant without parameters in a test module (`def x : T :=
  <a search over generated cases>`) is computed when the program starts, before `main`, at every start; a unit
  that starts its own program many times (`LeanTests/SharedSettingsFolder.lean`, about a hundred starts) then
  pays it each time. Such a value is a function of `()` that its check calls (`QuitRuleChecks.drawnApartProperty
  ()`), so the same work runs once, inside the check. The stage starts `ideil-test` and `ideil-gui-test` with
  one small unit selected and bounds the CPU time of each run (user and system, 1 s; a start is under 0.2 s):
  CPU time, because load does not change it, measured from outside the process, because the initializers run
  before any Lean code of a test. Measured on `ideil-gui-test` (M2 Ultra, load average about 15; the median
  of three and of five starts): 18.3 s of CPU time with the quit dialog's three generated-family properties
  computed at start, 0.17 s with every such value a function (what is left, about 0.03 s, is spread over the
  modules); `SharedSettingsFolder.run`, alone, 482 s with the first and 4.7 s with the second; `ideil-test`
  0.07 s in both. A bound inside a Lean timing unit was rejected: the unit cannot see its own program's start.
- **A test program starts nothing by accident** (`LeanTests/Support/Args.lean`). `--all` runs everything, `--help`
  lists the options and the variables that select a part, and a start that selects nothing, or has an option
  that the program does not know, ends with exit code 2 and one line. A selection by the environment
  (`IDEIL_TEST_UNITS`, `IDEIL_TEST_SHARD`, a variable of one part) counts as one. `LeanTests/ProgramArgs.lean`
  checks the rules, and the `start-cost` stage starts each test program in the three ways.
- **Every bound on a measured time is in the discipline**: no row of `scripts/clock-allow.txt` holds
  one. A test that is not a timing unit and bounds a latency measures it through the support module
  (`timeOf`, `Stamp.now` and `Stamp.elapsed`; `timedPure` for CPU time) and judges it with
  `loadBoundTime` (a ceiling, not comparable above the load limit) or `floorCheck` (the floor of a
  wait, an ordinary check), and the state it waits for is a check of its own: the engine client's
  timeouts, exit waits and stops (`EngineClient`), a lookup under a permit
  (`LookupPermit.sleepUnder`), the control files and `find?` before trust (`ProjectToolchain`), the
  worker that the server reports stopped and the deaf server (`WorkerStop`), Back and the respawn in
  the document pool (`DocumentPool.bridge`, `ExternalProbe.runPool`), the request to a killed file
  worker (`ExternalProbe.run`), the scratchpad's runaways (`Engine.scratchRunawayTests`,
  `scratchRssCapTests`), the generator's Cancel (`SiteGenerator.runs`), the end of a process group
  (`SpawnHygiene.run`) and the worker's preamble (`WorkerPreamble.run`). A bound on the CPU time of
  the test's own work (`timedPure`) is judged with `boundCheck`, as load lengthens a process's CPU
  time little and the limit is far above the time measured: an exploding TeX macro
  (`TexMacrosTest.pureChecks`) and the fuzz program's extreme inputs (`Fuzz.Extreme.run`). A wait
  that its own result says the end of is an ordinary check of that result, not a bound on its time:
  a stream's first batch (`SearchScaleTests.drainChecks`: `pushStreamedShown` says whether the two
  drains or its time limit ended it). A time printed for a reader is measured the
  same way and shown as a `SpanText` (`PixelHitPath.perCall`, `PointLayout.timing`,
  `UndoSteps.undoRedoUs`). A wait for a state goes through `waitUntil` (`WebJumpTrust.stepUntil`),
  or keeps a row as a deadline that decides no check (`FuzzMain.main`: the budget of `--long`). The
  bounds that guarded visible behaviour (an answer "at once", a refusal "at once", a lock taken at once, a request that ends at
  its deadline, the poll's timeout and the pty's write) go through `loadBoundTime` and `floorCheck`
  (`GoalsSlowTail`, `Engine.embeddedScratchGuardTests`, `OtherToolchains.misbehaving` and
  `crashProbe`, `SettingsFiles.reader`, `CodeSiteUi.lock`, `ServeHardening`, `JsonNesting.quick`,
  `PtyT.run`), each with its state checked on its own.
- **Time limits on a probe or a wait** (27 rows of `scripts/clock-allow.txt`, each starting "sets a time
  limit of"): a declaration that gives a process it starts, or a wait of the product's, a time limit of
  its own. A busy machine can hit such a limit; each is written so that the limit fails the check and
  never gives the value that makes it pass: a probe that did not answer is a value of its own that no
  check accepts (`none`), an error, or a wait's outcome that the check requires. A failed start or
  an unexpected exit status of the probed program is treated the same way. The probes:
  `Rt.IO.descendants?` (`pgrep`; `none` on a timeout or a failure, used by every check that reads
  "no descendants" as a fact: `ExternalEngine.leanChildren`, `ExternalProbe.workersOf`,
  `EditorFileRegressions.run`; `Rt.IO.descendants`, which gives a partial list, serves only the
  cleanups that end what they find), `KeptEngines.alive` and `DocumentPool.alive` (`ps`, an error on an
  answer other than "found" or "not found"), the terminal harness's `App.descendants` (`pgrep`, an
  error after 10 s or on a failure) and `test_settings_files.rss_mb` (`ps`, an error when no number
  is read),
  `ExternalProbe.commandOf` (`ps`), `ExternalEngine.leanChildren`,
  `SpawnHygiene.groupPids` and `psField` (`ps`), `WorkerStop.treeRss` (`ps`),
  `ProjectToolchain.childSees` (`env`) and `sh`, `ToolchainSources.run` (`ln -s`),
  `RepoHardening.fixtureGit`, `gitConfig` and `gitInstalled` (`git`), `ExternalProbe.run` (`kill`,
  whose outcome it discards: the check after it reads the processes). The waits for an engine or its
  log: `Engine.sorryActionTests`, `goalWidthTests` and `embeddedScratchGuardTests`,
  `EngineClient.externalTests` and `supervisedTests`, `ExternalEngine.wire`, `HeaderDiags.run`,
  `LakeServerSetup.diagsOf` and `plugins`, `OtherToolchains.crashProbe` and `misbehaving`,
  `SpawnClass.workerChecks`, `WorkerStop.realMissingRoute`. Other waits: `LookupPermit.sleepUnder`
  (a `sleep` under a permit: a check that wants another ending fails on a timeout, and the one that
  wants the timeout reads it as its own value), `SearchScaleTests.drainChecks` (the first batch's
  wait of 20 s: the check's bound of 10 s tells the drains from that limit).
- **Whether a process exists**: the tests ask it through the product's one probe,
  `Ideil.Rt.IO.probeProcess` and `processExists` (`kill(pid, 0)` through `Rt.IO.sysKill`, no process
  started, so no time limit): only "no such process" reads as gone, a refusal for permission reads
  as another user's process, and any other failure, or an id that names no single process (0, or
  past the signed 32-bit range, where `kill` would address a process group), throws;
  `ExternalProbe.running` gives that failure as `none`. The terminal suite's
  `harness_py.pid_exists` is the same probe in Python.
- A latency bound inside a flow of real processes (the engine suite's) goes through
  `loadBoundCheck` (on a condition) or `loadBoundTime` (on a span) with the same rule; the
  functional half of the property is a check of its own, with a wait that does not measure the
  machine.
- The load guard of the timing stage reads the 1-minute load average before and after each attempt
  and uses the larger (`sampledAround`, `attemptLoad`): the average follows the machine's work with
  a delay of about a minute, so a reading after the attempt alone missed a burst that ended during
  it (a bound failed twice at a load of 7.86 read after the attempt, against a limit of 8).
- The support module's waits (`waitUntil`, `waitCheck`) and a terminal scenario's steps are bounded
  by time; 38 waits in test modules are bounded by a count of polls instead (their rows of
  `clock-allow.txt` say so), so a slow machine gives them less time, and each fails as an ordinary
  check. A terminal scenario's alarm is the larger of 90 s and three times its longest `timeout` step:
  the alarm guards against hangs, the steps bound the waits.
- A check that something did not happen is read after a positive event that shows that the decision
  was made, never after a pause, so that load cannot hide a late, wrong start:
  `ExternalEngine.trust` reads the test build's record of starts after the refusal;
  `WorkspaceTrust.bridge` checks the tab after the poll that takes the restart, with no op in flight
  (the bridge starts an engine only from a poll, through an op). Such a check holds only while every
  start it guards is synchronous with the decision: a start that code began later (a task that
  starts an engine some time after the refusal) is not seen. The product's guard is the permit, not a record: a start of a folder's
  code takes a `Permit` (`Ideil/Rt/Permit.lean`), which only `Permit.ask` gives, after the installed
  trust decision allowed that path, and the reach gate holds every start to it. There is no single
  function that records each engine start and refuses one after a refusal recorded for that
  workspace, and `Permit.spawn` does not ask again (`Permit.stillHeld` exists for that).

Two product rules are pinned by these checks. The terminal input decoder keeps a bracketed paste open
until its end marker or 5 s of silence (`Ideil.Term.Input.pasteQuietMs`, `Ideil/Term/Input.lean`), so a
writer that pauses delivers one paste and a terminal that never sends the end marker costs 5 s.
Cancelling a process tree stops each process (SIGSTOP) before listing its children and then kills the
stopped tree (`Ideil.Rt.IO.stopTree`, `killTree`), so no child started meanwhile escapes.

### The generated Mathlib test project

`scripts/mathlib-check.sh` creates its own Lake project (by default `ideil-mathlib-check` in the
temporary folder): a
`lakefile.toml` requiring `mathlib` at the tag that matches IDEiL's toolchain (`v4.36.0`), a
`lean-toolchain` naming that toolchain, then `lake update` and `lake exe cache get`. It writes three
check files of its own (`Check/Basic.lean`, `Check/Heavy.lean`, `Check/Bad.lean`, rewritten every
run) as `lean_lib Check`. For each engine it opens a file, waits for the engine to be idle, checks a
goal at a known position, builds, jumps to the known error in `Check/Bad.lean`, and records
open-to-idle time and memory. A third-party Mathlib project was rejected: few pin exactly IDEiL's
toolchain, its file positions are not known, and running its lakefile (Lean code run by Lake) would
execute a third party's code. `--reuse-preflight` adds the same files to the project
`scripts/preflight.sh` made, append-only.

## Alternatives considered

- **A per-test or per-harness trust file, or toolchain pin.** Rejected for one place per language
  (the scratch-home set-up and the test mains' shared set-up): every new test inherits both without
  knowing about them.
- **Real input for scripted flows.** Rejected: it needs macOS grants and the lock, is timing
  sensitive and cannot read state. Every scripted flow passes as a never-active background instance.
- **Only per-suite worker counts.** Without machine-wide slots several suites each start their own
  workers and the machine saturates, and the timing checks then measure the load; slots divide the
  machine whatever the number of runners.
- **Process-per-input fuzzing with abort on panic.** Rejected: shrinking would be a process per step.

## Measurements

Apple M2 Ultra, 24 cores, 64 GB, November 2026, with other suites running on the machine throughout.
Each suite run alone, serial (`--serial`, visible windows under the lock) against parallel (background
instances, slots):

| suite | serial | parallel |
|---|---|---|
| `scripts/qa.sh` (with pty and docs) | 676 s | 273 s |
| pty suite | 520 s | 119–129 s |
| `tests/engine/run.sh` | 338 s | 120–145 s |
| `scripts/gui-smoke.sh` | 741 s | 68 s |
| `scripts/gui-regress.sh` | 206 s | 70 s |

Same machine and month: on the same code, the parallel run gave the same outcome per test as the
serial run (225 of 225 pty tests, 301 engine checks, the same 179 gui-smoke shot names, identical
gui-regress probe numbers), and the goldens were 0 px in five parallel runs; shots that differed
between runs differed only where two parallel runs also differ from each other (random temporary
folder names on screen, asynchronous state at an unasserted shot). A deliberate breakage in each suite
(an `expect` of a GUI flow, the text renderer for the goldens, an `expect` of a scenario, an expected
engine output line) failed that suite after its retry, with every other check passing.

## What is tested and what is proved

- The tooling's self-tests run as gate stages: `scripts/gui-lock.sh selftest`, `scripts/watch.sh
  selftest`, `scripts/mac-drive.sh selftest`, `scripts/home_guard.py selftest`, `scripts/home_isolate.py
  selftest` (the sweep on a private root, the removal at exit from bash and zsh, the refusal without the
  script's folder), `scripts/retry_rule.py selftest` (a planted check that fails once then passes:
  FLAKY unmarked, RETRIED marked; marked, but its first run killed by a signal, timed out or ended with
  status 2: FLAKY; one that always fails: FAIL; through par.py; and through the pty runner a marked test
  failed by a state check, by a bound and a state check in two subtests, by a state check in a subtest
  and then a bound of the test, or by an exception: FLAKY; and
  the list's pty rows each one test that asserts only through `load_bound`),
  `scripts/crashdump-check.sh selftest`, `tests/build/par_groups.sh` (`par-selftest`),
  `scripts/toolchain-suites-check.py` and `scripts/trust-suites-check.py` with planted cases.
- `LeanTests/ConfigDirectory.lean` (the settings directory rule) and `tests/pty/test_settings_directory.py` (real runs
  with `HOME` and `IDEIL_CONFIG` in two folders: every file lands beside the configuration and `HOME`
  stays empty), `tests/pty/test_nohome.py`.
- `LeanTests/GuiScriptHarness.lean` and `LeanTests/GuiFlowHarness.lean`: the step parser, `expect`,
  probes and page actions.
- `ideil-fuzz`'s self-test (planted bugs in copies of real parsers found and shrunk, a planted panic
  caught, a written case replayed), run in the `fuzz` stage.
- `tests/pty/test_load_bound.py`: the load-bound rule.
- Nothing here is proved in `proofs/`.

## Known limits

- Isolation is by environment: a program that ignores `HOME` and `CFFIXED_USER_HOME` is not
  redirected. Preferences are watched by the home guard, not redirected; the guard runs around
  `accept.sh`, not around every suite, and a person using IDEiL during the run would also trip it.
- The background instance is a test hook of the test build; the real AppKit event routing, activation
  and the visible window are covered only by the checks under the GUI lock and by hand.
- Key routing into a web view's page (Cmd-F reaching the page's find, Cmd-C in the page) is not
  covered by the scripted harness, whose `web` steps use JavaScript; it is covered in the stub where
  it is Lean, and by hand otherwise.
- `expect` patterns lose repeated spaces (the step is split on spaces); answers are cut at 2,000
  characters; an `expect` failure exits the process without the shell's shutdown.
- Goldens are compared only on a Retina display (or with the 2× offscreen frame the launchers set).
- A fuzz target's stored cases lose their meaning when the target reads its bytes differently; the
  replay of an open case that passes is the signal to find it again.
- The `NOT COMPARABLE` verdict means a timing bound was not judged on a loaded machine; it is not a
  pass.
- Fixtures on another toolchain must not use a bare `lake`; this is documented, not checked.
- A time limit that a test declaration sets on a probe or a wait of the product is read in its row's
  reason, not found. The clock rule finds that the declaration refers to code that reaches a clock or
  a timer, and the row's record names that code and how many times the declaration calls it, so a new
  call is reported and the row is read again; it does not find whether the declaration chose the
  limit, nor what it does with the outcome. Two checks would find it, and neither exists: one at each
  call site of a function that takes a time limit (`Rt.IO.runUngated`'s `timeoutMs?`, an engine's
  `waitIdle`, a wait helper's limit), requiring a row that says the limit; and a short product-side
  list of the functions whose results carry no reading (an id, a path, a parsed file), at which
  reachability stops, so that the rows of code reached (305 of 418) are few enough to read one by
  one.
- The stale-binary guard's cache key reads git's view of each tree: an edit in a package folder that
  is not a git checkout, or in a source outside the folders that hold the checkout's tracked sources,
  does not change it. A verdict cached before such an edit is reused; Lake's trace, which the guard
  asks for a new key, still sees the edit.
