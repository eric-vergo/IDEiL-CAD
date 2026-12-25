# Testing the GUI

How the GUI suites drive IDEiL, how a flow is written, and the rules that keep a run from disturbing
the machine it runs on. There are two ways to drive the app, for two jobs:

| | Real input: `scripts/mac-drive.sh` | Scripted: `IDEIL_GUI_SCRIPT` via `scripts/gui-drive.sh` |
|---|---|---|
| use for | checks that need the operating system's own input path | deterministic reproductions, smoke and regression flows |
| input | macOS events posted to the pinned IDEiL process, or posted into its own event queue | `Event`s injected into the app's loop by `IdeilGui/Script.lean` (no OS input) |
| exercises | the whole stack: focus, the native view's key and mouse handling, menus, HiDPI | the reducer, the renderer and the C drawing; not the OS input path |
| capture | `mac-drive.sh shot` = `screencapture -l <window id>` (window frame, title bar, real pixels) | `shot <png>` step = the frame's content area, taken at the end of a frame |
| needs | Accessibility and Screen Recording for the app the shell runs in, and the GUI lock | nothing (a hidden background instance) |

Both captures are at render resolution (Retina 2x: a 1120 x 800 point window is 2240 x 1600 px).

## Permissions

Real input needs three grants for the app the shell runs in (a terminal app, or an editor whose
terminal runs the suites): Automation (System Events), Accessibility and Screen Recording; an app
picks up a new grant after it is restarted. Probe each before a real-input run: `osascript -e 'tell
application "System Events" to name of first process whose frontmost is true'` (Automation),
`osascript -e 'tell application "System Events" to key code 63'` (Accessibility), `screencapture -x
/tmp/ideil-probe.png` (Screen Recording: `could not create image from display` when it is missing).

When a grant is missing, two reduced modes still work:

- **Scripted only** (no Automation or Accessibility): `IDEIL_GUI_SCRIPT` step scripts through
  `gui-drive.sh`, including `menu <Menu> <Item>` and `mouse …` steps, which feed the same `AppMsg` path
  as real events; the real WKWebView; the real terminal editor through the pty harness. No native
  panels, no real pointer.
- **Real input without Screen Recording**: `mac-drive.sh` input plus an in-app shot clock
  (`IDEIL_GUI_SCRIPT` = `wait 1500` / `shot NNNN.png` repeated, with `IDEIL_GUI_SHOT_DIR`): the app
  writes its own window content every 1.5 s with no permission (no title bar, native panels, menus or a
  detached web page's window; those are checked by AX queries, `IDEIL_WEB_TRACE=1`, the settings and
  session files and `ps`). AX menu queries are slow (4–29 s) in clock-driven instances only.
  `mac-menu-check.sh` reports its sidebar step as `SKIP (… grant Screen Recording …)` then.

## Safety: the machine must never shut down, restart, log out or sleep

These rules hold for anyone who runs the suites, and the tools enforce them, so a run cannot end the
developer's session or act on another app:

1. Never run `shutdown`, `halt`, `reboot`, `pmset sleepnow`, `launchctl reboot`, or `osascript` telling
   System Events / Finder / loginwindow to shut down, restart, log out or sleep. Never touch the Apple
   menu, the menu-bar extras, the Dock, Control Centre or loginwindow.
2. `scripts/mac-drive.sh` posts every pointer and key event **to the pinned IDEiL pid only**
   (`CGEventPostToPid`, `IDEIL_PID`), and refuses (exit 3, nothing posted) when that pid is not the
   frontmost application or when a pointer event's point is not on one of its windows (checked at
   event time, front to back).
3. Keys: an allow-list of ordinary key codes (letters, digits, punctuation, Return, Tab, Space,
   Backspace, Esc, F1–F12, Home / End / PgUp / PgDn / Delete, arrows; the four modifiers); refused:
   any other code (power, eject, media, brightness, volume, globe / fn, caps lock), Ctrl+Option+Cmd
   together, Cmd-Q with Shift / Option / Ctrl, Cmd-Option-Esc, Cmd-Tab, Cmd-Space, Ctrl-Space,
   Ctrl-arrows. Text goes as Unicode key events to the pid (no System Events `keystroke`).
4. Event types: only LeftMouseDown / Up / Dragged, RightMouseDown / Up, OtherMouseDown / Up,
   MouseMoved, ScrollWheel and KeyDown / KeyUp, every field set explicitly; no system-defined (NX)
   events, no event taps. `bash scripts/mac-drive.sh selftest` prints what the helpers would post
   (nothing is posted) and checks the refusals: run it and read it before real input.
5. Pointer input into IDEiL's GL view: pid-posted mouse events do not reach it, so presses go
   **in-process**: start the instance with `IDEIL_GUI_INJECT=<file>` and use
   `mac-drive.sh itap <target> <ms> [n]` (`c/ideil_gui_inject.m`: NSEvents posted into the app's own
   queue: AppKit's and the native view's real path, nothing leaves the process). The scripted GUI
   (`mouse click @target`: press and release in one frame) and the stub tests cover the rest.
   `tests/gui/mac_tap_check.sh` also starts its instance with `c/ideil_aeguard.c` (every Apple Event
   the instance would send is logged and refused).
6. AX presses (`AXPress`, `menu <Menu> <Item>`) only on elements of the pinned pid; `menu` refuses the
   Apple menu and any power / session item; `activate` works by pid (never by bundle id: a
   user-launched `/Applications/IDEiL.app` shares it). `axsize <w> <h>` sets the pinned pid's window
   size by AX (no event is posted; 640 × 420 to 6000 × 4000 points). A window resize by mouse in the
   scripted checks is done in-process (`drag`, `anim`, `zoom`, `fullscreen` lines of `IDEIL_GUI_INJECT`,
   `c/ideil_gui_inject3.m`; `tests/gui/live_resize_check.sh`).
7. The global HID tap is not used (`IDEIL_DRIVE_POST=hid` is a guarded override that is not to be
   used), with one exception: `mac-drive.sh edgedrag`, the real resize drag of the flicker recordings
   (`tests/gui/flicker_run.sh`). A press posted to the pid on the window's edge does not start AppKit's
   resize (nothing happens), so this one verb posts through the HID event stream and moves the real
   pointer. Its guards: it refuses outside `gui-lock.sh run` (the lock's token), after mouse or keyboard
   use in the last 2 s (the user's hand), when the pinned pid is not frontmost (checked before every
   event) or when the topmost window of any layer at the press is not the pid's (a banner, a menu or
   another app's window); the path is at most 10 s and 1500 points from the press, mouse events only
   (never a key), the release is posted on every exit path (a `finally` in the helper, and the
   script's EXIT trap when the helper was killed or the shell interrupted; the helper is stopped after
   15 s), and the pointer is put back where it was. `mac-drive.sh selftest` checks the dry run, the
   refusals and the release after an interrupted drag
   (`docs/design/live-resize.md`).
8. A check that drives IDEiL on the display runs only a binary or bundle named on its command line
   that was built to be tested: a build output (`.lake/build/bin`) or the test bundle (`dist/test/`)
   of the checkout the tool itself lies in, or a copy under `/tmp` that lies in no checkout.
   `mac-drive.sh buildpath` decides (`path_rule`), and `tests/gui/flicker_check.sh`,
   `tests/gui/flicker_run.sh`, `scripts/mac-menu-check.sh` and `edgedrag`'s target guard refuse
   anything else: an installed app, the product bundle in a checkout's `dist/` (a person's own IDEiL;
   the acceptance copies it to `/tmp` first), and anything of another checkout. The rule finds the
   checkout a path lies in by its files (`lean-toolchain` and `scripts/mac-drive.sh`), never by a
   folder's name or place, so a clone at any path, a worktree and an exported tree under `/tmp` are
   judged alike.
9. A self-test never starts an app and never posts input: `flicker_check.sh --selftest` (in
   `qa.sh`'s `gate-selftest` stage) only asks `mac-drive.sh buildpath` about paths and runs
   `mac-drive.sh buildpath-selftest`, the rule on planted checkouts; `mac-drive.sh selftest` runs
   every helper as a dry run.

## Parallel suites, background instances and the GUI lock

The design is in `docs/design/testing.md`. `bash scripts/accept.sh` is the whole
acceptance (one build, every lock-free check at once, the short locked tail, the crash-dump check, one
table: "Reading accept.sh" below).

- **Start a gate as an ordinary command of your shell** (in the background if it is long). Never
  under `nohup` (the children inherit an ignored SIGHUP and the pty suite's SIGHUP test fails), and
  never from a shell detached with `&`: zsh runs such a job at a raised nice level, and the engine
  suite's scheduling checks (`ideil-engine-test --spawn-class`, the pool bridge) and the parity
  runner's idle-CPU row then fail with that reason.
- **Scripted runs need no lock.** `gui-drive.sh`, `reference-shots.sh`, `golden.sh` and `docs-shots.sh` start
  the app with `IDEIL_GUI_BACKGROUND=1` (`c/ideil_gui_bg.m`): it never becomes the active or frontmost
  application (NSApplication's activation methods do nothing, AppKit's own front requests are dropped
  before they reach the window server, the policy is Prohibited: no Dock tile, no menu bar), every window is transparent, click-through and parked at x, y < -20000 before it is
  ordered in, the general pasteboard is a private one, App Nap is held off. The scripted steps, shots
  (the offscreen frame), probes, web tabs (WKWebView snapshots) and the in-process servers work as in a
  visible window: every golden 0 px, the same expects and probes. So scripted runs from any number of
  worktrees go side by side, and next to a real-input run, without taking its focus, keys, pasteboard
  or window place. `GUI_FOREGROUND=1` gives a visible, frontmost window (take the lock then).
- **Suites are parallel.** `gui-smoke.sh` (its flows and each `app-flows.sh` flow), `gui-regress.sh` (its
  checks, golden's runs at once), `tests/pty/run_par.py` (the pty suite in shards), `tests/engine/run.sh`
  (lanes) and `qa.sh` (test stages at once) run jobs on `IDEIL_TEST_JOBS` workers (default
  min(8, cores / 3)) through `scripts/par.py`, which ends each job's process group with the job; every
  job also takes one of the **machine-wide test slots** (`IDEIL_TEST_SLOTS`, default cores / 2; an
  `flock` on `/tmp/ideil-test-slots/slot-<k>`, shared by every runner of every worktree). A flow, test,
  lane or check that fails while others run is run once more alone (`scripts/retry_rule.py`, one rule for
  every runner). When that run passes, the result is **RETRIED**, a counted pass, only if the check is
  marked timing-bound in `scripts/timing-bound.txt` (it asserts only a time, CPU or memory bound; each
  row says the quantity) and its first run ended with the runner's "checks failed" status (never after a
  crash, a signal or a timeout); any other check is **FLAKY**, which is not a pass: the stage and the run end non-green,
  the first run's log is kept as `<name>.first.log` and named. A retry that fails again is FAIL. The
  lines: `<runner>: RETRIED: <check> (timing-bound: …; first log …)`, `<runner>: FLAKY: <check> (…)`;
  `qa.sh`'s summary `<stage>=RETRIED(…)` or `<stage>=FLAKY(…)` and `QA PASS (…; retried: …)`; every job has its own temp
  dirs, config, work dir and shot names, one log (`<out>/logs/<flow>.log`,
  `.lake/engine-test-out/par/<lane>.log`, `<log-dir>/shard-<k>.log`). `--serial` (and
  `gui-smoke.sh --foreground`, `qa.sh --serial`, `tests/engine/run.sh --serial`,
  `python3 -m unittest discover -s tests/pty -v`) runs one job at a time, for debugging.
  `gui-smoke.sh --flow <name>` / `gui-regress.sh --flow <name>` run one flow; `--list` names them.
- **Default output directories are per checkout**: `/tmp/ideil-gui-smoke.<checkout>`,
  `/tmp/ideil-gui-regress.<checkout>`, `/tmp/ideil-gui-drive.<checkout>`,
  `/tmp/ideil-reference-shots.<checkout>`, `/tmp/ideil-golden-out.<checkout>`; golden.sh's fixed folder name is
  `/tmp/ideil-golden.<checkout>.<n>/ideil-golden`.
- **The lock is for real input only**: `scripts/gui-lock.sh run [--why TEXT] [--waited FILE] <cmd…>`
  around anything that activates an app, posts real input or needs the visible frontmost window:
  `mac-menu-check.sh`, `tests/gui/mac_lights_check.sh`, `first_click_check.sh`, `live_resize_check.sh`,
  `mac_tap_check.sh`, `mac_typing_check.sh`, `idle_cpu.sh`, `bundle-app.sh --test`'s two launches (it
  takes the lock itself), `tests/gui/flicker_run.sh` (it takes the lock itself), every `mac-drive.sh`
  stretch and any `GUI_FOREGROUND=1` run. It keeps the directory `/tmp/ideil-gui.lock` (an empty
  directory left by an earlier holder is waited for, never removed), writes `owner` inside (pid, the
  pid's start time, worktree, start, why), removes a stale lock (holder dead or its pid reused) with a
  message, prints the holder every minute while waiting, gives up after `IDEIL_GUI_LOCK_WAIT` seconds
  (default 5400; exit 75), records how long it waited in the `--waited` file, and is re-entrant (a
  `run` inside a `run` of the same holder runs at once). `gui-lock.sh status` says who holds it. Never
  remove a lock you did not take; the input guards of "Safety" hold inside it.
- **Results are reused, not repeated**: a pass of `gui-smoke`, the bundle test and each `accept.sh`
  check is stamped with the tree state (`scripts/tree-stamp.sh`: the commit's tree, the diff, untracked
  files, the built binaries); `mac-smoke.sh` and `accept.sh` report `PASS (reused …)` for a fresh stamp
  instead of running the check again (`MAC_SMOKE_FORCE=1`, `accept.sh --force`).
  `scripts/mac-smoke.sh --selftest` checks the runner without a window.

### Watch mode: one suite on the user's display

The design is in `docs/design/testing.md`. Watch mode is the user's toggle: the suites
never turn it on or off, they honour it.

```
bash scripts/watch.sh on                  # watch gui-smoke (the default)
bash scripts/watch.sh on --suite app-flows      # or gui-regress, golden, docs-shots
bash scripts/watch.sh off
bash scripts/watch.sh status              # on/off, suite, since, the watch slot, the last 5 watched runs
```

- **State**: `<git common dir>/ideil-watch`, one file for every worktree, kept across restarts; no file
  means off. `IDEIL_WATCH=on|off` overrides it for one run (`IDEIL_WATCH_SUITE` its suite).
- **What the user sees**: the next suite of that name that any runner starts (`gui-smoke.sh` /
  `gui-regress.sh`, so every `accept.sh`) shows its flows one after the other in an ordinary-size IDEiL
  window, raised in front once per window but never active (the user's keystrokes stay with their app;
  the window is click-through), with a caption below it: `watch: gui-smoke · tab_strip · 31/61 ·
  <worktree>`. Every other suite stays hidden and parallel. When the user brings another app to the
  front, later windows open without being raised. A short idle pause after each shot and expect, and
  before quit (`IDEIL_WATCH_PACE_MS`, default 400; 0 = none), only in watched runs.
- **One at a time, nobody waits**: the first runner to reach its watched suite takes the machine-wide
  watch slot (`/tmp/ideil-watch.slot`); any other runs that suite hidden and says `watch slot busy`.
  Each watched flow takes the GUI lock without waiting and gives it back after the flow; when the lock
  is held or another runner waits for it, that flow runs hidden instead (`watch: <flow> runs hidden
  (…)`).
- **Results**: as a hidden run (same flows, checks, logs, summary); a flow that fails watched runs once
  more hidden under the same retry rule (RETRIED only when it is timing-bound, else FLAKY);
  `accept.sh`'s row starts with `(watched)`.
- **Cost**: a watched gui-smoke is serial, so it takes many times as long as a hidden one, and
  `accept.sh`'s phase 2 waits for it; a watched golden run costs about what a hidden one does.

### Reading accept.sh

```
| check        | result  | seconds | dumps | summary (log)
| build        | PASS    |      40 |     0 | Build completed successfully (...)
| qa           | PASS    |     ... |     0 | QA PASS (full, ...s): build=ok unit=ok ... crashdump=ok
| pty          | PASS    |     ... |     0 | Ran 225 tests in ...s  OK
| bundle-test  | SKIPPED |       0 |     - | (no books built: .lake/books/site is missing)
...
accept: wall ... s; GUI lock held ... s, waited ... s for it; IDEIL_TEST_JOBS=8; logs .lake/accept/<date>
ACCEPT FAIL (1 of 15 checks not passed: 0 failed (), 1 skipped (bundle-test))
```

One row per check: `result` PASS, FAIL or SKIPPED (a check the run cannot make, with its reason in the
summary: never a silent pass), RETRIED (a timing-bound check that failed beside the others and passed
alone: a pass, counted on the last line), FLAKY (any other check that passed only alone: not a pass,
its first log named), or `PASS` with `reused: …` in the summary; `seconds` its wall time;
`dumps` the new crash dumps that appeared while it ran (the `crashdump` row: the run's total, which fails
the run); the summary is the check's own result line (`QA PASS …`, `Ran N tests …`, `engine tests: N
passed …`, `gui-smoke: PASS …`, `native view: N passed, 0 failed`, …) and the next line its log. A FAIL row: open that log (each suite names
the failed flow, test or lane and its own log inside it). The last line is `ACCEPT PASS (n checks)` (with `; k retried (…)`) only
when every check passed; otherwise `ACCEPT FAIL (N of M checks not passed: F failed (…), S skipped
(…), Y flaky (…))`, exit 1. `bash scripts/accept.sh --selftest` checks those rows, the last line and the bundle-test
hand-over on made-up rows, without running a check.

## Isolation: a scratch HOME for every run

The design is in `docs/design/testing.md`.

1. **The product** keeps every per-user file in one settings directory: `IDEIL_HOME=<dir>`, else
   `IDEIL_CONFIG`'s folder, else `~/.config/ideil-cad`; each file's own variable still overrides it.
   With `IDEIL_THEME=off` the editor's Save writes nothing.
2. **The harness**: every script that launches IDEiL or a test executable sources
   `scripts/home-isolate.sh` after `crashpad-off.sh` (Python suites: `scripts/home_isolate.py`):
   `HOME` and `CFFIXED_USER_HOME` are a fresh `/tmp/ideil-home.<random>`, with `ELAN_HOME`, `PATH`,
   `PYTHONUSERBASE` and the Playwright browsers still the real ones and `IDEIL_REAL_HOME` the real
   home. The home records its holder (`.ideil-home-holder`: the shell's pid and its start time; and
   `.ideil-home-group`, its process group when it leads one) and is removed when that shell exits, unless
   a process it started still runs or a running process's environment names the home (an EXIT trap, set
   when the shell has none; a script that sets its own replaces it). No run removes another run's home:
   `python3 -I scripts/home_isolate.py sweep`, which `qa.sh` and `accept.sh` run first, removes only homes
   whose holder is gone (the pid not running, or running with another start time) and that no running
   process may still use (its environment names the home, or it is in the holder's recorded group), and
   keeps every home whose holder cannot be told (no record, an empty or unreadable one); `--root DIR` points it at a
   private folder (its self-test does; never test it on the shared `/tmp` while other runs are live).
   It can be sourced from bash or zsh; in a shell where it cannot find its own folder it prints an error
   and returns 1 before it changes anything. An `open -n` launch passes `${IDEIL_OPEN_ISOLATE[@]}`. A new launching script gets the line
   too; a one-off launch by hand: `source scripts/home-isolate.sh` in that shell first, with the
   isolation variables on the command line of that launch. Never run a bare `lean`, `lake` or `elan`
   under a scratch HOME (so nothing is downloaded): use the toolchain's own `lake` by its full path.
3. **The guard**: `accept.sh` snapshots the real `~/.config/ideil-cad`, `~/.config/ideil` and
   `~/Library/*/*ideil*` (names,
   sizes, mtimes, hashes; it only reads) and its `home-guard` row fails on any change, naming the path.
   NSUserDefaults (`~/Library/Preferences`) cannot be redirected by any variable; the guard is what
   catches a write there. Never "restore" or delete a file the guard names: report it.

### Workspace trust in the suites

Trust is on by default, and an app with no trust record for its project stops at the trust dialog
(modal) on the first open: in a hidden instance that is a timeout. The suites are opted in where the
scratch home is made (`docs/design/testing.md`):

- `scripts/home-isolate.sh` and `scripts/home_isolate.py` export `IDEIL_TRUST` naming
  `<scratch home>/.ideil-suite-trust`, which trusts `/tmp`, `$TMPDIR` and the checkout (real paths).
  Every launch from such a script inherits it (`open -n`: through `IDEIL_OPEN_ISOLATE`); the Lean test
  mains set the same through `trustFixtureRoots` (`LeanTests/Support/Check.lean`). **A new test needs
  nothing** as long as its fixtures live under `/tmp`, `$TMPDIR` or the checkout and its script sources
  `home-isolate.sh` (or runs through `gui-drive.sh`, the pty harness or another launcher that does).
- **A restricted folder**: name your own trust file, empty (`: > "$w/trust-empty"`) or listing only
  some folders: `IDEIL_TRUST=$w/trust-empty` in `GUI_DRIVE_ENV`, `env={"IDEIL_TRUST": path}` for a pty
  `App`, `env IDEIL_TRUST=$TMP/trust` in a scenario, `Ideil.Project.Trust.override` (`withMode`) in
  process. The examples: `app-flows.sh` flows `trust` and `trust-fsmonitor`, scenario `112_trust_prompt`.
- `IDEIL_TRUST=off` switches trust off in the test build (nothing is checked, nothing prompts); no
  suite uses it as a default.
- A flow that copies a built site uses `tests/gui/site-copy.sh` (the copy, a fresh stamp and its trust
  file).
- The gate `scripts/trust-suites-check.py` (`qa.sh` stage `trust-suites`) fails when a script starts
  `ideil`, `ideil-gui` or the bundle without going through this set-up, or a Lean test main does not set
  it up.

### The toolchain of the suites

No suite depends on the toolchain `elan default` names (`docs/design/testing.md`):

- `scripts/env.sh`, which `scripts/home-isolate.sh` sources (Python: `home_isolate.pin_toolchain`,
  called by `isolate()`), reads the checkout's `lean-toolchain` and puts that toolchain's `bin` (in
  `ELAN_HOME`, by default the real home's `.elan`, `IDEIL_REAL_HOME`; exported as
  `IDEIL_SUITE_TOOLCHAIN_DIR`) first on PATH, elan's proxies after it. elan is not asked. A script
  that runs under a scratch HOME (it sources `home-isolate.sh`, imports `home_isolate` or the pty
  harness, or sets `HOME=` on a command) still runs no bare `lean` or `lake`: it names the pinned
  toolchain's own, `"$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake"` (Python:
  `os.environ["IDEIL_SUITE_TOOLCHAIN_DIR"]`), also in a stage runner's or `bash -c`'s command.
- **The set-up fails closed**: when the pinned toolchain is not installed, `env.sh` returns status 1
  and its Python twin raises `RuntimeError`, with elan's proxies taken off PATH, so a missing toolchain
  stops the suite instead of being downloaded.
- **A fixture on another toolchain** (`tests/fixtures/oldtc`, `tests/fixtures/beam436`) names it in its
  own `lean-toolchain`; its test runs that toolchain by full path: `tc="$(ideil_toolchain_dir "$(cat
  <fixture>/lean-toolchain)")"` in shell, `home_isolate.toolchain_dir(name)` in Python, and skips with
  the toolchain's name when it is not installed. Never `elan toolchain list`, never a bare `lake` in
  such a fixture.
- A project a test makes on the fly gets a `lean-toolchain` too; a PATH a test builds by hand keeps
  `$IDEIL_SUITE_TOOLCHAIN_DIR/bin` before elan's.
- The gate `scripts/toolchain-suites-check.py` (`qa.sh` stage `toolchain-suites`) fails on each of
  these, and probes the set-up itself under a fake elan (its rule F: a fake default, no `ELAN_HOME`, a
  missing toolchain with a recording proxy). `scripts/elan-default-check.sh` (`accept.sh` row
  `elan-default`) runs `qa.sh --quick` and the engine suite under a scratch `ELAN_HOME` whose default is
  the 4.36.0-rc2 toolchain, with the network denied except the loopback names (`NO_PROXY`); `--probe` runs only
  its two quick probes.

### The test build and the product

Every hook a suite uses (`IDEIL_GUI_SCRIPT`, `IDEIL_GUI_DEMO`, `IDEIL_GUI_SHOT*`, `IDEIL_GUI_QUIT_MS`,
`IDEIL_GUI_UNFOCUSED`, `IDEIL_GUI_INJECT`, `IDEIL_GUI_BACKGROUND`, `IDEIL_WATCH_*`, `IDEIL_OPEN_URL`,
`IDEIL_SHELL`, `IDEIL_SHELL_ARGS`, `IDEIL_TRUST=off`, `IDEIL_GOALS_DELAY_MS`, …) is honoured by the
**test build** only (`docs/design/product-build.md`):

- The suites run the test build: `lake build ideil ideil-gui` (`.lake/build/bin/ideil`, `ideil-gui`)
  and the test bundle `dist/test/IDEiL-CAD.app` (`bash scripts/bundle-app.sh --flavour test`; `--test`
  builds it and runs its checks). Its window and terminal titles end with ` — test mode` while a hook
  is set. **A new suite needs nothing.**
- The **product** (`lake build ideil-product ideil-gui-product`, the default bundle `dist/IDEiL-CAD.app`)
  ignores all of them and does not even contain their names. Never point a scripted suite at it: the
  script is ignored and the run waits for its timeout. It is checked by `bash scripts/product-check.sh
  static <app>` (no hook name, no test object) and `launch <app>` (one launch under the GUI lock with
  every hook set; quit by pid).
- **A new test hook** is a constructor of `Ideil.Rt.TestHooks.Hook`, read with `TestHooks.get`, and
  its variable's name in `Ideil.Rt.TestBuild.envName`, nowhere else; a C-side hook goes into a test
  object of the lakefile's `ideil_gui_hooks_a` with an inert stand-in in `c/ideil_gui_nohooks.c`.
  `product-check.sh static` reads the names from those places.

## Disk and crash dumps

A shell started from an app that installs its own crash reporter (an editor's terminal, for example)
hands that reporter's task exception ports to every test child. Some fixtures abort `lean`, `ideil`
or `ideil-engine` on purpose (the deep-recursion fault fixture), and each such abort would then be
reported to that app, with a dump of up to a few GiB (for VS Code's terminal, in
`~/Library/Application Support/Code/Crashpad`; `docs/design/testing.md`). The suites
keep those reports out:

1. Every test entry script sources `scripts/crashpad-off.sh` as its first command (`qa.sh`,
   `tests/engine/run.sh`, `gui-smoke.sh`, `gui-regress.sh`, `mac-smoke.sh`, `mac-menu-check.sh`,
   `bundle-app.sh`, `reference-shots.sh`, `gui-drive.sh`, `preflight.sh`, `mathlib-check.sh`), and
   `tests/pty/harness_py.py` detaches itself: crashes then go to macOS's own ReportCrash (a ~40 KB
   `.ips` in `~/Library/Logs/DiagnosticReports`, as for an app started from Finder). A new test entry
   script gets the same line; a one-off command: `python3 -I scripts/crashpad_off.py <cmd> ...`.
   A test whose own child crashes on purpose starts it under `crashpad_off.QuietCrashes` (a handler
   that answers the crash as handled: no report, no "quit unexpectedly" dialog; the terminal harness:
   `App(quiet_crash=True)`, a scenario's `quiet_crash` line). The children IDEiL starts itself
   (workers, Lean's server, builds) keep that handler only in the test build with
   `IDEIL_KEEP_CRASH_PORTS=1`, which `App(quiet_crash=True)` sets (otherwise IDEiL resets their crash
   ports under any inherited handler); the processes the engine starts in turn (its runtime, Lean's
   workers under Lake) are reset by the engine, which has no test build, and still leave a report.
   Never use an app bundle (Python is one) as a child that crashes on purpose: macOS shows a dialog.
2. `scripts/qa.sh` ends with the `crashdump` stage: it fails when the run added a dump that names this
   checkout and prints `<size> <executable> <dump>` for each. Any other suite:
   `scripts/crashdump-check.sh run <cmd> ...`; `scripts/crashdump-check.sh status` lists the folders.
3. The check only reads the crash folders and the suites delete nothing in them: a dump a run names is
   the developer's to look at and remove.
4. Keep an eye on free disk space during long runs (`df -h /`).

## Real input: `scripts/mac-drive.sh`

```
bash scripts/bundle-app.sh --flavour test        # the test bundle, dist/test/IDEiL-CAD.app
source scripts/home-isolate.sh
open -n "${IDEIL_OPEN_ISOLATE[@]}" --env IDEIL_RECOVERY=off -a dist/test/IDEiL-CAD.app /tmp/ideil-qa/Foo.lean
bash scripts/mac-drive.sh activate            # IDEiL to the front (by pid)
bash scripts/mac-drive.sh window              # "id x y w h": window id, frame in screen points
bash scripts/mac-drive.sh cell 5 2            # "x y": screen point of cell (col 5, row 2)
bash scripts/mac-drive.sh clickcell 5 2       # cell + click
bash scripts/mac-drive.sh click 208 180 [2]   # left click (2 = double click)
bash scripts/mac-drive.sh rightclick 416 160
bash scripts/mac-drive.sh drag 416 160 488 160
bash scripts/mac-drive.sh move 416 160        # hover
bash scripts/mac-drive.sh key C-b             # harness names: C-s F9 S-F10 A-Grave Enter Esc
bash scripts/mac-drive.sh key s cmd           # or a key plus modifiers: cmd shift alt ctrl
bash scripts/mac-drive.sh type 'theorem foo'  # text as Unicode key events to the pid
bash scripts/mac-drive.sh menus               # menu bar item names of the IDEiL process
bash scripts/mac-drive.sh menu File Save      # click a real menu-bar item
bash scripts/mac-drive.sh shot /tmp/ideil-qa/step3.png      # the IDEiL window only
bash scripts/mac-drive.sh fullshot /tmp/ideil-qa/screen.png # the whole screen
bash scripts/mac-drive.sh edgedrag br 300 400 250 0 0     # a real resize drag (Safety 7): zone, points/s, offsets
```

The installed `/Applications/IDEiL.app` is the user's: never launch, drive or replace it. All of this
runs under the GUI lock. Every verb that looks at or drives the app needs `IDEIL_PID=<pid>`, the
instance under test: there is no default (never "the newest IDEiL", which can be the user's own app),
and a pid that is not a running process whose executable `mac-drive.sh buildpath` accepts (a build
output or the test bundle of this checkout, or a copy under `/tmp` in no checkout) is refused, as
`selftest` checks.
`scripts/mac-window-shot.sh <png>` is `shot` with a permission hint, and `scripts/mac-menu-check.sh`
launches the app and passes when an `IDEiL` menu exists.

The helpers are bash and `osascript`; mouse events, the window list and modifier chords use Quartz
through JXA (`osascript -l JavaScript scripts/mac-drive.js`), because the system Python has no `Quartz`
module and AppleScript has no right-click or drag.

### Recording a real resize: the flicker instrument

```
bash tests/gui/flicker_run.sh .lake/build/bin/ideil-gui /tmp/ideil-flicker lean   # takes the lock
python3 -I tests/gui/flicker_measure.py /tmp/ideil-flicker/lean/br-fast --sheet
python3 -I tests/gui/flicker_measure.py --aggregate /tmp/ideil-flicker/lean/*/       # rates over many drags
python3 -I tests/gui/flicker_measure.py --self-test
FLICKER_REPEAT=10 bash tests/gui/flicker_run.sh <binary> <out> lean br-human:br:human/1/700:400,250,0,0
bash tests/gui/flicker_check.sh <binary>       # the acceptance's check: not one affected frame
```

`flicker_run.sh <binary> <out> <scenario> [<drag>...]` starts the binary under a scratch home with its
work folder trusted (scenarios `lean`, `split`, `panel`, `web`, `full`, set up through IDEiL's own menus),
places and sizes the window (`FLICKER_AT`, `FLICKER_SIZE`, points) and for each drag (default: right
edge, bottom edge, bottom-right corner, each at 300 and 1500 points a second, out and back;
`FLICKER_REPEAT=n` runs each n times) records with `tests/tools/wincap` while `mac-drive.sh edgedrag`
drags, then keeps the frames, `frames.json` (with the display's configuration), what the app wrote during
the drag (`trace.txt`: its frame trace and live-frame log on the same clock as the frames), the commanded
pointer (`pointer.txt`) and the drag's line. A drag's speed is a motion profile: `N` points a second,
`ramp/A/B`, `step/A/B`, `stopgo/V/MS`, `sine/M/A/HZ`, `human/SEED/M` (a seeded random walk of the
speed: the same seed, the same path). A refused drag (the user's hand, another app in front) is retried
with a new recording; a display change stops the run (the button released).
`FLICKER_MODE=window` records the window's own surface instead of the screen. wincap needs the
Screen Recording permission of the app the terminal runs in (System Settings ▸ Privacy & Security ▸ Screen & System Audio Recording); without it,
it exits 4 and says so. `flicker_measure.py` works in points on any display, writes `flicker.json` and,
with `--sheet`, `sheet.png` (a timeline and the worst frames between their neighbours) into the
recording, and refuses to put recordings from different display configurations together (unless
`--mixed-displays`); `--aggregate` gives per drag kind the share of drags, frames and display time with
each symptom, the longest burst, the factors the affected frames cluster with (with a permutation test),
how far behind the app's newest live frame the content and the window's frame are, and the number of
clean drags that would show a remaining rate. It needs numpy and Pillow. The symptoms it counts and the
recorded figures are in `docs/measurements/live-resize-flicker.md`.

### Cell coordinates to screen points

The app writes `$TMPDIR/ideil-gui-geometry-<pid>.txt` whenever the geometry changes (start, resize,
zoom) and removes it at exit:

```
cellW cellH cols rows dpi renderW renderH      e.g.  16 40 140 40 200 2240 1600
```

`cellW cellH renderW renderH` are pixels, `dpi` percent (200 on Retina): points = pixels × 100 / dpi.
The window frame from `window` includes the title bar, and the content area is its bottom
`renderH × 100 / dpi` points, so

```
k   = dpi / 100
top = y + h - renderH / k
X   = x + (col + 0.5) * cellW / k
Y   = top + (row + 0.5) * cellH / k
```

which is what `mac-drive.sh cell` prints. Row 0 is the top row of the window content; column 0 is the
left edge of the cell grid. For example: window `164 98 1120 832`, geometry `16 40 140 40 200 2240
1600` → title bar 32 pt, cell 8 × 20 pt, cell (5, 2) → (208, 180). With the pixel chrome on, aim at
named targets instead (below): the chrome is not on the cell grid.

## Scripted: `IDEIL_GUI_SCRIPT` and `scripts/gui-drive.sh`

```
bash scripts/gui-drive.sh tests/gui/dialog_shot.txt tests/fixtures/ok.lean
shot: /tmp/ideil-gui-drive.<checkout>/dialog_shot.png
gui-drive: exit 0
```

`gui-drive.sh` builds `ideil-gui` (not with `GUI_DRIVE_NOBUILD=1`), refuses a binary built from other sources
than the checkout's (`scripts/fresh-binary.sh`: Lake's trace for a build's binary; for a copy or a bundle's, the
content of a fresh build, compared by normalised hash, so an identical copy passes whatever its time;
`GUI_DRIVE_STALE_OK=1` runs an older one on purpose), runs it as a background instance
(`IDEIL_GUI_BACKGROUND=1`, no lock needed; `GUI_FOREGROUND=1` for a visible window), copies the files
into a temp dir (the app edits them; it is the app's workspace, so nothing of the runner is in it: the
app's stderr `gui.log` and the timeout marker go to the sibling folder `<work>.run`, `GUI_DRIVE_RUN`
names another; a caller reads `<work>.run/gui.log`), runs the app with `IDEIL_GUI_SCRIPT`, `IDEIL_RECOVERY=off`,
`IDEIL_RECENT=off`, `IDEIL_GUI_NO_DIALOGS=1` (no native file panels) and `IDEIL_SESSION=off`, prints every
PNG the script's `shot` steps wrote and exits with the app's code (124 after `GUI_DRIVE_TIMEOUT`, default
120 s). A run passes only when every `expect` step of its script ran: the app logs `expect ok` for each
that held, so when it exits 0 with fewer (a step closed it before the rest), `gui-drive.sh` prints
`gui-drive: FAIL (the app exited 0 after <n> of <m> expects; …)`, one `  not run: <step>` line for each
expect that did not run, and exits 4. Every runner of scripted flows (`tests/gui/app-flows.sh`,
`scripts/gui-smoke.sh`, `scripts/gui-regress.sh`) goes through it and fails such a flow. A flow may end
with the app's exit: when its last step ends the app (the `quit`, or a key that quits) and every expect
ran, the run passes (the flow `quit-save-all`, `tests/gui/quit_save_all.txt`, whose last step is the Enter
that saves all and quits, and whose runner then reads the files on disk). The flow
`search` (`tests/gui/search_in_files.txt`) reads the disk after Cancel and after Replace (`expect
filecount`), and `tests/gui/app-flows.sh` reads it again after the app ends. A flow whose check depends
on another process's write (an opener started by the app) waits for that write with `expect filecount`,
never for the app's message (the flows `gate` and `mailto`, whose opener writes a second late on
purpose).
`bash scripts/gui-drive.sh --selftest` runs `tests/gui/quit_before_expects.txt`, whose app closes before
its last two expects, and passes only when that run fails so. Relative shot paths land in `GUI_DRIVE_OUT` (default `/tmp/ideil-gui-drive.<checkout name>`; the
app reads it as `IDEIL_GUI_SHOT_DIR`). `GUI_DRIVE_ENV="K=V ..."` passes more settings.
`GUI_DRIVE_NOFILE=1` launches with no file argument (no `scratch.lean`); `GUI_DRIVE_WORK=<dir>` copies
the files into (and keeps) that directory instead of a fresh temp one, so two runs can share it (session
restore); a directory argument is passed to the app unchanged (the folder argument), not copied.
`GUI_DRIVE_CWD=<dir>` is the app's working directory (with `GUI_DRIVE_NOFILE=1`: the Welcome tab's
workspace root); because of `IDEIL_GUI_NO_DIALOGS=1`, `Open Folder…` / `Open File…` show the path prompt
(rows `[Open this folder]`, `..`, the entries; a press on a folder row descends), never the native
panel, so scripts stay deterministic (`tests/gui/welcome_mouse.txt`). A launch without a settings folder
gets the run's own `TMPDIR`, so no run sees another run's recovery copies.

Script syntax (`IdeilGui/Script.lean`), one step per line:

```
# comment
wait <ms>                    hold the following steps for <ms> (wall clock)
idle <ms>                    as wait, but no frames are asked for meanwhile (the loop idles as
                             without a script: measure idle CPU inside it or after the last step)
key <name>                   C-s, <C-b>, F9, S-F10, A-Grave, C-=, C-Home, Enter, Esc, Tab, BS, Del,
                             Up/Down/Left/Right, Home/End, PgUp/PgDn, Space, Slash, Minus, a single
                             character; prefixes C- S- A- s- in any order (the pty harness's KEYS
                             names without the <>, which are also accepted); C- is the Control key
                             and s- is Cmd, so C-- is Go Back and C-2 tab 2 on macOS, s-- zooms out,
                             s-2 focuses the second group
type <text>                  the rest of the line as character events (\alpha stays literal)
compose <start> <len> [<text>]
                             the input method's composition is the rest of the line, code points
                             start..start+len selected (no text: the composition ends)
compose-over <k> <start> <len> [<text>]
                             as compose, in the place of the k code points before the caret (the
                             letter that press-and-hold marks, the text that a reconversion marks)
mouse press|release|click|drag|wheel|hwheel @<target> [by <dx> <dy>] [left|right|middle] [count]
                             at a named target (below), optionally an offset in points from its
                             centre; press with count n is n presses with releases between (double /
                             triple click); click is a press and its release in the same frame with no
                             hover frame first (a trackpad tap); wheel count is signed (+ down, - up,
                             default 1); hwheel is the horizontal wheel (+ right, - left)
                             each mouse line also takes held modifiers: +shift +ctrl +cmd +alt
scroll <where> <dx> <dy> [began|changed|ended|momentum] [+shift …]
                             a trackpad's scroll event of dx, dy points (the content moves right and
                             down for positive values); <where> is <col> <row> or @<target>
pinch <where> <n> [began|changed|ended] [+shift …]
                             a pinch: the size changes by n millionths (negative: smaller)
stroke @<target> <dx> <dy> <ms> [left|right|middle] [+shift …]
                             in one frame, with the times of a stroke of ms milliseconds that ends now:
                             a motion to the target's centre, a press, eight drags to the offset (one
                             event, the places before it in its trail) and the release
mouse <kind> @cad:<x>,<y>,<z> press where the picture of the CAD view shows this point of the solid
mouse <kind> @text:<s>[#n]   press where the frame's cells show <s> (`_` = space; #n the n-th
                             occurrence in reading order)
mouse <kind> @chrome:<s>     press on the first pixel chrome label containing <s>
move @<target> [by <dx> <dy>] pointer motion (hover; also what the pointer-shape code sees)
menu <Menu> <Item>           a menu-bar item by its titles (`IdeilGui.Menu.menus`), e.g.
                             `menu View Command Palette…`: the event the macOS menu bar sends for a
                             mouse choice (`AppMsg.command`); unknown or native items are a parse error
operation <id>               the form of an operation of the CAD table (`Cad.Ops.table`), e.g.
                             `operation cylinder`, for the document of the active tab
ndof <name>                  offer tests/fixtures/ndof/<name>.txt to the next controller poll
                             (up to 32 letters or hyphens in the name, 65 inputs in the batch)
resize <cols> <rows>         resize the window to that many cells (at the current cell size); the
                             window is sized again for that grid whenever a pane opens or closes,
                             until a `resize … pt`, so the script's cells keep their places
resize <w> <h> pt            the window in points
shot <png>                   PNG of the window content, taken at the end of a frame
masks <n> <w> <h>            store n formula masks of w × h pixels (the mask store's tests)
quit                         press the close button; a dirty buffer asks and the driver confirms with
                             the question's Discard (Tab, Enter: the `quit-discard` probe), again every
                             30 frames while the question stays, at most 10 times
close                        press the close button once and answer nothing (a quit question stays)
```

The cell forms `mouse <kind> <col> <row>` and `move <col> <row>` parse, but no flow may use them:
`scripts/gui-flow-check.py` refuses a step that aims at a window position (below).

A script containing `ndof` replaces the test reader with replay for the whole run.
Use `probe camera` to read the active CAD camera. The test app has no native HID reader.

Each frame runs steps until a `wait` that has not elapsed, or a `shot`, `resize`, `ndof` or `quit`
(one of those per frame). `shot` is deferred to a frame in which no scripted event was injected, so the
PNG shows the effect of every step before it. A parse error makes the app exit 1 with `step script
<file>: line N: …` on stderr. `IDEIL_GUI_DEMO=1` runs the built-in script `Script.demo`.
`IDEIL_GUI_SHOT=<png>` takes one shot after `IDEIL_GUI_SHOT_MS` (default 6000) and `IDEIL_GUI_QUIT_MS`
quits after that many milliseconds; `IDEIL_GUI_SHOT_CANVAS=1` makes every shot the canvas texture alone
(cells only: no pane lines, tab boxes or cursor).

`scripts/gui-smoke.sh [out-dir]` runs `tests/gui/qa_smoke.txt` on `ok.lean` this way (with a copy of
`nav.lean` in its work folder for the second tab) and prints the shot paths, then the per-feature flows (`--list` names them). The command bar's `≡` opens the whole menu
tree as a two-level menu, so a mouse-only flow can reach any menu command without the `menu` step too;
a right press on the status bar opens the panel menu (Problems … Scratchpad, Key Reference)
(`tests/gui/menus_mouse.txt`).

pty scenarios (`tests/pty/harness_py.py`): key `<C-Backslash>` sends `\x1c`, `open - 80x24` (a lone `-`
path) launches `ideil` with no file argument, and `sleep <ms>` is in whole milliseconds (a fraction is
refused). Scenario numbers in `tests/scenarios/` are unique: the pty stage fails on a duplicate. The
stub tests (`LeanTests/GuiFeatures.lean`, `LeanTests/GuiFlowHarness.lean`) run the same parser and
driver on the recording backend with a fake clock.

## The flow gate: `scripts/gui-flow-check.py`

A stage of `qa.sh` (`gui-flows`), from the flows' text alone, with a self-test (`--selftest`):

- no step aims at a window position: `mouse <kind> <col> <row>` and `move <col> <row>` are refused, in
  the flow files and in the step lines the runners print (shell, Python and JavaScript sources under
  `scripts/`, `tests/gui/`, `tests/parity/`); use a named target, a text target or a named target with
  an offset;
- a flow that acts (`key`, `type`, `mouse`, `move`, `menu`, `web`) has at least one `expect`;
- an `expect` pattern has no run of spaces (the parser joins the words of a step with one space, so
  such a pattern never matches as written);
- a flow named `*_mouse.txt` is mouse-only: no `key` or `type` step;
- a flow that puts a page's code into the Scratchpad (`web <n> click .ideil-scratch-link a`) and then
  expects result rows checks first that Enter alone is refused (`expect message ~ came from a page`)
  and runs it with the Scratchpad's Run button (`mouse click @panel.button:Run`);
- `scripts/docs-shots.sh` without names takes no mouse-only flow (its `--list` is read);
- no page the flows serve from `tests/fixtures/web/` has an inline script in its body (the server's
  content policy runs only a page's head's inline scripts, so such a script never runs and its flow
  waits for nothing); `served-policy.html` keeps one there on purpose;
- no flow, served page under `tests/fixtures/` or runner source under `tests/gui/` pins a line number
  of IDEiL's own source (`Ideil/…/X.lean:<line>`, `IdeilGui/…`), and no flow expects a cursor line
  (`expect cursor = <line>:…`) in such a file: the line moves whenever the file changes, so the runner
  computes it from the file it copies (`@LINE@` in the flow and the page, `tests/gui/app-flows.sh ownsrc`).

Its allow-lists name the few files that must keep a position or may go without an `expect`, each with
its reason.

## Looking at shots

Look at every shot after every step: a click that landed one row off looks like success in the exit
code. Retina captures are 2240 × 1600 or larger; for an overview, `sips -Z 900 in.png --out
small.png` first; for detail, crop with `sips -c <h> <w> --cropOffset <y> <x> in.png --out crop.png`
(`-c` alone crops around the centre).

## Gotchas

- **Modifier chords need the modifiers on the key event.** The native view reads each key event's own
  modifier flags; `mac-drive.sh key` posts Quartz events that hold the modifiers for 60 ms around the
  key, so the key event carries them.
- **The native suite depends on the keyboard layout.** Posted key events carry no characters, so
  AppKit fills them from the machine's current input source. `bash tests/gui/native_view.sh` checks
  with that layout (the check that no key of the map is withdrawn gives `§` for key code 10 on
  some layouts), so a failure on another machine can be the layout.
- **Focus.** Real input goes to the frontmost app. Run `activate` before input, and do not touch the
  machine while it runs. Other IDEiL windows (and `bundle-app.sh --test`, which opens two app
  instances) can take focus: `IDEIL_PID` names the one under test. Background instances never take
  focus and have no window on a screen.
- **Points vs pixels.** Clicks and `window` are in points; PNGs, the cell size and the render size are
  pixels (2x on Retina). The title bar (32 pt on macOS 26) is inside the window frame but not inside the
  content; `mac-drive.sh cell` accounts for both.
- **`shot` vs `screencapture`.** The in-app shot has no title bar and needs no permission;
  `mac-drive.sh shot` (`-o`: no shadow) includes the title bar and is what the user sees.
- **The unbundled program is not IDEiL.app**: run outside a bundle, macOS names the app after the binary
  (`ideil-gui`) in the menu bar and the Dock.
- **Timing.** The app starts in about 1 s, the engine's first check of a small file takes about 1 s
  more; `IDEIL_GUI_QUIT_MS` kills a session at that time, so leave it out (or large) for a session by
  hand. The scripts find processes with `ps -axo pid=,comm=`, not `pgrep`.

## Regression scripts

`scripts/gui-regress.sh [out-dir]` runs the regression flows through `gui-drive.sh` and checks pixels of
their shots with `tests/gui/png_probe.py` (no third-party Python modules); `--flow dialog_shot` checks a
dialog and the status bar in the window's shot with the VS Code chrome off and on.
`tests/gui/mac_typing_check.sh` needs real input (Accessibility) and is run by hand under the GUI lock:
it types 64 characters in one burst and presses F12 / Shift-F12.

## Web tabs in scripted shots

The GL framebuffer has no native views, so a scripted `shot` takes each shown web tab's page with
`takeSnapshotWithConfiguration` after the frame and draws it into the PNG at the tab's rect
(`IdeilGui.Native` `endFrame`, `ideil_gui_shot_overlay`), except at the holes the page's mask was last
given (an overlay's box: the window shows there, as on screen). The `mouse` steps do not click inside a
page (they feed IDEiL's own events, not the page's); toolbar buttons, menus and tabs work, and the `web`
steps below act in the page. `tests/gui/png_probe.py near` measures how much of a cell rect is near a
colour. Real clicks in pages: `scripts/mac-drive.sh click` (Accessibility, under the GUI lock).

## Pixel chrome: named targets and the composed layout

The GUI's chrome is drawn in window points between VS Code's floating cards
(`docs/design/chrome.md`), so the cells are not at `col × cellW`. To press chrome:

- in a step script: `mouse press @tab:ok.lean`, `mouse press @status:gotoLine right`, `move
  @tree:a.lean`, `mouse click @pick.close:2` (a quick-pick row's `×`), `mouse click @gutter.mark:12`
  (the diagnostic mark of a shown line, 1-based), `mouse press @scroll.track:editor by 0 100` (a point
  100 points below the target's centre); a missing name makes the app exit with an error; `resize 1440
  900 pt` sizes the window in points;
- `expect tabbutton ok.lean = dirty` checks the icon drawn at the tab's close target.
  Move to `@tab.close:ok.lean` and check for `close` there. The `titleinset` probe gives the
  width reserved for traffic lights in points (80 for the unified title bar, 0 for the native
  title bar or full screen);
- with real input: `scripts/mac-drive.sh targets` lists the names, `target <name>` prints the screen
  point, `clicktarget <name> [n]` clicks it; `cell <col> <row>` maps through the tile that shows the
  cell (the targets file `$TMPDIR/ideil-gui-targets-<pid>.txt`, which only a driven instance of the test
  build writes: one running a step script, or one started with `IDEIL_GUI_INJECT=<file>`; the product
  writes none);
- the reference state for shots and goldens: `bash scripts/reference-shots.sh` (`tests/fixtures/review`,
  1440 × 900 points, Dark 2026, engine off, `tests/gui/reference_chrome_mouse.txt`).

`IDEIL_PX_CHROME=off` draws the whole cell grid at the window's origin, every chrome element in cells.

## Assertions in scripts: `expect`, `probe`, `web`

The design is in `docs/design/testing.md`. A scripted run checks behaviour itself; prefer
this to shots whenever the effect is state or text:

```
expect [ms] <key…> <op> <pattern>   wait (default 10000 ms) until probe <key> satisfies <op>:
                                    ~ contains, !~ does not, = equals, != (both trimmed);
                                    else the app logs `ideil-gui script: expect failed (step n, ms):
                                    <key> <op> <pattern>; got: <value>` and exits 3
probe <key…>                        print `probe <key>\t<value>` (newlines as ⏎) on stderr
appearance light|dark               the system appearance the app reads from now on (its own
                                    read, `Backend.systemLight`, answers so; the system's
                                    setting is never touched): tests of following the macOS
                                    appearance
web <id> <verb> [arg]               act in web tab <id>'s page: click <css>, clicktext <text>,
                                    type <text>, key Enter|S-Enter|Esc, scroll <y>, eval <js>,
                                    find (the in-page find bar), button <title> / close (the
                                    detached window's strip buttons / close button); click and
                                    clicktext send IDEiL a press in the page first (the user's
                                    hand: a `lean:` link or a link to another site acts only after
                                    one, Ideil.UI.WebGate), eval sends none (a page script);
                                    hit out|in|hole|under: an old press made current without its
                                    dispatch, then hitTest: calls on the page's host view, as
                                    AppKit makes them outside a click (hole: the first call in a
                                    hole of an overlay, then the hole gone; under: the host moved
                                    under a press outside it); a `focus` line comes only for a
                                    press at the point of the first call that asks about it, one
                                    time, never for a press current when the host was placed
web <id> flood <n> <link>           test build only: queue in one native call `n` lines a page can
                                    cause in bulk, then a press in the page and a jump to <link>
                                    (`ideil_gui_webview_flood`, `Driver.flood`): the web gate's
                                    flow ends with it
```

Probe keys (`IdeilGui/Probe.lean`; presented frames are kept for the probes in the test build only):
`tab title file kind cursor line lines dirty readonly diags progress tabs tabs2 group docs focus mode
overlay message clipboard panel sidebar infoview prefs pinned paused goals webtabs freshness screen
chrome targets site picksel`, `scroll` (the focused editor's first shown line, 1-based), `image` (`fit`,
`300%`), `cell` (the editor font's cell in hundredths of a point), `math` (`ready R failed F drawn D`:
the formulas laid out and rejected, and the ones drawn in the frame), `masks` (`masks N bytes B evicted E
refused R within caps`: the formula mask store), `store` (`ops N pool B dropped D cut C`: the frame's
pixel-chrome store, ops dropped for want of room, formulas left out), `themeslot` (the theme designer's
selection, as its probe line names it), `target <name>`, `filecount <path|$VAR> <text>`, `log <text>` (a
web event line seen), `logcount <text>` (how many of them), `webholes <id>` (the holes web view `id`'s mask was last given), `page <id> url|title|scrolly|win|findcount`, `page <id> text <css>`, `count <css>`,
`attr <name> <css>`, `js <expr>`. `expect` reads the frame after the steps before it (it waits for a
frame without injected events), so most `wait` guesses can go: write `menu Blueprint Open` then `expect
20000 page 1 title = …`.

The web flows (`tests/gui/app-flows.sh <out-dir> [flow…]`, run by `gui-smoke.sh`; the output folder comes first and
is a path with a slash: the runner refuses a flow's name in that place, exit 2):

- `web` (`web_viewer`: the viewer, links, `lean:decl` → file and line, Reveal, history, the find bar,
  detach, dock and close), `noper` (a built Noperthedron blueprint site when `/tmp/noper5/_out/site`
  exists: the light / dark switch across pages and a reload, `lean:decl`, Reveal, Ready to Prove, the
  graph), `fresh` (stale → banner → rebuild → the changed page reloads at its scroll; fresh → no build;
  force; rebuild on save with its 2 s debounce; a failed rebuild's banner), `infoview`, `chrome` (every
  chrome target by name with its effect), `search`;
- `gate` (`web_gate`: a page script's `lean:` link and links to other sites refused, pressed ones
  act, at most three browser opens, a real in-process tap recorded as a press, and the `flood` step);
- `mailto` (`web_mailto`, fixture `tests/fixtures/web/web-mailto.html`: a pressed `mailto:` link
  goes to the mail application, a script's `mailto:` navigation does nothing);
- `trust` (`trust_restricted` / `trust_trusted`: a marker project with an empty trust file,
  then with its folder trusted; the runner checks the markers, `.lake`, a logging `git` shim and the
  app's descendant processes), `trust_answer` (the prompt answered by mouse), `trust_site` (a
  built blueprint in restricted mode serves nothing until Trust);
- `trust-fsmonitor` (an `accept.sh` row, not in the default list: a repository whose `core.fsmonitor`
  program writes a marker; restricted, no git call and no marker; trusted, git runs and the marker is
  still not written);
- `policy` (the site server's content policy on a served page; its second part,
  `served_policy_site`, runs on a copy of a built blueprint site at `/tmp/rok6` and is skipped
  without one);
- `figures`, `figurepage` (`web_figures`, `web_figurepage`: PILean's example blueprint, from the checkout
  `APP_FLOWS_PILEAN`, default `/tmp/ideil-pilean-example`, at the revision the root manifest pins for
  `pilean` with its example's site generator built; `tests/gui/pilean-example.sh <dir> <PILean clone>
  [<packages>]` makes it offline; when the checkout is missing the flows are skipped with a SKIP line that
  prints that command; they fail and print it when the checkout is at another revision or not built by it);
- `books`, `library` (`library_local`, with `IDEIL_TRASH=off`: Remove's button is Delete), `codesite`
  (`web_codesite`, a generated site, its Comparator challenge left out);
- `docs` (not in the default list: the built manual and books in web tabs under the policy;
  `APP_FLOWS_DOCS`, default `manual/_out/html-multi`, and `APP_FLOWS_BOOKS`, default `.lake/books/site`).

Other smoke flows: `math_store_mouse` (a frame of many formulas: the chrome never gives way, the
formulas past the store's room are left out whole), `math_masks` (masks filled in a real window),
`theme_header` (the theme designer's header at narrow widths, the filter and the Contrast control by
presses), `worker_kill` (`worker_kill_check.txt`, `worker_kill_goals.txt`: an external engine's file
worker killed, started again, and never shown as checked while stopped), `toolchain_back` (Go to
Definition into Lean's own sources and Back, no trust question), `scrollbar_points`
(`scrollbar_editor_mouse.txt`, `scrollbar_tree_mouse.txt`: thumbs dragged and the track pressed in
points), `child_fds` (`child_fds_flow.txt`, `child_fds_check.sh`: what the app's children hold, and a
build that ends when the app is killed). `tests/gui/math_parity.sh` compares formulas of every path
kind, at 1x and 2x, with stored shots of KaTeX in a browser (`tests/fixtures/math/katex-ref/`, with
`SOURCE.txt`); `--regen` refuses, since new references need KaTeX 0.19.1 in a browser, and the script
refuses an output folder it did not make (it marks its own with `.math-parity-out`).

The frame trace (`IDEIL_GUI_TRACE=1`, `IdeilGui/FrameTrace.lean`) ends each `ft` line with `sp=` (the
editor's scroll position), `lp=` (the scrolled pane's: the panes and lists that scroll by points, the
OUTLINE section, the Key Reference and the scratchpad included; a panel list's display rows) and `gw=`
(the editor groups' width in points, `-` without pixel chrome); `scripts/trace-stats.py` reads `gw` for
the side bar's parity row. Limits: patterns lose repeated spaces (`2 goals` for `Tactic state  2
goals`), which the flow gate refuses; key routing into a focused page (Cmd-F, Cmd-C) is native and is
checked with real input.

## The manual's screenshots

`scripts/docs-shots.sh [name…]` runs the `tests/gui/docs_*.txt` flows as hidden background instances and
writes their shots into the manual's image folder; `--list` prints the flows a run without names takes
(the `docs_*_mouse.txt` flows are `gui-smoke.sh`'s, not pictures, and are left out). The workspace of a
run is `/Volumes/Home/odd-sums`, on a small disk image the script attaches as the volume `Home` (never
browsed, detached at the end), so a path in a picture names no scratch folder. The blueprint shots
(`docs_blueprint`) need `DOCS_SHOTS_BLUEPRINT` (a copy of a built Verso blueprint project). When watch
mode is on for `docs-shots`, the run is shown on the user's display.

## Golden images

`scripts/gui-regress.sh` ends with `tests/gui/golden.sh`: `tests/gui/golden_mouse.txt` (the reference
state of `scripts/reference-shots.sh`, with an `expect` before each shot so a golden never catches a half-drawn
frame) on a copy of `tests/fixtures/review` at a fixed folder name `…/ideil-golden/review` (no random
folder name anywhere on screen; under `/tmp/ideil-golden.<checkout>.<n>/`, one per run, so worktrees
compare at once), and `golden_empty_mouse.txt` (the empty window); the runs go at once. The states are
stored in `tests/gui/golden/` at point resolution (1440 × 900, the Retina shot averaged over 2 × 2
pixels: 40–120 KB each). `tests/gui/golden_cmp.py` compares: per channel ±8, at most 0.5 % of the
unmasked pixels; masks: the status bar card (`@card:status`, from the run's `probe targetrects`) and the
text cursor (`probe cursorpt`). On a failure it writes `<out>/golden/<name>.diff.png` (the shot
darkened, differing pixels magenta, masks blue). Non-Retina displays: SKIP with a message (the shots are
not 2880 wide).

- Update after an intended visual change: `bash scripts/gui-regress.sh --update-goldens` (or `bash
  tests/gui/golden.sh <out> --update-goldens`), look at every `tests/gui/golden/*.png`, and commit them
  in one commit that says why they changed.
- A mask for another region: append `x,y,w,h` (points) or `@target` / `@prefix*` to the `golden_cmp.py`
  call in `golden.sh`.
- `GOLDEN_ENV="K=V …"` passes settings to the app (`GOLDEN_ENV=IDEIL_GUI_FONT=/System/Library/Fonts/SFNSMono.ttf` must fail:
  the mutation check, another editor font on the same cell grid).

The other recorded digests are re-recorded by whoever changes what a frame draws, each file in its own
commit with the reason: `tests/digests/hit-digests.txt` (the hit map's digests, `IDEIL_HIT_DIGESTS_UPDATE=1`),
`tests/digests/frame-digests.txt` and `tests/digests/screen-digests.txt` (the theme designer's frames); the stub
units that guard them must pass before the change is committed.

## The VS Code copy used for parity

`tests/parity/vscode/` drives a pinned VS Code copy for the parity table
(`docs/measurements/vscode-parity.md`): `fetch.sh` fetches what is missing and checks it against its
pinned URL and SHA-256 (run it only when a download is wanted), and `run.sh` launches the copy with its
own data and extensions folders and a scratch `HOME`, never the installed VS Code, its profile or its
folders. The copy's sandbox profile refuses outbound connections except to loopback; the scratch folder
(`VSCODE_SCRATCH`, kept when set) and `--out` are refused inside the account's home, which is read from
the account database, not from `HOME`; the harness ends only the processes its session started; a
crash report of the copy fails the session through the guard (`vscode_guard.py`).
