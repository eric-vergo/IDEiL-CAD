# Frame pacing and the frame loop

How the GUI decides when to draw a frame, how frames that follow each other are spaced at the display's
refresh rate, where the window system's events are polled, what an idle window does, how background
work wakes the loop, how IDEiL's threads and child processes are scheduled, how a frame is traced,
and how the GUI's single Lean loop reaches AppKit and Metal on the process's main thread. The GUI shares its
loop with the terminal UI; the events that loop feeds the reducer are described at the end.

Where it lives: `IdeilGui/Loop.lean` (`step`, `readInput`, `present`, `tickPlan`, `sameShown`,
`liveResize`), `Ideil/UI/App/Loop.lean` and `Ideil/UI/App/Shell.lean` (the shared loop: `applyEvents`,
`afterTick`, `tickOnce`, `runWith`, `Shell`), `c/ideil_gui_pace.c` (the pace), `c/ideil_gui_link.m` (the display link), `c/ideil_gui_refresh.c` (its
refreshes and the wait for one), `IdeilGui/Pace.lean` (the link's rules),
`c/ideil_native_clock.c` (the uptime clock on the trace clock), `c/ideil_gui_nwin.m` (the
event poll and the refresh rate),
`c/ideil_gui_trace.c` (the frame's end, taken apart, and its stamps), `c/ideil_gui_idle.m` (the idle
wait), `c/ideil_gui_main.c` (the process entry and the main-thread job queue), `c/ideil_gui_runq.c`
(the queue of cell runs), `c/ideil_gui_frame.c` (the canvas), `IdeilGui/FrameTrace.lean` (the trace format),
`scripts/trace-stats.py` (its reader), `Ideil/Rt/Qos.lean` and `c/ideil_qos.c` (scheduling classes),
`c/ideil_spawn.c` (spawn attributes), `Ideil/UI/Event.lean` and `Ideil/UI/AppMsg.lean` (events).

## The problem

1. A moving view (a scroll, a smooth-scroll ease, a drag) must be drawn at the display's refresh rate,
   120 frames a second on a 120 Hz display, 60 on a 60 Hz one.
2. Input that arrives while the loop idles must be read and drawn in the frame it wakes, not one frame
   later; an event for a native view (a web page's scroll) must reach that view at once.
3. A window in which nothing changes must draw nothing and use next to no CPU.
4. An answer the user waits for (new goals after a cursor move) must be drawn when it arrives, even
   while the loop idles.
5. Under load the thread that draws and the engine worker of the file the user looks at must keep
   running ahead of builds and parked workers.
6. The parity gates (`vscode-parity.md`) need, for every frame, when its input arrived, when its work
   ended and when it was presented, next to the layout it drew.
7. Cocoa, and so the window and its drawing, run only on the process's main thread, while the Lean runtime runs
   a program's `main` on a thread of its own.

## The design

### One step, one frame

`IdeilGui.step` is one loop iteration. It polls the window system's events first
(`Backend.gatherInput`: the native view's `ideil_native_pump`, through `ideil_gui_poll_events`), then
`readInput` gathers the frame's events (keys, mouse, menu choices, documents, web events, the close
button) and turns pixel positions into cells through the frame's hit map; the shared loop updates the
state, runs the commands and polls the engine hooks every `pollMs` (100 ms, the terminal's tick);
`present` draws the frame, holds it, or waits in `Backend.idle` when nothing changed. The frame's end
(`ideil_gui_end_frame`) is the flush, the present and the pace's wait, and nothing more.

**Why the poll is at the step's start.** A poll at the frame's end would leave an event that wakes the idle
wait only peeked by the wait: a whole frame would be drawn without it and the event read and drawn one
frame later, and an event for a native view would be dispatched by AppKit only at that poll. With one poll at
the start of every step, the input that woke the wait is read in that step and drawn in that frame,
and an event for a web view is dispatched by the first thing the step does. Two polls per step were
rejected: the queue's motion state (the pointer's place at the last drain, from which "moved" comes)
is read once per step, and two polls would be two places to reason about. A step polls after a drawn frame, a held frame, or an
idle wait that an event ended; after an idle wait that timed out it skips the poll (`IdeilGui.pollDue`),
because the wait saw an empty queue and a later event ends the next wait at once. An idle editor thus
makes no extra trip to the main thread.

**A wake that changes nothing draws nothing.** An idle wake does not by itself ask for a frame. A
wake whose event changes nothing (a web page's scroll, which AppKit routes to the page's own view; a
wake-up event; a pointer move inside the same cell) draws nothing; an event that changes the state
goes through `readInput` and asks for its frame.

**Live resize.** AppKit's live-resize loop runs inside the poll. While it runs, the loop's thread draws
live frames from inside it (`liveResize`, installed with `Backend.setLiveHook`) of the state last drawn
(`liveShown`, set around `gatherInput`), and the same step then reads the new size and draws its own
frame at it. The trace therefore follows the order of the presents. See `live-resize.md`.

### The decision: draw, wait or hold

`IdeilGui.tickPlan` is the pure decision of each tick, from `TickIn` (whether something drawn changed,
whether a timed change is due, whether a frame was drawn before, whether the backend wants a frame,
whether a slider fades or a smooth scroll eases, whether an engine answer changed the infoview,
whether work only a drawn frame finishes is pending, and the times of the last input and frame):

- **idle**: nothing changed, nothing is due, the backend wants nothing: no frame; wait for input up to
  16 ms while input is recent (in the last second, with a frame in the last 500 ms), else `bgIdleMs`
  (200 ms).
- **hold**: a frame only background work wants (no input for `bgQuietMs`, 300 ms; nothing fading or
  due; no engine answer that changed the goals) is held until `bgFrameMs` (500 ms) after the last
  drawn frame, so background progress is drawn at most twice a second.
- **draw**: otherwise.

**A background frame that would show what is shown is not drawn** (`IdeilGui.sameShown`,
`IdeilGui.sameScreen`). For a frame that background work alone asked for, the composed screen is
compared with the one drawn last: its cells, chrome and pixel ops, images, tiles, cursor, web views and
formula count. If they are equal, nothing is presented. With the status bar hidden (the default) an
engine update of the worker's memory is not on screen, so it draws nothing. A per-field rule ("a memory
update needs no frame while the status bar is hidden") was rejected because every new place that shows
engine data would have to keep it in step; the comparison costs one pass over the cells, and only in
such frames. Every other producer of a frame either changes the state the screen is made from or
forgets the shown frame (`Shell.prev`: a resize, a zoom, a native dialog, a web view's change), which is
always drawn.

**The 200 ms idle wait stays.** Each idle timeout runs the tick (the engine poll, the disk check every
2 s, the lexing of the visible rows, which is cached) and draws nothing. Background jobs' answers, the
terminal panel's output and the engine's progress are polled, not pushed, so a longer wait would delay
what they show by up to that wait. The engine watchdog reads its worker's memory and CPU time in process
(`Ideil.Rt.Proc.sample`, `c/ideil_procinfo.c`, with `ps` as the fallback), so sampling starts no
process.

**The loop's wake on an engine answer.** An answer whose goals differ from the last answer's wakes a
running idle wait from the answer's task (`ideil_gui_wake_loop` in `c/ideil_gui_pace.c`, which ends the
wait through `ideil_gui_wake`) and sets `Shell.answerFrame`, which `tickPlan` never holds back. So new
goals are drawn when they arrive, not at the end of the idle wait or of the background-frame spacing.
No answers come while the window is idle, so idle CPU is unchanged. An open web tab does not shorten the
wait either: the wait runs the main run loop, where WebKit's work happens, and every event a page sends
to Lean ends it (`ideil_gui_wake`).

### The pace

Frames that follow each other are one refresh of the window's display apart, and each present waits
for the refresh after it. The loop's decision stays in Lean (`tickPlan`: draw, wait or hold); the pace
only supplies the clock (`c/ideil_gui_pace.c`, `ideil_gui_pace_wait`, after the present).

**The display link.** The clock is a display link (`c/ideil_gui_link.m`): the `CADisplayLink` of the
window's view (`NSView`'s `displayLinkWithTarget:selector:`), so it follows the window from one display
to another and ticks at that display's rate, the top rate of a variable-rate (ProMotion) display
(`preferredFrameRateRange` at the fastest display's `maximumFramesPerSecond`, or at
`IDEIL_GUI_REFRESH=<hz>`). A window on no screen (a background instance, parked off every screen) takes
the main display's link. The link runs on a thread of its own with a run loop: the main thread serves
the Lean thread's jobs and runs no run loop between them, so a link added there would tick only inside
the poll and the idle wait. Each tick (its time on the trace clock, through `c/ideil_native_clock.c`,
and its period) goes to `c/ideil_gui_refresh.c`: the phase of the refreshes, a count, and a user
event on the pace's kqueue. After a present, the wait ends at the first refresh after it, so a frame is presented
at most once a refresh and the next frame's work starts at a refresh. When a tick came in the last
four refreshes (`Pace.Rules.window`), the wait is a critical kqueue timer at that refresh's time (the last
tick's time plus
whole periods): one wake of the main thread, where waiting for the tick itself needs the link's thread
to run first, one more wake that load can delay. Without a recent tick (the link starting again after an idle stretch) the wait is for
the next tick. A wait that neither ends within one and a half periods (`Pace.Rules.capPermille`)
returns (a link that stopped: an occluded window, a display that went away), and the trace records
it (`k=0`).

**The link stops when nothing moves.** A tick that no frame waited for in the last two refreshes
(`Pace.Rules.pause`) pauses the link from its own thread; the next wait, after the next drawn frame,
starts it again (`ideil_gui_link_want` clears the stop flag, `ideil_gui_link_resume` sends a block to the
link's run loop, which runs after the tick that paused it). The stop and the start are two threads on two
atomic values, the count of the last wait and the stop flag: the tick sets the stop flag first and then
reads the count again, and the wait sets the count first and then reads the flag (sequentially
consistent atomics of stdatomic.h). So when a frame's wait comes between the tick's first look and its stop, one of
the two sees the other: the tick lets the link go on, or the wait starts it again. A link that is paused
while a frame waits cannot happen. An idle window therefore gets no ticks, and
idle CPU is that of the idle wait alone. The first frame after an idle wait is drawn at once (the
loop's decision); its present then waits for a refresh like every other.

**The numbers are Lean's.** `IdeilGui.Pace.Rules` holds the pause count (2 refreshes), the window of
the phase (4 refreshes) and the cap of a wait for a tick (1500 thousandths of a refresh), with the reason
for each default; `rlPaceLink` gives them to `c/ideil_gui_refresh.c` before the link starts, and the C only
applies them. What stays in C is how the display's rate is read for the timer: the accepted range (24 to
480 Hz), the 60 Hz fallback and the half second after which the rate is asked again, which describe the
system's answer, not the pace.

**The link and its thread last as long as the process.** The thread runs its run loop for ever, and
the link is never invalidated: the process ends with its window, and the system takes both with it. From
the window's close (`ideil_gui_close` calls `ideil_gui_pace_closing`) the next tick pauses the link and
prints no `ftk` line, and no wait starts it again, so no trace line comes from the link during the exit.

**What the tests show.** `ideil-native-test` (`LeanTests/LinkPace.lean`) drives `c/ideil_gui_refresh.c`
without a link through a test object (`c/ideil_gui_refreshtest.c`): the pause count from the rules (two
values), the interleaving above, made in one thread by a hook that runs a frame's wait inside the tick
between its first look and its stop flag (`ideil_gui_pace_between`; the product's is empty), the phase
of a recent tick with two windows, the cap with two values (the wait ends at the cap and not later than
half a refresh after it, a wall-time bound that is not comparable under load), and the close. Each of these
fails with the matching mutation of the C: no second look, a cap twenty times longer, the window or the
pause written as a constant. `tests/gui/pace_check.sh` measures the link in the running app.

**One switch.** `IdeilGui.Native` starts the link once, after the window opened (`rlPaceLink`); with
`IDEIL_GUI_PACE=timer`, or where no link can be made (no display), the pace is a timer on the same
kqueue, and `ft-pace` in the trace says which. Both share the frame's end, the trace and the loop;
only the event the wait ends on differs.

**The timer.** Consecutive frames end on a grid one interval apart (the next slot is the last slot plus
one interval), so a late wake does not push every later frame back; after a pause longer than one
interval the grid starts again at that frame, which does not wait. The rate is the window's display's
(`ideil_gui_display_hz`: `NSScreen`'s `maximumFramesPerSecond`), asked on the first frame and again on
the first frame half a second after the last query; an unknown rate (0, or outside 24 to 480 Hz) is 60,
and `IDEIL_GUI_REFRESH=<hz>` fixes it. The timer is a one-shot kqueue timer with `NOTE_CRITICAL`, which
the kernel does not coalesce (a plain `mach_wait_until` in a process that is not frontmost woke about
1.3 ms late on average), with `mach_wait_until` as the fallback when the kqueue cannot be made. The
timer is not phase-locked to the display.

No frame-rate cap on battery: IDEiL follows VS Code, which has no setting for one.

### The frame trace

With `IDEIL_GUI_TRACE=1` every drawn frame logs one `ft` line on stderr from the Lean side and one `ftc`
line from C, and each idle wait one `fi` line (format in `IdeilGui/FrameTrace.lean`; live frames also
with `IDEIL_GUI_LIVE_LOG=1`). `ft` holds the step's start (taken right after the step's poll, so the
live frames of a resize inside it are not counted as the frame's work), the idle wake, the hand-over to
the backend and its return, the layout as drawn (cell, text x, side bar and infoview widths, editor card,
scroll positions, caret), the wheel events, and `why`: what asked for the frame (the pacing flags and the
causes the loop noted with `Ideil.UI.noteCause`, such as `key`, `mouse`, `resize`, `job`,
`engine:<fields>`). `ftc` holds the work's end, the present, the poll's start and the one before it
(`qp`), the frame call's end, the pace's interval (`r`) and the refresh of the display link that the
pace's wait ended at (`k`, 0 for the timer or a wait that timed out); `ftk` one tick of the link; `fwh` one
scroll event of the native view; `ft-clock` the C and Lean clocks once at start-up; `ft-pace` the
pace's source.

**The frame's end taken apart.** The frame's end calls the drawing interface's flush and present
(`ideil_r_flush`, `ideil_r_present` of `c/ideil_r.h`), then the pace, with the poll at the next step's
start, and stamps between them (`c/ideil_gui_trace.c`), so the present's time and the wait's are told
apart. A single call that flushed, presented, waited and polled would leave the gates an estimate of
what they gate.

**One clock.** The C stamps read `clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW)`, the clock Lean's
`IO.monoNanosNow` reads on macOS through libc++'s `steady_clock`, so C and Lean stamps subtract
directly with no new foreign call. Each run prints `ft-clock` (C while the window opens, Lean right
after), so a wrong clock would show as a difference of a sleep's length.
AppKit's event times and the display link's ticks are on the uptime clock (`CLOCK_UPTIME_RAW`), which
stops while the machine sleeps; `c/ideil_native_clock.c` adds the difference, read between two reads
of the uptime clock (the try with the shortest gap of four), so a thread stopped between two reads
does not move a stamp. Read once each, one after the other, the two clocks put a stamp up to several
µs early whenever the thread stopped between them.

**The input's arrival.** The native view stamps each event with the event's own time
(`NSEvent.timestamp`, on the trace's clock), so the `in` of an `ftc` line is the frame's first input's
arrival, exact (`native-view.md`). The trace also keeps the bounds the loop allows: an event drained in
frame N arrived after frame N−1's step began (before that, the idle wait would have woken on it; when it
did, the wake is the arrival) and before the poll that took it. Scripted input (`IDEIL_GUI_SCRIPT`)
enters at the step's start without the window; for it the trace gives the step start to the present. `scripts/trace-stats.py` turns a trace into the parity figures: frame rates, the
share one refresh apart, input to swap, `wake_to_poll` (an idle wake to the poll that dispatches the
event), `woken_without_input`, scroll distances and the layout's stability during a resize.

### Scheduling classes and spawn attributes

macOS schedules by quality-of-service class (user-interactive, user-initiated, default, utility,
background); under load the higher classes keep the performance cores. IDEiL gives each thread and
child the class of what it does (`Ideil.Rt.Qos`):

- the Lean thread that runs the editor's loop, in both front ends: user-interactive
  (`Qos.setSelf` at start-up, `Ideil/Cli.lean`, `IdeilGui/Entry.lean`);
- the engine worker of the active file: user-initiated's priority (`Qos.keepWorkerClass` in the worker);
- a worker whose file is not shown in an editor group (parked): utility's priority, its reader thread the
  default's (`Engine.setParked` from the parent, `Qos.park`);
- builds IDEiL starts by itself (a blueprint rebuild on save, the Library's and the code site's builds):
  clamped at utility at spawn (`SpawnArgs.qos`, `posix_spawnattr_set_qos_class_np`; everything they
  start inherits the clamp); a build the user starts runs at the normal priority
  (`Ideil.Project.buildQos`);
- everything else (git, the Lake queries the editor waits for): inherited.

Three documented system rules shape the worker's part. A thread's class can be set only by the thread
itself (`pthread_set_qos_class_self_np`), and the threads the Lean runtime starts for tasks, where
elaboration runs, begin without one and offer no hook at their start. A process that is not an
application in front (a child of the editor) has its classes capped at the default's priority. And a
spawn attribute can only lower a child's class. So the worker sets every one of its threads with Mach's
precedence policy (`thread_policy_set(THREAD_PRECEDENCE_POLICY)`) to the default's priority plus an
offset: +6 gives 37 (user-initiated's), −11 gives 20 (utility's) (`Level.importance`, `Qos.threads`), and
re-applies it every `periodMs` (100 ms) so that threads the runtime starts later follow; that is one
`task_threads` call and one `thread_policy_set` per thread. The worker's threads are never given a class
of their own, since a thread with one cannot be put below that class's priority. The process's main
thread is left out (its port is noted by a constructor before `main`): in a Lean program it only waits
for the thread that runs `main`, and a waiting thread lends its priority to the one it waits for, so
raising it once would hold the reader up when the worker is parked. Left alone it lends the default's
31, so a parked worker's reader thread stays at 31 while its other threads go to 20; the reader is idle
while its document is not active. Rejected: per-thread classes (impossible for the runtime's threads,
and capped anyway), a foreground task role (the window server's to give), and the process-wide
background policy (`setpriority(PRIO_DARWIN_PROCESS, …, PRIO_DARWIN_BG)`, wrong for an active worker and
harsher than utility for a parked one).

**Parking by signal.** SIGUSR1 parks a worker and SIGUSR2 makes it active again; `c/ideil_qos.c`'s
handlers set a flag that the same 100 ms loop reads. A signal reaches the worker while its reader thread
is busy with a mutation and needs no answer, where a protocol request would wait behind that mutation.
The parent sends them only after the worker's `hello` (before its handler is installed, SIGUSR1 would end
it) and keeps the level, so a worker replaced while parked is parked from its `hello`.

**Spawn attributes** (`c/ideil_spawn.c`, every `Ideil.Rt.IO.spawn`): only descriptors 0 to 2 reach the
child, every signal at its default action and none blocked, optionally a process group, the class clamp
above, and, when this process has a task-level `EXC_CRASH` handler (as a process started from a
terminal whose host installs a crash reporter does), the child's crash, resource and guard exception
ports reset, so a child that aborts is reported by the system's own crash reporting. A process launched
by launchd (Finder, the Dock) has no such handler, and its children keep the system's defaults.

### AppKit and Metal on the main thread

The Lean runtime runs a program's `main` on a new large-stack thread, with no option to stay on the
caller's thread, while Cocoa (and so the window, its input and its drawing) must run on the process's
main thread. `ideil-gui`
is therefore linked with its own entry point (`-Wl,-e,_ideil_gui_entry`, `lakefile.lean`): after the
loader's initializers, `ideil_gui_entry` (`c/ideil_gui_main.c`) starts the normal C `main` (Lean's,
unchanged) on a second thread and serves that thread's jobs on the main thread with one mutex, one
condition variable and one job slot. `ideil_gui_on_main(block)` runs the block inline on the main
thread and otherwise hands it over and waits for it. The Lean thread ends the process with `exit`.
Engine tasks run on Lean's task threads as everywhere else; the main thread does nothing but the window
system and drawing. Only `ideil-gui` links this entry point. Overriding the runtime's `lean_run_main`
is not possible (it sits in the runtime's static library next to symbols IDEiL needs), and
`dispatch_main` with jobs sent to the main queue runs those jobs on a worker thread.

Each hand-off costs about 10 µs, so the cell runs a frame draws (a few hundred) are not one job
each: a run from the Lean thread is copied into a queue (`c/ideil_gui_runq.c`), and the main thread
draws the queue before each job it runs for that thread, so the runs are drawn in the order sent and
before any later call; a full queue is drawn at once.

**The canvas.** The renderer sends only the cells that changed (`IdeilGui.Render` on
`Ideil.Term.Screen.diff`, the terminal's diff), while each frame is composed anew. So the cells are drawn
into an off-screen target the size of the window (`c/ideil_gui_frame.c`), which is composed onto the
window each frame; when the window's pixel size changes the texture is recreated and every
cell is repainted.

A window has some ten thousand cells, most of them blank, so the two passes over all cells of a frame do
their work once for each run of cells that repeat. `Screen.fillDefaults` gives equal cells one object, and
`Screen.rowDiff` compares objects before their parts and takes over the result of the cell before where
both rows repeat it. Both are proved equal to the plain pass over each cell
(`IdeilProofs.Term.Screen.fillDefaults_eq`, `rowDiff_eq`). A comparison by value stays behind each
comparison of objects, so no result depends on what is shared.

### Events and the shared loop

`Event` (`Ideil/UI/Event.lean`) is what the reducer is fed (`State.update : State → Event → State ×
Array Cmd`): keys with modifiers, mouse reports, focus, a resize, the window's close button, the clock
tick, and the answer of an asynchronous job (`Event.app`, carrying an `AppMsg`). `AppMsg` lives in its
own dependency-free module (`Ideil/UI/AppMsg.lean`), below both `Event` and `State`, so that neither
import makes a cycle. GUI character events carry no Alt: on macOS Option composes characters
(Option-x is `≈`), which are text; Alt reaches the reducer on key events only.

Both front ends run one loop (`Ideil/UI/App/Loop.lean`): `applyEvents` (a tick with the shell's clock,
then the events, presses before the batch's earlier wheel events, `pointerFirst`, through `update` and
`runCmds`, then `State.afterEvents`; an exception from one event's commands is reported and the next
event goes on), `afterTick` (the engine told of an edit, the recovery copy refreshed, the hooks polled
at most every `pollMs`: 0 in the terminal, 100 ms in the GUI), `tickOnce` (one iteration) and `runWith`,
which iterates it for the terminal. `IdeilGui.step` is `tickOnce` with the backend's input and present,
so the stub tests drive the GUI one frame at a time. `stampClicks` counts double and triple clicks.

**The close button and the quit key.** The close button becomes `Event.closeRequest`, which the reducer
treats like the quit key: with recovery copies kept the app quits at once, otherwise an unsaved buffer
asks, and the loop ends only on `Cmd.quit` (`recovery-and-hot-exit.md`). The quit key with a dialog
open (Cmd-Q, which the macOS menu bar hands on as Ctrl-Q with Cmd held) closes the dialog without an
answer and runs the quit command (`State.dialogLeave`); a quit question ignores the key
(`State.quitDialogOpen`). This follows what VS Code does with the native
dialogs a macOS user meets by default. Keeping the dialog modal for the quit key, or quitting at once
whatever the dialog, were rejected: the latter would skip the quit question where no copies can be
written. The scripted harness (`IdeilGui.Script.wrap`) presses its quit confirmation again while the app
still runs, so a question that comes after the first press is answered too.

## Alternatives considered

- **The present's wait as the only pace** (`nextDrawable` blocking until a drawable is free): a
  hidden or occluded window takes no drawable, so it cannot be the only pace.
- **The screen's answer in the trace**: the drawable's presented handler runs on a Metal thread. It
  writes the frame's number and `presentedTime` into a ring of 64 atomic slots (c/ideil_gui_trace.c),
  which the main thread's poll drains into `ftp` lines; the handler is added only when the trace is on.
  Rejected: printing from the handler (its lines would interleave with the main thread's `ftc` lines
  and run outside the trace's single writer), a lock (the main thread would wait on a Metal thread), and
  posting a block to the main queue (the loop does not run the main queue between its steps). The
  `d` flag on `ftc` stays apart: a queued present is not a shown frame.
- **The timer as the pace**: it is not locked to the display, so a frame can land a refresh late; it
  stays as the fall-back behind the switch.
- **The link on the main run loop**: the main thread runs no run loop between the Lean thread's jobs,
  so the link would tick only inside the poll and the idle wait.
- **`CVDisplayLink`**: deprecated in favour of `CADisplayLink`, and it does not follow the view's
  display by itself.
- **Pausing the link from Lean on every idle tick**: one more call per transition, and a link that a
  missed call left running would cost CPU while idle; a link that stops itself when no frame waits
  cannot be left running.
- **The pace's numbers in C** beside the mechanism: the executor holds no policy, and a number in
  Lean is documented and tested with the rest of the GUI's rules.
- **A stop decided and set without a second look** (the tick reads the count, and sets the stop flag
  after it returns): a frame's wait between the two sees a running link and does not start it, so the
  link stops while that frame waits. A "wanted" flag that the wait sets and the
  tick honours needs the same second look; a lock around both would put a mutex on the main thread's
  path every frame.
- **Stopping the link thread at the window's close**: the process ends with the window, and an
  invalidate from the main thread while the tick runs on the link's thread needs its own handshake.
- **Waiting for the tick event alone**: the tick reaches the main thread only after the link's thread
  ran; the timer at the link's phase wakes the main thread directly at the refresh.
- **Waiting only until the next tick when the frame overran**: a frame then presents twice in one
  refresh; the wait for the tick after the present gives one present a refresh.
- **A poll at the frame's end with an extra poll after an idle wake**, or **a poll at both ends**: two
  places to reason about, and the queue's motion state would be read twice a step.
- **A per-field rule for background frames** instead of the screen comparison.
- **A shorter idle wait** for engine answers: costs idle CPU; the wake from the answer's task does not.
- **A longer idle wait when nothing is pending**: background answers are polled, so they would be
  delayed.
- **Sampling the worker less often** instead of reading its memory in process: it would slow the
  watchdog's restart of a runaway worker.
- **Raising the worker with QoS classes, a task role or the background policy** (see Scheduling).
- **A protocol request for parking**: it waits behind the worker's current mutation.
- **Lowering the worker's main thread at start-up** to remove the reader's floor: a child's main thread
  starts at its own class, and lowering it before the runtime initialises every module would slow every
  worker's start-up for an idle thread's priority.

## Measurements

Where a figure below names no machine or no date, it was not recorded.

The full tables are in `docs/measurements/smooth-scrolling.md`, `docs/measurements/vscode-parity.md`
and, for the display link against the timer, `docs/measurements/display-link.md`.

- **The display link** (2 December 2026, Apple M2 Ultra, one 60 Hz display, hidden instances, load 5
  to 8). These are scheduling figures: when a frame's wait ended and its present call returned,
  against the link's ticks; a hidden window acquires no drawable, so none of these frames was shown
  (each frame's `ftc` `d` flag and `ftp` answer, `trace-stats.py`'s `drawable` and `presented`). Typing 60.0 frames a second with every
  key frame scheduled on tick; a notch stream 59.9 to 60.3 frames a second with 100 % of the frame
  pairs scheduled on tick in three runs (98.2 % at load 13 to 24); keystroke to the present call's
  return 2.93 ms median, 3.42 ms p95 (the timer in the same build: 3.34 and 4.03 ms; not comparable
  with the GL build's keystroke to a real swap until measured on a visible window,
  `docs/hand-tests/frame-pacing.md` check 7); idle
  CPU inside an idle step 0.4 % (timer 0.7 %), 0.5 % for a visible idle window; after the last frame
  3 ticks, then none. The link at 120 Hz was not measured: no 120 Hz display was connected.

The figures below are of the timer pace (on the GL build where named).
All IDEiL figures are from hidden background instances (never frontmost, off screen, so the window
server's compositor is not in them) on a 120 Hz display, through the frame trace and
`scripts/trace-stats.py`, November 2026; the machine was shared with other builds and suites, and the
rates and latencies move with its load.

- **The pace**, scripted typing with frames back to back, load average 3 to 11: 117.6 frames a second,
  98.9 % one 120 Hz refresh apart, frame interval 8.37 ms median, the waits ending 8.334 ms apart
  (8.323 to 8.345 ms between the 5th and 95th percentile). At load 14 to 18: 110.8 frames a second, 94.1 %
  one refresh apart; taps 112.1 and 89.5 %. With `IDEIL_GUI_REFRESH=60` the trace records a 60 Hz pace.
- **An idle wake to the event's dispatch** (`wake_to_poll`), load 14 to 18: 0.03 ms median, 8.75 ms p95
  for taps; 0.03 ms median, 0.13 ms p95 for a stream of precise scroll deltas (n 85). This does not
  depend on load.
- **Input to swap**, exact (the input woke the idle loop), taps posted into the app's own event queue so
  they take the window's input path (measured on raylib's window and its OpenGL surface): 7.2 ms
  median, 25.9 ms p95 (n 16) at load 14 to 18; 6.0 ms median,
  12.0 ms p95 (n 16) at load 44 to 60 with the loop thread at user-interactive. Of 12 taps, one woken frame
  was drawn without its input (a wake whose event was not an input).
- **Idle CPU** of the GUI process on `ok.lean`, 10 s: 1.3 to 2.7 % of a core at load 30 to 57; 0.60 %
  after five eased smooth-scroll notches, with no frame drawn after the last moving one; the parity run's
  idle row 0.8 % inside an idle step. `tests/gui/idle_cpu.sh` gates it below 3 %.
- **Worker scheduling** (`ideil-engine --engine supervised --goals` on a file importing Mathlib, wall time,
  interleaved with a build without the classes, three runs per condition, November 2026): the machine's
  one-minute load average was 61 to 117 on 24 cores, so the burners' ratio cannot be read from these runs;
  in the same conditions the worker with its classes finished 16 to 22 % sooner. The time from a tab
  switch to every thread of the newly shown worker at the active priority was 86 to 241 ms beside 32
  default-class burners and 79 to 180 ms without them; the old worker was parked 185 to 418 ms after the
  press.

VS Code, for comparison (the pinned copy on an Apple M2 Ultra, 120 Hz, November 2026): key to swap
5.3 ms median, 10.9 ms p95; idle CPU of the whole tree 1.7 % with an elaborated Lean file.

## What is tested and what is proved

Nothing in this note is proved; the pace and the scheduling are properties of the running system.

- `LeanTests/FramePace.lean`: `tickPlan`'s table (when a tick draws, waits and how long, holds; never
  holding a frame that shows new goals), the poll before any input is read, input the poll delivers drawn
  in that step, no frame from a bare wake (checked once the jobs the first step started have answered,
  since an answer asks for its own frame), no frame while a job has not answered and its answer taken
  in the next step, the poll skipped after a timed-out wait, a resize inside the poll drawn live and
  then at the new size.
- `LeanTests/IdleFrames.lean`: a background frame whose screen is the one shown is not drawn; one with
  recent input or a changed screen is.
- `LeanTests/FrameTrace.lean`: the trace's lines and fields.
- `LeanTests/SpawnClass.lean`: a build IDEiL starts runs at utility's priority (every thread at most 22)
  and a build the user starts at the normal priority; a parked worker's threads at utility's priority except
  the main and reader threads, an active worker above the default class's priority (a thread at 33 or more), a worker started while parked parked from its `hello`;
  `SpawnArgs.qos`, `Qos.setSelf` and `Qos.current`.
- `LeanTests/QuitFromDialog.lean`: the quit key from a dialog with and without recovery copies, and on the
  quit question.
- `tests/gui/idle_cpu.sh`: the GUI's own CPU over 10 s of idle, with an editor and with a web tab in
  front.
- `tests/gui/pace_check.sh`: a hidden instance scrolled by a stream of wheel notches through the
  window's own scroll input. First, whatever the load: the display link paces it and ticks, the same
  run with `IDEIL_GUI_PACE=timer` is paced by the timer with no tick, and every frame's trace says
  whether it acquired a drawable, and on a hidden run none acquired one and none reached the screen (a
  failure there fails the check; it is never a skip). Then, when the
  run is comparable: the frame pairs are scheduled on tick (the second frame's present call returned
  in the tick interval the first frame's wait ended on, its own wait ended on the next tick): at least
  98.9 % at a one-minute load of at most a quarter of the core count, at most two pairs off tick up
  to half the core count, not comparable above it or with fewer than 100 pairs; those waits end within a quarter of a refresh after it (95th percentile), at most 3 ticks
  come after the last frame and none in the next second. It runs in `scripts/qa.sh` (stage `pace`) and
  in the locked tail of `scripts/accept.sh` (which passes `--no-pace` to its `qa.sh`); its classifier's
  self-test runs in the stage `gate-selftest` and in `scripts/gate.sh`. `scripts/trace-stats.py`
  computes the figures (`link`, `drawable`, `presented`, with its self-test).
- `tests/gui/native_view.sh` (`LeanTests/NativeView.lean`, `clock`): 200,000 uptime times turned
  into the trace clock each lie within 1 µs of the trace-clock reads around them.
- `tests/gui/native_view.sh` (`LeanTests/LinkPace.lean`): the refreshes of `c/ideil_gui_refresh.c`
  without a link: the pause count, a frame's wait between a tick's decision to stop and its stop flag,
  the phase, the cap of a wait, the close (see "What the tests show").
- `scripts/parity.sh` with `tests/parity/ideil/parity.py` (`vscode-parity.md`): the rate, the share one
  refresh apart, input to swap and idle CPU, gated or reported per row.

## Known limits

- With the display link a frame whose work runs past the refresh shows a refresh late; the link
  does not drop the next frame's work to catch up. With the timer (`IDEIL_GUI_PACE=timer`, or no
  link) the pace is a timed wait not locked to the display. Whether the present itself blocks on a
  visible window is the window server's behaviour and is not relied on.
- A background instance (a window on no screen) is paced by the main display's link, not by the
  display a visible window would be on.
- The OS input path before the event's own timestamp is in no figure.
- Background work is polled: what it shows can wait up to the 200 ms idle wait (engine answers that
  change the goals excepted).
- A parked worker's reader thread stays at the default class's priority.
- Every measured figure comes from hidden instances; a frontmost window and the compositor are judged by
  hand and by the live-resize checks (`live-resize.md`).
- No frame-rate cap on battery.
