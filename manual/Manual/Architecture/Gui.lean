/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta
import Ideil.UI.EngineBridge.Requests
import IdeilGui.Loop
import IdeilGui.NativeView
import IdeilGui.Native
import IdeilGui.Compose
import Ideil.UI.Composition
import IdeilGui.Stub

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open IdeilManual

#doc (Manual) "The GUI Shell" =>
%%%
tag := "arch-gui"
htmlSplit := .never
%%%

{api}`IdeilGui` is the shell of the macOS app: the window, its frames, its input, its menus, dialogs
and web views. It is a second front end to the same editor: the reducer, the views and the pixel
chrome of the {ref "arch-ui"}[user interface] chapters. It runs the same loop as the terminal
editor ({ref "arch-ui-shell-loop"}[The Loop]). It adds two things:

* a *backend* that can draw cells and points and report the events of a window
* a frame loop that draws only when something changed.

This chapter describes the backend interface, the threads, the frame loop and the launch. The next
chapters are about rendering and input, the web views and the other native parts, and the tests.

```
  IdeilGui.Main ─▶ Script.wrap ─▶ Loop.run ─▶ tickOnce
                        │              │       (Ideil.UI.App)
                        ▼              ▼
                    Backend:  Native (the app: C, Objective-C)
                              Stub   (the tests: a log of calls)
```

# The Backend Interface
%%%
tag := "arch-gui-backend"
%%%

{name}`IdeilGui.Backend` is a record of `IO` functions. It is the only way in which the shell
touches a window:

: Cells and frames

  * `init`
  * `beginFrame`, which tells if the canvas was lost and must be painted again
  * `drawRun`, a run of text in one style at a cell
  * `drawCursor`, `endFrame` and `size`
  * the metrics and size of the font, and the backing scale.

: The stored layers

  The decorations, the images, the operations of the pixel chrome, the tiles and the point of the
  cursor. IDEiL replaces each completely: a clear, then the items of the frame. The native backend
  keeps them in Lean, and lowers them to the primitives of each frame that it composes
  ({ref "arch-gui-render-lower"}[The Frame as Primitives]).

: Input and the window

  * keys and characters, mouse events and the close button
  * the pointer, and if it left the window
  * the clipboard and the title
  * the shape of the pointer and the appearance of the window
  * the size of the window in points
  * the inset of the title bar, and its regions that you can drag
  * focus.

: The native parts

  The menu bar and its choices, the Open dialogs, and documents sent to the running app. The web
  views: show, hide, holes, load, navigate, detach, dock, snapshot, run a script, and their events.
  The directory of the fonts of KaTeX in which formulas are drawn, and the palette.

: Multi-axis input

  {api}`IdeilGui.Ndof.Input` defines the input messages and the rule to start or stop the reader.
  {api}`IdeilGui.Ndof.Native` binds the product reader. The test app links an empty reader. The
  stub can load a recording through {api}`IdeilGui.Ndof.Replay`. {api}`IdeilGui.Ndof.Descriptor`
  reads the layout. {api}`IdeilGui.Ndof.Bits` extracts signed or unsigned fields.
  {api}`IdeilGui.Ndof.Reader` keeps a separate reading for each device. {api}`Ideil.UI.Ndof`
  defines the axes, buttons and connection status. {api}`IdeilGui.Ndof.Camera` maps buttons
  to view commands and integrates cap motion once per frame. It waits for 200 ms after the
  last turn before requesting a CPU preview.

: Waiting and live frames

  * `frameWanted`
  * `idle`, a wait of up to some milliseconds for input
  * `gatherInput`, the event poll of the window system, which is the first call of each step
  * `drawOnly` and `setLiveHook`, for frames drawn from inside a window resize.

Each field other than the core fields has a default that does what a backend without the feature
does. That is, no clipboard, no menu bar, no pixel chrome, no web views and no math.

The canvas is *persistent*. Cells that a frame does not draw again keep their content. Thus the
renderer sends only what changed. When the backend loses the canvas (a resize, a zoom, new fallback
fonts), `beginFrame` tells this, and the renderer paints all cells again. The units are these:

* cells for the grid, the cursor and the decorations
* window points for the pixel chrome, the web views and the title bar. The backend applies the
  backing scale.
* `0xRRGGBBAA` for colors.

Two backends implement the record:

* {name}`IdeilGui.Native.backend` is the window of the app. It is Lean bindings (`@[extern]`) to the
  C and Objective-C files under {file}`c/`, each documented with its exports in
  {ref "non-lean-surface"}[Non-Lean Surface]. These files draw through one native interface,
  {file}`c/ideil_r.h`, and only its backend draws
  ({ref "arch-gui-render-native"}[The Drawing Interface]). Its backend is Metal. The window, the
  input and the timing are calls of AppKit in other files: the native view
  ({ref "arch-gui-native-view"}[The Native View]).
* {name}`IdeilGui.Stub.backend` is the backend of the tests. It has no window and no native code.
  It appends each drawing call to a log as a line of text. Each input call reads what the test put
  in its refs ({ref "arch-gui-testing"}[Testing the GUI]).

Only the app links the native objects. Thus nothing native runs under test, and the tests run the
same loop as the app.

# Threads
%%%
tag := "arch-gui-threads"
%%%

Cocoa, and thus the window and its drawing, must run on the main thread of the process. The runtime
of Lean runs the Lean `main` on its own thread. The app is linked with a C entry point
({file}`c/ideil_gui_main.c`). It starts the `main` of Lean on a second thread, and keeps the main
thread to serve *jobs*:

* The Lean thread calls each binding.
* A C function that touches AppKit or Metal runs that part as a job on the main thread, and waits
  for it. Thus the calls stay in program order, and IDEiL touches the window system only where the
  window system permits it.

A hand-off costs about 10 µs, and a frame sends hundreds of text runs and chrome operations. Thus
those two are not jobs:

* IDEiL copies a run into a queue. The main thread draws the queue before the next job that it runs
  for the Lean thread, in the order sent, before any later call.
* A chrome operation goes into a store in Lean. At the end of the frame, the Lean thread gives the
  bytes of the frame's primitives to the C side, and the composition reads them. The composition is
  itself a job, and the Lean thread waits for it.

Some other calls touch only C state, and run on the calling thread. They poll the menu choices,
documents and web events in the queues, and the pointer.

```
  main thread (Cocoa, Metal)        Lean thread (the editor)
  ───────────────────────────       ────────────────────────
  runs jobs as they come  ◀──job──  rlBeginFrame, drawRun, …
  AppKit's event loop               (waits for each job)
  native view: keys, chars,         polls the queues: keys,
  buttons → ring buffers  ───────▶  mouse, menus, documents
```

The one exception to "Lean asks, the main thread answers" is a live window resize, below. It is
arranged so that Lean objects still never leave the Lean thread.

# The Frame Loop
%%%
tag := "arch-gui-loop"
%%%

{name}`IdeilGui.run` prepares the state for the GUI. It prepares the file tree shown, the key names
of the GUI, the command bar and the chrome. It also prepares the theme, and the fonts of KaTeX as
glyph faces. It opens the window, sends the menu bar, and installs the live-resize hook. Then it
repeats {name}`IdeilGui.step`, one iteration of the shared loop for each frame. A step does these
parts:

1. The event poll of the window system ({name IdeilGui.Backend.gatherInput}`Backend.gatherInput`,
   {cfun}`ideil_native_pump` through {file}`c/ideil_gui_nwin.m`). The native view fills the input
   queues. AppKit dispatches each event in the queue: the scroll of a web page goes to its
   view here. A window resize draws live frames ({ref "arch-gui-resize"}[Live Resize]). The poll
   comes first, so that the step reads and draws the input that woke the idle wait. After an idle
   wait that timed out, the queue was empty, and the step skips the poll.
2. The events that the shell makes itself: the window size of a restored session, one time.
3. {name}`IdeilGui.readInput`. It reads the geometry first. This is the window and cell sizes into
   the state, and the grid that the composed layout fits, which can be a resize. Then it reads the
   mouse events, with their points changed into cells through the hit map of the frame
   ({ref "arch-ui-chrome-hit"}[The Hit Map]). Then it reads the keys, scripted steps, and the
   pointer for the hover states of the chrome. It also reads the choices in the menu bar, documents
   sent to the app, web events and the close button.
4. {name}`IdeilGui.zoomEvents`. The zoom keys and menu items are part of the GUI itself. They set a
   new em for the editor font and become a resize. In an image tab, the zoom is part of the reducer.
5. The shared `tickOnce`, with the engine polled every 100 ms, the tick of the terminal editor, and
   the goals at the caret on each tick.
6. {name}`IdeilGui.present`.

`present` draws a frame only when something changed. A change is a state change, a timed change that
is due, or a request of the backend ({name}`IdeilGui.tickPlan`, a pure function). Examples of a
timed change are a toast that expires, and the delay of a tooltip. If nothing changed, it waits in
{name IdeilGui.Backend.idle}`Backend.idle`, on the main thread, for a Cocoa event or a timeout. Thus
an idle editor uses no CPU.

The wait is 16 ms while input is recent, and 200 ms in other cases. Input ends it immediately, and
the poll of the next step takes the event. A frame follows only if the event changed something. Thus
the scroll of a web page or a wake-up draws nothing.

An open web tab changes nothing. The wait itself runs the main run loop, where WebKit does its work.
Each event that a page sends (a navigation, a title, a click) ends the wait. Thus an idle page costs
what an idle editor costs.

Some frames only follow background work, for example the progress of the engine. After the user
stops typing for 300 ms, these frames come at most two times a second. Thus a long elaboration
does not keep the app drawing at the rate of the display. IDEiL does not draw such a frame at all
if its screen is the screen already shown ({name}`IdeilGui.sameShown`, {name}`IdeilGui.sameScreen`).
An example is an engine update that only the hidden status bar shows. Thus an idle window with a
checked file draws no frames.

IDEiL always draws a frame that work outside the screen comparison asked for. For example, the frame
that draws a formula stores the mask of the formula, filled in the background
({name Ideil.UI.Shell.framePending}`Shell.framePending`,
{name IdeilGui.TickIn.pending}`TickIn.pending`).
Each other source of a later frame either changes the state from which the screen is made, or
forgets the shown frame.

That pacing never holds an engine answer that brings new goals or workspace symbols. The bridge
wakes the loop when it marks the answer finished
({name Ideil.UI.EngineBridge.answerWake}`EngineBridge.answerWake`, `answerWoke`, and
{name IdeilGui.Native.rlWake}`Native.rlWake` through {cfun}`ideil_gui_wake_loop`). The frame that
shows it is the frame of an answer ({name Ideil.UI.Shell.answerFrame}`Shell.answerFrame`,
{name IdeilGui.TickIn.answer}`TickIn.answer`).

Before a frame, `present` does these steps:

* It sends what changed of the title, the appearance (light or dark, from the theme) and the
  palette. It also sends what changed of the shape of the pointer of the window.
* It builds the hit map of the frame.
* It composes the screen ({name}`IdeilGui.screenOf`, the pure frame of the window,
  {name Ideil.UI.Draw.frame}`Draw.frame`). The screen has the cells, the pixel chrome with the
  preview of the theme designer in it, and a tooltip.
* It draws the screen.
* In the test build only, it records the frame for the probes of the scripted runs.
  {api}`IdeilGui.Probe` keeps presented frames only when {name IdeilGui.Probe.wanted}`Probe.wanted`.
  The product keeps none.
* It makes the native web views follow ({ref "arch-gui-web"}[Web Tabs]).

The frame ends in {file}`c/ideil_gui_trace.c`. This file does the end of the frame in its steps,
without the event poll, which is the first call of the next step. It flushes and presents
the frame through the drawing interface ({file}`c/ideil_r.h`: {cfun}`ideil_r_flush`,
{cfun}`ideil_r_present`), and then waits to the pace of the display ({file}`c/ideil_gui_pace.c`).

Frames that follow each other are one refresh of the display apart. The loop decides if a frame
is necessary ({name}`IdeilGui.tickPlan`). The pace only gives the clock.

The clock is a display link ({file}`c/ideil_gui_link.m`): the `CADisplayLink` of the view of the
window. It follows the window to a different display, and it ticks at the rate of that display. On
a ProMotion display, the rate is the top rate. A window that is on no screen (a background
instance) uses the link of the main display. The link runs on a thread of its own, because the main
thread runs no run loop between the jobs of the Lean thread. Each tick gives the time of a refresh
to {file}`c/ideil_gui_refresh.c`, and goes into the kqueue of the pace. After the present, the wait
stops at the first refresh after it. Thus each frame is presented one time in a refresh at most.
When a tick came in the last four refreshes, the wait is a critical kqueue timer at the time of the
next refresh, from the time of that tick. This wakes the main thread directly. Else the wait stops
at the next tick. If neither comes in one and a half refresh intervals, the wait stops. A tick for
which no frame waited in the last two refreshes stops the link. The next wait starts it again. Thus
an idle window gets no ticks.

The tick and the wait are on two threads. The tick sets its stop flag before it reads the count of
the waits again. The wait sets that count before it reads the stop flag. Thus, when a wait comes
while a tick stops the link, one of the two sees the other. The tick lets the link continue, or the
wait starts it again.

The numbers of these rules are Lean data ({api}`IdeilGui.Pace`, {name}`IdeilGui.Pace.Rules`): the
two refreshes (`pause`), the four refreshes (`window`) and the one and a half refreshes
(`capPermille`, 1500 thousandths). {name IdeilGui.Native.rlPaceLink}`rlPaceLink` gives them to the C
before the link starts. The C only applies them.

The link and its thread stay until the process stops, because the process stops with its window.
When the window closes, the next tick stops the link and writes no trace line. No wait starts the
link again.

One switch selects the clock. {api}`IdeilGui.Native` starts the link one time, after the window
opens ({name IdeilGui.Native.rlPaceLink}`rlPaceLink`). With `IDEIL_GUI_PACE=timer`, or when there
is no display link, the pace is a timer on the same kqueue. The timer puts the ends of frames on a
grid with one refresh interval between them. The interval comes from the refresh rate of the display
on which the window is (`NSScreen`). After a pause, the grid starts again at the next frame, which
thus does not wait. The timer is a one-shot kqueue timer marked critical, which the kernel does not
coalesce. `IDEIL_GUI_REFRESH=<hz>` sets a fixed rate for the timer and for the link.

Thus a moving view (a scroll, a drag, a fade) draws at the rate of the display, and a still view
draws nothing. The split of the call also lets the frame trace stamp the end of the work of the
frame and the present.

With `IDEIL_GUI_TRACE=1`, each drawn frame logs an `ft` line ({name}`IdeilGui.FrameTrace.line`).
The line holds these items:

* the start of its step, the wake of the idle wait, the end of the Lean side and the end of the
  backend
* the layout as drawn, and the wheel events
* the scroll position `sp` of the editor
* the `lp` of the scrolled pane. These are the panes and lists that scroll by points, the OUTLINE
  section, the Key Reference and the scratchpad included. For a panel list, these are display rows
  ({name Ideil.UI.PxScroll.listWindow}`PxScroll.listWindow`).
* the width `gw` of the editor groups in points
* `why`, what asked for the frame. These are the pacing flags and the causes that the loop noted
  with {name}`Ideil.UI.noteCause`. A cause is the kind of an event, or the fields that an engine
  update set.

There is also an `fi` line for each idle wait. It tells if an event ended the wait or if it timed
out. Thus a trace counts the wakes of the loop while it draws nothing.

The C side writes an `ftc` line. It holds the end of the work, the present, the poll of the step and
the poll before it. It also holds the arrival of the first input of the frame at the native view
(the time of the event itself), the pace, and the refresh of the display link at which the wait
stopped (`k`). It also writes an `fwh` line for each scroll event, and an `ftk` line for each tick
of the display link. The Lean side writes an `ft-pace` line one time: it tells if the link or the
timer paces the frames. C and Lean read the same monotonic clock. The times of AppKit's events and
of the ticks are on the uptime clock, which stops while the computer sleeps.
{file}`c/ideil_native_clock.c` adds the difference between the two clocks. It reads the difference
between two reads of the uptime clock, and keeps the try with the shortest gap of four. Thus a
thread that stops between two reads does not move a stamp.

{file}`scripts/trace-stats.py` changes such a log into the figures that the Feel gates read. These
are frame rates, input to swap, scroll distances and the movement of the layout during a resize.
Another figure is the width of the editor groups when the side bar first changes. The module
docstring of {api}`IdeilGui.FrameTrace` gives the line format.

The trace keeps three fields for each frame. *Scheduled*: the times on the CPU when the wait of the
frame stopped and when the present call returned. This is not the time when the screen showed the
frame. *Acquired*: {cfun}`ideil_r_present` gives 1 when it got a drawable from the layer and queued
its present, and the `ftc` line records this value (`d`). *Presented*: when the trace is on, the
presented handler of the drawable tells when the frame came on the screen. This handler runs on a
thread of Metal. It puts the answer in a ring of atomic values, and the next event poll writes it as
an `ftp` line. A hidden window gets no drawable, thus the screen shows none of its frames.
{file}`scripts/trace-stats.py` counts the acquired and the presented frames separately.

Scroll events get to the reducer one by one, each with its own size:

* {file}`c/ideil_native_pointer.c` keeps the first 128 scroll events between reads. It counts all
  arrivals for the trace and drops each excess event. Both axes use the point and the modifier
  keys of the event. The point changes to canvas pixels as it does for a button press.
  {file}`c/ideil_gui_words.c` packs the offsets in hundredths (`hund`). Its Lean model is
  {name}`IdeilGui.Mouse.wheelHund`. A NaN offset is no step.
* {name}`IdeilGui.Mouse.decode` makes one mouse event of each. An event over the two axes goes on
  its larger axis, and IDEiL keeps the other as {name Ideil.Term.Mouse.cross}`Mouse.cross`.
* `Ideil.UI.update` gives it first to the classifier of the wheel, which tells a notch from a
  trackpad.
* Each surface that scrolls changes it into rows through
  {name Ideil.UI.State.wheelRows}`State.wheelRows` ({api}`Ideil.UI.Wheel`). The rules are those of
  VS Code. A notch is 50 points, and a trackpad delta is 1.25 points for each point. Option gives ×
  5, and the remainder goes to the next event. A text tab scrolls by whole points
  ({ref "arch-ui-pixel-scroll"}[Pixel Scrolling]).

IDEiL handles a wheel over the editor group without the focus on the swapped groups
({name Ideil.UI.State.swapped}`State.swapped`), and the groups then swap back. Thus that group
scrolls, while the focus, the popups, and the caret and selection of the focused group stay. The
test hook {file}`c/ideil_gui_wheelinj.c` gives the `wheel` lines of {env}`IDEIL_GUI_INJECT` to the
scroll input of the native view. Thus hidden instances test the same path.

# Live Resize
%%%
tag := "arch-gui-resize"
%%%

While the user drags the edge of a window, AppKit runs its own event loop in the event poll of the
backend. This poll is the first call of a step (`gatherInput`). It runs on the main thread, in a job
for which the Lean thread waits. Thus Lean draws no frame until the drag ends, and the window shows
the last frame stretched.

Instead, IDEiL does these steps:

1. The resize hook of the native view asks for a frame at the new size. The view has the new size
   when the hook runs. The hook sets a request and waits.
2. The Lean thread, which waits in the job queue in all cases, sees the request and runs the stored
   closure, {name}`IdeilGui.liveResize`.
3. The drawing calls of that closure come back to the main thread through a second job slot. The
   main thread serves this slot from inside the hook.

Thus Lean objects stay on the Lean thread, and drawing calls stay on the main thread, as in all
other places.

A live frame lays out the state last drawn at the new size, exactly as the resize event does. It
uses the composed grid, the pure resize of the reducer and `prepareFrame`.

It draws it completely and moves the web views. It reads no input, and runs no reducer step, no
command and no engine poll. It keeps nothing other than the positions of the web views. Thus, when
the poll returns, the same step handles the real resize, and draws its frame at the new size, with
all cells painted again. IDEiL ignores a nested resize during a live frame.

The same path serves the other resizes of AppKit. These are the zoom animation, and the entry to and
exit from full screen. Window > Zoom, the double click on the title row and the green button start
the zoom animation.

Accessibility can select an item of IDEiL's menu bar. AppKit then does the action of that item
when its run loop next runs. The run loop runs mostly in the idle wait
({name IdeilGui.Backend.idle}`Backend.idle`). Thus the idle wait serves live frames as the poll
does, with the state last drawn. `IDEIL_GUI_LIVE=off` turns the live frames off.

IDEiL does not present a live frame. A present of the Metal layer of the view gets to the screen
on its own. But AppKit shows the new size of the window with its Core Animation transaction one to
three refreshes later. The layer of the view scales all that does not fit. This is the resize
flicker: text that jumps, stretches and sharpens, and pane edges that move.

Instead, {file}`c/ideil_gui_livelayer.m` copies the composed frame into an IOSurface (the readback
{cfun}`ideil_r_readback_surface` of the drawing interface, {file}`c/ideil_r.h`). It makes the
surface the contents of a layer over the view's own contents and under the web views. It
does this in the transaction that holds the new size of the window. Thus the frame and the size get
to the screen together. The layer is fixed to the top left. Thus a mismatch can only crop, never
scale.

The window server shows the pixels of a surface as they are when it composes. A commit can take some
refreshes to get there. Thus each live frame gets a new surface of its size, which IDEiL never draws
again. The copy writes an alpha of 1 into the surface. Blending leaves the alpha below 1 at
anti-aliased edges.

The window server composites the contents of a layer as premultiplied over what is below it. Without
the alpha of 1, text and icons are bolder while the layer is shown. The Metal layer itself is
opaque.

When the loop has presented a frame after the resize and that frame is on the screen, the layer and
its surfaces go. The view then shows the frames of the loop again. `IDEIL_GUI_LIVE=swap` presents
each live frame immediately instead. This is the control with which the flicker check compares.
{file}`docs/measurements/live-resize-flicker.md` has the measurements.

AppKit sets the next size only when the live frame returns. Thus the cost of the frame is the pace
of the resize.

To follow the pointer at the refresh of the display, a live frame must fit in that time. The refresh
is 16.7 ms at 60 Hz, and 8.3 ms at 120 Hz. Take a window of about 2200 × 1100 points with two editor
groups, a web tab and the panel. A live frame takes about 1.5 ms of layout, 1.5 ms of composition
and a present. `IDEIL_GUI_LIVE_LOG=1` prints each part. The window follows the pointer at the
refresh of the display in nine intervals of ten.

Three costs were removed for that:

* Each cell write of the layout copied its full row, because the row was a shared array. Now
  {name}`Ideil.Term.Screen.set` writes in place.
* Each text run and chrome operation was a hand-off (above).
* The backend sends a frame to the GPU as one vertex buffer and one command buffer, so no rounded
  shape or clip makes the GPU wait ({ref "arch-gui-render"}[Rendering]).

# Launch and the Bundle
%%%
tag := "arch-gui-launch"
%%%

{api}`IdeilGui.Entry` is the body of the executable. It selects the engine and the checker as in the
terminal editor, and takes the editor font from {env}`IDEIL_GUI_FONT`. Then it runs the loop over
the native backend, wrapped by the script runner. Two roots run it:

* {api}`IdeilGui.ProductMain` is the product, the app as supplied (`ideil-gui-product`). It obeys
  no test hook, and links none of the C test objects. It links {file}`c/ideil_gui_nohooks.c` in
  their place.
* {api}`IdeilGui.Main` is the test build that the suites run (`ideil-gui`). It installs the test
  hooks first (`install` of {api}`Ideil.Rt.TestBuild`). Thus step scripts, injected input, shots, a
  timed close and background instances work. Its title ends with "test mode" while one is set.

IDEiL reads each hook through {name}`Ideil.Rt.TestHooks.get`, whose table only the test build
fills. Only that module names the variables. Thus the binary of the product does not contain them.
When it starts as `ideil-gui --viewer <url>`, it is only a web view. The terminal editor uses this
mode to show a site ({ref "arch-sites-viewer"}[The Viewer for the Terminal Editor]).

Before any Lean code, the start-up code of the app ({file}`c/ideil_gui_cocoa.m`) does two things:

* It gets the documents with which macOS opens it.
* It puts the `bin` of IDEiL's own toolchain on `PATH`, when that toolchain is installed. Thus
  the bundled kernel checkers and the tools find their Lean. It runs nothing to find it. In
  particular, it never runs elan in the opened folder.

The native side puts documents sent later to the running app in a queue (`open -a IDEiL-CAD x`, a
drop on the Dock icon, *Open With*). They arrive as
{name Ideil.UI.AppMsg.openPaths}`AppMsg.openPaths`. With `IDEIL_GUI_TRACE=1`, the launch logs its
phases, from `main` to the first frame.

{file}`scripts/bundle-app.sh` makes `IDEiL-CAD.app` ({name}`Ideil.AppIdentity.bundle`). It makes
the product by default, and with `--flavour test` the test build, into `dist/test/`. The bundle
holds these items:

* the executable
* the icon and the logo of the Welcome page
* the Codicons font, the Credits, and the fonts of KaTeX for the formulas
* the built manual for *Help: Documentation*
* the app's own Lean source with a manifest ({ref "own-source"}[Reading IDEiL's Own Source]).

The script stamps the identity of the bundle into the Credits and the pages of the manual. It checks
that each resource is in place, and that a product bundle holds no test hook
({file}`scripts/product-check.sh`).

Each bundle holds two build manifests in `Contents/Resources` ({file}`scripts/build-manifest.py`):

* `BUILD-INPUTS.json` names what went into the build. These are the flavor (product or test), the
  commit, tree and dirty flag, and the hash of the supplied source. Also, the Lean toolchain and the
  hashes of its key files, and the vendored dependencies. They are also the C compiler, the linkers
  and the SDK, and the build settings. The identity line names its hash (`inputs …`).
* `BUILD-OUTPUTS.json` holds the hash of each file of the bundle, and the manual as one tree hash.
  The executables are normalized: the code signature is cut off, and the identity slot is reset.
  Thus the hashes stay the same before and after stamping and signing.

The script refuses a bundle whose binaries hold a `/Users/` path other than that of the Lean
toolchain itself. It changes the *Source* links of the bundled manual to the commit from which the
app was built (`main` when the tree had uncommitted changes). The GUI links only the frameworks of
the macOS SDK.

To build the app, a macOS 26 SDK must be installed, with the Xcode Command Line Tools or with
Xcode in the Applications folder. You can select the Command Line Tools or Xcode as the developer
directory (`xcode-select`). The build uses the same SDK for the two selections. From the SDKs in
the SDK folders of the Command Line Tools and of Xcode, {file}`lakefile.lean` (`macSdk`) uses the
newest SDK that the linker of the Lean toolchain can read. That linker can read the library stubs
of the macOS 26 SDKs. It cannot read those of the macOS 27 SDKs. The build does not read `SDKROOT`
or `DEVELOPER_DIR`, and it starts no program to find the SDK. Thus the result is the same for each
way to start Lake. To use an SDK in a different folder, set `IDEIL_MACOS_SDK` to the path of the
SDK folder. Then the build uses that SDK, or stops if the linker cannot read it. A bundle and a
release do not read this variable. If no SDK is usable, the build of the GUI stops. The message
gives each SDK that the build found and the cause. Lake makes the selection when it configures
the package. If the SDK of that configuration is removed, or if the package was configured
without an SDK, the build of the GUI stops and the message tells you to configure again with
`lake -R`. `BUILD-INPUTS.json` records the SDK of the link, and the C compiler with its SDK. The
design note is {file}`docs/design/mac-bundle.md`.

*Help: Verify This Build* ({ref "verify-this-build"}[Verify This Build]) checks the running app
against these manifests in Lean, by the same rules as `scripts/build-manifest.py check`
({api}`Ideil.Project.BuildVerify`):

* It finds the app from the running program: `X.app` around `Contents/MacOS`, or an
  `IDEiL-CAD.app` next to the terminal editor.
* It reads the manifests with bounds: size, nesting, whole numbers, entry count. Each path in them
  must stay in the app.
* It walks the app without following a link, and opens only walked files, each looked up in the
  manifest. Thus a manifest cannot make the check read outside the app.
* It normalizes a program as the writer of the manifest does. It cuts off the signature by its load
  commands and resets the identity slot. It finds the slot with the `memmem` of the C library, and
  hashes with CommonCrypto through {file}`c/ideil_rtcheck.c`.
* It groups the result (source, build record, programs, other files, manual, terminal editor,
  signature), and keeps each problem for the printed form.

The shell runs it as a job on its own thread. The job gives progress at most every 100 ms, and
checks a cancel flag between files ({name Ideil.UI.AppJob.verifyBuild}`AppJob.verifyBuild`,
`verifyCancel`). The side of the reducer, a dialog that shows the progress and then the report, is
{api}`Ideil.UI.RunVerify`. The types and text of the report, shared with `ideil --verify-build`, are
{api}`Ideil.UI.VerifyBuild`. The runtime libraries of the Lean toolchain are not in the bundle, and
not part of this check. The engine checks them when it starts
({ref "arch-engine-shared-runtime"}[The Shared-Runtime Worker]).

# The Native View
%%%
tag := "arch-gui-native-view"
%%%

The app gets its window and its input from a native view of AppKit, and draws with the Metal
backend of the drawing interface ({ref "arch-gui-render-native"}[The Drawing Interface]). The app
links no library outside the macOS SDK. The test program `ideil-native-test` checks the view alone.
The design note is {file}`docs/design/native-view.md`.

: The window and the view

  {file}`c/ideil_native_window.m` makes an `NSWindow` with a minimum size of 400 × 300 points and a
  title. Its content view is the view of {file}`c/ideil_native_view.m`. The view has a layer, and
  its origin is at the top-left corner. Its size in device pixels is its size in points times the
  backing scale of the window. A change of the size or of the scale calls one hook, which draws the
  live frame of a resize ({ref "arch-gui-resize"}[Live Resize]). The Metal backend gives the layer
  of the view (a `CAMetalLayer`) before the window opens. The event code does not change for it.
  When the window loses the focus, the view forgets the modifier keys that are held. A close resets
  the state of the window and the queue of events. The close button does not close the window: the
  view records the request, and Lean decides. A quit request of the system (the Quit Apple event
  of the Dock or a log-out, and `applicationShouldTerminate:`) is the same request: the delegate of
  the window, which is also the delegate of the app, records it and cancels the quit of AppKit.
  Web views and the title bar are subviews: AppKit sends a click in a subview to that subview.

: The events

  The view packs each event into the key words and mouse words of the backend
  ({ref "arch-gui-backend"}[The Backend Interface]). {name}`IdeilGui.Keys.decodeEvents` and
  {name}`IdeilGui.Mouse.decode` read them, and the theorems about the words are about these words.
  The map from the key codes of macOS to the key numbers of the words is Lean data,
  {name}`IdeilGui.NativeKeys.table`. The key numbers are the numbers of GLFW, and the rows are the
  map of GLFW for macOS, recorded from GLFW. The window gets the map one time, when it opens
  ({name}`IdeilGui.NativeKeys.encode`). The Objective-C side does only a lookup. Text comes through
  `NSTextInputClient` ({file}`c/ideil_native_mark.m`): the view takes the committed text, so a dead
  key and an Option sequence give the composed character. The view does not send the code points
  U+F700 to U+F7FF, because AppKit uses these code points for the function keys. The same block in
  each other plane is text (for example 🟢, U+1F7E2). The marked text of an input method goes to
  Lean as messages ({ref "arch-gui-marked-text"}[Marked Text]). A modifier key gives a press when
  that key goes down, also the right key while the left key is held. Committed text gets the
  modifiers of the key event that the view handles. Outside a key event, the text gets no modifier,
  and its stamp is the time of its arrival. The view does not read the current event of AppKit. That
  event can be old: for example, Spotlight can get the release of Command.

: The arrival stamps

  Each event has the time of the event itself (`NSEvent.timestamp`), on the clock of the frame
  trace ({ref "arch-gui-loop"}[The Frame Loop]).

: Images

  {file}`c/ideil_native_image.m` decodes PNG, JPEG, GIF and BMP files with ImageIO to RGBA8 with
  straight alpha. It reads the samples of the file without a color conversion. For the test images,
  the bytes are the bytes that `stb_image` gives: a test compares them with recorded fingerprints.
  An image that has more than 2^26 pixels in its header is not decoded.

: The GUI on the native view

  {file}`c/ideil_gui_nwin.m` and {file}`c/ideil_gui_ninput.m` give the window, the keys, the
  mouse, the clipboard and the pointer to the bindings of {api}`IdeilGui.Native`, and the Metal
  archive is the drawing backend. The pace is the display link of the view
  ({file}`c/ideil_gui_link.m`), or a kqueue timer with the refresh rate from `NSScreen`.

# Marked Text
%%%
tag := "arch-gui-marked-text"
%%%

An input method (for Japanese, for Chinese, or a dead key) composes text before it commits the
text. macOS calls this text the marked text. The view does not keep a document and does not draw.
Thus, Lean decides what the editor shows and where the candidate window of the input method goes. VS
Code is the reference for what the editor shows. The design note is
{file}`docs/design/native-view.md` ("Marked text").

: The messages

  Each change of the marked text goes into the queue of the key words as one message, between the
  key words and the character words, in the order of arrival. The first word has bit 31 and the
  number of code points. Its bits 16 to 28 give the number of code points before the caret that the
  composition replaces (refer to "Replacement ranges"). Then the code points of the text come, then
  the first code point of the selected part and the number of its code points. The empty text ends
  the composition: a commit and a cancel send it. The end is always the same 3 words
  (`0x80000000`, 0, 0), also for empty marked text over a replacement range. Lean gets a maximum
  of 4096 code points of a composition, thus a message always fits in the queue. The commit adds
  all of the text. No key word
  and no character word has bit 31. Thus, the key words and the character words do not change, and
  their theorems stay true: `IdeilProofs.Gui.Compose.decode_plain` shows that words without bit 31
  give the same events through {name}`IdeilGui.Compose.decode` as through
  {name}`IdeilGui.Keys.decodeEvents`.

: The keys during a composition

  A key gives its key word before the input method gets the key. If text was marked and the input
  method takes the key (no command comes back), the view adds the word with bits 31 and 30. If no
  text was marked, the view adds this word only for a key with characters and with no modifier
  other than Shift. AppKit must not give back a command or text without a replacement range for the
  key. For example, the press-and-hold menu of macOS takes Return, the digits and the arrow keys.
  Thus, Return does not start a new line before the menu replaces the letter. Then Lean removes the
  key word before the word ({name}`IdeilGui.Compose.withdraw`), so the key does not go to the key
  map. Alt with the grave accent key keeps its key word, because it is the terminal toggle,
  and on a US layout also the grave dead key. Escape that comes back as `cancelOperation:` while
  text is marked ends the composition. `unmarkText` commits the marked text, as `NSTextView` does.
  While the input method has a key, the view holds the words that the input method sends. Then it
  puts the word with bits 31 and 30 immediately after the key word, and the held words after that
  word. When a command comes back for the key, the view puts the held words before the key word.
  For example, for a dead key and then Return, the accent goes into the line first, and then the
  line breaks. The hold measures each message against the free words of the queue when the key
  arrived. When the key word is in the queue, the hold keeps one word for the word with bits 31
  and 30. Thus, all held words go into the queue, in the order of arrival. The hold refuses a
  message that does not fit when it arrives.

: A commit is one message

  The view changes committed text into code points before it sends a word. Then it sends the word
  with bits 31 and 29 (refer to "Replacement ranges") and the code points as one message
  ({file}`c/ideil_native_commit.m`, {file}`c/ideil_native_text.c`): Lean gets all of the message
  or none of it. Empty text over a
  range sends only the word with bits 31 and 29, because `NSTextView` deletes the range then. The
  view refuses text that has no UTF-32 form (a lone surrogate) or nothing for Lean (refer to "Line
  breaks and tabs in committed text"). It then does not send the word with bits 31 and 29 either,
  because that word without its text deletes characters of the user. Each message keeps 3 free
  words in the queue for the end of a composition. Thus, the end of a composition always goes in,
  also when the queue is almost full. The view refuses a commit that does not fit. For each
  refused commit, the view beeps (`NSBeep`). With `IDEIL_GUI_TRACE=1`, the trace also writes an
  `fcr` line.
  The view does not refuse the key's own text (text without a range in its key event, with
  no marked text in that key event), because the key word acts for it. A background instance does
  not beep.

: Line breaks and tabs in committed text

  Dictation or an input method can commit text outside a key event. For example, the
  dictation of "hello new line world" commits `hello`, a line feed and `world`. Outside a key
  event, the view sends each line break as the character word of U+000A. It sends each tab as the
  character word of U+0009. These words have no modifier, and they stay in the order of the text.
  {name}`IdeilGui.Keys.decodeEvents` changes them into {name}`Ideil.Term.Event.typedBreak` and
  {name}`Ideil.Term.Event.typedTab`, not into the Return key or the Tab key. As in VS Code, the
  reducer uses them as typed text ({name}`Ideil.UI.State.typedBreak`):

  * The reducer cancels a pending chord.
  * In the editor, the completion popup closes and does not insert its suggestion. Then the editor
    makes the edit of its Return key or Tab key without a popup. Thus, the line breaks with the
    indentation rule.
  * The terminal gets Return or Tab, as from the keyboard.
  * The quick pick, the rename input, the find widget and the name input of the Explorer ignore a
    typed line break.

  CR, LF and CR LF are each one line break. U+2028 and U+2029 are text, as in VS Code. The view
  does not send other control characters. They do not cause a refusal when the commit has other
  text. In a key event, the view does not send a line break or a tab, because the key word acts. A
  paste is a key with Command, so it does not commit text. A typed line break or tab is one text
  message of the view (refer to "Replacement ranges").

: The end of a composition with its text

  As in VS Code, these actions commit the marked text before they have an effect:

  * a click: the text goes in at the old caret, and then the click moves the caret;
  * a key with Command (a key of a menu, or a command of the key map): for example, Command-S saves
    the text;
  * a loss of the focus (Command-Tab), and a close of the window.

  Then the view tells the input method to discard its marked text. Only the key's own text has
  the Control bit or the Command bit. Text is the key's own text only when no text was marked at
  the start of the key event or after it. The view does not send that text, because the key word
  gives the chord. Thus, the text stays when a key with Control or Command ends a composition, for
  example Control-J in Kotoeri. The text also stays when the input method sends empty marked text
  before it.

: Replacement ranges

  An input method can replace text before the caret. For example, the press-and-hold menu of macOS
  replaces an `e` with `é`. The view does not keep a document. Thus, with the rectangle of the
  candidate window, Lean sends the text of the caret line before the caret, a maximum of 64 code
  points ({name}`Ideil.UI.Composition.before`). The view uses this text to answer the questions of
  the input method. A replacement range that starts in this text and goes to the caret covers code
  points before the caret. When it starts on the second half of a surrogate pair, the view moves it
  to the first half. For committed text, the view sends the word with bits 31 and 29 and the number
  `k`: the text after it replaces the `k` code points before the caret. For marked text, the view
  does not delete the text: the composition replaces it on the screen, and the document keeps it
  until the commit. A commit sends the word with bits 31 and 29 before the text. If the composition
  ends without a commit (Escape, or empty marked text at the end of a reconversion), the text stays.
  Empty marked text over a replacement range ends the composition and does not delete the range.
  The view adds the committed text to the end of its copy of the text before the caret, because
  the input method can ask before Lean reads the text. The view does not move the start of the copy
  for its own text, and the copy has a maximum of 512 UTF-16 units. The editor does not use all
  committed text: a key that ends a pending chord without a command is not used, as in VS Code.
  Thus, the view deletes only text that Lean sent: while the copy has text that the view added
  after the last text from Lean, a replacement range deletes nothing. After each step with typed
  text, a replacement or a composition, Lean sends its text again, also when the text did not change
  ({name}`Ideil.UI.Composition.refreshes`). After a move of the caret, Lean also sends its text. If
  a frame has no rectangle for the candidate window ({name}`Ideil.UI.Composition.rect?`), Lean sends
  the last rectangle and empty text ({name}`Ideil.UI.Composition.push?`). Lean counts this as a
  move of the caret. Thus, the view gets the count immediately, and a replacement range deletes
  nothing. The text from Lean
  replaces the copy, and the view then has no added text. With the text, Lean sends a count: the
  number of text messages of the view that the editor used ({name}`Ideil.UI.Shell.imeTaken`). A text
  message is one committed code point, one typed line break or tab, or one word with bits 31 and
  29. The editor used the text of a message when the caret moved by that text on its line
  ({name}`Ideil.UI.Composition.tookText`). The editor used a typed line break when the caret went
  to the next line and the buffer got one more line. After a line break, the copy of the view is the
  text after the break, as added text. The view does not know the indentation of the new line, so a
  replacement range deletes nothing until the next text from Lean. That text is the text of the new
  line, and then a correction of dictation replaces the words after the break.
  The view counts the text messages that it sends. Lean reads all the messages of a step before it
  sends its text. Thus, the view sent a dropped commit when its count minus the count from Lean
  becomes larger than at the last text from Lean. The count does not use the text, so a dropped
  letter after 64 of the same letter is a dropped commit too. After a dropped commit, the input
  method can ask for a range over text that is in the document, for example the `b` before a
  dropped `e`. Thus, the view does not use a replacement range for committed or marked text until
  the next commit without a range that is not empty. A press-and-hold starts with such a commit,
  the held letter. A range from one caret can point to different text at a different caret. Thus,
  Lean counts a move of the caret that no used text message caused as a text message that the
  editor did not use ({name}`Ideil.UI.Composition.count`). A click in the view stops the
  ranges immediately, because the click can move the caret before Lean sends its text. When the
  view refuses a range, the chosen letter goes in beside the base letter
  and the view deletes nothing. For example, if text typed over a selection and the held key come in
  one poll, the line shows `axeé` and not `axé`. The view sends the events of AppKit to
  its window in the poll at the start of a step. The input method can also call the view in the idle
  wait, after the frame that sent the text. Thus, the input method uses the text from Lean for its
  questions on a later event, when a frame with a rectangle came before the event.

: The decoder

  {name}`IdeilGui.Compose.decode` gives the events of the key words and the character words, with
  one {name}`Ideil.Term.Event.replace` for each word with bits 31 and 29, then the last composition
  of the frame as one {name}`Ideil.Term.Event.compose`. The reducer keeps the composition in
  {name}`Ideil.UI.State.composition` and changes nothing else. For a replacement
  ({name}`Ideil.UI.State.replaceBefore`), a pending chord is cancelled first, because the
  replacement is text input. Where the editor takes the text
  ({name}`Ideil.UI.State.editorTakesText`), the editor removes the selection, then deletes exactly
  the `k` code points before the caret on the line of the caret (a maximum of the column of the
  caret) with one delete. A Backspace key does not always delete one code point: in the indent, it
  goes back to a stop of 2 columns, and with a selection, it deletes the selection. The delete and
  the text after it are one undo step ({name}`Ideil.Core.Undo.replacing`). The inputs of the pixel
  chrome and the terminal get `k` Backspace keys, because they do not have code-point positions in
  a buffer. The theorems `IdeilProofs.Gui.Compose.decode_marked`,
  `IdeilProofs.Gui.Compose.decode_taken` and `IdeilProofs.Gui.Compose.decode_replace` are about this
  function: a composition gives its event, with the selected part cut to the text and the number of
  code points that it replaces; a replacement between two runs of key and character words (each
  run of a length) gives the events of the first run, its {name}`Ideil.Term.Event.replace`, then
  the events of the second run; and a
  key word that the input method took gives nothing, but the key word of Alt with the grave accent
  key stays. The theorem `IdeilProofs.Gui.Keys.decode_charWord` shows that a character word of
  U+000A without Ctrl or Cmd gives {name}`Ideil.Term.Event.typedBreak`, and a character word of
  U+0009 without Ctrl or Cmd gives {name}`Ideil.Term.Event.typedTab`.

: The frame

  {name}`Ideil.UI.Composition.apply` writes the text into the row of the caret of the editor, and
  moves the rest of the row to the right, up to the right edge of the text area. A thin underline is
  under the text, and a thick underline is under the selected part. The caret is at the end of the
  selected part. A composition that replaces code points before the caret starts at the cell of the
  first of them, and these cells do not show. The number of cells comes from the display map of the
  line ({name}`Ideil.UI.Composition.cutCells`), thus a tab and a formula that the preview shows
  count as the editor draws them. The document does not change. The text shows only when
  {name}`Ideil.UI.Composition.beforeShown` is true
  ({ref "arch-gui-render-native"}[The Drawing Interface]).

: One condition for the text of the editor

  {name}`Ideil.UI.State.editorTakesText` is true when the editor has the focus, no overlay is open,
  the key reference does not show, the find widget does not have the focus, and the tab shows text
  with a caret ({name}`Ideil.UI.DocKind.hasTextCaret`). This condition sets the exact delete of a
  replacement. {name}`Ideil.UI.Composition.beforeShown` adds two checks to it: no input of the pixel
  chrome has the caret, and the editor shows its caret. It sets the text before the caret that the
  input method reads, the composition in the line, and the candidate window at the composition.
  Thus, the text that the input method reads is the text that a replacement deletes. A pending
  chord does not change the condition, because the replacement cancels the chord.

: The candidate window

  {name}`Ideil.UI.Composition.rect?` gives a rectangle in window points: the selected part, or all
  of the text when no part is selected, or the cell of the caret when no text is marked. In an input
  of the pixel chrome, it is the caret of the input. In the terminal panel, it is the cursor of the
  terminal. The loop sends it and the text before the caret to the view when one of them changes,
  and after typed text, a replacement or a composition
  ({name}`IdeilGui.Backend.setImeRect`). The view gives the rectangle to macOS
  (`firstRectForCharacterRange:actualRange:`). Lean sends the rectangle, and the view does not ask
  for it. macOS asks on the main thread, and the GUI never calls from the main thread into the
  thread of Lean. macOS asks immediately after a change of the marked text, before Lean draws the
  change.
  Thus, the first answer is one frame old. When the next rectangle comes, the view tells macOS to
  ask again, and the candidate window moves.

: Where the composition shows

  The editor shows the marked text. The quick pick, the find widget, the inline name input and the
  terminal panel put the candidate window at their caret, but they do not show the marked text. The
  text shows in them when the input method commits it.

# Modules
%%%
tag := "arch-gui-modules"
%%%

: {api}`IdeilGui`, {api}`IdeilGui.Entry`, {api}`IdeilGui.Main`, {api}`IdeilGui.ProductMain`

  The root of the library. The body of the executable. Its roots in the test build (`ideil-gui`)
  and in the product (`ideil-gui-product`).

: {api}`IdeilGui.Backend`

  The interface that a window implements, and the defaults of the editor font.

: {api}`IdeilGui.Native`, {api}`IdeilGui.Shot`

  The bindings to the native layer, the backend over them, and the driver of the real window for
  the scripted run. The PNG files of the shots, which PILean's encoder writes.

: {api}`IdeilGui.NativeKeys`, {api}`IdeilGui.NativeView`

  The key map of the native view, and its calls.

: {api}`IdeilGui.Compose`

  The messages of the input method among the key words, and their decoder
  ({ref "arch-gui-marked-text"}[Marked Text]).

: {api}`IdeilGui.Loop`

  The frame loop: `run`, `step`, `readInput`, `present` and its pace decision `tickPlan`,
  `liveResize`, zoom, the shape of the pointer, the window title.

: {api}`IdeilGui.FrameTrace`

  The `ft` lines of the frame trace: what a drawn frame gathered, its layout fields, the line.
