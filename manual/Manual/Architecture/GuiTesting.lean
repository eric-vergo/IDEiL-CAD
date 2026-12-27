/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta
import IdeilGui.Script
import IdeilGui.Probe
import IdeilGui.Stub
import IdeilGui.WebTest
import IdeilGui.NativeView
import IdeilGui.Native

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open IdeilManual

#doc (Manual) "Testing the GUI" =>
%%%
tag := "arch-gui-testing"
htmlSplit := .never
%%%

A GUI is hard to test when its behavior is in callbacks and its output is pixels. The GUI of IDEiL
is built so that neither is true:

* The behavior is the pure reducer.
* The frame is a `Screen` and a list of backend calls.
* The window is one implementation of an interface.

This chapter describes the three parts that make the GUI testable at each level. These are the stub
backend, scripted runs of the real window, and the probes. A probe lets a script make an assertion
on behavior and not on pixels. The chapter also tells how many such runs share one machine.
{ref "arch-testing-gui"}[Scripted GUI Runs] describes the suites that use them.

# The Stub Backend
%%%
tag := "arch-gui-testing-stub"
%%%

{name}`IdeilGui.Stub.backend` implements {name}`IdeilGui.Backend` with no window and no native code.
It appends each drawing call to a log as a line of text. A line is a run with its cell, text and
style, a decoration, a pixel operation, or a web view shown at a rectangle. Each input call reads
what the test put into the refs of the record ({name}`IdeilGui.Stub.Rec`). These are keys, events,
mouse words, the clipboard, the window size, the close button, menu choices, dialog answers,
documents, web events and the pointer.

A test runs the real frame loop on it, gives events, and makes assertions on the log, on the state,
or on both. The cell of the stub is a fixed fraction of the font size, so the geometry is
deterministic. The GUI test executable runs about three thousand such checks. One of them is the
golden of the hit digest ({ref "arch-ui-chrome-tests"}[Testing] of the pixel chrome).

# Scripted Runs
%%%
tag := "arch-gui-testing-scripts"
%%%

A script is a list of steps, one on each line ({name}`IdeilGui.Script.parse`, pure). The steps are
these:

* wait, a key, and typed text
* a mouse action at a cell or at a named target, and a pointer move
* a menu choice by its titles
* a resize, a screenshot and quit
* the assertions `expect` and `probe`. The same parser serves the stub tests and the real app. Thus
  a script is checked before a window opens.

```lean (name := guiScriptEx)
open Ideil.Term IdeilGui in
#eval do
  let text := "wait 500\nkey C-s\ntype ab\n\
    mouse click @status:gotoLine\n\
    expect 2000 cursor = 3:1\nshot a.png\nquit"
  let .ok steps := Script.parse text | return
  for (s : Script.Step) in steps do
    match s with
    | .input evs =>
      let one : Event → String
        | .key k _ => reprStr k
        | .mouse m => s!"{reprStr m.kind} @{m.target}"
        | _ => "other"
      IO.println s!"input {evs.map one}"
    | s => IO.println (reprStr s)
```

```leanOutput guiScriptEx
IdeilGui.Script.Step.wait 500
input #[Ideil.Term.Key.ctrl 's']
input #[Ideil.Term.Key.char 'a', Ideil.Term.Key.char 'b']
input #[Ideil.Term.MouseKind.press @status:gotoLine, Ideil.Term.MouseKind.release @status:gotoLine]
IdeilGui.Script.Step.expect 2000 "cursor" "=" "3:1"
IdeilGui.Script.Step.shot "a.png"
IdeilGui.Script.Step.quit
```

{name}`IdeilGui.Script.wrap` changes a backend into one that injects the events of the steps at
frame boundaries. Each frame runs steps until one of these: a `wait` that has not elapsed, a
screenshot, a resize or a quit. The injected events join the real input that arrived. A screenshot
waits for a frame in which no script event was injected. Thus the picture shows the effect of the
steps before it.

A mouse step at a *named target* resolves, in the frame in which it runs, to the center of the
rectangle of the target ({ref "arch-ui-chrome-targets"}[Named Targets]). IDEiL sends it as a point
event. Thus the point goes the same path through the hit map as a real click. A script that names a
target that the frame does not have makes the run fail. Thus a script cannot click nothing without
a message. `@text:` and `@chrome:` targets name the first cell or chrome label that shows a text.

While steps remain, the wrapper asks the loop for a frame on each tick. Thus the frames follow each
other at the rate of the display. An `idle <ms>` step waits without a request. Thus the loop idles
exactly as it does without a script, and idle CPU is measured in such a step or after the last one.
The driver of the real window ({name}`IdeilGui.Native.driver`) saves the screenshots and does the
resizes. It also writes the geometry and targets files that a test with real input reads.

# Probes and Page Actions
%%%
tag := "arch-gui-testing-probes"
%%%

After each presented frame, the loop leaves the state and the composed screen in two references
({name}`IdeilGui.Probe.record`: two writes, no work). The `expect <key> <op> <pattern>` of a script
reads a value from them ({name}`IdeilGui.Probe.value`). It waits, up to a limit, until the value
contains, is equal to, or is different from the pattern. A run whose condition never becomes true
exits with an error.

The keys cover the behavior that a feature is about. Examples are these:

* the active tab and its path, the cursor, the dirty flag, and the tabs of the two groups
* the focus, the overlay, the message and the panel
* the pin and goals of the infoview, the web tabs, and the freshness of the blueprint
* the text of the screen, and the named targets and their rectangles
* the text of the hover, and the counts of the formulas (`math`: laid out, rejected, drawn)
* the find bar, the Search view, and the URL of the site server. A wait for a condition, not a sleep
  for a fixed time, keeps the scripts fast and stable on a loaded machine.

The tests of web pages are similar. `web <id> <verb> [arg]` acts in the page of a tab. It clicks an
element or a link by its text, types into a field, presses a key, scrolls, or evaluates an
expression. It also opens the find bar of the page, or presses the buttons of a detached window.

`expect page <id> <query>` makes an assertion on the URL, title or scroll position of the page, or
on the text or count of an element. Each verb is a JavaScript expression that pure Lean builds
({name}`IdeilGui.WebTest.action`, {name}`IdeilGui.WebTest.query`), and the view of the tab evaluates
it. A click made in this way counts as the click of the user. Thus a test can follow the `lean:`
links that the page's own script cannot follow ({ref "arch-gui-web-links"}[Links in the Pages]).

# Many Runs on One Machine
%%%
tag := "arch-gui-testing-parallel"
%%%

Scripts, injected input and background instances are test hooks. The test build that the suites run
obeys them, and the product does not ({ref "arch-gui-launch"}[Launch and the Bundle]).

A scripted run does not use the screen. With `IDEIL_GUI_BACKGROUND=1`, the app never becomes the
active application, and none of its windows is ever on a screen. But it still draws, composes and
takes screenshots. Such *background instances* run in parallel, and also next to a run that
uses the screen.

Only some runs take the GUI lock (`/tmp/ideil-gui.lock`, through {file}`scripts/gui-lock.sh`). These
are runs that activate an app, post real input, or use the visible frontmost window. Examples are
the menu-bar check, the first-click and live-resize checks, and real input through
{file}`scripts/mac-drive.sh`. Thus those runs never compete for the screen.

IDEiL injects pointer presses that must go through AppKit's own event path *in* the process
({env}`IDEIL_GUI_INJECT`). It never posts them to the system. Thus a test cannot click into a
different application. On a display without Retina density, the scripted launchers set the 2×
offscreen frame ({ref "arch-gui-render-2x"}[The 2× Offscreen Frame]). Thus the golden images
compare at the scale at which they were recorded.

# Recording a Real Resize
%%%
tag := "arch-gui-testing-flicker"
%%%

The window server decides what a user sees during a drag of the edge of the window. It composes the
Metal layer of the app into the frame of the window. Neither the frame trace of the app nor a
capture of the surface of the window shows it. Thus {file}`tests/gui/flicker_run.sh` drags the edge
for real and records the screen.

The drag is `mac-drive.sh edgedrag`. This is the one action that posts through the input stream of
the system. The reason is that AppKit starts a resize only for a press that comes through the window
server. It has these limits:

* It runs under the GUI lock.
* It runs only while the instance is frontmost and its window is the topmost one at the press.
* It runs after two seconds without mouse or keyboard use.
* It is bounded in time and distance.
* It releases the button on each exit path, and uses no key.

The recorder is `tests/tools/wincap`, a test-only ScreenCaptureKit tool. It records the region of
the display around the window, with only the windows of the app drawn, at the refresh rate of the
display. It records the bounds of the window and the pointer for each frame.

{file}`tests/gui/flicker_measure.py` reads a recording against the frame trace of the app for the
same drag. It reports, in points on any display, the three things that a user sees:

* text that jumps. The script follows patches of the text of the side bar and the editor to a tenth
  of a point. It compares them with the movement that the layout expects.
* frames whose content is a scaled copy drawn for a different size. The script uses the scale that
  the text patches imply, and their sharpness.
* pane edges that move against the drag, or away from where the layout puts them.

It also reports more items that a crop instead of a scale can show:

* chrome fixed to the bottom-left and top-right corners of the window, found away from its corner
  (a frame drawn for a different size)
* lost content: an empty or half-drawn frame
* a strip near black along an edge: a part of the window that no frame covers
* a weight shift. The script compares the frame that a resize left on the screen with the ordinary
  frame of that size shown after it. It compares edge and flat pixels. This finds text drawn bolder,
  or a color converted differently.

The script lines up each frame with the live frame that the app drew last. Thus a frame whose window
size is not the size for which the app drew shows as such. Over many drags (`--aggregate`), it gives
these values for each kind of drag:

* the share of drags, frames and display time affected
* the longest burst
* the factors with which the affected frames cluster
* the number of clean drags that a fix must show.

The drag follows a motion profile: constant, ramps, steps, stop-and-go, sine, or a seeded random
walk. It can also be one of the animated resizes of AppKit, selected in the menu bar: Window > Zoom,
View > Enter / Exit Full Screen. The script counts separately the frames of the snapshot animation
that AppKit itself makes for full screen. Each recording also records the configuration of the
display. The script does not compare recordings from different displays.

{file}`docs/measurements/live-resize-flicker.md` has the figures, with the swapped control and the
measured design alternatives.

Two checks keep this result:

* {file}`tests/gui/flicker_check.sh`, in the locked tail of the acceptance. It drags the edge of the
  window of the product eighteen times: one Lean file, then two editor groups. It drags its left
  and top edges and other corners five times. It zooms the window out and back. It must find not one
  affected frame. It also does two drags of the old swapped present (`IDEIL_GUI_LIVE=swap`), which
  must show the flicker, so that a blind instrument cannot pass. Without a display or the Screen
  Recording permission, its row is `SKIPPED` with the reason.
* {file}`tests/gui/live_present_check.sh` (the `live_present` flow of gui-smoke, hidden). It checks
  in the log of the app that each live frame of an in-process live resize is presented in the
  transaction of the window. It also checks that the layer goes after the drag. It also checks that
  a zoom done from the run loop, as a menu item selected through Accessibility is, also draws live
  frames. Each case needs one live frame or more, because a loaded machine presents fewer frames in
  an animation of the same length.
* {file}`tests/gui/pace_check.sh` (hidden, under the machine-wide timing lock; the `pace` stage of
  {file}`scripts/qa.sh`, and in the locked tail of the acceptance). A stream of wheel notches goes
  into the scroll input of the window of a background instance. The check reads the frame trace
  ({file}`scripts/trace-stats.py`). The trace measures scheduling: when the wait of a frame stopped
  and when its present call returned, against the ticks of the display link. A hidden window gets no
  drawable, thus the screen shows none of these frames. Each frame of the trace records if it got a
  drawable, and if and when it came on the screen. The check shows the two counts separately.

  First, at all loads, the check examines the mode. A failure here fails the check, and the check
  never skips it:

  * the display link must pace the run, and the link must tick;
  * the same run with `IDEIL_GUI_PACE=timer` must be paced by the timer, with no tick;
  * each frame of the two runs must record if it got a drawable;
  * on a hidden run (not a watched run), no frame can get a drawable or come on the screen.

  Then the pairs of frames must be on tick: the present call of the second frame returns in the
  tick interval in which the wait of the first frame stopped, and its own wait stops at the next
  tick. The limit for the pairs that are not on tick comes from the 1-minute load average and the
  number of cores:

  * load at most a quarter of the cores: at least 98.9 % of the pairs are on tick;
  * load more than a quarter and at most half of the cores: at most 2 pairs are not on tick.
    The allowance covers frames that start late under a moderate load. A defect that hits every
    frame still fails the limit on the wait after the tick (see below);
  * fewer than 100 pairs of frames (a good run has 118 to 121): the result is not comparable;
  * load more than half of the cores, or more than `IDEIL_TIMING_MAX_LOAD`: the result is not
    comparable, and the check skips the timing.

  These waits must stop near their tick: for 95 % of them, at most a quarter of a refresh after it.
  After the last frame, at most 3 ticks can come, and no tick in the next second.

# Measuring Against VS Code
%%%
tag := "arch-gui-testing-parity"
%%%

{file}`scripts/parity.sh` measures the metrics of the Feel track on background instances. These are
live resize, scrolling, input to swap, launch, file open and the file of 500,001 lines. Others are
the infoview after a cursor move, memory, idle CPU, typing next to a busy machine, and elaboration.
It puts them next to the numbers that the VS Code harness of {file}`tests/parity/vscode/` took on
the same Mac and files.

Each figure comes from the app's own frame trace:

* The input of a scripted step enters at the start of the first frame drawn after its marker line.
* An `expect` is satisfied by the frame drawn before its `expect ok` line.

Thus latencies are exact to a frame, while the script keeps the loop drawing. Memory and CPU are
sampled from outside over the process tree of the app, in an `idle` step.
{file}`tests/parity/ideil/parity.py` writes one JSON and one table for each run, and gates the rows
that are set to fail. The acceptance runs its quick set (no test project) under the machine-wide
timing lock. The wheel stream and the taps go through the input of the native view in the process
({env}`IDEIL_GUI_INJECT`). The wheel goes at a fixed rate on a grid of absolute times.

# The Native View's Suite
%%%
tag := "arch-gui-testing-native"
%%%

{file}`tests/gui/native_view.sh` runs `ideil-native-test` ({file}`LeanTests/NativeView.lean`). The
program opens the native view ({ref "arch-gui-native-view"}[The Native View]) as a hidden window
in a background instance (`IDEIL_GUI_BACKGROUND=1`, the same mode as the scripted GUI runs): it
is transparent, it is on no screen, and the app is never active. It does not need the GUI lock.
The program posts real `NSEvent`s into the event queue of its own process (the `inject` call of
the test program, {file}`c/ideil_native_inject.m`). AppKit sends them to the view as it sends the
events of the window server. The program then reads the words that the view packed. It checks
these items:

* a press of each key of the map gives the key number of that key, and the modifiers give their
  bits;
* a repeat gives a word only for a key that repeats, and a modifier key gives a press;
* a right Shift gives a press while the left Shift is held, and Command gives a press again after
  the focus went and came back;
* committed text gives its code points, and gives none with Control or Command;
* text that an input method commits during Control-J, Control-M or Control-I ends the composition
  and goes in, also after empty marked text;
* the key's own text of a Control chord from an input method gives only the key word and no refusal;
* the grave dead key and E give `è`, and {name}`IdeilGui.Keys.undoDeadGrave` gives a plain `e`;
* the buttons, drags, motion and both wheels give the mouse words in canvas pixels;
* the size in device pixels, the minimum size, the focus and a close request;
* a subview takes its own clicks;
* 200,000 times of the uptime clock, changed to the clock of the trace, are each within 1 µs of
  the reads of the trace clock around them;
* the time of each event is between its post and the poll that read it;
* the ImageIO decoder gives the sizes and fingerprints of the bytes that `stb_image` gives for the
  test images (recorded);
* the decoder refuses an image that has more than 2^26 pixels in its header;
* marked text gives the message of the input method, with the selected part in code points, and
  `unmarkText` commits it; a key while text is marked gives the word that withdraws its key word;
* text that the input method commits for a key that comes back as a command (a dead key and then
  Return) comes before the key word;
* marked text over text before the caret deletes nothing: Escape keeps the text, and a commit
  deletes it before the committed text;
* a replacement range that starts on the second half of a surrogate pair replaces the full
  character, and the copy of the text before the caret keeps a maximum of 512 UTF-16 units;
* a replacement range over text that the view added after the last text from Lean deletes
  nothing;
* after text from Lean with a count that shows a dropped commit, a replacement range deletes
  nothing, also for marked text, until a commit without a range that is not empty. This is also
  true when the 64 code points before the caret are the dropped letter. Text from Lean with a count
  that shows no dropped commit replaces the copy, also when it is different from the copy;
* the app of the program never becomes the active or the frontmost app
  ({file}`c/ideil_native_activewatch.m`). If it does, the program fails and names the focus
  steal, because keys from another app then go to the hidden window. The watch starts before the
  window opens. It cannot see a time in front that ended before the watch started.
* the app never asks the window server to be in front. AppKit asks one time at launch and again
  when a window comes in after a refused request. The background instance drops these requests
  ({file}`c/ideil_gui_bg.m`), and the program prints their count. After the program stops, the
  script reads the system log ({file}`tests/gui/front_requests.py`). A line of the window server
  about a front request of the pid of the program fails the run, also a refused request.
* the font files that stay open ({file}`LeanTests/FontFiles.lean`): when a font gets another file,
  the next glyph comes from that file; sizes and weights in turn give the same glyphs, also after
  more sizes than the code keeps open; a font without a file gives no glyph.
* the refreshes of the display link ({file}`c/ideil_gui_refresh.c`), without a link and with the
  rules of {name}`IdeilGui.Pace.Rules` ({file}`LeanTests/LinkPace.lean`). The program gives ticks
  and the waits of frames through a test object ({file}`c/ideil_gui_refreshtest.c`). These items
  are checked:

  * the link stops at the tick after `pause` refreshes without a wait (for two values), and the
    next wait starts it one time;
  * a wait of a frame that comes after the tick decided to stop, but before it set its stop flag,
    does not let the link stop while the frame waits. A hook of the test object runs the wait at
    that point in the tick, so the order of the two threads is the same in each run;
  * a wait after a tick in the last `window` refreshes stops at the time of that tick plus full
    periods (for two values);
  * a wait for a tick that does not come stops at the cap (`capPermille`, for two values), and
    not more than half a refresh after it. This bound is on the time on the clock, so under a load
    above the limit a failure is not comparable;
  * after the window closes, a tick stops the link and writes no trace, and a wait does not start
    the link again.

  Each of these checks fails when the C has the matching fault: no second check of the waits, a
  cap that is 20 times longer, or a constant in place of `pause` or `window`.

The lines `mark`, `unmark`, `markover`, `commit`, `before`, `took` and `script` of the test program
({file}`c/ideil_native_inject_ime.m`) call the text input of the view as an input method does. The
`before` line gives the text from Lean with a count that shows that the editor used all the text
messages; the `took` line gives the number of messages that the editor used since the last text. The
`script` line makes the next key commit text and send `insertNewline:` back, because AppKit does not
commit a dead key for posted events.

The injection is refused when the window is not the hidden one. The stub suite has the checks of
the key map that need no window ({file}`LeanTests/NativeKeys.lean`), and the checks of the decoder
of the messages, the frame and the rectangle of the candidate window
({file}`LeanTests/InlineCompose.lean`).

{file}`tests/gui/inline_ime_check.sh` does the calls of an input method on the window of a hidden
app (the `mark`, `markrep`, `commit`, `unmark`, `replace`, `markover`, `hold`, `chosen`,
`holdpick`, `keych` and `tap` lines of {env}`IDEIL_GUI_INJECT`). It checks that the marked text
shows in the line and the document does not change, that a commit puts the text in one time,
that Escape ends the composition, that an Escape which the input method takes does not close the
find widget, and that the rectangle which
the view gives to macOS is the rectangle of Lean, at the caret. It also checks that a click and
Command-S commit the marked text first, that a replacement range (press-and-hold) replaces the `e`
before the caret, that marked text over the text before the caret shows in its place and Escape
keeps that text, and that a composition of 5000 code points shows 4096 and commits all of them.
It checks a key that ends a chord with no command (Command-K, then `e`) in three orders of the
calls. The editor does not use the `e`. In each order, the chosen `é` goes in and no text before
the `e` is deleted. If the `é` comes after the text from Lean, over the `b` before the caret, the
view takes no range. If the `é` comes before the text from Lean, over the range of the `e`, the
view deletes nothing. After the text from Lean, a usual press-and-hold replaces its `e`, because
Lean sends its text also when the text did not change.
The program `ideil-native-test` checks the words of these messages, and that a loss of the focus
commits the marked text. The golden `ime_composition` ({file}`tests/gui/golden_compose_mouse.txt`)
shows the underlines. The golden `ime_composition_over`
({file}`tests/gui/golden_compose_over.txt`) shows marked text in the place of the letter before the
caret. A real input source and its candidate window need a person:
{file}`docs/hand-tests/native-input.md`.

{file}`tests/gui/uncover_check.sh` checks the Metal layer on a window that is on the screen. It
builds {file}`tests/tools/uncover/uncover.m` against the archive of the Metal backend and runs it
under the GUI lock. The program shows a small window, but the app does not become active. It
checks these items:

* the layer of the backend has no colour space (the layer is untagged);
* a frame that the program draws while the window is visible is in a capture of the window;
* the program orders the window out and draws a new frame, which the backend does not present.
  When the program orders the window in again, the capture shows the new frame, not the frame from
  before.

The captures need the Screen Recording permission of the app that runs the terminal. Without it,
the check gives `SKIP`. The check is a step of {file}`scripts/mac-smoke.sh`.

# Modules
%%%
tag := "arch-gui-testing-modules"
%%%

: {api}`IdeilGui.Stub`

  The recording backend.

: {api}`IdeilGui.Script`

  The step language, its parser, and the backend wrapper that injects the steps.

: {api}`IdeilGui.Probe`

  What `expect` and `probe` read from the last frame.

: {api}`IdeilGui.WebTest`

  Page actions and queries as JavaScript.
