/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Rt.Pty
import Ideil.UI.State.Cmd
import Ideil.UI.State.Record
import Ideil.UI.App.CadLive

/-!
# Shell types

The types that the two shells share (the `run` of the terminal, the `IdeilGui.Loop` of the GUI):

* `Hooks`, the extension points of the engine integration (`Ideil.UI.EngineBridge` gives them);
* `Platform`, the effects that the two shells do differently (clipboard, title, crash recovery, font
  size, file dialogs, web tabs);
* `Shell`, the state of the loop around the pure `State`;
* `TermConn`, the running shell of the terminal panel.

This module also has the small helpers on `Shell`: the pane widths of the zoom (`zoomPanes`), the
double-click interval and `pushEvent`.

This is the bottom of the `App` modules: it uses none of the others.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

/-- Extension points for the engine integration (see `Ideil.UI.EngineBridge`). None of them can
block. Long work goes to background tasks. -/
structure Hooks where
  /-- Called one time with the newly loaded state, before the first frame. -/
  onOpen : State → IO Unit := fun _ => pure ()
  /-- Called one time in each tick (about every 100 ms) with the current state, so that the bridge
  can see cursor moves. Returns engine updates to merge into the state. -/
  poll : State → IO (Array EngineUpdate) := fun _ => pure #[]
  /-- Called on each tick, after `poll` (when it ran), with the current state. The goals at the
  cursor are asked for, and their answer shows between the polls. It is cheap, and returns updates
  to merge into the state. -/
  pollGoals : State → IO (Array EngineUpdate) := fun _ => pure #[]
  /-- Called on each tick, after `pollGoals`, with the current state. A workspace symbol query
  starts in the tick of its key. Its answer shows in the first tick after it came. It is cheap, and
  returns updates to merge into the state. -/
  pollSymbols : State → IO (Array EngineUpdate) := fun _ => pure #[]
  /-- Called after a tick's keys were processed if the buffer text changed. -/
  onDocChanged : State → IO Unit := fun _ => pure ()
  /-- Called when the active tab's text was loaded again from its file (another program changed
  it). The engine elaborates that text afresh, as an open does (`Engine.refresh`). -/
  onDocReloaded : State → IO Unit := onDocChanged
  /-- Called after a successful save. Returns updates to merge (e.g. a pending
  check label). -/
  onSaved : State → IO (Array EngineUpdate) := fun _ => pure #[]
  /-- Ctrl-R: restart the engine (`Cmd.restartEngine`). -/
  onRestart : State → IO Unit := fun _ => pure ()
  /-- Starts `lake build`. Output arrives through `poll`. -/
  onBuild : State → IO Unit := fun _ => pure ()
  /-- A blueprint operation (`Cmd.blueprint`): `vbp build` into the build slot, `vbp build --serve`,
  stop the server, or cancel the running build. State comes back through `poll`
  (`EngineUpdate.build` / `.blueprint`). -/
  onBlueprint : State → BlueprintOp → IO Unit := fun _ _ => pure ()
  /-- The active document changed (a tab switch, close or open: `Cmd.docSwitched`). -/
  onDocSwitched : State → IO Unit := fun _ => pure ()
  /-- Called one time on quit, in the `finally` after the terminal was restored. It can block for a
  short time (engine shutdown). -/
  onQuit : IO Unit := pure ()

/-- Effects that the two shells do differently. The terminal uses OSC sequences and the
crash-recovery shim, and the GUI uses the window system. The defaults do nothing. -/
structure Platform where
  /-- Puts text on the system clipboard (the terminal: OSC 52). -/
  setClipboard : String → IO Unit := fun _ => pure ()
  /-- The system clipboard (`none` where it cannot be read, as in the terminal). -/
  getClipboard : IO (Option String) := pure none
  /-- Sets the window or terminal title. -/
  setTitle : String → IO Unit := fun _ => pure ()
  /-- TUI only: crash-recovery copy of a dirty buffer (`"" ""` clears it), written by the
  signal handler. Both shells also write the file themselves (`Shell.recoverDue`). -/
  setRecovery : (path text : String) → IO Unit := fun _ _ => pure ()
  /-- True if the platform has that signal handler (`setRecovery` keeps the text): the terminal.
  Without it the shell never serializes the buffer for it. -/
  keepsCrashText : Bool := false
  /-- GUI only: loads the font again at `px` points. Returns the new grid `(cols, rows)`, or `none`
  when the platform has no font (the terminal). -/
  setFontSize : (px : Nat) → IO (Option (Nat × Nat)) := fun _ => pure none
  /-- A native Open Folder / Open File dialog that starts in the directory. With `.unsupported` (the
  default, the terminal), the reducer shows the path prompt instead. -/
  pickPath : PickKind → System.FilePath → IO PickResult := fun _ _ => pure .unsupported
  /-- Web tab `id`: `back` / `forward` / `reload` / `front` (`AppJob.webTabGo`). The terminal has
  none. -/
  webTabGo : Option (Nat → String → IO Unit) := none
  /-- Runs a script in the page of a web tab (id, tag, script). The terminal has none. -/
  webTabEval : Option (Nat → String → String → IO Unit) := none

/-- The running shell of the terminal panel (`State.term.id` names it). -/
structure TermConn where
  /-- The id of the shell (`AppJob.spawnShell`). A job for a different id is ignored. -/
  id : Nat
  /-- Its pty. -/
  pty : Ideil.Rt.Pty
  /-- The last `Pty.busy` sent to the reducer (a command runs in the shell, so a quit asks). -/
  busy : Bool := false

/-- The source of a recovery write. A tab's line endings can change independently of its
buffer generation, and another tab at the same path can have the same generation. -/
inductive CopyVersion where
  /-- The tab, its buffer generation, both encoding flags and its place in the workspace. -/
  | tab (uid gen : Nat) (crlf finalNewline : Bool) (group index : Nat) (root path : String)
  /-- A digest of the Scratchpad input and its root. -/
  | scratch (digest : UInt64)
  /-- A write outside the shell's schedule. It cannot confirm a scheduled copy. -/
  | direct
deriving BEq

/-- Loop state shared by the terminal and the GUI shell. -/
structure Shell where
  /-- The editor state. -/
  st : State
  /-- The last frame presented. `none` forces a full repaint. -/
  prev : Option Screen := none
  /-- True if a `.docChanged` was seen this tick. -/
  changed : Bool := false
  /-- True if `Cmd.quit` ran: the loop ends. -/
  quit : Bool := false
  /-- Last press: (ms, col, row, clicks), for double/triple clicks. -/
  lastClick : Option (Nat × Nat × Nat × Nat) := none
  /-- True if it is possible that something changed on screen after the last frame. -/
  needFrame : Bool := true
  /-- GUI: until when (ms) idle waits are short (16 ms) after the last frame drawn. -/
  activeUntil : Nat := 0
  /-- GUI: when the last input event arrived (ms). Frames that only follow background work (the
  progress of the engine) come at most every `bgFrameMs` after the last frame. -/
  inputAt : Nat := 0
  /-- GUI: when the last frame was drawn (ms). -/
  frameAt : Nat := 0
  /-- GUI: the goals that an engine answer brought changed what the infoview shows, or a workspace
  symbol search answered. The next frame is drawn immediately, as for input, and is not paced as
  background work. -/
  answerFrame : Bool := false
  /-- GUI: the last frame left work that only a drawn frame completes. For example, the frame that
  draws a formula stores the mask of the formula that was filled in the background
  (`IdeilGui.fillMasks`). The next frame is drawn also when its screen is equal to the screen shown
  (`IdeilGui.sameShown`). -/
  framePending : Bool := false
  /-- GUI: when Alt-` (the grave dead key) was last pressed (ms). -/
  deadGraveAt : Option Nat := none
  /-- When `Hooks.poll` last ran (ms). -/
  lastPoll : Nat := 0
  /-- The `Cmd.io` jobs that run. Each answers with one event, which `tickOnce` feeds back. -/
  jobs : Array (Task (Except IO.Error Event)) := #[]
  /-- True if the shell records opened files in the recent list (the real shells). This is off in
  the stub tests. -/
  recentOn : Bool := false
  /-- The time (ms) to write the recovery copies. It is `recoveryMs` after the last change of an
  unsaved buffer, and at most `recoveryMaxMs` after the first change that is not copied yet. The
  value is `none` when nothing is pending. -/
  recoverDue : Option Nat := none
  /-- How long after the last change of an unsaved buffer its copy is written (ms). -/
  recoveryMs : Nat := 1000
  /-- The longest time (ms) that a change waits for its copy if changes continue. -/
  recoveryMaxMs : Nat := 3000
  /-- When the first change not copied yet came (ms). -/
  recoverSince : Option Nat := none
  /-- Recovery files this shell wrote (or restored) and has not removed yet. -/
  recoverWritten : Array System.FilePath := #[]
  /-- What each copy of `recoverWritten` was last written from (`Files.WantedCopy.sig`): a copy
  is written again only when that changed. -/
  recoverSigs : Array (System.FilePath × CopyVersion) := #[]
  /-- The unsaved buffers as of the last tick (`Files.unsavedKey`): a change (a tab saved, closed,
  reverted, the scratchpad's input edited) schedules the copies. -/
  recoverKey : UInt64 := 0
  /-- TUI: the text of a large tab for the crash handler, which a task serializes now
  (`Loop.handCrashText`), with the recovery path that it is for. -/
  crashText : Option (Task (Except IO.Error String) × String) := none
  /-- TUI: the text of the crash handler is older than the text of the tab (an edit came when
  `crashText` ran). The next text is serialized after the handler gets the current one. -/
  crashTextStale : Bool := false
  /-- True if the quit came from a signal (`Loop.signalQuit`): the recovery copies stay. -/
  sigQuit : Bool := false
  /-- The tabs that the last `Cmd.saveAll` did not save: each tab's name and the reason. The Save
  All of a quit question (`Cmd.quitIfSaved`) names them when it does not quit. -/
  saveAllFailed : Array (String × String) := #[]
  /-- What the message line already said about recovery copies that IDEiL was unable to write
  (`Files.noteCopyResults`). The entry is `""` for the recovery folder, else the name of a tab. Each
  is said one time, and the folder again after a write succeeded. -/
  copyWarned : Array String := #[]
  /-- GUI: the editor font size in points (`Platform.setFontSize`). 12 is Menlo 12, the default of
  the backend (`IdeilGui.Backend.editorFontPt`). -/
  fontPx : Nat := 12
  /-- GUI: the window title shown. -/
  shownTitle : String := ""
  /-- GUI: the window appearance that was last set (`some true` means light). -/
  shownLight : Option Bool := none
  /-- GUI: the pointer shape code shown. -/
  pointerShape : Nat := 0
  /-- GUI: the cell of the last pointer motion delivered to the reducer. -/
  lastMotion : Option (Nat × Nat) := none
  /-- GUI: pane widths at a reference font size, `(px, sidebar, info)`, and the widths that the zoom
  last set. Thus a zoom in and out does not drift because of rounding. -/
  zoomBase : Option ((Nat × Nat × Nat) × (Nat × Nat)) := none
  /-- Terminal shell: descriptors that end the stdin wait early when they are readable (the pty
  master of the terminal panel). Thus their output is drained before the 100 ms read timeout. -/
  wakeFds : Array Ideil.Rt.IO.Fd := #[]
  /-- The shell of the terminal panel, when it runs. -/
  term? : Option TermConn := none
  /-- When the open tabs were last compared with the disk (ms). -/
  diskCheckAt : Nat := 0
  /-- Every open tab is compared with the disk this often (ms): `RunDisk.pollMs`. -/
  diskPollMs : Nat := 2000
  /-- Which tab (index, path) was last compared with the disk. -/
  diskCheckFor : Nat × String := (0, "")
  /-- GUI: what the native web views were last told (`IdeilGui.WebSync`). -/
  webSync : WebSync := {}
  /-- GUI: the palette last given to the backend (`IdeilGui.Palette.ofTheme`). -/
  shownPalette : Array UInt32 := #[]
  /-- GUI: the place of the input method's candidate window and the text before the caret last
  given to the backend (`Ideil.UI.Composition.rect?`, `Ideil.UI.Composition.before`). -/
  shownIme : Option (Nat × Nat × Nat × Nat × String) := none
  /-- GUI: the memo of `Ideil.UI.Composition.beforeMemo` (the caret's line and column, that line,
  the text before the caret). -/
  imeBefore : Option (Nat × Nat × String × String) := none
  /-- GUI: the next frame gives the backend the text before the caret, also when it did not change
  (after typed text, a replacement or a composition: `Ideil.UI.Composition.refreshes`; after a move
  of the caret: `Ideil.UI.noteCaret`); a frame without a place for the candidate window gives the
  last place and the empty text (`Ideil.UI.Composition.push?`). -/
  imeDue : Bool := false
  /-- The number of events from the native view's text messages (`Composition.isTextMessage`)
  whose text the editor took (`Composition.tookText`), since the start. The GUI gives it to the
  backend with the text before the caret, less `imeMoved` (`Ideil.UI.Composition.count`). -/
  imeTaken : Nat := 0
  /-- The number of the moves of the caret, or changes of its line, that no text message of the
  native view whose text the editor took made (`Composition.movedCaret`), since the start: a click,
  a key that moves the caret, a tab switch, a reload. Each time the GUI gives the backend the empty
  text because the editor does not have the caret or the frame has no place for the candidate
  window, it counts one more (`Ideil.UI.Composition.push?`). -/
  imeMoved : Nat := 0
  /-- The caret when the moves were last counted (`Composition.caretOf`; none before the first
  event). -/
  imeCaret : Option (Nat × Ideil.Core.Pos × String) := none
  /-- The shell's side of each open CAD view (`Ideil.UI.App.Cad.sync`). -/
  cadLive : Array App.CadLive := #[]
  /-- The worker of the preview of an operation (`Ideil.UI.App.CadPreview.sync`). -/
  cadTrial? : Option App.CadLive := none
  /-- Opens the session of a CAD view's document; `none`: the session of the real CAD worker
  behind the folder's engine gate (`Ideil.UI.App.Cad.openSession`). The tests give a stand-in. -/
  cadOpen? : Option App.CadOpener := none

/-- `w` columns at `fromPx` points, in columns at `toPx` (same pixel width, rounded). -/
def scaleCols (w fromPx toPx : Nat) : Nat := (2 * w * fromPx + toPx) / (2 * max toPx 1)

/-- The side panes keep their pixel width across a zoom from `sh.fontPx` to `px` (fewer columns when
the font grows). The widths are clamped as for a drag by the user. The resize that follows lays out
all of the window again. If the widths are still those that the zoom set, they are scaled from
`zoomBase`. Thus a zoom in and back out returns the same widths. -/
def zoomPanes (sh : Shell) (px : Nat) : Shell :=
  let p := sh.st.prefs
  let (bpx, bsw, biw) := match sh.zoomBase with
    | some (base, (lsw, liw)) => if lsw == p.sidebarWidth && liw == p.infoWidth then base
      else (sh.fontPx, p.sidebarWidth, p.infoWidth)
    | none => (sh.fontPx, p.sidebarWidth, p.infoWidth)
  let sw := max Layout.minSidebarWidth (scaleCols bsw bpx px)
  let iw := max Layout.minInfoWidth (scaleCols biw bpx px)
  { sh with st := { sh.st with prefs := { p with sidebarWidth := sw, infoWidth := iw } },
            zoomBase := some ((bpx, bsw, biw), (sw, iw)) }

/-- Clicks in this many ms on the same cell count as a double or triple click. -/
def multiClickMs : Nat := 350

/-- An answer for the reducer, delivered by the next `drainJobs`. -/
def pushEvent (sh : Shell) (e : Event) : Shell :=
  let t : Task (Except IO.Error Event) := .pure (.ok e)
  { sh with jobs := sh.jobs.push t }

/-- The answers that a running job gives on before it ends (the batches of a search). The next
`drainJobs` delivers them before the answer of the job itself. -/
initialize streamed : IO.Ref (Array Event) ← IO.mkRef #[]

/-- Gives on `e` from the thread of a running job (`streamed`). -/
def pushStreamed (e : Event) : IO Unit := streamed.modify (·.push e)

/-- How many times the loop collected the answers of the jobs (`drainJobs`, one time in each
iteration). -/
initialize drains : IO.Ref Nat ← IO.mkRef 0

/-- Gives on `e` (`pushStreamed`) and waits until the loop collected it and drew the frame after it.
This is two more `drainJobs`, at most `maxMs`. The second starts the iteration after the one whose
frame shows `e`. The first hit of a search uses this function, so that the hit is on screen before
the search continues. The result says how the wait ended: `true` after the two drains, `false`
when `maxMs` passed first. -/
def pushStreamedShown (e : Event) (maxMs : Nat := 100) : IO Bool := do
  let g ← drains.get
  pushStreamed e
  let t0 ← IO.monoMsNow
  repeat
    if (← drains.get) ≥ g + 2 then return true
    if (← IO.monoMsNow) ≥ t0 + maxMs then return false
    IO.sleep 1
  return false

end Ideil.UI
