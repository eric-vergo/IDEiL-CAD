/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.App.Commands
import Ideil.UI.App.CadPreview
import Ideil.UI.Composition

/-!
# Shell loop

The loop that the two shells run. It has these parts:

* `applyEvents`: a tick, then the events through `update` and `runCmds`, then `State.afterEvents`.
  The presses of a batch go before its wheel events (`pointerFirst`). If one event causes an
  exception, `reportFault` reports it and the loop continues;
* `afterTick`: tell the engine about an edit, refresh the recovery copy, poll the hooks;
* `drainJobs`;
* `tickOnce`: one iteration (read, events, jobs, the terminal panel, tick, present);
* `runWith`, which repeats `tickOnce` until quit.

`stampClicks` counts double and triple clicks.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

/-- Fills in `Mouse.clicks` for a press from the time and cell of the previous press. -/
def stampClicks (sh : Shell) (now : Nat) (m : Mouse) : Shell × Mouse :=
  if m.kind != .press then (sh, m) else
  let n := match sh.lastClick with
    | some (t, c, r, k) =>
      if now ≤ t + multiClickMs && c == m.col && r == m.row && k < 3 then k + 1 else 1
    | none => 1
  ({ sh with lastClick := some (now, m.col, m.row, n) }, { m with clicks := n })

/-- What an event is, in a few words, for `reportFault`. -/
def eventWhat : Event → String
  | .key .. => "a key" | .mouse _ => "a mouse event" | .resize .. => "a resize"
  | .focus _ => "a focus change" | .closeRequest => "the close button" | .tick _ => "a tick"
  | .app _ => "a background job's answer" | .compose _ => "an input method's composition"
  | .replace _ => "an input method's replacement"
  | .typedBreak => "a typed line break" | .typedTab => "a typed tab"

/-- With `IDEIL_GUI_TRACE=1`, the loop notes what asked for each frame (`noteCause`), for the `why`
field of the frame trace. Else nothing is collected. -/
builtin_initialize causesOn : Bool ← return (← IO.getEnv "IDEIL_GUI_TRACE") == some "1"
/-- The causes noted after the frame trace last took them (`takeCauses`), each one time, at most 16.
-/
initialize causes : IO.Ref (Array String) ← IO.mkRef #[]

/-- Notes `c` as a cause of the next frame (only when the frame trace is on). -/
def noteCause (c : String) : IO Unit := do
  if causesOn then causes.modify fun a => if a.contains c || a.size ≥ 16 then a else a.push c

/-- The causes noted after the last call, emptied. -/
def takeCauses : IO (Array String) := causes.modifyGet (·, #[])

/-- A short word for an event's kind, for the frame trace's causes. -/
def eventTag : Event → String
  | .key .. => "key" | .mouse _ => "mouse" | .resize .. => "resize" | .focus _ => "focus"
  | .closeRequest => "close" | .tick _ => "tick" | .app _ => "job" | .compose _ => "compose"
  | .replace _ => "replace" | .typedBreak => "break" | .typedTab => "tab"

/-- The fields an engine update sets, joined by `+`, for the frame trace's causes. -/
def EngineUpdate.tag (u : EngineUpdate) : String :=
  let fs : List (String × Bool) :=
    [("path", u.path.isSome), ("label", u.engineLabel.isSome), ("recheck", u.recheckWhy.isSome),
     ("refusals", u.engineRefusals.isSome), ("workers", u.workers.isSome),
     ("check", u.checkLabel.isSome),
     ("diags", u.diagnostics.isSome), ("goalsText", u.goalsText.isSome),
     ("message", u.message.isSome), ("build", u.build.isSome), ("sem", u.semTokens.isSome),
     ("goals", u.goals.isSome), ("stale", u.infoStale.isSome), ("hover", u.hover.isSome),
     ("defs", u.definitions.isSome), ("compl", u.completions.isSome),
     ("refs", u.references.isSome || u.referencesElsewhere.isSome),
     ("ws", u.wsSymbols.isSome), ("rename", u.renameEdits.isSome), ("syms", u.symbols.isSome),
     ("decl", u.declStatus.isSome), ("progress", u.progressLine.isSome),
     ("audit", u.audit.isSome || u.auditReady.isSome), ("goalHover", u.goalHover.isSome),
     ("actions", u.codeActions.isSome), ("blueprint", u.blueprint.isSome)]
  let on := fs.filterMap fun (n, b) => if b then some n else none
  if on.isEmpty then "none" else "+".intercalate on

/-- An exception when the loop handles `what`. One line on stderr and the status line tell about it,
and the loop continues with `sh`. One bad message must never stop the app, and it must not be
hidden. The error's text can name a file of the project, and the user's terminal reads stderr, so
it is printed as `Ideil.Term.Screen.safeLines` shows it. -/
def reportFault (sh : Shell) (what : String) (e : IO.Error) : IO Shell := do
  IO.eprintln s!"ideil: internal error while handling {what} (the editor goes on): \
    {Ideil.Term.Screen.safeLines (toString e)}"
  let line := (toString e |>.splitOn "\n").headD ""
  return { sh with
    st := { sh.st with message := s!"Internal error ({what}): {line}" }, needFrame := true }

/-- True if `e` is a wheel event (a wheel step or a precise delta, on either axis). -/
def isWheel : Event → Bool
  | .mouse m => m.kind == .wheelUp || m.kind == .wheelDown || m.kind == .wheelLeft ||
      m.kind == .wheelRight
  | _ => false

/-- True if `e` is a pointer button event: a press, a drag or a release. -/
def isPointerButton : Event → Bool
  | .mouse m => m.kind == .press || m.kind == .drag || m.kind == .release
  | _ => false

/-- The events of a batch in the order that the reducer takes them. The rules are these:

* Each pointer button event (a press, a drag, a release) goes before the earlier wheel events of the
  batch. This applies when only wheel and pointer button events are between them.
* Each other event, and the end of the batch, first takes the wheel events held back until then.

The shell maps the point of a pointer event with the frame that it drew last. Thus a press lands on
the row drawn there, and not on a row that a wheel event of the same batch moved under it. The wheel
still applies, immediately after. Each kind keeps its own order. A key or any other event keeps its
place among the presses, so text typed before a press goes where it was typed. -/
def pointerFirst (evs : Array Event) : Array Event := Id.run do
  if !evs.any isWheel || !evs.any isPointerButton then return evs
  let mut out : Array Event := #[]
  let mut held : Array Event := #[]
  for e in evs do
    if isWheel e then held := held.push e
    else if isPointerButton e then out := out.push e
    else
      out := out ++ held |>.push e
      held := #[]
  return out ++ held

/-- `sh` with the caret's moves counted for the native view (`Composition.count`). With `took`
the state before an event that is a text message whose text the editor took
(`Composition.tookText`): one more taken message (`Shell.imeTaken`), and a move when the caret moved
between the last count and that state. Without it: a move when the caret moved between the last
count and `sh.st`. A move adds one to `Shell.imeMoved` and makes the next frame send the view the
text before the caret (`Shell.imeDue`); `Shell.imeCaret` becomes the caret of `sh.st`. The loop
calls it after each event, and the GUI before it sends the text, so a move between events (a
reload, an engine's edit) counts too. The work is constant. -/
def noteCaret (sh : Shell) (took : Option State) : Shell :=
  let now := UI.Composition.caretOf sh.st
  let moved := match sh.imeCaret, took with
    | some c, some s => UI.Composition.movedCaret c (UI.Composition.caretOf s)
    | some c, none => UI.Composition.movedCaret c now
    | none, _ => false
  { sh with imeTaken := sh.imeTaken + (if took.isSome then 1 else 0),
            imeMoved := sh.imeMoved + (if moved then 1 else 0),
            imeDue := sh.imeDue || moved, imeCaret := some now }

/-- Feeds the events of one tick through the reducer and runs their commands, in this order:

1. a `.tick` with the shell clock;
2. `evs`, with each press before the wheel events of the batch that came before it (`pointerFirst`);
3. the step after the batch (`State.afterEvents`: the eases advanced to the tick).

It stops at quit (`sh.quit`). If the commands of one event cause an exception, `reportFault` reports
it, and the next event continues. Each event of the native view's text messages whose text the
editor took (`Composition.tookText`) adds one to `Shell.imeTaken`, and every other move of the
caret adds one to `Shell.imeMoved` (`noteCaret`). -/
def applyEvents (hooks : Hooks) (pf : Platform) (sh : Shell) (evs : Array Event) : IO Shell := do
  let now ← IO.monoMsNow
  let mut sh := sh
  for e in #[Event.tick now] ++ pointerFirst evs do
    let e ← match e with
      | .mouse m =>
        let (sh', m') := stampClicks sh now m
        sh := sh'
        pure (Event.mouse m')
      | e => pure e
    match e with
    | .tick _ => pure ()
    | .resize .. => sh := { sh with prev := none, needFrame := true }; noteCause "resize"
    | e => sh := { sh with needFrame := true }; noteCause (eventTag e)
    let (st, cmds) := update sh.st e
    noteTakenCopy st e
    -- a Markdown preview re-renders on the tick its debounce ends
    if e matches .tick _ && sh.st.allDocs.any (·.md.dueAt.isSome) then
      sh :=
        { sh with needFrame := true }
    -- a smooth scroll moves the view on every tick while it eases (`RunSmooth`), and its last one
    if e matches .tick _ && (sh.st.smooth.active || st.smooth.active) then
      sh := { sh with needFrame := true }
    -- a ring over a CAD view shows, or is still appearing, on the ticks from its time on
    -- (`State.cadWakeAt?`)
    if e matches .tick _ && sh.st.cadWakeAt?.any (· ≤ now) then
      sh := { sh with needFrame := true }
    let before := sh.st
    sh ← try runCmds hooks pf { sh with st } cmds
      catch err => reportFault { sh with st } (eventWhat e) err
    -- the count of the native view's text messages that the editor took, and of the other moves
    let took := UI.Composition.isTextMessage e && UI.Composition.tookText before sh.st e
    sh := noteCaret sh (if took then some before else none)
    if sh.quit then break
    -- the window came back to the front: every tab is compared with the disk
    if e matches .focus true then
      sh ← try checkDisk hooks sh true false catch err => reportFault sh "the disk check" err
  -- the eases advance after the batch, so its presses met what was drawn (`State.afterEvents`)
  if !sh.quit && sh.st.smooth.due.isSome then
    let (st, cmds) := sh.st.afterEvents
    sh ← try runCmds hooks pf { sh with st, needFrame := true } cmds
      catch err => reportFault { sh with st } "a smooth scroll" err
  return sh

/-- The header of the active tab's recovery copy (`Backup`, text empty) for the terminal's crash
handler: a file's tab, as `wantedCopies` writes it. -/
def crashHead (sh : Shell) : IO Backup := do
  let st := sh.st
  let c := st.buf.cur
  return { kind := .file, path := (Path.normPath (st.absPath st.doc.path)).toString,
           root := ← copyRoot st, writer := (← Ideil.Project.Recovery.self).name,
           time := ← Ideil.Project.Recovery.nowSeconds,
           mtime := st.doc.mtime, place := Backup.placeName st.doc.readAt,
           digest := Backup.digestOf st.doc.readAt,
           group := if st.isSplit then st.activeGroup else 0,
           index := st.active, line := c.line, col := c.col,
           view := some (st.doc.finalNewline, st.doc.crlf) }

/-- Gives the recovery copy of the active tab to the crash handler of the terminal
(`Platform.setRecovery`), for the recovery path `rp`. The copy is `crashHead` and the text of the
tab (`Backup.encode`). For a tab of at most `recoveryTaskLines` lines, it does this immediately. A
larger tab is serialized in a task, one at a time. An edit when a task runs marks the text of the
handler stale. `crashTextDone` starts the next task after the handler gets the text of the current
task. Until then, the handler holds the text of an earlier edit. -/
def handCrashText (pf : Platform) (sh : Shell) (rp : String) : IO Shell := do
  let head ← crashHead sh
  let x := sh.st.cur.layout
  if sh.st.buf.lines.size ≤ recoveryTaskLines then
    if let .ok text := x.payload then pf.setRecovery rp { head with text }.encode
    return { sh with crashText := none, crashTextStale := false }
  if sh.crashText.isSome then return { sh with crashTextStale := true }
  -- the task holds only the text (see `writeCopyLater`) and serializes it itself
  let t ← IO.asTask (do
    let .ok text ← IO.lazyPure fun _ => x.payload
      | throw (IO.userError "Cannot preserve the line endings in the crash copy")
    pure { head with text }.encode)
  return { sh with crashText := some (t, rp), crashTextStale := false }

/-- A text for the crash handler that a task serialized. The handler gets it when it is ready, if
the active tab is still the dirty tab of that recovery path (a save clears `Shell.crashText`). A
stale text is followed by the next text. -/
def crashTextDone (pf : Platform) (sh : Shell) : IO Shell := do
  let some (t, rp) := sh.crashText | return sh
  unless ← IO.hasFinished t do return sh
  let sh := { sh with crashText := none }
  let still := sh.st.dirty && !sh.st.readOnly && !sh.st.cur.isUntitled &&
    ((← Ideil.Project.Recovery.path? sh.st.doc.path).map (·.toString)) == some rp
  if !still then return { sh with crashTextStale := false }
  if let .ok text := t.get then pf.setRecovery rp text
  if sh.crashTextStale then handCrashText pf { sh with crashTextStale := false } rp else return sh

/-- After the events of a tick: tells the engine about an edit, and refreshes the crash-recovery
copy. Then it polls the hooks, at most every `pollMs` (0 = every tick). -/
def afterTick (hooks : Hooks) (pf : Platform) (sh : Shell) (pollMs : Nat := 0) : IO Shell := do
  let mut sh := sh
  let now ← IO.monoMsNow
  if sh.changed then
    hooks.onDocChanged sh.st
    -- what the crash handler writes if the process dies before the next save
    -- (`IDEIL_RECOVERY=off`: the test harness, which kills apps on repo fixtures); only where
    -- there is a handler (the terminal), so the GUI never serializes the buffer for it
    if sh.st.dirty && !(← recoveryOff) then
      unless sh.st.readOnly || sh.st.cur.isUntitled || !pf.keepsCrashText ||
          !sh.st.cur.holdsChange do
        if let some rp ← Ideil.Project.Recovery.path? sh.st.doc.path then
          -- the handler only opens the file: its directory must be there already
          try
            if let some d := rp.parent then Ideil.Project.Recovery.ensureDir d
            sh ← handCrashText pf sh rp.toString
          catch _ => pure ()
      -- and the shell's own copies, `recoveryMs` after the last change
      sh := scheduleRecovery sh now
    sh := { sh with changed := false }
  -- a tab saved, closed or reverted, the scratchpad's input edited: the copies follow
  let key := unsavedKey sh.st
  if key != sh.recoverKey then
    sh := scheduleRecovery { sh with recoverKey := key } now
  sh ← crashTextDone pf sh
  -- image tabs waiting for their file's probe get one; a closed tab's probe stops
  sh ← syncImageProbes sh
  -- CAD views: their sessions, their texts and their next requests to the CAD worker
  sh ← App.CadPreview.sync (← App.Cad.sync sh)
  -- the copy writes that ended: `backupsOn` follows them, a failure is said once
  sh ← noteCopyResults sh
  sh ← syncRecovery sh now
  -- a settings file read after launch that the bounded reader refused says why, once
  let notes ← Ideil.Project.ConfigDir.takeNotes
  unless notes.isEmpty do
    sh := { sh with st := sh.st.withMessage ("  ".intercalate notes.toList), needFrame := true }
  -- `diskPollMs` passed: every open tab is compared with the disk, shown or not (a hidden tab
  -- must not keep a mark for text that is no longer its file's); the active tab changed: it is
  if now ≥ sh.diskCheckAt + sh.diskPollMs then
    sh ← checkDisk hooks sh true false
  else if sh.diskCheckFor != (sh.st.active, sh.st.doc.path.toString) then
    sh ← checkDisk hooks sh false false
  if pollMs == 0 || now ≥ sh.lastPoll + pollMs then
    -- every open tab has its identity before the engine is asked about it (`State.withUids`)
    sh := { sh with lastPoll := now, st := sh.st.withUids }
    for u in ← hooks.poll sh.st do
      noteCause s!"engine:{u.tag}"
      sh := { sh with st := sh.st.applyEngineUpdate u, needFrame := true }
  -- the goals at the cursor on every tick: a move is asked for in its own tick, an answer
  -- shown in the first tick after it came
  for u in ← hooks.pollGoals sh.st do
    noteCause "goals"
    let st := sh.st.applyEngineUpdate u
    -- goals that change what the infoview shows answer the user's move: drawn at once
    let answer :=
      st.cur.info.goals != sh.st.cur.info.goals || st.cur.info.stale != sh.st.cur.info.stale
    sh := { sh with st, needFrame := true, answerFrame := sh.answerFrame || answer }
  -- the workspace symbol searches on every tick: a query starts in the tick of its key, an
  -- answer (which wakes the loop) is drawn at once, also after a slow first load of the index
  for u in ← hooks.pollSymbols sh.st do
    sh := { sh with st := sh.st.applyEngineUpdate u, needFrame := true, answerFrame := true }
  return sh

/-- The answers of the finished `Cmd.io` jobs (the inbox of the shared loop), after what running
jobs gave on (`streamed`). The streamed items are read after the finished jobs were seen, so the
batches of a job come before its own answer. -/
def drainJobs (sh : Shell) : IO (Shell × Array Event) := do
  drains.modify (· + 1)
  if sh.jobs.isEmpty && (← streamed.get).isEmpty then return (sh, #[])
  let mut done : Array Event := #[]
  let mut rest := #[]
  for t in sh.jobs do
    if ← IO.hasFinished t then
      match t.get with
      | .ok e => done := done.push e
      | .error _ => pure ()
    else rest := rest.push t
  let early ← streamed.modifyGet fun es => (es, #[])
  return ({ sh with jobs := rest }, early ++ done)

/-- A quit signal (`Ideil.Rt.Signal.pending`). The recovery copies of the dirty tabs are written
immediately (`keepCopies`). Then the reducer quits without the unsaved-changes prompt
(`AppMsg.signalQuit`, which writes the settings and the session as a normal quit does). -/
def signalQuit (hooks : Hooks) (pf : Platform) (sh : Shell) (sig : UInt32) : IO Shell := do
  let sh ← keepCopies sh
  let sh ← try applyEvents hooks pf { sh with sigQuit := true } #[.app (.signalQuit sig.toNat)]
    catch e => reportFault sh "the quit signal" e
  return { sh with quit := true, sigQuit := true }

/-- One iteration of a shell: a pending quit signal first (`signalQuit`), then read,
`applyEvents` (input, then finished jobs), `afterTick`, present. `none` on quit. -/
def tickOnce (hooks : Hooks) (pf : Platform) (readInput : Shell → IO (Array Event))
    (present : Shell → IO Shell) (pollMs : Nat) (sh : Shell) : IO (Option Shell) := do
  let sig ← Ideil.Rt.Signal.pending
  let (sh, evs) ← if sig != 0 then pure (← signalQuit hooks pf sh sig, #[])
    else pure (sh, ← readInput sh)
  let (sh, done) ← drainJobs sh
  let (sh, termEvs) ← drainTerminal sh  -- shell output, after the jobs' answers
  let sh ← applyEvents hooks pf sh (evs ++ done ++ termEvs)
  if sh.quit then
    -- the shell ends with the app (SIGHUP, then SIGKILL after 100 ms)
    discard <| closeTerminal sh
    -- a signal's quit writes the copies of the unsaved buffers now; every other quit passed the
    -- check of `quitChecked`, which kept or removed each copy before the quit went on
    if sh.sigQuit then discard <| keepCopies sh
    return none
  let sh ← try afterTick hooks pf sh pollMs
    catch err => reportFault sh "the engine poll" err
  -- lex the visible rows, bracket pair, semantic overlay (the only place that lexes); the lines it
  -- showed from a guess are lexed by a task, asked for at once
  let (st, jobs) := RunLexAhead.kick sh.st.beforeCadFrame.prepareFrame
  let mut sh := { sh with st }
  for j in jobs do sh ← runJob pf sh j
  return some (← present sh)

/-- Iterate `tickOnce` until quit. A `repeat` loop, so a long session does not grow the stack. -/
def runWith (hooks : Hooks) (pf : Platform) (initial : State) (readInput : Shell → IO (Array Event))
    (present : Shell → IO Shell) (pollMs : Nat := 0) : IO Unit := do
  Ideil.Rt.Signal.install  -- after the terminal's own handlers (`Raw.enableRaw`)
  let mut sh : Shell := { st := initial, recentOn := true }
  repeat
    match ← tickOnce hooks pf readInput present pollMs sh with
    | some sh' => sh := sh'
    | none => break

end Ideil.UI
