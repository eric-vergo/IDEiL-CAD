/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.State.CadLayout

/-!
# Applying engine updates

How the `EngineUpdate`s of the engine bridge reach the state:

* the infoview of the active document (`infoWidth`, `infoBodyRows`, `infoState`, `setInfo`,
  `applyInfoUpdate`);
* the queued navigation answers (`queueNavAnswers`);
* `applyEngineUpdate`, and the rule for a CAD result in the message line (`settleQuote`);
* the diagnostics helpers (`diagsOnLine`, `mapPos`, `shiftDiags`), which keep stale diagnostics
  aligned until the engine is current.

## Implementation notes

Navigation answers cannot be handled in `applyEngineUpdate`, which returns a `State` and no
commands. But it is possible that an answer must have a command (`Cmd.openFile` for a definition).
Thus the answers are queued in `State.navInbox` and handled on the next `Event.tick`.
-/

namespace Ideil.UI

open Ideil.Core

namespace State

/-! ### The infoview -/

/-- `s` with a request that the engine bridge look at every build product of the followed tab's
check again, at once (`State.inputsWanted`). The window that comes back to the front and a save
call it: the usual reason for either is a build outside IDEiL, in a terminal. -/
def wantInputs (s : State) : State := { s with inputsWanted := s.inputsWanted + 1 }

/-- `s` after the window was drawn `focused` and was drawn `was` before (`none`: never drawn). A
window that comes back to the front asks for every input to be looked at again (`wantInputs`).
The GUI calls it with the focus of each frame; the terminal UI has its own event for it
(`Event.focus`). -/
def noteWindowFocus (s : State) (was : Option Bool) (focused : Bool) : State :=
  if was == some false && focused then s.wantInputs else s

/-- The text width of the infoview (its rectangle minus the border column). When the infoview is
hidden, it is the preference. -/
def infoWidth (s : State) : Nat :=
  let w := (layout s).infoview.w
  (if w == 0 then s.prefs.infoWidth else w) - 1

/-- Body rows of the infoview (below its title row). -/
def infoBodyRows (s : State) : Nat := (layout s).infoview.h - 1

/-- The line whose messages the infoview shows: the pinned one, else the cursor's. -/
def infoLine (s : State) : Nat := (s.cur.info.pinned.map (·.line)).getD s.buf.cur.line

/-- The infoview of the active document, with the message sections for `infoLine`, the focus flag,
the fields of the title and the drawn formulas. The messages are as IDEiL shows them (`shownDiags`).
This is what `render`, `rowToggles` and the pane keys see. -/
def infoState (s : State) : Infoview.InfoviewState :=
  -- the text beside the picture of the CAD layout is the focused group's tab of `swapped`
  let s := if s.infoBeside then s.swapped else s
  let st := s.cur.info
  let l := s.infoLine
  -- a read-only tab has no engine to answer, so its title follows the cursor
  let pos := if s.readOnly then st.pinned.getD s.buf.cur else st.pos
  -- the messages as the last layout took them while the diagnostics and the line are the same (the
  -- same arrays, so the layout fits by pointer: `Infoview.LayKey.fits`)
  let ds := s.shownDiags s.cur
  let st := match st.lay? with
    | some c =>
      if c.line == l && Ideil.Core.sameOrEq c.diags ds then
        { st with messagesAt := c.key.messagesAt, allMessages := c.key.allMessages }
      else st.withDiags ds l
    | none => st.withDiags ds l
  let st := { st with focused := s.focus == Focus.infoview, pos }
  -- the restart button only where there is an engine to restart; the pixel GUI's colours
  { st with buttons := s.prefs.chrome.infoButtons, file := s.cur.tabName,
            restart := !s.readOnly && s.cur.lang.hasEngine,
            gui := s.pxGeom.isSome, look? := if s.pxGeom.isSome then s.mathLook? else none,
            mathSig := s.mathSig }

/-- True if goal requests are permitted (not when the infoview is paused with `‖`). -/
def goalsAllowed (s : State) : Bool := !s.cur.info.paused

/-- `s` with the infoview state `st` of the active document. The focus flag and the drawn formulas
are not stored, because `infoState` derives them from the state. -/
def setInfo (s : State) (st : Infoview.InfoviewState) : State :=
  -- the formulas' drawing is the frame's (`infoState`), never kept: it holds the state it came from
  let set (s : State) : State :=
    s.modifyDoc fun d => { d with info := { st with focused := false, look? := none } }
  if s.infoBeside then (set s.swapped).swapped else set s

/-- The infoview fields at document level of an engine update (already checked to be for the active
document). Automatic show: the first non-empty goals of a document show the hidden pane one time,
when the window is wide enough. -/
def applyInfoUpdate (s : State) (u : EngineUpdate) : State :=
  let s := match u.infoStale with
    | some b => s.modifyDoc fun d => { d with info := { d.info with stale := b } }
    | none => s
  match u.goals with
  | none => s
  | some (g, pos) =>
    let s := s.modifyDoc fun d => { d with info := d.info.apply g pos d.diagnostics,
                                           goalsText := g.toLines }
    -- rows that disappeared (fewer goals, "No goals") take `sel` / `scroll` with them
    -- with pixel chrome the position in points is kept (the part of a row too), only clamped
    let (rh, tail) := match s.pxGeom, (layout s).px with
      | some g, some p =>
        (max g.cellH 1, ((p.tiles.find? (·.name == "infoview")).map (·.tail)).getD 0)
      | _, _ => (0, 0)
    let s := s.setInfo (s.infoState.clampRows s.infoWidth s.infoBodyRows rh tail)
    let info := s.cur.info
    if info.autoShown then s
    else if s.showGoals then
      s.modifyDoc fun d => { d with info := { d.info with autoShown := true } }
    -- only when the editor keeps `Layout.autoInfoMinEditor` columns, and never when it would
    -- hide a shown split; a widened infoview that no longer fits shows narrower (`autoInfoWidth`)
    -- in the CAD layout only its button shows it
    else if s.cadLayout.on then s
    else match (if g.goals.isEmpty then none else Layout.autoInfoWidth s.prefs s.cols) with
    | none => s
    | some w =>
      let s' := { s with prefs := { s.prefs with infoWidth := w } }
      -- nor when it would not show (it yields to the split): it fires later
      let l' := layout (s'.setShowGoals true)
      if (!s'.isSplit || (layout s').splitBorder.isEmpty || !l'.splitBorder.isEmpty) &&
          l'.infoview.w > 0 then
        { (s'.setShowGoals true) with infoAuto := true }.modifyDoc fun d =>
          { d with info := { d.info with autoShown := true } }
      else s

/-! ### Engine updates -/

/-- Queues the navigation answers of an update (for the active document) for the next tick. -/
def queueNavAnswers (s : State) (u : EngineUpdate) : State :=
  let a : Array NavAnswer :=
    (u.hover.map fun (i, h) => NavAnswer.hover i h).toArray ++
    (u.definitions.map fun (i, l) => NavAnswer.definitions i l).toArray ++
    (u.completions.map fun (i, c) => NavAnswer.completions i c).toArray ++
    (u.references.map fun (i, r) =>
      let others := match u.referencesElsewhere with
        | some (j, o) => if j == i then o else {}
        | none => {}
      NavAnswer.references i r others).toArray ++
    (u.renameEdits.map fun (i, e) => NavAnswer.renameEdits i e).toArray ++
    (u.symbols.map fun (i, x) => NavAnswer.symbols i x).toArray ++
    (u.goalHover.map fun (i, h) => NavAnswer.goalHover i h).toArray ++
    (u.codeActions.map fun (i, c) => NavAnswer.codeActions i c).toArray ++
    (u.docs.map fun (i, l, n) => NavAnswer.docs i l n).toArray ++
    (u.scratch.map fun (i, d) => NavAnswer.scratch i d).toArray
  if a.isEmpty then s else { s with navInbox := s.navInbox ++ a }

/-- The message for `feature` when the active engine cannot do it (`engineRefusals`, written by the
engine side: `Ideil.Engine.External.Limits`). The value is `none` when the engine can do it. -/
def engineRefusal? (s : State) (feature : String) : Option String :=
  (s.engineRefusals.find? (·.1 == feature)).map (·.2)

/-- `s` without the text of the message line that quotes a CAD result (`quotesCadResult`), and
without the toast that shows it. A key wrote such a text (F8, Enter on a row of the Problems list),
and it stays as it was written. (An older toast never quotes one: `PxDialog.noteMessage`.) -/
def dropCadQuotes (s : State) : State :=
  { s with message := if quotesCadResult s.message then "" else s.message
           toastSeen := if quotesCadResult s.toastSeen then "" else s.toastSeen }

/-- `s` after a step: an event (`State.update`) or an update of the engine bridge
(`applyEngineUpdate`). A text of the message line that quotes a CAD result stays as a key or a press
wrote it. Thus it goes (`dropCadQuotes`) when what it was written for (`State.quoteOf?`) does: its
tab is not the followed one any more, the text or the messages of that tab are others, or its
results are not confirmed any more (`resultLead?`).

A text that was written for a result that is not confirmed has words before that result
(`shownDiags`), and it stays. -/
def settleQuote (s : State) : State :=
  let forget := if s.quoteOf?.isNone then s else { s with quoteOf? := none }
  if !quotesCadResult s.message then forget else
  let d := s.cur
  let confirmed := (s.resultLead? d).isNone
  match s.quoteOf?.filter (·.text == s.message) with
  | some q =>
    if confirmed && q.uid == d.uid && q.gen == d.editGen &&
        Ideil.Core.sameOrEq q.diags d.diagnostics then s
    else { s.dropCadQuotes with quoteOf? := none }
  | none =>
    if !confirmed then forget else
    { s with quoteOf? := some { text := s.message, uid := d.uid, gen := d.editGen,
                                diags := d.diagnostics } }

/-- Merges an engine update into the state:

* always the labels, the message, the build output and the blueprint mirror;
* the board of the statements of the engines, as a whole, when the update carries one
  (`EngineUpdate.board`);
* the fields at document level only when the update is for the active document
  (`EngineUpdate.path`), with the infoview update and the navigation answers queued.

When a CAD result of the active document was confirmed and is not any more, or changed, the message
line does not go on quoting it (`settleQuote`). -/
private def applyToActive (s : State) (u : EngineUpdate) : State :=
  -- (a text written since the last step belongs to the results before the update)
  let s := s.settleQuote
  -- a new negative verdict after a save replaces "Saved …" with its full text: the status
  -- bar may only have room for `check: declined`. Not otherwise: the message row
  -- also shows the diagnostic under the cursor, which a late verdict must not hide.
  let verdict := match u.checkLabel with
    | some l => if l != s.checkLabel && u.message.isNone && s.message.startsWith "Saved " &&
        ["check: declined", "check: skipped", "check: rejected", "check: invalid"].any
          (fun (p : String) => l.startsWith p) then some l else none
    | none => none
  let s := match verdict with | some l => s.withMessage l | none => s
  -- "Restarting engine" goes once the engine states the file checked
  let finishedRun := match u.engineRun with
    | some .ready | some (.noProject _) | some (.uncovered _) => true
    | _ => false
  let s := if s.message == "Restarting engine" && finishedRun then s.clearMessage else s
  -- doc-level fields only for the document they were computed for: a late answer for a tab
  -- that is no longer active is dropped
  let forActive := match u.path with | some p => p == s.doc.path | none => true
  -- what the engines say of the open documents: the bridge's board replaces the one held, as
  -- a whole (the one place `State.board` is written); no tab keeps a verdict of its own
  let s := match u.board with
    | some b => { s with board := b }
    | none => s
  -- an engine has reported on the active tab (`EditorDoc.heard`)
  let hears := forActive && (match u.engineRun with
    | some .ready | some .busy | some .awaitingLake | some .stopped | some (.noProject _)
    | some (.uncovered _) => true
    | _ => false)
  let s := if hears && !s.cur.heard then s.modifyDoc fun d => { d with heard := true } else s
  let s := if forActive then
      (s.modifyDoc fun d => { d with diagnostics := u.diagnostics.getD d.diagnostics,
                                     goalsText := u.goalsText.getD d.goalsText,
                                     semTokens := u.semTokens.orElse fun _ => d.semTokens,
                                     declStatus := u.declStatus.orElse fun _ => d.declStatus,
                                     -- the leading lines the statuses still describe
                                     declFresh := match u.declStatus with
                                       | some ds =>
                                         let m := min ds.text.size d.buf.lines.size
                                         some (LineDiff.preFrom ds.text d.buf.lines m 0)
                                       | none => d.declFresh,
                                     progressLine := u.progressLine.getD d.progressLine,
                                     audit := u.audit.orElse fun _ => d.audit,
                                     auditReady := u.auditReady.getD d.auditReady,
                                     auditErrors := u.auditErrors.getD d.auditErrors,
                                     auditGap? := u.auditGap.getD d.auditGap?,
                                     importStamp? := u.importStamp.getD d.importStamp? })
      |>.applyInfoUpdate u |>.queueNavAnswers u
    else s
  -- workspace trust refused the active document, and its last answer names nothing restricted: a
  -- link in its path leads to another place now. The place is looked up again (`trustKick`) for
  -- the banner. The prompt waits for the user (`TrustView.quiet`)
  let s := if forActive && u.engineRun matches some .restricted &&
      s.trust.doc?.any (·.restricted.isEmpty) then
      { s with trust := { s.trust with docAsked := "", quiet := true } }
    else s
  { s with
    engineLabel := u.engineLabel.getD s.engineLabel
    engineRefusals := u.engineRefusals.getD s.engineRefusals
    engineWorkers := u.workers.getD s.engineWorkers
    checkLabel := u.checkLabel.getD s.checkLabel
    -- the status bar's items are the active document's: a report about another tab (a hidden
    -- one whose check is no longer confirmed) changes that tab only
    engineRun := if forActive then u.engineRun.getD s.engineRun else s.engineRun
    recheckWhy := if forActive then u.recheckWhy.getD s.recheckWhy else s.recheckWhy
    checkRun := if forActive then u.checkRun.getD s.checkRun else s.checkRun
    message := (u.message.map s.engineMessage).getD s.message
    build := match u.build with
      | some d =>
        -- a new run (fewer lines than before) clears the jump selection
        let sel := if d.lines.size < s.build.data.lines.size then none else s.build.sel
        -- a background blueprint rebuild leaves the panel as it was
        { data := d, visible := s.build.visible || !s.bpAuto.background, sel }
      | none => s.build
    blueprint := match u.blueprint with | some b => s.blueprint.apply b | none => s.blueprint
    -- the workspace symbols found, for the open quick pick whatever the tab
    overlay := match u.wsSymbols, s.overlay with
      | some a, some (.quickPick q) => some (.quickPick (q.withWsAnswer a))
      | _, o => o }
  |> settleQuote
  -- build output (the panel opening or growing) keeps the editor's scroll, as a resize does
  -- (`State.resize`): the caret may leave the view
  |> fun s' => if u.build.isSome then s'.clampScroll else s'
  -- no frame shows a pass of the audit that this update took the ground from
  |> auditSettled

/-- Merges an engine update into the state (`applyToActive`). An update for the followed tab goes to
that tab, also when it is the tab beside the focused one (`followsBeside`). Then the answers to the
requests of a pointer or a cursor in that tab are dropped, because the focus left it. -/
def applyEngineUpdate (s : State) (u : EngineUpdate) : State :=
  if s.followsBeside && !s.drawingOther && u.path == some s.followed.doc.path then
    let r := (s.swapped.applyToActive { u with build := none }).swapped
    let r := { r with navInbox := s.navInbox }
    if u.build.isSome then r.applyToActive { build := u.build } else r
  else s.applyToActive u

/-! ### Diagnostics -/

/-- Last line a diagnostic visibly touches: a range ending at column 0 of a
later line does not cover that line. -/
def _root_.Ideil.UI.Diag.lastLine (d : Diag) : Nat :=
  if d.stop.col == 0 && d.stop.line > d.start.line then d.stop.line - 1 else d.stop.line

/-- The diagnostics that touch buffer line `l`, most severe first, as IDEiL shows them
(`shownDiags`). -/
def diagsOnLine (s : State) (l : Nat) : Array Diag :=
  let ds := s.shownDiags s.cur <|
    s.diagnostics.filter fun d => d.start.line ≤ l && l ≤ d.lastLine
  let rank : Severity → Nat := fun | .error => 0 | .warning => 1 | .info => 2
  ds.qsort fun a b => rank a.severity < rank b.severity

/-- The diagnostics whose mark is at line `l`, most severe first: those that touch the line, and at
the head of a closed fold the errors and warnings of the hidden lines too. -/
def marksOnLine (s : State) (l : Nat) : Array Diag :=
  let own := s.diagsOnLine l
  match s.cur.fold.map.bandAt? (l + 1) with
  | none => own
  | some b =>
    if b.shown || b.first != l + 1 || b.size > 0 then own else
    let hidden := s.shownDiags s.cur <| s.diagnostics.filter fun d =>
      d.severity != .info && b.first ≤ d.start.line && d.start.line ≤ b.last
    let of (x : Severity) (ds : Array Diag) := ds.filter (·.severity == x)
    of .error own ++ of .error hidden ++ of .warning own ++ of .warning hidden ++ of .info own

/--
Keeps stale diagnostics aligned until the engine is current. An edit moved the cursor from `o` to
`n` and changed the line count by `delta`. At most one line is removed for each edit, because
Backspace/Delete join two lines. When `delta = 0`, the edit changed the length of line `o.line` by
`lenDelta`. Positions after the edit point move with their text.
-/
def mapPos (o n : Pos) (delta lenDelta : Int) (p : Pos) : Pos :=
  let add (x : Nat) (d : Int) : Nat := (Int.ofNat x + d).toNat
  if delta > 0 then
    -- text inserted at `o`; the rest of `o`'s line now ends up on `n.line`
    if p.line == o.line && p.col ≥ o.col then ⟨n.line, p.col - o.col + n.col⟩
    else if p.line > o.line then { p with line := add p.line delta }
    else p
  else if delta < 0 then
    -- line `j` was joined onto the end of line `n.line` (at column `n.col`)
    let j := if n.line < o.line then o.line else o.line + 1
    if p.line == j then ⟨n.line, n.col + p.col - (if j == o.line then o.col else 0)⟩
    else if p.line > j then { p with line := add p.line delta }
    else p
  else if p.line != o.line || lenDelta == 0 then p
  else if lenDelta > 0 then
    if p.col ≥ o.col then { p with col := add p.col lenDelta } else p
  else
    if p.col ≥ n.col + lenDelta.natAbs then { p with col := add p.col lenDelta } else p

/-- `ds` with each position moved by `mapPos` for one edit (see there). It does not change when the
edit changed neither the line count nor the length of the line. -/
def shiftDiags (ds : Array Diag) (o n : Pos) (delta lenDelta : Int) : Array Diag :=
  if delta == 0 && lenDelta == 0 then ds else
  let mv := mapPos o n delta lenDelta
  ds.map fun d => { d with start := mv d.start, stop := mv d.stop }

end State

end Ideil.UI
