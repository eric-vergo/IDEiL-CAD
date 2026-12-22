/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.State.Access

/-!
# Editor groups, the verdict of a tab, and tab names

The two groups of the split editor. The focused group is in `State.docs` and `State.active`, and the
other group is in `State.other?`. The functions are `isSplit`, `allDocs`, `swapped`, `focusGroup`,
`mapAllDocs`, `toGroupWith`, `dropFocusedGroup` and `inactiveLook`.

This module also has these items:

* what the engines say of a tab now (`verdictOf`), and the messages of a tab as IDEiL shows them
  (`shownDiags`);
* what names a tab: `EditorDoc.tabName`, `EditorDoc.withLang`, `EditorDoc.isBlank`, `anyDirty` and
  the window `title`.
-/

namespace Ideil.UI

open Ideil.Core

namespace State

/-! ### Editor groups -/

/-- True if two editor groups are open. -/
def isSplit (s : State) : Bool := s.other?.isSome

/-- Every open tab: the focused group's, then the other group's. -/
def allDocs (s : State) : Array EditorDoc := s.docs ++ ((s.other?.map (·.docs)).getD #[])

/-- The other group focused, everything else the same (the identity without a split). -/
def swapped (s : State) : State :=
  match s.other? with
  | none => s
  | some g => { s with docs := g.docs, active := g.active,
                       other? := some { docs := s.docs, active := s.active,
                                        tabScrollPx? := s.tabScrollPx? },
                       activeGroup := 1 - s.activeGroup, tabScrollPx? := g.tabScrollPx? }

/-- The other group's active tab. -/
def otherCur? (s : State) : Option EditorDoc := s.other?.map fun g => g.docs.getD g.active default

/-- Focuses group `g` (0 left, 1 right). The groups swap, and the engine follows (`.docSwitched`).
-/
def focusGroup (s : State) (g : Nat) : State × Array Cmd :=
  if !s.isSplit || g == s.activeGroup then ({ s with focus := .editor }, #[]) else
  let s := s.modifyDoc fun d => { d with undo := d.undo.breakGroup }
  ({ s.swapped with focus := .editor, hover? := none, completion? := none,
                     completionPending? := none },
   #[.docSwitched])

/-- `f` on every open tab of both groups. -/
def mapAllDocs (s : State) (f : EditorDoc → EditorDoc) : State :=
  { s with docs := s.docs.map f, other? := s.other?.map fun g => { g with docs := g.docs.map f } }

/-- `s` with an identity for each open tab that has none (`EditorDoc.uid`). A tab that has the
identity of a tab before it (a copy) gets a new identity. Thus no two open tabs share one, and no
other tab reads what an engine says of one tab (`Board.Row.uid`). The result is `s` itself when
there is nothing to give. The loops call this function before each poll of the engine (`afterTick`).
-/
def withUids (s : State) : State := Id.run do
  let all := s.allDocs
  let mut seen : Array Nat := #[]
  let mut clash := false
  for d in all do
    if d.uid == 0 || seen.contains d.uid then clash := true
    seen := seen.push d.uid
  if !clash then return s
  let mut next := s.nextUid
  let mut used : Array Nat := #[]
  let mut docs := s.docs
  for i in [0:docs.size] do
    let d := docs[i]!
    if d.uid == 0 || used.contains d.uid then
      docs := docs.set! i (d.withUid next)
      used := used.push next
      next := next + 1
    else used := used.push d.uid
  let mut other? := s.other?
  if let some g := s.other? then
    let mut odocs := g.docs
    for i in [0:odocs.size] do
      let d := odocs[i]!
      if d.uid == 0 || used.contains d.uid then
        odocs := odocs.set! i (d.withUid next)
        used := used.push next
        next := next + 1
      else used := used.push d.uid
    other? := some { g with docs := odocs }
  return { s with docs, other?, nextUid := next }

/-- True if `d` is the followed tab: the active tab of the focused editor group. This is the one
document for which the engine bridge reads its engine on each poll. The active tab of the other
group is not followed. When that group is drawn as its own group (`drawingOther`), no tab is
followed. -/
def follows (s : State) (d : EditorDoc) : Bool :=
  !s.drawingOther && d.uid != 0 && d.uid == s.cur.uid

/-- What the engines say of tab `d` now. This is the verdict of the row of the board for the path of
the file of `d`. The row must be of this same tab (`Board.find?`). Else it is nothing (the empty
verdict).

**Only the followed tab reads `ready`** (`follows`). For each other tab, hidden or shown in the
other editor group, a row that says `ready` reads `seen` (`DocVerdict.notFollowed`). Thus the rule
of the tick, which starts from `ready`, grants no positive mark to a tab whose engine is not read
now. Each mark is derived from this verdict at the time that it is drawn. No tab keeps a verdict. -/
def verdictOf (s : State) (d : EditorDoc) : DocVerdict :=
  let v := (s.board.find? d.doc.path.toString d.uid).getD {}
  if s.follows d then v else v.notFollowed

/-! ### CAD results that are not confirmed now -/

/-- True if the text `t` has a label of a CAD result, "exact, not proved" or "approximate".

A message does not say which command wrote it. Thus IDEiL knows a CAD result only by the words that
`CadView.Cad.reportText` gives it. This function and `isCadResult` are the only place of the editor
that reads these words. -/
def quotesCadResult (t : String) : Bool :=
  t.contains ": exact, not proved" || t.contains ": approximate"

/-- True if the message `x` is the result of a `#cad` command, or a failed `#guard_msgs` that quotes
one. The first line of a result is the volume of the solid and the label of the volume
(`quotesCadResult`). -/
def isCadResult (x : Diag) : Bool :=
  (x.severity == .info && x.message.startsWith "volume " &&
    quotesCadResult (x.message.takeWhile (· != '\n')).toString) ||
  (x.severity == .error && x.message.startsWith "❌️ Docstring on `#guard_msgs`" &&
    quotesCadResult x.message)

/-- The words that IDEiL puts before a CAD result of tab `d`, when that result is not confirmed now.
They are these:

* the reason that the verdict of the tab gives (`verdictOf`), for example "Dimensions was rebuilt
  since this file was checked";
* "not confirmed yet" while the engine checks the file: the result is of the check before or of the
  check that runs;
* else "from the last check".

The value is `none` only when the engine of the tab says now that it finished this text
(`DocVerdict.finishedAt`). Thus a tab that is not the followed one always has words. The rule asks
no engine: each reader applies it at the time that it draws the messages (`shownDiags`). -/
def resultLead? (s : State) (d : EditorDoc) : Option String :=
  let last := "from the last check"
  match (s.verdictOf d).engine with
  | some (.ready, g) => if g == d.editGen then none else some last
  | some (.unconfirmed why, _) => some why
  | some (.noProject why, g) | some (.uncovered why, g) =>
    some (if g == d.editGen then why else last)
  | some (.busy, _) | some (.awaitingLake, _) => some "not confirmed yet"
  | _ => some last

/-- The messages `ds` of tab `d` as IDEiL shows them. A CAD result that is not confirmed now has the
words of `resultLead?` before it. Thus the label "exact, not proved" is never shown alone after an
import or the text changed. The words come first, so a text that is cut on the right keeps them.

Each reader that shows the text of a message takes it from here. These are the Problems list, the
message after the line, the message line, the infoview, F8 and a press on the gutter. When there is
nothing to add, the result is `ds` itself, so that a layout made for it still fits by pointer. -/
def shownDiags (s : State) (d : EditorDoc) (ds : Array Diag := d.diagnostics) : Array Diag :=
  if !ds.any isCadResult then ds else
  match s.resultLead? d with
  | none => ds
  | some lead => ds.map fun x =>
    if isCadResult x then { x with message := s!"{lead}: {x.message}" } else x

/-- When no tab of the focused group satisfies `p` and a tab of the other group does, focuses that
group with that tab active. The same file is never open in the two groups. -/
def toGroupWith (s : State) (p : EditorDoc → Bool) : State × Array Cmd :=
  if s.docs.any p then (s, #[]) else
  match s.other? with
  | none => (s, #[])
  | some g =>
    match g.docs.findIdx? p with
    | none => (s, #[])
    | some i =>
      let (s, c) := s.focusGroup (1 - s.activeGroup)
      ({ s with active := i }, c)

/-- The other group becomes the only one (the focused group's last tab closed). -/
def dropFocusedGroup (s : State) : State :=
  match s.other? with
  | none => s
  | some g => { s with docs := g.docs, active := min g.active (g.docs.size - 1), other? := none,
                       activeGroup := 0, splitDropHover := false }

/-- How the inactive group is drawn: through the real draw functions on the swapped state. Nothing
looks focused (no current-line background, no popups, no drag). -/
def inactiveLook (s : State) : State :=
  let s := s.swapped
  { s with theme := { s.theme with currentLineBg := .default }, focus := .sidebar, hover? := none,
           completion? := none, drag := none, drawingOther := true }

/-- True if the document is a blank untitled tab (the placeholder of a new split group). A file
opened there replaces it. -/
def _root_.Ideil.UI.EditorDoc.isBlank (d : EditorDoc) : Bool :=
  d.untitled && !d.doc.dirty && d.buf.lineCount == 1 && d.buf.getLine 0 == ""

/-- True if any open document has unsaved changes. -/
def anyDirty (s : State) : Bool := s.allDocs.any (·.doc.dirty)

/-- The tab's language from its path (`Lang.ofPath`). -/
def _root_.Ideil.UI.EditorDoc.withLang (d : EditorDoc) : EditorDoc :=
  { d with lang := Ideil.Lang.Lang.ofPath d.doc.path }

/-- Short name of a document for tabs and the title: the file name. -/
def _root_.Ideil.UI.EditorDoc.tabName (d : EditorDoc) : String :=
  (System.FilePath.mk d.doc.displayName).fileName.getD d.doc.displayName

/-- The terminal's title: `IDEiL - name*` (the macOS app's window title is `IdeilGui.guiTitle`,
`name • — IDEiL`). -/
def title (s : State) : String :=
  let star := if s.doc.dirty then "*" else ""
  "IDEiL - " ++ s.cur.tabName ++ star

end State

end Ideil.UI
