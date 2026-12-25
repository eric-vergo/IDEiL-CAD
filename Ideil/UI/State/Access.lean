/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.State.Cmd
import Ideil.UI.State.Record
import Ideil.UI.FileTree
import Ideil.UI.Panel
import Ideil.UI.Search

/-!
# State accessors

The `State` accessors that the rest of the UI is written against:

* the active document (`cur`, `buf`, `doc`, scroll, anchor, diagnostics, goals text, read-only) and
  its setters;
* `ofDoc`;
* the dialog overlay (`openDialog`, `dialog?`);
* the status-line message (`withMessage`, `say`, `addMessage`, `clearMessage`);
* the selection, the gutter widths and the infoview preference.

The active document is `docs[active]`. Each accessor here reads it, and each setter replaces it
through `modifyDoc`. Thus a reducer written against `s.buf`, `s.doc`, `s.scrollLine` never indexes
`docs` itself.

## References

* `docs/design/math-renderer.md`: why the math preview is on by default.
-/

namespace Ideil.UI

open Ideil.Core

namespace State

/-- The math preview's default when the UI config does not say: on (`IDEIL_MATH_PREVIEW=off`
turns it off for a run). -/
def mathPreviewDefault : Bool := true

/-- Shows a dialog (`Overlay.prompt`). -/
def openDialog (s : State) (d : Dialog) : State :=
  let s := { s with overlay := some (.prompt d) }
  match s.panel.search.request? with
  | none => s
  | some req =>
    if d.buttons.any (·.2 == .replaceAll req.token) then s else
    let search := { s.panel.search with request? := none, phase := .idle }
    { s with panel := { s.panel with search } }

/-- The open dialog, if any. -/
def dialog? (s : State) : Option Dialog :=
  match s.overlay with | some (.prompt d) => some d | _ => none

/-! ### Documents -/

/-- The active document (the default `EditorDoc` if `active` is out of range). -/
def cur (s : State) : EditorDoc := s.docs.getD s.active default
/-- A new number for a tab's background job (`State.jobSeq`, never given twice in a run), and the
state that has given it. -/
def nextJob (s : State) : State × Nat := ({ s with jobSeq := s.jobSeq + 1 }, s.jobSeq + 1)
/-- `s` with `f` applied to the active document. -/
def modifyDoc (s : State) (f : EditorDoc → EditorDoc) : State :=
  { s with docs := s.docs.modify s.active f }
/-- The active document's buffer. -/
def buf (s : State) : Buffer := s.cur.buf
/-- The active document's undo history. -/
def undo (s : State) : Undo := s.cur.undo
/-- The active document's file. -/
def doc (s : State) : Document := s.cur.doc
/-- The active document's first shown line. -/
def scrollLine (s : State) : Nat := s.cur.scrollLine
/-- The active document's first shown codepoint column. -/
def scrollCol (s : State) : Nat := s.cur.scrollCol
/-- The active document's selection anchor. -/
def anchor (s : State) : Option Pos := s.cur.anchor
/-- The active document's diagnostics. -/
def diagnostics (s : State) : Array Diag := s.cur.diagnostics
/-- The active document's goals pane lines. -/
def goalsText (s : State) : Array String := s.cur.goalsText
/-- True if the next save of the active document overwrites a file changed on disk. -/
def overwriteArmed (s : State) : Bool := s.cur.overwriteArmed
/-- True if the active document is read-only. -/
def readOnly (s : State) : Bool := s.cur.readOnly
/-- `s` with the active document's buffer `b`. -/
def setBuf (s : State) (b : Buffer) : State := s.modifyDoc fun d => { d with buf := b }
/-- `s` with the active document's file `doc`. -/
def setDoc (s : State) (doc : Document) : State := s.modifyDoc fun d => { d with doc }
/-- The active document's scroll position below its first shown line, in hundredths of a point
(`EditorDoc.scrollSub`). -/
def scrollSub (s : State) : Nat := s.cur.scrollSub
/-- `s` with the active document scrolled to `line` and `col`. A new line starts at its top. The
part below the line (`scrollSub`) is kept only when the line stays. -/
def setScroll (s : State) (line col : Nat) : State :=
  s.modifyDoc fun d =>
    { d with scrollLine := line, scrollCol := col,
             scrollRow := if line == d.scrollLine then d.scrollRow else 0,
             scrollSub := if line == d.scrollLine then d.scrollSub else 0 }
/-- `s` with the active document scrolled to `line`. The column is kept, and the part below the line
is as in `setScroll`. -/
def setScrollLine (s : State) (line : Nat) : State :=
  s.modifyDoc fun d =>
    { d with scrollLine := line,
             scrollRow := if line == d.scrollLine then d.scrollRow else 0,
             scrollSub := if line == d.scrollLine then d.scrollSub else 0 }
/-- `s` with the active document scrolled to `line` and `sub` hundredths of a point below it. -/
def setScrollPos (s : State) (line sub : Nat) : State :=
  s.modifyDoc fun d =>
    { d with scrollLine := line, scrollRow := if line == d.scrollLine then d.scrollRow else 0,
             scrollSub := sub }
/-- `s` with the active document at row `r` of the document (`EditorDoc.topRow`), `sub` hundredths
of a point below its top. In a tab that hides nothing, this is `setScrollPos`. -/
def setTopRow (s : State) (r sub : Nat) : State := s.modifyDoc (·.atTopRow r sub)
/-- `s` with what the active document hides changed by `f`. -/
def modifyFold (s : State) (f : Folding → Folding) : State :=
  s.modifyDoc fun d => { d with fold := f d.fold }
/-- `s` with the active document's selection anchor `a`. -/
def setAnchor (s : State) (a : Option Pos) : State := s.modifyDoc fun d => { d with anchor := a }
/-- `s` with the active document's diagnostics `ds`. -/
def setDiagnostics (s : State) (ds : Array Diag) : State :=
  s.modifyDoc fun d => { d with diagnostics := ds }
/-- `s` with the active document's goals pane lines `g`. -/
def setGoalsText (s : State) (g : Array String) : State :=
  s.modifyDoc fun d => { d with goalsText := g }
/-- `s` with the overwrite of the active document armed or disarmed. A disarm also forgets what the
conflict found (`EditorDoc.conflictFound`). -/
def setOverwriteArmed (s : State) (b : Bool) : State :=
  s.modifyDoc fun d =>
    { d with overwriteArmed := b, conflictFound := if b then d.conflictFound else none }

/-- A state that shows one document (tests and the shells). -/
def ofDoc (d : EditorDoc) (cols : Nat := 80) (rows : Nat := 24) : State :=
  { docs := #[d], cols, rows }

/-! ### The status-line message -/

/-- `s` with the status-line message `m`. -/
def withMessage (s : State) (m : String) : State := { s with message := m }

/-- A reducer step that only sets the message (no commands). -/
def say (s : State) (m : String) : State × Array Cmd := (s.withMessage m, #[])

/-- `s`, made from `before` by a command of a CAD view: a message that the command wrote is noted as
such (`State.cadNotice`). -/
def noticed (s before : State) : State :=
  if s.message == before.message then s else { s with cadNotice := s.message }

/-- How many short forms `State.messageShorts` keeps (the current toast and the stacked ones). -/
def shortsMax : Nat := 4

/-- `s` with the message `m` and its short form `short`. The message line and a toast show the short
form when `m` does not fit fully in their rows (`shortOf?`). A message whose meaning depends on a
qualification supplies a short form that gives the qualification first. Thus a cut of the short form
never leaves the positive half alone. An empty `short` sets only the message. -/
def withMessageShort (s : State) (m short : String) : State :=
  if short.isEmpty || m.isEmpty then s.withMessage m else
  let ks := s.messageShorts.filter (·.1 != m) |>.push (m, short)
  { s with message := m, messageShorts := ks.extract (ks.size - min ks.size shortsMax) ks.size }

/-- The short form supplied with the message `m` (`withMessageShort`), if any. The text is
compared only with entries of its byte length, and at most `shortsMax` of them. -/
def shortOf? (s : State) (m : String) : Option String :=
  (s.messageShorts.findRev? fun (f, _) => f.utf8ByteSize == m.utf8ByteSize && f == m).map (·.2)

/-- How many messages `State.recentMessages` keeps. -/
def recentMax : Nat := 6

/-- `s` with its message added to `recentMessages`, when the message is not empty and not the newest
of them. `update` calls this function after each event. Notifications: Show Recent Messages shows
these messages after the message line was cleared or replaced. This includes a message that was
replaced immediately. -/
def noteRecentMessage (s : State) : State :=
  let m := s.message
  if m.isEmpty then s else
  match s.recentMessages.back? with
  | some l => if l.utf8ByteSize == m.utf8ByteSize && l == m then s else add s m
  | none => add s m
where
  /-- `s` with `m` the newest of at most `recentMax` recent messages. -/
  add (s : State) (m : String) : State :=
    let rs := s.recentMessages.push m
    let ts := s.recentTimes.push s.nowMs
    { s with recentMessages := rs.extract (rs.size - min rs.size recentMax) rs.size
             recentTimes := ts.extract (ts.size - min ts.size recentMax) ts.size }

/-- With no settings folder (`settingsNote` tells why), the note that `what` is kept only until
IDEiL quits. It is given one time in each run for each `what`: the result is the note and `s`,
marked as having given it. The value is `none` with a settings folder, or when the note was given
before. -/
def noSettingsNote (s : State) (what : String) : Option (String × State) :=
  if s.settingsNote.isEmpty || s.settingsSaid.contains what then none
  else some (s!"{what} kept only until IDEiL quits: no settings folder ({s.settingsNote})",
    { s with settingsSaid := s.settingsSaid.push what })

/-- `s` with the status-line message cleared. -/
def clearMessage (s : State) : State := { s with message := "" }

/-- Adds `m` at the end of the message line (`; ` between them, and an empty `m` changes nothing).
-/
def addMessage (s : State) (m : String) : State :=
  if m.isEmpty then s else s.withMessage (if s.message.isEmpty then m else s!"{s.message}; {m}")

/-- The selection as an ordered half-open range, when it is not empty. It has each closed row of
the CAD layout whole or not at all (`Folding.wholeRows`). -/
def selection? (s : State) : Option (Pos × Pos) :=
  match s.anchor with
  | some a =>
    let (a, c) := s.cur.fold.wholeRows s.buf.lines a s.buf.cur
    let (x, y) := s.buf.ordered a c
    if x == y then none else some (x, y)
  | none => none

/-- `s` with the anchor and the caret at the ends of the selection (`selection?`). A caret in a
closed row stands for it, so the row does not open. -/
def wholeSelection (s : State) : State :=
  match s.anchor with
  | none => s
  | some a =>
    let (a', c) := s.cur.fold.wholeRows s.buf.lines a s.buf.cur
    let hidden := s.cur.fold.map.hides c.line
    if a' == a && c == s.buf.cur && (!hidden || s.cur.fold.parked? == some c) then s else
    s.modifyDoc fun d =>
      let fold := if hidden then { d.fold with parked? := some c } else d.fold
      { d with anchor := some a', buf := { d.buf with cursor := c }, fold }

/-- Width of the line-number gutter (number + space) under 1000 lines
(`Layout.gutterWidthFor`). -/
def gutterWidth : Nat := Layout.gutterWidth
/-- Gutter plus the 1-column diagnostic marker. -/
def textLeft : Nat := Layout.gutterCols

/-- The number of open documents in the focused group. The cell tab bar shows from 2. -/
def docCount (s : State) : Nat := s.docs.size

/-- True if the goals pane / infoview is requested (a projection of `prefs.infoview`). -/
def showGoals (s : State) : Bool := s.prefs.infoview
/-- `s` with the infoview requested or not. -/
def setShowGoals (s : State) (b : Bool) : State :=
  { s with prefs := { s.prefs with infoview := b } }

end State

end Ideil.UI
