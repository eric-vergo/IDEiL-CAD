/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.State
import Ideil.Term.Input
import Ideil.Edit.Indent
import Ideil.Edit.LineOps
import Ideil.UI.FileTree
import Ideil.UI.Panel
import Ideil.UI.Search

/-!
# Reducer building blocks

The pure pieces to which `Ideil.UI.Update` dispatches:

* edits and movements;
* tabs, the focus and the scroll of panes;
* prompts;
* the text-editing keys (`normalKey`);
* the mouse and the selection keys (`modKey`).

The key dispatch (`KeyMap` → `Command.run` → these pieces) is in `Update.lean`. The pieces are
separate, so that the command handlers (`Ideil/UI/RunCore.lean` and the other `Run*.lean`) can use
them.

## References

* `docs/design/math-renderer.md`: a backslash typed inside a formula is TeX.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

/-- A key name as the shell shows it. `Ctrl-` is `Cmd-` in the macOS GUI, which reads Cmd as Ctrl.
These keys are not keys that macOS keeps (see `KeyMap.macLabel`). -/
def State.shellKey (s : State) (l : String) : String := KeyMap.shellLiteral s.isGui l

/-- The key of command `c` in this shell, from the key map (`KeyMap.keyName`). A message names this
key, so the message follows the key map of the shell (with the macOS app's own keys). -/
def State.keyOf (s : State) (c : Command) : String := KeyMap.keyName s.isGui c

/-- The name that the quit question gives the input of the Scratchpad (`State.scratchUnkept`). -/
def State.scratchInputName : String := "the Scratchpad's input"

/-- True if a quit will lose the input of the Scratchpad unless a dialog names it. This is true when
these conditions are true:

* no recovery copy can keep the input now: copies are off or there is no recovery folder (not
  `recoveryOn`), or IDEiL cannot write copies now (not `backupsOn`);
* the input is not empty, and is not the code of a page (no copy keeps that code, and it is not the
  user's text). -/
def State.scratchUnkept (s : State) : Bool :=
  (!s.recoveryOn || !s.backupsOn) && !s.scratch.fromPage && !s.scratch.input.isEmpty

/-- Why no recovery copy keeps the Scratchpad's input now (`scratchUnkept`), as a dialog says it. -/
def State.scratchUnkeptWhy (s : State) : String :=
  if s.recoveryOn then "recovery copies cannot be written now" else "recovery copies are off"

/-- The key of tab `d` in the record of a quit (`QuitRule.Item.tab`): the normalized absolute path
of its file, or the name of an untitled tab. The shell names the tab's copy by the same key
(`copyPlan`). -/
def State.quitKey (s : State) (d : EditorDoc) : String :=
  if d.isUntitled then d.doc.path.toString
  else (Path.normPath (Path.absOf d.doc.path s.tree.cwd)).toString

/-- The label `label` of the tab whose key is `key`, kept apart from the Scratchpad's input: a
label that reads as the input's name (`scratchInputName`, a file named `the Scratchpad's input`)
is the tab's key instead (its path), in its visible form and shortened in the middle to
`QuitRule.labelMax` columns. -/
def State.apartFromInput (key label : String) : String :=
  if label == State.scratchInputName then
    QuitRule.shortenMiddle QuitRule.labelMax (Ideil.Core.Invisible.visibleName key)
  else label

/-- The modified tabs of the two editor groups, each by its key (`quitKey`) with the name a quit
dialog and the message line give it (`QuitRule.labels`: its file's name, or the shortest end of its
path that tells it apart from another modified tab of the same name; a long one shortened in the
middle with `…`; never the input's name, `apartFromInput`). -/
def State.unsavedLabels (s : State) : Array (String × String) :=
  let keys := (s.allDocs.filter (·.doc.dirty)).map s.quitKey
  keys.zip ((keys.zip (QuitRule.labels keys)).map fun (k, l) => State.apartFromInput k l)

/-- The name of tab `d` in a quit dialog and on the message line, from `labels`
(`unsavedLabels`); its tab's name in its visible form (`Invisible.visibleName`) when `labels` does
not have it, never the input's name (`apartFromInput`). -/
def State.labelIn (s : State) (labels : Array (String × String)) (d : EditorDoc) : String :=
  ((labels.find? (·.1 == s.quitKey d)).map (·.2)).getD (State.apartFromInput (s.quitKey d)
    (QuitRule.shortenMiddle QuitRule.labelMax (Ideil.Core.Invisible.visibleName d.tabName)))

/-- What the quit question lists, in the order it lists them, each with its name: the input of the
Scratchpad first when a quit will lose it (`scratchUnkept`), then each unsaved tab of the two editor
groups, named by `unsavedLabels`. Nothing with `unsaved := false`. The names (`quitNames`) and the
record (`quitNamedNow`) are both taken from this one list, so the record names exactly what the
dialog lists. -/
def State.quitItems (s : State) (unsaved : Bool := true) : Array (QuitRule.Item × String) :=
  if !unsaved then #[] else
  let labels := s.unsavedLabels
  (if s.scratchUnkept then #[(.input, State.scratchInputName)] else #[]) ++
    (s.allDocs.filter fun d => d.doc.dirty && !d.readOnly).map fun d =>
      (.tab (s.quitKey d), s.labelIn labels d)

/-- What the quit question names (`quitItems`), in its order: the input of the Scratchpad first
when a quit will lose it, then the unsaved tabs. -/
def State.quitNames (s : State) (unsaved : Bool := true) : Array String :=
  (s.quitItems unsaved).map (·.2)

/-- The record of what the quit question lists (`quitItems`), taken when it opens: the unsaved tabs
by their paths, and the Scratchpad's input when a quit will lose it. The empty record with
`unsaved := false`. -/
def State.quitNamedNow (s : State) (unsaved : Bool := true) : QuitRule.Named :=
  QuitRule.Named.ofItems ((s.quitItems unsaved).map (·.1))

/-- The names `names` in one line, for a message line: all of them when there are at most two
(`a.lean, b.lean`), else their number (`5 items, listed in the dialog`). A message line never shows
a count beside some names, so it hides no name; the dialog lists each one. -/
def State.namesInLine (names : Array String) : String :=
  if names.size ≤ 2 then ", ".intercalate names.toList
  else s!"{names.size} items, listed in the dialog"

/-- The body lines of a dialog that names `items`: one line `lead item.` for one item, else the
line `lead these n items:` and then one line for each item, indented by two blanks, in the order
given. Every item has its own line; the dialog scrolls when they do not fit
(`State.fitListHint`). -/
def State.listLines (lead : String) (items : Array String) : Array String :=
  match items with
  | #[one] => #[s!"{lead} {one}."]
  | _ => #[s!"{lead} these {items.size} items:"] ++ items.map ("  " ++ ·)

/-- The dialog `d` with its list's lead line marked (`Dialog.listLead`): the line at `i` of the
body when the body lists more than one item (`n`), followed by the `n` rows of the list
(`Dialog.listSize`), so that the dialog says when its list scrolls (`State.fitListHint`) and never
draws two items alike (`Dialog.fitList`). -/
def Dialog.withListLead (d : Dialog) (i n : Nat) : Dialog :=
  if n < 2 then d else { d with listLead := (d.body[i]?.map fun t => (i, t)), listSize := n }

/-- The keys of a quit dialog on the message line, after its names. The dialog takes no quit key:
Ctrl-S (Cmd-S) saves all, Tab and then Enter runs the next button, Esc cancels. -/
def State.quitKeysText (s : State) : String :=
  s!"{s.keyOf .save} saves all, Tab and Enter discard, Esc cancels"

/-- The quit dialog when the only unsaved text is the Scratchpad's input, which no recovery copy
keeps (`why`) and Save All cannot save: `[Quit] [Cancel]`, with Cancel selected. Tab and then
Enter quits and loses the input; no quit key answers it. `extra` comes before the two lines (the
terminal's command). -/
def State.inputOnlyDialog (why : String) (extra : Array String := #[]) : Dialog :=
  { title := "Quit",
    body := extra ++ #[s!"The Scratchpad's input has no recovery copy ({why}).",
              "It cannot be saved to a file. Quitting loses it."],
    buttons := #[("Quit", .discard), ("Cancel", .cancel)], sel := 1 }

/-- The message line of `inputOnlyDialog`. -/
def State.inputOnlyPrompt (_s : State) : String :=
  "The Scratchpad's input has no recovery copy and cannot be saved. Tab and Enter quit and \
    lose it, Esc cancels"

/-- Whether the items the quit question lists (`quitItems`) are the Scratchpad's input alone: then
Save All cannot save anything, and the question is `inputOnlyDialog`. Decided by the items, never by
their names (a file can be named as the input). -/
def State.quitInputOnly (s : State) (unsaved : Bool := true) : Bool :=
  let items := s.quitItems unsaved
  !items.isEmpty && items.all (·.1 == .input)

/-- The quit confirmation on the message line. It names the unsaved items (`quitNames`, in one
line: `namesInLine`), with the input of the Scratchpad first when a quit will lose it. It offers
Save All (`Ctrl-S` when the confirmation is shown). When the input is the only unsaved text
(`quitInputOnly`), it says that the input cannot be saved (`inputOnlyPrompt`). With
`unsaved := false`, the unsaved buffers are kept for the next start, and the confirmation names only
the command of the terminal. No quit key answers it (`quitKeysText`). -/
def State.quitPromptFor (s : State) (unsaved : Bool := true) : String :=
  let names := s.quitNames unsaved
  -- a command running in the terminal panel is named too (quitting ends it)
  let term := if s.term.busy && s.term.alive then "A command is running in the terminal. " else ""
  if names.isEmpty then s!"{term}Tab and Enter quit and end it, Esc cancels" else
  if s.quitInputOnly unsaved then s!"{term}{s.inputOnlyPrompt}" else
  s!"{term}Unsaved changes in {State.namesInLine names}. {s.quitKeysText}"

-- the confirmations as dialogs (`Ideil/UI/Dialog.lean`, `Ideil/UI/RunDialog.lean`)

/-- The quit dialog shown with `Mode.confirmQuit`: `[Save All] [Discard] [Cancel]`, or
`[Quit] [Cancel]` when only the command of the terminal is in the way, or when the only unsaved
text is the Scratchpad's input (`quitInputOnly`, `inputOnlyDialog`: Save All cannot save it).
The body lists every
unsaved item on a line of its own (`listLines`, the input first). Ctrl-S saves all and then quits
when each save succeeded; no quit key answers the dialog (Enter on the selected button, Tab to move,
Esc to cancel). With `unsaved := false`, the dialog is as for `quitPromptFor`. -/
def State.quitDialog (s : State) (unsaved : Bool := true) : Dialog :=
  let names := s.quitNames unsaved
  let term := if s.term.busy && s.term.alive then
    #["A command is running in the terminal; quitting ends it."] else #[]
  if names.isEmpty then
    { title := "Quit", body := term, buttons := #[("Quit", .discard), ("Cancel", .cancel)],
      sel := 1 }
  else if s.quitInputOnly unsaved then State.inputOnlyDialog s.scratchUnkeptWhy term
  else
    ({ title := "Quit", body := term ++ State.listLines "Unsaved changes in" names,
       buttons := #[("Save All", .saveAll), ("Discard", .discard), ("Cancel", .cancel)],
       keys := #[(.ctrl 's', 0)] } : Dialog).withListLead term.size names.size

/-- The close dialog of a dirty tab (`Mode.confirmClose i`): `[Save] [Discard] [Cancel]`. Ctrl-W
does not answer it, so a double press or a key that repeats loses nothing. -/
def State.closeDialogFor (name : String) : Dialog :=
  { title := "Close Tab", body := #[s!"Unsaved changes in {name}."],
    buttons := #[("Save", .save), ("Discard", .discard), ("Cancel", .cancel)] }

/-- The dialog of a save that found the file changed on disk: `[Overwrite] [Revert] [Cancel]`, with
Cancel selected. Ctrl-S does not answer it: a double press must not write over the file. -/
def State.overwriteDialog (name : String) : Dialog :=
  { title := "File Changed on Disk",
    body := #[s!"{name} changed on disk since it was opened.",
      "Revert drops local edits and reloads the file."],
    buttons := #[("Overwrite", .overwrite), ("Revert", .revert), ("Cancel", .cancel)],
    sel := 2 }

namespace State

/-- The message for an edit on a read-only tab. -/
def readOnlyMessage : String := "Read-only file: edits are disabled"

/-- Compare the lines and document flags of a buffer without an exact saved image. A diff
can detect a change early. The full comparison still checks the unchanged prefix and suffix.
Tabs with an acknowledged image use `Document.SavedTab.step` instead. -/
def dirtyAfter (d : EditorDoc) (b : Buffer) (diff? : Option LineDiff := none)
    (crlf : Bool := d.doc.crlf) (finalNewline : Bool := d.doc.finalNewline) :
    Bool × Option (Array String) :=
  let saved := if d.doc.dirty then d.savedLines else some d.buf.lines
  let differs := match saved, diff? with
    | some sv, some df =>
      sv.size != b.lines.size ||
        (List.range (b.lines.size - min b.lines.size (df.pre + df.suf))).any (fun i =>
          sv[df.pre + i]! != b.lines[df.pre + i]!) ||
        !sameLines sv b.lines
    | some sv, none => !sameLines sv b.lines
    | none, _ => true
  ({ d.doc with crlf, finalNewline }.unsaved differs, saved)

/-- Install the result of a checked change, advance its generation and update the saved
comparison. The caller supplies the actual line difference and pairs the history separately. -/
def changedLayout (d : EditorDoc) (b : Buffer) (x : Document.Layout)
    (diff : LineDiff) (physical : Bool) : EditorDoc :=
  let t := d.withText b
  match d.savedTab with
  | some file =>
    -- The reducer computes this diff from both arrays. One changed row uses the cached count.
    let next := if !physical && d.buf.lines.size == b.lines.size &&
        diff.pre + diff.suf + 1 == b.lines.size then
      file.step (.line diff.pre b.lines[diff.pre]!)
    else file.step (.replace b x.finalNewline x.crlf x.separators)
    t.installTab next
  | none =>
    let (dirty, savedLines) := dirtyAfter d b diff x.crlf x.finalNewline
    -- the saved lines and one sequence do not describe mixed boundaries: a change of them is a
    -- change to save, and only a save or a read ends it
    let old := d.layout
    let mixed := physical &&
      old.separators.values.any (· != (if old.crlf then .crlf else .lf))
    let (dirty, savedLines) := if mixed then (true, none) else (dirty, savedLines)
    { t with
      doc := { d.doc with crlf := x.crlf, finalNewline := x.finalNewline, dirty }
      savedLines, looseEnds := some x.endings }

/-- Record one paired edit, including updates that only change physical boundaries. -/
def recordLayout (d : EditorDoc) (b : Buffer) (x : Document.Layout) (back : List EndChange)
    (kind : EditKind) (now : Nat) (diff : LineDiff) : EditorDoc :=
  let kind := if back.isEmpty then kind else .other
  let u := d.undo.recordGrouped d.buf diff b.cur kind now
  let t := changedLayout d b x diff (!back.isEmpty)
  { t with undo := u.pair back, declFresh := d.declFresh.map (min diff.pre) }

/-- Change just the physical boundaries or preference as one undo step. -/
def changeEnds (d : EditorDoc) (c : EndChange) : EditorDoc := Id.run do
  let old := d.layout
  let some (x, back) := old.editEnds d.buf.lines [c] | return d
  if old.crlf == x.crlf && old.agrees x then return d
  return recordLayout d d.buf x back .other 0 ⟨d.buf.lines.size, 0⟩

/-- Set the hidden final newline and preserve its physical tag on a no-op. -/
def withFinalNewline (d : EditorDoc) (nl : Bool) : EditorDoc :=
  match d.layout.setFinal nl with
  | some c => changeEnds d c
  | none => d

/-- Replace the complete physical layout, including the EOF view. -/
def replaceEnds (d : EditorDoc) (x : Document.Layout) : EndChange :=
  ⟨0, d.layout.separators.size, x.separators, x.finalNewline, x.crlf⟩

/-- Physical cuts for an edit, using the caret for a split or join without explicit cuts. -/
def editCuts (s : State) (b : Buffer) (changes : Option (List EndChange)) : List EndChange :=
  let old := s.cur.layout
  let o := s.buf.cur
  match changes with
  | some cs => cs
  | none =>
    let n := s.buf.lineCount
    let m := b.lineCount
    let start := min o.line b.cur.line
    if n == m then [] else
      [⟨start, n - m, .uniform (if old.crlf then .crlf else .lf) (m - n),
        old.finalNewline, old.crlf⟩]

/-- Apply a text command and its boundary edits in the same order. Without explicit cuts,
a line-count change is a join or split at the caret. The error says why the text did not change: a
caller that reports what it did must not report it then.

The edit is made wherever the caret is. A caret that stands for a row stays at that row, and the
keyboard stays with its header. A command that works at the caret goes through `atCaret` first, so
that it changes nothing from a header. -/
def tryEdit (s : State) (f : Buffer → Buffer) (kind : EditKind := .other)
    (changes : Option (List EndChange) := none) : Except String (State × Array Cmd) := Id.run do
  if s.readOnly then return .error readOnlyMessage
  let before := s
  let stands := s.atHeader && s.cur.fold.parked? == some s.buf.cur
  let after (s : State) : State :=
    if stands then s.keepHeader before else
    -- (a closed row that the caret comes into opens when the change is shown, a fold at once)
    let s := s.modifyFold ({ · with parked? := none })
    if s.cur.fold.rowsOn then s else s.stand
  let b := f s.buf
  let old := s.cur.layout
  let o := s.buf.cur
  let cuts := s.editCuts b changes
  let some (x, back) := old.editEnds b.lines cuts |
    return .error "Edit rejected: invalid line boundaries"
  let physical := !cuts.isEmpty && (x.crlf != old.crlf || x.finalNewline != old.finalNewline ||
    x.separators.values != old.separators.values)
  let diff := LineDiff.of s.buf.lines b.lines
  if !physical && diff.pre == s.buf.lines.size && diff.pre == b.lines.size then
    -- nothing changed, so no row opens
    let s := s.modifyDoc fun d => { d with buf := b, anchor := none }
    return .ok (if stands then s.keepHeader before else if s.caretHidden && s.cur.fold.rowsOn then
      s.modifyFold ({ · with parked? := some s.buf.cur }) else s.stand, #[])
  let delta : Int := Int.ofNat b.lineCount - Int.ofNat s.buf.lineCount
  let lenDelta : Int :=
    Int.ofNat (b.getLine o.line).length - Int.ofNat (s.buf.getLine o.line).length
  let diagnostics := shiftDiags s.diagnostics o b.cur delta lenDelta
  return .ok (after <| s.modifyDoc fun d =>
    let hlDiff := if sameLines d.hl.snap d.buf.lines then some diff
      else none
    let t := recordLayout d b x (if physical then back else []) kind s.nowMs diff
    { t with
      diagnostics, anchor := none
      hl := d.hl.invalidateFrom b.lines hlDiff },
   #[.docChanged])

/-- `tryEdit`, with the reason in the message line when the text did not change. -/
def edit (s : State) (f : Buffer → Buffer) (kind : EditKind := .other)
    (changes : Option (List EndChange) := none) : State × Array Cmd :=
  match s.tryEdit f kind changes with
  | .ok r => r
  | .error why => s.say why

/-- The boundaries of the text `t` that is put into the active tab (a paste, a completion, a code
action): one for each line break of `t` (`\n`, `\r\n` or `\r`), each the preferred separator of the
tab. A terminal sends the line breaks of a paste as `\r`, which Lean does not read as a line end. -/
def insertedEnds (s : State) (t : String) : Separators :=
  .uniform (if s.cur.layout.crlf then .crlf else .lf) (LineScan.read t).ends.size

/-- Insert the boundaries `inserted` (a paste, the preferred separator for Enter) after deleting the
selection. Coordinates refer to the input buffer even if adjacent lines are identical. From a header
it changes nothing (`atCaret`), and it does not replace selected rows. -/
def editText (s : State) (f : Buffer → Buffer) (kind : EditKind := .other)
    (inserted : Separators := .uniform .lf 0) : State × Array Cmd := s.atCaret fun s =>
  let (a, c) := s.selection?.getD (s.buf.cur, s.buf.cur)
  let x := s.cur.layout
  let cuts := if a.line == c.line && inserted.size == 0 then [] else
    (x.selection a.line c.line inserted).toList
  match s.selection? with
  | some _ => s.edit (fun b => f (b.deleteRange a c)) .other (some cuts)
  | none => s.edit f kind (some cuts)

/-- Apply non-overlapping editor replacements from bottom to top. Each physical cut uses
the same input range as its text operation, and the preferred separator of the tab for each line
break of the replacement (`insertedEnds`). The error says why the text did not change
(`tryEdit`). -/
def tryRanges (s : State) (edits : Array UITextEdit) (cursor : Option Pos) :
    Except String (State × Array Cmd) :=
  let sorted := edits.qsort fun x y => decide (y.start < x.start)
  let x := s.cur.layout
  let cuts := sorted.toList.filterMap fun e =>
    let ends := s.insertedEnds e.newText
    if e.start.line == e.stop.line && ends.size == 0 then none
    else x.selection e.start.line e.stop.line ends
  s.tryEdit (fun b =>
    let b := sorted.foldl (fun b e =>
      (b.deleteRange e.start e.stop).insertText (Document.toLf e.newText)) b
    b.setCursor (b.clamp (cursor.getD b.cur))) .other (some cuts)

/-- `tryRanges`, with the reason in the message line when the text did not change. -/
def editRanges (s : State) (edits : Array UITextEdit) (cursor : Option Pos) : State × Array Cmd :=
  match s.tryRanges edits cursor with
  | .ok r => r
  | .error why => s.say why

/-- `editRanges` for an edit that another part of the app writes, such as a form: one undo step. The
rows of the tab stay as they are, and a new row is closed. The caret goes to `cursor`, or stays at
its place in the text. In a closed row it stands for the row, which does not open. The error says
why the text did not change (`tryEdit`). -/
def tryWrite (s : State) (edits : Array UITextEdit) (cursor : Option Pos := none) :
    Except String (State × Array Cmd) := do
  let old := s.cur.fold
  let shown := (old.rows.filter (·.isOpen)).map (·.key)
  let cur := cursor.getD <| edits.foldl (init := s.buf.cur) fun p e =>
    if e.stop ≤ s.buf.cur then
      let ls := (Document.toLf e.newText).splitOn "\n"
      let n := e.start.line + (ls.length - 1)
      let line := p.line + n - e.stop.line
      if e.stop.line != s.buf.cur.line then ⟨line, p.col⟩ else
      let last := (ls.getLastD "").length + (if ls.length == 1 then e.start.col else 0)
      ⟨line, p.col + last - e.stop.col⟩
    else p
  let (s, cs) ← s.tryRanges edits (some cur)
  if !s.asRows then return (s, cs)
  let s := s.modifyFold fun f =>
    let rows := f.rows.map fun r =>
      if r.isOpen && !shown.contains r.key then { r with isOpen := false } else r
    ({ f with rows } : Folding).remap
  match s.selectedRow? with
  | some i => return (if s.caretHidden || s.atHeader then s.selectRow i else s, cs)
  | none => return (s, cs)

/-- `tryWrite`, with the reason in the message line when the text did not change. -/
def writeRanges (s : State) (edits : Array UITextEdit) (cursor : Option Pos := none) :
    State × Array Cmd :=
  match s.tryWrite edits cursor with
  | .ok r => r
  | .error why => s.say why

/-- Deletes the selection from `a` to `c`. When that leaves the caret in a closed row, the caret
stands for the row, which does not open. After selected rows (`picksRows`) the keyboard is with the
header of the next one. -/
def deleteSelected (s : State) (a c : Pos) : State × Array Cmd :=
  let rows := s.picksRows
  let (s, cs) := s.edit (·.deleteRange a c) .other
  if !s.asRows then (s, cs) else
  match s.selectedRow? with
  | some i => (if rows && !s.readOnly then s.selectRow i else s.stand, cs)
  | none => (s.stand, cs)

/-- Backspace or Delete, or a deletion `f` of another command. It deletes the selection when there
is one, also the rows selected from a header. Else it changes nothing from a header (`atCaret`). -/
def editDelete (s : State) (f : Buffer → Buffer) (kind : EditKind := .deleting) :
    State × Array Cmd :=
  match s.selection? with
  | some (a, c) => s.deleteSelected a c
  | none => s.atCaret (·.edit f kind)

/-- `s` after a movement from the header of a row in `before`: the keyboard is with the header of
the row where the caret came, or of the row beside when it came to another line of its own row. -/
private def landedHeader (s before : State) : State :=
  match s.selectedRow? with
  | none => s
  | some j =>
    let (p, q) := (before.buf.cur.line, s.buf.cur.line)
    let j := if before.selectedRow? != some j || before.picksRows || p == q then j
      else if p < q then min (j + 1) (s.cur.fold.rows.size - 1) else j - 1
    s.selectRow j

/-- A plain movement. It removes the selection and closes the undo group. From a header it goes to a
header. -/
def move (s : State) (f : Buffer → Buffer) : State × Array Cmd :=
  let s' := s.modifyDoc fun d =>
    { d with buf := f d.buf, anchor := none, undo := d.undo.breakGroup }
  let t := s'.landed s.buf.cur
  (if s.onHeader then t.landedHeader s else t, #[])

/-- Up (`down = false`) or down one line, as the state (with the goal) and the moved buffer.

With the math preview on, the caret keeps its shown column, so it does not jump across a rendered
formula. The column is the cells from the line start through the display map, and
`EditorDoc.goalDisp` carries it across consecutive moves. Otherwise, this is `Buffer.moveUp` or
`moveDown`, with their goal column in the buffer. -/
def vertMove (s : State) (down : Bool) : State × (Buffer → Buffer) :=
  let p := s.buf.cur
  -- the line on screen beside this one, when some are hidden
  let beside? := if s.folded then some (s.lineBeside p.line down) else none
  if !s.mathActive then
    (s, match beside? with
      | some t => if down then (·.moveDown (t - p.line)) else (·.moveUp (p.line - t))
      | none => if down then (·.moveDown) else (·.moveUp)) else
  let goal := match s.cur.goalDisp with
    | some (q, g) => if q == p then g else (s.lineMapAt p.line 0).toDisplay p.col
    | none => (s.lineMapAt p.line 0).toDisplay p.col
  let t := beside?.getD (if down then min (p.line + 1) (s.buf.lineCount - 1) else p.line - 1)
  let len := (s.buf.getLine t).length
  let m := s.lineMapAt t 0
  let c := min (m.toBuffer goal 0) len
  -- landing on a concealed formula reveals it, so
  -- the caret goes to the goal column of its source (where it will be drawn), not to the formula's
  -- edge; a line holding only a one-line display formula (empty on screen) likewise
  let landed := (s.cur.math.on t).find? fun sp => sp.start ≤ c && c ≤ sp.stop &&
    m.segs.any fun | .conceal sp' _ => sp' == sp | _ => false
  let c := match landed with
    | some sp => min ((s.lineMapAt t 0 (also := some sp)).toBuffer goal 0) len
    | none => c
  let q : Pos := ⟨t, c⟩
  (s.modifyDoc fun d => { d with goalDisp := some (q, goal) }, fun b => b.setCursor q)

/-- The lines that Page Up and Page Down move with the math preview on. This is as many lines as
fill `page` rows, with display blocks counted (at least one). Otherwise, the value is `page`. -/
def pageLines (s : State) (down : Bool) (page : Nat) : Nat := Id.run do
  if s.folded then return s.foldedPage down page
  if !s.mathActive then return page
  let mut rows := 0
  let mut n := 0
  let mut l := s.buf.cur.line
  while n < page do
    if (down && l + 1 ≥ s.buf.lineCount) || (!down && l == 0) then break
    let next := if down then l + 1 else l - 1
    let r := 1 + s.mathExtraRows (if down then l else next)
    if rows + r > page then break
    rows := rows + r
    n := n + 1
    l := next
  return max n 1

/-- `s`, whose selection was extended from `before`: when it began at a header, it is one of rows
(`State.picksRows`). -/
private def rowsFrom (s before : State) : State :=
  if !before.onHeader then s else
  s.modifyFold fun f => { f with rowAnchor? := s.anchor }

/-- A movement that extends the selection (`extend`), or removes it. From the header of an open row
nothing is selected, since the selection would begin in its code. -/
def moveSel (s : State) (extend : Bool) (f : Buffer → Buffer) : State × Array Cmd :=
  if !extend then s.move f else
  if s.atHeader && !s.caretHidden then
    s.say "Close the row (Left) to select it with others, or press Enter to select in its code" else
  let s' := s.modifyDoc fun d => { d with anchor := some (d.anchor.getD d.buf.cur), buf := f d.buf,
                                          undo := d.undo.breakGroup }
  ((s'.landed s.buf.cur (extend := true)).rowsFrom s, #[])

/-- Ctrl-C (`cut = false`) or Ctrl-X: puts the selection on the clipboard (the platform clipboard
and the internal one). -/
def copySel (s : State) (cut : Bool) : State × Array Cmd :=
  match s.selection? with
  | none => s.say (if cut && s.atHeader then s.headerText else "Nothing selected")
  | some (a, c) =>
    if cut && s.picksRows && !s.readOnly then s.say s.headerText else
    let t := s.buf.textRange a c
    let s := { s with clipboard := t }
    if cut && !s.readOnly then
      let (s', cs) := s.deleteSelected a c
      (s', #[Cmd.setClipboard t] ++ cs)
    else (s, #[.setClipboard t])

/-- Ctrl-A. It opens nothing: hidden text is a part of the selection. From a header it selects
nothing. -/
def selectAll (s : State) : State :=
  if s.onHeader then s.withMessage s.headerText else
  let s := s.modifyDoc fun d =>
    let (a, b) := d.buf.selectAll
    { d with anchor := some a, buf := b, undo := d.undo.breakGroup,
             fold := { d.fold with parked? := some b.cur, rowAnchor? := none } }
  s.wholeSelection

/-! ## Tabs -/

/-- Where the cursor is, for the back and forward history (`none` in an untitled tab). -/
def navHere? (s : State) : Option NavLoc :=
  if s.doc.path.toString.isEmpty then none else some ⟨s.doc.path, s.buf.cur⟩

/-- Keeps the current place in the back history (a file switch counts as a jump). -/
def recordNav (s : State) : State :=
  match s.navHere? with
  | some l => { s with nav := s.nav.push l }
  | none => s

/-- The notice of a tab whose file has a carriage return that no line feed follows
(`Decoded.leanDiffers`): what the editor shows, what Lean reads, and how to make the saved text
agree with Lean on a writable tab. -/
def loneCrMessage (name : String) (readOnly : Bool := false) : String :=
  s!"{name}: a carriage return without a line feed is shown as a line end, but Lean does not read \
    it as one. " ++
  (if readOnly then
    "This tab is read-only. Lean checks of the displayed text do not cover the saved file."
  else
    "Saving preserves these line ends. Use Change End of Line Sequence, then save, to make " ++
    "the displayed text agree with Lean.")

/-- The notice of a tab whose save wrote a text that Lean reads differently
(`Document.encodeDiffers`): a line of a CRLF document ends in a carriage return. -/
def crLineMessage (name : String) : String :=
  s!"{name}: a line ends in a carriage return, which Lean reads differently when the line ends \
    are CRLF. The tab keeps unsaved changes until that character is removed or the end-of-line \
    sequence is LF"

/-- The notice of tab `d` when Lean reads its file as a different text than the text of its buffer
(`Document.leanDiffers`): `crLineMessage` when a save of the buffer writes such a text, and
`loneCrMessage` if not (with the words for a read-only tab when `d` is one). The value is `none`
for each other tab. -/
def leanDiffersNotice (d : EditorDoc) : Option String :=
  if !d.doc.leanDiffers then none
  else if Document.encodeDiffers d.buf d.doc.finalNewline d.doc.crlf then
    some (crLineMessage d.tabName)
  else some (loneCrMessage d.tabName d.readOnly)

/-- The warning when Lean reads its file as a different text than the text of its
buffer (`Document.leanDiffers`), in a few words, for a place that stays on the screen (the pick of
Change End of Line Sequence). The value is `none` for each other tab. The message line has the
whole notice (`leanDiffersNotice`). -/
def leanDiffersReason (d : EditorDoc) : Option String :=
  if !d.doc.leanDiffers then none
  else if Document.encodeDiffers d.buf d.doc.finalNewline d.doc.crlf then
    some "modified: a line ends in a carriage return, which Lean reads differently with CRLF"
  else
    some "the file has a carriage return without a line feed, which Lean does not read \
      as a line end"

/-- Makes tab `i` active, and emits `docSwitched`. For the active tab, it does nothing. With
`record`, the place left goes to the back history (this is off for back and forward themselves). A
tab that was restored from its recovery copy says so while it has unsaved changes, and a tab whose
file Lean reads differently says so (`leanDiffersNotice`). -/
def switchTab (s : State) (i : Nat) (record : Bool := true) : State × Array Cmd :=
  if i ≥ s.docs.size || i == s.active then (s, #[]) else
  let s := if record then s.recordNav else s
  let s := s.modifyDoc fun d => { d with undo := d.undo.breakGroup }
  let s := { s with active := i, focus := .editor }
  -- a tab restored from its recovery copy says so while it has unsaved changes
  let s := match s.cur.restored with
    | some n => if s.cur.doc.dirty then s.withMessage n else s
    | none => s
  let s := match leanDiffersNotice s.cur with
    | some n => s.withMessage n
    | none => s
  (s, #[.docSwitched])

/-- The next tab, after the last tab the first (`switchTab`). -/
def nextTab (s : State) : State × Array Cmd := s.switchTab ((s.active + 1) % s.docs.size)
/-- The previous tab, before the first tab the last (`switchTab`). -/
def prevTab (s : State) : State × Array Cmd :=
  s.switchTab ((s.active + s.docs.size - 1) % s.docs.size)

/-- True if `Document.load` did not decode the file as UTF-8. -/
def isBinaryLoad (d : Document) : Bool := d.loadError == some "not valid UTF-8 text"

/-- The status message for a file that is not UTF-8 text, and thus does not open (`isBinaryLoad`).
-/
def binaryMessage (d : Document) : String :=
  s!"Not opened: {(System.FilePath.mk d.displayName).fileName.getD d.displayName} is not UTF-8 text"

/-- Opens `d` in a new tab, and makes it active. If a document with the same path is already open,
IDEiL focuses it. An untitled name does not identify a file. The caller tells the engine
(`Cmd.docSwitched`, `Hooks.onDocSwitched`). -/
def openDoc (s : State) (d : EditorDoc) : State :=
  -- a file that is not UTF-8 text (an image, an `.olean`) gets no tab
  if isBinaryLoad d.doc then s.withMessage (binaryMessage d.doc) else
  let s := s.modifyDoc fun d => { d with undo := d.undo.breakGroup }
  -- a file open in the other group focuses that group (never open twice)
  let same (tab : EditorDoc) :=
    !d.isUntitled && !tab.isUntitled && tab.doc.path == d.doc.path
  let s := (s.toGroupWith same).1
  match s.docs.findIdx? same with
  | some i => { s with active := i, focus := .editor }
  | none =>
    -- the active Welcome tab gives its place to the document opened from it
    -- so does a split group's only, blank tab
    if s.cur.kind == .welcome || (s.isSplit && s.docs.size == 1 && s.cur.isBlank) then
      { s with docs := s.docs.set! s.active d, focus := .editor } else
    { s with docs := s.docs.push d, active := s.docs.size, focus := .editor }

/-- The message line of the close prompt for the dirty tab `name`. -/
def closePrompt (name : String) : String :=
  s!"Unsaved changes in {name}. Enter saves, Tab and Enter discard, Esc cancels"

/-- What closing the picture of the CAD layout says. -/
def pictureStaysText : String :=
  "The picture is part of the CAD layout (View: CAD Layout switches back to the ordinary window)"

/-- Closes tab `i` without a question. An empty untitled document replaces the last tab. The picture
of the CAD layout stays. -/
def closeTabNow (s : State) (i : Nat) : State × Array Cmd :=
  if i ≥ s.docs.size then (s, #[]) else
  if s.cadLayout.on && s.docs[i]?.any (·.kind.isCad) then s.say pictureStaysText else
  -- the theme designer closed while an imported theme is shown: the import is cancelled
  let imp? := s.docs[i]?.bind fun d =>
    if d.kind == .themeEditor then d.themeEd.importing?.filter (·.spec == s.themeSpec) else none
  let (s, redraw) := match imp? with
    | some v => ({ s with themeSpec := v.prev, theme := Theme.ofSpec v.prev s.caps }, #[Cmd.redraw])
    | none => (s, #[])
  let (s, c) := closeTabNow.go s i
  (s, c ++ redraw)
where
  /-- Closes tab `i` (`i` is in range). -/
  go (s : State) (i : Nat) : State × Array Cmd :=
    -- the last tab of a group closes the group (the other one is the only one left)
    if s.docs.size == 1 && s.isSplit then
      ({ s.dropFocusedGroup with mode := .normal }, #[.docSwitched]) else
    let docs := s.docs.extract 0 i ++ s.docs.extract (i + 1) s.docs.size
    let (docs, active) :=
      if docs.isEmpty then (#[({} : EditorDoc)], 0)
      else (docs, if i < s.active then s.active - 1
                  else if i == s.active then min i (docs.size - 1) else s.active)
    ({ s with docs, active, mode := .normal }, if i == s.active then #[.docSwitched] else #[])

/-- Ctrl-W: closes tab `i`. For a dirty tab, IDEiL asks first (`Mode.confirmClose`). -/
def closeTab (s : State) (i : Nat) : State × Array Cmd :=
  match s.docs[i]? with
  | none => (s, #[])
  | some d =>
    if d.doc.dirty && !d.readOnly then
      ({ s with mode := .confirmClose i,
                message := closePrompt d.tabName }.openDialog
        (State.closeDialogFor d.tabName), #[])  -- with the dialog
    else s.closeTabNow i

/-- Changes the line endings of pasted text to `\n`. -/
def normalizePaste (t : String) : String := Document.toLf t

/-- The `declFresh` of `d` after its text became `b`: at most their common prefix. -/
def freshAfter (d : EditorDoc) (b : Buffer) : Option Nat :=
  d.declFresh.map fun n =>
    let m := min n (min d.buf.lines.size b.lines.size)
    LineDiff.preFrom d.buf.lines b.lines m 0

/-- `s` after an undo or redo of `before` whose changed lines `d` describes. In a tab shown as rows
the rows that changed light up (`Folding.lit?`), the first one opens until the next change of the
text (`Folding.undoOpened?`), and the keyboard is with its header. The keyboard stays in the code
when it was there and the caret comes to the changed lines. When lines only went away, no row
opens. -/
def showRestored (s before : State) (d : LineDiff) : State :=
  if !s.asRows then s else
  let n := s.buf.lineCount
  let stop := n - min n d.suf
  let first := min d.pre (n - 1)
  let last := if stop > first then stop - 1 else first
  let f := s.cur.fold
  match f.rowIdx? first, f.rowIdx? last, f.rowIdx? s.buf.cur.line with
  | some i, some j, some k =>
    -- (a row that is gone lights nothing up)
    let lit? := if stop > d.pre || f.rows.size == before.cur.fold.rows.size then some (i, j)
      else none
    let s := s.modifyFold ({ · with lit? })
    if !before.onHeader && i ≤ k && k ≤ j + 1 then s else
    let s := s.selectRow i
    if stop ≤ d.pre || f.rows[i]?.any (·.isOpen) then s else
    (s.openRow i).modifyFold ({ · with undoOpened? := some i })
  | _, _, _ => s

/-- `s` with its latest paired change of text and line ends taken back, or made again (`redo`), and
the lines that changed. The caret is where it was at that change. The error says why there is
none. -/
def restored (s : State) (redo : Bool) : Except String (State × LineDiff) := Id.run do
  let stack := if redo then s.undo.future else s.undo.past
  let result := if redo then s.undo.redo s.buf else s.undo.undo s.buf
  let some (u, b) := result | return .error (if redo then "Nothing to redo" else "Nothing to undo")
  let some st := stack.head? | return .error "Missing history entry"
  let some (x, back) := s.cur.layout.editEnds b.lines st.ends
    | return .error "History rejected: invalid line boundaries"
  let diff := LineDiff.of s.buf.lines b.lines
  let after := s.modifyDoc fun d =>
    let t := changedLayout d b x diff (!st.ends.isEmpty)
    { t with undo := u.pair back (!redo), anchor := none, declFresh := freshAfter d b }
  -- the caret goes to the place of the change: a closed row there opens (`revealCaret`)
  return .ok (after.modifyFold ({ · with parked? := none }), diff)

/-- Apply the top undo or redo step, reveal its changes and notify the editor on success. -/
def restoreGroup (s : State) (redo : Bool) : State × Array Cmd :=
  match s.restored redo with
  | .ok (t, d) => (t.showRestored s d, #[.docChanged])
  | .error why => s.say why

/-- `s` with its latest change taken back as a part of a gesture: no row opens, and a keyboard at a
header stays there. -/
def undoQuiet (s : State) : State × Array Cmd :=
  match s.restored false with
  | .ok (t, _) => (if s.caretHidden then t.stand else t.keepHeader s, #[.docChanged])
  | .error why => s.say why

/-- Undo the latest paired text and physical boundary group. -/
def doUndo (s : State) : State × Array Cmd := restoreGroup s false

/-- Replay the latest undone text and physical boundary group. -/
def doRedo (s : State) : State × Array Cmd := restoreGroup s true

/-- Selects build entry `i`. Moves there when the entry is in the open file. Otherwise, names its
`file:line:col`. -/
def jumpToBuildEntry (s : State) (i : Nat) : State × Array Cmd :=
  let b := { s.build with visible := true, sel := some i, scroll := none }
  let n := b.data.entries.size
  match b.data.entries[i]? with
  | none => ({ s with build := b }, #[])
  | some e =>
    let pos : Pos := ⟨e.line - 1, e.col⟩
    let msg := s!"build {i + 1}/{n}: {e.label}"
    let s := { s with build := b }
    let goHere (s : State) : State := (s.setBuf (s.buf.setCursor pos)).setAnchor none
    if e.file.isEmpty then
      if e.inOpenFile then (goHere (s.withMessage msg), #[])
      else s.say s!"{msg} (not the open file)"
    else
      -- an open tab is switched to; another file is opened in a new tab
      let s := (s.toGroupWith (·.doc.path.toString == e.file)).1
      match s.docs.findIdx? (·.doc.path.toString == e.file) with
      | some j =>
        let (s', cs) := s.switchTab j
        (goHere (s'.withMessage msg), cs)
      | none => (s.withMessage msg, #[.openFile e.file false (some pos)])

/-- Selects the next build error. Moves there when the error is in the open file. Otherwise, names
its `file:line:col`. -/
def nextBuildError (s : State) : State × Array Cmd :=
  let b := { s.build with visible := true }
  match b.nextEntry with
  | none =>
    let msg := if b.data.lines.isEmpty then "No build output (F7 builds)" else "No build errors"
    ({ s with build := b, message := msg }, #[])
  | some i => { s with build := b }.jumpToBuildEntry i

/-! ## Focus and the scroll of panes -/

/-- The panes that can take the focus, in F6 order. Hidden panes are skipped. -/
def visiblePanes (s : State) : Array Focus :=
  let l := layout s
  #[Focus.editor] ++ (if l.sidebar.w > 0 then #[Focus.sidebar] else #[]) ++
    (if l.infoview.w > 0 then #[Focus.infoview] else #[]) ++
    (if l.panel.h > 0 then #[Focus.panel] else #[])

/-- F6 (`forward`) or Shift-F6. -/
def cycleFocus (s : State) (forward : Bool) : State :=
  -- with a visible split both groups are stops (left, right), the group as the
  -- second component; the callers emit `.docSwitched` when the group changed
  let ed : Array (Focus × Nat) := if s.isSplit && !(layout s).splitBorder.isEmpty
    then #[(.editor, 0), (.editor, 1)] else #[(.editor, s.activeGroup)]
  let ps := ed ++ (s.visiblePanes.filter (· != .editor)).map ((·, s.activeGroup))
  let n := ps.size
  let i := (ps.findIdx? (fun (f, g) => f == s.focus && (f != .editor || g == s.activeGroup))).getD 0
  let j := if forward then (i + 1) % n else (i + n - 1) % n
  let (f, g) := ps.getD j (.editor, s.activeGroup)
  if f == .editor && g != s.activeGroup then (s.focusGroup g).1 else { s with focus := f }

/-- A focused pane that became hidden (F9, Esc on the panel, a resize) gives the focus back. -/
def normalizeFocus (s : State) : State :=
  if s.visiblePanes.contains s.focus then s else { s with focus := .editor }

/-- The body rows of the build panel, and its first shown line. -/
private def panelView (s : State) : Nat × Nat :=
  let body := (layout s).panel.h - 1 - Panel.buttonRows s.panel.tab s.build.data.running
  (body, s.build.firstLine body)

/-- Scrolls pane `p`. `f cur max` gives the new first row. -/
def scrollPaneBy (s : State) (p : Focus) (f : Nat → Nat → Nat) : State :=
  match p with
  | .infoview => s.setInfo (s.infoState.scrollBy s.infoWidth s.infoBodyRows f)
  -- the file tree scrolls itself (`State.tree`)
  | .sidebar => s
  | .panel =>
    let (body, cur) := s.panelView
    let n := s.build.data.lines.size
    let mx := n - min body n
    let v := f cur mx
    -- back at the tail with no selected entry: follow new output again
    { s with
      build := { s.build with scroll := if v ≥ mx && s.build.sel.isNone then none else some v,
                              scrollSub := 0 } }
  | .editor =>
    s.scrollToRow (f s.cur.topRow s.cur.lastTopRow)

/-- The build output moves by `d` points (+ is down) with pixel chrome, as the Output view of VS
Code scrolls by pixels.

* `RowScroll.move` moves its first line and the part of that line scrolled out
  (`BuildPanel.scrollSub`, in hundredths of a point over lines of the cell height).
* The position stays between the top and the first line of the last page.
* At the last page with no selected entry, the output follows new output again. -/
def buildScrollByPt (s : State) (d : Int) : State :=
  let (body, cur) := s.panelView
  let n := s.build.data.lines.size
  let mx := n - min body n
  let ch := s.rowHund
  let (t, sub) := RowScroll.move (fun _ => ch) mx cur (s.build.subShown body) (d * 100)
  let follow := t ≥ mx && s.build.sel.isNone
  { s with build := { s.build with scroll := if follow then none else some t,
                                   scrollSub := if follow then 0 else sub } }

/-- Moves by `d` rows (negative is up), clamped to `[0, max]`. -/
def stepBy (d : Int) (cur mx : Nat) : Nat := min mx (Int.toNat (Int.ofNat cur + d))

/-- The rows that a page key scrolls in pane `p`. -/
def panePage (s : State) (p : Focus) : Nat :=
  let l := layout s
  let h := match p with
    | .infoview => l.infoview.h - 1 | .panel => l.panel.h - 1 | .sidebar => l.sidebar.h
    | .editor => l.text.h
  max 1 (h - 1)

/-- Enter in the build panel: jumps to the selected entry (or the next error), and goes back to the
editor. -/
def panelEnter (s : State) : State × Array Cmd :=
  let (s', c) := match s.build.sel with
    | some i => s.jumpToBuildEntry i
    | none => s.nextBuildError
  ({ s' with focus := .editor }, c)

/-- The keys when a pane other than the editor has the focus:

* Movement keys scroll the pane.
* Esc goes back to the editor.
* Enter in the build panel jumps.
* Text-editing keys do nothing.
* The other keys (Ctrl-*, F-keys) keep their meaning in the editor. -/
def paneKey (normalKey : State → Key → State × Array Cmd) (s : State) (k : Key) :
    State × Array Cmd :=
  let p := s.focus
  let pg : Int := Int.ofNat (s.panePage p)
  -- in the infoview the movement keys move its selected row; Enter toggles the section
  -- or goal on it
  let infoKey := p == .infoview && [Key.up, .down, .pageUp, .pageDown, .home, .ctrlHome, .endKey,
    .ctrlEnd, .enter].contains k
  if infoKey then (s.setInfo (s.infoState.update k s.infoWidth s.infoBodyRows), #[]) else
  match k with
  | .esc => ({ s with focus := .editor }, #[])
  | .up => (s.scrollPaneBy p (stepBy (-1)), #[])
  | .down => (s.scrollPaneBy p (stepBy 1), #[])
  | .pageUp => (s.scrollPaneBy p (stepBy (-pg)), #[])
  | .pageDown => (s.scrollPaneBy p (stepBy pg), #[])
  | .home | .ctrlHome => (s.scrollPaneBy p (fun _ _ => 0), #[])
  | .endKey | .ctrlEnd =>
    if p == .panel then ({ s with build := { s.build with scroll := none, sel := none } }, #[])
    else (s.scrollPaneBy p (fun _ mx => mx), #[])
  | .enter => if p == .panel then s.panelEnter else (s, #[])
  | .char _ | .tab | .backspace | .delete | .paste _ | .left | .right => (s, #[])
  | _ => normalKey s k

/-! ## Overlays -/

-- `Overlay.prompt` is the shared dialog (`Ideil/UI/RunDialog.lean`).

/-- Shows or hides the sidebar. Below 100 columns, it stays hidden, with a message. -/
def toggleSidebar (s : State) : State × Array Cmd :=
  let s' := { s with prefs := { s.prefs with sidebar := !s.prefs.sidebar } }
  let message := if s'.prefs.sidebar && (layout s').sidebar.w == 0 then
    s!"Sidebar needs at least {Layout.sidebarMinCols} columns (now {s.cols})" else ""
  ({ s' with message }.normalizeFocus, #[.redraw])

/-- The text-editing keys of the editor, without the abbreviation pre-dispatch. Enter auto-indents.
Tab and Backspace work in 2-column stops inside the whitespace at the start of a line. Home toggles
between the first non-blank column and column 0. -/
def plainKey (s : State) (k : Key) : State × Array Cmd :=
  let page := max s.editorRows 1
  match k with
  | .char c => s.editText (·.insertChar c) .typing
  | .enter => s.editText Ideil.Edit.Indent.insertNewline .other
      (.uniform (if s.doc.crlf then .crlf else .lf) 1)
  | .tab => s.editText Ideil.Edit.Indent.tab
  | .backspace => s.editDelete Ideil.Edit.Indent.backspace
  | .delete => s.editDelete (·.delete)
  | .paste t => s.editText (·.insertText (normalizePaste t)) .other (s.insertedEnds t)
  | .left => s.move (·.moveLeft)
  | .right => s.move (·.moveRight)
  | .up => let (s, f) := s.vertMove false; s.move f
  | .down => let (s, f) := s.vertMove true; s.move f
  | .home => s.move Ideil.Edit.LineOps.homeToggle
  | .endKey => s.move (·.moveEnd)
  | .pageUp => s.move (·.pageUp (s.pageLines false page))  -- rows with the math preview
  | .pageDown => s.move (·.pageDown (s.pageLines true page))
  | .ctrlHome => s.move (·.moveDocStart)
  | .ctrlEnd => s.move (·.moveDocEnd)
  | .esc =>
    if s.selection?.isSome then (s.setAnchor none, #[])
    else if s.build.visible then
      ({ s with message := "", build := { s.build with visible := false } }, #[])
    else (s.clearMessage, #[])
  | _ => (s, #[])

/-! ### Unicode abbreviation pre-dispatch (the module docstring of `Ideil.Edit.Abbrev`) -/

/-- `s` with the pending abbreviation `p` of the active document. -/
def setAbbrev (s : State) (p : Option Ideil.Edit.Abbrev.Pending) : State :=
  s.modifyDoc fun d => { d with abbrev? := p }

/-- True if the math preview is on and `typed`, inserted at `p`, goes inside a formula. `s` has the
text before the key. A backslash typed there is TeX, not an abbreviation.

A formula (`MathScan.inMathAt`) is a span of the line, or an opener of any delimiter that is not yet
closed. This includes the inner lines of an open display block. Formulas are found in comments,
docstrings, module docs, Markdown and Verso text.

The scanner states come from the caches, which this function brings up to date. Thus keys faster
than frames see the current text. -/
def texAt (s : State) (p : Pos) (typed : String := "\\") : Bool :=
  if !s.mathActive then false else
  let kind := Ideil.Lang.MathScan.DocLang.ofLang s.cur.lang
  let lines := s.buf.lines
  -- (within the frame's budget: far from the exact states, the guessed window's states)
  let hl := s.cur.hl.near lines p.line
  let mc := s.cur.math.ensure kind hl.gen lines hl.startState (min p.line hl.valid)
    (hl.diffSince s.cur.math.gen) hl.far.budget
  let (mc, _) := mc.view kind hl.gen lines hl.startState p.line (p.line + 1) hl.far.mathLookback
    (if hl.prov.isEmpty then 0 else hl.provFrom) hl.far.windowMax (hl.valid, hl.provFrom)
  let st := mc.startAt p.line
  Ideil.Lang.MathScan.inMathAt kind (hl.startState p.line) st p.line (s.buf.getLine p.line) p.col
    typed

/-- True if the backslash typed at `p` is TeX (`texAt`). -/
def typingTex (s : State) (p : Pos) : Bool := s.texAt p

/-- A key with no pending abbreviation is handled normally. A typed `\` then starts an abbreviation.
-/
def abbrevFresh (s : State) (k : Key) : State × Array Cmd :=
  let (s', cs) := s.plainKey k
  if !(s.abbrevOn && Ideil.Edit.Abbrev.startsPending k) then (s', cs) else
  if s.typingTex s.buf.cur then (s', cs) else  -- TeX in a formula
  let c := s'.buf.cur
  if c.col > 0 &&
      (Text.window (s'.buf.getLine c.line) (c.col - 1) 1 s'.buf.hint).toList == ['\\'] then
    (s'.setAbbrev (some (Ideil.Edit.Abbrev.Pending.begin ⟨c.line, c.col - 1⟩)), cs)
  else (s', cs)

/-- Applies `Abbrev.step` for key `k` when `p` is pending. A replacement is its own undo step. When
it is eager (the key completes a unique abbreviation), the key is typed first. Thus Ctrl-Z gives
back the whole `\alpha`. -/
def abbrevPending (s : State) (p : Ideil.Edit.Abbrev.Pending) (k : Key) : State × Array Cmd :=
  let s := s.setAbbrev none
  match Ideil.Edit.Abbrev.step p (Ideil.Edit.Abbrev.textOf s.buf p) k with
  | .keep p' =>
    let (s', cs) := s.plainKey k
    (s'.setAbbrev (some p'), cs)
  | .cancel k' => s.abbrevFresh k'
  | .replace text off k? =>
    let (s1, c1, p1) := match k, k? with
      | .char _, none =>
        let (s1, c1) := s.plainKey k
        (s1, c1, { p with len := p.len + 1 })
      | _, _ => (s, #[], p)
    let (s2, c2) := if Ideil.Edit.Abbrev.Pending.valid s1.buf p1 then
        s1.atCaret (·.edit (Ideil.Edit.Abbrev.applyReplace · p1 text off) .other)
      else (s1, #[])
    match k? with
    | some k' => let (s3, c3) := s2.abbrevFresh k'; (s3, c1 ++ c2 ++ c3)
    | none => (s2, c1 ++ c2)

/-- The text-editing keys of the editor, behind the abbreviation pre-dispatch. Each key bound in
`KeyMap` is dispatched before this (see `Ideil.UI.Update`).

First, IDEiL removes a pending abbreviation that no longer agrees with the buffer. This occurs after
the cursor moved by a command or the mouse, an undo, or a selection. Esc closes the topmost item: a
pending abbreviation, then the selection, then the build panel, then the message. -/
def normalKey (s : State) (k : Key) : State × Array Cmd :=
  match s.cur.abbrev? with
  | some p =>
    -- a lone `\` then `(` / `[` where that opens a formula: TeX `\(` / `\[`, not an abbreviation
    if s.abbrevOn && p.len == 1 && (k == .char '(' || k == .char '[') &&
        s.texAt p.start (match k with | .char c => "\\" ++ c.toString | _ => "") then
      (s.setAbbrev none).plainKey k
    else if s.abbrevOn && s.selection?.isNone && p.valid s.buf then s.abbrevPending p k
    else (s.setAbbrev none).abbrevFresh k
  | none => s.abbrevFresh k

/-- Removes a pending abbreviation that no longer agrees with the buffer. This runs after each
event, so a move away and back does not bring it back. -/
def dropStaleAbbrev (s : State) : State :=
  match s.cur.abbrev? with
  | some p => if s.abbrevOn && s.selection?.isNone && p.valid s.buf then s else s.setAbbrev none
  | none => s

/-! ## Mouse -/

/-- Puts the cursor on line `line`, under screen column `col` of the text area. -/
def placeCursorOn (s : State) (line col : Nat) (frac : Nat) : State :=
  let t := (layout s).text
  -- screen cells to a codepoint index: a click on either half of a wide glyph lands on it;
  -- with the point inside the cell (GUI), the nearest glyph boundary; math preview:
  -- through the display map (a concealed formula: its start or its end)
  let c := (s.lineMap line).toBuffer (col - t.x) frac
  { s.setBuf (s.buf.setCursor ⟨line, c⟩) with focus := .editor }

/-- Puts the cursor on line `line`, or for a hidden line on the line on screen that is nearest above
row `k` of the text area, else nearest below it. The cursor stays when no line is on screen. -/
def placeCursorNear (s : State) (line k col frac : Nat) : State :=
  if !s.cur.fold.map.hides line then s.placeCursorOn line col frac else
  let rows := (s.viewRows ((layout s).text.h + 2)).rows
  let isText (x : Nat × RowPart) : Bool := x.2 == .text
  match (rows.extract 0 k).findRev? isText <|> rows.find? isText with
  | some (l, _) => s.placeCursorOn l col frac
  | none => { s with focus := .editor }

/-- Puts the cursor on the buffer cell under screen cell (col, row) of the text area. -/
def placeCursor (s : State) (col row : Nat) (frac : Nat := 0) : State :=
  let t := (layout s).text
  -- math preview: a press on a display block's row puts the caret on its formula (revealing it)
  -- (the row after the text area too: an editor scrolled by part of a row shows it)
  match (s.viewRows (t.h + 2)).rowAt (row - t.y) with
  | some (line, .math k) =>
      match s.displaySpan? line k with
      | some sp => { s.setBuf (s.buf.setCursor ⟨sp.line, sp.srcStart⟩) with focus := .editor }
      | none => { s.setBuf (s.buf.setCursor ⟨line, 0⟩) with focus := .editor }
  | some (line, .text) => s.placeCursorOn line col frac
  -- a header or a form is no text: the caret goes to the nearest line on screen
  | some (line, _) => s.placeCursorNear line (row - t.y) col frac
  | none =>
    if s.folded then s.placeCursorNear (s.buf.lineCount - 1) (row - t.y) col frac else
    s.placeCursorOn (min (s.scrollLine + (row - t.y)) (s.buf.lineCount - 1)) col frac

/-- Takes the selection to the screen cell (`col`, `row`) of the text area, from the anchor or else
from the caret: a drag, or a press with Shift. Over the header of a closed row, the selection takes
the row. -/
def selectTo (s : State) (col row : Nat) (frac : Nat := 0) : State :=
  let a := s.anchor.getD s.buf.cur
  let before := s
  let t := (layout s).text
  let closed? : Option FoldRow := if !s.asRows then none else do
    let (line, part) ← (s.viewRows (t.h + 2)).rowAt (row - t.y)
    let r ← s.cur.fold.rows[← s.cur.fold.rowIdx? line]?
    if part matches .header _ && !r.isOpen then some r else none
  let s := match closed? with
    | some r =>
      -- (from a place in the row itself, the whole row too)
      let (a, c) : Pos × Pos := if r.holds a.line then (⟨r.first, 0⟩, s.buf.clamp ⟨r.last, 0⟩)
        else (a, ⟨r.first, 0⟩)
      let c : Pos := if a == c then ⟨r.last, (s.buf.getLine r.last).length⟩ else c
      ({ (s.setBuf (s.buf.setCursor c)).setAnchor (some a) with
        focus := .editor } : State).wholeSelection.rowsFrom before
    | none => ((s.placeCursor col row frac).setAnchor (some a)).wholeSelection
  s

/-- True if the screen cell (`col`, `row`) of the text area is on the `Show more` marker of a line
that the editor cuts (`LineMap.onMark`). -/
def onLongLineMark (s : State) (col row : Nat) : Bool :=
  let t := (layout s).text
  match (s.viewRows (t.h + 2)).rowAt (row - min row t.y) with
  | some (line, .text) => col ≥ t.x && (s.lineMap line).onMark (col - t.x)
  | _ => false

/-- A press on the `Show more` marker. The render limit goes off for this editor
(`EditorDoc.renderAll`), so it draws its long lines whole, as VS Code does after that press. The
caret stays. -/
def showWholeLines (s : State) : State :=
  { s.modifyDoc fun d => { d with renderAll := true } with drag := none }

/-- A left press in the text. It closes the undo group.

* 1 click places the cursor and starts a selection drag (with Shift, it extends the selection
  instead).
* 2 clicks select the word, and 3 clicks select the line.

When the pressed row was shown in part, it is made whole (`State.revealTextRow`). VS Code also
reveals the line on which a press puts the caret. -/
def pressText (s : State) (m : Mouse) (col : Nat) : State :=
  -- the row drawn under the pointer (the partly shown ones after the text too)
  let row := s.textRowOf m
  (pressTextAt s m col row).revealTextRow (row - min row (layout s).text.y)
where
  /-- The effect of the press on the caret and the selection at screen row `row`. -/
  pressTextAt (s : State) (m : Mouse) (col row : Nat) : State :=
  let s := s.modifyDoc fun d => { d with undo := d.undo.breakGroup }
  if !m.mods.shift && s.onLongLineMark col row then s.showWholeLines else
  if m.mods.shift then s.selectTo col row m.frac else
  -- a press in the code brings the keyboard into it
  let s := s.modifyFold ({ · with parked? := none })
  let s := (s.placeCursor col row m.frac).setAnchor none
  let p := s.buf.cur
  match m.clicks with
  | 1 => { s with drag := some .select }
  | 2 =>
    let (a, b) := s.buf.wordAt p
    (s.setBuf (s.buf.setCursor ⟨p.line, b⟩)).setAnchor (some ⟨p.line, a⟩)
  | _ =>
    let stop : Pos := if p.line + 1 < s.buf.lineCount then ⟨p.line + 1, 0⟩
      else ⟨p.line, (s.buf.getLine p.line).length⟩
    (s.setBuf (s.buf.setCursor stop)).setAnchor (some ⟨p.line, 0⟩)

/-- The row height of a surface for the wheel, in wheel units (`Wheel.unitsPerPt`). With pixel
chrome, it is `rowPt` points (`none` means the cell height of the editor). In the terminal UI, it is
`cell` (`Wheel.cellRowU`: three rows for each notch). -/
def wheelUnit (s : State) (rowPt : Option Nat := none) (cell : Nat := Wheel.cellRowU) : Nat :=
  match s.pxGeom with
  | some g => match rowPt with
    | some p => p * Wheel.unitsPerPt
    | none => max (g.cellH * Wheel.unitsPerPt / 100) 1
  | none => cell

/-- Surface `sf`, whose rows are `lineU` wheel units high (`wheelUnit`), takes wheel event `m`. The
value is the rows to move (+ is down or right), and the state that carries the remainder
(`WheelState.take`). With `fast := false`, Option does not multiply. Each wheel consumer goes
through this function. -/
def wheelRows (s : State) (sf : Wheel.Surface) (m : Mouse) (lineU : Nat) (fast : Bool := true) :
    Int × State :=
  let (n, w) := s.wheel.take sf m lineU fast
  (n, { s with wheel := w })

/-- `cur` moved by `d` rows, clamped to `[0, mx]`. -/
def wheelTo (cur : Nat) (d : Int) (mx : Nat) : Nat := min mx (Int.toNat (Int.ofNat cur + d))

-- horizontal wheel, drag-select auto-scroll

/-- Scrolls the editor sideways by `d` columns, clamped to `maxScrollCol` (the widest line on the
screen, as a resize clamps). It is possible that the caret leaves the view. -/
def hscrollBy (s : State) (d : Int) : State :=
  s.setScroll s.scrollLine (min s.maxScrollCol (Int.toNat (Int.ofNat s.scrollCol + d)))

/-- The editor of the focused group takes a horizontal wheel event (the horizontal wheel or
Shift-wheel). It moves by columns of the cell width (`Wheel.cellColU` in the terminal UI). -/
def wheelCols (s : State) (m : Mouse) : State :=
  let unit := match s.pxGeom with
    | some g => max (g.cellW * Wheel.unitsPerPt / 100) 1 | none => Wheel.cellColU
  let (n, s) := s.wheelRows (.editorCols s.activeGroup) m unit
  s.hscrollBy n

/-- On each tick, a selection drag held past the top or bottom edge of the text scrolls one line. It
extends the selection to the edge row. -/
def dragAutoScroll (s : State) : State :=
  match s.drag, s.dragAt? with
  | some .select, some (col, row) =>
    let t := (layout s).text
    if t.isEmpty then s else
    let col := max col t.x
    if row < t.y then
      if s.cur.topRow == 0 then s else
      (s.scrollToRow (s.cur.topRow - 1)).selectTo col t.y
    else if row ≥ t.y + t.h then
      if s.cur.topRow + t.h ≥ s.cur.fold.map.total s.buf.lineCount then s else
      (s.scrollToRow (s.cur.topRow + 1)).selectTo col (t.y + t.h - 1)
    else s
  | _, _ => s

/-- After a wheel turn during a selection drag, the caret goes to the text that is now under the
pointer of the drag (`State.dragMouse?`). The anchor stays, and the view stays where the wheel put
it. VS Code also extends a selection when the view scrolls under a held button. Without a selection
drag, the state does not change. -/
def dragAfterWheel (s : State) : State :=
  match s.drag, s.dragMouse? with
  | some .select, some m =>
    let t := (layout s).text
    s.selectTo (max m.col t.x) (s.textRowOf m) (if m.col < t.x then 0 else m.frac)
  | _, _ => s

private def mouseIn (s : State) (m : Mouse) : State × Array Cmd :=
  let l := layout s
  let region := l.hit m.col m.row
  match m.kind with
  -- auto-scroll and a sash drag end
  | .release => ({ s with drag := none, dragAt? := none, dragMouse? := none, sash? := none }, #[])
  | .drag =>
    match s.drag with
    | some .sidebarBorder =>
      match s.pxGeom, m.pt with
      -- with pixel chrome the sash follows the pointer by points (VS Code's split view: the
      -- side bar snaps shut far enough below its minimum)
      | some _, some (x, _) => (s.sashDragTo .sidebarBorder x, #[])
      | _, _ =>
      let hi := s.cols - l.infoview.w - Layout.gutterCols - 20
      let w := max Layout.minSidebarWidth (min (m.col + 1) hi)
      ({ s with prefs := { s.prefs with sidebarWidth := w } }.clampScroll, #[])
    | some .infoBorder =>
      match s.pxGeom, m.pt with
      | some _, some (x, _) => (s.sashDragTo .infoBorder x, #[])
      | _, _ =>
      -- stops where the shown sidebar still fits
      let w :=
        max Layout.minInfoWidth (min (s.cols - m.col) (Layout.maxInfoWidth s.cols l.sidebar.w))
      ({ s with prefs := { s.prefs with infoWidth := w } }.clampScroll, #[])
    | some .panelHeader =>
      match s.pxGeom, m.pt with
      | some _, some (_, y) => (s.sashDragTo .panelHeader y, #[])
      | _, _ =>
      ({ s with prefs := { s.prefs with panelRows := some (s.rows - 2 - m.row) } }.clampScroll,
        #[])
    | some .select =>
      -- the cell is kept; past the text's edge the tick keeps scrolling (`dragAutoScroll`)
      ({ (s.selectTo (max m.col l.text.x) (s.textRowOf m) (if m.col < l.text.x then 0 else
        m.frac)).ensureVisible with
         dragAt? := some (m.col, m.row), dragMouse? := some m }, #[])
    | _ => (s, #[])  -- `splitBorder` / `tab` are `RunSplit.splitMouse`'s
  -- the horizontal wheel (GUI x-offset; SGR 66/67) and Shift-wheel scroll the editor sideways
  | .pinch => (s, #[])  -- only a CAD view takes a pinch (`cadPinch`)
  | .wheelLeft | .wheelRight =>
    match region with
    | some .text | some .gutter => (if s.cur.kind.isWeb then s else s.wheelCols m, #[])
    | _ => (s, #[])
  | .wheelUp | .wheelDown =>
    -- a web tab's page scrolls itself (the web view takes the OS events): its text is not shown
    if s.cur.kind.isWeb && (region == some .text || region == some .gutter) then (s, #[]) else
    if m.mods.shift && (region == some .text || region == some .gutter) then
      -- sideways: the vertical event's size on the horizontal axis
      (s.wheelCols { m with kind := if m.kind == .wheelUp then .wheelLeft else .wheelRight },
        #[]) else
    let pane? : Option (Focus × Wheel.Surface) := match region with
      | some .text | some .gutter => some (.editor, .editor s.activeGroup)
      | some .sidebar | some .sidebarBorder => some (.sidebar, .tree)
      | some .infoview | some .infoBorder => some (.infoview, .infoview)
      | some .panel | some .panelHeader => some (.panel, .panelBuild)
      | _ => none
    match pane? with
    -- a text tab with pixel chrome scrolls by whole points (VS Code's integer scroll position)
    -- (a selection drag in progress follows the scroll: `dragAfterWheel`)
    | some (.editor, sf) =>
      if s.pixelScroll then
        let (d, s) := s.wheelRows sf m Wheel.unitsPerPt
        ((s.scrollByPt d).dragAfterWheel, #[])
      else
        let (d, s) := s.wheelRows sf m s.wheelUnit
        ((s.scrollPaneBy .editor fun cur mx => wheelTo cur d mx).dragAfterWheel, #[])
    -- the infoview with pixel chrome by points (its tile drawn moved up by the part of a row)
    | some (.infoview, sf) =>
      if s.pxGeom.isSome then
        let (d, s) := s.wheelRows sf m Wheel.unitsPerPt
        -- the points under the body's whole rows (`PxTile.tail`): the last row ends at its bottom
        let tail := ((layout s).px.bind fun p =>
          (p.tiles.find? (·.name == "infoview")).map (·.tail)).getD 0
        (s.setInfo (s.infoState.scrollByPt s.infoWidth s.infoBodyRows s.rowHund d tail), #[])
      else
        let (d, s) := s.wheelRows sf m s.wheelUnit
        (s.scrollPaneBy .infoview fun cur mx => wheelTo cur d mx, #[])
    -- the build output with pixel chrome by points (VS Code's Output view)
    | some (.panel, sf) =>
      if s.pxGeom.isSome && s.panel.tab == .build then
        let (d, s) := s.wheelRows sf m Wheel.unitsPerPt
        (s.buildScrollByPt d, #[])
      else
        let (d, s) := s.wheelRows sf m s.wheelUnit
        (s.scrollPaneBy .panel fun cur mx => wheelTo cur d mx, #[])
    | some (p, sf) =>
      let (d, s) := s.wheelRows sf m s.wheelUnit
      (s.scrollPaneBy p fun cur mx => wheelTo cur d mx, #[])
    | none => (s, #[])
  | .press =>
    if m.button != .left then (s, #[]) else
    match region with
    | some .text => ({ s.pressText m m.col with dragMouse? := some m }, #[])
    | some .gutter => ({ s.pressText m l.text.x with dragMouse? := some m }, #[])
    | some .tabBar =>
      match s.tabAt l.tabBar.x m.col with
      | some (i, close) =>
        if close then s.closeTab i else s.switchTab i
      | none => (s, #[])
    | some .sidebar => ({ s with focus := .sidebar }, #[])
    | some .sidebarBorder => ({ s with drag := some .sidebarBorder }, #[])
    | some .infoview => ({ s with focus := .infoview }, #[])
    | some .infoBorder => ({ s with drag := some .infoBorder }, #[])
    | some .panel => ({ s with focus := .panel }, #[])
    | some .panelHeader => ({ s with focus := .panel, drag := some .panelHeader }, #[])
    | _ => (s, #[])

/-- Mouse events:

* A left press focuses the pane under it (and places the cursor in the text).
* A press on a border or on the panel header starts a resize drag.
* The wheel scrolls the pane under the mouse (`wheelRows`), for any pane that has the focus.
* A press outside an open popup closes it.
* An open prompt ignores the mouse.

Messages stay as they are. -/
def mouseEvent (s : State) (m : Mouse) : State × Array Cmd :=
  if s.mode != .normal then (s, #[]) else
  match s.overlay with
  | some (.prompt _) | some (.quickPick _) => (s, #[])
  | some (.contextMenu _) => (s, #[])  -- `Update` hands it to `menuMouse` first
  | none => mouseIn s m

/-- Keys whose modifiers have a meaning. The value `none` means that the key goes through the plain
dispatch, without its modifiers.

* Shift extends the selection with the movement keys.
* Ctrl-Shift-Left and Ctrl-Shift-Right select by words, when the sidebar is hidden (see `RunCore`).
* Alt-1..9 switch tabs. Ctrl-PgUp, Ctrl-PgDn, Ctrl-Left and Ctrl-Right are in `KeyMap`. -/
def modKey (s : State) (k : Key) (m : Mods) : Option (State × Array Cmd) :=
  if s.mode != .normal || s.overlay.isSome then none else
  let page := max s.editorRows 1
  match k, m.ctrl, m.shift with
  | .char c, _, _ =>
    if m.alt && s.docs.size > 1 && '1' ≤ c && c ≤ '9' then
      let i := c.toNat - '1'.toNat
      some (if i < s.docs.size then s.switchTab i else s.say s!"No tab {i + 1}")
    else none
  | _, _, _ =>
    if s.focus != .editor then none else
    match k, m.ctrl, m.shift with
    | .left, true, sh => some (s.moveSel sh (·.wordLeft))
    | .right, true, sh => some (s.moveSel sh (·.wordRight))
    | .home, true, true => some (s.moveSel true (·.moveDocStart))
    | .endKey, true, true => some (s.moveSel true (·.moveDocEnd))
    | .left, false, true => some (s.moveSel true (·.moveLeft))
    | .right, false, true => some (s.moveSel true (·.moveRight))
    | .up, false, true => some (let (s, f) := s.vertMove false; s.moveSel true f)
    | .down, false, true => some (let (s, f) := s.vertMove true; s.moveSel true f)
    | .home, false, true => some (s.moveSel true (·.moveHome))
    | .endKey, false, true => some (s.moveSel true (·.moveEnd))
    | .pageUp, false, true => some (s.moveSel true (·.pageUp (s.pageLines false page)))
    | .pageDown, false, true => some (s.moveSel true (·.pageDown (s.pageLines true page)))
    | _, _, _ => none

/-- Removes the `closeAfterSave` of the active tab. This is for a save that did not occur: the Save
As prompt or the overwrite dialog was canceled, or a revert. -/
def clearCloseAfterSave (s : State) : State :=
  if s.cur.closeAfterSave then s.modifyDoc fun d => { d with closeAfterSave := false } else s

/-- After the shell saved the active tab (`markSaved`). The `[Save]` of the Close Tab dialog asked
for the tab to close after the save. -/
def closeAfterSaved (s : State) : State × Array Cmd :=
  if s.cur.closeAfterSave && !s.doc.dirty then s.closeTabNow s.active else (s, #[])

/-- The shell calls this after a successful save. -/
def markSaved (s : State) (doc : Document) : State :=
  let n := s.buf.lineCount
  -- a file saved under the root for the first time joins quick open's list
  let root := s.tree.root.toString
  let p := doc.path.toString
  let s := match s.scan with
    | some ps =>
      if !root.isEmpty && p.startsWith (root ++ "/") then
        let rel := (p.drop (root.length + 1)).toString
        if ps.contains rel then s else { s with scan := some (ps.push rel) }
      else s
    | none => s
  -- a tab the workspace rule governs follows it once saved (outside the root: read-only)
  let s := if !s.cur.roByWorkspace || s.tree.root.toString.isEmpty then s else
    let abs := Path.absOf doc.path s.tree.cwd
    let ro := FileTree.readOnlyUnder s.tree.root abs
    s.modifyDoc fun d => { d with readOnly := ro, roByWorkspace := ro }
  let s := s.modifyDoc fun d => { d with restored := none, reloadFailed := none }
  -- the Comparator's kept answers of other files may name what this file defined: they describe
  -- an earlier state of the project, so the next audit asks again (an answer still awaited stays)
  let s := { s with auditCache := s.auditCache.filter fun e => !e.ready || e.path == doc.path }
  -- the saved lines are those of the buffer, also when the document still has a change to save
  let s := (s.setDoc doc).modifyDoc (·.asLoaded)
  let s := { s.setOverwriteArmed false with
    message := s!"Saved {doc.displayName} ({n} line{if n == 1 then "" else "s"})" ++
      (match leanDiffersNotice s.cur with | some why => "; " ++ why | none => "") }
  -- saving lakefile / manifest / toolchain changes the engine's search path
  if Ideil.Lang.Lang.isProjectConfig doc.path && !s.projectConfigNoticed then
    { s with projectConfigNoticed := true,
             message :=
               s!"project config changed: Restart Engine ({s.keyOf .restartEngine}) \
                 to reload the search path" }
  else s

/-- The message when a save finds the file changed on disk: the keys of `overwriteDialog`. -/
def changedOnDiskMessage : String :=
  "File changed on disk since it was opened. Tab chooses Overwrite or Revert, Esc cancels"

end State

end Ideil.UI
