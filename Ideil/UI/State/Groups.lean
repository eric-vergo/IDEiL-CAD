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
* the result of a Comparator audit as it stands now (`auditSettled`);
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

/-- True if the infoview shows the text tab of the other group: in the CAD layout, while the picture
has the focus. -/
def infoBeside (s : State) : Bool :=
  s.cadLayout.on && s.cur.kind.isCad && s.otherCur?.any (·.kind == .text)

/-- The tab that the infoview is about (`infoBeside`). -/
def infoTab (s : State) : EditorDoc :=
  if s.infoBeside then s.otherCur?.getD default else s.cur

/-- `s` as a command on a file reads it (Save, Save As, Revert): the active tab is the file. While
the picture of the CAD layout has the focus, that is the text beside it. -/
def fileView (s : State) : State := if s.infoBeside then s.swapped else s

/-- `t`, which a command on a file made from `s.fileView`, with the focus back on the picture when
`s` has it there. A command that moved the focus or closed a group itself keeps what it did. -/
def fileDone (s t : State) : State :=
  if s.infoBeside && t.isSplit && t.activeGroup != s.activeGroup then t.swapped else t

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

/-- True if tab `d` uses an engine (a Lean text tab, writable, read, saved at least one time). -/
def _root_.Ideil.UI.EditorDoc.usesEngine (d : EditorDoc) : Bool :=
  d.kind == .text && d.lang.hasEngine && !d.readOnly && d.doc.loadError.isNone && !d.isUntitled

/-- **Which tab is followed.** True if it is the active tab of the editor group without the focus.
This is so when the active tab of the focused group uses no engine (a CAD view, a picture, a
Markdown file) and the tab beside it does: that file is on the screen, and its check goes on. Else
the active tab of the focused group is followed. Exactly one tab is followed in each case.

`follows`, the engine bridge (`engineView`) and the updates of the bridge (`applyEngineUpdate`) all
ask this one function. The answer is the same when the group without the focus is drawn as its own
group (`drawingOther`). -/
def followsBeside (s : State) : Bool :=
  match s.otherCur? with
  | none => false
  | some o =>
    let (focused, beside) := if s.drawingOther then (o, s.cur) else (s.cur, o)
    !focused.usesEngine && beside.usesEngine

/-- The followed tab (`followsBeside`). It is the default tab, which has no identity, when a group
is drawn as the other one (`drawingOther`) and there is no second group. -/
def followed (s : State) : EditorDoc :=
  if s.followsBeside == s.drawingOther then s.cur else s.otherCur?.getD default

/-- `s` as the engine bridge reads it: the followed tab is the active tab. -/
def engineView (s : State) : State :=
  if s.followsBeside && !s.drawingOther then s.swapped else s

/-- True if `d` is the followed tab (`followed`). This is the one document for which the engine
bridge reads its engine on each poll. -/
def follows (s : State) (d : EditorDoc) : Bool :=
  d.uid != 0 && d.uid == s.followed.uid

/-- What the engines say of tab `d` now. This is the verdict of the row of the board for the path of
the file of `d`. The row must be of this same tab (`Board.find?`). Else it is nothing (the empty
verdict).

**Only the followed tab reads `ready`** (`follows`). For each other tab, hidden or shown in an
editor group, a row that says `ready` reads `seen` (`DocVerdict.notFollowed`). Thus the rule
of the tick, which starts from `ready`, grants no positive mark to a tab whose engine is not read
now. Each mark is derived from this verdict at the time that it is drawn. No tab keeps a verdict. -/
def verdictOf (s : State) (d : EditorDoc) : DocVerdict :=
  let v := (s.board.find? d.doc.path.toString d.uid).getD {}
  if s.follows d then v else v.notFollowed

/-! ### CAD results that are not confirmed now -/

/-- True if the text `t` has a label of a CAD result: "exact, not proved", "approximate", or the
label of bounds on a volume, "computed bounds, …" or "guaranteed".

A message does not say which command wrote it. Thus IDEiL knows a CAD result only by the words that
`CadView.Cad.reportText` and `CadView.Cad.bodiesText` give it. This function,
`startsPartResult` and `isCadResult` are the only place of the editor
that reads these words. -/
def quotesCadResult (t : String) : Bool :=
  -- (the colon stands before the label of the counts, and of every value in a message that another
  -- version of the library wrote)
  #[", exact, not proved", ", approximate", ": exact, not proved", ": approximate",
    ", computed bounds, ", ", guaranteed"].any fun label => t.contains label

/-- True if `line` is the first line of the result for a part of several bodies: how many bodies it
has, then their volume or why there is none for all of them (`CadView.Cad.totalText`), as in
"27 bodies, volume 216, …", "2 bodies, 1 without a volume" and "1 body, no volume for all of them
together". The lines below it have the volume and the label of each body, so it counts without a
label of its own. -/
def startsPartResult (line : String) : Bool :=
  let n := line.takeWhile Char.isDigit
  let rest := (line.drop n.utf8ByteSize).toString
  !n.isEmpty && [" body, ", " bodies, "].any fun word =>
    rest.startsWith word &&
      let told := (rest.drop word.length).toString
      told.startsWith "volume " || told.startsWith "no volume " || told.front.isDigit

/-- True if the message `x` is the result of a `#cad` command, or a failed `#guard_msgs` that quotes
one. The first line of a result is the volume of the solid and the label of the volume
(`quotesCadResult`), or it is that of a part of several bodies (`startsPartResult`). -/
def isCadResult (x : Diag) : Bool :=
  (x.severity == .info &&
    let line := (x.message.takeWhile (· != '\n')).toString
    (line.startsWith "volume " && quotesCadResult line) || startsPartResult line) ||
  (x.severity == .error && x.message.startsWith "❌️ Docstring on `#guard_msgs`" &&
    quotesCadResult x.message)

/-- True if the warning `x` of a `#cad` command says why a value is called "approximate", or why it
was not confirmed or compared: there is nothing in the file to repair for it. The words are those of
`CadView.Cad.boundsWarning?`, of `CadView.Cad.Measure.Failure.words` and of the command's reasons,
which can begin with the bodies that they are about ("In foot: …"). -/
def saysWhyApproximate (x : Diag) : Bool :=
  let line := (x.message.takeWhile (· != '\n')).toString
  let own (t : String) : Bool :=
    #["Not exact here, so the ", "Not exact in ", "The volume of this solid was not compared with \
      bounds", "The numbers are computed, and Lean could not confirm within ", "Lean still checks \
      that the recipe is the value of the term.", "Lean's kernel did not work out which bodies a \
      split goes through"].any (t.startsWith ·)
  x.severity == .warning && (own line || (line.startsWith "In " &&
    own (": ".intercalate ((line.splitOn ": ").drop 1))))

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

/-! ### The result of a Comparator audit -/

/-- The tab, text generation and line endings that identify one input of an audit. -/
def auditVersion (d : EditorDoc) : AuditVersion :=
  (d.uid, d.editGen, d.doc.finalNewline, d.doc.crlf)

/-- True if what the audit answer `e` rests on is not what the engine of its tab `d` has now. These
are the cases:

* its import read other files than the import of the audit;
* no verdict can rest on its imports, and one could in the audit;
* a build or a change of the settings came after its check. -/
def auditOutdated (s : State) (e : AuditCacheEntry) (d : EditorDoc) : Bool :=
  (match e.importStamp?, d.importStamp? with
    | some a, some b => a != b
    | _, _ => false) ||
  e.gap?.isNone && match (s.verdictOf d).engine with
    | some (.noProject _, _) | some (.uncovered _, _) => true
    | some (run, _) => run.outdated
    | none => false

/-- The message when the rows of the Audit tab go away because of the imports of tab `name`. -/
def auditOutdatedMessage (name : String) : String :=
  s!"Comparator: the imports of {name} changed after the audit; run it again"

/-- **When a pass of the audit is shown as a pass.** Why the audit answer `e` does not stand for its
tab `d` now, or `none` if it stands. It stands exactly when all of these are true:

* the engine finished the present text of the tab against confirmed inputs, by the same verdict
  that the mark of the tab is made of (`verdictOf`). For the followed tab this is `ready`, for a
  different tab `seen`, or a check that lacks only the end of the re-check
  (`DocVerdict.onlyRecheck`), on which the audit does not rest. Thus the folder is trusted, and an
  engine is kept for the tab;
* that engine lists the files of its import, and they and the settings of the project are those of
  the audit (`EditorDoc.importStamp?`). Thus Lake's answer for the audit is the one for the engine
  now, and the engine can tell of a change.

The engines of the two tabs are asked about their inputs while a result is shown, also when no tab
of the pair is followed (`EngineBridge.askInputs`). -/
def auditUnheld? (s : State) (e : AuditCacheEntry) (d : EditorDoc) : Option String :=
  let name := d.tabName
  let v := s.verdictOf d
  let engine := if v.onlyRecheck then v.engine.map fun (_, gen) => (EngineRun.seen, gen)
    else v.engine
  match engine with
  | some (.ready, gen) | some (.seen, gen) =>
    if gen != d.editGen then some s!"{name} is being checked"
    else match e.importStamp?, d.importStamp? with
      | some a, some b => if a == b then none else some s!"the imports of {name} changed"
      | _, none => some s!"no engine watches the imports of {name}"
      | none, _ => some s!"no engine watched the imports of {name}"
  | some (.busy, _) | some (.awaitingLake, _) | some (.unread, _) =>
    some s!"{name} is being checked"
  | some (.restricted, _) => some s!"{name} is in restricted mode"
  | some (.stopped, _) => some s!"the engine of {name} stopped"
  | some (.unconfirmed why, _) | some (.noProject why, _) | some (.uncovered why, _) =>
    some s!"{name}: {why}"
  | some (.none, _) | none => some s!"no engine is kept for {name}"

/-- `s` with the result of the last audit as it stands now, in the rows and in the message line. It
goes away when one of the two texts changed or a tab was closed, and when the engine of one says
that what the audit rests on changed (`auditOutdated`). A pass that does not stand now for one of
the two files (`auditUnheld?`) says so, with no `✓`. The `✓` is back when the pass stands again. -/
def auditSettled (s : State) : State := Id.run do
  if s.panel.auditRows.isEmpty then return s
  let pass? (unheld? : Option String) : Option Comparator.Report := do
    let a ← s.auditOf[0]?
    let b ← s.auditOf[1]?
    if (Comparator.incomplete? a b).isSome then none
    some (Comparator.compare a.decls b.decls b.path unheld?)
  -- (the comparison is made again only when the result changes, not on each update)
  let said (_ : Unit) : Bool := (pass? s.auditSaid?).any (·.verdict == s.message)
  let drop (_ : Unit) : State :=
    { s with panel := { s.panel with auditRows := #[] }, auditCache := #[], auditOf := #[],
             auditSaid? := none, message := if said () then "" else s.message }
  let mut unheld? : Option String := none
  for e in s.auditOf do
    -- A displayed result belongs to both tab versions. A reload can leave all lines equal.
    let some d := s.allDocs.find? fun d =>
      Path.absOf d.doc.path s.tree.cwd == e.path && !d.doc.dirty &&
      auditVersion d == e.version | return drop ()
    if s.auditOutdated e d then return { drop () with message := auditOutdatedMessage d.tabName }
    unheld? := unheld? <|> s.auditUnheld? e d
  if unheld? == s.auditSaid? then return s
  let some now := pass? unheld? | return s
  return { s with auditSaid? := unheld?, panel := { s.panel with auditRows := now.rows }
                  message := if said () then now.verdict else s.message }

end State

end Ideil.UI
