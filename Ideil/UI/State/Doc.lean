/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Core.SavedTab
import Ideil.Core.LineDiff
import Ideil.Core.Invisible
import Ideil.Core.Undo
import Ideil.Edit.Abbrev
import Ideil.UI.ColorPicker
import Ideil.UI.EngineReport
import Ideil.UI.Folding
import Ideil.UI.Git
import Ideil.UI.MarkdownState
import Ideil.UI.CadPane
import Ideil.UI.State.Blueprint
import Ideil.UI.WorkspaceSymbols
import Ideil.UI.State.Nav
import Ideil.UI.Nav

/-!
# Documents and engine updates

This module has these types:

* `EngineUpdate`, the partial update of the UI from the engine bridge. It has the fields for one
  document, the engine and check labels, build and blueprint data, and navigation answers;
* `EditorDoc`, one open tab (buffer, undo, the document on disk, scroll, diagnostics, goals,
  infoview and the engine results of the tab);
* `EditorGroup`, the tabs of the editor group that does not have the focus.

## Implementation notes

An `EngineUpdate` field marked doc-level belongs to the document that `path` names.
`State.applyEngineUpdate` applies it to the active tab only when that is the path of the tab, and
else drops it. Thus a late answer for a tab that the user switched away from cannot land on the new
tab.
-/

namespace Ideil.UI

open Ideil.Core

/-- One engine worker kept for an open document, as the status bar's engine item lists it. -/
structure EngineWorker where
  /-- The document's path (absolute). -/
  file : String
  /-- Its resident memory in MB (`none`: not sampled yet). -/
  mb? : Option Nat
  /-- True if the document is not shown in an editor group: the worker is parked (lower priority).
  -/
  parked : Bool
  /-- A project's Lean server (one for all its open files, the external engine), named by the
  project's folder in `file`, not one document's worker. -/
  server : Bool := false
deriving BEq, Repr, Inhabited

/-- A partial update from the engine. Fields that are `none` are left unchanged. -/
structure EngineUpdate where
  /-- The document that the doc-level fields (`diagnostics`, `goalsText`) are for (`none`: the
  active document). The fields are dropped when it is not the path of the active tab. -/
  path : Option System.FilePath := none
  /-- The status bar's engine item (`engine: supervised`, …). -/
  engineLabel : Option String := none
  /-- What the engine cannot do: each feature, with the message that tells so. For the external
  engine, these are the features that only the engines of IDEiL itself have. `State.engineRefusal?`
  reads it. -/
  engineRefusals : Option (Array (String × String)) := none
  /-- The engine workers kept for the open documents, with their memory (the hover of the engine
  item, and `Lean: Show Engine Workers`). -/
  workers : Option (Array EngineWorker) := none
  /-- The status bar's item for the on-save verified re-check (`check: pending`, …). -/
  checkLabel : Option String := none
  /-- What `engineLabel` says, as data (sent with it). -/
  engineRun : Option EngineRun := none
  /-- Why the engine checks the active document again now, when a change found outside the editor
  started that check (an import rebuilt, the settings of its project changed); `""` when no such
  check runs. The hover of the tab and of the engine item show it while the check runs, whatever
  the message line shows (`State.recheckWhy`). -/
  recheckWhy : Option String := none
  /-- What `checkLabel` says, as data (sent with it). -/
  checkRun : Option CheckRun := none
  /-- The `EditorDoc.editGen` of the text that the engine holds, which `engineRun` and `checkRun`
  describe. The value `none` means not known, so no item that asserts something of a version is
  recorded (`DocVerdict.record`). The bridge names the generation that it last gave to the engine.
  It records the items with that generation in the record of the engine itself (`board` publishes
  them). -/
  gen : Option Nat := none
  /-- What the engines say of the open documents now (`Board`), when that changed. The reducer
  replaces the board that it holds with this one as a whole. The marks of the tabs and the check
  items of the gutter and of the status bar are derived from it when they are drawn. -/
  board : Option Board := none
  /-- The document's diagnostics (doc-level). -/
  diagnostics : Option (Array Diag) := none
  /-- The goals pane's lines (doc-level). -/
  goalsText : Option (Array String) := none
  /-- Transient message for the message line (engine errors). -/
  message : Option String := none
  /-- Build output (`lake build`). It shows the build panel. -/
  build : Option BuildData := none
  /-- Semantic tokens of the finished prefix, with the line texts they describe (doc-level). -/
  semTokens : Option SemLines := none
  /-- Infoview goals (doc-level) and the position they are for. -/
  goals : Option (UIGoals × Pos) := none
  /-- The engine became busy (`true`) after the goals were computed (doc-level). -/
  infoStale : Option Bool := none
  /-- The answer to `NavKind.hover` (request id, hover). It is doc-level, as are the answers below.
  -/
  hover : Option (Nat × Option UIHover) := none
  /-- The answer to `NavKind.definition` (request id, definition sites). -/
  definitions : Option (Nat × Array UILocation) := none
  /-- The answer to `NavKind.completion` (request id, items). -/
  completions : Option (Nat × Array UICompletionItem) := none
  /-- The answer to `NavKind.references` (request id, ranges). -/
  references : Option (Nat × Array (Pos × Pos)) := none
  /-- The references in the other built modules, for the `references` answer with the same id. -/
  referencesElsewhere : Option (Nat × UIProjectRefs) := none
  /-- The answer to the workspace symbol request `State.wsSymReq?` (for any tab). -/
  wsSymbols : Option WsAnswer := none
  /-- The answer to `NavKind.rename` (request id, edits). The value `none` means that the name is
  defined in a different file. -/
  renameEdits : Option (Nat × Option (Array UITextEdit)) := none
  /-- The answer to `NavKind.symbols` (request id, symbols). -/
  symbols : Option (Nat × Array UISymbol) := none
  /-- Per-declaration status with the kernel merged in, and the line texts it describes. -/
  declStatus : Option UIDeclStatuses := none
  /-- The engine run this report is of: a number the bridge moves with every operation on the
  document's engine and every replaced worker. Recorded with the engine item (`DocVerdict.run`). -/
  run : Option Nat := none
  /-- The engine's progress line changed: `some none` when it is idle or does not know. -/
  progressLine : Option (Option Nat) := none
  /-- The answer to `NavKind.audit`: request id and the constants of the file. -/
  audit : Option (Nat × Array UIAuditDecl) := none
  /-- With `audit`: `false` when the engine had no answer (the file was not fully
  elaborated), so an empty list is not "no declarations". -/
  auditReady : Option Bool := none
  /-- Error count of the elaboration that produced the audit answer. -/
  auditErrors : Option Nat := none
  /-- With `audit`: why no verdict can rest on the imports of the file (`some none`: one can). Lake
  gave no answer for them, or IDEiL cannot watch all of them. -/
  auditGap : Option (Option String) := none
  /-- What the check of the engine rests on, as one number (`EditorDoc.importStamp?`). -/
  importStamp : Option (Option UInt64) := none
  /-- The answer to `NavKind.goalHover` (request id, hover). -/
  goalHover : Option (Nat × Option UIGoalTermHover) := none
  /-- The answer to `NavKind.codeActions` (request id, actions). -/
  codeActions : Option (Nat × Array UICodeAction) := none
  /-- The blueprint's detection / server / build state changed (not doc-level). -/
  blueprint : Option BlueprintUpdate := none
  /-- The answer to `NavKind.docs` (request id, definition location, full name). -/
  docs : Option (Nat × Option UILocation × String) := none
  /-- The answer to `NavKind.scratch` (request id, the messages as diagnostics). -/
  scratch : Option (Nat × Array Diag) := none
deriving Inhabited

/-- One open document (a tab). -/
structure EditorDoc where
  /-- The text and the cursor. -/
  buf : Buffer := {}
  /-- The undo and redo history. -/
  undo : Undo := {}
  /-- Exact baseline and live layout after a successful read or publication. -/
  savedTab : Option Document.SavedTab := none
  /-- Physical boundaries of an edited tab without an acknowledged file. -/
  looseEnds : Option Endings := none
  /-- Fresh on reload, loss of a file or a change of destination. -/
  incarnation : Nat := 0
  /-- The tab names its file under a new path, and IDEiL has not read the file there. The disk check
  reads it when the tab is shown (`RunDisk.reread`). -/
  unreadPath : Bool := false
  /-- The file behind the tab: its path, the name that is shown, if it is dirty, and what was read
  from disk. -/
  doc : Document := { path := "untitled.lean" }
  /-- True if the render limit is off for this editor. A press on the `Show more` marker of a cut
  line sets this (the `stopRenderingLineAfter` of -1 of VS Code). A line longer than
  `Ideil.Core.Text.renderLimit` is drawn fully as the horizontal scroll reaches each part of it
  (`LineMap.identityAll`). This stays for the life of the tab. -/
  renderAll : Bool := false
  /-- First buffer line shown in the editor area (0-based). -/
  scrollLine : Nat := 0
  /-- The part of the scroll position below `scrollLine`, in hundredths of a point. In the GUI with
  pixel chrome, for text tabs, it is less than the cell height. The first row is drawn this far
  above the top of the text area. It is always 0 in the terminal UI, which scrolls by lines. -/
  scrollSub : Nat := 0
  /-- The rows of the group of `scrollLine` that are above the editor area (`FoldMap.groupSize`).
  The header and the form of a row of the CAD layout are such rows. It is 0 in a tab that shows no
  rows. -/
  scrollRow : Nat := 0
  /-- First codepoint column shown in the editor area (0-based). -/
  scrollCol : Nat := 0
  /-- The selection anchor. The selection is `[min anchor cur, max anchor cur)`. -/
  anchor : Option Pos := none
  /-- The diagnostics of the engine for this tab, shifted with the edits made after they came. -/
  diagnostics : Array Diag := #[]
  /-- The lines of the goals pane (a stale snapshot when the tab is inactive). -/
  goalsText : Array String := #[]
  /-- True if the tab was opened read-only (toolchain / package source): no edits, no engine. -/
  readOnly : Bool := false
  /-- True if the last Ctrl-S found the file changed on disk. The next Ctrl-S overwrites it. -/
  overwriteArmed : Bool := false
  /-- What the last save of this tab found at its path when the save was refused as a conflict. This
  is a file that changed after it was read, or a file that came into view where there was none. An
  armed overwrite (`overwriteArmed`) replaces exactly that file (`Recorded.ofFound`). Thus IDEiL
  asks again about a file that changed one more time after the question. -/
  conflictFound : Option Ideil.Core.Found := none
  /-- Lexer cache and frame spans (`State.prepareFrame`). -/
  hl : HighlightCache := {}
  /-- The last semantic tokens from the engine (lines whose text changed after them are ignored). -/
  semTokens : Option SemLines := none
  /-- A pending unicode abbreviation (`\` typed, `Ideil.Edit.Abbrev`). -/
  abbrev? : Option Ideil.Edit.Abbrev.Pending := none
  /-- The infoview state of this document: goals, pin, collapsed sections, scroll. -/
  info : Infoview.InfoviewState := {}
  /-- Last declaration statuses (`UIDeclStatuses.atLine` for a buffer line). -/
  declStatus : Option UIDeclStatuses := none
  /-- The 0-based line that elaboration is at when the engine is busy. The gutter draws the lines
  from it on as still in progress. -/
  progressLine : Option Nat := none
  /-- The identity of the tab for the statements of the engine (`Board.Row.uid`). It is a number
  that no other open tab has, given by `State.withUids` after the tab is open. The value `0` means
  not yet, and then nothing that an engine said is read as said of this tab. A tab that is closed
  and opened again is a different tab. -/
  uid : Nat := 0
  /-- True if an engine reported on this tab after it was opened or its language was set. A tab of
  which the board says nothing then says that no engine stands behind what it shows
  (`State.tabCheck?`). A tab that was never checked says nothing. -/
  heard : Bool := false
  /-- The number of leading lines of the text that are as the declaration statuses (`declStatus`)
  describe them. It is their common prefix when they arrived, lowered by each edit, undo and redo,
  and `none` after a reload. A declaration that ends in these lines keeps its mark. A declaration
  below them waits for the next statuses, because an edit above it can change what it means. `none`
  means that no mark is current. -/
  declFresh : Option Nat := none
  /-- The last audit answer (request id, constants). The Comparator caches it for each tab. -/
  audit : Option (Nat × Array UIAuditDecl) := none
  /-- True if the last audit answer came from a fully elaborated file. -/
  auditReady : Bool := true
  /-- Errors of the elaboration of the last audit answer. -/
  auditErrors : Nat := 0
  /-- Why no verdict can rest on the imports of the file, from the last audit answer. -/
  auditGap? : Option String := none
  /-- The files that the import of the engine read (`Engine.LoadedModules.stamp`) and the settings
  of the project that the engine was created with, as one number. It is there from the moment that
  Lake's answer accounts for each of the files until the next import. A tab that is not shown keeps
  it. -/
  importStamp? : Option UInt64 := none
  /-- The buffer lines as last loaded or saved. The first edit (or undo) after a clean state
  records them, and a load or a save that leaves the document with a change to save records them
  at once (`EditorDoc.asLoaded`). An edit, undo or redo that comes back to them clears `dirty`,
  unless the document has another change to save (`Document.unsaved`). The value is `none` when
  they are not known: the document is clean, or the buffer is the only copy of its text (the file
  is gone, or cannot be read). -/
  savedLines : Option (Array String) := none
  /-- The `git diff -U0 HEAD` hunks of the file as last saved. The value `none` means not known yet.
  It is stale when the buffer is dirty, and it is computed again after a save. -/
  gitHunks : Option (Array Hunk) := none
  /-- What the tab shows: text, a side-by-side diff (read-only), the theme editor, the Welcome
  tab, an image, a Markdown preview, a CAD view, a web page. -/
  kind : DocKind := .text
  /-- The theme editor tab's picker state (`kind = .themeEditor`). -/
  themeEd : ThemeEditorState := {}
  /-- The state of a CAD view tab (`kind = .cad src`, `Ideil.UI.RunCad`). -/
  cad : Cad.Pane := {}
  /-- The code actions of (line, edit generation). They are shown only when the two values are those
  of the cursor. -/
  codeActions : Option (Nat × Nat × Array UICodeAction) := none
  /-- The version tag of the text. Each change of the lines of the tab moves it, in the function
  that changes them (`EditorDoc.withText`). Such a change is an edit, undo, redo, a reload from the
  disk, a restored recovery copy, or Replace in Files. This applies to the active tab and each other
  tab. What an engine says is said of one tag (`DocVerdict`), and it counts for the tab only when
  that is its tag. -/
  editGen : Nat := 0
  /-- The records of the automatic code-action requests (debounce, in flight). -/
  caTrack : CodeActionTrack := {}
  /-- The outline (sidebar section, breadcrumbs) from the last symbol answer for this tab. -/
  symbols : Array UISymbol := #[]
  /-- The automatic symbols request: (request id, `editGen` it was asked for, when, ms). -/
  symbolsAsk : Option (Nat × Nat × Nat) := none
  /-- The `editGen` the cached `symbols` were answered for. -/
  symbolsGot : Option Nat := none
  /-- The disk mtime that the "changed on disk" notice was shown for (one time each). -/
  diskNoticed : Option (Nat × Nat) := none
  /-- The last read of the file of the tab after it changed on disk failed, for this reason.
  Examples are not UTF-8, too large, or a folder in its place. The tab kept its text, which is not
  the text of the file now. Thus the tab counts as modified, and a save asks before it overwrites
  the file. The value is `none` after the tab is loaded again, reverted or saved. A check mark of
  the saved file is not current when this is set. -/
  reloadFailed : Option String := none
  /-- A File > New File buffer (`untitled-N.lean`): Save asks for a path first. -/
  untitled : Bool := false
  /-- Restored from a recovery copy at start: the notice of the tab (from when, and what changed on
  disk after that). It shows on the tab when the tab has unsaved changes, and it is dropped on save.
  -/
  restored : Option String := none
  /-- The workspace rule controls the `readOnly` of this tab (`State.setWorkspace`). A clean tab
  outside the root became read-only (writable again in a later root). A modified tab stays writable
  until `markSaved` applies the rule again. -/
  roByWorkspace : Bool := false
  /-- An image tab's zoom (`kind = .image _`). -/
  img : ImageView := {}
  /-- The language of the tab (`EditorDoc.withLang` at open or Save As, `Change Language Mode`). It
  controls highlighting, engine, abbreviations and outline. -/
  lang : Ideil.Lang.Lang := .lean
  /-- A Markdown preview tab's source file (`kind = .markdown src`). -/
  previewOf : Option System.FilePath := none
  /-- A Markdown preview tab's rendering (`Ideil/UI/RunMarkdown.lean`). -/
  md : MarkdownView := {}
  /-- The `[Save]` of the Close Tab dialog: close this tab after its save completed
  (`State.closeAfterSaved`). It is cleared when the save is canceled (`State.clearCloseAfterSave`).
  -/
  closeAfterSave : Bool := false
  /-- True if `symbols` is the syntactic outline (`Outline.symbols .lean`, `RunChrome.kick`), shown
  until a non-empty engine answer replaces it (`RunNav`). -/
  symbolsSyn : Bool := false
  /-- The `editGen` the syntactic outline was computed for, and when (ms). -/
  symbolsSynAt : Option (Nat × Nat) := none
  /-- The syntactic outline of a large file that a task computes now (`AppJob.leanOutline`). It has
  the number of the job (`State.nextJob`, which its answer names), and when it was asked for (ms).
  -/
  symbolsSynJob : Option (Nat × Nat) := none
  /-- The catch-up of the lexer that a task computes now (`AppJob.lexAhead`). It has the number of
  the job (`State.nextJob`, which its answer names), and when it was asked for (ms). -/
  lexAhead? : Option (Nat × Nat) := none
  /-- The engine outline of a large file that a task merges now with the syntactic outline
  (`AppJob.outlineMerge`). It is the number of the job (`State.nextJob`, which its answer names). -/
  outlineMerge? : Option Nat := none
  /-- The symbols around the cursor (`enclosingSyms`) and the index of the innermost one into
  `symbols` (`currentSymIdx?`), for (cursor, a fingerprint of `symbols`). `prepareFrame` refreshes
  them one time in each frame. Thus the breadcrumbs, the outline section and the targets do not
  search the symbols each time that they ask. -/
  encCache : Option (Pos × UInt64 × Array UISymbol × Option Nat) := none
  /-- The math spans of the tab (`State.prepareFrame`, the input of the display map). -/
  math : Ideil.Lang.MathScan.Cache := {}
  /-- The display column that up and down keep with the math preview on, for the caret position that
  the last vertical move left. Any other change of the caret makes it stale. -/
  goalDisp : Option (Pos × Nat) := none
  /-- The bidirectional and invisible characters of the text, as of the last
  `State.prepareFrame` (the tab's Problems row, `State.problems`). -/
  invisible : Ideil.Core.Invisible.Scan := {}
  /-- What the tab hides: its closed folds, or its rows in the CAD layout. -/
  fold : Folding := {}
deriving Inhabited

/-- Identity used by a write or an external comparison. -/
def EditorDoc.fileKey (d : EditorDoc) : Document.TabKey :=
  ⟨d.uid, d.doc.path, d.incarnation⟩

/-- Physical layout of the active text, including a new buffer with no read acknowledgment. -/
def EditorDoc.layout (d : EditorDoc) : Document.Layout :=
  if let some t := d.savedTab then t.file.current else
  let n := d.buf.lines.size - 1 + d.doc.finalNewline.toNat
  let e := d.looseEnds.getD
    ⟨.uniform (if d.doc.crlf then .crlf else .lf) n, d.doc.finalNewline, d.doc.crlf⟩
  ⟨d.buf.lines, e.finalNewline, e.crlf, e.tags⟩

/-- Mirror the live comparison while keeping the cursor and goal of the editor. -/
def EditorDoc.installTab (d : EditorDoc) (t : Document.SavedTab) : EditorDoc :=
  { d with
    savedTab := some t, looseEnds := none, savedLines := none,
    buf := { d.buf with lines := t.buf.lines },
    doc := { d.doc with
      finalNewline := t.finalNewline, crlf := t.file.current.crlf,
      dirty := t.byteDirty } }

/-- Establish a baseline only from a successful read of the exact text. -/
def EditorDoc.readText (d : EditorDoc) (raw : String) : EditorDoc :=
  let t := Document.SavedTab.load d.fileKey raw true
  let differs := !t.file.saved.baseline.inputAgrees t.file.current
  installTab { d with unreadPath := false, doc := { d.doc with leanDiffers := differs } } t

/-- Preserve the live text and its physical boundaries when the destination changes. -/
def EditorDoc.detachFile (d : EditorDoc) : EditorDoc :=
  { d with
    savedTab := none, looseEnds := some d.layout.endings, savedLines := none,
    unreadPath := false, incarnation := d.incarnation + 1 }

/-- Allocate a tab identity. A copied tab does not inherit a pending write. -/
def EditorDoc.withUid (d : EditorDoc) (uid : Nat) : EditorDoc :=
  { d with uid, savedTab := d.savedTab.map (·.withUid uid) }

/-- `d` with the text `b`: the one way that the lines of an open tab change. The version tag moves
with them (`editGen`). Thus nothing said of the earlier text (a check, code actions, an outline) is
read as said of this text. This is true whichever caller changed it, and if the tab is shown or not.
A change of only the cursor assigns `buf` directly. What the tab hides follows the change
(`Folding.afterText`). -/
def EditorDoc.withText (d : EditorDoc) (b : Buffer) : EditorDoc :=
  { d with buf := b, editGen := d.editGen + 1, fold := d.fold.afterText d.buf.lines b.lines }

/-- The position of the tab as a row of the document (`FoldMap`), without the rows of display math.
It is `scrollLine` in a tab that hides nothing. -/
def EditorDoc.topRow (d : EditorDoc) : Nat :=
  let m := d.fold.map
  if m.isEmpty then d.scrollLine else
  let o := m.owner d.scrollLine
  m.groupRow o + (if o == d.scrollLine then min d.scrollRow (m.groupSize o - 1) else 0)

/-- `d` scrolled to row `r` of the document, and `sub` hundredths of a point below its top. -/
def EditorDoc.atTopRow (d : EditorDoc) (r : Nat) (sub : Nat := 0) : EditorDoc :=
  let (l, k) := d.fold.map.atRow r
  { d with scrollLine := l, scrollRow := k, scrollSub := sub }

/-- The deepest position of the tab: the first row of its last line, or of the closed row that
holds it. With a block below that row (the place of a form), it is the last row of the block. -/
def EditorDoc.lastTopRow (d : EditorDoc) : Nat :=
  let n := d.buf.lineCount
  let m := d.fold.map
  if m.isEmpty then n - min n 1 else
  if d.fold.rows.back?.any (·.blockRows > 0) then m.total n - 1 else m.lineRow (n - min n 1)

/-- `d` pointed again at the file `path` (shown as `displayName`). This is the one way that an open
tab comes to name a different file. Examples are the rename in the Explorer of its file or of a
folder above it, and the first save of an untitled tab.

What an engine said of the file under its old name is not said of this one. The row of the board is
under the old path. Thus the tab has no verdict (`State.verdictOf`) until an engine reports on the
file under its new name. The declaration statuses also go, so no mark, tick or dash of the engine of
the old name stays. The text and its version tag do not change.

The saved image stays as the reference of the tab for unsaved changes. It acknowledges nothing about
the file at `path` (`SavedTab.renamed`), so no check can start until a read of that file gives the
same bytes (`unreadPath`), or a save writes it. -/
def EditorDoc.withPath (d : EditorDoc) (path : System.FilePath) (displayName : String) :
    EditorDoc :=
  let d := if path = d.doc.path then d else
    let moved := { d.detachFile with doc := { d.doc with path } }
    match d.savedTab with
    | none => moved
    | some t => { moved.installTab (t.renamed moved.fileKey) with unreadPath := true }
  { d with doc := { d.doc with path, displayName },
           declStatus := none, declFresh := none, progressLine := none }

/-- True if verdict `v` (what the board says of this tab, `State.verdictOf`) holds a statement of a
running engine. The engine stated that it finished the text of this tab as it is now
(`DocVerdict.finishedAt` for `editGen`). There is also no line of a check in progress. -/
def EditorDoc.checked (d : EditorDoc) (v : DocVerdict) : Bool :=
  d.progressLine.isNone && v.finishedAt d.editGen

/-- The publication and live edit a saved-file check describes. -/
structure CheckSource where
  /-- The tab, destination and incarnation of the read. -/
  key : Document.TabKey
  /-- The last completed write in this incarnation. -/
  serial : Nat
  /-- The edit handed to the engine. -/
  gen : Nat
deriving BEq

/-- A new check needs an acknowledged image and the same input on disk and in the engine.
Reads and publications cache the result of `Baseline.inputAgrees` in `leanDiffers`. A clean
layout has the same bytes, and showing the last boundary leaves the LF projection unchanged.
A live engine verdict for this source is an independent requirement. -/
def EditorDoc.checkSource? (d : EditorDoc) : Option CheckSource := do
  let t ← d.savedTab
  guard (Document.SavedTab.settledClean d.savedTab && t.key == d.fileKey &&
    !d.doc.dirty && !d.doc.leanDiffers && d.doc.loadError.isNone && d.reloadFailed.isNone &&
    d.conflictFound.isNone && !d.overwriteArmed && !d.untitled && d.diskNoticed.isNone &&
    d.doc.finalNewline == t.finalNewline && sameLines d.buf.lines t.buf.lines)
  return ⟨t.key, t.serial, d.editGen⟩

/-- True if the acceptance of a second checker can be shown for this tab under verdict `v`. This is
the rule of the tick (`DocVerdict.recheckAccepted`) for the text as it is now, with no line of a
check in progress. It is the one predicate behind these items:

* the double tick of the tab (`State.tabCheck?`);
* the tick next to a declaration (`EditorDoc.declKernel`);
* the check item of the status bar (`checkShown`);
* their hovers. -/
def EditorDoc.recheckAccepted (d : EditorDoc) (v : DocVerdict) : Bool :=
  d.progressLine.isNone && v.recheckAccepted d.editGen d.checkSource?.isNone

/-- True if the acceptance by the re-check of what it judged can be shown for this tab under verdict
`v`. This is the rule of the judged part (`DocVerdict.judgedAccepted`) for the text as it is now,
with no line of a check in progress. It is behind the tick next to a declaration
(`EditorDoc.declKernel`). It is also behind the words and counts of a file that the re-check judged
in part (`TabCheck.partlyJudged`, the check item of the bar). `recheckAccepted` implies it. -/
def EditorDoc.judgedAccepted (d : EditorDoc) (v : DocVerdict) : Bool :=
  d.progressLine.isNone && v.judgedAccepted d.editGen d.checkSource?.isNone

/-- True if the tab has complete declaration statuses for the engine run that verdict `v` names
(`UIDeclStatuses.run?` against `DocVerdict.run`, both known). They are also of the text as it is now
(`UIDeclStatuses.gen?`). -/
def EditorDoc.declCurrent (d : EditorDoc) (v : DocVerdict) : Bool :=
  match d.declStatus, v.run with
  | some ds, some r => ds.complete && ds.gen? == some d.editGen && ds.run? == some r
  | _, _ => false

/-- What a second checker says of declaration `x` of this tab under verdict `v`, as the gutter and a
press on its mark show it. A rejection, and a run that is still in flight, are shown as the bridge
merged them (`UIDeclStatus.kernel`). An acceptance is decided here, by the rule of the document
itself, and never by the merged state alone.

Under the rule of the judged part (`judgedAccepted`), for current statuses (`declCurrent`):

* `notJudged`: a declaration that holds an item that the re-check does not judge
  (`UIDeclStatus.unjudged`: an `unsafe` constant, a `partial` body, an `example`);
* `verified`: a declaration whose constants all went into the export and were accepted;
* else `notRun`.

Thus a tick next to a declaration means that all that it introduced was judged and accepted. The
gutter never shows an acceptance that the words of the tab do not state. -/
def EditorDoc.declKernel (d : EditorDoc) (v : DocVerdict) (x : UIDeclStatus) : UIKernelState :=
  match x.kernel with
  | .failed => .failed
  | .fileRejected => .fileRejected
  | .pending => .pending
  | _ =>
    if !d.declCurrent v || !d.judgedAccepted v then .notRun
    else if !x.unjudged.isEmpty then .notJudged
    else if x.kernel == .verified && !x.constants.isEmpty then .verified
    else .notRun

/-- `d` as a tab whose buffer is the text of its file as the editor shows it: after a load, a
reload or a save. The lines of the buffer are recorded as the saved lines when the document has a
change to save all the same (Lean reads the file as a different text, `Document.leanDiffers`), so
that a later edit is compared with them (`State.dirtyAfter`, `EditorDoc.holdsChange`). A clean
document records them at its first edit. -/
def EditorDoc.asLoaded (d : EditorDoc) : EditorDoc :=
  { d with savedLines := if d.doc.dirty then some d.buf.lines else none }

/-- True if `d` holds a change of the user or of a recovery copy, which its file does not hold:
its lines are not the saved lines, or its final newline or its end-of-line sequence is not that of
its file. Different parts can give the same text on a save. For example, an empty last line can
give the same text as a final newline (`Document.encode`). A document that is
unsaved only because Lean reads its file as a different text (`Document.leanDiffers`) holds no
such change: its buffer is the text of its file as the editor shows it. Saved lines that are not
known count as a change, as does a document that is unsaved for any other reason.

Recovery uses this function: only a tab that holds a change gets a copy, and only such a tab
refuses the copy of an earlier session (`State.restoreTab`). The lines are compared only for a
document with `leanDiffers`, and only when they are not the same array (`sameLines`). -/
def EditorDoc.holdsChange (d : EditorDoc) : Bool :=
  if let some t := d.savedTab then t.byteDirty else
  d.doc.dirty && (!d.doc.leanDiffers || d.doc.finalNewline != d.doc.savedFinalNewline ||
    d.doc.crlf != d.doc.savedCrlf ||
    match d.savedLines with
    | some sv => !Ideil.Core.sameLines sv d.buf.lines
    | none => true)

/-- True if the tab has no file behind it. This is the `untitled-N.lean` of File > New File
(`untitled`). It can also be the placeholder `untitled.lean` left when the last tab closes (the
default `EditorDoc`, never loaded from disk). Such a tab has no directory. It is not resolved
against the cwd of the process (breadcrumbs, the pick start), and the workspace rule leaves it
writable. -/
def EditorDoc.isUntitled (d : EditorDoc) : Bool :=
  d.untitled || (d.kind == .text && !d.doc.existed && d.doc.path.toString == "untitled.lean")

/-- An editor group that does not have the focus: its tabs and its active index (`State.other?`).
`State.docs`/`active` are always those of the focused group. -/
structure EditorGroup where
  /-- The group's tabs (never empty). -/
  docs : Array EditorDoc := #[{}]
  /-- The index of its active tab in `docs`. -/
  active : Nat := 0
  /-- The group's pixel tab strip scroll (`State.tabScrollPx?`). -/
  tabScrollPx? : Option (Nat × Nat) := none
deriving Inhabited

end Ideil.UI
