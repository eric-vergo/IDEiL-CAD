/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.RunCore
import Ideil.UI.RunPanel
import Ideil.UI.RunInfoview
import Ideil.UI.CodeActions
import Ideil.UI.RunDocs
import Ideil.UI.RunScratch
import Ideil.UI.Outline
import Ideil.UI.MathView
import Ideil.UI.FileTree
import Ideil.UI.Panel

/-!
# Navigation through the engine

The reducer side of these features:

* go to definition (F12, Ctrl-], Ctrl-click);
* hover peek (F4, Ctrl-K Ctrl-I, the mouse at rest in the GUI);
* references (Shift-F12) and rename (F2);
* the outline (Ctrl-T, `@` in quick open);
* the completion popup (Ctrl-Space, automatic start).

Back and forward are in `RunPanel`.

The flow:

1. A command puts a `NavRequest` (with a new id) into `State.navReq?`.
2. The bridge sees it in its next `poll`, runs it on the engine in a background task, and returns
   the answer in an `EngineUpdate` field.
3. `applyEngineUpdate` puts the answer in the queue `navInbox`.
4. The next `.tick` (`navTick`) handles it, so it can emit commands (`Cmd.openFile`).

An answer whose id is not the id of the latest request is removed. A request that the engine cannot
answer gets an empty answer and the message of the engine. This occurs with the external engine. The
feature is one that the language server of the project does not have, or that only IDEiL's own
engine has.

The hooks in `Ideil/UI/Update.lean` are these:

* `navPopupKey` (completion and hover keys, first in the Esc stack);
* `navAfterKey` (popups follow edits and movements, and automatic completion);
* `navMouse` (Ctrl-click, the mouse at rest) and `navTick`;
* `kickSymbols` (the `@` of quick open), and `pickAccepted?` for the input box of rename.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace State

/-! ### Requests -/

/-- Puts a new request for the engine (the bridge starts it on its next poll). `audit` is the number
of the audit that asks. -/
def navRequest (s : State) (kind : NavKind) (pos : Pos := s.buf.cur) (auto : Bool := false)
    (audit : Nat := 0) : State :=
  { s with navReq? := some { id := s.navNextId, kind, pos, path := s.doc.path, auto, audit },
           navNextId := s.navNextId + 1 }

/-- The id of the latest request (0 if there is none). -/
def navReqId (s : State) : Nat := (s.navReq?.map (·.id)).getD 0

/-- Asks for completions at the cursor. `auto` means that the request comes from typed text, not
from Ctrl-Space. -/
def requestCompletion (s : State) (auto : Bool) : State :=
  let start := Completion.prefixStartAt s.buf s.buf.cur
  let id := s.navNextId
  { s.navRequest .completion (auto := auto) with completionPending? := some (id, start) }

/-- True if the character before `p` is in a comment, docstring, string or char literal (from the
lexer). -/
def inCommentOrString (s : State) (p : Pos) : Bool :=
  if p.col == 0 then false else
  let hl := s.cur.hl.near s.buf.lines p.line
  let (sp, _) := Ideil.Lang.Lex.scanLine (hl.startOfLean p.line) (s.buf.getLine p.line)
  let c := p.col - 1
  sp.any fun x => x.start ≤ c && c < x.stop &&
    (x.kind == .comment || x.kind == .docComment || x.kind == .string || x.kind == .char)

/-- True if there is an identifier under `p`: a word of identifier characters that does not start
with a digit, outside comments, docstrings and strings. -/
def identAt (s : State) (p : Pos) : Bool :=
  match s.buf.identWordAt? p with
  | some (a, _) =>
    let text := s.buf.getLine p.line
    !s.inCommentOrString ⟨p.line, a + 1⟩ && !keywordAt s p.line a text
  | none => false

where
  /-- True if the word at the position is a keyword (`def`, `by`), or a tactic (`constructor`,
  `exact`) with the semantic tokens of the engine. Such a word is not a symbol. Go to Definition,
  Hover and Rename do not apply to it. -/
  keywordAt (s : State) (line col : Nat) (text : String) : Bool :=
    let hl := s.cur.hl.near s.buf.lines line
    let sp := (Ideil.Lang.Lex.scanLine (hl.startOfLean line) text).1
    let sp := match s.cur.semTokens with
      | some t => Ideil.Lang.Lex.overlay sp (t.forLine s.buf.lines.size line text)
      | none => sp
    let k := Ideil.Lang.Lex.kindAt sp col
    k == .keyword || k == .sorry

/-- True if automatic completion is permitted: a writable file, not in a comment or string. -/
def autoCompleteOk (s : State) : Bool :=
  !s.readOnly && !s.inCommentOrString s.buf.cur

/-- After a typed character, a `.` immediately after an identifier, or the second character of an
identifier component, asks for completions. This does not occur when a popup or request is already
there. -/
def autoTrigger (s : State) (ch : Char) : State :=
  if s.completion?.isSome || s.completionPending?.isSome || !s.autoCompleteOk then s else
  let p := s.buf.cur
  -- the two codepoints before the cursor only
  let before := Text.window (s.buf.getLine p.line) (p.col - min p.col 2) (min p.col 2) s.buf.hint
  if ch == '.' then
    match (before.dropEnd 1).back? with
    | some prev => if Completion.isIdChar prev then s.requestCompletion true else s
    | none => s
  else if Completion.isIdChar ch then
    let st := Completion.prefixStartAt s.buf p
    let word := (Text.window (s.buf.getLine p.line) st.col (p.col - st.col) s.buf.hint).toList
    if word.length == 2 && !(word.headD ' ').isDigit then s.requestCompletion true else s
  else s

/-! ### Outline -/

/-- The quick pick rows of the outline: one for each symbol, indented by depth. -/
def symbolItems (ss : Array UISymbol) : Array PickItem :=
  ss.map fun x =>
    { label := String.ofList (List.replicate (2 * x.depth) ' ') ++ x.name,
      detail := if x.kind == "declaration" then "" else x.kind, action := .jump x.selection.1 }

/-- What a tab shows for a non-empty engine outline `ss` (answer `id`). For a Lean tab, these are
the rows of the engine, and the declarations that only the syntactic scanner finds
(`Outline.mergeLean`). Examples are declarations inside `mutual`, and the `lemma` of Mathlib. Thus
nothing that the user already saw goes away. The scanner rows are the shown syntactic outline when
it is for the current text, and otherwise a new scan. An answer to a request for an older text
(`symbolsAsk`) is matched by name only. -/
def engineOutline (d : EditorDoc) (id : Nat) (ss : Array UISymbol) : Array UISymbol :=
  if d.lang != .lean then ss else
  let (syn?, current) := engineOutlineArgs d id
  Outline.engineMerge ss syn? current d.buf.lines

where
  /-- The scanner rows when the shown outline is the syntactic outline of this text, and `true` if
  answer `id` is for this text. An answer to a request for an older text is matched by name only. -/
  engineOutlineArgs (d : EditorDoc) (id : Nat) : Option (Array UISymbol) × Bool :=
    let syn? := if d.symbolsSyn && (d.symbolsSynAt.map (·.1)) == some d.editGen then some d.symbols
      else none
    let current := match d.symbolsAsk with
      | some (i, g, _) => i != id || g == d.editGen
      | none => true
    (syn?, current)

/-- The outline rows of the quick pick after the outline of the active tab changed to `syms`. `ss`
is the answer of the engine, which is empty when it had none.

* An empty answer keeps the syntactic outline with which the box opened.
* The same rows again keep the selection (the preselection of the breadcrumb). -/
def outlinePick (s : State) (ss syms : Array UISymbol) : State :=
  match s.overlay with
  | some (.quickPick q) =>
    if q.effMode != .symbols then s else
    let items := if ss.isEmpty && !q.symbols.isEmpty then
      q.symbols else symbolItems (if ss.isEmpty then ss else syms)
    let same := q.symbols.map (·.label) == items.map (·.label)
    let q' := { q with symbols := items, symbolsLoading := false }.refresh
    let q' := if same then { q' with sel := q.sel, scroll := q.scroll } else q'
    { s with overlay := some (.quickPick q') }
  | _ => s

/-- The merged outline `syms` of a large file arrived for job `job` (`AppMsg.outlineMerge`, asked
for by the tab of `path`).

* The tab that asked for it with that job shows it, whatever its path is now. Another tab of the
  same path never shows it, because a job number is never given two times.
* An answer for an older text is shown as an older engine answer is, and the next kick anchors it
  again.
* The quick pick also shows it, when it lists the outline of that tab.

An answer that nothing waits for is removed. -/
def outlineMergeAnswer (s : State) (_path : System.FilePath) (job : Nat)
    (syms : Array UISymbol) : State :=
  let waits (d : EditorDoc) := d.outlineMerge? == some job
  let active := waits s.cur
  let s := s.mapAllDocs fun d =>
    if !waits d then d else
    { d with symbols := syms, symbolsSyn := false, outlineMerge? := none }
  if active then s.outlinePick syms syms else s

/-- The open quick pick shows symbols that were not asked for yet: this asks for them. -/
def kickSymbols (s : State) : State :=
  match s.overlay with
  | some (.quickPick q) =>
    if q.effMode == .symbols && q.symbols.isEmpty && !q.symbolsLoading then
      -- a Lean tab whose outline was never shown (the terminal without the side bar
      -- or breadcrumbs) gets the syntactic scan now, so an engine whose header failed (an empty
      -- answer) still leaves the scanner's symbols in the box
      let now := s.nowMs
      let syn (d : EditorDoc) : EditorDoc :=
        { d with symbols := Outline.symbols .lean d.buf.lines, symbolsSyn := true,
                 symbolsSynAt := some (d.editGen, now) }
      let s := if s.cur.lang == .lean && s.cur.symbols.isEmpty then s.modifyDoc syn else s
      -- the tab's outline (the syntactic one until the engine answered) shows at once
      { s.navRequest .symbols with
          overlay := some
            (.quickPick
              { q with symbolsLoading := true, symbols := symbolItems s.cur.symbols }.refresh) }
    else s
  | _ => s

/-- Ctrl-T: quick open in `@` mode, with the symbols requested. -/
def openOutline (s : State) : State := (s.openQuickPick .files true "@").kickSymbols

/-! ### Rename -/

/-- The prompt says that rename only edits this file. -/
def renamePrompt : String := "Rename in this file to (Enter renames, Esc cancels)"

/-- The message for Rename Symbol on a keyword, a number, a comment or a string. -/
def renameNothingMsg : String := "Nothing to rename here"

/-- The end of a references or rename message when IDEiL counts the other files. -/
def mentionsPending : String := "other files: counting…"

/-- The job that completes message `msg` with the other files that mention `name`. There is no job
without a workspace root or a name. -/
def mentionsJob (s : State) (name msg : String) : Array Cmd :=
  if s.tree.root.toString.isEmpty || name.isEmpty then #[]
  else #[.io (.countMentions s.tree.root name (Path.absOf s.doc.path s.tree.cwd) msg)]

/-- The message after the count is in: `… in this file; 2 other files mention chi4: Find in Files`
or `…; no other file mentions it`. -/
def mentionsText (msg name : String) (n : Nat) : String :=
  let tail := if n == 0 then "no other file mentions it"
    else
      s!"{n} other file{if n == 1 then "" else "s"} \
        mention{if n == 1 then "s" else ""} {name}: Find in Files"
  msg.replace mentionsPending tail

/-- `n` and the noun, plural unless `n = 1` (`1 file`, `3 files`). -/
def countOf (n : Nat) (noun : String) : String :=
  s!"{n} {noun}{if n == 1 then "" else "s"}"

/-- The message of a references answer with `n` rows in this file, and the rows `o` of the built
modules (`o.indexed`). This is `12 references in 4 files (Enter jumps)`, or
`3 references in this file (Enter jumps); no other built module uses Foo.bar`. Then come the other
files edited after their build, and the modules of the workspace that are not built, if there are
any. -/
def projectRefsText (n : Nat) (o : UIProjectRefs) : String :=
  let files := (o.rows.foldl (init := (#[] : Array System.FilePath)) fun acc r =>
    if acc.contains r.path then acc else acc.push r.path)
  let staleFiles := (o.rows.filter (·.stale)).foldl (init := (#[] : Array System.FilePath))
    fun acc r => if acc.contains r.path then acc else acc.push r.path
  let base := if o.rows.isEmpty then
      s!"{countOf n "reference"} in this file (Enter jumps); no other built module uses {o.name}"
    else
      s!"{countOf (n + o.rows.size) "reference"} in \
        {countOf (files.size + (if n > 0 then 1 else 0)) "file"} (Enter jumps)"
  let stale := if staleFiles.isEmpty then ""
    else s!"; {countOf staleFiles.size "file"} edited since the build (lines may have moved)"
  let unbuilt := if o.unbuilt == 0 then ""
    else s!"; {countOf o.unbuilt "module"} not built (their uses are missing)"
  base ++ stale ++ unbuilt

/-- Opens the input box, pre-filled with the identifier under the cursor. On Enter
(`pickAccepted?`), it asks the engine for the edits. -/
def renameCmd (s : State) : State × Array Cmd :=
  match s.pickAccepted? with
  | some name =>
    let s := { s with pickAccepted? := none }
    let name := name.trimAscii.toString
    if name.isEmpty then s.say "Rename cancelled: empty name"
    else (s.navRequest (.rename name), #[])
  | none =>
    -- refuse before asking for a name when no engine can answer
    if s.readOnly then s.say "No engine for this file (read-only)" else
    let p := s.buf.cur
    let (a, b) := s.buf.wordAt p
    let w := s.buf.textRange ⟨p.line, a⟩ ⟨p.line, b⟩
    if w.isEmpty || !w.all Completion.isIdChar then
      s.say "Nothing to rename at the cursor" else
    -- a keyword (`theorem`, `by`), a tactic (semantic tokens), a
    -- number, a word in a comment or string is not a symbol (the context menu's `identAt` rule)
    if !s.identAt p then s.say renameNothingMsg
    else
      ((s.openQuickPick (.input renamePrompt fun _ => some .rename) (query := w)).withInputRow
        "[Rename]", #[])

/-! ### Answers -/

/-- Jumps to a definition target: in this file, or `Cmd.openFile` at the name (read-only outside the
workspace). Records the place for Go Back. -/
def gotoLocation (s : State) (l : UILocation) : State × Array Cmd :=
  if l.path.toString.isEmpty then
    s.say s!"Definition is in module {l.module?.getD "?"} (source not found)"
  else
    let s := s.pushNav
    if l.path == s.doc.path then ({ s.setCursorAt l.selection.1 with focus := .editor }, #[])
    else ({ s with focus := .editor }, #[.openFile l.path l.readOnly (some l.selection.1)])

/-- A goal-term hover as the hover box shows it: `name : type` (bold), `(kind)` and where a constant
is defined, then the docstring. -/
def goalTermHoverText (h : UIGoalTermHover) : UIHover :=
  let sig := match h.name? with
    | some n => if h.typeText.isEmpty then n else s!"{n} : {h.typeText}"
    | none => h.typeText
  let defLine := match h.defOf? with
    | some l =>
      let file := if l.path.toString.isEmpty then (l.module?.getD "?") ++ " (source not found)"
        else s!"{(l.path.fileName).getD l.path.toString}:{l.selection.1.line + 1}"
      s!"({h.kind}) defined in {file}{match l.module? with | some m => s!" ({m})" | none => ""}"
    | none => s!"({h.kind})"
  let doc := match h.doc? with
    | some d => if d.trimAscii.isEmpty then defLine else defLine ++ "\n" ++ d.trimAscii.toString
    | none => defLine
  { signature := sig, doc }

/-- Handles one engine answer. An answer that is not for the latest request is removed. -/
def handleAnswer (s : State) (a : NavAnswer) : State × Array Cmd :=
  let req := s.navReq?
  let latest (id : Nat) := req.any (·.id == id)
  let auto := req.any (·.auto)
  match a with
  | .hover id h =>
    if !latest id then (s, #[]) else
    match h, req with
    | some h, some r =>
      if !r.auto && s.buf.cur != r.pos then (s, #[]) else
      -- `gotoAnchor`: the box's `Go to Definition` row asks for the definition at `r.pos`
      ({ s with hover? := some
                  { Hover.ofAnswer h r.pos r.auto (layout s).text.w with gotoAnchor := true } },
                  #[])
    | _, _ => (if auto then s else s.withMessage "No hover information", #[])
  | .definitions id ls =>
    if !latest id then (s, #[]) else
    if h : ls.size = 1 then s.gotoLocation ls[0]
    else if ls.isEmpty then s.say "No definition found"
    else
      let items := ls.map fun l =>
        let name := (l.path.fileName).getD l.path.toString
        { label := s!"{name}:{l.selection.1.line + 1}:{l.selection.1.col + 1}",
          detail := l.module?.getD "",
          action := if l.path.toString.isEmpty then .none
            else if l.path == s.doc.path then .jump l.selection.1
            else .openAt l.path l.selection.1 l.readOnly : PickItem }
      -- a plain filterable list (the `symbols` mode, as the outline)
      let q := ({ mode := .symbols, symbols := items } : QuickPickState).refresh
      ({ s with overlay := some (.quickPick q) }, #[])
  | .completions id items =>
    match s.completionPending? with
    | some (pid, start) =>
      if pid != id then (s, #[]) else
      let s := { s with completionPending? := none }
      match CompletionState.make items start s.buf with
      | some c => ({ s with completion? := some c }, #[])
      | none =>
        let explicit := latest id && !auto
        (if explicit && items.isEmpty then s.withMessage "No completions" else s, #[])
    | none => (s, #[])
  | .references id rs others =>
    -- the bridge keeps a references request until the file is checked, while automatic
    -- requests (outline, code actions) take the slot: the latest references request counts
    if !latest id && id != s.refsReqId then (s, #[]) else
    if rs.isEmpty && others.rows.isEmpty then s.say "No references found" else
    -- the whole line: the position's column counts from its start (the rows trim the
    -- indentation when they draw it, keeping the highlight on the name)
    let rows := rs.map fun (a, _) => (s.doc.path, a, s.buf.getLine a.line)
    let n := rs.size
    if others.indexed then
      -- the other built modules' uses, from their `.ilean` files, after this file's rows
      let ents := others.rows.map fun r =>
        ({ path := r.path, pos := r.pos, text := r.text, stale := r.stale,
           readOnly := r.readOnly } : RefEntry)
      let s := { s with panel := s.panel.setReferences rows ents,
                        build := { s.build with visible := true }, focus := .panel,
                        message := projectRefsText n others }
      (s.normalizeFocus, #[]) else
    -- only this file's references; the other files that mention the name are counted
    let name := match rs[0]? with | some (a, b) => s.buf.textRange a b | none => ""
    let base := s!"{n} reference{if n == 1 then "" else "s"} in this file (Enter jumps)"
    let job := s.mentionsJob name s!"{base}; {mentionsPending}"
    let s :=
      { s with panel := s.panel.setReferences rows, build := { s.build with visible := true },
                      focus := .panel,
                        message := if job.isEmpty then base else s!"{base}; {mentionsPending}" }
    (s.normalizeFocus, job)
  | .renameEdits id es =>
    if !latest id then (s, #[]) else
    match es with
    | none => s.say "Cannot rename: defined in another file"
    | some es =>
      -- an engine that cannot rename said so with the answer (`Rename is not available …`,
      -- `Rename is off …`): that message stays
      if es.isEmpty then
        if s.message.startsWith "Rename is " then (s, #[]) else s.say "Nothing to rename" else
      let cur := s.buf.cur
      let old := match es[0]? with | some e => s.buf.textRange e.start e.stop | none => ""
      match s.tryRanges es (some cur) with
      | .error why => s.say s!"Not renamed: {why}"
      | .ok (s', cs) =>
      let n := es.size
      -- never claims the project: the other files still using the old name are counted
      let base := s!"Renamed {n} occurrence{if n == 1 then "" else "s"} in this file only"
      let job := s'.mentionsJob old s!"{base}; {mentionsPending}"
      (s'.withMessage (if job.isEmpty then base else s!"{base}; {mentionsPending}"), cs ++ job)
  | .goalHover id h =>
    if !latest id then (s, #[]) else
    let jump := match req with
      | some { kind := .goalHover _ _ _ _ j, .. } => j
      | _ => false
    match h with
    | none => (if auto then s else s.withMessage "No hover information", #[])
    | some h =>
      if jump then
        match h.defOf? with
        | some l => s.gotoLocation l
        | none => s.say s!"No definition for {h.name?.getD h.kind}"
      else
        let hs := Hover.ofAnswer (goalTermHoverText h) s.buf.cur auto
        -- a known location gives the box its `Go to Definition` row
        ({ s with hover? := some { hs with infoAt? := s.goalHoverAnchor?, defOf? := h.defOf? } },
          #[])
  | .codeActions id cas => (s.codeActionsAnswer id cas, #[])
  | .docs id loc? name => if !latest id then (s, #[]) else s.docsAnswer loc? name
  | .scratch id ds => s.scratchAnswer id ds
  | .symbols id ss =>
    -- cache for the outline section and the breadcrumbs
    let mine := latest id || s.cur.symbolsAsk.any (·.1 == id)
    let d := s.cur
    -- a large Lean file's merge with the scanner's rows (a scan of the whole file) runs in a task
    -- (`AppJob.outlineMerge`); the rows shown stay until it answers
    if mine && !ss.isEmpty && d.lang == .lean && Outline.isBig d.buf.lines then
      let (syn?, current) := engineOutline.engineOutlineArgs d id
      let (s, job) := s.nextJob
      let s := s.modifyDoc fun d =>
        { d with symbolsGot := some d.editGen, outlineMerge? := some job }
      (s, #[.io (.outlineMerge d.doc.path d.editGen job ss syn? current d.buf.lines)])
    else
    let s := if mine then
        -- none yet (elaborating): asked again; an answer replaces the syntactic outline
        -- (`engineOutline` merges them)
        s.modifyDoc fun d => if ss.isEmpty then
          d else
            { d with symbols := engineOutline d id ss, symbolsGot := some d.editGen,
                     symbolsSyn := false } else s
    if !latest id then (s, #[]) else
    -- a non-empty answer lists the merged outline stored just above
    (s.outlinePick ss s.cur.symbols, #[])

/-! ### Mouse (GUI) -/

/-- How long the mouse must rest on an identifier before the GUI asks for its hover. This is the
rule:

* only motion events (`.drag` with no button) start the clock;
* a moved mouse closes a hover that the mouse opened, and starts the clock again;
* any press cancels it.

The terminal reports no motion without a button, so this never occurs in the TUI. -/
def hoverRestMs : Nat := 600

/-- The buffer position under screen cell (col, row), when it is on text. -/
def bufPosAt (s : State) (col row : Nat) : Option Pos :=
  let l := layout s
  -- (the row after the text area an editor scrolled by part of a row shows, `textRowOf`, too)
  if l.hit col row != some .text && !s.onRowAfterText col row then none else
  -- math preview: rows and columns through the display map (a block row is no text position)
  match (s.viewRows (l.text.h + 1)).rowAt (row - l.text.y) with
  | some (line, .text) =>
    let c := (s.lineMap line).toBuffer (col - l.text.x) 0
    if c ≥ (s.buf.getLine line).length then none else some ⟨line, c⟩
  | _ => none

/-! ### The popups' rectangles and their mouse -/

/-- The screen cell of buffer position `p` in the text area, when it is visible. -/
def _root_.Ideil.UI.cellOf (s : State) (l : Layout) (p : Pos) : Option (Nat × Nat) :=
  match s.editorCellOff? l.text.h p with
  | some (cx, ry) => if cx ≥ l.text.w then none else some (l.text.x + cx, l.text.y + ry)
  | none => none

/-- The rectangle of the hover box (empty when its anchor is not visible). It has one more row for
the `Go to Definition` link when there is one. -/
def _root_.Ideil.UI.hoverRect (s : State) (l : Layout) (h : HoverState) : Rect :=
  let rows := max h.lines.size 1 + (if h.hasLink then 1 else 0)
  -- the link row needs its width
  let bw := if h.hasLink then
    min Hover.maxCols (max (Hover.boxWidth h.lines) (HoverState.linkText.length + 2)) else
      Hover.boxWidth h.lines
  match h.infoAt? with
  | some (i, c) =>
    -- a goal-term hover hangs from its infoview row (hidden when the row scrolled away),
    -- inside the infoview and the text area to its left
    let rc := l.infoview
    if rc.isEmpty || rc.h < 2 then {} else
    let st := s.infoState
    let first := 1 + min st.scroll (st.maxScroll s.infoWidth (rc.h - 1))
    if i < first || i ≥ first + (rc.h - 1) then {} else
    let y := rc.y + 1 + (i - first)
    let left := min l.text.x rc.x
    let area : Rect := ⟨left, rc.y, rc.x + rc.w - left, rc.h⟩
    Hover.place area (rc.x + 1 + c) y bw rows
  | none =>
  match cellOf s l h.anchor with
  | some (x, y) => Hover.place l.text x y bw rows
  | none => {}

/-- The rectangle of the completion popup, anchored at the start of the word for the completion. -/
def _root_.Ideil.UI.completionRect (s : State) (l : Layout) (c : CompletionState) : Rect :=
  match cellOf s l c.prefixStart with
  | some (x, y) => Hover.place l.text x y Completion.width (max c.rows 1)
  | none => {}

/-- The link row of the hover box runs. IDEiL jumps to a known location, or otherwise asks for the
definition of the identifier at the anchor. -/
def hoverLinkRun (s : State) (h : HoverState) : State × Array Cmd :=
  let s := { s with hover? := none, mouseRest? := none }
  match h.defOf? with
  | some l => s.gotoLocation l
  | none =>
    ({ (s.setCursorAt h.anchor).navRequest .definition with focus := .editor }.ensureVisible, #[])

private def acceptEdit (s : State) (c : CompletionState) (b : Buffer) : State × Array Cmd :=
  let text := c.selected?.map fun it => it.insertText?.getD it.label
  let ends := s.insertedEnds (text.getD "")
  let cuts := if ends.size == 0 then [] else
    (s.cur.layout.selection s.buf.cur.line s.buf.cur.line ends).toList
  { s with completion? := none }.atCaret (·.edit (fun _ => b) .other (some cuts))

/-- Accepts completion row `k` (it first selects the item of the row), as Tab does. -/
def completionAcceptRow (s : State) (c : CompletionState) (k : Nat) : State × Array Cmd :=
  let c := { c with sel := min k (c.filtered.size - min c.filtered.size 1), navigated := true }
  match c.accept s.buf with
  | some b => acceptEdit s c b
  | none => ({ s with completion? := none }, #[])

/-- The mouse on the popups. The value is `none` in other places. This is hooked before
`navMouseClose`.

* On the completion popup, a left press on a row accepts it, and the wheel scrolls.
* On the hover box, the wheel scrolls long docs, and a press on `Go to Definition` runs it. The box
  takes other presses inside it. -/
def popupMouse (s : State) (m : Mouse) : Option (State × Array Cmd) :=
  if s.mode != .normal || s.overlay.isSome then none else
  let l := layout s
  -- rows of the editor's line height (a terminal: one row a notch, as before)
  let wheel (sf : Wheel.Surface) : Option (Int × State) :=
    if WheelState.isWheel m && (m.kind == .wheelUp || m.kind == .wheelDown) then
      some (s.wheelRows sf m (s.wheelUnit none Wheel.notchU)) else none
  match s.completion? with
  | some c =>
    let r := completionRect s l c
    if r.isEmpty || !r.contains m.col m.row then none else
    match m.kind, wheel .completion with
    | .press, _ =>
      -- the row drawn under the point (`Mouse.nextRow`: the one shown in part under the list)
      if m.button == .left then
        some (s.completionAcceptRow c (c.scroll + (m.row - r.y) + m.nextRow)) else some (s, #[])
    | _, some (d, s') =>
      -- the list moves, the selected row stays (VS Code's suggest widget); with pixel chrome by
      -- points over rows of the editor's line height, in the terminal by rows
      let n := c.filtered.size
      let rows := max c.rows 1
      match s.pxGeom with
      | some g =>
        let (d, s) := s.wheelRows .completion m Wheel.unitsPerPt
        let (scroll, scrollSub) :=
          RowScroll.move (fun _ => max 1 (g.cellH / 100)) (n - min n rows) c.scroll c.scrollSub d
        some ({ s with completion? := some { c with scroll, scrollSub } }, #[])
      | none =>
        let scroll := min (n - min n rows) (Int.toNat (Int.ofNat c.scroll + d))
        some ({ s' with completion? := some { c with scroll } }, #[])
    | _, _ => some (s, #[])
  | none =>
  match s.hover? with
  | some h =>
    let r := hoverRect s l h
    if r.isEmpty || !r.contains m.col m.row then none else
    match m.kind, wheel .hover with
    | .press, _ =>
      if m.button == .left && h.hasLink && m.row == r.y + r.h - 1 then some (s.hoverLinkRun h)
      else some (s, #[])
    | _, some (d, s') =>
      -- with pixel chrome by points (`HoverState.scrollByPt`), in the terminal by rows
      if s.pxGeom.isSome then
        let (d, s) := s.wheelRows .hover m Wheel.unitsPerPt
        some ({ s with hover? := some (h.scrollByPt d) }, #[])
      else some ({ s' with hover? := some (h.scrollBy d) }, #[])
    -- the pointer may rest on the box
    | .drag, _ => if m.button == .none then some (s, #[]) else none
    | _, _ => some (s, #[])
  | none => none

/-- The GUI pointer over the popups. `some true` (a hand) is over a completion row or the hover
link. `some false` is in other places inside a box. `none` is outside. -/
def popupPointer? (s : State) (col row : Nat) : Option Bool :=
  if s.mode != .normal || s.overlay.isSome then none else
  let l := layout s
  match s.completion? with
  | some c => let r := completionRect s l c; if r.contains col row then some true else none
  | none =>
  match s.hover? with
  | some h =>
    let r := hoverRect s l h
    if !r.contains col row then none else some (h.hasLink && row == r.y + r.h - 1)
  | none => none

/-- Each press closes the popups. -/
def navMouseClose (s : State) (m : Mouse) : State :=
  if m.kind == .press then { s with hover? := none, completion? := none, mouseRest? := none } else s

/-- Ctrl-click goes to the definition of what is under the mouse. Motion records where the mouse
rests (`navTick` asks for the hover). `none` means the usual handler. -/
def navMouse (s : State) (m : Mouse) : Option (State × Array Cmd) :=
  if s.mode != .normal || s.overlay.isSome then none else
  if m.kind == .drag && m.button == .none then
    let moved := match s.mouseRest? with
      | some (c, r, _) => c != m.col || r != s.textRowOf m
      | none => true
    if !moved then some (s, #[]) else
    let hover? := if s.hover?.any (·.byMouse) then none else s.hover?
    -- the row drawn under the pointer (`textRowOf`: the partly shown one after the text too)
    some
      ({ s with mouseRest? := some (m.col, s.textRowOf m, s.nowMs), mouseHoverAsked := false,
                hover? }, #[])
  else if m.kind == .press && m.button == .left && m.mods.ctrl then
    match s.bufPosAt m.col (s.textRowOf m) with
    | some p =>
      some
        ((s.setCursorAt p).navRequest .definition |>.ensureVisible |> ({ · with focus := .editor }),
          #[])
    | none => none
  else none

/-! ### Tick -/

/-- On each tick, this handles the queued answers, and asks for the hover under a mouse at rest
(GUI). -/
def navTick (s : State) : State × Array Cmd := Id.run do
  let inbox := s.navInbox
  let s0 := s
  -- (no answer queued: the state is left as it is, not copied, on the ticks of an idle editor)
  let mut s := if inbox.isEmpty then s else { s with navInbox := #[] }
  let mut cmds : Array Cmd := #[]
  for a in inbox do
    s := { s with navAnswered := max s.navAnswered a.id }  -- the slot is free again
    let (s', c) := s.handleAnswer a
    s := s'
    cmds := cmds ++ c
  -- the shell only repaints after a tick when something asks it to: an answer changed the
  -- screen after the frame that followed its arrival, so ask for one (`Cmd.redraw`)
  if !inbox.isEmpty then
    -- an answer that moved the caret (a definition in this file) scrolls to it; one that left
    -- it where it was (a hover, highlights) keeps the scroll the wheel gave the view
    if s.buf.cur != s0.buf.cur || s.active != s0.active || s.activeGroup != s0.activeGroup then
      s := s.ensureVisible
    cmds := cmds.push .redraw
  if let some (c, r, t) := s.mouseRest? then
    if !s.mouseHoverAsked && s.nowMs ≥ t + hoverRestMs && s.overlay.isNone && s.mode == .normal then
      s := { s with mouseHoverAsked := true }
      -- over a rendered formula (or one KaTeX failed on): its source, and the error
      if let some h := s.mathHover? c r then s := { s with hover? := some h }
      else if let some p := s.bufPosAt c r then
        if Completion.isIdChar ((s.buf.getLine p.line).toList.getD p.col ' ') then
          s := s.navRequest .hover p (auto := true)
      else if let some (i, c0, _, ref) := RunInfoview.spanUnder s c r then
        s := RunInfoview.requestGoalHover s i c0 ref (auto := true)
  return (s, cmds)

/-! ### Keys -/

/-- The keys for an open completion popup (Up, Down, Tab, Enter, Esc) or hover box (Esc), first in
the Esc stack. `none` means the usual dispatch. -/
def navPopupKey (s : State) (k : Key) (m : Mods) : Option (State × Array Cmd) :=
  match s.completion? with
  | some c =>
    if s.focus != .editor || m.ctrl || m.alt then none else
    match k with
    | .esc => some ({ s with completion? := none }, #[])
    | .up => some ({ s with completion? := some (c.move (-1)) }, #[])
    | .down => some ({ s with completion? := some (c.move 1) }, #[])
    | .tab | .enter =>
      -- Enter on an untouched popup whose suggestion is exactly the typed word inserts a
      -- newline (VS Code); Tab, or Enter after Up/Down, accepts
      let exact := match c.selected?, Completion.prefixOf s.buf c.prefixStart with
        | some it, some pre => (it.insertText?.getD it.label) == pre
        | _, _ => false
      if k == .enter && !c.navigated && exact then none else
      match c.accept s.buf with
      | some b => some (acceptEdit s c b)
      | none => none
    | _ => none
  | none =>
    match s.hover? with
    | some _ => if k == .esc then some ({ s with hover? := none }, #[]) else none
    | none => none

/-- After each key:

* The hover box closes (the hover command opens it again through the engine).
* The completion popup follows the prefix. It closes when the cursor leaves the word, when nothing
  matches, or when Backspace empties the prefix.
* A typed character can start a completion. -/
def navAfterKey (s0 s : State) (k : Key) (m : Mods) (cmds : Array Cmd) : State :=
  let s := { s with hover? := none }
  let changed := cmds.contains .docChanged
  let leftEditor := s.overlay.isSome || s.focus != .editor || s.active != s0.active
  let s := match s.completion? with
    | some c =>
      if leftEditor then { s with completion? := none }
      else if !changed && s.buf.cur == s0.buf.cur then s
      else match c.refilter s.buf with
        | some c' =>
          let empty :=
            (Completion.prefixOf s.buf c'.prefixStart).all (fun (t : String) => t.isEmpty)
          if k == Key.backspace && empty then { s with completion? := none }
          else { s with completion? := some c' }
        | none => { s with completion? := none }
    | none => s
  -- a request still waiting follows the typing: asked again at the new cursor (the bridge
  -- waits 150 ms after each new id, so this is the debounce)
  let s := match s.completionPending? with
    | some (_, st) =>
      if leftEditor || (Completion.prefixOf s.buf st).isNone then
        { s with completionPending? := none }
      else if changed && s.completion?.isNone then s.requestCompletion (s.navReq?.any (·.auto))
      else s
    | none => s
  match k with
  | .char ch =>
    if m.ctrl || m.alt || !changed || leftEditor then s else s.autoTrigger ch
  | _ => s

end State

namespace RunNav

/-- The commands of this module (definition, hover, references, completion and similar commands), or
`none` for the other commands. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .gotoDefinition => some (s.navRequest .definition, #[])
  | .hover => some (s.navRequest .hover, #[])
  | .references => some ({ s.navRequest .references with refsReqId := s.navNextId }, #[])
  | .completion => some (s.requestCompletion false, #[])
  | .rename => some s.renameCmd
  | .outline => some (s.openOutline, #[])
  | _ => none

end RunNav

end Ideil.UI
