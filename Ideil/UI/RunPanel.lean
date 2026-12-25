/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.Reduce
import Ideil.UI.KeyMap
import Ideil.UI.VM.CellHit
import Ideil.UI.PanelRows
import Ideil.UI.FileTree
import Ideil.UI.Panel
import Ideil.UI.Search

/-!
# Find bar, panel tabs, diagnostics navigation, back and forward

The reducer side of `Ideil/UI/Find.lean`, `Ideil/UI/Panel.lean` and `Ideil/UI/Nav.lean`. It also has
`RunPanel.handle`, the command handler that `Command.run` asks before `RunCore.handle`. This handler
makes `nextDiag` and `prevDiag`, by diagnostic position. In a file without diagnostics, they go to
the next build error, and in a diff tab to the next change.

- Find: `findOpen` (Ctrl-F, and again for the replace row) and the keys of the bar (`findKey`, which
  `Update.dispatchKey` dispatches when the bar has the focus). `findRefresh` runs after each event,
  so the matches follow edits, undo and tab switches. Also `replaceCurrent` and `replaceAllMatches`
  (one undo step).
- Diagnostics: `diagNav` (F8, Shift-F8, Ctrl-E) by position from the cursor. After the last
  diagnostic, it goes back to the first.
- Panel: F10 toggles the Problems tab. When the panel has the focus, Left and Right switch tabs, and
  Up, Down and Enter work the lists (`panelKey`). Clicks on tabs and rows go to `findPanelMouse`.
- Nav: `pushNav` (before go-to-line, Problems and References jumps), `back` and `forward`.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace State

/-! ### Navigation stack -/

/-- The path and cursor of the active document, as a navigation stack entry. -/
def curLoc (s : State) : NavLoc := ⟨s.doc.path, s.buf.cur⟩

/-- Keeps the current place before a jump. The jump opens the row that it leads to, also when the
caret already stands for that row (`Folding.parked?`). -/
def pushNav (s : State) : State :=
  { s.modifyFold ({ · with parked? := none }) with nav := s.nav.push s.curLoc, centerJump := true }

/-- Puts the cursor on `p` in the active document (no selection). It closes the undo group. -/
def setCursorAt (s : State) (p : Pos) : State :=
  s.modifyDoc fun d =>
    { d with buf := d.buf.setCursor p, anchor := none, undo := d.undo.breakGroup,
             fold := { d.fold with parked? := none } }

/-- Jumps to `p` in the active document. Go Back returns (`pushNav`), the jump is centered, and the
editor takes the focus. `RunChrome` and `RunInfoview` also jump through it. -/
def jumpTo (s : State) (p : Pos) : State × Array Cmd :=
  ({ s.pushNav.setCursorAt p with focus := .editor, centerJump := true }.ensureVisible, #[])

/-- Goes to a place: its tab when it is open, or otherwise the shell opens the file there. -/
def jumpToLoc (s : State) (l : NavLoc) : State × Array Cmd :=
  let s := { s with centerJump := true }  -- back / forward centre too
  let (s, c0) := s.toGroupWith (·.doc.path == l.path)  -- in the group that has it
  match s.docs.findIdx? (·.doc.path == l.path) with
  | some j =>
    let (s', cs) := s.switchTab j (record := false)  -- the caller recorded (or is back / forward)
    ({ (s'.setCursorAt l.pos) with focus := .editor }, c0 ++ cs)
  | none => ({ s with focus := .editor }, #[.openFile l.path false (some l.pos)])

/-- Go Back: the previous location of the navigation stack, or a message when there is none. -/
def navBack (s : State) : State × Array Cmd :=
  match s.nav.goBack s.curLoc with
  | some (l, n) => { s with nav := n }.jumpToLoc l
  | none => s.say "No earlier location"

/-- Go Forward: the next location of the navigation stack, or a message when there is none. -/
def navForward (s : State) : State × Array Cmd :=
  match s.nav.goForward s.curLoc with
  | some (l, n) => { s with nav := n }.jumpToLoc l
  | none => s.say "No later location"

/-! ### Find bar -/

/-- `s` with the find bar open on state `f`. -/
def setFind (s : State) (f : FindState) : State := { s with find? := some f }

/-- Calculates the matches again when the query or the document changed after the last calculation.
In a large document, IDEiL follows the change of a small edit without a new search
(`FindState.followEdit`). Otherwise, the search starts again (in a task, `FindState.recompute`). -/
def findRefresh (s : State) : State :=
  match s.find? with
  | some f =>
    if f.stale s.doc.path s.buf.lines then
      let sameDoc := f.forPath == s.doc.path && f.forQuery == f.caseTag ++ f.query
      let followed := if sameDoc && s.buf.lines.size > Find.bigLines then
        f.followEdit s.buf.lines else none
      match followed with
      | some f' => s.setFind f'
      | none =>
      let near := match f.currentMatch? with
        | some (a, _) => if f.forPath == s.doc.path then a else s.buf.cur
        | none => s.buf.cur
      s.setFind (f.recompute s.doc.path s.buf.lines near)
    else s
  | none => s

/-- Starts the search that the find bar of a large document wants (`FindState.searchWanted`), in a
task (`AppJob.findSearch`, a new job number). It stops the running search when the bar closed or a
newer search replaced it (`AppJob.findCancel`). This runs after each event (`update`). -/
def findKick (s : State) : State × Array Cmd :=
  match s.find? with
  | some f =>
    if f.searchWanted then
      let (s, job) := s.nextJob
      ({ s.setFind { f with searchWanted := false, searchJob := some job } with
           findTask := some job },
       #[.io (.findSearch job f.forLines f.toQuery)])
    else if s.findTask.isSome && f.searchJob != s.findTask then
      ({ s with findTask := none }, #[.io .findCancel])
    else (s, #[])
  | none =>
    if s.findTask.isSome then ({ s with findTask := none }, #[.io .findCancel]) else (s, #[])

/-- Shows the current match. The cursor goes to its start, and the view goes to the cursor. When
there is no match, the view goes to `origin`, and with `keep` it does not move. The message line
shows `3/12`. -/
def findShow (s : State) (f : FindState) (keep : Bool := false) : State :=
  let s := s.setFind f
  let s := match f.currentMatch? with
    -- the match is revealed also when the caret was on it already (a single match, the view
    -- scrolled away), as VS Code reveals the match it goes to
    | some (a, _) => if keep then s else (s.setCursorAt a).ensureVisible
    | none => if keep || f.navigated then s
      else (s.setCursorAt f.origin).landed f.origin
  -- the count shows once: on the bar, or on the message line when the bar is
  -- too narrow for it
  s.withMessage (if CellFind.showsCount f.countText s.cols then "" else f.countText)

/-- Ctrl-F and Ctrl-H:

* When the bar is closed, they open it with the selection (one line) or the last query.
* When it is open and focused, Ctrl-F shows the replace row, then switches between the fields.
* When it is open and not focused, they focus it.

`replace` (Ctrl-H, the palette "Replace") opens it on the replace field. -/
def findOpen (s : State) (replace : Bool) : State :=
  match s.find? with
  | some f =>
    let f := if replace then
        { f with showReplace := true, field := .replace, cursor := f.replacement.length }
      else if !f.focused then f
      else if !f.showReplace then
        { f with showReplace := true, field := .replace, cursor := f.replacement.length }
      else
        let field := if f.field == .find then FindField.replace else .find
        let f := { f with field }
        { f with cursor := f.text.length }
    { (s.setFind { f with focused := true }) with overlay := none }
  | none =>
    let sel := match s.selection? with
      | some (a, b) => if a.line == b.line then some (s.buf.textRange a b) else none
      | none => none
    let query := sel.getD s.findLast
    let f : FindState := {
      query, cursor := query.length, selectAll := !query.isEmpty && !replace,  -- typing replaces it
      origin := (s.selection?.map (·.1)).getD s.buf.cur,
      originScroll := (s.scrollLine, s.scrollCol), showReplace := replace,
      field := if replace then .replace else .find }
    let f := f.recompute s.doc.path s.buf.lines f.origin (reveal := true)
    let s := { s with overlay := none, focus := .editor }
    if query.isEmpty then s.setFind f else s.findShow f

/-- Esc in the bar closes it. The cursor goes back to where it was, unless Enter (or F3, or a
replace) was used. -/
def findClose (s : State) : State :=
  match s.find? with
  | some f =>
    let s := { s with find? := none, findLast := f.query, message := "" }
    if f.navigated then s else
    (s.setCursorAt f.origin).setScroll f.originScroll.1 f.originScroll.2
  | none => s

/-- The next (`fwd`) or previous match when the search of a large document runs (`f.searchJob`).
Among the matches found so far, this is the first after the cursor, or the last before it when the
search passed it. Otherwise, the step waits for the batch that brings it (`FindState.pendingStep`).
-/
def findStepRunning (s : State) (f : FindState) (fwd : Bool) : State × Array Cmd :=
  let cur := s.buf.cur
  let i? := if fwd then Find.firstFrom? f.hits ⟨cur.line, cur.col + 1⟩
    else if f.searchedTo > cur.line then Find.lastBefore? f.hits cur else none
  match i? with
  | some i => (s.findShow { f with current := some i, navigated := true, pendingStep := none }, #[])
  | none => (s.setFind { f with pendingStep := some fwd, navigated := true }, #[])

/-- The next (`fwd`) or previous match. After the last match, it goes back to the first. When the
bar is closed, it opens it again on the last query. -/
def findStep (s : State) (fwd : Bool) : State × Array Cmd :=
  let s := if s.find?.isNone then { (s.findOpen false) with message := "" } else s.findRefresh
  match s.find? with
  | none => (s, #[])
  | some f =>
    if f.searchJob.isSome || f.searchWanted then s.findStepRunning f fwd else
    let n := f.hits.size
    if n == 0 then s.say (if f.query.isEmpty then "Type to find" else "No results") else
    let cur := s.buf.cur
    let i := match f.current with
      | some i =>
        -- the cursor still on match `i`: step from it; moved elsewhere: from the cursor
        if (f.hits[i]?.map (·.1)) == some cur then
          if fwd then (i + 1) % n else (i + n - 1) % n
        else if fwd then (Find.firstAtOrAfter f.hits ⟨cur.line, cur.col + 1⟩).getD 0
        else
          ((f.hits.zipIdx.filter fun ((a, _), _) => decide (a < cur)).back?.map (·.2)).getD (n - 1)
      | none => if fwd then 0 else n - 1
    (s.findShow { f with current := some i, navigated := true }, #[])

/-- Enter in the replace field: replaces the current match, and goes to the next one. -/
def replaceCurrent (s : State) : State × Array Cmd :=
  let s := s.findRefresh
  match s.find? with
  | none => (s.findOpen true, #[])
  | some f =>
    match f.currentMatch? with
    | none => s.say (if f.query.isEmpty then "Type to find" else "No results")
    | some (a, b) =>
      let r := (f.replacementsFor s.buf.lines #[(a, b)])[0]!  -- `$1` / `$&` with regex on
      let s1 := s.setCursorAt a
      match s1.tryEdit (fun buf =>
        let line := buf.getLine a.line
        let line' := Find.replaceInLine line #[(a, b)] r
        { buf with lines := buf.lines.set! a.line line' }.setCursor ⟨a.line, a.col + r.length⟩)
          .other with
      | .error why => s1.say why
      | .ok (s2, cs) =>
      let after := s2.buf.cur
      let f := f.recompute s2.doc.path s2.buf.lines after (reveal := true)
      let s3 := s2.findShow { f with navigated := true } (keep := f.current.isNone)
      (s3, cs)

/-- Alt-Enter: replaces each match, as one undo step. This includes each match of the document, not
only the `Find.cap` matches that the bar keeps (`Find.replaceEvery`). VS Code also replaces the
matches of a whole model. -/
def replaceAllMatches (s : State) : State × Array Cmd :=
  let s := s.findRefresh
  match s.find? with
  | none =>
    -- the terminal's find bar replaces all with its own Alt-Enter
    let key := if s.isGui then s.keyOf .replaceAll else "Alt-Enter"
    ({ (s.findOpen true) with message := s!"Type the replacement, then {key}" }, #[])
  | some f =>
    if f.query.isEmpty then s.say "Type to find" else
    if f.error.isSome then s.say "No results" else
    let (lines', n) := Find.replaceEvery s.buf.lines f.toQuery f.replacement
    if n == 0 then s.say "No results" else
    match s.tryEdit (fun buf =>
      let b' := { buf with lines := lines' }
      b'.setCursor (b'.clamp buf.cur)) .other with
    | .error why => s.say why
    | .ok (s2, cs) =>
    let f := f.recompute s2.doc.path s2.buf.lines s2.buf.cur
    -- matches the replacement made (it contains the query): counted now, or by the running search
    let more := if f.searchWanted then ""
      else if f.capped || !f.hits.isEmpty then s!", {f.countText} left" else ""
    ({ (s2.setFind { f with navigated := true }) with
       message := s!"Replaced {n} occurrence{if n == 1 then "" else "s"}{more}" }, cs)

/-- A batch of the running search `id` (`AppMsg.findBatch`):

* Its matches (lines up to `upTo`) are added.
* The current match is set when the batch brings the match for which the search started, or the
  match that a waiting step asked for. The first is the first match at or after `searchNear`, shown
  when `showWhenFound`.
* At the end, if the current match is still missing, it becomes the first match (or the last, for a
  previous step).

A batch of another search (an older query, a closed bar) is removed. -/
def findBatch (s : State) (id : Nat) (hits : Array (Pos × Pos)) (upTo : Nat) (done capped : Bool)
    (cut : Nat) : State :=
  let s := if done && s.findTask == some id then { s with findTask := none } else s
  match s.find? with
  | none => s
  | some f =>
    if f.searchJob != some id then s else
    let old := f.hits.size
    let all := f.hits ++ hits
    let f := { f with hits := all, capped := f.capped || capped, cutLines := f.cutLines + cut,
                      searchedTo := upTo, searchJob := if done then none else some id }
    let fresh (p : Pos) : Option Nat := ((hits.findIdx? fun (a, _) => decide (p ≤ a)).map (old + ·))
    match f.pendingStep with
    | some fwd =>
      let cur := s.buf.cur
      let i? := if fwd then fresh ⟨cur.line, cur.col + 1⟩
        else if upTo > cur.line then Find.lastBefore? all cur else none
      let i? := if i?.isNone && done && !all.isEmpty then
        some (if fwd then 0 else all.size - 1) else i?
      match i? with
      | some i => s.findShow { f with current := some i, pendingStep := none }
      | none => s.setFind f
    | none =>
      if f.current.isSome then s.setFind f else
      let i? := match fresh f.searchNear with
        | some i => some i
        | none => if done && !all.isEmpty then some 0 else none
      match i? with
      | some i =>
        let f := { f with current := some i }
        if f.showWhenFound then s.findShow f else s.setFind f
      | none =>
        -- the count changes: the message line shows it when the bar is too narrow for it (a
        -- message such as Replace All's stays otherwise)
        if done && !CellFind.showsCount f.countText s.cols then s.findShow f (keep := true)
        else s.setFind f

/-! ### The buttons of the bar `[↑] [↓] [Aa] [×]` and `[Replace] [All]` -/

/-- `[Aa]`, Alt-C or `Find: Toggle Match Case`: smart → on → off → smart. When the bar is closed,
this opens it first. -/
def findToggleCase (s : State) : State :=
  let s := if s.find?.isNone then { (s.findOpen false) with message := "" } else s
  match s.find? with
  | none => s
  | some f =>
    let mc : Option Bool := match f.matchCase with
      | none => some true | some true => some false | some false => none
    let f := { f with matchCase := mc }
    let f := f.recompute s.doc.path s.buf.lines f.origin
    let s := s.findShow f (keep := true)
    s.withMessage (match mc with
      | some true =>
        "Match case: on"
        | some false =>
        "Match case: off" | none => "Match case: smart (a capital letter matches case)")

/-! ### Whole word and regex toggles -/

/-- `[ab]`, Alt-W or `Find: Toggle Whole Word` (`word := true`), and `[.*]`, Alt-R or
`Find: Toggle Regular Expression`. When the bar is closed, this opens it first. -/
def findToggleOpt (s : State) (word : Bool) : State :=
  let s := if s.find?.isNone then { (s.findOpen false) with message := "" } else s
  match s.find? with
  | none => s
  | some f =>
    let f := if word then { f with wholeWord := !f.wholeWord } else { f with regex := !f.regex }
    let f := f.recompute s.doc.path s.buf.lines f.origin
    let s := s.findShow f (keep := true)
    let on := if word then f.wholeWord else f.regex
    let what := if word then "Whole word" else "Regular expression"
    let msg := s!"{what}: {if on then "on" else "off"}"
    s.withMessage (match f.error with | some e => s!"{msg} (invalid: {e})" | none => msg)

/-- A bar button. -/
def findButtonRun (s : State) (b : FindButton) : State × Array Cmd :=
  match b with
  | .prev => s.findStep false
  | .next => s.findStep true
  | .matchCase => (s.findToggleCase, #[])
  | .wholeWord => (s.findToggleOpt true, #[])
  | .regex => (s.findToggleOpt false, #[])
  | .close => (s.findClose, #[])
  | .replaceOne => s.replaceCurrent
  | .replaceAll => s.replaceAllMatches

/-- The bar button under a cell (there the GUI pointer is a hand). -/
def findButtonAt (s : State) (col row : Nat) : Option FindButton :=
  match (VM.CellHit.CellMap.of s).targetAt? col row with
  | some (.find (.button b)) => some b
  | _ => none

/-- The text-field keys of the find bar. `fallback` gets the other keys. -/
def findEdit (s : State) (f : FindState) (k : Key) (m : Mods)
    (fallback : State → Key → Mods → State × Array Cmd) : State × Array Cmd :=
  -- the macOS field keys first (Cmd-Left would move the editor's caret otherwise)
  let mac := if KeyMap.macGui s.isGui then f.macFieldKey k m else none
  if mac.isNone && (m.ctrl || m.shift && (k == .home || k == .endKey)) then fallback s k m else
  match mac <|> f.editKey k with
  | some f' =>
    if f.field == .find && f'.query != f.query then
      (s.findShow (f'.recompute s.doc.path s.buf.lines f.origin (reveal := true)), #[])
    else (s.setFind f', #[])
  | none => fallback s k m

/-- The keys when the find bar has the focus. Keys that it does not handle (Ctrl-*, F-keys and
others) go to `fallback` (the normal command dispatch). -/
def findKey (fallback : State → Key → Mods → State × Array Cmd) (s : State) (f : FindState)
    (k : Key) (m : Mods) : State × Array Cmd :=
  match k with
  | .esc => (s.findClose, #[])
  | .enter =>
    if m.alt then s.replaceAllMatches
    else if f.field == .replace then s.replaceCurrent
    else s.findStep true
  | .down => s.findStep true
  | .up => s.findStep false
  | .fn 3 => s.findStep !m.shift
  | .tab =>
    if !f.showReplace then (s, #[]) else
    let field := if f.field == .find then FindField.replace else .find
    let f := { f with field }
    (s.setFind { f with cursor := f.text.length }, #[])
  | .ctrl 'f' => if m.shift then fallback s k m else (s.findOpen false, #[])  -- Ctrl-Shift-F
  | .ctrl 'h' => if m.shift then fallback s k m else (s.findOpen true, #[])
  -- Alt-C
  | .char 'c' =>
    if m.alt && !m.ctrl then
      (s.findToggleCase, #[]) else if m.alt || m.ctrl then
        fallback s k m else s.findEdit f k m fallback
  -- Alt-W
  | .char 'w' =>
    if m.alt && !m.ctrl then
      (s.findToggleOpt true, #[]) else if m.alt || m.ctrl then
        fallback s k m else s.findEdit f k m fallback
  -- Alt-R
  | .char 'r' =>
    if m.alt && !m.ctrl then
      (s.findToggleOpt false, #[]) else if m.alt || m.ctrl then
        fallback s k m else s.findEdit f k m fallback
  | .char _ => if m.alt || m.ctrl then fallback s k m else s.findEdit f k m fallback
  | _ => s.findEdit f k m fallback

/-! ### Navigation through diagnostics -/

/-- F8 (`fwd`), Shift-F8 or Ctrl-E: the next or previous diagnostic of the active document, by
position from the cursor. After the last diagnostic, it goes back to the first. The message reads
`error 2/5: …`, with the text of `shownDiags`. A file without diagnostics uses the next build error
instead. The build errors of other files stay reachable, also through the Problems tab. -/
def diagNav (s : State) (fwd : Bool) : State × Array Cmd :=
  -- in a diff tab F8 / Shift-F8 go to the next / previous change
  match s.cur.kind.diff? with
  | some d =>
    match d.changeFrom? s.buf.cur.line fwd with
    | none => s.say "No differences"
    | some (i, row) =>
      let s := { s.setCursorAt ⟨row, 0⟩ with centerJump := true }
      s.say s!"Change {i + 1}/{d.changeStarts.size}"
  | none =>
  let ds := ((s.shownDiags s.cur).zipIdx.qsort fun (a, i) (b, j) =>
    decide (a.start < b.start) || (a.start == b.start && i < j)).map (·.1)
  let n := ds.size
  if n == 0 then
    if s.build.data.entries.isEmpty then s.say "No problems in this file"
    else { s with panel := { s.panel with tab := .build } }.nextBuildError
  else
  let cur := s.buf.cur
  let last := s.diagLast.bind fun (p, i) => if p == cur && i < n && ds[i]!.start == cur then
    some i else none
  let i := match last with
    | some j => if fwd then (j + 1) % n else (j + n - 1) % n
    | none =>
      if fwd then (ds.findIdx? fun d => decide (cur < d.start)).getD 0
      else ((ds.zipIdx.filter fun (d, _) => decide (d.start < cur)).back?.map (·.2)).getD (n - 1)
  let d := ds[i]!
  let msg := d.message.map fun c => if c == '\n' then ' ' else c
  let message := s!"{d.severity.word} {i + 1}/{n}: {msg}"
  let s := { s.setCursorAt d.start with centerJump := true }
  ({ s with diagLast := some (d.start, i), message }, #[])

/-! ### Bottom panel -/

/-- The body rows of the panel (less the button row). -/
def panelBody (s : State) : Nat :=
    (layout s).panel.h - 1 - Panel.buttonRows s.panel.tab s.build.data.running

/-- The rows of the active list tab. -/
def panelListSize (s : State) : Nat :=
  match s.panel.tab with
  | .problems => s.problems.size
  | .references => s.panel.refs.size
  -- the truncation row
  | .search => s.panel.search.hits.size + Search.noticeCount s.panel.search
  | .audit => s.panel.auditRows.size
  | .sorries => s.panel.sorryRows.size
  | .build | .terminal | .scratch => 0

/-- Shows the Problems tab, or hides the panel when the panel already shows that tab. -/
def toggleProblems (s : State) : State × Array Cmd :=
  if s.build.visible && s.panel.tab == .problems then
    ({ s with build := { s.build with visible := false } }.normalizeFocus, #[])
  else
    let s :=
      { s with build := { s.build with visible := true },
               panel := { s.panel with tab := .problems } }
    let message := if (layout s).panel.h == 0 then s.panelTooSmallMsg else ""
    ({ s with message }, #[])

/-- Jumps to Problems row `i` (records the place for Go Back). -/
def problemJump (s : State) (i : Nat) : State × Array Cmd :=
  match s.problems[i]? with
  | none => (s, #[])
  | some p =>
    let s := { s with panel := s.panelSelect i s.problems.size s.panelBody }
    if p.path.toString.isEmpty then s.say p.row else
    let (s', cs) := s.pushNav.jumpToLoc ⟨p.path, p.pos⟩
    (s'.withMessage p.row, cs)

/-- Jumps to References row `i`. IDEiL uses an open tab of another file, or otherwise the shell
opens the file. A file of a package opens read-only, as Go to Definition opens it. -/
def referenceJump (s : State) (i : Nat) : State × Array Cmd :=
  match s.panel.refs[i]? with
  | none => (s, #[])
  | some r =>
    let open? := s.allDocs.find? fun d =>
      d.doc.path == r.path || Path.absOf d.doc.path s.tree.cwd == r.path
    match open? with
    | some d => s.pushNav.jumpToLoc ⟨d.doc.path, r.pos⟩
    | none =>
      if r.readOnly then
        ({ s.pushNav with focus := .editor, centerJump := true },
          #[.openFile r.path true (some r.pos)])
      else s.pushNav.jumpToLoc ⟨r.path, r.pos⟩

/-- Jumps to Search row `i` (records the place for Go Back). IDEiL uses an open tab of the file, or
otherwise the shell opens it. -/
def searchJump (s : State) (i : Nat) : State × Array Cmd :=
  match s.panel.search.hits[i]? with
  | none => (s, #[])
  | some h =>
    let s := { s with panel := s.panelSelect i s.panel.search.hits.size s.panelBody }
    let msg := (Search.row s.panel.search.root h).1
    match h.tabs[0]? with
    | some t =>
      let (target, c) := s.pushNav.focusGroup t.group
      match target.docs[t.index]? with
      | some d =>
        if d.uid != t.uid || d.editGen != t.gen || Path.absOf d.doc.path s.tree.cwd != t.path
          then s.say "Search result changed. Search again." else
        let (target, cmds) := target.switchTab t.index (record := false)
        ({ target.setCursorAt h.pos with
            centerJump := true, focus := .editor,
            message := msg }, c ++ cmds)
      | none => s.say "Search result changed. Search again."
    | none =>
      -- The shell resolves aliases and ignores an untitled tab with the same display path.
      ({ s.pushNav.withMessage msg with focus := .editor, centerJump := true },
        #[.openFile h.path false (some h.pos)])

/-- Jumps to Audit row `i` (in the Solution). -/
def auditJump (s : State) (i : Nat) : State × Array Cmd :=
  match s.panel.auditRows[i]? with
  | none => (s, #[])
  | some r =>
    let s := { s with panel := s.panelSelect i s.panel.auditRows.size s.panelBody }
    match r.pos with
    | none => s.say r.text
    | some pos =>
      let path :=
        ((s.allDocs.find? fun d => Path.absOf d.doc.path s.tree.cwd == r.path).map
          (·.doc.path)).getD r.path
      s.pushNav.jumpToLoc ⟨path, pos⟩

/-- Jumps to the absolute path `abs` at `pos`. IDEiL uses an open tab of the file, or otherwise the
shell opens it. Go Back returns. -/
def jumpAbs (s : State) (abs : System.FilePath) (pos : Pos) : State × Array Cmd :=
  let path :=
    ((s.allDocs.find? fun d => Path.absOf d.doc.path s.tree.cwd == abs).map (·.doc.path)).getD abs
  s.pushNav.jumpToLoc ⟨path, pos⟩

/-- Jumps to Sorries row `i`. -/
def sorryJump (s : State) (i : Nat) : State × Array Cmd :=
  match s.panel.sorryRows[i]? with
  | none => (s, #[])
  | some r =>
    let s := { s with panel := s.panelSelect i s.panel.sorryRows.size s.panelBody }
    match r.pos with
    | none => s.say r.text
    | some pos => let (s', cs) := s.jumpAbs r.path pos; (s'.withMessage r.text, cs)

/-- Enter on the selected row of the active list tab. -/
def panelListEnter (s : State) : State × Array Cmd :=
  match s.panel.tab with
  | .problems => s.problemJump s.panel.probSel
  | .references => s.referenceJump s.panel.refSel
  | .search => s.searchJump s.panel.searchSel
  | .audit => s.auditJump s.panel.auditSel
  | .sorries => s.sorryJump s.panel.sorrySel
  | .build => s.panelEnter
  | .terminal | .scratch => (s, #[])  -- `scratchKey` takes Enter first

/-- The tab ring of the panel, in Left and Right order: Build, Problems, References, the terminal,
Search, Audit, Sorries and the Scratchpad. -/
def _root_.Ideil.UI.PanelTab.ring : Array PanelTab :=
  #[.build, .problems, .references, .terminal, .search, .audit, .sorries, .scratch]

/-- The tab after (`fwd`) or before `t` on the ring (`PanelState.nextTab` skips the tabs that are
not used). -/
def _root_.Ideil.UI.PanelTab.step (t : PanelTab) (fwd : Bool) : PanelTab :=
  let r := PanelTab.ring
  let i := (r.idxOf? t).getD 0
  r[(if fwd then i + 1 else i + r.size - 1) % r.size]!

/-- The next tab. It skips the Search tab until a search was made, and the Audit tab until an audit
was made. -/
def _root_.Ideil.UI.PanelState.nextTab (p : PanelState) (fwd : Bool) : PanelTab := Id.run do
  let skip (t : PanelTab) : Bool :=
    (t == .search && p.search.query.isEmpty) || (t == .audit && p.auditRows.isEmpty) ||
    (t == .scratch && !p.scratchUsed) ||
    (t == .sorries && !p.sorriesUsed)
  let mut t := p.tab.step fwd
  for _ in [0:6] do
    if skip t then t := t.step fwd
  return t

/-- The keys when the panel has the focus. Left and Right switch tabs. In the list tabs, Up, Down,
PgUp, PgDn, Home and End select, and Enter jumps. `none` means the build panel's own keys
(`paneKey`). -/
def panelKey (s : State) (k : Key) : Option (State × Array Cmd) :=
  if s.focus != .panel then none else
  match k with
  | .left => some ({ s with panel := { s.panel with tab := s.panel.nextTab false } }, #[])
  | .right => some ({ s with panel := { s.panel with tab := s.panel.nextTab true } }, #[])
  | _ =>
    match s.panel.listPos with
    | none => none
    | some (sel, _) =>
      let n := s.panelListSize
      let body := s.panelBody
      let to (i : Int) : Option (State × Array Cmd) :=
        some ({ s with panel := s.panelSelect (Int.toNat (max 0 i)) n body (part := false) }, #[])
      match k with
      | .up => to (Int.ofNat sel - 1)
      | .down => to (Int.ofNat sel + 1)
      | .pageUp => to (Int.ofNat sel - Int.ofNat (max 1 (body - 1)))
      | .pageDown => to (Int.ofNat sel + Int.ofNat (max 1 (body - 1)))
      | .home | .ctrlHome => to 0
      | .endKey | .ctrlEnd => to (Int.ofNat n)
      | .enter => some (let (s', c) := s.panelListEnter; ({ s' with focus := .editor }, c))
      | _ => none

/-- A press in the text when the bar has the focus leaves the bar open, but gives the keys back to
the editor. -/
def findBlur (s : State) (m : Mouse) : State :=
  match s.find? with
  | some f =>
    if m.kind == .press && f.focused && s.overlay.isNone then
      match (layout s).hit m.col m.row with
      | some .text | some .gutter => s.setFind { f with focused := false }
      | _ => s
    else s
  | none => s

/-- The mouse on the find bar, and on the tabs and list rows of the panel. `none` means the usual
handler. -/
def findPanelMouse (s : State) (m : Mouse) : Option (State × Array Cmd) :=
  if s.mode != .normal || s.overlay.isSome then none else
  let l := layout s
  match l.hit m.col m.row with
  | some .findBar =>
    match s.find?, m.kind, m.button with
    | some f, .press, .left =>
      -- the buttons first
      match (VM.CellHit.CellMap.of s l).targetAt? m.col m.row with
      | some (.find (.button b)) => some (s.findButtonRun b)
      | hit =>
      let field := if hit == some (.find .replaceInput) then FindField.replace else .find
      let f := { f with focused := true, field }
      some (s.setFind { f with cursor := f.text.length }, #[])
    | _, _, _ => some (s, #[])
  | some .panelHeader =>
    if m.kind != .press || m.button != .left then none else
    match s.panel.tabAt s.build s.problems.size (m.col - l.panel.x) with
    | some t =>
      some
        ({ s with panel := { s.panel with tab := t }, focus := .panel, drag := some .panelHeader },
          #[])
    | none => none
  | some .panel =>
    match s.panel.listPos with
    | none => none
    | some (_, sc) =>
      let n := s.panelListSize
      let body := s.panelBody
      match m.kind with
      | .wheelUp | .wheelDown =>
        -- the view moves, the selection stays (VS Code's lists); with pixel chrome by points
        -- over the display rows (`panelWheelPt`), in the terminal by rows
        if let some g := s.pxGeom then
          let (d, s) := s.wheelRows .panelList m Wheel.unitsPerPt
          -- the body holds fewer (22 point) rows than cells
          let (shown, view) := match (layout s).px with
            | some p => ((PxPanel.bodyRect p).h / VsM.rowH, (PxPanel.bodyRect p).h)
            | none => (max 1 (body * g.cellH / (VsM.rowH * 100)), 0)
          some ({ s with panel := s.panelWheelPt d shown view }, #[]) else
        let (d, s) := s.wheelRows .panelList m (s.wheelUnit (some VsM.rowH))
        some ({ s with panel := s.panel.scrollList d n body }, #[])
      | .press =>
        if m.button != .left then none else
        -- the rows start under the button row (Work Queue, Sorries)
        let top := l.panel.y + 1 + Panel.buttonRows s.panel.tab s.build.data.running
        if m.row < top then some ({ s with focus := .panel }, #[]) else
        let k := sc + (m.row - top)
        if k ≥ n then some ({ s with focus := .panel }, #[]) else
        let s := { s with panel := s.panelSelect k n body, focus := .panel }
        -- one click jumps, on the Search tab as on every list tab
        some (let (s', c) := s.panelListEnter; ({ s' with focus := .editor }, c))
      | _ => none
  | _ => none

end State

namespace RunPanel

/-- The commands of this module (find and replace, the diagnostics, the panel), or `none` for the
other commands. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .find => some (s.findOpen false, #[])
  | .findReplace => some (s.findOpen true, #[])
  | .findNext => some (s.findStep true)
  | .findPrev => some (s.findStep false)
  | .replaceOne => some s.replaceCurrent
  | .replaceAll => some s.replaceAllMatches
  | .findToggleCase => some (s.findToggleCase, #[])
  | .findToggleWord => some (s.findToggleOpt true, #[])
  | .findToggleRegex => some (s.findToggleOpt false, #[])
  | .nextDiag => some (s.diagNav true)
  | .prevDiag => some (s.diagNav false)
  | .problems => some s.toggleProblems
  -- VS Code's Toggle Panel keeps the panel's tab
  | .togglePanel =>
    if s.build.visible then
      some ({ s with build := { s.build with visible := false } }.normalizeFocus, #[])
    else
      let s := { s with build := { s.build with visible := true } }
      some (s.say (if (layout s).panel.h == 0 then s.panelTooSmallMsg else ""))
  | .back => some s.navBack
  | .forward => some s.navForward
  -- a new build shows its output in the Build tab
  | .build =>
    some
      ({ s with panel := { s.panel with tab := .build }, message := "Building (lake build)" },
        #[.build])
  | _ => none

end RunPanel

end Ideil.UI
