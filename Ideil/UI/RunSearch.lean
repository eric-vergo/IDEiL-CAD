/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.RunCore
import Ideil.UI.RunPanel
import Ideil.UI.RunNav
import Ideil.Core.Text
import Ideil.UI.Debounce
import Ideil.UI.FileTree
import Ideil.UI.Panel
import Ideil.UI.Search

/-!
# Find and Replace in Files: reducer

`findInFiles` (Alt-Shift-F or Ctrl-K Ctrl-F, and Ctrl-Shift-F in the GUI) asks for the query in a
QuickPick input. The input is pre-filled with a one-line selection, or otherwise the last search or
find query. Then the command emits `AppJob.searchFiles` with a new id, and shows the Search tab of
the panel (`Searching…` until the first hit).

* The job scans snapshots of both groups and the disk files in path order. Its batches
  (`AppMsg.searchBatch`) hold preview rows. `AppMsg.searchDone` gives the count and the coverage.
* `searchMsg` accepts only the running id and the same tabs and generations.
* The list has at most `Search.cap` hits. The count includes later matches.

`replaceInFiles` (the palette, and Ctrl-Shift-H in the GUI) always asks for the query (pre-filled
and selected), then for the replacement, then confirms in a dialog:
`Replace "q" → "r": N matches in M files?` with `[Replace N] [Cancel]` (`replaceConfirmText`).

* Open documents change through `State.edit` (one undo step each). Tabs open read-only do not
  change (`readOnlyPlan`); the dialog counts their matches and names them on a second line.
* The other files go to the shell as `AppJob.replaceInFiles`. Its answer (`replacedOnDisk`) gives
  the message `Replaced N matches in M files`, and then the search runs again. The message names
  each file in which the replace did not replace all the matches, with the reason
  (`notChangedText`). The matches replaced and the matches named add up to the dialog's count.
* `SearchState.phase` keeps the prompt steps. Each step is a QuickPick input whose Enter runs the
  command again with `pickAccepted?` set (as rename does).
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace State

/-- The state of the Search tab. -/
def search (s : State) : SearchState := s.panel.search

/-- Apply `f` to the Search tab. A change cancels an existing replacement question.
Leave a dialog for another operation open. -/
def setSearch (s : State) (f : SearchState → SearchState) : State :=
  let st := f s.panel.search
  let put (s : State) (st : SearchState) := { s with panel := { s.panel with search := st } }
  match s.search.request? with
  | none => put s st
  | some req =>
    let own := s.dialog?.any fun d => d.buttons.any (·.2 == .replaceAll req.token)
    let s := if own then { s with overlay := none } else s
    let phase := if st.phase == .confirm then .idle else st.phase
    put s { st with request? := none, phase }

/-- Candidate text documents in the focused group. The job resolves aliases before filtering.
Each entry gives the absolute path, the buffer lines and the tab index. -/
def openSearchDocs (s : State) (_root : System.FilePath) :
    Array (System.FilePath × Array String × Nat) :=
  s.docs.zipIdx.filterMap fun (d, i) =>
    let abs := Path.absOf d.doc.path s.tree.cwd
    if d.kind == .text && d.doc.loadError.isNone then
      some (abs, d.buf.lines, i) else none

/-- Capture references to text in physical group order. Untitled buffers have no workspace
location, so they participate even when their display path is outside the root. -/
def searchBuffers (s : State) (root : System.FilePath) : Array SearchBuffer :=
  let capture (g : State) := (g.openSearchDocs root).map fun (path, lines, i) =>
    let d := g.docs[i]!
    let tab : SearchTab :=
      { path, group := g.activeGroup, index := i, uid := d.uid, gen := d.editGen,
        untitled := d.isUntitled, readOnly := d.readOnly }
    ({ tab, lines, blank := d.isBlank } : SearchBuffer)
  if !s.isSplit then capture s else
    let left := if s.activeGroup == 0 then s else s.swapped
    capture left ++ capture left.swapped

/-- Compare paths, permissions, identities and generations without reading any buffer text. -/
def searchCurrent (s : State) : Bool :=
  s.search.root == s.tree.rootOrCwd &&
    (s.searchBuffers s.search.root).map (·.tab) == s.search.buffers.map (·.tab)

/-- Discard a stale snapshot and stop its job before accepting further batches. -/
def discardSearch (s : State) : State × Array Cmd :=
  let cmds : Array Cmd := if s.search.running.isSome then #[.io .searchCancel] else #[]
  let s := s.setSearch fun st =>
    { st with hits := #[], refresh? := none, running := none, truncated := false,
              buffers := #[], summary? := none,
              notices := #["Files changed. Search again."] }
  (s, cmds)

/-- Shows the Search tab of the panel. -/
def showSearchTab (s : State) : State :=
  let s :=
    { s with build := { s.build with visible := true }, panel := { s.panel with tab := .search } }
  if (layout s).panel.h == 0 then s.withMessage s.panelTooSmallMsg
  else { s with focus := .panel }

/-- Starts a search for `q` with the options of the Search tab. IDEiL will remove the answer of the
previous search. IDEiL reports an invalid regular expression, and does not search for it. -/
def startSearch (s : State) (q : String) : State × Array Cmd :=
  if q.isEmpty then
    let (s, cmds) := s.discardSearch
    let s := s.setSearch fun st =>
      { st with query := "", phase := .idle, notices := #[], replacement := "" }
    (s.withMessage "Nothing to search for", cmds)
  else
  let sq := { s.search.toQuery with text := q }
  if let some e := sq.error? then
    let stop : Array Cmd := if s.search.running.isSome then #[.io .searchCancel] else #[]
    ((s.setSearch fun st =>
      { st with query := q, hits := #[], refresh? := none,
                truncated := false, running := none,
                buffers := #[], summary? := none, notices := #["Invalid regular expression"] }
      ).showSearchTab
      |> fun s => s.withMessage s!"Invalid regular expression: {e}", stop) else
  let id := s.search.nextId
  let root := s.tree.rootOrCwd
  let buffers := s.searchBuffers root
  let s := s.setSearch fun st =>
    { st with query := q, hits := #[], refresh? := none,
              truncated := false, running := some id, nextId := id + 1,
              root, buffers, summary? := none, notices := #[], openPaths := #[], pendingOpen := #[],
              filesDone := 0, filesTotal := 0 }
  let pn := s.panel.dropView .search
  let s := { s with panel := { pn with searchSel := 0, searchScroll := 0 } }
  (s.showSearchTab, #[.io (.searchFiles id root sq)])

/-! ### The toggles of the Search tab -/

/-- `Search: Toggle Match Case` (smart → on → off → smart), `… Whole Word` and
`… Regular Expression` (the `Aa`, `ab` and `.*` of the Search tab). The last search runs again with
the new options. -/
def searchToggle (s : State) (c : Command) : State × Array Cmd :=
  let st := s.search
  let st := match c with
    | .searchToggleCase =>
      { st with matchCase := match st.matchCase with
        | none => some true | some true => some false | some false => none }
    | .searchToggleWord => { st with wholeWord := !st.wholeWord }
    | _ => { st with regex := !st.regex }
  let s := s.setSearch fun _ => st
  let msg := match c with
    | .searchToggleCase => s!"Search: match case {match st.matchCase with
        | some true => "on" | some false => "off" | none => "smart"}"
    | .searchToggleWord => s!"Search: whole word {if st.wholeWord then "on" else "off"}"
    | _ => s!"Search: regular expression {if st.regex then "on" else "off"}"
  if st.query.isEmpty then s.say msg else
  let (s, cs) := s.startSearch st.query
  (if s.message.isEmpty || s.message.startsWith "Invalid" then s else s.withMessage msg, cs)

/-- The title of the query step of Find in Files. -/
def findInFilesPrompt : String := "Find in Files (Enter searches, Esc cancels)"
/-- The title of the query step of Replace in Files, which tells what the query is for. -/
def replaceInFilesPrompt : String := "Replace in Files: find (Enter continues, Esc cancels)"

/-- The query box: a one-line selection, otherwise the last search, otherwise the last query of the
find bar. -/
def openSearchQuery (s : State) (thenReplace : Bool) : State :=
  let sel := match s.selection? with
    | some (a, b) => if a.line == b.line then some (s.buf.textRange a b) else none
    | none => none
  let q := sel.getD (if s.search.query.isEmpty then s.findLast else s.search.query)
  let s := s.setSearch fun st => { st with phase := .askQuery thenReplace }
  let c := if thenReplace then Command.replaceInFiles else .findInFiles
  (s.openQuickPick
    (.input
      (if thenReplace then
        replaceInFilesPrompt else findInFilesPrompt) fun _ => some c) (query := q)).withInputRow
    (if thenReplace then "[Replace]" else "[Search]")

/-- The query step of Find in Files is open: its text, or otherwise `none`. The steps of Replace in
Files never search by themselves. -/
def findQueryBox? (s : State) : Option String :=
  match s.overlay with
  | some (.quickPick q) =>
    match q.effMode, s.search.phase with
    | .input p _, .askQuery false => if p == findInFilesPrompt then some q.query else none
    | _, _ => none
  | _ => none

/-- A result opened in a new tab leaves the other rows available. Keep the selection and
focus while a fresh job checks the new snapshot. No replacement uses the old rows. -/
private def refreshAfterOpen (s : State) : State × Array Cmd := Id.run do
  let st := s.search
  let some h := st.hits[s.panel.searchSel]? | return s.discardSearch
  if !h.tabs.isEmpty || st.root != s.tree.rootOrCwd || s.doc.dirty ||
      s.cur.isUntitled || Path.absOf s.doc.path s.tree.cwd != h.path then return s.discardSearch
  let buffers := s.searchBuffers st.root
  let inSlot (b : SearchBuffer) := b.tab.group == s.activeGroup && b.tab.index == s.active
  let some added := buffers.find? inSlot | return s.discardSearch
  if added.tab.path != h.path || added.tab.untitled then return s.discardSearch
  let keep := st.buffers.filter fun b => !inSlot b
  if keep.map (·.tab) != (buffers.filter fun b => !inSlot b).map (·.tab) then
    return s.discardSearch
  if let some old := st.buffers.find? inSlot then
    unless s.isSplit && s.docs.size == 1 && old.blank && old.tab.untitled && !old.tab.readOnly do
      return s.discardSearch
  let id := st.nextId
  let s := s.setSearch fun st =>
    { st with buffers, running := some id, nextId := id + 1, summary? := none,
              refresh? := some #[], notices := #[], truncated := false }
  return (s, #[.io (.searchFiles id st.root st.toQuery)])

/-- Search as you type (the `search.searchOnType` of VS Code). This runs on each tick and after each
key:

* IDEiL searches for the text of the query box `Search.typeDelayMs` after its last change. The newer
  search stops the older one.
* An empty box stops the search, and clears the list.
* The focus stays in the box. -/
def searchTypeTick (s : State) : State × Array Cmd :=
  if (s.search.running.isSome || s.search.summary?.isSome) && !s.searchCurrent then
    s.refreshAfterOpen else
  match s.findQueryBox? with
  | none => ({ s with searchTyped? := none }, #[])
  | some cur =>
    if cur.isEmpty then
      let stop : Array Cmd := if s.search.running.isSome then #[.io .searchCancel] else #[]
      ({ s with searchTyped? := none }.setSearch fun st =>
        if st.query.isEmpty && st.running.isNone then st else
        { st with query := "", hits := #[], refresh? := none,
                  truncated := false, running := none, openPaths := #[],
                  pendingOpen := #[], filesDone := 0, filesTotal := 0, buffers := #[],
                  summary? := none, notices := #[] }, stop)
    else
    match Debounce.decide (cur == s.search.query) s.searchTyped? cur s.nowMs Search.typeDelayMs
        false with
    | .idle => (s, #[])
    | .clearPending => ({ s with searchTyped? := none }, #[])
    | .wait p => ({ s with searchTyped? := some p }, #[])
    | .save =>
      let (s', cs) := { s with searchTyped? := none }.startSearch cur
      ({ s' with focus := s.focus }, cs)

/-- Alt-Shift-F: asks for the query. On Enter, it searches at once. The pending wait of a typed
search is removed. A newer search replaces a search that already runs, typed or not, as the Enter of
VS Code searches again. -/
def findInFilesCmd (s : State) : State × Array Cmd :=
  match s.pickAccepted? with
  | some q =>
    let s := { s with pickAccepted? := none, searchTyped? := none }.setSearch
      (fun st => { st with phase := .idle })
    s.startSearch q
  | none => (s.openSearchQuery false, #[])

/-- Group the job's matches by writable tab. A conflict or a read-only copy protects the
whole file. Disk hits have no tab identity. -/
def replacePlan (s : State) : Array (Nat × Array SearchHit) × Array SearchHit := Id.run do
  let mut indexed : Array (Array SearchHit) := Array.replicate s.docs.size #[]
  let mut disk := #[]
  let mut blocked : Std.HashSet String := {}
  if let some r := s.search.summary? then
    for (a, b) in r.aliases do blocked := (blocked.insert a.toString).insert b.toString
  for h in s.search.hits do
    if h.conflict || h.tabs.any (·.readOnly) then continue
    if h.tabs.isEmpty && !blocked.contains h.path.toString then disk := disk.push h
    for t in h.tabs do
      if t.group == s.activeGroup then indexed := indexed.modify t.index (·.push h)
  return (indexed.zipIdx.filterMap fun (hs, i) =>
    if hs.isEmpty then none else some (i, hs), disk)

/-- The buffer hits of the other editor group (its tab indices). -/
def otherPlan (s : State) : Array (Nat × Array SearchHit) :=
  if s.isSplit then s.swapped.replacePlan.1 else #[]

/-- Only the first tab of each source in this group contributes to the count. -/
private def countsTab (group index : Nat) (hits : Array SearchHit) : Bool :=
  (hits[0]!.tabs.find? (·.group == group)).any (·.index == index)

/-- Count a version shared by two groups once, in the focused group. -/
def otherOnlyPlan (s : State) : Array (Nat × Array SearchHit) :=
  s.otherPlan.filter fun (_, hs) => !hs[0]!.tabs.any (·.group == s.activeGroup)

/-- Hits protected by a read-only copy in either group. -/
def readOnlyHits (s : State) : Array SearchHit :=
  s.search.hits.filter fun h => !h.conflict && h.tabs.any (·.readOnly)

/-- Files withheld from a replacement because at least one copy is read-only. -/
def readOnlyPlan (s : State) : Array NotReplaced :=
  (Search.byFile s.readOnlyHits).map fun (p, hs) =>
    { path := p, missed := hs.size, planned := hs.size, why := "open read-only" }

open Ideil.Core.Text (plural)

/-- The most characters that the message of a replace shows of one file name. -/
def nameMax : Nat := 48

/-- The most characters that the prompt and the dialog of a replace show of its query or its
replacement. -/
def queryMax : Nat := 60

/-- The text `t` cut to at most `max` characters and made visible-safe. A text of more than `max`
characters keeps its first `max / 2 - 1` and its last `max / 2` characters, with `…` between them.
Each control character shows as its picture, and each invisible or bidirectional character as its
marker (`Ideil.Term.Screen.safeText`, the text that the GUI draws outside the cells). Thus the text
is the same in the terminal and in the GUI, and it holds no line break. -/
def shownText (max : Nat) (t : String) : String :=
  let n := t.length
  let t := if n ≤ max then t
    else (t.take (max / 2 - 1)).copy ++ "…" ++ (t.drop (n - max / 2)).copy
  Ideil.Term.Screen.safeText t

/-- The file `p` as the message and the dialog of a replace name it: the path relative to `root`,
at most `nameMax` characters, visible-safe (`shownText`). -/
def shownName (root p : System.FilePath) : String :=
  shownText nameMax (Path.relToOr p root)

/-- A query or a replacement `t` as the prompt and the dialog of Replace in Files show it: at most
`queryMax` characters, visible-safe (`shownText`). -/
def shownQuery (t : String) : String := shownText queryMax t

/-- At most three names (`shownName`), then `and N more`. -/
def namesText (root : System.FilePath) (ps : Array System.FilePath) : String :=
  let named := (ps.extract 0 3).toList.map (shownName root)
  ", ".intercalate named ++ (if ps.size > 3 then s!", and {ps.size - 3} more" else "")

/-- The message when the Save All of a quit question did not save every tab, so IDEiL does not
quit: `Not saved, IDEiL stays open: <name> (<reason>), …`. It names at most three tabs of `failed`
(each name cut as `shownName` cuts one, each reason past `queryMax` characters, both visible-safe),
then `, and N more`. When `failed` names no tab, it gives `left`, the count of the tabs that are
still unsaved. -/
def notSavedQuitText (failed : Array (String × String)) (left : Nat) : String :=
  let entry (e : String × String) := s!"{shownText nameMax e.1} ({shownText queryMax e.2})"
  let named := (failed.extract 0 3).toList.map entry
  let more := if failed.size > 3 then s!", and {failed.size - 3} more" else ""
  if failed.isEmpty then
    s!"Not saved, IDEiL stays open: {Ideil.Core.Text.plural left "tab" "tabs"} with unsaved changes"
  else s!"Not saved, IDEiL stays open: {", ".intercalate named}{more}"

/-- One file of the message of a replace (`notChangedText`): its name (`shownName`) and, in
brackets, the reason. Before the reason: `k of n matches: ` when IDEiL replaced the other matches
of the file, `k matches: ` when it replaced none of more than one. -/
def notReplacedEntry (root : System.FilePath) (e : NotReplaced) : String :=
  let count := if e.missed < e.planned then s!"{e.missed} of {plural e.planned "match" "matches"}: "
    else if e.missed > 1 then s!"{e.missed} matches: " else ""
  s!"{shownName root e.path} ({count}{e.why})"

/-- The end of the message of a replace for the files in which it did not replace all the matches:
empty when there are none, else `; not replaced: <file> (<reason>), …`. The files partly replaced
come first, then the others in path order. The message names at most three files
(`notReplacedEntry`), then says how many more files there are and how many matches they hold
(`, and 2 more (3 matches)`). Thus the matches replaced and the matches that the message accounts
for add up to the count of the confirmation. -/
def notChangedText (root : System.FilePath) (skipped : Array NotReplaced) : String :=
  if skipped.isEmpty then "" else
  let partly (e : NotReplaced) := e.missed < e.planned
  let sorted := skipped.qsort fun a b =>
    (partly a && !partly b) || (partly a == partly b && a.path.toString < b.path.toString)
  let named := (sorted.extract 0 3).toList.map (notReplacedEntry root)
  let rest := sorted.extract 3 sorted.size
  let more := if rest.isEmpty then "" else
    s!", and {rest.size} more ({plural (rest.foldl (· + ·.missed) 0) "match" "matches"})"
  s!"; not replaced: {", ".intercalate named}{more}"

/-- The message at the end of a replace: `Replaced N matches in M files`, then the files that it
did not replace all of (`notChangedText`). -/
def replacedText (root : System.FilePath) (hits files : Nat) (skipped : Array NotReplaced) :
    String :=
  s!"Replaced {plural hits "match" "matches"} in {plural files "file" "files"}" ++
    notChangedText root skipped

/-- A replacement must account for every match. The write path needs all preview rows. -/
def replaceProblem? (s : State) : Option String := do
  if s.search.pendingReplace.isSome then return "A replacement is already running"
  if s.search.running.isSome then return "The search is still running; try again when it is done"
  let some r := s.search.summary? | return "Search again before replacing"
  if !s.searchCurrent then return "Files changed. Search again before replacing"
  if let some gap := r.gaps[0]? then return s!"Incomplete search: {gap}"
  if s.search.truncated || r.count != s.search.hits.size then
    return s!"Only {s.search.hits.size} of {r.count} matches shown. Refine the query to replace."
  none

/-- A conflicting copy is excluded even if the other version has no matches. -/
def conflictText (s : State) : String :=
  let r := s.search.summary?.getD { count := 0 }
  let conflicts := r.conflicts
  let showVersion (v : SearchTab × Nat) :=
    s!"{v.1.side} {shownName s.search.root v.1.path} ({v.2})"
  let versions := if conflicts.isEmpty then [] else
    ["Not replaced (different versions): " ++ ", ".intercalate (conflicts.toList.map showVersion)]
  let paths := r.aliases.toList.map fun (a, b) =>
    s!"Not replaced (same file): {shownName s.search.root a} and {shownName s.search.root b}"
  "; ".intercalate (versions ++ paths)

/-- The confirmation prompt: its lines and the matches that the replace changes, or the reason
that there is nothing to replace.

* The first line, `Replace "q" → "r": N matches in M files?`, counts every match of the plan:
  the tabs that can be written, the files on disk, and the tabs open read-only.
* When some of these are in tabs open read-only (`readOnlyPlan`), a second line says how many and
  names the files: `Not replaced (open read-only): K matches in <files>`.
* The number is `N - K`, the matches that the replace changes (the button `Replace N - K`). -/
def replaceConfirmText (s : State) : Except String (Array String × Nat) :=
  if let some e := s.replaceProblem? then .error e else
  let (bufs, disk) := s.replacePlan
  -- a file open in both groups counts one time (`otherOnlyPlan`)
  let mine := bufs.filter fun (i, hs) => countsTab s.activeGroup i hs
  let bufs := mine ++ s.otherOnlyPlan.filter fun (i, hs) => countsTab (1 - s.activeGroup) i hs
  let ro := s.readOnlyPlan
  let k := ro.foldl (· + ·.missed) 0
  let n := bufs.foldl (· + ·.2.size) 0 + disk.size
  let m := bufs.size + Search.fileCount disk
  let conflict := s.conflictText
  let roText := s!"{plural k "match" "matches"} in {namesText s.search.root (ro.map (·.path))}"
  if n == 0 then
    .error (s!"No matches for {shownQuery s.search.query} to replace" ++
      (if k == 0 then "" else s!"; not replaced (open read-only): {roText}") ++
      (if conflict.isEmpty then "" else "; " ++ conflict)) else
  -- the confirmation names the query and the replacement (bounded and visible-safe)
  let first := s!"Replace \"{shownQuery s.search.query}\" → \"{shownQuery s.search.replacement}\": \
    {plural (n + k) "match" "matches"} in {plural (m + ro.size) "file" "files"}?"
  .ok ((#[first] : Array String) ++
    (if conflict.isEmpty then #[] else #[conflict]) ++
    (if ro.isEmpty then #[] else #[s!"Not replaced (open read-only): {roText}"]), n)

/-- The buffer part of a replace: tabs `bufs` of the focused group (one undo step each, with the
hits replaced one time for each buffer). The value is the state, the commands of the active tab, the
matches and the files that were replaced, and the files whose text did not take the edit, with the
reason. -/
def replaceInBufs (s : State) (bufs : Array (Nat × Array SearchHit)) (r : String) :
    State × Array Cmd × Nat × Nat × Array NotReplaced := Id.run do
  let active := s.active
  let mut s := s
  let mut cmds : Array Cmd := #[]
  let mut nb := 0
  let mut fb := 0
  let mut failed : Array NotReplaced := #[]
  for (i, hs) in bufs do
    s := { s with active := i }
    s := s.modifyDoc fun d => { d with undo := d.undo.breakGroup }
    -- the tab's text with the hits replaced, and how many were
    let (lines, k) := Search.replaceHits s.buf.lines hs r s.search.toQuery
    let (s', cs) ← match s.tryEdit (fun b =>
        let b' := { b with lines }
        b'.setCursor (b'.clamp b.cur)) .other with
      | .ok r => pure r
      | .error why =>
        failed := failed.push { path := s.doc.path, missed := hs.size, planned := hs.size, why }
        continue
    -- (the edit moved the tab's version tag itself, `EditorDoc.withText`, also for a tab that is
    -- not shown, which no `Cmd.docChanged` reaches)
    s := s'.modifyDoc fun d => { d with undo := d.undo.breakGroup }
    if i == active then cmds := cmds ++ cs
    if countsTab s.activeGroup i hs then
      nb := nb + k
      fb := fb + 1
  return ({ s with active }, cmds, nb, fb, failed)

/-- Accept only the active dialog and its exact request. Consume its token before editing the
open documents and sending disk matches to the shell. Without a token no edit is possible. -/
def doReplace (s : State) (token : Nat := 0) : State × Array Cmd := Id.run do
  let some request := s.search.request? | return (s, #[])
  if request.token != token || s.search.phase != .confirm ||
      !s.dialog?.any (fun d => d.buttons.any (·.2 == .replaceAll token)) then return (s, #[])
  let current := s.search.request token == some request
  let s := s.setSearch fun st => { st with request? := none, phase := .idle }
  let s := { s with mode := .normal, message := "" }
  if !current then return s.say "Search changed. Confirm the replacement again."
  if let some e := s.replaceProblem? then return s.say e
  let r := s.search.replacement
  let (bufs, disk) := s.replacePlan
  let ro := s.readOnlyPlan
  -- Count agreeing tabs once. Conflicting versions never enter either plan.
  let only := s.otherOnlyPlan
  let shared := s.otherPlan.filter fun (i, _) => !only.any (·.1 == i)
  let (s, nb0, fb0, no0) := if only.isEmpty then (s, 0, 0, #[]) else
    let (s2, _, n, f, no) := s.swapped.replaceInBufs only r
    (s2.swapped, n, f, no)
  let (s, no1) := if shared.isEmpty then (s, #[]) else
    let (s2, _, _, _, no) := s.swapped.replaceInBufs shared r
    (s2.swapped, no)
  -- then the focused group's
  let (s, cmds, n1, f1, no2) := s.replaceInBufs bufs r
  -- a file whose text did not take the edit is named, one time, with those open read-only
  let ro := (no0 ++ no1 ++ no2).foldl (init := ro) fun ro x =>
    if ro.any (·.path == x.path) then ro else ro.push x
  let (nb, fb) := (nb0 + n1, fb0 + f1)
  let mut s := s
  if disk.isEmpty then
    let s1 := s.withMessage (replacedText s.search.root nb fb ro)
    let (s2, c) := s1.startSearch s1.search.query
    return (s2, cmds ++ c)
  let id := s.search.nextId
  s := s.setSearch fun st =>
    { st with nextId := id + 1, pendingReplace := some (id, nb, fb, ro) }
  return (s.withMessage "Replacing in files…",
    cmds.push (.io (.replaceInFiles id s.search.root disk r s.search.toQuery)))

/-- Replace in Files: the query (always asked, pre-filled), the replacement, the confirmation, and
then the replace. -/
def replaceInFilesCmd (s : State) : State × Array Cmd :=
  match s.pickAccepted? with
  | none =>
    -- always show the query step, pre-filled (selected) with the current
    -- query, so a replace never silently reuses an old search
    (s.openSearchQuery true, #[])
  | some t =>
    let s := { s with pickAccepted? := none }
    match s.search.phase with
    | .askQuery _ =>
      if t.isEmpty then s.startSearch t else
      -- the same query with a finished search: keep its hits, no new search
      let (s, cs) := if t == s.search.query && s.search.summary?.isSome && s.searchCurrent
        then (s, #[]) else s.startSearch t
      let s := s.setSearch fun st => { st with phase := .askReplacement }
      let title := s!"Replace {shownQuery t} in files with (Enter continues, Esc cancels)"
      ((s.openQuickPick (.input title fun _ => some .replaceInFiles)
          (query := s.search.replacement)).withInputRow "[Replace]", cs)
    | .idle => (s, #[])
    | .askReplacement =>
      let s := s.setSearch fun st => { st with replacement := t }
      match s.replaceConfirmText with
      | .error e => ({ (s.setSearch fun st => { st with phase := .idle }) with message := e }, #[])
      | .ok (body, n) =>
        -- a dialog with `[Replace N] [Cancel]` (Enter confirms, Esc cancels, as the input did)
        let (s, token) := s.nextJob
        let s := s.setSearch fun st => { st with phase := .confirm, request? := st.request token }
        (s.openDialog { title := "Replace in Files", body,
                        buttons := #[(s!"Replace {n}", .replaceAll token),
                                     ("Cancel", .cancel)] }, #[])
    | .confirm => (s, #[])

/-- The answers of the search and replace jobs, or `none` for other messages. Stale ids are removed.
-/
def searchMsg (s : State) (m : AppMsg) : Option (State × Array Cmd) :=
  match m with
  | .mentions msg name n =>  -- completes the references / rename message
    some (if s.message == msg then s.withMessage (State.mentionsText msg name n) else s, #[])
  | .searchBatch id hits _ done total =>
    if s.search.running != some id then some (s, #[]) else
    if !s.searchCurrent then some s.refreshAfterOpen else
    some (s.setSearch fun st =>
      let st := { st with filesDone := done, filesTotal := total }
      match st.refresh? with
      | some rows => { st with refresh? := some (rows ++ hits) }
      | none => { st with hits := st.hits ++ hits }, #[])
  | .searchDone id hits summary =>
    if s.search.running != some id then some (s, #[]) else
    if !s.searchCurrent then some s.refreshAfterOpen else
    let hs := s.search.refresh?.getD s.search.hits ++ hits
    let n := summary.count
    let s := s.setSearch fun st =>
      let st := { st with hits := hs, truncated := n > hs.size, running := none,
                          summary? := some summary, refresh? := none }
      { st with notices := Search.details st }
    let sel := min s.panel.searchSel (hs.size + Search.noticeCount s.search - 1)
    let s := { s with panel := { s.panel with searchSel := sel } }
    let shown := s.build.visible && s.panel.tab == .search
    let note := if !summary.gaps.isEmpty then " (incomplete)"
      else if !summary.conflicts.isEmpty then " (different versions)" else ""
    some (if shown then s else
      s.withMessage s!"Search finished: {plural n "result" "results"}{note}", #[])
  | .replacedOnDisk id files hits skipped =>
    match s.search.pendingReplace with
    | some (pid, nb, fb, ro) =>
      if pid != id then some (s, #[]) else
      let s := s.setSearch fun st => { st with pendingReplace := none }
      let s := s.withMessage (replacedText s.search.root (nb + hits) (fb + files) (ro ++ skipped))
      some (s.startSearch s.search.query)
    | none => some (s, #[])
  | _ => none

end State

namespace RunSearch

/-- Find and Replace in Files, Search: Run Last Search Again, and the toggles of the Search tab. The
value is `none` for the other commands. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .searchAgain =>
    if s.panel.search.query.isEmpty then some (s.say "No search to run again (Find in Files first)")
    else some (s.startSearch s.panel.search.query)
  | .findInFiles => some s.findInFilesCmd
  | .replaceInFiles => some s.replaceInFilesCmd
  | .searchToggleCase | .searchToggleWord | .searchToggleRegex => some (s.searchToggle c)
  | _ => none

end RunSearch

end Ideil.UI
