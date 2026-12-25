/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.Buffer
import Ideil.Term.Screen
import Ideil.Term.Width
import Ideil.UI.Theme
import Ideil.UI.Fuzzy
import Ideil.UI.FuzzyScore
import Ideil.UI.KeyMap
import Ideil.UI.PickKind
import Ideil.UI.RowScroll
import Ideil.UI.WorkspaceSymbols
import Ideil.Core.Text

/-!
# QuickPick

One widget for these pickers:

* the command palette (F1);
* quick open (Ctrl-P), with the `>` commands, `@` symbols, `#` workspace symbols and `:` line
  prefixes;
* the outline (Ctrl-T) and go to line (Ctrl-G);
* the Open Folder and Open File path prompt;
* one-line input prompts (rename, Find in Files, the commit message, and others).

This file holds the state, the filter and the drawing. `Ideil/UI/Update.lean` handles the keys,
because Enter runs a `Command`, and that must have `Command.run`.

The box is centered and `min 70 (cols - 4)` wide. It has a title row, the input row and up to 12
item rows (fewer when the window is small). When the command bar is shown, the box hangs under the
center box of the bar instead (`drawAnchored`). Then the input is on the row of the bar. `geometry`
gives the rows that both the drawing and the mouse use.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

/-- What a quick-pick list shows. -/
inductive QuickPick.Mode where
  /-- The command palette. -/
  | commands
  /-- Quick open: files. -/
  | files
  /-- The symbols of the active document. -/
  | symbols
  /-- Go to line. -/
  | line
  /-- The declarations of the whole workspace (`#`, Go to Symbol in Workspace). -/
  | wsSymbols
  /-- A one-line prompt. Enter runs the command that `onAccept` gives for the text. -/
  | input (prompt : String) (onAccept : String → Option Command)
deriving Inhabited

namespace QuickPick.Mode

/-- A number for each mode, for `BEq` (the function of an `input` mode is not comparable). -/
def tag : Mode → Nat
  | .commands => 0 | .files => 1 | .symbols => 2 | .line => 3 | .input _ _ => 4
  | .wsSymbols => 5

instance : BEq Mode where
  beq a b := match a, b with
    | .input p _, .input q _ => p == q
    | a, b => a.tag == b.tag

instance : Repr Mode where
  reprPrec m _ := match m with
    | .commands => "commands" | .files => "files" | .symbols => "symbols" | .line => "line"
    | .wsSymbols => "wsSymbols"
    | .input p _ => s!"input {repr p}"

end QuickPick.Mode

/-- What Enter on an item does. -/
inductive PickAction where
  /-- Run command `c`. -/
  | command (c : Command)
  /-- Switch to open tab `i` (quick open). -/
  | tab (i : Nat)
  /-- Move the cursor to `p` in the active document (go to line, a symbol). -/
  | jump (p : Pos)
  /-- Open a file in a tab, or focus its tab (quick open). -/
  | openPath (p : System.FilePath)
  /-- A definition target in a file (`readOnly`: outside the workspace). -/
  | openAt (p : System.FilePath) (pos : Pos) (readOnly : Bool)
  /-- Apply code action `i` of the cursor line (`EditorDoc.codeActions`). -/
  | codeAction (i : Nat)
  /-- Give the loft in the active CAD view the kind named `id` (`Cad.LoftChoice.id`). -/
  | cadLoft (id : String)
  /-- Open the form of the operation `id` of a part for a feature below the one called `after`. -/
  | cadInsert (id after : String)
  /-- Hide or show the body `name` of the part in the active CAD view. -/
  | cadBody (name : String)
  /-- Ask for the color of these bodies. -/
  | cadBodyColorOf (names : Array String)
  /-- Write the color of these bodies into the document, or take it out (`none`). -/
  | cadBodyColor (names : Array String) (color? : Option String)
  /-- Nothing (a hint row). -/
  | none
  /-- Make `p` the workspace folder (`[Open this folder]` of the path prompt, or a recent project).
  -/
  | openFolder (p : System.FilePath)
  /-- The path prompt lists directory `p` (a directory row, `..`). -/
  | descend (p : System.FilePath)
  /-- Forget a recent project (`project`) or file (a `×` of Open Recent). -/
  | forgetRecent (p : System.FilePath) (project : Bool)
  /-- The `×` of an MRU row: remove `key` from the recently used commands. -/
  | forgetMru (key : String)
  /-- Jump to declaration `name` of the project at `root` (the `Lean` of a web page). -/
  | leanDecl (root : System.FilePath) (name : String)
  /-- Open a workspace symbol (`WsRow`): file `p` at the name on 0-based `line`. Column `col` is in
  UTF-16 code units when `utf16`, and otherwise in codepoints. -/
  | openSymbol (p : System.FilePath) (line col : Nat) (utf16 : Bool) (readOnly : Bool)
deriving Repr, BEq, Inhabited

/-- One row of a quick pick. -/
structure PickItem where
  /-- The text of the row (what the query filters). -/
  label : String
  /-- Right-aligned, dimmed (the keys of a command, the path of a file). -/
  detail : String := ""
  /-- What Enter (or a click) on the row does. -/
  action : PickAction := .none
  /-- A `×` cell at the end of the row. A press there runs this action, and the pick stays open
  (forget an MRU entry, forget a recent path). `none` means that there is no `×`. -/
  closeAction : Option PickAction := none
deriving Repr, BEq, Inhabited

/-- Where the rows of a quick pick are on the screen (`QuickPickState.geometry`). -/
structure PickGeo where
  /-- The box, in screen cells. -/
  box : Rect
  /-- The screen row of the input row. -/
  inputRow : Nat
  /-- The screen row of the first item row. -/
  firstItem : Nat
  /-- The number of item rows. -/
  nRows : Nat
  /-- The width of the text of a row, in cells. -/
  inner : Nat
  /-- The column at which the text of a row starts. -/
  x0 : Nat
deriving Repr, BEq, Inhabited

/-- An open quick pick. -/
structure QuickPickState where
  /-- What the list shows (quick open: see `effMode`). -/
  mode : QuickPick.Mode := .commands
  /-- True if the picker was opened as quick open (Ctrl-P). Then the first character of the query
  picks the mode. -/
  quickOpen : Bool := false
  /-- The query as shown. -/
  query : String := ""
  /-- The rows before the filter. -/
  items : Array PickItem := #[]
  /-- (item index, score), best first. -/
  filtered : Array (Nat × Nat) := #[]
  /-- The selected row, an index into `filtered`. -/
  sel : Nat := 0
  /-- The first row shown, an index into `filtered`. -/
  scroll : Nat := 0
  /-- (GUI) The points of the first shown row that the wheel scrolled out above the list (less than
  the row height). The list scrolls by points (`scrollByPt`). The value is 0 at rest, after a key
  and in the terminal. -/
  scrollSub : Nat := 0
  /-- The cursor before a go-to-line preview. Esc puts it back. -/
  previewOrigin? : Option Pos := none
  /-- The files that quick open lists: the open tabs and the workspace scan. -/
  files : Array PickItem := #[]
  /-- Shown instead of `files` when the query is empty (recent files). -/
  recent : Array PickItem := #[]
  /-- True if the workspace scan runs. -/
  scanning : Bool := false
  /-- The symbols of the active document. -/
  symbols : Array PickItem := #[]
  /-- True if the outline was asked for and did not arrive yet. -/
  symbolsLoading : Bool := false
  /-- The line count of the active document (go-to-line hints). -/
  lineCount : Nat := 1
  /-- The 0-based line of the cursor in the active document (go-to-line hints). -/
  curLine : Nat := 0
  /-- True if the query is selected from `selFrom` on (a pre-filled input, such as the old name for
  rename). Typed text replaces the selected part, Backspace clears it, and Left, Right, Home and End
  keep it.
  -/
  selectAll : Bool := false
  /-- Where the selection starts in the query, in characters, when `selectAll` is set. The value 0
  selects the whole query. The export prompt selects only the file name after its folder. -/
  selFrom : Nat := 0
  /-- The query as prefilled with a file name (the export prompt). `""` means none. When the query
  is unchanged, a `/` typed or an absolute path pasted at its end starts the text again. Thus an
  absolute path replaces the prefilled name. -/
  prefill : String := ""
  /-- True if the picker was opened in the GUI. Then the palette shows the keys of the GUI and its
  own commands. -/
  gui : Bool := false
  /-- A title instead of the title of the mode (the Color Theme list). -/
  titleOverride? : Option String := none
  /-- True if Enter came in Go to File when the workspace scan ran and nothing matched yet. Then the
  answer of the scan opens the top match of the query (`State.scanArrived`). Typed text clears this
  flag.
  -/
  acceptOnScan : Bool := false
  /-- An Open Folder or Open File path prompt (`.input` mode) that lists this directory
  (`State.pathPrompt`). Its rows are `[Open this folder]` (folder kind), `..` and the entries. -/
  pathDir? : Option System.FilePath := none
  /-- What the path prompt picks. -/
  pathKind : PickKind := .folder
  /-- The listing of `pathDir?` (`(name, isDir)`, sorted), after it arrived. -/
  pathEntries : Array (String × Bool) := #[]
  /-- The recently used command keys, newest first (`State.commandMru`). The palette lists them
  first (`commandItems`). -/
  mru : Array String := #[]
  /-- The one item row of an input prompt (this label, with the query as its detail). A click on it
  accepts the query as Enter does (mouse parity). `none` means that there is no row. -/
  inputRow? : Option String := none
  /-- The workspace symbols found for the newest answered query (`withWsAnswer`). -/
  wsItems : Array PickItem := #[]
  /-- The row above them: the modules that are not built (`WsAnswer.unbuiltText`), or the reason
  that there is no answer. -/
  wsNote : Option String := none
  /-- The id and query of the newest workspace symbol request (`State.wsSymReq?`). -/
  wsAsked : Option (Nat × String) := none
  /-- The id of the newest answer shown. -/
  wsGot : Nat := 0
  /-- The query typed but not yet sent, and the time (`nowMs`) of its last change. It is sent
  `QuickPick.wsDelayMs` after the last key. -/
  wsPending : Option (String × Nat) := none
deriving Repr, BEq, Inhabited

namespace QuickPick

/-- Go to Symbol in Workspace sends its request this long (ms) after the last key. This is the delay
of the workspace symbol quick access of VS Code. -/
def wsDelayMs : Nat := 200

/-- The largest number of shown item rows. -/
def maxRows : Nat := 12

/-- The title of the command palette. -/
def commandsTitle : String := "IDEiL commands (type to filter, Esc closes)"

/-- The palette items: each command with its keys. In the TUI, these are the keys of the terminal,
and there is no GUI-only command (zoom). In the GUI, these are the keys of the GUI (`Cmd-…`). -/
def commandItems (gui : Bool := false) (mru : Array String := #[]) : Array PickItem :=
  let shown := fun (c : Command) => (gui || !c.guiOnly) && !c.hidden
  let item := fun (c : Command) =>
    ({ label := c.title, detail := ", ".intercalate (KeyMap.shellKeysFor gui c).toList,
       action := .command c } : PickItem)
  -- the recently used commands first (newest first), each with a `×`; then the
  -- others in `Command.all` order. `Fuzzy.rank` keeps this order for equal scores.
  let recent := (mru.filterMap Command.ofKey?).filter shown
  if recent.isEmpty then (Command.all.filter shown).map item else
  let tag := fun (it : PickItem) (t : String) =>
    { it with detail := if it.detail.isEmpty then t else it.detail ++ "  " ++ t }
  let firsts := recent.map fun c =>
    { tag (item c) "recently used" with closeAction := some (.forgetMru c.key) }
  let others := ((Command.all.filter shown).filter fun c => !recent.contains c).map item
  firsts ++ others.modify 0 (tag · "other commands")

/-- The workspace symbols that match query `q`, in the order of the picker of VS Code. The order
comes from these values, in turn:

* the fuzzy score (`FuzzyScore.symbolScore?`);
* the name in lower case, then the name;
* the file;
* the order of the server (`compareSymbols` after the order of `getWorkspaceSymbols`).

The empty query lists nothing. -/
def wsRank (q : String) (items : Array PickItem) : Array (Nat × Nat) :=
  if q.isEmpty then #[] else
  -- the query prepared once, not for every row
  let sq := FuzzyScore.symbolQuery q
  let scored := items.zipIdx.filterMap fun (it, i) =>
    (FuzzyScore.symbolScoreIn? sq it.label it.detail).map fun sc => (i, sc, it.label.toLower)
  let sorted := scored.qsort fun (i, a, la) (j, b, lb) =>
    if a != b then a > b else
    if la != lb then la < lb else
    let x := items[i]!
    let y := items[j]!
    if x.label != y.label then x.label < y.label else
    if x.detail != y.detail then x.detail < y.detail else i < j
  sorted.map fun (i, sc, _) => (i, sc.toNat)

/-- Parses `N` or `N:C` (1-based) for go to line. -/
def parseLine (t : String) : Option (Nat × Option Nat) :=
  match (t.trimAscii.toString.splitOn ":").map String.toNat? with
  | [some n] => some (n, none)
  | [some n, some c] => some (n, some c)
  | [some n, none] => some (n, none)
  | _ => none

end QuickPick

namespace QuickPickState

open QuickPick

/-- The mode that is shown. Quick open changes the mode by the first character of the query. -/
def effMode (q : QuickPickState) : QuickPick.Mode :=
  if !q.quickOpen then q.mode else
  match q.query.toList with
  | '>' :: _ => .commands
  | '@' :: _ => .symbols
  | '#' :: _ => .wsSymbols
  | ':' :: _ => .line
  | _ => .files

/-- The text that filters the list (the query without its mode prefix). -/
def filterText (q : QuickPickState) : String :=
  if q.quickOpen &&
      (match q.query.toList with
        | c :: _ => c == '>' || c == '@' || c == '#' || c == ':'
        | [] => false)
  then String.ofList (q.query.toList.drop 1) else q.query

/-- True if a workspace symbol request has no answer yet. -/
def wsWaiting (q : QuickPickState) : Bool :=
  q.wsPending.isSome || match q.wsAsked with
  | some (id, _) => q.wsGot < id
  | none => false

/-- The text of the title row (`titleOverride?`, otherwise the title of the mode). -/
def title (q : QuickPickState) : String :=
  if let some t := q.titleOverride? then t else
  match q.effMode with
  | .commands => commandsTitle
  | .files => "Go to file (> commands, @ symbols, : line)"
  | .symbols => "Go to symbol in file"
  | .wsSymbols => "Go to symbol in workspace"
  | .line => "Go to line (Enter jumps, Esc returns)"
  | .input p _ => p

/-- Shown instead of the items when there are none. -/
def emptyText (q : QuickPickState) : String :=
  match q.effMode with
  | .commands => "No matching commands"
  | .files => if q.scanning then "Scanning the workspace… (F5 rescans)" else "No matching files"
  | .symbols =>
    if !q.symbols.isEmpty then "No matching symbols"
    else if q.symbolsLoading then "Loading symbols…" else "No symbols"
  | .line => ""
  | .wsSymbols =>
    if q.wsWaiting && !q.filterText.isEmpty then "Searching the workspace's declarations…"
    else "No matching workspace symbols"
  | .input _ _ => "Enter accepts, Esc cancels"

/-- The go-to-line target for the current query, clamped to the document. -/
def lineTarget? (q : QuickPickState) : Option Pos :=
  match parseLine q.filterText with
  | some (n, c) =>
    let l := (max n 1) - 1
    some ⟨min l (q.lineCount - 1), (c.getD 1) - 1⟩
  | none => none

/-- The query of the path prompt, split at its last `/`: the directory part (with the `/`) and the
name typed after it. -/
def pathSplit (query : String) : String × String :=
  let cs := query.toList
  match (List.range cs.length).reverse.find? (fun i => cs[i]! == '/') with
  | some i => (String.ofList (cs.take (i + 1)), String.ofList (cs.drop (i + 1)))
  | none => ("", query)

/-- The rows of the path prompt for directory `d`. The first component is the number of fixed rows,
which stay first and are not filtered.

* When no name is typed, the fixed rows are `[Open this folder]` (folder kind) and `..`.
* Then come the entries, filtered by the typed name (`Fuzzy.rank`). Directories show as `name/`, and
  files show only for the file kind. -/
def pathRows (q : QuickPickState) (d : System.FilePath) : Nat × Array PickItem :=
  let base := (pathSplit q.query).2
  let ds := d.toString
  let fixed : Array PickItem :=
    if !base.isEmpty then #[] else
    (if q.pathKind == .folder then
      #[{ label := "[Open this folder]", detail := ds, action := .openFolder d }] else #[]) ++
    (if ds == "/" then #[] else
      #[{ label := "..", detail := "parent folder", action := .descend (d.parent.getD "/") }])
  let es := q.pathEntries.filter fun (_, isDir) => isDir || q.pathKind != .folder
  let items := es.map fun (n, isDir) =>
    if isDir then ({ label := n ++ "/", action := .descend (d / n) } : PickItem)
    else { label := n, action := .openPath (d / n) }
  (fixed.size, fixed ++ items)

/-- Calculates the items and the filtered list again after the query changed. -/
def refresh (q : QuickPickState) : QuickPickState :=
  match q.pathDir? with  -- the path prompt
  | some d =>
    let (nf, items) := q.pathRows d
    let base := (pathSplit q.query).2
    let ranked := Fuzzy.rank base ((items.extract nf items.size).map (·.label))
    let filtered := (Array.range nf).map (·, 0) ++ ranked.map fun (i, sc) => (i + nf, sc)
    { q with items, filtered, sel := 0, scroll := 0, scrollSub := 0 }
  | none =>
  let items : Array PickItem := match q.effMode with
    | .commands => commandItems q.gui q.mru
    | .files => if q.filterText.isEmpty && !q.recent.isEmpty then q.recent else q.files
    | .symbols => q.symbols
    | .wsSymbols => q.wsItems
    | .line =>
      match q.lineTarget? with
      | some p => #[{ label := s!"Go to line {p.line + 1}" ++
          (if p.col > 0 then s!", column {p.col + 1}" else ""), action := .jump p }]
      | none =>
        #[{ label :=
          s!"Current line: {q.curLine + 1}. Type a line number between 1 and {q.lineCount}" }]
    | .input _ _ =>
      (q.inputRow?.map fun l => #[({ label := l, detail := q.query } : PickItem)]).getD #[]
  let filtered := match q.effMode with
    | .line | .input _ _ => items.zipIdx.map fun (_, i) => (i, 0)
    | .wsSymbols => QuickPick.wsRank q.filterText items
    | m => Fuzzy.rank q.filterText (items.map (·.label)) (path := m == .files)
  -- the workspace symbols' note row stays above the rows found (seen with a thousand rows), the
  -- selection on the first of them
  let (items, filtered, sel) := match q.effMode, q.wsNote with
    | .wsSymbols, some n =>
      if q.filterText.isEmpty then (items, filtered, 0) else
      (items.push { label := n }, #[(items.size, 0)] ++ filtered, if filtered.isEmpty then 0 else 1)
    | _, _ => (items, filtered, 0)
  { q with items, filtered, sel, scroll := 0, scrollSub := 0 }

/-- The answer `a` of the bridge to a workspace symbol request: its rows. An answer older than the
shown answer is removed. An answer older than the newest request is shown until the answer of that
request arrives. -/
def withWsAnswer (q : QuickPickState) (a : WsAnswer) : QuickPickState :=
  if a.id ≤ q.wsGot || !(q.wsAsked.any (a.id ≤ ·.1)) then q else
  let items := a.rows.map fun r =>
    ({ label := r.name, detail := r.detail,
       action := .openSymbol r.path r.line r.col r.utf16 r.readOnly } : PickItem)
  let note := match a.message? with
    | some m => some m
    | none => if a.unbuilt > 0 then some (WsAnswer.unbuiltText a.unbuilt) else none
  { q with wsItems := items, wsNote := note, wsGot := a.id }.refresh

/-- The selected item, if any. -/
def selected? (q : QuickPickState) : Option PickItem :=
  q.filtered[q.sel]?.bind fun (i, _) => q.items[i]?

/-- The item rows that the box shows in a window with `rows` rows (at least 1 for the empty text).
-/
def itemRows (q : QuickPickState) (rows : Nat) : Nat :=
  let room := (rows - 1) - min (rows - 1) 4
  max 1 (min (min maxRows (max q.filtered.size 1)) room)

/-- Moves the selection by `d` (clamped), and keeps it in the window of `rows` item rows. -/
def moveSel (q : QuickPickState) (d : Int) (rows : Nat) : QuickPickState :=
  let n := q.filtered.size
  if n == 0 then q else
  let sel := min (n - 1) (Int.toNat (Int.ofNat q.sel + d))
  let rows := max rows 1
  let scroll := if sel < q.scroll then sel else
    if sel ≥ q.scroll + rows then sel + 1 - rows else q.scroll
  -- the part of a row stays while the first row does, unless the selection is on it (shown whole)
  { q with sel, scroll,
           scrollSub := if scroll == q.scroll && sel != scroll then q.scrollSub else 0 }

/-- The box rectangle (x, y, w, h) for a `cols × rows` window. -/
def rect (q : QuickPickState) (cols rows : Nat) : Nat × Nat × Nat × Nat :=
  let w := min 70 (cols - min cols 4)
  let h := min (q.itemRows rows + 4) (rows - min rows 1)
  ((cols - w) / 2, (rows - 1 - min (rows - 1) h) / 2, w, h)

/-- A greedy word wrap of `t` into lines of at most `w` columns (a longer word is cut). -/
def wrapWords (w : Nat) (t : String) : Array String := Id.run do
  let w := max w 1
  let mut out : Array String := #[]
  let mut cur := ""
  for word in t.splitOn " " do
    let cw := Ideil.Term.listWidth cur.toList
    let ww := Ideil.Term.listWidth word.toList
    if cur.isEmpty then cur := word
    else if cw + 1 + ww ≤ w then cur := cur ++ " " ++ word
    else
      out := out.push cur
      cur := word
  out := out.push cur
  return out

/-- In the command bar, the title goes on the bar row (dim, on the right) when it fits next to the
query. Otherwise, it is drawn on its own rows under the input, wrapped to the box (at most 3 rows).
This occurs for the input prompts: Replace and Find in Files, the commit message, and the replace
confirmation with its match count. These are those rows (empty when the title fits). -/
def anchoredTitleRows (q : QuickPickState) (w : Nat) : Array String :=
  let inner := w - min w 4
  let tw := Ideil.Term.listWidth q.title.toList
  if q.title.isEmpty || q.query.length + tw + 6 ≤ inner then #[]
  else (wrapWords inner q.title).extract 0 3

/-- The box (x, y, w, h) that hangs under the center box `(x, y, w)` of the command bar. The input
row is on the row of the bar. Then come the title rows (`anchoredTitleRows`) and the item rows. -/
def anchoredRect (q : QuickPickState) (anchor : Nat × Nat × Nat) (rows : Nat) :
    Nat × Nat × Nat × Nat :=
  let (x, y, w) := anchor
  (x, y, w, min (q.itemRows rows + 1 + (q.anchoredTitleRows w).size) (rows - min rows (y + 2)))

/-- The rows that `drawCursor` draws for a `cols × rows` window. `anchor` is the center box of the
command bar (`Layout.barAnchor?`). The value is `none` when the box is too small to draw.

* Centered: the title is on `y + 1`, the input on `y + 2`, and the items from `y + 3` (`h - 4`
  rows).
* Anchored: the input is on the bar row, then the title rows that do not fit there, then
  `h - 1 - titleRows` item rows. -/
def geometry (q : QuickPickState) (cols rows : Nat)
    (anchor : Option (Nat × Nat × Nat) := none) : Option PickGeo :=
  match anchor with
  | some a =>
    let (x, y, w, h) := q.anchoredRect a rows
    if w < 8 || h < 2 then none else
    let tn := min (q.anchoredTitleRows w).size (h - 1)
    some { box := ⟨x, y, w, h⟩, inputRow := y, firstItem := y + 1 + tn, nRows := h - 1 - tn,
           inner := w - 4, x0 := x + 2 }
  | none =>
    let (x, y, w, h) := q.rect cols rows
    if w < 8 || h < 4 then none else
    some { box := ⟨x, y, w, h⟩, inputRow := y + 2, firstItem := y + 3, nRows := h - 4,
           inner := w - 4, x0 := x + 2 }

/-- The column of the `×` cell of a row (`PickItem.closeAction`). -/
def _root_.Ideil.UI.PickGeo.closeCol (g : PickGeo) : Nat := g.box.x + g.box.w - 3

/-- The filtered index of the item drawn under screen cell (col, row). Also `true` if the cell is
the `×` of the row (only for an item with a `closeAction`). The value is `none` on the title and
input rows, on an empty row, or outside the box.

With `next`, the point is on the row after the last whole row. This row is shown in part when the
list is scrolled by part of a row (`Mouse.nextRow`). Then `row` is the row of the last whole row. -/
def rowAt (q : QuickPickState) (g : PickGeo) (col row : Nat) (next : Bool := false) :
    Option (Nat × Bool) :=
  if !g.box.contains col row || row < g.firstItem || row ≥ g.firstItem + g.nRows then none else
  let k := q.scroll + (row - g.firstItem) + (if next && q.scrollSub > 0 then 1 else 0)
  match q.filtered[k]? with
  | some (i, _) =>
    let onClose := (q.items[i]?.bind (·.closeAction)).isSome && col == g.closeCol
    some (k, onClose)
  | none => none

/-- The wheel moves the window of `rows` item rows by `d` (clamped to the list). The selection stays
where it is, also outside the window. In VS Code, the wheel also moves the view, and a key brings
the selection back. -/
def scrollBy (q : QuickPickState) (d : Int) (rows : Nat) : QuickPickState :=
  let n := q.filtered.size
  let rows := max rows 1
  if n ≤ rows then q else
  { q with scroll := min (n - rows) (Int.toNat (Int.ofNat q.scroll + d)), scrollSub := 0 }

/-- The wheel with pixel chrome. The position of the list moves by `d` points over rows of `h`
points (`RowScroll.move`). It stays between the top and the first row of the last window of `rows`
rows. The selection stays where it is. -/
def scrollByPt (q : QuickPickState) (d : Int) (rows h : Nat) : QuickPickState :=
  let n := q.filtered.size
  let rows := max rows 1
  if n ≤ rows then q else
  let (scroll, scrollSub) := RowScroll.move (fun _ => h) (n - rows) q.scroll q.scrollSub d
  { q with scroll, scrollSub }

/-- One item row at screen row `y`:

* the label;
* the detail, right-aligned when it fits (in `dst`);
* for an item with a `closeAction`, the `×` cell at `PickGeo.closeCol`. Then the detail ends 2 cells
  earlier, and the `×` is bold on the selected row. -/
def drawItem (scr : Screen) (g : PickGeo) (y : Nat) (it : PickItem) (st dst : Style)
    (sel : Bool := false) : Screen := Id.run do
  let inner := g.inner
  let mut scr := scr.putStr y g.x0 it.label st inner
  let close := it.closeAction.isSome && inner ≥ 4
  let room := if close then inner - 2 else inner
  let lw := Ideil.Term.listWidth it.label.toList
  -- a `keys  tag` detail (`recently used`, `other commands`) that does not fit
  -- keeps its tag: the key hint goes first
  let fits (d : String) := lw + 2 + Ideil.Term.listWidth d.toList ≤ room
  let tag := (it.detail.splitOn "  ").getLast?.getD ""
  let detail := if fits it.detail then it.detail else
    if fits tag || tag != "recently used" then tag else "recent"
  let dw := Ideil.Term.listWidth detail.toList
  if !detail.isEmpty && fits detail then
    scr := scr.putStr y (g.x0 + room - dw) detail dst dw
  if close then
    scr := scr.set y g.closeCol { ch := '×', style := { dst with bold := sel } }
  return scr

/-- The quick pick in the command bar: `> query` inside the center box of the bar (with the title
dim on its right when it fits). The items are under it, at the same width, in popup colors. -/
def drawAnchored (scr : Screen) (q : QuickPickState) (th : Theme) (rows : Nat)
    (anchor : Nat × Nat × Nat) : Screen × Option (Nat × Nat) := Id.run do
  -- the rows come from `geometry` (the mouse uses the same numbers)
  let some g := q.geometry 0 rows (some anchor) | return (scr, none)
  let ⟨x, y, w, h⟩ := g.box
  let inner := g.inner
  let bar : Style := th.commandBar
  let mut scr := scr.fill y x w { ch := ' ', style := bar }
  let qs := q.query.toList
  let tw := Ideil.Term.listWidth q.title.toList
  let room := if qs.length + tw + 6 ≤ inner then inner - tw - 2 else inner
  if room < inner then
    scr := scr.putStr y (x + 2 + inner - tw) q.title { bar with fg := th.dim.fg } tw
  let off := if qs.length + 3 > room then qs.length + 3 - room else 0
  scr := scr.putStr y (x + 2) "> " bar room
  scr := scr.putStr y (x + 4) (String.ofList (qs.drop off)) bar (room - min room 2)
  -- the selected part in the selection colours
  if q.selectAll then
    let from_ := max q.selFrom off
    let col := Ideil.Term.listWidth ((qs.drop off).take (from_ - off))
    let qst : Style := { bg := th.selection.bg, reverse := th.selection.reverse }
    scr := scr.putStr y (x + 4 + col) (String.ofList (qs.drop from_)) qst
      (room - min room (2 + col))
  for r in [0:h - 1] do
    scr := scr.fill (y + 1 + r) x w { ch := ' ', style := th.popup }
  -- a title that does not fit on the bar row gets its own rows
  let trows := q.anchoredTitleRows w
  let tn := g.firstItem - (y + 1)
  for r in [0:tn] do
    scr := scr.putStr (y + 1 + r) (x + 2) trows[r]! { th.popup with bold := true } inner
  if q.filtered.isEmpty && g.nRows > 0 then
    scr := scr.putStr g.firstItem (x + 2) q.emptyText { th.popup with fg := th.dim.fg } inner
  for r in [0:g.nRows] do
    let k := q.scroll + r
    if let some (i, _) := q.filtered[k]? then
      let it := q.items.getD i default
      let isSel := k == q.sel
      let st := if isSel then th.popupSel else th.popup
      if isSel then scr := scr.fill (g.firstItem + r) x w { ch := ' ', style := st }
      scr := drawItem scr g (g.firstItem + r) it st
        (if isSel then st else { th.popup with fg := th.dim.fg }) isSel
  return (scr, some (g.inputRow, x + 4 + qs.length - off))

/-- Draws the box, and also returns the input cursor (row, col). With `anchor` (the center box of
the command bar), this is `drawAnchored`. In the GUI, the `+--+` border cells are blank, because the
view draws a rounded outline there. -/
def drawCursor (scr : Screen) (q : QuickPickState) (th : Theme) (cols rows : Nat)
    (anchor : Option (Nat × Nat × Nat) := none) : Screen × Option (Nat × Nat) := Id.run do
  if let some a := anchor then return q.drawAnchored scr th rows a
  -- the rows come from `geometry` (the mouse uses the same numbers)
  let some g := q.geometry cols rows none | return (scr, none)
  let ⟨x, y, w, h⟩ := g.box
  let mut scr := scr
  for r in [0:h] do
    scr := scr.fill (y + r) x w Cell.blank
  let horiz := if q.gui then Ideil.Core.Text.spaces w else
    "+" ++ String.ofList (List.replicate (w - 2) '-') ++ "+"
  let vert := if q.gui then ' ' else '|'
  scr := scr.putStr y x horiz th.promptBorder
  scr := scr.putStr (y + h - 1) x horiz th.promptBorder
  for i in [1:h - 1] do
    scr := scr.set (y + i) x { ch := vert, style := th.promptBorder }
    scr := scr.set (y + i) (x + w - 1) { ch := vert, style := th.promptBorder }
  let inner := g.inner
  scr := scr.putStr (y + 1) (x + 2) q.title { bold := true } inner
  -- the input, scrolled so its end stays inside the box
  let qs := q.query.toList
  let off := if qs.length + 3 > inner then qs.length + 3 - inner else 0
  scr := scr.putStr g.inputRow (x + 2) "> " {} inner
  -- a selected query shows in the selection colours
  scr := scr.putStr g.inputRow (x + 4) (String.ofList (qs.drop off)) {} (inner - min inner 2)
  if q.selectAll then
    let from_ := max q.selFrom off
    let col := Ideil.Term.listWidth ((qs.drop off).take (from_ - off))
    let qst : Style := { bg := th.selection.bg, reverse := th.selection.reverse }
    scr := scr.putStr g.inputRow (x + 4 + col) (String.ofList (qs.drop from_)) qst
      (inner - min inner (2 + col))

  if q.filtered.isEmpty then
    scr := scr.putStr g.firstItem (x + 2) q.emptyText th.dim inner
  for r in [0:g.nRows] do
    let k := q.scroll + r
    if let some (i, _) := q.filtered[k]? then
      let it := q.items.getD i default
      let isSel := k == q.sel
      let st := if isSel then th.popupSel else {}
      if isSel then scr := scr.fill (g.firstItem + r) (x + 1) (w - 2) { ch := ' ', style := st }
      scr := drawItem scr g (g.firstItem + r) it st (if isSel then st else th.dim) isSel
  return (scr, some (g.inputRow, x + 4 + qs.length - off))

end QuickPickState

/-- Draws a quick pick into `scr` (the overlay hook of `View.render`). -/
def QuickPick.draw (scr : Screen) (q : QuickPickState) (th : Theme) (cols rows : Nat) : Screen :=
  (q.drawCursor scr th cols rows).1

end Ideil.UI
