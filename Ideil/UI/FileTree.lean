/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Term.Screen
import Ideil.Term.Width
import Ideil.UI.Theme
import Ideil.UI.Layout.Cells
import Ideil.Lang.Lang
import Ideil.Core.Path

/-!
# File tree

The lazy file tree of the sidebar, pure. The IO shell lists directories (`Ideil.Project.Tree`,
`Cmd.io (.listDir p)`). The answers come back as `Event.app (.dirLoaded p entries)`, which
`FileTree.setChildren` applies. Nothing here touches the file system.

The tree is shown as rows (`FileTree.rows`, a pre-order flatten of the expanded nodes). The root
folder is row 0:

```
▾ proj
  ▾ src
      A.lean ●
    Main.lean
```

Directories sort first, then files, with case ignored. The tree never shows `.lake`, `.git`,
`node_modules` and `.DS_Store`, or recovery copies and build outputs (`hiddenSuffixes`). The width
is in `LayoutPrefs.sidebarWidth` (one source for the layout, the border drag and
Ctrl-Shift-Left/Right).

## References

* `docs/design/workspace-and-files.md`: the file tree.
-/

namespace Ideil.UI

open Ideil.Term

/-- A file or directory of the tree. -/
structure TreeNode where
  /-- The file name. -/
  name : String
  /-- The absolute path. -/
  path : System.FilePath
  /-- True if the row is a directory. -/
  isDir : Bool
  /-- True if the row is a directory whose children are shown. -/
  expanded : Bool := false
  /-- `none`: not listed yet. -/
  children : Option (Array TreeNode) := none
deriving Inhabited, Repr

/-- One visible row of the tree. -/
structure TreeRow where
  /-- The nesting depth (the root: 0). -/
  depth : Nat
  /-- The node shown. -/
  node : TreeNode
deriving Inhabited, Repr

/-- The path of the row. -/
def TreeRow.path (r : TreeRow) : System.FilePath := r.node.path

/-- The file tree of the sidebar. -/
structure FileTree where
  /-- The workspace root, else the directory of the first file (an absolute path). It is `""` when
  there is no tree yet. -/
  root : System.FilePath := ""
  /-- The working directory of the shell. IDEiL resolves relative document paths against it. -/
  cwd : System.FilePath := ""
  /-- The node of the root folder. -/
  rootNode : TreeNode := { name := "", path := "", isDir := true, expanded := true }
  /-- The index into `rows`. -/
  sel : Nat := 0
  /-- The first row shown. -/
  scroll : Nat := 0
  /-- (GUI) The points of the first row shown that the wheel scrolled out above the tree (below the
  height of that row, `rowPt`). The tree scrolls by points. It is 0 at rest, after a key, and in
  the terminal. -/
  scrollSub : Nat := 0
  /-- The listings that IDEiL asked the shell for, and that have no answer yet. -/
  pending : Array System.FilePath := #[]
  /-- A reveal that waits for a listing (`expandPath` continues when the listing arrives). -/
  revealing : Option System.FilePath := none
deriving Inhabited, Repr

namespace FileTree

/-- The folder that a project-wide scan covers (Search, the sorry tracker): the root of the tree,
else the working directory. -/
def rootOrCwd (t : FileTree) : System.FilePath :=
  if t.root.toString.isEmpty then t.cwd else t.root

/-- The names that IDEiL never shows (and that quick open does not scan). -/
def ignored : List String := [".lake", ".git", "node_modules", ".DS_Store"]

/-- The file suffixes that IDEiL never shows or scans. They are the recovery copies that an older
IDEiL wrote next to a file, build outputs, and the app icon. Images are shown, because they open in
image tabs. -/
def hiddenSuffixes : List String :=
  [".ideil-recover", ".olean", ".ilean", ".o", ".icns"]

/-- True if the tree and quick open skip a file of this name (`ignored`, or a `hiddenSuffixes`
file). -/
def hiddenFile (name : String) : Bool :=
  let l := name.map Char.toLower
  ignored.contains name || hiddenSuffixes.any (l.endsWith ·)

private def lower (s : String) : String := s.map Char.toLower

/-- True if `p` (absolute) is outside the workspace `root`, or below a `.lake` directory in it. Such
paths are library sources and the files of other projects, which IDEiL opens read-only
(`EngineBridge.readOnlyTarget`, `State.setWorkspace`). This is a plain path test. -/
def readOnlyUnder (root p : System.FilePath) : Bool :=
  let r := root.toString
  if p.toString == r then false else
  if !p.toString.startsWith (r ++ "/") then true else
  ((p.toString.drop (r.length + 1)).toString.splitOn "/").any (· == ".lake")

/-- Removes the ignored names, and sorts directories first, then by name with case ignored. -/
def sortEntries (es : Array (String × Bool)) : Array (String × Bool) :=
  -- hidden files too
  (es.filter fun (n, d) => !ignored.contains n && (d || !hiddenFile n)).qsort
      fun (a, da) (b, db) =>
    if da != db then da else
    let la := lower a
    let lb := lower b
    if la != lb then la < lb else a < b

/-- A new tree with its root at `root` (absolute), not listed yet. -/
def ofRoot (root cwd : System.FilePath) : FileTree :=
  let root := Ideil.Core.Path.normPath root
  let name := root.fileName.getD root.toString
  { root, cwd, rootNode := { name, path := root, isDir := true, expanded := true } }

/-- The pre-order flatten of the expanded nodes. The root is row 0 at depth 0. -/
def rowsOf (n : TreeNode) (d : Nat) (acc : Array TreeRow) : Array TreeRow :=
  let acc := acc.push ⟨d, n⟩
  if n.isDir && n.expanded then
    match h : n.children with
    | some cs => cs.foldl (fun acc c => rowsOf c (d + 1) acc) acc
    | none => acc
  else acc
termination_by n
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_ ∈ cs›
  cases n
  cases h
  simp only [TreeNode.mk.sizeOf_spec, Option.some.sizeOf_spec]
  omega

/-- The visible rows (`rowsOf` from the root). There are none without a root. -/
def rows (t : FileTree) : Array TreeRow :=
  if t.root.toString.isEmpty then #[] else rowsOf t.rootNode 0 #[]

/-- Applies `f` to the node at `p` (unchanged when there is none). -/
partial def modifyNode (n : TreeNode) (p : System.FilePath) (f : TreeNode → TreeNode) : TreeNode :=
  if n.path == p then f n
  else if !Ideil.Core.Path.isStrictlyUnder p n.path then n
  else match n.children with
    | some cs => { n with children := some (cs.map (modifyNode · p f)) }
    | none => n

/-- The node at `p` below `n`, when it is listed. -/
partial def findNode? (n : TreeNode) (p : System.FilePath) : Option TreeNode :=
  if n.path == p then some n
  else if !Ideil.Core.Path.isStrictlyUnder p n.path then none
  else (n.children.getD #[]).findSome? (findNode? · p)

/-- The node of the tree at `p`, when it is listed. -/
def node? (t : FileTree) (p : System.FilePath) : Option TreeNode := findNode? t.rootNode p

/-- Applies `f` to the node of the tree at `p` (`modifyNode`). -/
def modify (t : FileTree) (p : System.FilePath) (f : TreeNode → TreeNode) : FileTree :=
  { t with rootNode := modifyNode t.rootNode p f }

/-- The height of a pane header in points (the `applyPaneHeaderSize` of the modern UI). It is the
row of a workspace folder in the GUI tree. -/
def headerPt : Nat := 28

/-- The height in points of row `i` of the rows `rs` of the tree (`FileTree.rows`) in the GUI. The
header of a workspace folder is 28, and the other rows are 22, as in VS Code. -/
def rowPt (rs : Array TreeRow) (i : Nat) : Nat :=
  match rs[i]? with
  | some r => if r.depth == 0 && r.node.isDir then headerPt else VsM.rowH
  | none => VsM.rowH

/-- The row index of path `p`, when it is visible. -/
def rowOf? (t : FileTree) (p : System.FilePath) : Option Nat := t.rows.findIdx? (·.path == p)

/-- Clamps the selection, and keeps it in a window of `h` rows. -/
def fixScroll (t : FileTree) (h : Nat) : FileTree :=
  let n := t.rows.size
  let sel := if n == 0 then 0 else min t.sel (n - 1)
  let h := max h 1
  let scroll :=
    if sel < t.scroll then sel else if sel ≥ t.scroll + h then sel + 1 - h else t.scroll
  let scroll := min scroll (n - min n h)
  -- the part of a row stays while the first row does, unless the selection is on it (shown whole)
  { t with sel, scroll,
           scrollSub := if scroll == t.scroll && sel != scroll then t.scrollSub else 0 }

/-- Asks for a listing of `p` unless one is already pending. It returns the directories to list. -/
def request (t : FileTree) (p : System.FilePath) : FileTree × Array System.FilePath :=
  if t.pending.contains p then (t, #[]) else ({ t with pending := t.pending.push p }, #[p])

/-- Expands the directory `p`. A directory that is not listed is listed first. -/
def expand (t : FileTree) (p : System.FilePath) : FileTree × Array System.FilePath :=
  match t.node? p with
  | some n =>
    if !n.isDir then (t, #[]) else
    let t := t.modify p fun n => { n with expanded := true }
    if n.children.isNone then t.request p else (t, #[])
  | none => (t, #[])

/-- Collapses the directory `p`. -/
def collapse (t : FileTree) (p : System.FilePath) : FileTree :=
  t.modify p fun n => { n with expanded := false }

/-- Expands or collapses the directory on row `i`. -/
def toggle (t : FileTree) (i : Nat) : FileTree × Array System.FilePath :=
  match t.rows[i]? with
  | some r =>
    if !r.node.isDir then (t, #[])
    else if r.node.expanded then (t.collapse r.path, #[])
    else t.expand r.path
  | none => (t, #[])

/-- The row of the parent directory of row `i` (`none` for the root). -/
def parentOf (t : FileTree) (i : Nat) : Option Nat := Id.run do
  let rs := t.rows
  let some r := rs[i]? | return none
  if r.depth == 0 then return none
  let mut j := i
  while j > 0 do
    j := j - 1
    if rs[j]!.depth + 1 == r.depth then return some j
  return none

/-- The directories from the root down to the parent of `p` (`p` in the root). -/
def ancestors (t : FileTree) (p : System.FilePath) : Array System.FilePath := Id.run do
  if !Ideil.Core.Path.isStrictlyUnder p t.root then return #[]
  let rel := Ideil.Core.Path.relToOr p t.root
  let parts := (rel.splitOn "/").toArray
  let mut out := #[t.root]
  let mut cur := t.root
  for c in parts.pop do
    cur := cur / c
    out := out.push cur
  return out

/-- Reveals `p`. It expands the ancestors of `p` and selects its row. It lists the ancestors when
necessary, and the reveal then continues in `setChildren`. -/
def expandPath (t : FileTree) (p : System.FilePath) (h : Nat) :
    FileTree × Array System.FilePath := Id.run do
  let p := Ideil.Core.Path.normPath p
  if !Ideil.Core.Path.isStrictlyUnder p t.root && p != t.root then
    return ({ t with revealing := none }.fixScroll h, #[])
  let mut t := t
  for a in t.ancestors p do
    match t.node? a with
    | none => return ({ t with revealing := none }, #[])
    | some n =>
      t := t.modify a fun n => { n with expanded := true }
      if n.children.isNone then
        let (t', ls) := t.request a
        return ({ t' with revealing := some p }, ls)
  t := { t with revealing := none }
  match t.rowOf? p with
  | some i => return ({ t with sel := i }.fixScroll h, #[])
  | none => return (t, #[])

/-- A listing of `dir` arrived. It replaces the children of `dir` (directories first, case ignored,
ignored names removed). Children that were already there keep their expansion and listing (F5). A
pending reveal continues. -/
def setChildren (t : FileTree) (dir : System.FilePath) (entries : Array (String × Bool))
    (h : Nat := 1000) : FileTree × Array System.FilePath :=
  let dir := Ideil.Core.Path.normPath dir
  let selPath := (t.rows[t.sel]?).map (·.path)
  let t := { t with pending := t.pending.filter (· != dir) }
  let t := t.modify dir fun n =>
    let old := n.children.getD #[]
    let cs := (sortEntries entries).map fun (name, isDir) =>
      let path := dir / name
      match old.find? (·.name == name) with
      | some o => if o.isDir == isDir then o else { name, path, isDir }
      | none => { name, path, isDir }
    { n with children := some cs }
  -- keep the selected path selected when rows were inserted above it
  let t := match selPath.bind t.rowOf? with
    | some i => { t with sel := i }
    | none => t
  match t.revealing with
  | some p => t.expandPath p h
  | none => (t.fixScroll h, #[])

/-- The directories to list again on F5: each listed, expanded directory. -/
partial def expandedDirs (n : TreeNode) (acc : Array System.FilePath) : Array System.FilePath :=
  if !(n.isDir && n.expanded && n.children.isSome) then acc else
  (n.children.getD #[]).foldl (fun acc c => expandedDirs c acc) (acc.push n.path)

/-- The next row after the selection whose name starts with `c` (case ignored), with wraparound.
-/
def nextStartingWith (t : FileTree) (c : Char) : Option Nat := Id.run do
  let rs := t.rows
  let n := rs.size
  let c := c.toLower
  for k in [1:n + 1] do
    let i := (t.sel + k) % n
    if (rs[i]!.node.name.toList.head?.map Char.toLower) == some c then return some i
  return none

/-- The button of the empty sidebar (no folder is open). A press runs Open Folder…. -/
def openFolderButton : String := "[Open Folder…]"

/-- Draws into the sidebar rect: the rows, then the border column on the right. `dirty` and
`openPaths` are absolute normalized paths, and `active` is the active document. These colors apply,
except on the selected row:

* a file with a git mark (`git`: its letter and style) shows its name in the color of the mark;
* a folder that holds changes (`gitDir`: its color, that of its most important child) shows its
  name and its `•` in that color. -/
def draw (scr : Screen) (t : FileTree) (th : Theme) (rc : Rect) (dirty : Array System.FilePath)
    (active : Option System.FilePath) (focused : Bool) (glyph : Char := '│')
    (git : System.FilePath → Option (Char × Style) := fun _ => none)
    (gitDir : System.FilePath → Option Color := fun _ => none) :
    Screen := Id.run do
  if rc.isEmpty then return scr
  let mut scr := scr
  let inner := rc.w - 1
  let rs := t.rows
  for r in [0:rc.h] do
    scr := scr.fill (rc.y + r) rc.x inner { ch := ' ', style := { bg := th.sidebarBg } }
    let i := t.scroll + r
    if let some row := rs[i]? then
      let hdrRow := row.node.isDir && row.depth == 0
      if hdrRow then
        scr := scr.fill (rc.y + r) rc.x inner
          { ch := ' ', style := { bg := th.bgOr .sectionHeader th.sidebarBg } }
      let n := row.node
      let arrow := if n.isDir then (if n.expanded then "▾ " else "▸ ") else "  "
      let ind := String.ofList (List.replicate (2 * row.depth) ' ')
      let isActive := !n.isDir && active == some n.path
      -- the root folder's row is a section header (`chrome.sectionHeader`)
      let header := n.isDir && row.depth == 0
      let base0 : Style :=
        if n.isDir then (if header then { fg := (th.get .sectionHeader).fg, bold := true } else {})
        -- only plain-text rows dim
        else if Ideil.Lang.Lang.ofPath n.name != .text then { bold := isActive }
        else { th.dim with bold := isActive }
      let base := if th.sidebarBg == .default then base0 else { base0 with bg := th.sidebarBg }
      let base := if header then { base with bg := th.bgOr .sectionHeader base.bg } else base
      let isSel := focused && i == t.sel
      let st := if isSel then { base with reverse := true } else base
      if isSel then scr := scr.fill (rc.y + r) rc.x inner { ch := ' ', style := st }
      let mark := if !n.isDir && dirty.contains n.path then " ●" else ""
      -- a name too long for the pane ends in `…` (the dirty mark stays)
      let pre := " " ++ ind ++ arrow
      -- the git mark (` M`, in its style) before `●`; a directory with marks below: ` •`
      let g : Option (Char × Style) := match git n.path with
        | some gm => some gm
        | none => if n.isDir then (gitDir n.path).map fun c => ('•', { fg := c }) else none
      let gsuf := match g with | some (c, _) => s!" {c}" | none => ""
      let room := inner - min inner (Ideil.Term.listWidth pre.toList + mark.length + gsuf.length)
      let shown := pre ++ ellipsize n.name room
      scr := scr.putStr (rc.y + r) rc.x (shown ++ gsuf ++ mark) st inner
      -- the name in the mark's colour (not on the selected row)
      if let some (_, gst) := g then
        if !isSel then
          let x0 := rc.x + Ideil.Term.listWidth pre.toList
          let x1 := min (rc.x + Ideil.Term.listWidth shown.toList) (rc.x + inner)
          for x in [x0:x1] do
            scr := scr.modifyStyle (rc.y + r) x fun c => { c with fg := gst.fg }
      if let some (c, gst) := g then
        let x := rc.x + Ideil.Term.listWidth shown.toList + 1
        if x < rc.x + inner then
          scr := scr.set (rc.y + r) x
            { ch := c, style := { gst with bg := st.bg, reverse := st.reverse, bold := st.bold } }
  for r in [0:rc.h] do
    scr := scr.set (rc.y + r) (rc.x + rc.w - 1)
      { ch := glyph, style := { th.border with bg := th.sidebarBg } }
  return scr

end FileTree

end Ideil.UI
