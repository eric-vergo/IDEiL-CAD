/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.State.Groups
import Ideil.UI.State.Problems
import Ideil.UI.State.Layout
import Ideil.UI.State.Frame
import Ideil.UI.State.Access
import Ideil.UI.State.Blueprint
import Ideil.UI.State.Doc
import Ideil.UI.State.Record
import Ideil.UI.DeclStatus
import Ideil.UI.FileTree
import Ideil.UI.Sorries
import Ideil.UI.Panel

/-!
# VS Code chrome: the pure parts

The parts of the chrome of the editor that mirror those of VS Code. Each item here is a function of
the state. `View` draws it, and `RunChrome` reacts to presses on it.

* **Declaration marks** (not gated): `declMark` reads the last `EngineUpdate.declStatus`
  (`UIDeclStatuses.atLine`, the stale-line index) for the leading cell of the gutter.
* **Breadcrumbs** (`prefs.chrome.breadcrumbs`): `breadcrumbParts`.
* **Outline section** (`prefs.chrome.outlineSection`): `outlineRows`, `outlineRect`.
* **Indent guides** (`prefs.chrome.indentGuides`): `indentGuideCols`.
* **Status items** (`prefs.chrome.statusItems`): `statusLeft` (branch, problem counts, the
  blueprint and the sorry tracker), `statusRightParts`.

## References

* `docs/design/chrome.md`: the chrome.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace Chrome

/-! ### Declaration marks -/

/-- What a gutter mark says (the theme gives its color). -/
inductive MarkKind
  /-- Accepted by con-leche in this version (the re-check after a save). -/
  | proved
  /-- The elaborator of Lean reported no errors, and con-leche did not accept this version. The mark
  is a dash, not a tick, and is never in the success color. -/
  | elaborated
  /-- Uses `sorry`. -/
  | sorry
  /-- Has a warning. -/
  | warning
  /-- Has an error, or the re-check rejected it. -/
  | failed
  /-- The elaborator still works on it. -/
  | pending
  /-- The re-check accepted what it judged of the file. The declaration holds an item that the
  re-check does not judge (an `unsafe` constant, a `partial` body, an `example`). The mark is `∅`,
  dim, and never in the success color. -/
  | unjudged
deriving Repr, BEq, Inhabited

/-- The mark of a declaration. The most severe mark comes first:

* `✗`: an error, or a rejection by the re-check;
* `?`: sorry;
* `!`: a warning;
* `⟳`: the elaborator still works on it;
* `✓✓` (`proved`, the only tick): accepted by con-leche in this version with all that it uses (the
  re-check after a save). The mark applies to a theorem and to a definition;
* `∅` (`unjudged`, dim): a declaration of an accepted file that holds an item that the re-check
  does not judge;
* `–` (`elaborated`, a dash, never in the success color): a proof that the elaborator of Lean
  finished without an error. But con-leche did not accept it.

There is no mark for a plain `ok` declaration that no second checker saw. There is no positive
mark for a declaration of a file that the re-check rejected. -/
def declGlyph (d : UIDeclStatus) : Option (String × MarkKind) :=
  if d.status == .error || d.kernel == .failed then some ("✗", .failed)
  else if d.status == .sorry then some ("?", .sorry)
  else if d.status == .warning then some ("!", .warning)
  else if d.status == .pending then some ("⟳", .pending)
  else if d.kernel == .fileRejected then none
  else if d.kernel == .verified then some ("✓✓", .proved)
  else if d.kernel == .notJudged then some ("∅", .unjudged)
  else if d.status == .accomplished then some ("–", .elaborated)
  else none

/-- The declaration that the mark of buffer line `line` is for. It starts on that line, and all its
lines still map to the lines for which the statuses were calculated. An edit in the declaration
clears its mark until the next status. Only the first 400 lines are compared. -/
def declAt (ds : UIDeclStatuses) (b : Buffer) (line : Nat) : Option UIDeclStatus := do
  let n := b.lineCount
  let d ← ds.atLine n line (b.getLine line)
  -- `line` is the name's line (`d.sel`), so the lines below it are compared with
  -- `d.sel.line + k` (not `d.start.line + k`: `start` is a docstring / attribute line above)
  let len := min (d.stop.line - d.sel.line) 400
  for k in [1:len + 1] do
    let l := line + k
    if l ≥ n then break
    if StaleLines.index? ds.text n l (b.getLine l) != some (d.sel.line + k) then none
  return d

/-- The declaration whose mark buffer line `line` of the active document shows. The rule of the
document (`EditorDoc.declKernel`) decides the word of the second checker on it. There is none in
these cases:

* for a line on which no declaration starts (`declAt`);
* for a declaration that goes below the leading lines that the statuses still describe
  (`EditorDoc.declFresh`).

In the second case, an edit above the declaration can change what it means, so its mark waits
for the next statuses. With no such count (after a reload from disk, a rename, or before any
statuses), no declaration has a mark. The mark (`declMark`) and the words of a press on it
(`RunMouse.declStatusText`) both read this. -/
def declShown (s : State) (line : Nat) : Option UIDeclStatus := do
  let ds ← s.cur.declStatus
  let d ← declAt ds s.buf line
  -- (no count of leading lines the statuses still describe: none of them is current)
  let n ← s.cur.declFresh
  if d.stop.line - d.sel.line + line ≥ n then none
  return { d with kernel := s.cur.declKernel (s.verdictOf s.cur) d }

/-- The mark of buffer line `line` of the active document (`declShown`, `declGlyph`).

The tick (`proved`) is shown only under the rule of the document (`EditorDoc.recheckAccepted`).
All of these must be true:

* the engine item is `ready` for the current generation of the text;
* the statuses are those of that run;
* the verdict of the re-check is of that same generation;
* the buffer is saved.

Thus there is no tick in these cases:

* while the engine checks again after a restart, or is stopped, or is not confirmed now;
* while a re-check is asked for or runs;
* for a document of which no engine says anything now.

While the document is checked again after an edit, a declaration that ends above the edit keeps
its dash (`EditorDoc.declFresh`). The engine elaborated it in this run, and the text up to it is
the same. The dash says nothing about the file as a whole, which the tab shows as in a check.

IDEiL does not show the dash for a file checked without the settings of the project
(`EngineRun.noProject`). No engine is behind the marks in the cases below. Thus IDEiL shows neither
the dash nor the mark of a declaration that the elaborator still works on in these cases:

* the engine item of the document says stopped, not confirmed, restricted or none;
* nothing is said about the tab.

IDEiL shows none of these marks for a document that is not the followed one. This is the shown
tab of the other editor group, whose engine item reads `EngineRun.seen`. IDEiL does not read its
engine.

IDEiL shows a tick or a dash only from statuses that were asked for in one run, or in a later one.
That run is the one in which the engine confirmed the current visit of the tab
(`DocVerdict.confirmsStatuses`). These events remove the confirmation: a tab switch, a restart, Stop
Trusting, or an answer that took back the word of the engine. After such an event, the gutter shows
only what was found wrong and the declarations that the elaborator still works on. This lasts until
the next confirmed finished check of the engine. -/
def declMark (s : State) (line : Nat) : Option (String × MarkKind) := do
  let d ← declShown s line
  let (g, kind) ← declGlyph d
  -- elaborated without the project's settings: what was found is shown, and nothing positive;
  -- nor is the dash, or the mark of a declaration still being elaborated, shown for a document
  -- whose engine is stopped, gone, no longer confirmed or refused by trust: no engine stands
  -- behind either (what it found wrong stays shown)
  if kind == .elaborated || kind == .pending then
    match (s.verdictOf s.cur).engine with
    -- nothing is said of the tab now (no engine holds it under its present name): the dash and
    -- the mark of a declaration being elaborated have nothing behind them
    | none => none
    | some (.noProject _, _) => if kind == .elaborated then none
    | some (.stopped, _) | some (.unconfirmed _, _) | some (.restricted, _) | some (.none, _)
    | some (.unread, _) | some (.seen, _) | some (.uncovered _, _) => none
    -- (the declarations that a new run elaborates are drawn when that run is `busy`)
    | some (.awaitingLake, _) => none
    | _ => pure ()
  -- a positive mark is the word of the engine that confirmed the tab's present visit: statuses of
  -- an earlier visit, or of an engine that has confirmed nothing since the tab was shown, draw none
  -- (while Lake's lookup runs, after Stop Trusting, while the engine is not confirmed)
  if kind == .elaborated || kind == .proved then
    if !(s.verdictOf s.cur).confirmsStatuses (s.cur.declStatus.bind (·.run?)) then none
  return (g, kind)

/-- The style of a mark. All these styles are bold:

* proved in the success color;
* sorry and warning in the warning color;
* failed in the error color.

Pending and elaborated-only are dimmed. -/
def markStyle (th : Theme) : MarkKind → Style
  | .proved => { th.success with bold := true }
  | .sorry | .warning => { fg := (th.diag .warning).fg, bold := true }
  | .failed => { fg := (th.diag .error).fg, bold := true }
  | .pending | .elaborated | .unjudged => th.dim

/-! ### Breadcrumbs -/

/-- What a breadcrumb segment does when you press it. -/
inductive Crumb where
  /-- A directory: quick open with this prefix (`Ideil/UI/`). -/
  | dir (pfx : String)
  /-- The file name (and the one segment of a tab without a path): nothing. -/
  | file
  /-- A symbol: the outline. -/
  | symbol (p : Pos)
deriving Repr, BEq, Inhabited

/-- The separator between segments. -/
def sep : String := " › "

/-- The symbols around `p`, the outermost first. They are the innermost symbol whose range contains
`p` (in preorder, the last one), and its ancestors (earlier symbols of smaller depth that contain
it). -/
def enclosingSymbols (ss : Array UISymbol) (p : Pos) : Array UISymbol :=
  State.enclosingScan ss p

/-- The breadcrumb segments of the active document. They are the directories of its path relative
to the workspace root, the file name, then the symbols around the cursor. -/
def breadcrumbParts (s : State) : Array (String × Crumb) := Id.run do
  -- a diff tab's path is a pseudo path (`<right> ⇄ <left title>`): its one crumb is the tab's
  -- title (`A.lean ⇄ B.lean`, left first)
  if s.cur.kind.isDiff then return #[(s.doc.displayName, .file)]
  -- the Color Theme, Welcome, Library and web tabs' paths are pseudo paths too
  if s.cur.kind == .themeEditor || s.cur.kind == .welcome || s.cur.kind == .library ||
    s.cur.kind.isWeb then
    return #[(s.doc.displayName, .file)]
  -- an untitled tab (`untitled-N.lean`, no file yet) has no directory: its relative name must
  -- not be resolved against the process's cwd; nor has the Close Tab placeholder `untitled.lean`
  -- (`EditorDoc.isUntitled`)
  if s.cur.isUntitled then return #[(s.cur.tabName, .file)]
  let path := s.doc.path
  let rel := if s.tree.root.toString.isEmpty then s.doc.displayName
    else Path.relToOr (Path.absOf path s.tree.cwd) s.tree.root
  let parts := (rel.splitOn "/").filter (!·.isEmpty) |>.toArray
  let mut out : Array (String × Crumb) := #[]
  let mut pfx := ""
  for i in [0:parts.size] do
    let p := parts[i]!
    if i + 1 == parts.size then out := out.push (p, .file)
    else
      pfx := pfx ++ p ++ "/"
      out := out.push (p, .dir pfx)
  if out.isEmpty then out := out.push (s.cur.tabName, .file)
  for x in s.cur.enclosingSyms do  -- the frame's cache
    out := out.push (x.name, .symbol x.selection.1)
  return out

/-- The breadcrumbs row as text, with the `[start, stop)` cell range of each segment. -/
def breadcrumbLayout (s : State) : String × Array (Nat × Nat × Crumb) := Id.run do
  let mut t := " "
  let mut out := #[]
  let parts := breadcrumbParts s
  for i in [0:parts.size] do
    let (name, c) := parts[i]!
    if i > 0 then t := t ++ sep
    let a := listWidth t.toList
    t := t ++ name
    out := out.push (a, listWidth t.toList, c)
  return (t, out)

/-- The segment under cell column `dx` of the breadcrumbs row (relative to its x). -/
def crumbAt (s : State) (dx : Nat) : Option Crumb :=
  ((breadcrumbLayout s).2.find? fun (a, b, _) => a ≤ dx && dx < b).map (·.2.2)

/-! ### Outline section -/

/-- The rows that the OUTLINE section of the sidebar takes. This count includes the header, and is
0 when the section is off or the sidebar is too short. It is one of these:

* 1 when folded;
* with pixel chrome, the header and the symbol rows that its height holds
  (`State.outlineFit?`: its height in points, set by its sash or automatically);
* else (the terminal), the header and one row for each symbol, at most half the sidebar. -/
def outlineRows (s : State) (l : Layout) : Nat :=
  let h := l.sidebar.h
  if !s.prefs.chrome.outlineSection || l.sidebar.isEmpty || h < 8 then 0
  else if !s.outlineOpen then 1
  else match s.outlineFit? l with
    | some (_, br) => 1 + br
    | none => min (1 + max 1 s.cur.symbols.size) (h / 2)

/-- The rectangle of the OUTLINE section (the bottom of the sidebar, with its border column). -/
def outlineRect (s : State) (l : Layout) : Rect :=
  let n := outlineRows s l
  if n == 0 then {} else ⟨l.sidebar.x, l.sidebar.y + l.sidebar.h - n, l.sidebar.w, n⟩

/-- The symbol that the cursor is in (the innermost), as an index into `symbols`. It comes from the
cache of the frame (`EditorDoc.currentSymIdx?`), so the cost does not increase with the symbols
before the cursor. -/
def currentSymbol? (s : State) : Option Nat := s.cur.currentSymIdx?

/-- The first symbol row shown: the position of the wheel (clamped), else the first symbol. The
section does not follow the cursor, as the Outline view of VS Code does not by default (its Follow
Cursor is off). A cursor move does not scroll the section, and does not bring back a position that
the wheel left. -/
def outlineScroll (s : State) (body : Nat) : Nat :=
  match s.outlineScroll? with
  | some k => let n := s.cur.symbols.size; min k (n - min n body)
  | none => 0

/-- The points of the first symbol row shown (`outlineScroll`) that are scrolled out above the
`body` rows of the section (`State.outlineSub`). This applies with pixel chrome while the position
of the wheel is set and is above the deepest one. The deepest position is the first row of the last
page, where the rows are full. It is 0 in other cases. -/
def outlineSub (s : State) (body : Nat) : Nat :=
  if s.pxGeom.isNone then 0 else
  match s.outlineScroll? with
  | some k => let n := s.cur.symbols.size; if k < n - min n body then s.outlineSub else 0
  | none => 0

/-- The text of an outline row (kind glyph and name, indented by depth). -/
def symbolRow (x : UISymbol) : String :=
  let g := match x.kind with
    | "namespace" => "{}"
    | "section" => "§"
    | _ => "ƒ"
  String.ofList (List.replicate (2 * x.depth) ' ') ++ g ++ " " ++ x.name

/-! ### Indent guides -/

/-- The indent (leading spaces) of buffer line `line`. A blank line takes the indent of the next
line that is not blank, in the next 200 lines (0 when there is none). The function reads only the
drawn part of each line (`Ideil.Core.Text.shownPart`). Thus a long line costs no more than its
first `Ideil.Core.Text.renderLimit` codepoints. -/
def indentOf (b : Buffer) (line : Nat) : Nat := Id.run do
  let lead (t : String) : Nat := Text.leadingSpaces t
  let t := Text.shownPart (b.getLine line)
  if t.trimAscii.isEmpty then
    let mut ind := 0
    for l in [line + 1:min b.lineCount (line + 200)] do
      let u := Text.shownPart (b.getLine l)
      if !u.trimAscii.isEmpty then ind := lead u; break
    return ind
  else return lead t

/-- The columns of the indent guides of buffer line `line`: `2k` for `k ≥ 1` in the leading spaces
of the line (`2k < indentOf b line`). -/
def indentGuideCols (b : Buffer) (line : Nat) : Array Nat := Id.run do
  let indent := indentOf b line
  let mut out := #[]
  let mut c := 2
  while c < indent do
    out := out.push c
    c := c + 2
  return out

/-! ### Status items -/

/-- The error count and the warning count of the Problems list. -/
def problemCounts (s : State) : Nat × Nat :=
  s.problems.foldl (init := (0, 0)) fun (e, w) p =>
    match p.severity with
    | .error => (e + 1, w)
    | .warning => (e, w + 1)
    | .info => (e, w)

/-- The blueprint state that the status item shows. It has the URL of the in-process server when
that server serves. -/
def bpOf (s : State) : BlueprintState :=
  { s.blueprint with url? := s.site.url?.orElse fun _ => s.blueprint.url?,
                     serving := s.blueprint.serving || s.site.url?.isSome }

/-- The blueprint item of the chrome bar. It is `▤ blueprint`, or `▤ blueprint :8123` while
served, then the freshness (` · stale: Cayley, Main`, ` · rebuilding`:
`BlueprintState.freshLabel`). It is empty when the workspace has no blueprint. -/
def blueprintItem (b : BlueprintState) : String :=
  if !b.detected && !b.serving then "" else
  let fr := if b.freshLabel.isEmpty then "" else s!" · {b.freshLabel}"
  match b.port? with
  | some p => s!"▤ blueprint :{p}{fr}"
  | none =>
    (if b.serving then "▤ blueprint :…"
     else if b.building then "▤ blueprint ⟳" else "▤ blueprint") ++ fr

/-- The blueprint item of the plain (terminal) bar: `blueprint` or `blueprint :8123`, and the
freshness. It is empty when there is no blueprint. -/
def blueprintPlain (b : BlueprintState) : String :=
  if !b.detected && !b.serving then "" else
  let fr := if b.freshLabel.isEmpty then "" else s!" · {b.freshLabel}"
  match b.port? with
  | some p => s!"blueprint :{p}{fr}"
  | none =>
    (if b.serving then "blueprint :…" else if b.building then "blueprint ⟳" else "blueprint") ++ fr

/-- The item of the sorry tracker: `? 4 sorries` (`? 1 sorry`). It is empty until a scan ran, and
when the scan found nothing. The plain bar shows the same text after ` | `. -/
def sorryItem (st : SorryState) : String := Sorries.statusItem st.rows st.scanned

/-- The left items. They are `⑂ main  ⊗ 2 ⚠ 0` (the branch when git knows it), then
`▤ blueprint [:port]` when the workspace has a blueprint, then `? N sorries`. -/
def statusLeft (s : State) : String :=
  let (e, w) := problemCounts s
  let br := if s.git.branch.isEmpty then "" else s!"⑂ {s.git.branch}  "
  let bp := blueprintItem (bpOf s)
  let so := sorryItem s.sorries
  s!"{br}⊗ {e} ⚠ {w}" ++ (if bp.isEmpty then "" else "  " ++ bp) ++
    (if so.isEmpty then "" else "  " ++ so)

/-- A file size as the `ByteSize.formatSize` of VS Code gives it: `75B`, `1.23KB`, `4.50MB`. -/
def vsFileSize (n : Nat) : String :=
  let two (num den : Nat) : String :=
    let c := (num * 100 + den / 2) / den
    let f := toString (c % 100)
    s!"{c / 100}.{if f.length < 2 then "0" ++ f else f}"
  if n < 1024 then s!"{n}B" else if n < 1024 * 1024 then two n 1024 ++ "KB"
  else if n < 1024 * 1024 * 1024 then two n (1024 * 1024) ++ "MB"
  else two n (1024 * 1024 * 1024) ++ "GB"

/-- The right items in drop order (the first is dropped first): `Spaces: 2`, `UTF-8`, the line
ending, `{} <language>` (`{} Lean 4`, `{} Markdown`, …). An image tab in the pixel chrome of the
GUI shows the image preview entries of VS Code instead (zoom, dimensions, file size). A different
tab that is not text shows none. -/
def statusRightParts (s : State) : Array String :=
  -- an image tab in the GUI's pixel chrome: VS Code's image preview entries (zoom, dimensions,
  -- file size: `mediaPreviewStatusBar`)
  match s.cur.kind, s.pxGeom with
  | .image info, some _ =>
    if info.checking.isSome then #["checking…"] else
    #[if s.cur.img.scalePct == 0 then "Whole Image" else s!"{s.cur.img.scalePct}%",
      s!"{info.w}x{info.h}", vsFileSize info.bytes]
  | _, _ =>
  -- a tab that is not text (Welcome, image, Color Theme, preview, diff) has none
  if s.cur.kind != .text then #[] else
  #["Spaces: 2", "UTF-8", if s.doc.crlf then "CRLF" else "LF", "{} " ++ s.cur.lang.name]

end Chrome

end Ideil.UI
