/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.PxGutter
import Ideil.UI.PxRing
import Ideil.UI.RowHeaders

/-!
# The rows of the CAD layout in pixels

Each row of a tab shown as rows (`State.rowsShown`) is a card: a line around it, and its header in
the place of the blank cells above its code. The header has, from the left:

* a chevron, right for a closed row and down for an open one;
* the icon of the operation, the name in bold, the words after it;
* at the right end the marks of the problems in the row (errors, warnings, `sorry`), then the state
  word in its color. A small mark stands before the word (`stateMark?`): a square for a solid, a
  circle for a theorem. The mark says no more than the word.

The notes of a row are under its header. A row that the last undo or redo changed is lit: its header
has the color of a match of Find (`RowView.lit`). The card of the selected row has the color of the
selection in the CAD view. The code of an open row is drawn by the editor, in cells, as in any other
tab.

`blockPlace?` is the place of the block below a row, for the form that is drawn there. `targets`
names the headers for scripted presses.
-/

namespace Ideil.UI

open Ideil.Term

/-- The place of the block below a row, in window points. -/
structure BlockPlace where
  /-- The left edge. -/
  x : Int
  /-- The top edge. It can be above `clip` when the block is scrolled out in part. -/
  y : Int
  /-- The width. -/
  w : Nat
  /-- The height. -/
  h : Nat
  /-- The part of the window where the block may paint. -/
  clip : PxRect
deriving Repr, BEq, Inhabited

namespace PxRows

/-- The points between the edge of a row's cells and its card, above and below. -/
def gap : Nat := 2
/-- The points between the edge of the editor and the cards. -/
def side : Nat := 6
/-- The corner radius of a card. -/
def radius : Nat := 6
/-- The side of the icon of an operation. -/
def iconSize : Nat := 16
/-- The indentation of a header, in points for each step (`RowHeader.indent`). -/
def step : Nat := 14

/-- The column of the cards of the editor of group state `st`: the left edge, the width, the top of
the first screen row (it can be above the clip), the row height, and the clip, in points. The value
is `none` for a tab that is not shown as rows. -/
structure Column where
  /-- The left edge of the cards. -/
  x : Nat
  /-- The width of the cards. -/
  w : Nat
  /-- The top of the first screen row. -/
  top : Nat
  /-- The height of `n` screen rows. -/
  rowH : Nat
  /-- The screen rows, with those shown in part. -/
  rows : Nat
  /-- The rectangle of the editor. -/
  clip : PxRect
deriving Inhabited

/-- The points of `n` screen rows. -/
def Column.pts (c : Column) (n : Nat) : Nat := (n * c.rowH + 50) / 100

/-- The column of the cards of `st` in its layout `l`, in the window `p` (see `Column`). -/
def column? (st : State) (l : Layout) (p : PxLayout) : Option Column := do
  if !st.asRows || l.gutter.isEmpty || l.text.isEmpty then none
  let tile? := p.tiles.find? fun t => t.inPart && t.src.contains l.gutter.x l.gutter.y
  let rows := l.gutter.h + ((tile?.map (·.rowsAfter p.geom.cellH)).getD 0)
  let ptAt (c r : Nat) : Nat × Nat := match tile? with
    | some t => p.tilePt t c r
    | none => p.cellPt p.tiles c r
  let (x, top) := ptAt l.gutter.x l.gutter.y
  let (x1, _) := ptAt (l.text.x + l.text.w - 1) l.gutter.y
  let right := x1 + p.geom.cellW / 100
  let clip := match tile? with
    | some t => p.tileRect t
    | none => ⟨x, top, right - x, l.gutter.h * p.geom.cellH / 100⟩
  return { x := x + side, w := right - x - min (right - x) (2 * side + 8), top,
           rowH := p.geom.cellH, rows, clip }

/-- The color of `tone` in the theme of `s`. -/
def toneColor (s : State) (tone : RowTone) : Color :=
  let dim := match s.theme.dim.fg with | .default => s.theme.editor.fg | c => c
  match tone with
  | .plain | .muted => dim
  | .warn => (s.theme.diag .warning).fg
  | .bad => (s.theme.diag .error).fg
  | .proved => match (Chrome.markStyle s.theme .proved).fg with | .default => dim | c => c

/-- The color of the selection, as the CAD view shows it. -/
def pickColor (s : State) : Color :=
  let pal := ThemePalette.ofTheme s.theme
  let c := ThemePalette.rgbOf
    (ThemePalette.wordIn pal Cad.Mark.selected.color ThemePalette.defaultBg)
  .rgb c.r c.g c.b

/-- The side of the mark before a state word. -/
def markSize : Nat := 12

/-- The icon of the mark before the state word `word`, `none` for a word that has none: a filled
square for a solid that the kernel made, whatever its numbers are, an empty one with a cross, a
clock or a dashed edge for one that it refused, that is of an older text or that is suppressed; an
open circle for a proof that is missing and one with a dash for what Lean did not check. -/
def stateMark? : String → Option String
  | "built" | "built, rounded" | "approximate" => some "mark-built"
  | "refused" => some "mark-refused"
  | "suppressed" => some "mark-suppressed"
  | "out of date" => some "mark-outdated"
  | "sorry" => some "mark-open"
  | "not checked" | "not confirmed" | "Lean stopped" => some "mark-unchecked"
  | _ => none

/-- The mark of `word` drawn with its right edge at `right` in a header of the height `h`, in the
color `c`, and the edge for what stands left of it. -/
private def markOps (s : State) (word : String) (right h : Nat) (c : Color) :
    Array ChromeOp × Nat :=
  match stateMark? word with
  | some n =>
    if !s.uiMetrics.icons || right < markSize + 4 then (#[], right) else
    let x := right - markSize - 4
    (RingIcons.ops n (x * 100 : Nat) ((h - min h markSize) / 2 * 100 : Nat) markSize
      (PxRing.ctx s).dpi c 255, x)
  | none => (#[], right)

/-- The header of `v` drawn with its top left corner at (0, 0), `w` points wide and `h` high. -/
def headerOps (s : State) (v : RowView) (w h : Nat) : Array ChromeOp := Id.run do
  let m := s.uiMetrics
  let th := s.theme
  let fg := match th.editor.fg with | .default => Color.white | c => c
  let dim := toneColor s .plain
  let hd := v.header
  let mid (size : Nat) : Nat := (h - min h size) / 2
  let textY (size : Nat) : Nat := (h - min h (m.lineBox size)) / 2
  let mut out : Array ChromeOp := #[]
  let mut x := 8 + step * min hd.indent 8
  if m.icons then
    out := out.push (.icon (if v.row.isOpen then Codicon.chevronDown else Codicon.chevronRight) x
      (mid 14) 14 dim)
    x := x + 18
    let tint := if v.selected then pickColor s else dim
    if (RingIcons.icon? hd.icon).isSome then
      out := out ++ RingIcons.ops hd.icon (x * 100 : Nat) (mid iconSize * 100 : Nat) iconSize
        (PxRing.ctx s).dpi tint 255
    else out := out.push (.icon (Codicon.cp hd.icon) x (mid iconSize) iconSize tint)
    x := x + 22
  -- from the right end: the state word, then the marks
  let mut right := w - min w 12
  if !hd.state.isEmpty then
    -- The name has its room first, up to half of the row: "approximate" loses what stands in
    -- brackets after it. Any other label could say more without its end, so there the other words
    -- give way.
    let counts := [v.warnings, v.errors].foldl (init := 0) fun n k =>
      if k > 0 then n + 25 + m.widthPt 12 400 (toString k) else n
    let taken := x + min (m.widthPt 13 600 hd.name) (w / 2) + 10 + counts + markSize + 26
    let state := if hd.state.startsWith "approximate (" &&
      m.widthPt 12 400 hd.state > w - min w taken then "approximate" else hd.state
    let word := m.ellipsize 12 400 state (w - min w 120)
    let ww := m.widthPt 12 400 word
    right := right - min right ww
    out := out.push (.text right (textY 12) word 12 (toneColor s hd.tone))
    let (mark, left) := markOps s hd.state right h (toneColor s hd.tone)
    out := out ++ mark
    right := left - min left 10
  if v.ticked then
    let c := toneColor s .proved
    if m.icons then
      right := right - min right 14
      out := out.push (.icon (Codicon.cp "check-all") right (mid 14) 14 c)
    else
      right := right - min right (m.widthPt 12 400 "✓✓")
      out := out.push (.text right (textY 12) "✓✓" 12 c)
    right := right - min right 10
  if v.hasSorry then
    let ww := m.widthPt 12 400 "sorry"
    right := right - min right ww
    out := out.push (.text right (textY 12) "sorry" 12 (toneColor s .warn))
    let (mark, left) := markOps s "sorry" right h (toneColor s .warn)
    out := out ++ mark
    right := left - min left 10
  if !v.check.isEmpty then
    let ww := m.widthPt 12 400 v.check
    right := right - min right ww
    out := out.push (.text right (textY 12) v.check 12 (toneColor s .muted))
    let (mark, left) := markOps s v.check right h (toneColor s .muted)
    out := out ++ mark
    right := left - min left 10
  for (n, cp, sev) in [(v.warnings, Codicon.warning, Severity.warning),
      (v.errors, Codicon.error, Severity.error)] do
    if n > 0 then
      let c := (th.diag sev).fg
      let ww := m.widthPt 12 400 (toString n)
      right := right - min right ww
      out := out.push (.text right (textY 12) (toString n) 12 c)
      right := right - min right 17
      out := out.push (.icon cp right (mid 14) 14 c)
      right := right - min right 8
  let room := right - min right x
  let name := m.ellipsize 13 600 hd.name room
  let nw := m.widthPt 13 600 name
  out := out.push (.text x (textY 13) name 13 (if hd.struck then dim else fg) 600)
  if hd.struck then out := out.push (.line x (h / 2) (x + nw) (h / 2) dim)
  x := x + nw + 10
  if x + 20 < right && !hd.detail.isEmpty then
    let fits (t : String) : Bool := m.widthPt 12 400 t ≤ right - x
    let detail := if hd.short.isEmpty || fits hd.detail then hd.detail else hd.short
    out := out.push (.text x (textY 12) (m.ellipsize 12 400 detail (right - x)) 12 dim)
  return out

/-- The left edge of the lines under a header. -/
private def noteX (s : State) : Nat := if s.uiMetrics.icons then 48 else 8

/-- What the pointer says of the row `v` of a card `w` points wide: the words that its header or the
lines under it have no room for, whole (the name with what the row is, its state, and those lines),
then why its state word is what it is (`RowView.why`). -/
def cutWords? (s : State) (v : RowView) (w : Nat) : Option String :=
  let shown (t : String) : Bool := (headerOps s v w 30).any fun
    | .text _ _ u .. => u == t
    | _ => false
  let hd := v.header
  let head := if hd.detail.isEmpty then hd.name else s!"{hd.name}: {hd.detail}"
  let headCut := !shown hd.name || !(hd.detail.isEmpty || shown hd.detail)
  let notes := v.notes.filter fun n => s.uiMetrics.widthPt 12 400 n > w - min w 60
  let stateCut := !hd.state.isEmpty && !shown hd.state
  let lines := (if headCut then #[head] else #[]) ++ (if stateCut then #[hd.state] else #[]) ++
    notes ++ v.why
  if lines.isEmpty then none else some ("\n".intercalate lines.toList)

/-- True if a key goes to the editor of `s`: no form, find bar, list or dialog has the keys. -/
private def keysHere (s : State) : Bool :=
  s.overlay.isNone && !(s.find?.any (·.focused)) && !(s.form?.any (·.focused))

/-- The cards and the headers of one group. -/
def groupOps (st : State) (l : Layout) (p : PxLayout) : Array ChromeOp := Id.run do
  let some c := column? st l p | return #[]
  let th := st.theme
  let line := th.fgOr .borderLine (toneColor st .plain)
  let mut out : Array ChromeOp := #[]
  for v in st.rowsShown c.rows do
    -- the top of the card can be above the editor: its ops are made at the top and shifted
    let y0 : Int := (c.top : Int) + c.pts v.from_ - c.pts v.cut + gap
    let y1 : Int := (c.top : Int) + c.pts v.to - gap + (if v.goesOn then 3 * radius else 0)
    let h := (y1 - y0).toNat
    let at_ (op : ChromeOp) : ChromeOp := .shift 0 (y0 * 100) op
    let head := c.pts st.cur.fold.headerRows - 2 * gap + (if v.row.isOpen then gap else 0)
    -- a card of the selection is filled, that of the caret has a tint: a key changes the first
    if v.inSelection then
      let filled := if v.row.isOpen then min h (c.pts (st.cur.fold.headerRows - min
        st.cur.fold.headerRows v.cut) - gap) else h
      out := out.push (at_ (.rect c.x 0 c.w filled (pickColor st) radius 96))
    else if v.lit then
      let strip := if v.row.isOpen then min h (c.pts (st.cur.fold.headerRows - min
        st.cur.fold.headerRows v.cut) - gap) else h
      out := out.push (at_ (.rect c.x 0 c.w strip th.findMatchBg radius 200))
    else if v.selected && !v.row.isOpen then
      out := out.push (at_ (.rect c.x 0 c.w h (pickColor st) radius 28))
    out := out.push (at_ (.stroke c.x 0 c.w h (if v.selected then pickColor st else line) 1 radius))
    if v.from_ == 0 && v.cut ≥ st.cur.fold.headerRows then continue
    -- the ring of the keyboard, around the header alone also when the row is open: it ends above
    -- the first line of the notes
    if v.focused && keysHere st then
      let below := if v.notes.isEmpty then gap else 3 * gap
      let strip := if v.row.isOpen then min h (c.pts st.cur.fold.headerRows - below) else h
      if v.row.isOpen && !v.lit then
        out := out.push (at_ (.rect c.x 0 c.w strip (pickColor st) radius 28))
      out := out.push (at_ (.stroke c.x 0 c.w strip (pickColor st) 2 radius))
    for op in headerOps st v c.w head do
      out := out.push (.shift ((c.x : Int) * 100) (y0 * 100) op)
    let mut k := 0
    for note in v.notes do
      let y := c.pts (st.cur.fold.headerRows + k) - 3 * gap
      let x := noteX st
      out := out.push (.shift ((c.x : Int) * 100) (y0 * 100) (.text x
        y (st.uiMetrics.ellipsize 12 400 note (c.w - min c.w 60)) 12
        (toneColor st (if v.header.tone == .bad then .bad else .plain))))
      k := k + 1
  if out.isEmpty then return out
  -- where the row that is dragged lands: a thick line between two cards, with a knob at its start
  if let some { key, over? := some (to, below), uid, .. } := st.rowDrag? then
    if uid == st.cur.uid then
      for v in st.rowsShown c.rows do
        let y0 : Int := (c.top : Int) + c.pts v.from_ - c.pts v.cut
        if v.row.key == key then
          -- (the card that moves is dim)
          let h := ((c.top : Int) + c.pts v.to - y0 - 2 * gap).toNat
          out := out.push (.shift 0 ((y0 + gap) * 100) (.rect c.x 0 c.w h th.editor.bg radius 130))
      for v in st.rowsShown c.rows do
        if v.row.key != to then continue
        let y : Int := (c.top : Int) + (if below then (c.pts v.to : Int) else
          (c.pts v.from_ : Int) - c.pts v.cut)
        let color := th.fgOr .focusBorder th.accent.fg
        out := out ++ #[.shift 0 ((y - 2) * 100) (.rect c.x 0 c.w 4 color 2),
          .shift 0 ((y - 6) * 100) (.rect (c.x - min c.x 4) 0 12 12 color 6)]
  return #[.clip c.clip.x c.clip.y c.clip.w c.clip.h] ++ out ++ #[.unclip]

/-- The painter of the rows, for each group of the editor. -/
def ops (s : State) (l : Layout := layout s) : Array ChromeOp :=
  match l.px with
  | none => #[]
  | some p =>
    groupOps s l p ++ (if l.splitBorder.isEmpty then #[] else
      let st := s.inactiveLook
      groupOps st (layout st) p)

/-- The masks of the drawn icons of the headers on screen, for the shell: one `FormulaDraw` without
ops, nothing without such an icon. -/
def formulaMasks (s : State) (l : Layout := layout s) : Array FormulaDraw := Id.run do
  let some p := l.px | return #[]
  let of (st : State) (l : Layout) : Array (String × Nat) :=
    match column? st l p with
    | some c => (st.rowsShown c.rows).flatMap fun v =>
      #[(v.header.icon, iconSize)] ++
        (#[v.header.state, v.check] ++ (if v.hasSorry then #["sorry"] else #[])).filterMap
          fun w => (stateMark? w).map (·, markSize)
    | none => #[]
  let names := of s l ++ (if l.splitBorder.isEmpty then #[] else
    let st := s.inactiveLook
    of st (layout st))
  let names := names.foldl (fun ns n => if ns.contains n then ns else ns.push n) #[]
  let ms := names.flatMap fun (n, size) =>
    if (RingIcons.icon? n).isSome then RingIcons.masks n size (PxRing.ctx s).dpi else #[]
  return if ms.isEmpty then #[] else #[{ x := 0, y := 0, w := 0, h := 0, masks := ms }]

/-- The place of the block below a row of the active tab, when a part of it is on screen
(`State.setRowBlock`). -/
def blockPlace? (s : State) (l : Layout := layout s) : Option BlockPlace := do
  let c ← column? s l (← l.px)
  let i ← s.blockRow?
  let row ← s.cur.fold.rows[i]?
  let v := s.viewRows c.rows
  let (r, k) ← v.rows.zipIdx.findSome? fun ((line, part), r) =>
    match part with
    | .block k => if row.holds line then some (r, k) else none
    | _ => none
  return { x := c.x + 6, y := (c.top : Int) + c.pts r - c.pts k, w := c.w - min c.w 12,
           h := c.pts row.blockRows - 2 * gap, clip := c.clip }

/-- The name of the target of the row `v`. -/
private def targetName (v : RowView) : String :=
  s!"row:{if v.row.key.isEmpty then toString (v.row.first + 1) else v.row.key}"

/-- The headers on screen with their boxes, and the state that draws them. With two groups they are
those of the group that shows rows, the focused one first. -/
private def headers (s : State) (l : Layout) : State × Array (RowView × PxRect) := Id.run do
  let some p := l.px | return (s, #[])
  let of (st : State) (l : Layout) : Array (RowView × PxRect) :=
    match column? st l p with
    | none => #[]
    | some c => (st.rowsShown c.rows).filterMap fun v =>
      if v.cut > 0 then none else
      some (v, ⟨c.x, c.top + c.pts v.from_, c.w, c.pts st.cur.fold.headerRows⟩)
  let own := of s l
  if !own.isEmpty || l.splitBorder.isEmpty then return (s, own)
  let st := s.inactiveLook
  return (st, of st (layout st))

/-- The named targets of the headers on screen: `row:<name>`, where a press opens or closes the
row. -/
def targets (s : State) (l : Layout := layout s) : Array (String × PxRect) :=
  (headers s l).2.map fun (v, r) => (targetName v, r)

/-- The tooltip of the target `n` of a header (`cutWords?`). -/
def tip? (s : State) (n : String) : Option String := do
  let (st, hs) := headers s (layout s)
  let (v, r) ← hs.find? fun (v, _) => targetName v == n
  cutWords? st v r.w

end PxRows

end Ideil.UI
