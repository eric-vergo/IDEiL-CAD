/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.View
import Ideil.UI.Codicon
import Ideil.UI.RunFold

/-!
# The marks of the gutter in pixels

The marker column of the cell gutter shows `E`, `W`, `I` and `✦` immediately before the text. In the
pixel GUI, such a mark will read as part of the code (`Wtheorem`). Thus with pixel chrome, the cell
stays blank (`View.drawEditorRow`). The mark is a 9 point codicon, 3 points into the spacer cell
before the cell, clear of the digits and of the text:

* `error`, `warning` and `info` in `editorError/Warning/Info.foreground` (the glyph-margin icons of
  VS Code);
* `light-bulb` in `editorLightBulb.foreground` (#FFCC00).

A press on the cell keeps its cell rule (the fixes, the message).
-/

namespace Ideil.UI.PxGutter

open Ideil.Term

/-- The marks of one group. `st` is the state that draws the group (for the other group,
`inactiveLook`). `l?` is a layout other than the layout of `st` (the sample of the theme editor). -/
def groupOps (st : State) (p : PxLayout) (l? : Option Layout := none) : Array ChromeOp := Id.run do
  let l := l?.getD (layout st)
  if l.gutter.isEmpty || st.cur.kind != .text then return #[]
  let numW := l.gutter.w - min l.gutter.w 2
  let col := l.gutter.x + numW + 1
  let bulb := st.lightbulbLine?
  let mut out := #[]
  -- the group's tile: showing a row in part (`PxTile.inPart`), its marks move with its rows, the
  -- rows after the text have their marks too, and they are cut at the tile's rectangle
  let tile? := p.tiles.find? fun t => t.inPart && t.src.contains l.gutter.x l.gutter.y
  let shownRows := l.gutter.h + ((tile?.map (·.rowsAfter p.geom.cellH)).getD 0)
  let ptAt (c r : Nat) : Nat × Nat := match tile? with
    | some t => p.tilePt t c r
    | none => p.cellPt p.tiles c r
  -- math preview: the rows of `viewRows` (a display block's rows have no marks)
  let rows := st.viewRows shownRows
  -- the chevrons of the ranges that can be closed show while the pointer is over the gutter
  let over := !st.asRows && st.hoverPt.any fun (x, y) =>
    let (x0, y0) := ptAt l.gutter.x l.gutter.y
    let (x1, y1) := ptAt l.text.x (l.gutter.y + l.gutter.h)
    x0 ≤ x && x < x1 && y0 ≤ y && y < y1
  for r in [0:shownRows] do
    let some (line, part) := rows.rowAt r | break
    if part != .text then continue
    if over || (st.folded && st.foldedAt line) then
      if let some closed := st.chevron? line then
        let (x, y) := ptAt (l.gutter.x + numW) (l.gutter.y + r)
        out := out.push (.icon (if closed then Codicon.chevronRight else Codicon.chevronDown)
          (x - min x 2) (y + (p.geom.cellH / 100 - min (p.geom.cellH / 100) 11) / 2) 11
          st.theme.gutter.fg)
    let diags := st.marksOnLine line
    let strong := diags.any (·.severity != .info)
    let isBulb := bulb == some line
    let mark? : Option (Nat × Color) :=
      if h : 0 < diags.size ∧ (strong || !isBulb) then
        let d := diags[0]
        let cp :=
          match d.severity with
          | .error => Codicon.error | .warning => Codicon.warning | _ => Codicon.cp "info"
        some (cp, (st.theme.diag d.severity).fg)
      else if isBulb && !strong then some (Codicon.cp "light-bulb", .rgb 0xFF 0xCC 0x00)
      else none
    if let some (cp, c) := mark? then
      let (x, y) := ptAt col (l.gutter.y + r)
      out := out.push
        (.icon cp (x - min x 3) (y + (p.geom.cellH / 100 - min (p.geom.cellH / 100) 9) / 2) 9 c)
    -- the declaration's mark (`Chrome.declGlyph`: `✓✓` `–` `✗` `?` `!` `⟳`) as a codicon in its
    -- leading cell: a tick for accepted by a second checker (`check-all` where the column has
    -- room, else `check`), `dash` for elaborated only, so the two differ by shape at every
    -- width; `eye-closed` for an item the re-check does not judge; `error`, `question`,
    -- `warning`, `sync`
    if let some (g, k) := Chrome.declMark st line then
      if numW > (toString (line + 1)).length then
        let cp := Codicon.cp (match k with
          | .proved =>
            if g == "✓✓" && numW ≥ (toString (line + 1)).length + 2 then "check-all" else "check"
          | .elaborated => "dash"
          | .unjudged => "eye-closed"
          | .failed => "error" | .sorry => "question" | .warning => "warning" | .pending => "sync")
        let (x, y) := ptAt l.gutter.x (l.gutter.y + r)
        -- (in the card of a row, inside its left border)
        let x := if st.asRows then x + 10 else x
        let c := match (Chrome.markStyle st.theme k).fg with | .default => st.theme.dim.fg | c => c
        out :=
          out.push (.icon cp x (y + (p.geom.cellH / 100 - min (p.geom.cellH / 100) 12) / 2) 12 c)
  match tile? with
  | some t =>
    if out.isEmpty then return out
    let r := p.tileRect t
    return #[.clip r.x r.y r.w r.h] ++ out ++ #[.unclip]
  | none => return out

/-- The painter of the gutter marks, in points: a codicon for each marked line of each group. Empty
without pixel geometry or icons. -/
def ops (s : State) (l : Layout := layout s) : Array ChromeOp :=
  match l.px with
  | none => #[]
  | some p =>
    if !s.uiMetrics.icons then #[] else
    groupOps s p ++ (if l.splitBorder.isEmpty then #[] else groupOps s.inactiveLook p)

/-- The named targets of the diagnostic marks of the focused group: `gutter.mark:<line>` (1-based).
Each is on the marker cell of a shown line with a diagnostic. A press there puts the cursor on the
first diagnostic of the line. -/
def targets (s : State) (l : Layout := layout s) : Array (String × PxRect) := Id.run do
  let some p := l.px | return #[]
  if l.gutter.isEmpty || s.cur.kind != .text then return #[]
  let col := l.gutter.x + (l.gutter.w - min l.gutter.w 2) + 1
  let tile? := p.tiles.find? fun t => t.inPart && t.src.contains l.gutter.x l.gutter.y
  let rows := s.viewRows l.gutter.h
  let mut out := #[]
  for r in [0:l.gutter.h] do
    let some (line, part) := rows.rowAt r | break
    if part != .text || (s.marksOnLine line).isEmpty then continue
    let (x, y) := match tile? with
      | some t => p.tilePt t col (l.gutter.y + r)
      | none => p.cellPt p.tiles col (l.gutter.y + r)
    out := out.push (s!"gutter.mark:{line + 1}",
      (⟨x, y, max 1 (p.geom.cellW / 100), max 1 (p.geom.cellH / 100)⟩ : PxRect))
  return out

end Ideil.UI.PxGutter
