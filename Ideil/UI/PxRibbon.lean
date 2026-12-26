/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.PxRing
import Ideil.UI.Ribbon
import Ideil.UI.VM.Types

/-!
# The ribbon of the CAD layout in pixels

A band under the title bar, across the window (`PxLayout.ribbon`), with the entries of
`Ideil.UI.Ribbon.buttons`: each is an icon over its name, with a thin line between two groups. An
entry that is on is filled, one that needs something is dim, and the one under the pointer has the
hover colour of the lists.

The last entry is the overflow button. Its menu has the commands without a place in the band
(`Ribbon.moreCommands`), and before them the last entries where the window has no room for every
entry (`places`). The band stands for no cell of the grid. A press on an
entry is its command (`actionAt?`), and a press beside the entries does nothing.

The named targets are `ribbon.<key>` with the key of the command (`Command.key`), and
`ribbon.cadRibbonMore` for the overflow button.
-/

namespace Ideil.UI.PxRibbon

open Ideil.Core Ideil.Term

/-- The size of the names, in points. -/
def font : Nat := 11

/-- The side of an icon, in points. -/
def iconSize : Nat := 18

/-- The room at each side of a name in its entry. -/
def pad : Nat := 6

/-- The least width of an entry. -/
def minW : Nat := 44

/-- The height of an entry. -/
def entryH : Nat := 46

/-- The room of the line between two groups. -/
def gapW : Nat := 13

/-- The room at each end of the band. -/
def margin : Nat := 8

/-- The width of the entry with the name `name`. -/
def widthOf (m : UiMetrics) (name : String) : Nat := max minW (m.widthPt font 400 name + 2 * pad)

/-- Those of the entries `bs` whose place `keep` takes. The first one left of a group starts it. -/
def entries (bs : Array Ribbon.Button) (keep : Nat → Bool) : Array Ribbon.Button := Id.run do
  let mut out := #[]
  let mut first := false
  for h : i in [0:bs.size] do
    first := first || bs[i].first
    if keep i then
      out := out.push { bs[i] with first }
      first := false
  return out

/-- The entries that the band `r` shows with their boxes, and those that go into the overflow menu.
They stand in the middle of the band with the overflow button after them, for which the room is
kept. `Ribbon.rank` says which entries go first; those of one rank go from the end. -/
def places (m : UiMetrics) (r : PxRect) (bs : Array Ribbon.Button) :
    Array (Ribbon.Button × PxRect) × Array Ribbon.Button := Id.run do
  if r.isEmpty then return (#[], #[])
  let y := r.y + (r.h - min r.h entryH) / 2
  let stop := r.x + r.w - min r.w margin
  let more := widthOf m (RingSets.face .cadRibbonMore).2
  -- the entries as they stand from the left end, and the right edge of the last one
  let placed (bs : Array Ribbon.Button) : Array (Ribbon.Button × PxRect) × Nat := Id.run do
    let mut x := r.x + margin
    let mut out := #[]
    for h : i in [0:bs.size] do
      if bs[i].first && i > 0 then x := x + gapW
      let w := widthOf m (Ribbon.label bs[i].command)
      out := out.push (bs[i], ⟨x, y, w, entryH⟩)
      x := x + w
    return (out, x)
  -- what goes, in this order
  let order := (Array.range bs.size).qsort fun i j =>
    let rank (i : Nat) : Nat := (bs[i]?.map (Ribbon.rank ·.command)).getD 0
    rank i > rank j || (rank i == rank j && i > j)
  let mut gone := 0
  for _ in bs do
    if (placed (entries bs fun i => !(order.extract 0 gone).contains i)).2 + gapW + more ≤ stop then
      break
    gone := gone + 1
  let out := order.extract 0 gone
  let (ps, x) := placed (entries bs fun i => !out.contains i)
  let dx := (stop - x - gapW - more) / 2
  return (ps.map fun (b, p) => (b, { p with x := p.x + dx }), entries bs fun i => out.contains i)

/-- The box of the overflow button after the entries `ps` in the band `r`. -/
def moreBox (m : UiMetrics) (r : PxRect) (ps : Array (Ribbon.Button × PxRect)) : PxRect :=
  let x := (ps.back?.map fun (_, b) => b.x + b.w + gapW).getD (r.x + margin)
  ⟨x, r.y + (r.h - min r.h entryH) / 2, widthOf m (RingSets.face .cadRibbonMore).2, entryH⟩

/-- The entries of the frame of `s` with their boxes, the overflow button last when there is one,
and the entries of its menu. Empty without the band. -/
def row (s : State) (l : Layout := layout s) :
    Array (Ribbon.Button × PxRect) × Array Ribbon.Button :=
  match l.px with
  | none => (#[], #[])
  | some p =>
    if p.ribbon.isEmpty then (#[], #[]) else
    let (ps, rest) := places s.uiMetrics p.ribbon (Ribbon.buttons s)
    let rest := rest ++ Ribbon.moreButtons s
    (ps.push ({ command := .cadRibbonMore, first := true }, moreBox s.uiMetrics p.ribbon ps), rest)

/-- The layer of the band in the GUI hit map: a point on it stands for no cell. -/
def layer (l : Layout) : Option VM.Layer := do
  let p ← l.px
  if p.ribbon.isEmpty then none
  return VM.Layer.ofHits (τ := Unit) .ribbon p.ribbon #[] fun _ => .offGrid

/-- The command of a left press at the window point `(x, y)`. There is none while a dialog, a menu
or a list is open: the press is for that. -/
def actionAt? (s : State) (l : Layout) (x y : Nat) : Option Command := do
  let p ← l.px
  if !p.ribbon.contains x y || s.overlay.isSome || s.mode != .normal then none
  ((row s l).1.find? (·.2.contains x y)).map (·.1.command)

/-- The painter of the entry `b` in its box `bx`. -/
def entryOps (s : State) (b : Ribbon.Button) (bx : PxRect) : Array ChromeOp := Id.run do
  let m := s.uiMetrics
  let c := PxRing.inks s.theme
  let fg := s.theme.editor.fg
  let icon := (RingSets.face b.command).1
  let name := Ribbon.label b.command
  let mut out : Array ChromeOp := #[]
  let over := s.overlay.isNone && s.hoverPt.any fun (x, y) => bx.contains x y
  if b.on then out := out.push (.rect bx.x bx.y bx.w bx.h c.mark VsM.radiusSmall)
  else if over then out := out.push (.rect bx.x bx.y bx.w bx.h fg VsM.radiusSmall 28)
  let ink := if b.on then c.markInk else fg
  let alpha := if b.needs?.isSome then 110 else 255
  let ix := bx.x + (bx.w - iconSize) / 2
  let iy := bx.y + 5
  match RingIcons.icon? icon with
  | some _ =>
    let dpi := (PxRing.ctx s).dpi
    out := out ++ RingIcons.ops icon (ix * 100 : Nat) (iy * 100 : Nat) iconSize dpi ink alpha
  | none => if m.icons then
      out := out.push (.icon (Codicon.cp icon) (ix + 1) (iy + 1) (iconSize - 2) ink alpha)
  let tw := m.widthPt font 400 name
  return out.push
    (.text (bx.x + (bx.w - min bx.w tw) / 2) (iy + iconSize + 3) name font ink 400 alpha)

/-- The painter of the band. -/
def ops (s : State) (l : Layout := layout s) : Array ChromeOp := Id.run do
  let some p := l.px | return #[]
  if p.ribbon.isEmpty then return #[]
  let mut out : Array ChromeOp := #[]
  let mut lead := true
  for (b, bx) in (row s l).1 do
    if b.first && !lead then
      out := out.push
        (.rect (bx.x - gapW / 2 - 1) (bx.y + 6) 1 (bx.h - 12) s.theme.borderLine)
    lead := false
    out := out ++ entryOps s b bx
  return out

/-- The masks of the icons that `ops` draws, for the shell: one `FormulaDraw` without ops, nothing
without the band. -/
def formulaMasks (s : State) (l : Layout := layout s) : Array FormulaDraw :=
  let ms := (row s l).1.flatMap fun (b, _) =>
    RingIcons.masks (RingSets.face b.command).1 iconSize (PxRing.ctx s).dpi
  if ms.isEmpty then #[] else #[{ x := 0, y := 0, w := 0, h := 0, masks := ms }]

/-- The named targets: `ribbon.<key>`. -/
def targets (s : State) (l : Layout := layout s) : Array (String × PxRect) :=
  (row s l).1.map fun (b, r) => (s!"ribbon.{b.command.key}", r)

/-- The tooltip of the target `name` of the ribbon. -/
def tip? (s : State) (name : String) : Option String := do
  if !name.startsWith "ribbon." then none
  let key := (name.drop 7).copy
  if key == Command.key .cadRibbonMore then return "More commands of the ribbon"
  ((Ribbon.buttons s).find? (·.command.key == key)).map Ribbon.tip

end Ideil.UI.PxRibbon
