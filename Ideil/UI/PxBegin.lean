/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.PxPlanes
import Ideil.UI.PxRibbon
import Ideil.UI.View

/-!
# The buttons in the picture of an empty part

While the text beside the picture of the CAD layout shows no solid, the picture says so
(`RunCad.beginLines`) and offers a sketch and the solids of the ribbon as buttons, with the same
icons, names and commands (`Ribbon.Group.solids`). A press opens the form. The planes of the form of
a sketch take the place of the buttons, and so does a sketch that is open.
-/

namespace Ideil.UI.PxBegin

open Ideil.Core Ideil.Term

/-- The points between a line of text and the buttons. -/
def gap : Nat := 14

/-- The room for the two lines and the buttons in the picture of the focused tab of `s`; `none` when
the picture has a solid or shows the preview of one or the planes that a form can take, is not on
screen or has no room. -/
private def room? (s : State) (l : Layout) : Option PxRect := do
  if !s.cadLayout.on || !s.cur.kind.isCad || !RunCad.drawsPixels s l then none
  if (RunCad.beginLines s.cur.cad).isEmpty || (s.trialShown? s.cur.cad).isSome then none
  if (PxPlanes.form? s).isSome then none
  let r ← RunCad.picturePt? l s.cur.cad
  if r.h < 48 + 2 * gap + PxRibbon.entryH then none
  return r

/-- The top of the first line in the picture `r`. -/
private def top (r : PxRect) : Nat := r.y + (r.h - (48 + 2 * gap + PxRibbon.entryH)) / 2

/-- The buttons with their boxes, for the picture of the focused tab of `s`. There are none when
they do not fit into its width. -/
private def group (s : State) (l : Layout) : Array (Ribbon.Button × PxRect) := Id.run do
  let some r := room? s l | return #[]
  let m := s.uiMetrics
  let cs := #[.cadOperation "sketch"] ++ Ribbon.Group.solids.commands
  let bs : Array Ribbon.Button := (cs.filter (!·.hidden)).map fun c =>
    { command := c, needs? := Ribbon.needs? s c }
  let ws := bs.map fun b => PxRibbon.widthOf m (RingSets.face b.command).2
  let all := ws.foldl (· + ·) 0
  if all > r.w then return #[]
  let mut x := r.x + (r.w - all) / 2
  let mut out := #[]
  for (b, w) in bs.zip ws do
    out := out.push (b, (⟨x, top r + 24 + gap, w, PxRibbon.entryH⟩ : PxRect))
    x := x + w
  return out

/-- The buttons on the screen, in whichever editor group the picture is. An open form covers the
picture or is beside it, and the buttons stay unless it asks for a plane. -/
def buttons (s : State) (l : Layout := layout s) : Array (Ribbon.Button × PxRect) :=
  group s l ++ if l.splitBorder.isEmpty then #[] else
    let t := s.inactiveLook
    group t (layout t)

/-- The painter for the picture of the focused tab of `s`: the first line in the ink of the text,
the buttons, and the second line dimmer. -/
def ops (s : State) (l : Layout) : Array ChromeOp := Id.run do
  let some r := room? s l | return #[]
  let lines := RunCad.beginLines s.cur.cad
  let mut out := #[ChromeOp.clip r.x r.y r.w r.h]
  for h : i in [0:lines.size] do
    let w := s.uiMetrics.widthPt 13 400 lines[i]
    let y := if i == 0 then top r else top r + 24 + 2 * gap + PxRibbon.entryH
    out := out.push (.text (r.x + (r.w - min r.w w) / 2) y lines[i] 13 s.theme.editor.fg 400
      (if i == 0 then 255 else 170))
  for (b, bx) in group s l do out := out ++ PxRibbon.entryOps s b bx
  return out.push .unclip

/-- The masks of the icons that `ops` draws. -/
def masks (s : State) (l : Layout) : Array MaskSpec :=
  (group s l).flatMap fun (b, _) =>
    RingIcons.masks (RingSets.face b.command).1 PxRibbon.iconSize (PxRing.ctx s).dpi

/-- The command of a left press at the window point `(x, y)`. There is none while a dialog, a menu
or a form is open: the press is for that. -/
def actionAt? (s : State) (l : Layout) (x y : Nat) : Option Command := do
  if s.overlay.isSome || s.mode != .normal || s.form?.isSome then none
  ((buttons s l).find? (·.2.contains x y)).map (·.1.command)

/-- The named targets: `begin.<key>`. -/
def targets (s : State) (l : Layout := layout s) : Array (String × PxRect) :=
  (buttons s l).map fun (b, r) => (s!"begin.{b.command.key}", r)

end Ideil.UI.PxBegin
