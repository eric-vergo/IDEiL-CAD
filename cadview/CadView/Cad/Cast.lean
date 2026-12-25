/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import LeanKernel.Draw
import CadView.Cad.NumberForm
import CadView.Scene.Basic

/-!
# Orthographic pictures and edge depths

Pixel sampling, shading and palette adapted from Rouan van der Ende's LeanKernel/Draw.lean
(leancad, Apache 2.0). This version accepts an explicit camera and exposes the first hit.

The worker uses the kernel's rays, intersections, box pruning and PNG encoder. Keep the
arithmetic in `Cast.pixel`, `Cast.png` and `Cast.colors` in step with `Solid.picture`.
The kernel's picture also calculates a volume, which this view does not use.
-/

namespace CadView.Cad

open LeanKernel
open scoped FloatConst

/-- A frame with a prepared recipe. Ray parameters start at the depth of the box center. -/
structure Cast where
  /-- The recipe for surface lookup. -/
  solid : Solid
  /-- Directions on the screen. -/
  right : F3
  /-- The upward direction. -/
  up : F3
  /-- Direction from the eye. -/
  dir : F3
  /-- The box projected onto the screen. -/
  screen : Draw.Frame
  /-- Depth of the box center and its half extent along the viewing direction. -/
  depth : Draw.Frame
  /-- Half the side of the square. -/
  half : Float
  /-- Width of a pixel. -/
  step : Float
  /-- Pixels on each side. -/
  size : Nat
  /-- The direction of illumination. -/
  light : F3
  /-- The recipe prepared for tracing. -/
  sight : Draw.Sight

namespace Cast

/-- Prepare a picture of the solid `s` in the frame of the box `box`, with perpendicular unit
vectors `dir` and `up`. Refuse if the frame is degenerate. The caller knows that `s` has a boundary.
-/
def within (s : Solid) (box : Box) (dir up : F3) (size : Nat) : Except String Cast := do
  unless size > 0 && size ≤ 1024 && (dir.dot dir - 1).abs ≤ 1e-12 &&
      (up.dot up - 1).abs ≤ 1e-12 && (dir.dot up).abs ≤ 1e-12 do
    throw "invalid picture size or camera axes"
  -- Preserve the arithmetic of Solid.picture exactly on its own basis.
  let z := dir.cross ⟨0, 0, 1⟩
  let right := if z.dot z > 0 && (F3.unit z).cross dir == up then F3.unit z
    else F3.unit (dir.cross up)
  let up := right.cross dir
  let screen := Draw.Frame.of right up box
  let depth := Draw.Frame.of dir up box
  let half := max screen.wide screen.high
  let step := 2 * half / size.real
  unless [screen.x, screen.y, half, step, depth.x, depth.wide].all (·.isFinite) &&
      step > 0 && depth.wide > 0 do throw "the picture has no finite frame"
  let sight ← (Draw.Sight.of right up s).mapError toString
  let light := F3.unit (up.smul 2 - dir.smul 2 - right)
  return { solid := s, right, up, dir, screen, depth, half, step, size, sight, light }

/-- Prepare a picture with perpendicular unit vectors `dir` and `up`. Refuse before
tracing if the kernel rejects the solid, if its exact arithmetic does not cover a number
of the recipe (`badNumber?`) or if the frame is degenerate. -/
def make (s : Solid) (dir up : F3) (size : Nat) : Except String Cast := do
  if let some why := (badNumber? s).orElse fun _ => s.no then throw (toString why)
  -- after the numbers, since the test for an end computes with them
  (Brep.checked s).mapError toString
  let some box := s.extent | throw "a solid that tells no box is not drawn"
  within s box dir up size

/-- The basis, center, half side and pixel width sent with this picture. -/
def frame (c : Cast) : Array Float :=
  #[c.right.x, c.right.y, c.right.z, c.up.x, c.up.y, c.up.z, c.dir.x, c.dir.y, c.dir.z,
    c.screen.x, c.screen.y, c.half, c.step]

/-- First hit at the screen coordinates `x`, `y`, with depth relative to the box center. -/
def first (c : Cast) (s : Draw.Sight) (x y : Float) : Option (Float × Held) := do
  let p := c.right.smul x + c.up.smul y + c.dir.smul c.depth.x
  let ((t, some h), _) :: _ := s.spans p c.dir | none
  return (t, h)

private def equalHeld : Held → Held → Bool
  | .flat n d, .flat m e => n == m && d == e
  | .round c a k r, .round b v j q => c == b && a == v && k == j && r == q
  | .ring c a e f k, .ring b v g h j => c == b && a == v && e == g && f == h && k == j
  | .quad c a i k q p, .quad b v j l r t =>
    c == b && a == v && i == j && k == l && q == r && p == t
  | .axes c u v t i j k g e s, .axes b w x y l m n h f r =>
    c == b && u == w && v == x && t == y && i == l && j == m && k == n &&
      g == h && e == f && s == r
  | .husk a, .husk b => a == b
  | _, _ => false

/-- The surface of a hit on the ray through a pixel center. Use the order of `Solid.number`,
the table used by `Brep.makeAs`. It merges repeated planes, including reversed normals.
If different entries round to the same polynomial, return no index. -/
def hit (c : Cast) (i j : Nat) : Option (Float × Option Nat) := do
  guard (i < c.size && j < c.size)
  let x := c.screen.x + (i.real + 0.5) * c.step - c.half
  let y := c.screen.y + c.half - (j.real + 0.5) * c.step
  let localSight ← c.sight.narrowed ⟨x, y, c.step / 2, c.step / 2⟩
  let (t, h) ← c.first localSight x y
  let table := (c.solid.number (some ⟨none, []⟩) []).1.map (·.1)
  let candidates := c.solid.surfsOf.filter (equalHeld h ·.held)
  let ids := table.zipIdx.filter fun (a, _) => candidates.any fun b => (a.same b).isSome
  return (t, match ids with | [(_, k)] => some k | _ => none)

/-- What a pixel shows: how bright, whether mostly a curved surface, and the smallest depth. Sample
the four quadrants in kernel order; fewer than two hits show nothing. -/
def look (c : Cast) (j i : Nat) (s : Draw.Sight) : Option (Float × Bool × Float) := Id.run do
  let mut near : Float := 1 / 0
  let mut seen : List (Float × Bool) := []
  for (u, v) in ([(0.25, 0.25), (0.75, 0.25), (0.25, 0.75), (0.75, 0.75)] :
      List (Float × Float)) do
    let x := c.screen.x + (i.real + u) * c.step - c.half
    let y := c.screen.y + c.half - (j.real + v) * c.step
    if let some (t, h) := c.first s x y then
      let p := c.right.smul x + c.up.smul y + c.dir.smul c.depth.x
      let g := h.grad (p + c.dir.smul t)
      let n := F3.unit (if g.dot c.dir > 0 then g.smul (-1) else g)
      let shade := (0.2 + 0.8 * max 0 (n.dot c.light)) * (0.75 - 0.25 * t / c.depth.wide)
      seen := (shade, !(h matches .flat ..)) :: seen
      near := min near t
  if seen.length < 2 then return none
  let curved := (seen.filter (·.2)).length * 2 > seen.length
  let shade := (seen.foldl (fun (acc : Float) x => acc + x.1) 0) / seen.length.real
  return some (shade, curved, near)

/-- The palette index for a pixel (`look`). -/
def pixel (c : Cast) (j i : Nat) (s : Draw.Sight) : UInt8 :=
  match c.look j i s with
  | none => 0
  | some (shade, curved, _) =>
    (if curved then 128 else 1) + (126 * min 1 (max 0 shade)).toUInt8

/-- The kernel palette with its transparent first entry. -/
def colors : Array (UInt8 × UInt8 × UInt8) :=
  let ramp (a b : Float × Float × Float) := (Array.range 127).map fun i =>
    let mix (p q : Float) := (p + (q - p) * (i.real / 126)).toUInt8
    (mix a.1 b.1, mix a.2.1 b.2.1, mix a.2.2 b.2.2)
  #[(0, 0, 0)] ++ ramp (8, 14, 40) (170, 215, 255) ++ ramp (50, 20, 0) (255, 205, 90)

/-- The row `j` of the picture: `one` of each pixel, `none_` where the solid is not. -/
def row {α : Type} (c : Cast) (none_ : α) (one : Nat → Draw.Sight → α) (j : Nat) : Array α :=
  Draw.across none_ (fun i n =>
    ⟨c.screen.x + (i.real + n.real / 2) * c.step - c.half,
      c.screen.y + c.half - (j.real + 0.5) * c.step, n.real * c.step / 2, c.step / 2⟩)
    one c.sight 0 c.size #[]

/-- Trace rows in parallel and encode the image with the kernel's PNG writer. -/
def png (c : Cast) : ByteArray :=
  let rows := (Array.range c.size).map fun j => Task.spawn fun _ => c.row 0 (c.pixel j) j
  Draw.png c.size c.size colors ⟨rows.flatMap (·.get)⟩

/-- Sample the pixel at the projected edge point itself. At silhouettes a nearby
quadrant can land on a different face. Allow one thousandth of a pixel in depth
for coincident hits. Without a nearer hit keep the line. -/
def visible (c : Cast) (p : F3) : Bool := Id.run do
  let x := p.dot c.right
  let y := p.dot c.up
  let some s := c.sight.narrowed ⟨x, y, c.step / 2, c.step / 2⟩ | return true
  let some (t, _) := c.first s x y | return true
  return p.dot c.dir - c.depth.x ≤ t + c.step / 1000

/-- One digit per point in edge order. -/
def marks (c : Cast) (edges : Array Scene.Edge) : String := Id.run do
  let mut out := ""
  for e in edges do
    let a := e.points
    for i in [0:e.pointCount] do
      let p := ⟨a.get! (3 * i), a.get! (3 * i + 1), a.get! (3 * i + 2)⟩
      out := out.push (if c.visible p then '1' else '0')
  return out

end Cast

end CadView.Cad
