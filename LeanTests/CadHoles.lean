/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.CadMesh

/-!
# Plates with many holes

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.CadHoles.run`). The code is
`cadview/CadView/Cad/Mesh/Polygon.lean`: the holes of a face are joined to its outline by bridges,
and the polygon is cut into triangles.

* **Plates**: rows, a grid, holes of several sizes, a hole close to the edge, square holes, and a
  row across the plate. The top and the bottom have triangles, their area is the area of the outline
  less that of the holes, no triangle lies in a hole, and the triangles of the whole solid close up
  and face out.
* **Polygons**: grids of regular polygons as holes in a rectangle, each also turned in the plane, so
  that corners which lie on one line do so only up to rounding. No triangle is flat or turned over,
  their areas add up to the area of the region, and each side belongs to two triangles, or to one
  along the outline and the holes.
* **Pinches**: holes that touch the outline at a corner, and outlines that come to one place twice,
  pass the same checks.
-/

namespace LeanTests.CadHoles

open LeanKernel
open LeanKernel.Solid (block cylinder cuts)
open CadView.Cad.Mesh (P2 Mesh MeshFace bridge earClip cross3 area2)
open LeanTests.CadMesh (drawn inner unpaired inward meshOf)
open LeanTests.Support (Check)

/-! ## Plates -/

/-- A hole through a plate, about `(x, y)`: a round one of radius `r`, or a square one whose side
is twice `r`. -/
structure Hole where
  /-- Its place along the plate. -/
  x : Rat
  /-- Its place across the plate. -/
  y : Rat
  /-- Its radius, or half its side. -/
  r : Rat := 1 / 4
  /-- Whether it is square. -/
  square : Bool := false

/-- The solid that is taken out for the hole. -/
def Hole.tool (h : Hole) : Solid :=
  if h.square then block (vec (h.x - h.r) (h.y - h.r) (-1)) (vec (h.x + h.r) (h.y + h.r) 1)
  else cylinder (vec h.x h.y (-1)) (vec h.x h.y 1) h.r

/-- How far `p` is inside the hole: more than 0 inside, less than 0 outside. -/
def Hole.depth (h : Hole) (p : F3) : Float :=
  let (dx, dy) := (p.x - Rat.float h.x, p.y - Rat.float h.y)
  Rat.float h.r - if h.square then max dx.abs dy.abs else (dx * dx + dy * dy).sqrt

/-- The area of the hole. -/
def Hole.area (h : Hole) : Float :=
  let r := Rat.float h.r
  if h.square then 4 * r * r else CadView.Cad.Mesh.pi * r * r

/-- How much less than `Hole.area` the hole takes when it is drawn with chords within `δ`. -/
def Hole.lost (h : Hole) (δ : Float) : Float :=
  if h.square then 0 else 2 * CadView.Cad.Mesh.pi * Rat.float h.r * δ

/-- The checks of the plate of `w` by `d` by 1/2 with the holes `holes`, drawn at the deviation
`δ`. -/
def plateChecks (check : Check) (name : String) (w d : Rat) (holes : List Hole) (δ : Float) :
    IO Unit := do
  let what := s!"cad holes: {name} at {δ}"
  match meshOf (cuts (block (vec 0 0 0) (vec w d (1 / 2))) (holes.map (·.tool))) δ with
  | .error e => check s!"{what}: there is a boundary" false e
  | .ok (_, m) =>
    let refused := m.faces.filterMap fun f => match f.sheet with
      | .error e => some e
      | .ok _ => none
    check s!"{what}: every face has triangles"
      (m.refusal.isNone && refused.isEmpty && m.faces.all fun f => !(drawn f).isEmpty)
      s!"{m.refusal} {refused}"
    check s!"{what}: the triangles close up and face out" (unpaired m == 0 && inward m == 0)
      s!"{unpaired m} open sides, {inward m} triangles face in"
    -- The top and the bottom are the faces with every corner at one height.
    let flat := m.faces.filter fun f => match (drawn f)[0]? with
      | none => false
      | some ((a, _, _), _) => (drawn f).all fun ((x, y, z), _) =>
        [x, y, z].all fun i => (m.points[i]!.z - m.points[a]!.z).abs < 1e-9
    check s!"{what}: the top and the bottom are drawn" (flat.size == 2) s!"{flat.size}"
    let area := Rat.float (w * d) - holes.foldl (· + ·.area) 0
    let lost := holes.foldl (· + ·.lost δ) 0
    for f in flat do
      let got := (drawn f).foldl (init := 0) fun s ((a, b, c), _) =>
        let (pa, pb, pc) := (m.points[a]!, m.points[b]!, m.points[c]!)
        s + F3.len (V3.cross (pb - pa) (pc - pa)) / 2
      check s!"{what}: the triangles have the area of the outline less the holes"
        (area - 1e-9 ≤ got && got ≤ area + lost + 1e-9) s!"{got}, expected {area} to {area + lost}"
      let deepest := (drawn f).foldl (init := -1e308) fun w ((a, b, c), _) =>
        (inner m.points[a]! m.points[b]! m.points[c]!).foldl (init := w) fun w p =>
          holes.foldl (fun w h => max w (h.depth p)) w
      check s!"{what}: no triangle lies in a hole" (deepest ≤ δ) s!"{deepest}"

/-- `n` holes in a row along the plate, one apart, the first at 1. -/
def row (n : Nat) (square : Bool := false) : List Hole :=
  (List.range n).map fun i => { x := (i + 1 : Nat), y := 1, square }

/-- The checks of the plates. -/
def plates (check : Check) : IO Unit := do
  for δ in [0.05, 0.02, 0.01] do
    plateChecks check "three holes in a row" 8 2 [⟨1, 1, 1 / 4, false⟩, ⟨3, 1, 1 / 4, false⟩,
      ⟨6, 1, 1 / 4, false⟩] δ
    plateChecks check "three holes at even steps" 8 2 [⟨1, 1, 1 / 4, false⟩,
      ⟨3, 1, 1 / 4, false⟩, ⟨5, 1, 1 / 4, false⟩] δ
    plateChecks check "two holes in a row and one beside" 8 2 [⟨1, 1, 1 / 4, false⟩,
      ⟨3, 1, 1 / 4, false⟩, ⟨6, 1 / 2, 1 / 4, false⟩] δ
  let δ := 0.02
  plateChecks check "four holes in a row" 5 2 (row 4) δ
  plateChecks check "ten holes in a row" 11 2 (row 10) δ
  plateChecks check "ten holes in a row across" 2 11 ((row 10).map fun h =>
    { h with x := h.y, y := h.x }) δ
  plateChecks check "a grid of 5 by 4 holes" 6 5 ((List.range 20).map fun i =>
    { x := (i % 5 + 1 : Nat), y := (i / 5 + 1 : Nat) }) δ
  plateChecks check "holes of four sizes" 8 3 [⟨1, 1, 1 / 8, false⟩, ⟨2, 1, 1 / 2, false⟩,
    ⟨4, 3 / 2, 1, false⟩, ⟨6, 1, 1 / 4, false⟩, ⟨6, 2, 1 / 2, false⟩, ⟨7, 1, 1 / 3, false⟩] δ
  plateChecks check "a hole close to the edge" 6 2 (⟨5, 501 / 2000, 1 / 4, false⟩ ::
    ⟨23 / 4 - 1 / 1000, 1, 1 / 4, false⟩ :: row 4) δ
  plateChecks check "five square holes in a row" 6 2 (row 5 true) δ
  plateChecks check "a grid of 5 by 4 square holes" 6 5 ((List.range 20).map fun i =>
    { x := (i % 5 + 1 : Nat), y := (i / 5 + 1 : Nat), square := true }) δ
  plateChecks check "square and round holes in turn" 8 2 ((row 7).mapIdx fun i h =>
    { h with square := i % 2 == 0 }) δ

/-! ## Polygons -/

/-- `p` turned by `θ` about the origin. -/
def turned (θ : Float) (p : P2) : P2 :=
  ⟨p.u * θ.cos - p.v * θ.sin, p.u * θ.sin + p.v * θ.cos⟩

/-- What is wrong with the triangles of the rectangle `outer` less the polygons `holes` (clockwise),
or `none`. -/
def fault? (outer : Array P2) (holes : Array (Array P2)) : Option String := Id.run do
  let mut pts := outer
  let mut loops : Array (Array Nat) := #[Array.range outer.size]
  for h in holes do
    loops := loops.push ((Array.range h.size).map (· + pts.size))
    pts := pts ++ h
  let size := fun (f : P2 → Float) =>
    (outer.map f).foldl max (-1e308) - (outer.map f).foldl min 1e308
  let w := size (·.u) + size (·.v)
  let eps := 1e-13 * w * w
  -- Corners at one place are the same corner.
  let own := pts.map fun p => (pts.findIdx? (· == p)).getD 0
  loops := loops.map (·.map (own[·]!))
  let some poly := bridge pts loops[0]! (loops.extract 1 loops.size) eps
    | return some "a hole is not joined"
  let some tris := earClip pts poly eps | return some "no ear left"
  let twice := fun ((a, b, c) : Nat × Nat × Nat) => cross3 pts[a]! pts[b]! pts[c]!
  if tris.any (twice · ≤ eps) then return some "a triangle is flat or turned over"
  let want := loops.foldl (fun s l => s + area2 pts l) 0
  let got := tris.foldl (fun s t => s + twice t) 0
  if (got - want).abs > 1e-9 * want then return some s!"twice the area is {got}, not {want}"
  let mut rim : Std.HashSet (Nat × Nat) := {}
  for l in loops do
    for i in [0:l.size] do rim := rim.insert (l[i]!, l[(i + 1) % l.size]!)
  let mut sides : Std.HashMap (Nat × Nat) Nat := {}
  for (a, b, c) in tris do
    for s in [(a, b), (b, c), (c, a)] do sides := sides.insert s (sides.getD s 0 + 1)
  for (s, k) in sides.toList do
    if k != 1 then return some s!"the side {s} is used {k} times"
    if rim.contains s == sides.contains (s.2, s.1) then return some s!"the side {s} is open"
  return none

/-- The checks of the polygons. -/
def polygons (check : Check) : IO Unit := do
  for sides in [3, 4, 5, 8] do
    let mut faults : Array String := #[]
    for θ in [0, 0.3, CadView.Cad.Mesh.pi / 4, CadView.Cad.Mesh.pi / 2, CadView.Cad.Mesh.pi] do
      for (nx, ny) in [(1, 1), (3, 1), (10, 1), (1, 7), (4, 4)] do
        for r in [0.2, 0.45] do
          for first in [0, CadView.Cad.Mesh.pi / 4, 0.4] do
            let holes := (Array.range (nx * ny)).map fun i =>
              (Array.range sides).map fun k =>
                let a := first - CadView.Cad.Mesh.turn * k.toFloat / sides.toFloat
                turned θ ⟨(i % nx).toFloat + 1 + r * a.cos, (i / nx).toFloat + 1 + r * a.sin⟩
            let (w, h) := (nx.toFloat + 1, ny.toFloat + 1)
            if let some why := fault? (#[⟨0, 0⟩, ⟨w, 0⟩, ⟨w, h⟩, ⟨0, h⟩].map (turned θ)) holes then
              faults := faults.push s!"{nx} by {ny}, radius {r} from {first}, turned {θ}: {why}"
    check s!"cad holes: grids of holes with {sides} corners, turned in the plane" faults.isEmpty
      s!"{faults.size} faults: {faults.toList.take 3}"

/-- Regions whose boundary comes to one place twice, as a face does where more than two surfaces
meet: what each is, its outline, and its holes. -/
def pinched : List (String × Array P2 × Array (Array P2)) :=
  let square : Array P2 := #[⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 4⟩, ⟨0, 4⟩]
  [("a hole that touches a corner", square, #[#[⟨0, 0⟩, ⟨1, 2⟩, ⟨2, 1⟩]]),
   ("a hole that touches a corner on its other side", square, #[#[⟨4, 4⟩, ⟨3, 2⟩, ⟨2, 3⟩]]),
   ("two holes that touch one corner", square,
     #[#[⟨0, 0⟩, ⟨1, 3⟩, ⟨1.25, 2⟩], #[⟨0, 0⟩, ⟨2, 1.25⟩, ⟨3, 1⟩]]),
   ("a hole that touches two corners", square, #[#[⟨0, 0⟩, ⟨1.5, 2.5⟩, ⟨4, 4⟩, ⟨2.5, 1.5⟩]]),
   ("an outline of two parts that meet at a point",
     #[⟨0, 0⟩, ⟨2, -1⟩, ⟨2, 1⟩, ⟨0, 0⟩, ⟨-2, 1⟩, ⟨-2, -1⟩], #[]),
   ("an outline that goes round a hole at its corner",
     #[⟨0, 0⟩, ⟨1, 2⟩, ⟨2, 1⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 4⟩, ⟨0, 4⟩], #[])]

/-- The checks of the regions that are pinched. -/
def pinches (check : Check) : IO Unit := do
  for (what, outer, holes) in pinched do
    let faults := [0, 0.3, 1.1, CadView.Cad.Mesh.pi / 2, 2.5].filterMap fun θ =>
      (fault? (outer.map (turned θ)) (holes.map (·.map (turned θ)))).map (θ, ·)
    check s!"cad holes: {what}" faults.isEmpty s!"{faults}"

/-- The checks of this module. -/
def run (check : Check) : IO Unit := do
  polygons check
  pinches check
  plates check

end LeanTests.CadHoles
