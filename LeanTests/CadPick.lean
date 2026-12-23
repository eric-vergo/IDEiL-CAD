/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.Support.CadModel
import LeanTests.Support.CadParts
import LeanTests.Support.Check
import LeanTests.Support.Timing

/-!
# The part under the pointer

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.CadPick.run`).

* a cube from each standard view and from an oblique one: the face in front, the point on it worked
  out by hand, and the face behind it next;
* an edge just inside and just outside the reach of the pointer, beside and beyond the outline;
* each of the twelve edges from an oblique view: found where a face beside it looks at the viewer,
  not found where none does;
* a face without triangles is not found, and its edges are;
* the kinds of the faces and the faces of the edges in the scene against its triangles;
* the box tree against every triangle and segment of a plate with holes and of a sponge.

With `IDEIL_CAD_PICK_TIMING=1` it also makes a scene of two million triangles and prints how long
the tree and a place under the pointer take.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace LeanTests.CadPick

open Ideil.UI.Cad
open LeanTests.Support (Check)
open LeanTests.Support.CadModel

/-- The camera of the standard view `v`, or an oblique one, fitted to `b`. -/
def cameras (b : Box) : Array (String × Camera) :=
  let c : Camera := {}
  let std := #[("front", StdView.front), ("back", .back), ("left", .left), ("right", .right),
    ("top", .top), ("bottom", .bottom), ("iso", .iso)].map fun (n, v) => (n, (c.standard v).fit b)
  std.push ("oblique", ((c.standard .iso).orbit ⟨0, 0, 0⟩ 0.3 0.2).fit b)

/-- The directions of the sides of a box, out of it. -/
def sides : Array Vec3 := #[⟨1, 0, 0⟩, ⟨-1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, -1, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, -1⟩]

/-- The side of the cube of half side `h` about the origin that the line of sight at `(u, v)`
enters, and the point: worked out from the planes of the sides alone. -/
def entry (h : Float) (c : Camera) (u v : Float) : Option (Vec3 × Vec3) :=
  let r := c.ray u v
  sides.findSome? fun n =>
    let along := V.dot n c.dir
    if along > -1e-9 then none else
    let p := V.add r.origin (V.smul ((h - V.dot n r.origin) / along) c.dir)
    if max p.x.abs (max p.y.abs p.z.abs) ≤ h + 1e-9 then some (n, p) else none

/-- Faces and edges of the cube of side 3. -/
def cube (check : Check) (s : Shape) : IO Unit := do
  for (name, c) in cameras s.box do
    let mut bad := #[]
    let mut seen := 0
    for i in [0:21] do
      for j in [0:21] do
        -- off the lines where two sides meet
        let (u, v) := ((i.toFloat - 10) / 10 + 0.0037, (j.toFloat - 10) / 10 + 0.0023)
        let hits : Array Hit := s.hits c u v 0
        match entry 1.5 c u v, (hits[0]? : Option Hit) with
        | none, none => pure ()
        | some (n, p), some { part := .face f, at_, .. } =>
          seen := seen + 1
          if planeTo s n != #[f] || V.norm (V.sub at_ p) > 1e-6 || hits.size != 2 then
            bad := bad.push (u, v)
        | _, _ => bad := bad.push (u, v)
    check s!"cad pick: the cube seen from {name}: the side in front, its point, one behind"
      (bad.isEmpty && seen > 60) s!"{seen} places on the cube, wrong at {bad}"
  -- the right outline of the front view is the side x = 3/2, at u = 1/1.05
  let front := (({} : Camera).standard .front).fit s.box
  let (edge, tol) := (1 / 1.05, 0.02)
  let isFace (n : Vec3) : Option Hit → Bool := fun
    | some { part := .face f, .. } => planeTo s n == #[f]
    | _ => false
  let isEdge : Option Hit → Bool := fun
    | some { part := .edge e, .. } =>
      let fs := s.edgeParts[e]!.faces
      (planeTo s ⟨1, 0, 0⟩ ++ planeTo s ⟨0, -1, 0⟩).all fs.contains && fs.size == 2
    | _ => false
  check "cad pick: an edge within the reach of the pointer, from inside and from outside"
    (isEdge (s.pick? front (edge - 0.9 * tol) 0.1 tol) &&
      isEdge (s.pick? front (edge + 0.9 * tol) 0.1 tol)) ""
  check "cad pick: just past the reach: the face inside, nothing outside"
    (isFace ⟨0, -1, 0⟩ (s.pick? front (edge - 1.1 * tol) 0.1 tol) &&
      (s.pick? front (edge + 1.1 * tol) 0.1 tol).isNone) ""
  -- the twelve edges from an oblique view
  let c := (((({} : Camera).standard .iso).orbit ⟨0, 0, 0⟩ 0.3 0.2).fit s.box)
  let mut wrong := #[]
  let mut hiddenCount := 0
  for e in [0:s.edges.size] do
    let mid := V.smul 0.5 (V.add (Pick.point s.edges[e]! 0) (Pick.point s.edges[e]! 1))
    let (u, v) := c.project mid
    let visible := s.edgeParts[e]!.faces.any fun f => V.dot (s.faceMiddle s.faces[f]!).2 c.dir < 0
    let hits := s.hits c u v 0.01
    if !visible then hiddenCount := hiddenCount + 1
    if visible then
      if (hits[0]?.map (·.part)) != some (.edge e) then wrong := wrong.push e
    else if hits.any (·.part == .edge e) then wrong := wrong.push e
  check "cad pick: nine edges in front found first, three behind never"
    (wrong.isEmpty && hiddenCount == 3 && s.edges.size == 12)
        s!"wrong {wrong}, {hiddenCount} hidden"
  -- the front side without triangles
  match planeTo s ⟨0, -1, 0⟩ with
  | #[f] =>
    let at_ := s.faces[f]!
    let cut (k : Nat) : Bool := at_.firstTri ≤ k && k < at_.firstTri + at_.triCount
    let tris := (Array.range (s.tris.size / 3)).flatMap fun k =>
      if cut k then #[] else s.tris.extract (3 * k) (3 * k + 3)
    let faces := s.faces.mapIdx fun i g =>
      if i == f then { g with triCount := 0 } else
      if g.firstTri > at_.firstTri then { g with firstTri := g.firstTri - at_.triCount } else g
    let s := { s with tris, faces }
    let s := { s with index := .of s }
    let all := s.hits front (edge - 0.5 * tol) 0.1 tol
    check "cad pick: a face without triangles is not found, its edge is"
      (all.all (·.part != .face f) && (s.edgeParts.zipIdx.any fun (p, e) =>
        p.faces.contains f && all.any (·.part == .edge e))) s!"{repr (all.map (·.part))}"
  | fs => check "cad pick: the cube has one front side" false s!"{fs}"

/-- The tree against every item: the same shape with a tree of one leaf. -/
def tree (check : Check) (what : String) (s : Shape) : IO Unit := do
  let n := s.index.order.size
  let mut boxes := FloatArray.empty
  for x in #[s.box.lo, s.box.hi] do boxes := ((boxes.push x.x).push x.y).push x.z
  let flat : Shape := { s with index := {
    boxes, nodes := #[0, n.toUInt32 ||| PickIndex.leafBit],
    order := Array.ofFn (n := n) fun i => i.val.toUInt32 } }
  let mut bad := #[]
  let mut found := 0
  for (name, c) in cameras s.box do
    for i in [0:25] do
      for j in [0:25] do
        let (u, v) := ((i.toFloat - 12) / 12.3, (j.toFloat - 12) / 12.7)
        let parts (s : Shape) := (s.hits c u v 0.01).map fun h => (h.part, h.depth.toBits)
        let (a, b) := (parts s, parts flat)
        found := found + b.size
        if a != b then bad := bad.push (name, u, v)
  check s!"cad pick: the box tree finds what every triangle and segment gives: {what}"
    (bad.isEmpty && found > 1000 && n > 100)
        s!"{n} items, {found} parts, wrong at {bad.extract 0 4}"

/-- A sphere of `2 n²` triangles in one face. -/
def sphere (n : Nat) : Shape := Id.run do
  let mut verts := FloatArray.emptyWithCapacity (6 * (n + 1) * (n + 1))
  for i in [0:n + 1] do
    for j in [0:n + 1] do
      let a := 3.141592653589793 * i.toFloat / n.toFloat
      let b := 2 * 3.141592653589793 * j.toFloat / n.toFloat
      let (x, y, z) := (a.sin * b.cos, a.sin * b.sin, a.cos)
      verts := ((((((verts.push x).push y).push z).push x).push y).push z)
  let mut tris := Array.mkEmpty (6 * n * n)
  for i in [0:n] do
    for j in [0:n] do
      let k := (i * (n + 1) + j).toUInt32
      let l := k + (n + 1).toUInt32
      tris := (((((tris.push k).push l).push (l + 1)).push k).push (l + 1)).push (k + 1)
  return { box := ⟨⟨-1, -1, -1⟩, ⟨1, 1, 1⟩⟩, verts, tris, faces := #[{ triCount := 2 * n * n }] }

/-- How long the tree and a place take on two million triangles. -/
def timing (check : Check) : IO Unit := do
  let s := sphere 1000
  let (index, build) ← Support.timeOfPure fun _ => PickIndex.of s
  let items := index.order.size
  let s := { s with index }
  let c := (({} : Camera).standard .iso).fit s.box
  let mut found := 0
  let mut times : Array Support.Span := #[]
  for i in [0:1000] do
    let u := (i.toFloat - 500) / 1200
    let (hits, time) ← Support.timeOfPure fun _ => s.hits c u (0.3 * u) 0.01
    found := found + hits.size
    times := times.push time
  let mean := Support.Span.sum times / times.size
  Support.say note!"cad pick timing: {items} triangles, tree {build.msText} ms, a place \
    {mean.usText} µs on average, {(Support.Span.largest times).usText} µs at most, {found} found"
  check "cad pick: a thousand places on two million triangles are found"
    (items == 2000000 && found == 1000) ""
  Support.loadBoundTime check "cad pick: a place on two million triangles is found within a frame"
    mean (.ofMs 8)

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  let shapes := do
    let cube ← shapeOfSolid LeanTests.Support.CadParts.cube
    let plate ← shapeOfSolid LeanTests.Support.CadParts.plate
    let sponge ← shapeOfSolid (LeanTests.Support.CadParts.sponge 1)
    return (cube, plate, sponge)
  match shapes with
  | .error e => check "cad pick: the kernel has the boundary of the samples" false e
  | .ok (c, plate, sponge) =>
    cube check c
    tree check "a plate with two holes" plate
    tree check "a sponge" sponge
  match sceneShape LeanTests.Support.CadParts.plate with
  | .error e => check "cad pick: the kernel has the boundary of the plate" false e
  | .ok s =>
    let own := withParts s
    let facesOf (s : Shape) := s.edgeParts.map fun e => e.faces.qsort (· < ·)
    check "cad pick: the scene names the kinds of the faces and the faces of the edges as the \
      triangles have them"
      (s.faces.map (·.surface) == own.faces.map (·.surface) && facesOf s == facesOf own)
      s!"{s.faces.map (·.surface)} {facesOf s}, not {facesOf own}"
  if (← IO.getEnv "IDEIL_CAD_PICK_TIMING") == some "1" then timing check

end LeanTests.CadPick
