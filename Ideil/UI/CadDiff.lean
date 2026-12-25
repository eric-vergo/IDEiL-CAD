/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadColor
import Ideil.UI.CadPick
import Std.Data.HashMap

/-!
# What differs between two scenes of a part

The preview of an operation shows a new scene beside what the part was. `Diff.of` finds the faces of
the new scene that the old one does not have, and says of each whether material was added there or
cut away. The scenes are compared by the places of their triangles: names of faces and their order
can change with any edit.

* A face is the same when points of it lie on the old surface. The two scenes can differ by the
  deviations that they state where a surface is curved; between flat faces nearly nothing is
  allowed.
* A face that is new bounds added material when it lies outside the old solid, and a cut when it
  lies inside.
* An edge of the old solid that the new one has no more is drawn along with the new scene: in the
  colour of a cut where the old solid stood out of the new one, and in that of an addition where the
  new solid goes on past it.

The comparison is a help for the eye, made in floating point. Nothing that is written or proved
rests on it.

## Main definitions

* `Ideil.UI.Cad.Shape.touches`, `Ideil.UI.Cad.Shape.holds`: a point against the surface of a scene.
* `Ideil.UI.Cad.Shape.outline`: the lines that show a face through the part.
* `Ideil.UI.Cad.Diff.of`: the scene to draw, with its marks.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

namespace Pick

/-- The square of the distance of `p` from the triangle `a b c`. -/
def awaySq (p a b c : Vec3) : Float :=
  let sq (v : Vec3) : Float := V.dot v v
  let (ab, ac, ap) := (V.sub b a, V.sub c a, V.sub p a)
  let (d1, d2) := (V.dot ab ap, V.dot ac ap)
  if d1 ≤ 0 && d2 ≤ 0 then sq ap else
  let bp := V.sub p b
  let (d3, d4) := (V.dot ab bp, V.dot ac bp)
  if d3 ≥ 0 && d4 ≤ d3 then sq bp else
  let vc := d1 * d4 - d3 * d2
  if vc ≤ 0 && d1 ≥ 0 && d3 ≤ 0 && d1 != d3 then
    sq (V.sub ap (V.smul (d1 / (d1 - d3)) ab)) else
  let cp := V.sub p c
  let (d5, d6) := (V.dot ab cp, V.dot ac cp)
  if d6 ≥ 0 && d5 ≤ d6 then sq cp else
  let vb := d5 * d2 - d1 * d6
  if vb ≤ 0 && d2 ≥ 0 && d6 ≤ 0 && d2 != d6 then
    sq (V.sub ap (V.smul (d2 / (d2 - d6)) ac)) else
  let va := d3 * d6 - d5 * d4
  let (u, v) := (d4 - d3, d5 - d6)
  if va ≤ 0 && u ≥ 0 && v ≥ 0 && u + v > 0 then
    sq (V.sub bp (V.smul (u / (u + v)) (V.sub c b))) else
  let n := V.cross ab ac
  let k := V.dot n n
  if k > 0 then let h := V.dot n ap; h * h / k
  else min (sq ap) (min (sq bp) (sq cp))

/-- True when a triangle of `s` that `ok` allows comes within `tol` of `p`. -/
def touches (s : Shape) (p : Vec3) (tol : Float) (ok : Nat → Bool := fun _ => true) : Bool :=
  Id.run do
  let x := s.index
  if x.nodes.isEmpty then return false
  let nt := triCount s
  let mut stack : Array Nat := #[0]
  for _ in [0:x.nodes.size] do
    let some i := stack.back? | break
    stack := stack.pop
    let b (k : Nat) : Float := x.boxes.get! (6 * i + k)
    if p.x < b 0 - tol || p.y < b 1 - tol || p.z < b 2 - tol ||
        p.x > b 3 + tol || p.y > b 4 + tol || p.z > b 5 + tol then continue
    let (a, c) := (x.nodes[2 * i]!, x.nodes[2 * i + 1]!)
    if c &&& PickIndex.leafBit != 0 then
      for o in [a.toNat:a.toNat + (c ^^^ PickIndex.leafBit).toNat] do
        let t := x.order[o]!.toNat
        if t < nt && ok t then
          let (a, b, c) := corners s t
          if awaySq p a b c ≤ tol * tol then return true
    else stack := (stack.push a.toNat).push c.toNat
  return false

end Pick

open Pick

/-- The length of the diagonal of the box of `s`. -/
private def Shape.size (s : Shape) : Float := V.norm (V.sub s.box.hi s.box.lo)

/-- How far the mesh of `s` can lie from its curved surfaces: the deviation that it states, or a
part in a thousand of its size when it states none. -/
private def Shape.reach (s : Shape) : Float :=
  if s.deviation > 0 then s.deviation else 1e-3 * s.size

/-- True when `p` is inside the solid of `s`, by the count of the faces that a ray from it meets.
Three rays decide, so that one along an edge is outvoted. -/
def Shape.holds (s : Shape) (p : Vec3) : Bool :=
  let nt := triCount s
  let inside (dir up : Vec3) : Bool :=
    let c : Camera := { target := p, dir := V.unit dir, up := V.unit up, half := 1 }
    let g := Sight.of c 0 0
    let n := (near s.index g 0).foldl (init := 0) fun n t =>
      if t < nt && (meets s g t).any (·.1 > 0) then n + 1 else n
    n % 2 == 1
  let votes := #[inside ⟨0.5377, 0.7411, 0.4019⟩ ⟨0.1, 0.2, 1⟩,
    inside ⟨-0.6131, 0.3217, 0.7216⟩ ⟨1, 0.1, 0.3⟩, inside ⟨0.2843, -0.8387, 0.4645⟩ ⟨0.3, 0.2, 1⟩]
  (votes.filter id).size ≥ 2

/-- The normal of the surface at the corner `i` of the triangle `t` of `s`. -/
private def normal (s : Shape) (t i : Nat) : Vec3 :=
  let k := 6 * s.tris[3 * t + i]!.toNat + 3
  ⟨s.verts.get! k, s.verts.get! (k + 1), s.verts.get! (k + 2)⟩

/-- The most triangles of a face whose outline is made. -/
def Shape.maxOutline : Nat := 20000

/-- The outline of the face `f` of `s` seen along `dir`: its border, and the sides of triangles at
which it turns away from the eye. Each line has two points. Empty for a face with more than
`maxOutline` triangles. -/
def Shape.outline (s : Shape) (f : FacePart) (dir : Vec3) : Array FloatArray := Id.run do
  if f.triCount > maxOutline then return #[]
  -- a side is two places in space: the triangles need not share their vertices
  let key (a b : Vec3) : UInt64 :=
    let one (p : Vec3) : UInt64 := mixHash (hash (p.x + 0).toBits) <|
      mixHash (hash (p.y + 0).toBits) (hash (p.z + 0).toBits)
    let (x, y) := (one a, one b)
    if x < y then mixHash x y else mixHash y x
  let mut sides : Std.HashMap UInt64 (Vec3 × Vec3 × Option Bool) := ∅
  for t in [f.firstTri:f.firstTri + f.triCount] do
    let (a, b, c) := corners s t
    -- (by the normals of the surface: that of a thin triangle is lost in the rounding)
    let n := (Array.range 3).foldl (init := (⟨0, 0, 0⟩ : Vec3)) fun n i => V.add n (normal s t i)
    let away := V.dot n dir > 1e-4 * V.norm n * V.norm dir
    for (p, q) in [(a, b), (b, c), (c, a)] do
      let k := key p q
      match sides[k]? with
      | none => sides := sides.insert k (p, q, some away)
      -- two triangles that face the same way have no line between them
      | some (_, _, some w) => if w == away then sides := sides.erase k else
          sides := sides.insert k (p, q, none)
      | some _ => pure ()
  return (sides.toArray.map fun (_, p, q, _) => #[p.x, p.y, p.z, q.x, q.y, q.z]).map
    fun l => ⟨l⟩

namespace Diff

/-- The most points of one face, or of one edge, that are compared. -/
def samples : Nat := 48

/-- What `new` has and `old` has not. -/
structure Result where
  /-- The scene to draw: `new`, and after its edges those edges of `old` that it has no more. They
  belong to no face. -/
  shape : Shape
  /-- The faces and edges that differ, each with its mark. -/
  marks : Array (Part × Mark) := #[]
  /-- True when no face differs, no edge went, and the bodies are as many as before. -/
  same : Bool := true
  deriving Inhabited

/-- The points at which the face `f` of `s` is compared: the middles of its triangles, spread over
the face. -/
private def pointsOf (s : Shape) (f : FacePart) : Array Vec3 := Id.run do
  let step := max 1 ((f.triCount + samples - 1) / samples)
  let mut out := #[]
  for i in [0:(f.triCount + step - 1) / step] do
    let (a, b, c) := corners s (f.firstTri + i * step)
    out := out.push (V.smul (1 / 3) (V.add a (V.add b c)))
    -- a corner too: the middle of a long triangle can lie on the old face while its end does not
    out := out.push (V.add (V.smul 0.98 a) (V.smul 0.01 (V.add b c)))
  return out

/-- The mark of the face `f` of `new`, `none` when `old` has it too. -/
private def faceMark? (old new : Shape) (tight loose : Float) (f : FacePart) : Option Mark :=
  Id.run do
  let flat := f.surface == "plane"
  let ok (t : Nat) : Bool :=
    !flat || ((faceOf? old t).bind (old.faces[·]?)).any (·.surface == "plane")
  let off := (pointsOf new f).filter fun p =>
    !touches old p (if flat then tight else loose) ok
  if off.isEmpty then return none
  -- the points in the middle of those that differ say on which side of the old surface they are
  let picks := #[off[off.size / 2]!, off[0]!, off[off.size - 1]!]
  let cut := (picks.filter old.holds).size ≥ 2
  return some (if cut then .cut else .added)

/-- True when the face `f` of `new` parts two bodies: right outside it is material of another body.
Nothing was added or cut away there. `off` is how far outside is looked. -/
private def divides (new : Shape) (off : Float) (f : FacePart) : Bool :=
  let at_ (t : Nat) : Bool :=
    let (a, b, c) := corners new t
    let n := V.add (normal new t 0) (V.add (normal new t 1) (normal new t 2))
    new.holds (V.add (V.smul (1 / 3) (V.add a (V.add b c))) (V.smul off (V.unit n)))
  let ts := #[f.firstTri, f.firstTri + f.triCount / 2, f.firstTri + (f.triCount - 1)]
  (ts.filter at_).size ≥ 2

/-- The mark of the edge `e` of `old` in a drawing of `new`: `none` when `new` has an edge there or
hides it inside its solid. -/
private def edgeMark? (new : Shape) (lines : Array (Array Vec3)) (tol : Float) (e : FloatArray) :
    Option Mark := Id.run do
  let n := e.size / 3
  if n < 2 then return none
  let m := (point e ((n - 1) / 2), point e ((n - 1) / 2 + 1))
  let mid := V.smul 0.5 (V.add m.1 m.2)
  let start := V.add (V.smul 0.9 (point e 0)) (V.smul 0.1 (point e 1))
  let stop := V.add (V.smul 0.9 (point e (n - 1))) (V.smul 0.1 (point e (n - 2)))
  let on (p : Vec3) : Bool := lines.any fun l => Id.run do
    for i in [1:l.size] do
      if awaySq p l[i - 1]! l[i]! l[i]! ≤ tol * tol then return true
    return false
  let ps := #[mid, start, stop]
  if ps.all on then return none
  let away := ps.filter fun p => !touches new p tol
  if away.any fun p => !new.holds p then return some .cut
  if away.isEmpty then return some .added
  return none

/-- The faces of `new` that `old` has not, each marked as added or cut away, and the edges of `old`
that `new` has not. A face between two bodies of `new` that lies in the material of `old` has no
mark: it parts the solid, and the bodies have their colors. The time is linear in the faces of `new`
(at most `2 * samples` points each) and in the edges of both, for each a walk down a tree; the edges
of `old` are compared with the edges of `new` near them. -/
def of (old new : Shape) : Result := Id.run do
  if !old.hasTriangles || !new.hasTriangles then return { shape := new, same := false }
  let size := max old.size new.size
  let tight := 2e-6 * size
  let loose := 1.5 * (old.reach + new.reach) + tight
  let mut marks : Array (Part × Mark) := #[]
  let mut parted := false
  for h : i in [0:new.faces.size] do
    let f := new.faces[i]
    if f.triCount == 0 then continue
    if let some m := faceMark? old new tight loose f then
      -- (a flat face is where its triangles are, so a small step from it is enough)
      let off := if f.surface == "plane" then 4 * tight else 2 * loose
      if m == .cut && new.bodies.size > 1 && divides new off f then parted := true
      else marks := marks.push (.face i, m)
  -- the edges of `new`, each with its box
  let polyline (e : FloatArray) : Array Vec3 := Array.ofFn (n := e.size / 3) fun i => point e i
  let boxOf (l : Array Vec3) : Box := l.foldl (fun b p => join b ⟨p, p⟩)
    { lo := l.getD 0 ⟨0, 0, 0⟩, hi := l.getD 0 ⟨0, 0, 0⟩ }
  let news := new.edges.map fun e => let l := polyline e; (l, boxOf l)
  let mut shape := new
  let mut first := new.edgeParts.foldl (fun n e => max n (e.firstSeg + e.segCount)) 0
  for h : i in [0:old.edges.size] do
    let e := old.edges[i]
    let b := boxOf (polyline e)
    let by_ := news.filter fun (_, c) =>
      b.lo.x ≤ c.hi.x + loose && c.lo.x ≤ b.hi.x + loose && b.lo.y ≤ c.hi.y + loose &&
        c.lo.y ≤ b.hi.y + loose && b.lo.z ≤ c.hi.z + loose && c.lo.z ≤ b.hi.z + loose
    -- an edge between two flat faces is compared as they are
    let straight := e.size == 6
    let some m := edgeMark? new (by_.map (·.1)) (if straight then tight else loose) e | continue
    marks := marks.push (.edge shape.edges.size, m)
    let segCount := e.size / 3 - 1
    shape := { shape with
      edges := shape.edges.push e, box := join shape.box b
      edgeParts := shape.edgeParts.push { firstSeg := first, segCount, body := new.bodies.size } }
    first := first + segCount
  return { shape, marks, same := marks.isEmpty && !parted && old.bodies.size == new.bodies.size }

end Diff

end Ideil.UI.Cad
