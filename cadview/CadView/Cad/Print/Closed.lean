/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Mesh

/-!
# A closed surface of triangles

What a printer needs is one closed surface: every edge is a side of exactly two triangles, which
run along it in opposite directions. Every triangle has an area. At each point the outward
triangles form one ring. `Shell.ofMesh` takes the triangles of a drawing's mesh
(`CadView.Cad.Mesh.Mesh`), in which neighboring faces share the points of their
common edge by number, and `Shell.components` checks the result. Nothing is repaired: a
face without triangles, a gap, an edge at which more than two triangles meet, or a triangle without
an area is an error that names the place.

STL holds 32-bit coordinates. In 3MF the same coordinates appear as exact decimals.
`Shell.written` supplies those points to the check. Points that become equal are one point.
A triangle two of whose corners become one point is left out. The check then decides
whether the surface still closes.

## Main definitions

* `CadView.Cad.Print.Shell`: points and triangles.
* `CadView.Cad.Print.Shell.ofMesh`: the triangles of a mesh.
* `CadView.Cad.Print.Shell.components`: the check, with the volume, the area and the pieces.

## Tags

CAD, 3D printing, triangles, closed surface
-/

namespace CadView.Cad.Print

open LeanKernel

/-- Points, and triangles of three places in them each, counter-clockwise seen from outside. -/
structure Shell where
  /-- The points. -/
  points : Array F3 := #[]
  /-- The triangles. -/
  tris : Array (Nat × Nat × Nat) := #[]
  deriving Inhabited

/-- `x` as a file of numbers of 32 bits holds it. What is nearer to 0 than a millionth is 0. -/
def rounded (x : Float) : Float :=
  let y := x.toFloat32.toFloat
  if y.abs < 1e-6 then 0 else y

/-- The three words of a point in the file. The check and both point encoders
start from the same three words. -/
@[inline] def writtenPoint (p : F3) : V3 Float32 :=
  ⟨p.x.toFloat32, p.y.toFloat32, p.z.toFloat32⟩

/-- The file coordinates in the arithmetic of the triangle predicates. -/
@[inline] def liftPoint (w : V3 Float32) : F3 := ⟨w.x.toFloat, w.y.toFloat, w.z.toFloat⟩

/-- The triangles with exactly the coordinates used by both file formats. -/
def Shell.written (s : Shell) : Shell :=
  { s with points := s.points.map fun p => liftPoint (writtenPoint p) }

/-- The whole number `x * 2 ^ 1074` of a finite `x`. -/
def whole (x : Float) : Int :=
  let b := x.toBits.toNat
  let e := b / 2 ^ 52 % 2 ^ 11
  let m := b % 2 ^ 52 + (if e == 0 then 0 else 2 ^ 52)
  let n : Int := (m <<< (max e 1 - 1) : Nat)
  if b / 2 ^ 63 == 1 then -n else n

/-- The largest coordinate that is written, in millimetres. -/
def largest : Float := 1e6

/-- `x` with at most three decimals, for a place or a size that a user reads. -/
def shortDecimal (x : Float) (places : Nat := 3) : String :=
  let scale := (10 ^ places : Nat)
  let n := (x.abs * scale.toFloat).round.toUInt64.toNat
  let digits := toString (n % scale)
  let tail := ("".pushn '0' (places - digits.length) ++ digits).dropEndWhile (· == '0')
  let sign := if x < 0 && n != 0 then "-" else ""
  s!"{sign}{n / scale}" ++ if tail.isEmpty then "" else s!".{tail}"

/-- The place `p` in words. -/
def placeText (p : F3) : String :=
  s!"({shortDecimal p.x}, {shortDecimal p.y}, {shortDecimal p.z})"

/-- The middle of the segment from `p` to `q`. -/
def middle (p q : F3) : F3 := V3.smul (1 / 2) (p + q)

/-- The three corners of the triangle `t` of `s`. -/
@[inline] def Shell.corners (s : Shell) (t : Nat × Nat × Nat) : F3 × F3 × F3 :=
  (s.points[t.1]!, s.points[t.2.1]!, s.points[t.2.2]!)

/-- Twice the area of the triangle of `a`, `b` and `c` times its normal, counter-clockwise. -/
@[inline] def doubled (a b c : F3) : F3 := V3.cross (b - a) (c - a)

/-- `points` and `tris` with the points rounded (`rounded`), equal points made one, points of no
triangle left out, and the triangles left out that lost a corner by it. A point too far from the
origin, or that is no number, is an error. -/
def Shell.settled (points : Array F3) (tris : Array (Nat × Nat × Nat)) : Except String Shell := do
  let mut place : Std.HashMap (UInt64 × UInt64 × UInt64) Nat := {}
  let mut own : Array (Option Nat) := Array.replicate points.size none
  let mut out : Array F3 := #[]
  let mut kept := Array.mkEmpty tris.size
  for (a, b, c) in tris do
    for i in [a, b, c] do
      if (own[i]!).isSome then continue
      let p := points[i]!
      if !(max p.x.abs (max p.y.abs p.z.abs) ≤ largest) then
        throw s!"a point lies more than {shortDecimal largest} mm from the origin"
      let q : F3 := ⟨rounded p.x, rounded p.y, rounded p.z⟩
      let key := (q.x.toBits, q.y.toBits, q.z.toBits)
      match place.get? key with
      | some j => own := own.set! i (some j)
      | none =>
        place := place.insert key out.size
        own := own.set! i (some out.size)
        out := out.push q
    let (a, b, c) := ((own[a]!).getD 0, (own[b]!).getD 0, (own[c]!).getD 0)
    if a != b && b != c && c != a then kept := kept.push (a, b, c)
  return { points := out, tris := kept }

/-- The triangles of the mesh `m` as one shell, or why there is none: `m` draws no faces, or a face
of it has no triangles. `faceText k` names the face at the place `k` of `Mesh.faces`. A triangle
whose corners stand for fewer than three points (on a line of its chart that is one point of space)
is none. -/
def Shell.ofMesh (m : Mesh.Mesh) (faceText : Nat → String) : Except String Shell := do
  if let some why := m.refusal then throw s!"no triangles were made: {why}"
  let mut tris := #[]
  for k in [0:m.faces.size] do
    match m.faces[k]!.sheet with
    | .error why =>
      throw s!"{faceText k} has no triangles, so the surface would have a hole: {why}"
    | .ok sheet =>
      for (a, b, c) in sheet.tris do
        let t := (sheet.corners[a]!.point, sheet.corners[b]!.point, sheet.corners[c]!.point)
        if t.1 != t.2.1 && t.2.1 != t.2.2 && t.2.2 != t.1 then tris := tris.push t
  Shell.settled m.points tris

/-- What the check of a shell found. -/
structure Facts where
  /-- The volume that the triangles enclose. -/
  volume : Float
  /-- The area of the triangles. -/
  area : Float
  /-- How many closed surfaces bound material from outside. -/
  pieces : Nat
  /-- How many closed surfaces bound a hollow that is closed all round. -/
  hollows : Nat
  /-- The corner of the box of the points with the smallest coordinates. -/
  low : F3
  /-- The corner of the box of the points with the largest coordinates. -/
  high : F3
  deriving Inhabited

/-- The key of the side from the point `a` to the point `b`. -/
@[inline] private def side (a b : Nat) : UInt64 := (a.toUInt64 <<< 32) ||| b.toUInt64

/-- The representative of `i` in the forest `up`, with the way there halved. -/
private def find (up : Array Nat) (i : Nat) : Array Nat × Nat := Id.run do
  let mut up := up
  let mut i := i
  for _ in [0:up.size] do
    let j := up[i]!
    if j == i then break
    let k := up[j]!
    up := up.set! i k
    i := k
  return (up, i)

/-- Crossing the outgoing edge and advancing one corner of the opposite triangle
defines a permutation of the corners at each point. Its cycles are the rings of
triangles round that point. At most one ring may belong to an outward surface.
The contact and containment checks on hollows are made by `Shell.inspected`. -/
private def Shell.pinch? (s : Shell) (next roots inward : Array Nat) : Option F3 := Id.run do
  let inside := Std.HashSet.ofArray inward
  let mut used := Array.replicate s.points.size false
  let mut next := next
  let stop := next.size
  for i in [:stop] do
    if next[i]! == stop then continue
    let face := i / 3
    if !inside.contains roots[face]! then
      let (a, b, c) := s.tris[face]!
      let v := match i % 3 with
        | 0 => a
        | 1 => b
        | _ => c
      if used[v]! then return some s.points[v]!
      used := used.set! v true
    -- Opposite edges join triangles of the same component, so the whole cycle
    -- has the same orientation. Mark each of its corners once.
    let mut j := i
    for _ in [:stop] do
      let k := next[j]!
      next := next.set! j stop
      if k == i then break
      j := k
  return none

/-- Group triangles across opposite edges. A point with two outward rings
is reported separately so that a closed planar subset with such a contact
can be distinguished from a subset with missing triangles. -/
def Shell.edgeComponents (s : Shell) :
    Except String (Facts × Array Nat × Array Nat × Option F3) := do
  if s.tris.isEmpty then throw "there are no triangles"
  if s.points.size ≥ 2 ^ 31 then throw "there are too many points for one file"
  let mut on : Std.HashMap UInt64 Nat := Std.HashMap.emptyWithCapacity (3 * s.tris.size)
  let mut corner := 0
  for i in [0:s.tris.size] do
    let t := s.tris[i]!
    let (p, q, r) := s.corners t
    let n := doubled p q r
    if n.x == 0 && n.y == 0 && n.z == 0 then
      throw s!"a triangle at {placeText p} has no area"
    for (a, b) in [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] do
      let k := side a b
      if on.contains k then
        throw s!"the body touches itself along an edge at \
          {placeText (middle s.points[a]! s.points[b]!)}, where more than two faces meet. Its \
          inside and outside are not clear there. If the solid does so too, let its parts \
          overlap a little or leave a gap"
      on := on.insert k corner
      corner := corner + 1
  -- The pieces: triangles with a common side are of one.
  let mut up := Array.range s.tris.size
  let mut next := Array.mkEmpty corner
  for i in [0:s.tris.size] do
    let (a, b, c) := s.tris[i]!
    for (a, b) in [(a, b), (b, c), (c, a)] do
      let some opposite := on.get? (side b a)
        | throw s!"the surface has a gap at {placeText (middle s.points[a]! s.points[b]!)}"
      -- Corners of triangle j have numbers 3j, 3j+1 and 3j+2 in cyclic order.
      next := next.push (if opposite % 3 == 2 then opposite - 2 else opposite + 1)
      let j := opposite / 3
      if j < i then
        let (up₁, x) := find up i
        let (up₂, y) := find up₁ j
        up := up₂.set! (max x y) (min x y)
  let o := s.points[0]!
  let mut volumes : Std.HashMap Nat Float := {}
  let mut area := 0.0
  let mut low := o
  let mut high := o
  for i in [0:s.tris.size] do
    let (p, q, r) := s.corners s.tris[i]!
    let n := doubled p q r
    area := area + F3.len n / 2
    let (up', root) := find up i
    up := up'.set! i root
    volumes := volumes.insert root (volumes.getD root 0 + V3.dot (p - o) n / 6)
    for p in [p, q, r] do
      low := ⟨min low.x p.x, min low.y p.y, min low.z p.z⟩
      high := ⟨max high.x p.x, max high.y p.y, max high.z p.z⟩
  let (volume, pieces, hollows) := volumes.fold (init := (0.0, 0, 0)) fun (v, m, h) _ x =>
    if x > 0 then (v + x, m + 1, h) else (v + x, m, h + 1)
  if !(volume > 0) then throw "the triangles enclose no volume"
  let inward := volumes.fold (init := #[]) fun roots root x =>
    if x < 0 then roots.push root else roots
  if inward.size != hollows then throw "a surface encloses no volume"
  let pinch := s.pinch? next up inward
  return ({ volume, area, pieces, hollows, low, high }, up, inward, pinch)

/-- The facts of `s`, when it is a closed surface that a printer can use:

* every triangle has an area;
* each side of a triangle is the side of exactly one other, which runs along it the other way;
* at each point the outward triangles form at most one ring;
* the triangles enclose a volume above 0, with their fronts outward.

Also return the component of each triangle and the representatives of inward surfaces.
Their count is provisional until `Shell.inspected` checks containment. -/
def Shell.components (s : Shell) : Except String (Facts × Array Nat × Array Nat) :=
  match s.edgeComponents with
  | .error why => .error why
  | .ok (_, _, _, some p) => .error s!"the body touches itself in a point at {placeText p}"
  | .ok (facts, roots, inward, none) => .ok (facts, roots, inward)

/-- The closure check accepts precisely the edge components with no outward pinch. -/
theorem Shell.components_iff {s : Shell} {facts : Facts} {roots inward : Array Nat} :
    s.components = .ok (facts, roots, inward) ↔
      s.edgeComponents = .ok (facts, roots, inward, none) := by
  constructor
  · intro ok
    unfold Shell.components at ok
    split at ok
    · contradiction
    · contradiction
    · cases ok
      assumption
  · intro h
    simp only [Shell.components, h]

end CadView.Cad.Print
