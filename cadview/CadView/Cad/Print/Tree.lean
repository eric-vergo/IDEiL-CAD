/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Print.Closed

/-!
# Crossing triangles, and how thick the material is

`Tree` holds the boxes of the triangles of a shell, so that the triangles near a box or along a ray
are found without a look at all of them. Two questions are answered with it:

* **Do two triangles cross?** (`Tree.crossing?`) Where a wall is thinner than the allowed deviation,
  or a curved face comes close to another, the triangles of the two can pass through each other
  although the solid does not. The answer rests on the sign of a determinant (`orient`), which is
  computed in floating point and, where that does not decide it, in whole numbers. Triangles that
  only touch do not cross. For printing, `Tree.conflict?` also checks for self-contact.
  At a cavity, a single point of contact is allowed.
* **How thin is the thinnest wall?** (`Tree.thinnest`) From places all over the surface a ray goes
  straight into the material to the next face. That is an estimate: a thinner place between the
  places looked at is not seen.

## Main definitions

* `CadView.Cad.Print.Tree`: the boxes.
* `CadView.Cad.Print.Tree.crossing?`: a place where two triangles cross.
* `CadView.Cad.Print.Tree.thinnest`: the thinnest wall measured.

## Tags

CAD, 3D printing, self-intersection, wall thickness, bounding volumes
-/

namespace CadView.Cad.Print

open LeanKernel

/-! ### On which side of a plane -/

/-- The whole number `x * 2 ^ 1074` of a finite `x`. -/
def whole (x : Float) : Int :=
  let b := x.toBits.toNat
  let e := b / 2 ^ 52 % 2 ^ 11
  let m := b % 2 ^ 52 + (if e == 0 then 0 else 2 ^ 52)
  let n : Int := (m <<< (max e 1 - 1) : Nat)
  if b / 2 ^ 63 == 1 then -n else n

/-- The determinant in whole units, retaining the magnitude for plane cuts. -/
private def determinant (a b c d : F3) : Int :=
  let v (p : F3) : Int × Int × Int :=
    (whole p.x - whole d.x, whole p.y - whole d.y, whole p.z - whole d.z)
  let ((ax, ay, az), (bx, by_, bz), (cx, cy, cz)) := (v a, v b, v c)
  ax * (by_ * cz - bz * cy) + ay * (bz * cx - bx * cz) + az * (bx * cy - by_ * cx)

/-- The sign of the determinant of `a - d`, `b - d` and `c - d` in whole numbers. -/
def orientExact (a b c d : F3) : Int := (determinant a b c d).sign

/-- On which side of the plane of `a`, `b` and `c` the point `d` is: above 0 behind the triangle
(from where its corners run clockwise), below 0 before it, 0 in the plane. The sign is right for all
finite numbers. In floating point an error of the determinant is at most `8` units in the last
place, `2 ^ -53` each, of the sum of the sizes of its terms (a little more than the known bound for
this order of the operations); a determinant within that is worked out in whole numbers. -/
def orient (a b c d : F3) : Int :=
  let (ax, ay, az) := (a.x - d.x, a.y - d.y, a.z - d.z)
  let (bx, by_, bz) := (b.x - d.x, b.y - d.y, b.z - d.z)
  let (cx, cy, cz) := (c.x - d.x, c.y - d.y, c.z - d.z)
  let (p, q) := (by_ * cz, bz * cy)
  let (r, s) := (bz * cx, bx * cz)
  let (t, u) := (bx * cy, by_ * cx)
  let det := ax * (p - q) + ay * (r - s) + az * (t - u)
  let size := ax.abs * (p.abs + q.abs) + ay.abs * (r.abs + s.abs) + az.abs * (t.abs + u.abs)
  let slack := 8.9e-16 * size
  if det > slack then 1 else if det < -slack then -1
  -- Differences of equal numbers are 0 without an error: points of a plane square to an axis.
  else if (ax == 0 && bx == 0 && cx == 0) || (ay == 0 && by_ == 0 && cy == 0) ||
      (az == 0 && bz == 0 && cz == 0) then 0
  else orientExact a b c d

/-- Whether the segment from `p` to `q` goes through the triangle of `a`, `b` and `c`: its ends are
strictly on different sides of the plane, and it meets the triangle or its border. -/
def goesThrough (p q a b c : F3) : Bool :=
  if orient a b c p * orient a b c q != -1 then false else
  let (x, y, z) := (orient p q a b, orient p q b c, orient p q c a)
  (x ≥ 0 && y ≥ 0 && z ≥ 0) || (x ≤ 0 && y ≤ 0 && z ≤ 0)

/-- Whether the triangles `s` and `t` pass through each other: a side of one goes through the
other. -/
def trianglesCross (s t : F3 × F3 × F3) : Bool :=
  let (a, b, c) := s
  let (d, e, f) := t
  let apart (x y z : Int) : Bool := (x ≥ 0 && y ≥ 0 && z ≥ 0) || (x ≤ 0 && y ≤ 0 && z ≤ 0)
  if apart (orient d e f a) (orient d e f b) (orient d e f c) then false else
  if apart (orient a b c d) (orient a b c e) (orient a b c f) then false else
  goesThrough a b d e f || goesThrough b c d e f || goesThrough c a d e f ||
    goesThrough d e a b c || goesThrough e f a b c || goesThrough f d a b c

/-! ### The boxes -/

/-- The triangles of a shell in an order in which neighbors in space stand near each other, with the
boxes of groups of them: node 1 holds all, and the nodes `2 n` and `2 n + 1` are the halves of node
`n`. The last `leaves` nodes hold `Tree.width` triangles each. -/
structure Tree where
  /-- The shell. -/
  shell : Shell
  /-- The triangles by their places in the shell, in the order of the tree. -/
  order : Array Nat
  /-- The number of the nodes that hold triangles: a power of 2. -/
  leaves : Nat
  /-- The boxes, six numbers for each node: the smallest and the largest coordinates. -/
  boxes : FloatArray
  deriving Inhabited

/-- The number of triangles of a last node. -/
def Tree.width : Nat := 4

/-- The lowest 10 bits of `n` with two bits 0 after each. -/
private def spread (n : Nat) : Nat := Id.run do
  let mut out := 0
  for i in [0:10] do
    out := out ||| (((n >>> i) &&& 1) <<< (3 * i))
  return out

/-- An empty box. -/
private def noBox : F3 × F3 :=
  let far := 1 / (0 : Float)
  (⟨far, far, far⟩, ⟨-far, -far, -far⟩)

/-- The smallest box around `b` and the point `p`. -/
@[inline] private def around (b : F3 × F3) (p : F3) : F3 × F3 :=
  (⟨min b.1.x p.x, min b.1.y p.y, min b.1.z p.z⟩, ⟨max b.2.x p.x, max b.2.y p.y, max b.2.z p.z⟩)

/-- The box of the triangle with the corners `t`. -/
@[inline] private def boxOf (t : F3 × F3 × F3) : F3 × F3 :=
  around (around (t.1, t.1) t.2.1) t.2.2

/-- The tree of the shell `s`. -/
def Tree.of (s : Shell) : Tree := Id.run do
  let all := s.points.foldl around noBox
  let size := max (all.2.x - all.1.x) (max (all.2.y - all.1.y) (all.2.z - all.1.z))
  let cell (x lo : Float) : Nat :=
    if size > 0 then (min 1023 ((x - lo) / size * 1023)).toUInt64.toNat else 0
  -- The order along a curve that fills space, by the middles of the boxes. Each key has the place
  -- of its triangle in its low bits.
  let keys := Array.ofFn (n := s.tris.size) fun i =>
    let b := boxOf (s.corners s.tris[i])
    let m := middle b.1 b.2
    let key := spread (cell m.x all.1.x) ||| (spread (cell m.y all.1.y) <<< 1) |||
      (spread (cell m.z all.1.z) <<< 2)
    (key <<< 32) ||| i.val
  let order := (keys.qsort (· < ·)).map (· % 2 ^ 32)
  let mut leaves := 1
  while leaves * width < order.size do leaves := 2 * leaves
  let mut boxes := FloatArray.emptyWithCapacity (12 * leaves)
  for _ in [0:12 * leaves] do boxes := boxes.push 0
  let write (boxes : FloatArray) (n : Nat) (b : F3 × F3) : FloatArray :=
    (((((boxes.set! (6 * n) b.1.x).set! (6 * n + 1) b.1.y).set! (6 * n + 2) b.1.z).set!
      (6 * n + 3) b.2.x).set! (6 * n + 4) b.2.y).set! (6 * n + 5) b.2.z
  for l in [0:leaves] do
    let mut b := noBox
    for i in [width * l:min order.size (width * (l + 1))] do
      let (p, q, r) := s.corners s.tris[order[i]!]!
      b := around (around (around b p) q) r
    boxes := write boxes (leaves + l) b
  for k in [1:leaves] do
    let n := leaves - k
    let at_ (i : Nat) := boxes.get! i
    let (l, r) := (12 * n, 12 * n + 6)
    boxes := write boxes n
      (⟨min (at_ l) (at_ r), min (at_ (l + 1)) (at_ (r + 1)), min (at_ (l + 2)) (at_ (r + 2))⟩,
       ⟨max (at_ (l + 3)) (at_ (r + 3)), max (at_ (l + 4)) (at_ (r + 4)),
        max (at_ (l + 5)) (at_ (r + 5))⟩)
  return { shell := s, order, leaves, boxes }

/-- `f` of each triangle, by its place in the shell, whose last node lies in the nodes that `meets`
does not turn down. `f` gives the new state. -/
@[specialize] def Tree.fold {σ : Type} (t : Tree) (meets : σ → Nat → Bool) (f : σ → Nat → σ)
    (init : σ) : σ := Id.run do
  let mut state := init
  let mut stack : Array Nat := #[1]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if !meets state n then continue
    if n < t.leaves then stack := (stack.push (2 * n + 1)).push (2 * n)
    else
      let l := n - t.leaves
      for i in [width * l:min t.order.size (width * (l + 1))] do
        state := f state t.order[i]!
  return state

/-- Whether the box of the node `n` meets the box `b`. -/
@[inline] private def Tree.meetsBox (t : Tree) (b : F3 × F3) (n : Nat) : Bool :=
  let at_ (i : Nat) := t.boxes.get! (6 * n + i)
  at_ 0 ≤ b.2.x && b.1.x ≤ at_ 3 && at_ 1 ≤ b.2.y && b.1.y ≤ at_ 4 && at_ 2 ≤ b.2.z &&
    b.1.z ≤ at_ 5

/-- Orientation of a projected triangle as seen from the positive x axis. -/
private def projected (a b c : F3) : Int :=
  orient ⟨a.y, a.z, 0⟩ ⟨b.y, b.z, 0⟩ ⟨c.y, c.z, 0⟩ ⟨c.y, c.z, -1⟩

/-- The projected side of an edge at a ray through a shared edge or vertex. Break ties as if
the ray moved by ε along y and ε² along z. This counts a diagonal once without moving a thin
wall by any fixed distance. -/
private def edgeSide (a b p : F3) : Int :=
  let side := projected a b p
  if side != 0 then side
  else if a.z != b.z then (if a.z > b.z then 1 else -1)
  else if b.y > a.y then 1 else -1

/-- Signed crossings of the positive x ray from a vertex of component `root`, omitting that
component. On disjoint closed surfaces a point is in material when the sum is one. The signs
also account for other cavities and for islands inside cavities. -/
def Tree.crossings (t : Tree) (roots : Array Nat) (root : Nat) (p : F3) : Int :=
  let ray := (p, { p with x := largest })
  t.fold (init := (0 : Int)) (fun _ n => t.meetsBox ray n) fun n i =>
    if roots[i]! == root then n else
    let (a, b, c) := t.shell.corners t.shell.tris[i]!
    let sign := projected a b c
    if sign != 0 && orient a b c p == sign && edgeSide a b p == sign &&
        edgeSide b c p == sign && edgeSide c a p == sign then n + sign else n

/-- Project onto a coordinate plane where the triangle has area. -/
private def projection (a b c : F3) : F3 → F3 :=
  let turn (r : F3) : F3 := ⟨r.y, r.z, r.x⟩
  if projected a b c != 0 then id else
    if projected (turn a) (turn b) (turn c) != 0 then turn else turn ∘ turn

/-- Whether a vertex lies on the triangle, including its boundary. -/
private def onTriangle (a b c p : F3) : Bool :=
  if orient a b c p != 0 then false else
  let proj := projection a b c
  let (a, b, c, p) := (proj a, proj b, proj c, proj p)
  let sign := projected a b c
  projected a b p != -sign && projected b c p != -sign && projected c a p != -sign

/-- A vertex on the other triangle, when one identifies the place of contact. -/
private def commonVertex? (s t : F3 × F3 × F3) : Option F3 :=
  let (a, b, c) := s
  let (d, e, f) := t
  (#[a, b, c].find? (onTriangle d e f)).or (#[d, e, f].find? (onTriangle a b c))

/-- Whether another component meets this vertex, even in the middle of a face or edge. -/
def Tree.contact (t : Tree) (roots : Array Nat) (root : Nat) (p : F3) : Bool :=
  t.fold (init := false) (fun hit n => !hit && t.meetsBox (p, p) n) fun hit i =>
    if hit || roots[i]! == root then hit else
    let (a, b, c) := t.shell.corners t.shell.tris[i]!
    onTriangle a b c p

/-- Try the representative triangle first. Search the other triangles of this component
only when all three corners touch other surfaces. -/
def Tree.origin? (t : Tree) (roots : Array Nat) (root : Nat) : Option F3 :=
  let free (i : Nat) :=
    let (a, b, c) := t.shell.corners t.shell.tris[i]!
    #[a, b, c].find? fun p => !t.contact roots root p
  match free root with
  | some p => some p
  | none => t.order.findSome? fun i => if roots[i]! == root then free i else none

/-- The first inward surface without a free vertex or without exactly one signed crossing. -/
private def Tree.cavityError? (t : Tree) (roots : Array Nat) (root : Nat) : Option String :=
  match t.origin? roots root with
  | none =>
    let p := t.shell.points[t.shell.tris[root]!.1]!
    some s!"every vertex of an inward surface near {placeText p} touches another surface"
  | some p =>
    if t.crossings roots root p = 1 then none
    else some s!"an inward surface at {placeText p} is outside the material"

/-- Coplanar triangles share a segment or an area unless an edge separates them.
On a separating line only a positive length shared by collinear edges counts. -/
private def coplanarOverlap (a b c d e f : F3) : Bool :=
  let proj := projection a b c
  let separates (a b c d e f : F3) : Bool :=
    let side (p : F3) := projected a b p
    let sign := side c
    if side d == sign || side e == sign || side f == sign then false else
    let axis (p : F3) := if a.y != b.y then p.y else p.z
    let overlap (p q : F3) :=
      side p == 0 && side q == 0 &&
      max (min (axis a) (axis b)) (min (axis p) (axis q)) <
        min (max (axis a) (axis b)) (max (axis p) (axis q))
    !(overlap d e || overlap e f || overlap f d)
  let apart (a b c d e f : F3) :=
    separates a b c d e f || separates b c a d e f || separates c a b d e f
  let (a, b, c) := (proj a, proj b, proj c)
  let (d, e, f) := (proj d, proj e, proj f)
  !(apart a b c d e f || apart d e f a b c)

/-- Cut the triangle by the plane of the other. The corner on its own side of the plane
has two incident edges that meet the plane. Interpolate their endpoints in whole units
of the chosen coordinate, weighted by the opposite endpoint's distance to the plane. -/
private def slice (a b c d e f : F3) : (F3 → Float) → Rat × Rat :=
  let (x, y, z) := (determinant d e f a, determinant d e f b, determinant d e f c)
  let alone (x y z : Int) := x != 0 && x.sign != y.sign && x.sign != z.sign
  let (p, q, r, u, v, w) :=
    if alone x y z then (a, b, c, x.natAbs, y.natAbs, z.natAbs)
    else if alone y z x then (b, c, a, y.natAbs, z.natAbs, x.natAbs)
    else (c, a, b, z.natAbs, x.natAbs, y.natAbs)
  fun axis =>
    let cut (s : F3) (k : Nat) := mkRat (whole (axis p) * k + whole (axis s) * u) (u + k)
    let (i, j) := (cut q v, cut r w)
    (min i j, max i j)

/-- Whether two closed rational intervals overlap over positive length. -/
@[inline] def intervalOverlap (p q : Rat × Rat) : Bool :=
  max p.1 q.1 < min p.2 q.2

/-- Two distinct ordered points witness exactly the overlaps counted by the test. -/
theorem intervalOverlap_iff (p q : Rat × Rat) :
    intervalOverlap p q = true ↔
      ∃ a b : Rat, a < b ∧ p.1 ≤ a ∧ b ≤ p.2 ∧ q.1 ≤ a ∧ b ≤ q.2 := by
  simp only [intervalOverlap, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨max p.1 q.1, min p.2 q.2, h, ?_⟩
    grind
  · intro h
    obtain ⟨a, b, hab, pa, bp, qa, bq⟩ := h
    grind

/-- A point of contact is harmless. In different planes the two cuts lie on the same line.
They share more than a point exactly when their intervals overlap strictly on some axis. -/
private def shareSegment (s t : F3 × F3 × F3) : Bool :=
  let (a, b, c) := s
  let (d, e, f) := t
  let (x, y, z) := (orient d e f a, orient d e f b, orient d e f c)
  if x == 0 && y == 0 && z == 0 then coplanarOverlap a b c d e f else
  -- A sum of magnitude two or three leaves at most a single vertex in the other plane.
  if (x + y + z).natAbs ≥ 2 then false else
  if (orient a b c d + orient a b c e + orient a b c f).natAbs ≥ 2 then false else
  let left := slice a b c d e f
  let right := slice d e f a b c
  let overlap (axis : F3 → Float) := intervalOverlap (left axis) (right axis)
  overlap (·.x) || overlap (·.y) || overlap (·.z)

/-- A segment meets a triangle, including contact with a side or a corner. In the coplanar
case project onto a plane where the triangle has area and check for a separating line along
any of the four sides. The signs of the endpoints against the triangle are `u` and `v`. -/
private def meetsTriangle (p q a b c : F3) (u v : Int) : Bool :=
  if u * v > 0 then false else
  if u != 0 || v != 0 then
    let (x, y, z) := (orient p q a b, orient p q b c, orient p q c a)
    (x ≥ 0 && y ≥ 0 && z ≥ 0) || (x ≤ 0 && y ≤ 0 && z ≤ 0)
  else
    let project := projection a b c
    let side (x y z : F3) := projected (project x) (project y) (project z)
    let sign := side a b c
    let apart (x y : F3) := side x y p == -sign && side x y q == -sign
    let z := side p q a
    !(apart a b || apart b c || apart c a || (z != 0 && side p q b == z && side p q c == z))

/-- Whether two triangles have even one point in common. -/
private def meet (s t : F3 × F3 × F3) : Bool :=
  let (a, b, c) := s
  let (d, e, f) := t
  let (x, y, z) := (orient d e f a, orient d e f b, orient d e f c)
  if (x + y + z).natAbs == 3 then false else
  let (u, v, w) := (orient a b c d, orient a b c e, orient a b c f)
  if (u + v + w).natAbs == 3 then false else
  meetsTriangle a b d e f x y || meetsTriangle b c d e f y z || meetsTriangle c a d e f z x ||
    meetsTriangle d e a b c u v || meetsTriangle e f a b c v w || meetsTriangle f d a b c w u

/-- Two coplanar triangles meeting along a side traverse it in opposite directions.
They fold onto each other exactly when their projected orientations differ. Use
one projection for both so thin triangles do not depend on a rounded normal. -/
private def folded (s t : F3 × F3 × F3) : Bool :=
  let (a, b, c) := s
  let (d, e, f) := t
  let proj := projection a b c
  projected (proj a) (proj b) (proj c) * projected (proj d) (proj e) (proj f) == -1

/-- A place where triangles cross and the indices of the two triangles.
For triangles without a common side, pass the indices and whether a vertex
is shared to the check of their intersection. -/
private def Tree.meeting? (t : Tree)
    (conflictAway : Nat → Nat → Bool → F3 × F3 × F3 → F3 × F3 × F3 → Bool) :
    Option (F3 × Nat × Nat) := Id.run do
  let s := t.shell
  for i in [0:s.tris.size] do
    let own := s.tris[i]!
    let me := s.corners own
    let box := boxOf me
    let conflict (j : Nat) : Bool :=
      let other := s.tris[j]!
      let it := s.corners other
      let b := boxOf it
      if !(box.1.x ≤ b.2.x && b.1.x ≤ box.2.x && box.1.y ≤ b.2.y && b.1.y ≤ box.2.y &&
          box.1.z ≤ b.2.z && b.1.z ≤ box.2.z) then false else
      let has (k : Nat) : Bool := other.1 == k || other.2.1 == k || other.2.2 == k
      let shared := [own.1, own.2.1, own.2.2].filter has
      if shared.length == 3 then true
      else if shared.length == 2 then
        -- Two triangles on one side can only meet elsewhere when one is folded onto the other.
        [other.1, other.2.1, other.2.2].any fun q => !shared.contains q &&
          orient me.1 me.2.1 me.2.2 s.points[q]! == 0 &&
          folded me it
      else conflictAway i j (!shared.isEmpty) me it
    let found := t.fold (init := (none : Option Nat))
      (fun found n => found.isNone && t.meetsBox box n) fun found j =>
        if found.isSome || j ≤ i || !conflict j then found else some j
    if let some j := found then
      return some (V3.smul (1 / 3) (me.1 + me.2.1 + me.2.2), i, j)
  return none

/-- A place where two triangles of the shell pass through each other, or lie on each other beside a
common side; `none` when there is none. -/
def Tree.crossing? (t : Tree) : Option F3 :=
  (t.meeting? fun _ _ _ => trianglesCross).map Prod.fst

/-- Neighbours across a side are tested for a fold. A fan on the same surface
may share its vertex, and an inward surface may meet another in a point.
Other outward triangles have to stay apart, even at a single point. -/
def Tree.conflict? (t : Tree) (roots inward : Array Nat) : Option (F3 × Nat × Nat) :=
  let inside := Std.HashSet.ofArray inward
  t.meeting? fun i j vertex =>
    let (x, y) := (roots[i]!, roots[j]!)
    if (vertex && x == y) || inside.contains x || inside.contains y then shareSegment else meet

/-- Check closure, and before counting any inward piece as a cavity, check its position
relative to the rest of the shell. Return the tree for the remaining checks. -/
def Shell.inspected (s : Shell) : Except String (Facts × Tree) :=
  match s.components with
  | .error why => .error why
  | .ok (facts, roots, inward) =>
    let tree := Tree.of s
    match tree.conflict? roots inward with
    | some (p, i, j) =>
      let a := s.corners s.tris[i]!
      let b := s.corners s.tris[j]!
      .error <| if roots[i]! != roots[j]! &&
          (inward.contains roots[i]! || inward.contains roots[j]!) then
        s!"an inward surface crosses or touches another along a line or area near {placeText p}"
      else if !shareSegment a b then
        match commonVertex? a b with
        | some q => s!"the body touches itself in a point at {placeText q}"
        | none =>
          -- A crossing can start with a single point on this pair of triangles.
          s!"two faces come so close near {placeText p} that they touch at a point, \
            pass through each other or share a line or area"
      else
        s!"two faces come so close at {placeText p} that their triangles pass through each \
          other or share a line or area"
    | none =>
      match inward.findSome? (tree.cavityError? roots) with
      | some why => .error why
      | none => .ok (facts, tree)

/-- Every accepted inward component has a ray from a vertex away from other components
with signed count one. This states the checks on the mesh, without identifying the count
with geometric containment. -/
theorem Shell.inspected_cavity {s : Shell} {facts : Facts} {tree : Tree}
    {roots inward : Array Nat} (components : s.components = .ok (facts, roots, inward))
    (ok : s.inspected = .ok (facts, tree)) {root : Nat} (mem : root ∈ inward) :
    ∃ p, tree.origin? roots root = some p ∧ tree.contact roots root p = false ∧
      tree.crossings roots root p = 1 := by
  have h : inward.findSome? (tree.cavityError? roots) = none := by
    simp only [Shell.inspected, components] at ok
    split at ok
    · contradiction
    · split at ok
      · contradiction
      · cases ok
        assumption
  have hp := Array.findSome?_eq_none_iff.mp h root mem
  unfold Tree.cavityError? at hp
  split at hp
  · contradiction
  · rename_i p origin
    refine ⟨p, origin, ?_, by simpa using hp⟩
    unfold Tree.origin? at origin
    simp only at origin
    split at origin
    · rename_i q hq
      cases origin
      simpa using Array.find?_some hq
    · obtain ⟨i, _, hi⟩ := Array.exists_of_findSome?_eq_some origin
      split at hi
      · simpa using Array.find?_some hi
      · contradiction

/-- The volume, area, pieces and enclosed cavities of a closed shell. -/
def Shell.facts (s : Shell) : Except String Facts := return (← s.inspected).1

/-! ### How thick the material is -/

/-- How far from `p` along `d` the triangle of `a`, `b` and `c` lies, when the line meets it. -/
private def along (p d a b c : F3) : Option Float :=
  let n := doubled a b c
  let slope := V3.dot n d
  if slope == 0 then none else
  let way := V3.dot n (a - p) / slope
  let q := p + V3.smul way d
  let within (u v : F3) : Bool := V3.dot (V3.cross (v - u) (q - u)) n ≥ 0
  if within a b && within b c && within c a then some way else none

/-- Whether the ray from `p` along `d` meets the box of the node `n` before the distance `far`. -/
@[inline] private def Tree.meetsRay (t : Tree) (p d : F3) (far : Float) (n : Nat) : Bool :=
  let at_ (i : Nat) := t.boxes.get! (6 * n + i)
  let clip (r : Float × Float) (x v lo hi : Float) : Float × Float :=
    if v == 0 then (if lo ≤ x && x ≤ hi then r else (1, 0)) else
    let (a, b) := ((lo - x) / v, (hi - x) / v)
    (max r.1 (min a b), min r.2 (max a b))
  let r := clip (clip (clip (0, far) p.x d.x (at_ 0) (at_ 3)) p.y d.y (at_ 1) (at_ 4)) p.z d.z
    (at_ 2) (at_ 5)
  r.1 ≤ r.2

/-- The thinnest wall that was measured. -/
structure Wall where
  /-- Its thickness. -/
  thickness : Float
  /-- The place on the surface from which it was measured. -/
  place : F3
  deriving Inhabited

/-- The largest angle between the front of a wall and its back, as a cosine: 45°. Two faces that
meet at a larger angle make an edge and no wall. -/
def wallCosine : Float := 0.70710678

/-- The thinnest of the walls measured from about `count` places, spread evenly over the area of the
triangles, and how many of the places had a wall. From each place a ray goes against the normal to
the next triangle; the way is a wall when that triangle faces away from the place within 45°
(`wallCosine`). -/
def Tree.thinnest (t : Tree) (area : Float) (count : Nat := 20000) : Option Wall × Nat := Id.run do
  let s := t.shell
  let step := area / count.toFloat
  let mut best : Option Wall := none
  let mut walls := 0
  let mut sum := 0.0
  let mut taken := 0
  for i in [0:s.tris.size] do
    let (a, b, c) := s.corners s.tris[i]!
    let n := doubled a b c
    let l := F3.len n
    sum := sum + l / 2
    let d := V3.smul (-1 / l) n
    -- The places of this triangle: a sequence that fills it evenly.
    let mut k := 0
    while taken.toFloat * step < sum && taken < 2 * count do
      let part (x : Float) : Float := x - x.floor
      let u := part (0.5 + k.toFloat * 0.7548776662466927)
      let v := part (0.5 + k.toFloat * 0.5698402909980532)
      let (u, v) := if k == 0 then (1 / 3, 1 / 3) else if u + v > 1 then (1 - u, 1 - v) else (u, v)
      k := k + 1
      taken := taken + 1
      let p := a + V3.smul u (b - a) + V3.smul v (c - a)
      let (way, facing) := t.fold (init := (1 / (0 : Float), 0.0))
        (fun (far, _) n => t.meetsRay p d far n) fun (far, facing) j =>
          if j == i then (far, facing) else
          let (x, y, z) := s.corners s.tris[j]!
          match along p d x y z with
          | some w => if w > 0 && w < far then
              let m := doubled x y z
              (w, V3.dot m d / F3.len m) else (far, facing)
          | none => (far, facing)
      if facing ≥ wallCosine then
        walls := walls + 1
        if best.all (way < ·.thickness) then best := some { thickness := way, place := p }
  return (best, walls)

end CadView.Cad.Print
