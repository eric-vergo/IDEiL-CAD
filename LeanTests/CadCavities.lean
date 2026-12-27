/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import LeanTests.CadPrint

/-! # Point contact and containment in the triangles for printing -/

namespace LeanTests.CadCavities

open LeanTests.Support (Check)
open LeanTests.CadPrint (box both why number entries between?)
open LeanKernel CadView.Cad.Print

/-- A pyramid with one thin triangle in its base. Its vertices are all exactly
representable in a file. Rounding a difference from the far corner can still
reverse the computed normal. The fourth vertex chooses a fold or a legal pair. -/
private def pyramid (fold : Bool) : Except String Shell :=
  let m : Float := 524288
  let u : Float := 1 / 262144
  let g : Float := 1 / 17179869184
  let d : F3 := if fold then ⟨u + 1, u, 0⟩ else ⟨u, u + 1, 0⟩
  Shell.settled #[⟨m, m, 0⟩, ⟨u, u + 3 * g / 8, 0⟩, ⟨u + 3 * g / 8, u + 5 * g / 8, 0⟩,
      d, ⟨0, 0, -1⟩]
    #[(0, 1, 2), (1, 0, 3), (2, 1, 4), (0, 2, 4), (3, 0, 4), (1, 3, 4)]

/-- Compare two triangles alone, after equal points have received the same index. -/
private def pair (a b c : F3) : Except String Shell :=
  Shell.settled #[⟨0, 0, 0⟩, ⟨4, 0, 0⟩, ⟨0, 4, 0⟩, a, b, c]
    #[(0, 1, 2), (3, 4, 5)]

private def controls : List (String × Except String Shell × Bool) :=
  let o : F3 := ⟨0, 0, 0⟩
  let x : F3 := ⟨4, 0, 0⟩
  [("flat neighbours", pair x o ⟨1, -1, 0⟩, false),
   ("a fold at a side", pair x o ⟨1, 1, 0⟩, true),
   ("neighbours at an angle", pair x o ⟨1, 1, 1⟩, false),
   ("one vertex", pair o ⟨-1, -2, 0⟩ ⟨-2, -1, 0⟩, false),
   ("one vertex and area", pair o ⟨1, 2, 0⟩ ⟨2, 1, 0⟩, true),
   ("one vertex and half an edge", pair o ⟨2, 0, 0⟩ ⟨0, -1, 0⟩, true),
   ("a thin neighbour", pyramid false, false), ("a thin fold", pyramid true, true)]

/-- A rectangular bar bent into a C. The last end fits inside the first in projection.
The gap can disappear when written, without any of the ends' vertices coinciding. -/
private def bentBar (gap : Float) : Except String Shell := do
  let sliceAt (a b c d lo hi : Float) : Array F3 :=
    #[⟨a, b, lo⟩, ⟨c, d, lo⟩, ⟨c, d, hi⟩, ⟨a, b, hi⟩]
  let points := sliceAt 0 10 0 5 0 6 ++ sliceAt (-6) 10 (-4) 5 0 6 ++
    sliceAt (-6) 0 (-4) 2 0 6 ++ sliceAt 6 0 4 2 0 6 ++
    sliceAt 6 9 4 6 0 6 ++ sliceAt gap 9 gap 6 1 5
  let mut tris := #[(0, 3, 2), (0, 2, 1), (20, 21, 22), (20, 22, 23)]
  for s in [0:5] do
    for i in [0:4] do
      let a := 4 * s + i
      let b := 4 * s + (i + 1) % 4
      tris := tris.push (a, b, b + 4) |>.push (a, b + 4, a + 4)
  Shell.settled points tris

/-- All the file coordinates read independently. Compare each STL triangle corner
with its checked word and each 3MF vertex with its exact rational value. -/
private def readPoints? (p : Printed) : Option (Array (V3 Rat)) := do
  let bytes (kind : Kind) : Option ByteArray := do
    let items := #[{ name := "", printed := .ok p : Item }]
    let fs ← (make kind "part" items 0.05 true).toOption
    return (← fs[0]?).bytes
  let s := p.shell.written
  let b ← bytes .stl
  guard (b.size == 84 + 50 * s.tris.size && number b 80 4 == s.tris.size)
  for i in [:s.tris.size] do
    let (a, b', c) := s.tris[i]!
    let mut pos := 84 + 50 * i + 12
    for j in [a, b', c] do
      let q := s.points[j]!
      for x in [q.x, q.y, q.z] do
        guard ((number b pos 4).toUInt32 == x.toFloat32.toBits)
        pos := pos + 4
  let parts ← entries (← bytes .threeMf)
  let (_, data) ← parts.find? (·.1 == "3D/3dmodel.model")
  let model ← String.fromUTF8? data
  let rows (tag : String) := ((model.splitOn ("<" ++ tag ++ " ")).drop 1).toArray
  let tris ← (rows "triangle").mapM fun t => do
    let index (key : String) := between? t (key ++ "=\"") "\"" >>= String.toNat?
    return (← index "v1", ← index "v2", ← index "v3")
  guard (tris == s.tris)
  let points ← (rows "vertex").mapM fun t => do
    let coord (key : String) : Option Rat := do
      let value ← between? t (key ++ "=\"") "\""
      guard (value.length ≤ 46 && value != "-0")
      Ideil.UI.Form.number? value
    return (⟨← coord "x", ← coord "y", ← coord "z"⟩ : V3 Rat)
  let asRat (x : Float) := mkRat (whole x) (2 ^ 1074)
  guard (points == s.points.map fun q => ⟨asRat q.x, asRat q.y, asRat q.z⟩)
  return points

/-- In a wedge below y = 1.1 x the top left edge of the hollow is closest
to the slope. Even the tiny remaining gap must be positive in the file. -/
private def written (check : Check) : IO Unit := do
  let block := Solid.block (vec 0 0 0) (vec 1 2 1)
  let cut := block ∩ Solid.halfSpace (vec (-11) 10 0) 0
  let cavity := Solid.block (vec (50000062 / 100000000) (1 / 4) (1 / 4))
    (vec (3 / 4) (55000064 / 100000000) (3 / 4))
  let result ← ofResult (.ok (cut \ cavity)) 0.05
  let gap : Option Rat := do
    let p ← result.toOption
    guard (p.facts.hollows == 1 && p.facts.pieces == 1)
    let points ← readPoints? p
    let slope ← points.find? fun q => q.x == 1 && q.y > 1
    let edge ← points.find? fun q => 1 / 2 < q.x && q.x < 51 / 100 && q.y > 1 / 2
    return slope.y * edge.x - edge.y
  check "print: the hollow stays below the slope in the exact decimals of the 3MF file"
    (gap == some (1 / 70368744177664)) s!"{why result} {gap}"
  -- The Float32 nearest a millionth lies just below it. The next survives, and
  -- the following one has all 43 fractional digits. Include a negative zero.
  let atLimit := (1e-6 : Float).toFloat32.toBits
  let small := (Float32.ofBits (atLimit + 1)).toFloat
  let long := -(Float32.ofBits (atLimit + 2)).toFloat
  let limits := box (-largest, long, -0.0) (largest, small, 1)
  let result := (Shell.settled limits.points limits.tris).bind fun s =>
    checked s (.within 0.05) true (.error "no reference") 0.05
  check "print: both formats preserve limiting coordinates and canonical zero"
    (rounded 1e-6 == 0 && rounded small == small && (decimalText long).length == 46 &&
      (result.toOption.bind readPoints?).any fun ps => ps.size == 8)
    (why result)

/-- Opposite notches join the six remaining octants around two fans at one point. -/
private def notched (gap : Rat) : Solid :=
  let a := Surd.ofRat gap
  let block := Solid.block (vec (-3) (-3) (-3)) (vec 3 3 3)
  let first := Solid.block (vec (-4) (-4) (-4)) (vec 0 0 0)
  let second := Solid.block (vec a a a) (vec 4 4 4)
  (block \ first) \ second

/-- Two hollow tetrahedra with a common tip on the diagonal of the bottom face. -/
private def tip (side : Float) : Shell :=
  { points := #[⟨5, 5, 0⟩, ⟨5 + 2 * side, 5 + side, 2⟩, ⟨5 + 2 * side, 5 - side, 2⟩,
      ⟨5 + 4 * side, 5, 2⟩]
    tris := #[(0, 1, 2), (0, 3, 1), (0, 2, 3), (1, 3, 2)] }

/-- Isolated points of contact are allowed only at a hollow. -/
private def rings (check : Check) : IO Unit := do
  let tips := Solid.block (vec (-3) (-3) (-3)) (vec 0 0 0) ∪
    Solid.block (vec 0 0 0) (vec 3 3 3)
  for (name, solid) in [("separate tips", tips), ("corners", notched 0),
      ("gap lost on rounding", notched (1 / 10000000))] do
    let issue := why (← ofResult (.ok solid) 0.05)
    check s!"print: {name} identifies the contact at the origin"
      (issue.contains "touches itself in a point at (0, 0, 0)") issue
  let mixed := notched 0 ∪ Solid.ball (vec 8 8 8) 1
  let issue := why (← ofResult (.ok mixed) 0.05)
  check "print: a distant sphere cannot repair a pinch between planar faces"
    (issue.contains "touches itself in a point" && !issue.contains "finer") issue
  let gap ← ofResult (.ok (notched (1 / 100))) 0.05
  check "print: separate notches leave a single outward piece"
    (gap.toOption.any fun p => p.facts.pieces == 1 && p.facts.hollows == 0 &&
      (p.facts.volume - 162.269101).abs < 1e-6) (why gap)
  -- Close just the gap in the accepted mesh. Leave the two point numbers
  -- distinct, then settle the same triangles to give both fans one number.
  let contact : Option (String × String) := do
    let s := (← gap.toOption).shell
    let d := rounded 0.01
    let i ← s.points.findIdx? (fun p => p.x == d && p.y == d && p.z == d)
    let t := { s with points := s.points.set! i ⟨0, 0, 0⟩ }
    let u ← (Shell.settled t.points t.tris).toOption
    guard (u.points.size + 1 == t.points.size && u.tris.size == t.tris.size)
    return (why t.facts, why u.facts)
  check "print: a pinch has the same refusal with one or two point numbers"
    (contact.any fun (a, b) => a == b && a.contains "touches itself in a point at (0, 0, 0)")
    s!"{contact}"
  let outer := box (0, 0, 0) (10, 10, 10)
  let first := both outer (box (1, 1, 1) (4, 4, 4) true)
  let second (lo hi : Float × Float × Float) :=
    (first.bind (both · (box lo hi true))).bind (·.facts)
  for (name, result, issue) in
      [("whole edge", second (4, 4, 1) (7, 7, 4), "touches itself along an edge"),
       ("staggered edge", second (4, 4, 2) (7, 7, 6), "inward surface"),
       ("rounded contact", second (4.0000001, 2, 2) (7, 3, 3), "inward surface"),
       ("crossing", second (3.99999, 2, 2) (7, 3, 3), "inward surface")] do
    check s!"print: {name} between hollows is refused" ((why result).contains issue) (why result)
  let triple := ((both outer (tip 1)).bind (both · (tip (-1)))).bind (·.facts)
  for (name, result, volume) in
      [("shared tip", second (4, 4, 4) (7, 7, 7), (946 : Float)),
       ("open gap", second (4.00001, 2, 2) (7, 3, 3), 970.00001),
       ("two tips on a face", triple, 1000 - 8 / 3)] do
    check s!"print: {name} preserves both hollows"
      (result.toOption.any fun f => f.pieces == 1 && f.hollows == 2 &&
        (f.volume - volume).abs < 1e-6) (why result)

/-- Point contacts leave closed cavities. A shared segment or a crossing does not. -/
def run (check : Check) : IO Unit := do
  written check
  rings check
  let block (lo hi : Rat) := Solid.block (vec lo lo lo) (vec hi hi hi)
  let o := block 0 10
  let a := block 1 4
  let b := block 4 7
  let balls := Solid.block (vec 0 0 0) (vec 20 10 10) \
    (Solid.ball (vec 5 5 5) 3 ∪ Solid.ball (vec 11 5 5) 3)
  for (name, solid, count, volume) in
      [("corners", o \ (a ∪ b), 2, some (946 : Float)),
       ("two cuts", (o \ a) \ b, 2, some (946 : Float)),
       ("notch", (o \ a) \ block 4 11, 1, some 757), ("balls", balls, 2, none),
       ("ball against faces", o \ Solid.ball (vec 5 5 5) 5, 1, none)] do
    let result := (← Printable.items solid 0.05).bind fun items => items[0]!.printed
    check s!"print: {name} gives {count} hollows at the requested accuracy"
      (result.toOption.any fun p => p.first.isNone && p.made == 0.05 &&
        p.facts.hollows == count && volume.all fun v => (p.facts.volume - v).abs < 1e-9)
      (why result)
  let outer := box (0, 0, 0) (10, 10, 10)
  -- Every corner of the first triangle touches an outer face. Only the fourth vertex
  -- is available for the ray. Replacing it by another contact leaves no such vertex.
  let tetra (x : Float) : Shell :=
    { points := #[⟨0, 4, 4⟩, ⟨4, 0, 4⟩, ⟨4, 4, 0⟩, ⟨x, 4, 4⟩]
      tris := #[(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)] }
  let result := (both outer (tetra 4)).bind (·.facts)
  check "print: the ray can start on another triangle of the hollow"
    (result.toOption.any fun f => f.hollows == 1) (why result)
  let issue := why ((both outer (tetra 10)).bind (·.facts))
  check "print: without a free vertex no ray is counted" (issue.contains "every vertex") issue
  -- The ray from (6, 6, 6) meets the common vertex of four triangles at (12, 6, 6).
  let cube := box (0, 0, 0) (12, 12, 12)
  let fan := { cube with
    points := cube.points.push ⟨12, 6, 6⟩
    tris := cube.tris.extract 0 10 ++ #[(1, 3, 8), (3, 7, 8), (7, 5, 8), (5, 1, 8)] }
  let ray := (both fan (box (6, 6, 6) (8, 8, 8) true)).bind (·.facts)
  check "print: a ray through a shared vertex counts the outward face once"
    (ray.toOption.any fun f => f.hollows == 1) (why ray)
  let layer := both cube (box (1, 1, 1) (11, 11, 11) true)
  let inner := box (3, 3, 3) (9, 9, 9) true
  let nested := (layer.bind (both · (box (2, 2, 2) (10, 10, 10)))).bind (both · inner)
  let result := nested.bind (·.facts)
  check "print: a hollow in an island counts the outer shell, void and island"
    (result.toOption.any fun f => f.pieces == 2 && f.hollows == 2 &&
      (f.volume - 1024).abs < 1e-9) (why result)
  let issue := why ((layer.bind (both · inner)).bind (·.facts))
  check "print: without the island the inner hollow is in empty space"
    (issue.contains "outside") issue
  let hollow := both outer (box (1, 1, 1) (4, 4, 4) true)
  for (name, other) in
      [("part of an edge", box (4, 4, 2) (7, 7, 3) true),
       ("part of a face", box (4, 2, 2) (7, 3, 3) true),
       ("a crossing", box (3, 3, 3) (7, 7, 7) true)] do
    let result := (hollow.bind (both · other)).bind (·.facts)
    check s!"print: cavities sharing {name} are refused"
      ((why result).contains "inward surface") (why result)
  let corners := both outer (box (10, 10, 10) (12, 12, 12))
  let issue := why (corners.bind (·.facts))
  check "print: distinct outward surfaces cannot meet at a vertex"
    (issue.contains "touches itself in a point" && issue.contains "(10, 10, 10)") issue
  let gap := both outer (box (10, 10, 10.01) (12, 12, 12))
  let result := gap.bind (·.facts)
  check "print: a gap between outward surfaces leaves two pieces"
    (result.toOption.any fun f => f.pieces == 2 && f.hollows == 0) (why result)
  for x in [1, 4] do
    let other := if x == 1 then box (1, 0, 0) (5, 4, 4) else box (4, 1, 1) (6, 3, 3)
    let result := (both (box (0, 0, 0) (4, 4, 4)) other).bind (·.facts)
    check s!"print: two outer surfaces sharing area at {x} are refused"
      ((why result).contains "share") (why result)
  for (name, result, conflict) in controls do
    check s!"print: {name} is classified by the extent of the intersection"
      (result.toOption.any fun s =>
        let tree := Tree.of { s with tris := s.tris.extract 0 2 }
        (tree.conflict? #[0, 0] #[]).isSome == conflict)
      (why result)
  let base := (pyramid false).bind (·.facts)
  check "print: a thin triangle in the base leaves the pyramid closed"
    (base.toOption.any fun f => f.pieces == 1 && f.hollows == 0) (why base)
  let bar := (bentBar 0.01).bind (·.facts)
  check "print: the open ends of a bent bar form part of one piece"
    (bar.toOption.any fun f => f.pieces == 1 && f.hollows == 0) (why bar)
  let closed := (bentBar 0.0000001).bind fun s => do
    let (facts, _, _) ← s.components
    return (s, facts)
  check "print: the settled bar has one closed surface with distinct vertices"
    (closed.toOption.any fun (s, f) => f.pieces == 1 && f.hollows == 0 &&
      s.points.size == 24 && s.tris.size == 44) (why closed)
  -- Compare just the two caps. In the whole bar, a side meeting a cap along
  -- a segment could be the first conflict in the search.
  check "print: the end caps of the bar overlap"
    (closed.toOption.any fun (s, _) =>
      let caps := Tree.of { s with tris := s.tris.extract 0 4 }
      (caps.conflict? #[0, 0, 0, 0] #[]).any fun (_, i, j) => i < 2 && 2 ≤ j) (why closed)
  let issue := why (closed.bind fun (s, _) => s.facts)
  check "print: when rounding closes the gap the ends share area" (issue.contains "share") issue
  let crossed : Except String Shell := do
    let s ← hollow
    both s (box (9, 9, 9) (12, 12, 12))
  let issue := why (crossed.bind (·.facts))
  check "print: two crossing outer faces do not implicate a cavity elsewhere"
    (issue.contains "pass through" && !issue.contains "inward") issue
  let outside := both outer (box (10, 10, 10) (12, 12, 12) true)
  let issue := why (outside.bind (·.facts))
  check "print: a reversed box outside, first vertex touching, still fails containment"
    (issue.contains "outside" && !issue.contains "(10, 10, 10)") issue

  let edge := block 0 1 ∪ Solid.block (vec 1 1 0) (vec 2 2 1)
  let issue := why (← ofResult (.ok edge) 0.05)
  check "print: straight edges on planes are not resampled after a refusal"
    (issue.contains "touches itself" && !issue.contains "finer") issue
  let mixed := edge ∪ Solid.ball (vec 5 5 5) 1
  let issue := why (← ofResult (.ok mixed) 0.05)
  check "print: a distant curved surface cannot repair an edge shared by four faces"
    (issue.contains "touches itself" && !issue.contains "finer") issue
  let thin := o \ Solid.block (vec (1 / 10000000) 2 2) (vec 1 4 4)
  let issue := why (← ofResult (.ok (thin ∪ Solid.ball (vec 15 15 15) 1)) 0.05)
  check "print: a curved piece cannot repair a planar wall lost on rounding"
    (issue.contains "inward surface" && !issue.contains "finer") issue
  let some x := (← ofResult (.ok o) 0.05).toOption
    | check "print: a block for the retry check" false ""
  let stop (δ : Float) : Except CadView.Cad.Print.Refusal Printed :=
    if δ < 0.05 * 0.8 then .ok x else .error { why := "floor", finer := δ == 0.05 }
  check "print: a permanent refusal during refinement rules out every finer choice"
    (why (← finest stop 0.05) == "floor") ""

end LeanTests.CadCavities
