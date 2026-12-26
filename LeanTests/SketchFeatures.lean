/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch
import SketchSamples.Slot
import LeanTests.Support.Check

/-!
# A sketch as the input of a feature

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.SketchFeatures.run`).
Sketches as a user writes them are extruded and revolved (`Sketch/Feature.lean`), and what leancad
reports of the solids is compared with the closed form worked out by hand:

* the ring: a circle of radius 2, 5 away from a line, turned about it: volume `40·π^2`, one face;
* the plate with two holes: 40 by 20 by 5, with holes of radius 3 and 4: `4000 - 125·π`;
* a ring with an island in it, a line that is construction, outlines on their own;
* turns by less than 360°, either way, about lines in either direction: the volume, and on which
  side of the plane of the sketch the solid is;
* the planes of space: where a corner of the sketch goes;
* the names of the faces;
* sketches on the top face of the plate, with its edge and its hole taken: they go up with the face
  when the plate gets thicker, and say so when the edge is not there;
* cuts by an open chain, turned about the three axes, and by closed outlines: the parts have the
  volume of the whole; the same with the sides changed about, the sketch turned, and by a plane;
* holes at the points of a sketch on a face, and cuts that go through the whole part.

What cannot be done is refused with its reason, and a sketch with freedom left gives a solid with a
remark. `Chain.encloses`, which sorts holes from islands without roots, is compared with polygons of
many sides in floating point.
-/

namespace LeanTests.SketchFeatures

open LeanKernel LeanKernel.Solid Sketch Sketch.Build
open LeanTests.Support (Check)

/-- A circle of radius 2 about `(5, 0)` and a line up through the origin. -/
def ring : Sketch := sketch do
  let c ← point "C"
  let k ← circle "ring" c
  let p ← point "P"
  let q ← point "Q"
  let _ ← line "axis" p q
  fix c 5 0
  radius k 2
  fix p 0 0
  fix q 0 1

/-- A rectangle through the corners `(x, y)` and `(x + w, y + h)`, its edges named `n1` to `n4`. -/
def rectangle (n : String) (x y w h : Surd) : Build Unit := do
  let a ← point s!"{n}A"
  let b ← point s!"{n}B"
  let c ← point s!"{n}C"
  let d ← point s!"{n}D"
  let _ ← segment s!"{n}1" a b
  let _ ← segment s!"{n}2" b c
  let _ ← segment s!"{n}3" c d
  let _ ← segment s!"{n}4" d a
  fix a x y
  fix b (x + w) y
  fix c (x + w) (y + h)
  fix d x (y + h)

/-- A circle with the name `n` about `(x, y)` with the radius `r`. -/
def disc (n : String) (x y r : Surd) : Build Sketch.Round := do
  let c ← point s!"{n} centre"
  let k ← circle n c
  fix c x y
  radius k r
  return k

/-- A plate of 40 by 20 with a hole of radius 3 and one of radius 4. -/
def plate : Sketch := sketch do
  rectangle "" 0 0 40 20
  let _ ← disc "left.hole" 10 10 3
  let _ ← disc "right" 30 10 4

/-- An open chain: 6 to the right at the height 10, round a bend of radius 4, and down. The segment
from the bend's centre to its end is construction. -/
def cut : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let d ← point "D"
  let o ← point "O"
  let _ ← segment "flat" a b
  let _ ← arc "bend" o b c false
  let _ ← segment "rim" c d
  let r ← segment "OC" o c
  construction r
  fix a 0 10
  fix b 6 10
  fix o 6 6
  horizontal r
  east c o
  fix d 10 (-30)

/-- A line, an arc about the origin and a line on, by dimensions alone: the line stands 6 under the
centre of the arc. -/
def turning : Sketch := sketch do
  let o ← point "O"
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let d ← point "D"
  let l ← segment "left" a b
  let k ← arc "bend" o c b
  let r ← segment "right" c d
  fix o 0 0
  horizontal l
  horizontal r
  radius k 10
  distance a b 12
  distance c d 12
  distanceTo o l 6
  onLine c l
  south b o
  west b o
  west a b
  east c o
  east d c

/-- A circle of radius 2 that touches nothing and whose place is written, not fixed. -/
def loose : Sketch := sketch do
  let c ← point "C"
  let k ← circle "ring" c
  radius k 2
  place c 5 0

/-! ## The parts, as a user writes them -/

/-- The torus. -/
def oring : Res Solid := feature do ring.revolve (.line "axis") (plane := .xz)

/-- The plate with two holes. -/
def slab : Res Solid := feature do plate.extrude 0 5

/-- A quarter of the torus. -/
def elbow : Res Solid := feature do ring.revolve (.line "axis") 90 (plane := .xz)

/-- A cube about the origin. -/
def cube : Res Solid := feature do return block (vec (-15) (-15) (-15)) (vec 15 15 15)

/-- The cube cut by the chain, turned about the z axis. -/
def once : Res Bodies := feature do (← cube).split (← cut.revolveCutter .y (plane := .xz))

/-- The cube cut by the chain, carried through it. -/
def through : Res Bodies := feature do (← cube).split (← cut.extrudeCutter (plane := .xz))

/-- The cube cut by the plate's outlines, carried through it. -/
def stamped : Res Bodies := feature do (← cube).split (← plate.extrudeCutter (plane := .xy))

/-- The cube cut by the chain, turned about the z axis, with the two sides changed about. -/
def swapped : Res Bodies := feature do
  (← cube).split (← cut.revolveCutter .y (plane := .xz) (swap := true))

/-- The cube cut by the same chain turned round, so that its cap is at the bottom. -/
def below : Res Bodies := feature do
  (← cube).split (← cut.revolveCutter .y (plane := .turned .xz 2))

/-- The cube cut by the plane 5 above its middle. -/
def halved : Res Bodies := feature do (← cube).split (← Sketch.Plane.cutter .xy (offset := 5))

/-- A sketch on the top of the plate with two places for holes: a single point and a circle. The
ends of a construction line and the origin are no places. -/
def places (h : Surd) : Sketch :=
    sketch (plane := .face (feature do plate.extrude 0 h) (.face "places.top")) do
  let o ← point "O"
  let p ← point "P"
  let _ ← disc "k" 20 15 1
  let e ← point "E"
  let r ← segment "OE" o e
  construction r
  fix o 0 0
  fix p 20 5
  fix e 5 5

/-- What the checks read of a solid: its volume and the names of its faces. -/
def told (s : Res Solid) : Except String (String × List String) := do
  let s ← s.mapError (s!"refused: {·.why}")
  let r ← s.report.mapError (s!"not measured: {·.why}")
  let b ← (Brep.make s).mapError (s!"no boundary: {·.why}")
  return (toString r.volume, (b.faceNames s).flatten)

/-- One check of the volume of `s` and of the names of its faces. -/
def gives (check : Check) (what : String) (s : Res Solid) (volume : String)
    (names? : Option (List String) := none) : IO Unit :=
  match told s with
  | .error e => check s!"sketch feature: {what}" false e
  | .ok (v, names) => do
    check s!"sketch feature: {what} has volume {volume}" (v == volume) v
    if let some want := names? then
      check s!"sketch feature: the names of the faces of {what}"
        (names.length == want.length && want.all names.contains) s!"{names}"

/-- One check that `s` is refused with a reason that contains `why`. -/
def refused {α : Type} (check : Check) (what : String) (s : Res α) (why : String) : IO Unit :=
  match s with
  | .error e => check s!"sketch feature: {what} is refused" (e.why.contains why) e.why
  | .ok _ => check s!"sketch feature: {what} is refused" false "built"

/-- Whether the point `p` is in the inside of the recipe `s`, by the side of each surface. -/
def within (p : P3) : Solid → Bool
  | .prim sides _ => sides.all fun (a, flip) => if flip then a.side p > 0 else a.side p < 0
  | .union a b => within p a || within p b
  | .inter a b => within p a && within p b
  | .diff a b => within p a && !within p b
  | .refused _ => false
  | .note _ s => within p s

/-- Whether the solid `s` holds the point `p` in its inside. -/
def holds (s : Res Solid) (p : P3) : Bool :=
  match s with
  | .ok s => within p s
  | .error _ => false

/-! ## Inside an outline -/

/-- The chain `o` as a polygon in floating point. -/
def polygon (o : Chain) : Array (Float × Float) := Id.run do
  let float := fun (p : P2) => let q := P3.float (vec p.1 p.2 0); (q.x, q.y)
  let mut out := #[]
  for q in o.pieces do
    let (a, b) := (float q.a, float q.b)
    match q.arc? with
    | none => out := out.push a
    | some (c, ccw) =>
      let c := float c
      let r := ((a.1 - c.1) ^ 2 + (a.2 - c.2) ^ 2).sqrt
      let s := Float.atan2 (a.2 - c.2) (a.1 - c.1)
      let t := Float.atan2 (b.2 - c.2) (b.1 - c.1) - s
      let full := 6.283185307179586
      let t := if ccw then (if t ≤ 1e-12 then t + full else t)
        else (if t ≥ -1e-12 then t - full else t)
      for k in [0:2000] do
        let x := s + t * k.toFloat / 2000
        out := out.push (c.1 + r * x.cos, c.2 + r * x.sin)
  return out

/-- Whether `p` is inside the polygon, and how far it is from its nearest corner or side. -/
def insidePolygon (o : Array (Float × Float)) (p : Float × Float) : Bool × Float := Id.run do
  let mut inside := false
  let mut near := 1e9
  for k in [0:o.size] do
    let (a, b) := (o[k]!, o[(k + 1) % o.size]!)
    if (a.2 > p.2) != (b.2 > p.2) && p.1 < a.1 + (p.2 - a.2) / (b.2 - a.2) * (b.1 - a.1) then
      inside := !inside
    let (dx, dy) := (b.1 - a.1, b.2 - a.2)
    let n := dx * dx + dy * dy
    let t := if n > 0 then max 0 (min 1 (((p.1 - a.1) * dx + (p.2 - a.2) * dy) / n)) else 0
    near := min near (((a.1 + t * dx - p.1) ^ 2 + (a.2 + t * dy - p.2) ^ 2).sqrt)
  return (inside, near)

/-- Closed chains of lines and arcs of all quarters, each arc more and less than half a circle, in
both directions. -/
def chains : List Chain :=
  let arcs (c : P2) (a b : P2) : List Chain := [true, false].map fun ccw =>
    { start := a, legs := [.arc c ccw b, .to a], closed := true, entities := [0, 1],
      forwards := [true, true] }
  let on : List P2 := [(5, 0), (4, 3), (3, 4), (0, 5), (-3, 4), (-5, 0), (-4, -3), (0, -5), (3, -4)]
  let round (ccw : Bool) : Chain :=
    { start := (5, 0), legs := [.arc (0, 0) ccw (5, 0)], closed := true, entities := [0],
      forwards := [true] }
  [round true, round false] ++
    on.flatMap fun a => on.flatMap fun b => if a.1 == b.1 && a.2 == b.2 then [] else arcs (0, 0) a b

/-- The grid points that `Chain.encloses` and the polygon tell apart. -/
def wrong : Nat × Nat := Id.run do
  let mut bad := 0
  let mut asked := 0
  for o in chains do
    let poly := polygon o
    for i in [0:13] do
      for j in [0:13] do
        let p : P2 := (Surd.ofRat (i - 6 : Int), Surd.ofRat (j - 6 : Int))
        let (inside, near) := insidePolygon poly (i.toFloat - 6, j.toFloat - 6)
        if near > 1e-3 then
          asked := asked + 1
          if o.encloses p != inside then bad := bad + 1
  return (bad, asked)

/-! ## The checks -/

/-- The checks of extrusions, holes and names. -/
def extrusions (check : Check) : IO Unit := do
  gives check "a plate with two holes from one sketch" slab "4000 - 125·π"
    (some ["slab.1", "slab.2", "slab.3", "slab.4", "slab.hole.left_hole", "slab.hole.right",
      "slab.top", "slab.bottom"])
  gives check "the plate from 5 down to -5" (plate.extrude 5 (-5)) "8000 - 250·π"
  gives check "a circle alone" (ring.extrude 0 3) "12·π" (some ["ring", "top", "bottom"])
  let island := sketch do
    let _ ← disc "inner" 0 0 1
    let _ ← disc "outer" 0 0 4
    let _ ← disc "hole" 0 0 3
    let _ ← disc "apart" 10 0 1
  gives check "a ring with an island in it, and a disc beside it" (island.extrude 0 1) "9·π"
  let marked := sketch do
    rectangle "" 0 0 4 4
    construction (← disc "ring" 2 2 1)
  gives check "a rectangle with a circle of construction" (marked.extrude 0 1) "16"
  let meeting := sketch do
    rectangle "" 0 0 4 4
    let _ ← disc "k" 4 2 1
  refused check "a circle across an edge" (meeting.extrude 0 1) "two outlines that are not apart"
  let touching := sketch do
    let _ ← disc "a" 0 0 1
    let _ ← disc "b" 2 0 1
  refused check "two circles that touch" (touching.extrude 0 1) "a and b meet at (1, 0)"
  refused check "an open chain" (cut.extrude 0 1) "an open end: flat, bend, rim run from (0, 10)"
  let empty := sketch do
    let a ← point "A"
    fix a 0 0
  refused check "a sketch of a point" (empty.extrude 0 1) "no segment, arc or circle"

/-- The checks of revolutions. -/
def turns (check : Check) : IO Unit := do
  gives check "the torus" oring "40·π^2" (some ["oring.ring"])
  check "sketch feature: the torus is one surface of its kind"
    (match oring with
      | .ok s => match s.bare with
        | .prim [(.torus .., false)] _ => true
        | _ => false
      | .error _ => false) ""
  gives check "a quarter of the torus" elbow "10·π^2"
    (some ["elbow.ring", "elbow.start", "elbow.end"])
  gives check "half of the torus" (ring.revolve .y 180) "20·π^2" (some ["ring", "start", "end"])
  gives check "270° of the torus" (ring.revolve .y 270) "30·π^2"
  -- the angle is written as the arc cosine of its cosine, and is π / 8
  let eighth := "20·π·acos((1/2 + 1/2·√2)·√(2 - √2))"
  gives check "22.5° of the torus" (ring.revolve .y 22.5) eighth
  gives check "45/2° of the torus, the other way" (ring.revolve .y (-(45 / 2 : Rat))) eighth
  -- in the plane of x and y the sketch lies at (5, 0, 0), and a turn about +y takes +x to -z
  let down := vec 3 0 (-4)
  let up := vec 3 0 4
  let away := sketch do
    let p ← point "P"
    let q ← point "Q"
    let _ ← line "up" p q
    let _ ← line "down" q p
    let _ ← disc "ring" 5 0 2
    fix p 0 0
    fix q 0 1
  for (name, axis, degrees, below) in [("up", "up", 90, true),
      ("up, the other way", "up", -90, false), ("down", "down", 90, false),
      ("down, the other way", "down", -90, true)] do
    let s := away.revolve (.line axis) degrees
    gives check s!"a quarter turn about a line that runs {name}" s "10·π^2"
    check s!"sketch feature: a quarter turn about a line that runs {name} goes the right way round"
      (holds s down == below && holds s up == !below) ""
    check s!"sketch feature: its start is in the plane of the sketch ({name})"
      (match (do
          let s ← s
          return ((← s.faceFrame (.face "start")).k, (← s.faceFrame (.face "end")).k) :
          Res (P3 × P3)) with
        | .ok (a, b) => a.x.isZero && !a.z.isZero && b.z.isZero && !b.x.isZero
        | .error _ => false) ""
  -- a line at a slant, whose length is a number: the square 0..5 turned about its edge (3, 4)
  let slanted := sketch do
    let a ← point "A"
    let b ← point "B"
    let c ← point "C"
    let _ ← segment "AB" a b
    let _ ← segment "BC" b c
    let _ ← segment "CA" c a
    fix a 0 0
    fix b 3 4
    fix c 4 (-3)
  gives check "a triangle turned about its own edge" (slanted.revolve (.line "AB")) "125/3·π"
    (some ["BC", "CA"])
  gives check "a triangle turned about its edge by 60°" (slanted.revolve (.line "AB") 60) "125/18·π"
  refused check "a profile on both sides of its axis" (ring.revolve .x) "on both sides of the axis"
  refused check "a line that is not there" (ring.revolve (.line "Axis")) "they are axis"
  refused check "a circle as the axis" (ring.revolve (.line "ring")) "they are axis"
  refused check "a turn of 0°" (ring.revolve .y 0) "above 0°"
  refused check "a turn of 361°" (ring.revolve .y 361) "above 0°"
  let steep := sketch do
    let p ← point "P"
    let q ← point "Q"
    let _ ← line "axis" p q
    let _ ← disc "ring" 19 0 (root 17)
    fix p 0 0
    fix q (root 2 + root 3 + root 5) (root 7 + root 11 + root 13)
  refused check "an axis with too many square roots" (steep.revolve (.line "axis")) "exactly"

/-- The checks of the planes: a corner of the sketch at `(40, 20)` and the height 5. -/
def planes (check : Check) : IO Unit := do
  for (name, plane, p) in ([("XY", .xy, vec 39 19 4), ("XZ", .xz, vec 39 (-4) 19),
      ("YZ", .yz, vec 4 39 19), ("XY 3 up", .offset .xy 3, vec 39 19 7),
      ("XZ 3 along its normal", .offset .xz 3, vec 39 (-7) 19),
      ("XY turned", .turned .xy, vec (-19) 39 4)] : List (String × FaceFrame × P3)) do
    let s := plate.extrude 0 5 plane
    gives check s!"the plate in the plane {name}" s "4000 - 125·π"
    check s!"sketch feature: the plate in the plane {name} is where it is drawn" (holds s p) ""
  let bent : FaceFrame := { FaceFrame.xy with i := vec 2 0 0 }
  refused check "a plane whose directions are not of length one" (plate.extrude 0 5 bent)
    "not a right-handed frame"

/-- The checks of the freedom that is left. -/
def freedom (check : Check) : IO Unit := do
  let s := loose.extrude 0 1
  gives check "a sketch with freedom left" s "4·π"
  check "sketch feature: a sketch with freedom left says so"
    (match s with
      | .ok s => s.remarks == ["A sketch of this part has 2 degrees of freedom left: its places as \
          drawn are taken."]
      | .error _ => false) (match s with | .ok s => s!"{s.remarks}" | .error e => e.why)
  check "sketch feature: the remark stays when the part gets its name and another is cut from it"
    (match (do return ((← s).called "a") \ block (vec 0 0 0) (vec 1 1 1) : Res Solid) with
      | .ok s => s.remarks.length == 1
      | .error _ => false) ""
  check "sketch feature: a sketch that is solved has no remark"
    (match slab with | .ok s => s.remarks.isEmpty | .error _ => false) ""
  let clash := sketch do
    let c ← disc "k" 0 0 1
    radius c 2
  refused check "a sketch in conflict" (clash.extrude 0 1) ""

/-- The checks of what splits bodies. -/
def cuts (check : Check) : IO Unit := do
  let parts := fun (what : String) (b : Res Bodies) (want : List (String × String)) =>
    match b with
    | .error e => check s!"sketch feature: {what}" false e.why
    | .ok b =>
      let seen := b.list.map fun x => (x.name, match x.solid.report with
        | .ok r => toString r.volume
        | .error e => e.why)
      check s!"sketch feature: {what} gives its two parts" (seen == want) s!"{seen}"
  parts "a cube cut by a chain that is turned" once
    [("once.inside", "27000 - 6860/3·π - 48·π^2"), ("once.outside", "6860/3·π + 48·π^2")]
  parts "a cube cut by a chain that is carried through" through
    [("through.inside", "8730 - 120·π"), ("through.outside", "18270 + 120·π")]
  parts "a cube cut by outlines with holes" stamped
    [("stamped.inside", "6750 - 270·π"), ("stamped.outside", "20250 + 270·π")]
  parts "a cube cut with its sides changed about" swapped
    [("swapped.inside", "6860/3·π + 48·π^2"), ("swapped.outside", "27000 - 6860/3·π - 48·π^2")]
  parts "a cube cut by the same chain from below" below
    [("below.inside", "27000 - 6860/3·π - 48·π^2"), ("below.outside", "6860/3·π + 48·π^2")]
  let within := fun (b : Res Bodies) (p : P3) =>
    match b with
    | .ok ⟨x :: _⟩ => holds (.ok x.solid) p
    | _ => false
  check "sketch feature: the inside is at the top, and at the bottom with the sketch turned"
    (within once (vec 0 0 14) && !within once (vec 0 0 (-14)) &&
      within below (vec 0 0 (-14)) && !within below (vec 0 0 14)) ""
  parts "a cube cut by a plane at a distance" halved
    [("halved.inside", "9000"), ("halved.outside", "18000")]
  refused check "the sides of a closed outline" (plate.extrudeCutter (swap := true)) "encloses"
  let mixed := sketch do
    let _ ← disc "k" 0 0 1
    let a ← point "A"
    let b ← point "B"
    let _ ← segment "AB" a b
    fix a 5 0
    fix b 9 0
  refused check "a cut by an open chain and a circle" (mixed.extrudeCutter) "AB do not close"

/-- The checks of holes at the points of a sketch and of cuts that go through. -/
def holes (check : Check) : IO Unit := do
  let base (h : Surd) : Res Solid := feature do plate.extrude 0 h
  for (h, volume) in ([(5, "4000 - 135·π"), (8, "6400 - 216·π")] : List (Surd × String)) do
    gives check s!"two holes through a plate {h} thick"
      (do (← base h).drilledBy (places h) (.through 2)) volume
  gives check "two holes to a depth" (do (← base 5).drilledBy (places 5) (.blind 2 3))
    "4000 - 131·π"
  gives check "two holes with a wider mouth"
    (do (← base 5).drilledBy (places 5) (.through 2 (head := .counterbore 4 1))) "4000 - 141·π"
  refused check "holes at the points of a sketch without any"
    (do (← base 5).drilledBy cut (.through 2)) "no place for it"
  refused check "holes that go away from the part"
    (do (← base 5).drilledBy (places 5) (.through 2) (flip := true)) ""
  let bore := sketch do
    let _ ← disc "k" 20 10 2
  gives check "a cut through all" (do return (← base 5) \ (← bore.extrudeThrough (← base 5).extent))
    "4000 - 145·π"
  refused check "a cut through all by an open chain" (do cut.extrudeThrough (← base 5).extent)
    "close"

/-! ## Sketches on a part -/

/-- The plate with the thickness `h`. -/
def rise (h : Surd) : Res Solid := feature do plate.extrude 0 h

/-- A circle on the top of the plate, 5 away from its first edge and above the hole on the right. -/
def boss (h : Surd) : Sketch := sketch (plane := .face (rise h) (.face "rise.top")) do
  let e ← edgeOf "e" (.edge "rise.top" "rise.1")
  let k ← circleOf "k" (.edge "rise.top" "rise.hole.right")
  let c ← point "C"
  let r ← circle "boss" c
  radius r 2
  distanceTo c e.line 5
  let up ← line "up" k.centre c
  vertical up
  north c e.start

/-- The checks of sketches on a face. -/
def onParts (check : Check) : IO Unit := do
  gives check "a sketch on a face" (feature do (boss 5).extrude 0 3) "12·π"
    ["onParts.boss", "onParts.bottom", "onParts.top"]
  for h in [(5 : Surd), 8] do
    match (boss h).plane.found with
    | .error e => check "sketch feature: the plane of a face is found" false e.why
    | .ok site =>
      check "sketch feature: the plane goes with the face"
        (site.frame.o == vec 0 0 h && site.frame.k == vec 0 0 1) ""
      match site.ends (.edge "rise.top" "rise.1") with
      | .ok (p, q) =>
        let l := if (q.1 - p.1).sign > 0 then (p, q) else (q, p)
        check "sketch feature: an edge of the part in the sketch" (l == ((0, 0), (40, 0))) ""
      | .error e => check "sketch feature: an edge of the part in the sketch" false e.why
  let on (b : Build Unit) : Res Solid := (sketch (plane := .face (rise 5) (.face "rise.top")) do
    let _ ← disc "d" 5 5 1
    b).extrude 0 1
  refused check "an edge that is not there"
    (on do let _ ← edgeOf "e" (.edge "rise.top" "rise.9")) "e was not found in the part"
  refused check "a round edge taken as a straight one"
    (on do let _ ← edgeOf "e" (.edge "rise.top" "rise.hole.right")) "not straight"
  refused check "a straight edge taken as a circle"
    (on do let _ ← circleOf "e" (.edge "rise.top" "rise.1")) "does not run on a circle"
  refused check "an edge in a sketch without a part"
    ((sketch do let _ ← edgeOf "e" (.edge "rise.top" "rise.1")).extrude 0 1) "not lie on a face"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  onParts check
  check "sketch feature: a line at a distance from the centre of an arc is constructed"
    (match turning.solve with
      | .ok sol => sol.values.point? 1 == some (-20, -6) && sol.values.point? 4 == some (20, -6)
      | .error _ => false)
    (match turning.solve with | .ok _ => "" | .error r => r.message)
  let (bad, asked) := wrong
  check "sketch feature: inside or outside, without roots, as in polygons"
    (bad == 0 && asked > 9000) s!"{bad} wrong of {asked}"
  extrusions check
  turns check
  planes check
  freedom check
  cuts check
  holes check

end LeanTests.SketchFeatures
