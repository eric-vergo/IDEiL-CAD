/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch
import LeanTests.Support.Check

/-!
# Picks on a sketch with several outlines

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.SketchOutlines.run`).
The solid over a sketch with several regions has the name of the outline in the name of each face
(`Sketch.Chain.tag`). An edge is picked as a click picks it (`LeanKernel.Brep.edgePicks`), the
sketch is changed, and the pick has to find an edge over the same outline or to be refused; it is
refused, too, when the outline has become a hole, a hole an outline, or when the hole lies in
another outline. The same holds for faces (`LeanKernel.Brep.facePicks`). Which outline an edge lies
over is told from its middle and ends and the numbers of the outlines, not from names.

* the names: one region has no outline in them, several have, and holes say that they are holes;
  names that tell no outline apart are picked by nothing;
* one change each: an outline drawn into another, another order, one deleted, its first edge
  renamed, another corner first; also turned about an axis, copied, mirrored and split;
* one change of a hole each: moved in its plate and to another plate, typed wider than its plate,
  its plate deleted;
* random sketches of two to four rectangles and circles with random changes.
-/

namespace LeanTests.SketchOutlines

open LeanKernel LeanKernel.Solid Sketch Sketch.Build
open LeanTests.Support (Check)

/-- An outline: the rectangle from `(x, y)` to `(x + w, y + h)`, or the circle in the square on its
side `w`. -/
structure Drawn where
  /-- The letter that the names of its edges begin with. -/
  letter : String
  /-- Whether it is a circle. -/
  round : Bool := false
  /-- The least first coordinate. -/
  x : Int
  /-- The least second coordinate. -/
  y : Int
  /-- The width. -/
  w : Int
  /-- The height, of a rectangle. -/
  h : Int
  /-- The side of the rectangle that is drawn first, from 0. -/
  start : Nat := 0
  /-- The name of side 1, when it is another than the letter and a 1. -/
  other : String := ""
deriving Repr, Inhabited, BEq

/-- The outline in a sketch. The sides of a rectangle are called `a1` to `a4`, from the lower one
on, and a circle is called `a1`. -/
def Drawn.draw (o : Drawn) : Build Unit := do
  let at_ := fun (n : Int) => Surd.ofRat n
  let one := if o.other.isEmpty then o.letter ++ "1" else o.other
  if o.round then
    let c ← point (o.letter ++ "M")
    let k ← circle one c
    fix c (Surd.ofRat (o.x + o.w / 2 : Rat)) (Surd.ofRat (o.y + o.w / 2 : Rat))
    radius k (Surd.ofRat (o.w / 2 : Rat))
  else
    let corners ← [(o.x, o.y), (o.x + o.w, o.y), (o.x + o.w, o.y + o.h), (o.x, o.y + o.h)].mapM
      fun (x, y) => do
        let p ← point ""
        fix p (at_ x) (at_ y)
        return p
    for k in [0:4] do
      let i := (k + o.start) % 4
      let some a := corners[i]? | return
      let some b := corners[(i + 1) % 4]? | return
      let _ ← segment (if i == 0 then one else s!"{o.letter}{i + 1}") a b

/-- The sketch of the outlines `l`, in that order. -/
def sketched (l : List Drawn) : Sketch := sketch do for o in l do o.draw

/-- Whether the point is on the outline, and whether it is inside it. -/
def Drawn.holds (o : Drawn) (p : Float × Float) : Bool × Bool :=
  let float := fun (n : Int) => Float.ofInt n
  let (x, y) := (p.1 - float o.x, p.2 - float o.y)
  let (w, h) := (float o.w, float o.h)
  -- how far the point is inside, as a negative number, or outside
  let out := if o.round then ((x - w / 2) ^ 2 + (y - w / 2) ^ 2).sqrt - w / 2
    else max (max (-x) (x - w)) (max (-y) (y - h))
  (out.abs < 1e-6, out < 0)

/-- Whether the outline is that of a hole: it lies in an odd number of the others. -/
def Drawn.isHole (o : Drawn) (l : List Drawn) : Bool :=
  let at_ := (Float.ofInt o.x + if o.round then 0 else 1e-9, Float.ofInt o.y +
    if o.round then Float.ofInt o.w / 2 else 1e-9)
  (l.filter fun q => q.letter != o.letter && (q.holds at_).2).length % 2 == 1

/-- Whether the sketch has one region. -/
def oneRegion (l : List Drawn) : Bool := (l.filter fun o => !o.isHole l).length == 1

/-- The outlines around the point, the innermost one first. -/
def around (l : List Drawn) (p : Float × Float) : List Drawn :=
  (l.filter fun o => (o.holds p).2).mergeSort fun a b => a.w ≤ b.w

/-- What the outline is called: its letter, and for a hole that of the outline that it is in. -/
def Drawn.called (o : Drawn) (l : List Drawn) : String :=
  if !o.isHole l then o.letter else
  let on := (Float.ofInt o.x, Float.ofInt o.y + if o.round then Float.ofInt o.w / 2 else 0)
  let near := (around (l.filter (·.letter != o.letter)) on).head?
  s!"{o.letter}, hole in {(near.map (·.letter)).getD ""}"

/-- The outline that the points of an edge are on, or else the innermost one that the first of them
is in, with a word that says so. One point would not do: a straight edge can touch a circle in its
middle. -/
def outlineOf (l : List Drawn) (ps : List (Float × Float)) : Option String :=
  match l.find? fun o => ps.all fun p => (o.holds p).1 with
  | some o => o.called l
  | none => ps.head?.bind fun p => (around l p).head?.map ("inside " ++ ·.called l)

/-- Whether a pick may go from `a` in the sketch `old` to `b` in `new`: to the same outline. Where
both sketches have one region, an edge that runs across it belongs to the part, whichever outline
that has. -/
def sameOutline (old new : List Drawn) (a b : Option String) : Bool :=
  let across := fun (o : Option String) => (o.getD "").startsWith "inside "
  a == b || (oneRegion old && oneRegion new && across a && across b)

/-- A way to make a part of a sketch: the part, and the place in the sketch over which a point of
the part lies. -/
structure Way where
  /-- What the checks call it. -/
  name : String
  /-- The part of a sketch, `h` high. -/
  part : Sketch → Surd → Res Solid
  /-- The place in the sketch. -/
  back : F3 → Float × Float := fun p => (p.x, p.y)

/-- The places in the sketch of the middle and the ends of an edge. -/
def Way.places (w : Way) (e : LeanKernel.Edge) : List (Float × Float) :=
  let ends := match e.ends with
    | some (a, b) => [e.curve.point a, e.curve.point b]
    | none => []
  (e.mark :: ends).map fun p => w.back (P3.float p)

/-- A sketch carried up, with a slit in the top across all of it. -/
def slit (s : Sketch) (h : Surd) : Res Solid := do
  let f ← feature (s.extrude 0 h) "f"
  feature (return f \ block (vec (-99) (5/2) (h - 1)) (vec 99 3 99)) "slit"

/-- A sketch turned about the second axis, with a slit in it. -/
def turned (sweep : Sweep) (s : Sketch) (h : Surd) : Res Solid := do
  let f ← feature (s.revolve .y sweep) "f"
  feature (return f \ block (vec 0 (-99) (-(h / 9))) (vec 99 99 0)) "slit"

/-- The distance from the second axis, and the place along it. -/
def about (p : F3) : Float × Float := ((p.x ^ 2 + p.z ^ 2).sqrt, p.y)

/-- The plane at `-3` on the first axis, square to it. -/
def mirror : FaceFrame := ⟨vec (-3) 0 0, vec 0 1 0, vec 0 0 1, vec 1 0 0⟩

/-- The ways to make a part that keep to lines and circles for any sketch. -/
def ways : List Way := [
  { name := "carried up", part := slit },
  { name := "copied", back := fun p => (p.x, if p.y > 50 then p.y - 100 else p.y),
    part := fun s h => do
      feature ((← slit s h).copiedAlong (vec 0 1 0) 100 2 (name := "two")) "two" },
  { name := "a mirror image", back := fun p => (-6 - p.x, p.y),
    part := fun s h => do feature ((← slit s h).mirrored mirror false "seen") "seen" },
  { name := "mirrored", back := fun p => (if p.x < -3 then -6 - p.x else p.x, p.y),
    part := fun s h => do feature ((← slit s h).mirrored mirror true "both") "both" },
  { name := "split",
    part := fun s h => do
      let b ← feature ((← slit s h).split (halfSpace (vec 0 1 0) (7 / 2)) (name := "half")) "half"
      b.body "half.outside" }]

/-- The ways to turn a sketch about an axis. -/
def turns : List Way := [
  { name := "turned", back := about, part := turned .full },
  { name := "turned by 90°", back := about, part := turned 90 }]

/-- The picks that clicks write for the edges of the part of `l`, each with the outline it is over;
and how many edges there are. Each pick has to find its own edge. -/
def clicks (w : Way) (l : List Drawn) (h : Surd) : Res (Nat × List (EdgePick × Option String)) := do
  let s ← w.part (sketched l) h
  let b ← Brep.make s
  let picks := (b.edgePicks s (List.range b.edges.length)).zip b.edges
  return (b.edges.length, picks.filterMap fun (p, e) =>
    p.toOption.map (·, outlineOf l (w.places e)))

/-- What became of picks: on the same outline, refused, on another one. -/
structure Tally where
  /-- Picks that found an edge over the same outline. -/
  kept : Nat := 0
  /-- Picks that were refused. -/
  refused : Nat := 0
  /-- Picks that found an edge over another outline, or over the same one with the part on its
  other side. -/
  wrong : List String := []
deriving Repr, Inhabited

/-- The tally `t` with one more pick, which found something over the right outline or not. -/
def Tally.with (t : Tally) (pick : String) : Res Bool → Tally
  | .error _ => { t with refused := t.refused + 1 }
  | .ok true => { t with kept := t.kept + 1 }
  | .ok false => { t with wrong := pick :: t.wrong }

/-- Both tallies together. -/
def Tally.and (a b : Tally) : Tally :=
  { kept := a.kept + b.kept, refused := a.refused + b.refused, wrong := a.wrong ++ b.wrong }

/-- `picks` of edges of a part of the outlines `old` tried on the part of `l`. -/
def tried (w : Way) (old l : List Drawn) (h : Surd) (picks : List (EdgePick × Option String)) :
    Res Tally := do
  let s ← w.part (sketched l) h
  let b ← Brep.make s
  return picks.foldl (init := {}) fun t (p, own) => t.with s!"{repr p}" do
    return (← b.pickEdges s [p]).all fun i => sameOutline old l own <|
      (b.edges[i]?).bind fun e => outlineOf l (w.places e)

/-- The outlines over which the edges of each face lie, in the order of `Brep.faceSides`. -/
def outlinesOf (w : Way) (l : List Drawn) (b : Brep) : List (List String) :=
  b.faceSides.map fun (i, out) =>
    let on := b.edges.filter fun e => e.uses.any fun u => u.surf == i && u.out == out
    (on.filterMap fun e => (l.find? fun o => (w.places e).all fun p => (o.holds p).1).map
      (·.called l)).eraseDups.mergeSort (· ≤ ·)

/-- The picks that clicks write for the faces of the part of `l` that the sketch made, each with the
outlines around the face and whether it is a wall, so none of the two ends. -/
def faceClicks (w : Way) (l : List Drawn) (h : Surd) :
    Res (List (FacePick × List String × Bool)) := do
  let s ← w.part (sketched l) h
  let b ← Brep.make s
  let ends := ["top", "bottom", "start", "end"]
  return ((b.facePicks s (List.range b.faceSides.length)).zip
      ((b.faceNames s).zip (outlinesOf w l b))).filterMap fun (p, names, on) => do
    let mine := names.filter fun n => (n.splitOn ".").contains "f"
    guard !mine.isEmpty
    return (← p.toOption, on, !mine.any fun n => ends.contains ((n.splitOn ".").getLastD ""))

/-- `picks` of faces of a part of the outlines `old` tried on the part of `l`. A wall has to be over
the same outline. An end has to have the same outline around it; its holes may change, and in
sketches with one region it is the end of the part. -/
def triedFaces (w : Way) (old l : List Drawn) (h : Surd)
    (picks : List (FacePick × List String × Bool)) : Res Tally := do
  let s ← w.part (sketched l) h
  let b ← Brep.make s
  let now := outlinesOf w l b
  let outer := fun (l : List String) => l.filter fun a => (a.splitOn ", hole in ").length == 1
  return picks.foldl (init := {}) fun t (p, own, wall) => t.with s!"{repr p}" do
    let on := ((← b.pickFaces s [p]).flatMap fun i => now[i]?.getD []).eraseDups.mergeSort (· ≤ ·)
    return if wall then on == own else outer on == outer own || (oneRegion old && oneRegion l)

/-! ## One change each -/

/-- Three outlines apart. The slit crosses each. -/
def three : List Drawn := [
  { letter := "a", x := 1, y := 0, w := 8, h := 8 },
  { letter := "b", x := 12, y := 2, w := 2, h := 2 },
  { letter := "c", x := 20, y := 0, w := 4, h := 4 }]

/-- Changes of `three`, each with whether all picks on `c` have to stay. -/
def changes : List (String × Bool × List Drawn) :=
  let set := fun (i : Nat) (f : Drawn → Drawn) => three.modify i f
  [("the second outline drawn into the first", true, set 1 fun o => { o with x := 4 }),
    ("the first and the last outline in the other's place in the list", true, three.reverse),
    ("the first outline deleted", true, three.drop 1),
    ("the second outline deleted", true, three.eraseIdx 1),
    ("an outline drawn before the others", true,
      { letter := "d", x := 30, y := 0, w := 4, h := 4 } :: three),
    ("the first edge of the last outline deleted and drawn anew", false,
      set 2 fun o => { o with other := "n" }),
    ("the last outline drawn from another corner", false, set 2 fun o => { o with start := 2 }),
    ("the last outline drawn into the first", false,
      set 2 fun o => { o with x := 3, y := 1, w := 5 })]

/-- The checks of one change each, in every way to make a part. -/
def single (check : Check) : IO Unit := do
  for w in ways ++ turns do
    match clicks w three 3 with
    | .error e => check s!"outlines, {w.name}: the part" false e.why
    | .ok (n, picks) =>
      check s!"outlines, {w.name}: a click on an edge gives a pick"
        (picks.length == n && picks.all (·.2.isSome)) s!"{picks.length} of {n}"
      let last := picks.filter fun p => p.2 == some "c" || p.2 == some "inside c"
      for (what, stays, l) in changes do
        match tried w three l 3 picks, tried w three l 3 last with
        | .ok t, .ok c =>
          check s!"outlines, {w.name}, {what}: no pick on another outline" t.wrong.isEmpty
            s!"{t.wrong}"
          check s!"outlines, {w.name}, {what}: \
              {if stays then "the picks on the last one stay" else "its picks are refused"}"
            (if stays then c.kept == last.length else c.refused == last.length)
            s!"{c.kept} kept, {c.refused} refused of {last.length}"
        | .error e, _ | _, .error e => check s!"outlines, {w.name}, {what}" false e.why

/-! ## Changes of a hole -/

/-- The rectangle from `(x, y)`, `w` wide and `h` high. -/
def rectangle (letter : String) (x y w h : Int) : Drawn := { letter, x, y, w, h }

/-- A plate with a hole. -/
def pierced : List Drawn := [rectangle "a" 0 0 12 12, rectangle "b" 4 2 4 4]

/-- Changes of a hole: the outlines before and after, and the outlines whose edges are found after
it. -/
def holeChanges : List (String × List Drawn × List Drawn × List String) :=
  let c := rectangle "c" 20 0 12 12
  let plate := pierced.take 1
  let ring := plate ++ [rectangle "b" 2 1 8 8, rectangle "d" 4 2 2 2, c]
  [("nothing", pierced ++ [c], pierced ++ [c], ["a", "c", "b, hole in a", "inside a", "inside c"]),
    ("a hole moved in its plate", pierced, plate ++ [rectangle "b" 5 1 4 5],
      ["a", "b, hole in a", "inside a"]),
    ("a hole moved from one plate to the other", pierced ++ [c],
      plate ++ [rectangle "b" 24 2 4 4, c], ["a", "c"]),
    ("a hole typed wider than its plate", pierced, plate ++ [rectangle "b" (-2) (-1) 20 20], []),
    ("the plate deleted around its hole", pierced, pierced.drop 1, []),
    ("an outline drawn into a plate", plate ++ [rectangle "b" 40 2 4 4, c], pierced ++ [c],
      ["a", "c"]),
    ("the ring around an island deleted", ring, ring.eraseIdx 1, ["a", "c"])]

/-- The checks of the changes of a hole, for picks of edges and of faces. -/
def pierce (check : Check) : IO Unit := do
  let some w := ways.head? | return
  for (what, old, l, stays) in holeChanges do
    let r : Res (Tally × Tally × Nat × Tally) := do
      let (_, picks) ← clicks w old 3
      let last := picks.filter fun p => stays.contains (p.2.getD "")
      return (← tried w old l 3 picks, ← tried w old l 3 last, last.length,
        ← triedFaces w old l 3 (← faceClicks w old 3))
    match r with
    | .error e => check s!"outlines, {what}" false e.why
    | .ok (t, kept, n, faces) =>
      check s!"outlines, {what}: no pick on another outline or side"
        (t.wrong.isEmpty && faces.wrong.isEmpty) s!"{t.wrong} {faces.wrong}"
      check s!"outlines, {what}: the picks of what has not changed stay" (kept.kept == n)
        s!"{kept.kept} of {n}"
  -- a round at the rim of the hole is not made at the outer rim instead
  let rim (l : List Drawn) : Res Solid := do
    feature ((← feature ((sketched l).extrude 0 3) "f").filletedOn [.edge "f.hole.b1" "f.top"]
      (1 / 4)) "r"
  check "outlines: a round at the rim of a hole" (rim pierced).isOk ""
  for (what, l) in [("wider than its plate", pierced.take 1 ++ [rectangle "b" (-2) (-2) 16 16]),
      ("without its plate", pierced.drop 1)] do
    check s!"outlines: a round at the rim of a hole {what} is refused" (!(rim l).isOk) ""

/-! ## The names -/

/-- The names of the faces of a sketch carried up in the feature `f`. -/
def names (s : Sketch) : Except String (List String) := do
  let s ← (feature (s.extrude 0 3) "f").mapError (·.why)
  let b ← (Brep.make s).mapError (·.why)
  return (b.faceNames s).flatten

/-- One check of the names of the faces over `s`, in any order. -/
def named (check : Check) (what : String) (s : Sketch) (want : List String) : IO Unit :=
  let l := names s
  check s!"outlines: the names of {what}"
    (match l with | .ok l => l.length == want.length && want.all l.contains | .error _ => false)
    s!"{repr l}"

/-- Two circles, each with the name and the centre on the first axis given. -/
def circles (l : List (String × Int)) : Sketch := sketch do
  for (n, x) in l do
    let c ← point ""
    let k ← circle n c
    fix c (Surd.ofRat x) 0
    radius k 1

/-- The checks of the names. -/
def naming (check : Check) : IO Unit := do
  let one : Drawn := { letter := "a", x := 0, y := 0, w := 9, h := 9 }
  let hole : Drawn := { letter := "k", round := true, x := 2, y := 2, w := 2, h := 2 }
  let sides := ["f.a1", "f.a2", "f.a3", "f.a4", "f.top", "f.bottom"]
  named check "one outline" (sketched [one]) sides
  named check "one outline with a hole" (sketched [one, hole]) ("f.hole.k1" :: sides)
  named check "an outline with a hole and a disc beside it"
    (sketched [one, hole, { hole with letter := "p", x := 20 }])
    (["a1", "a2", "a3", "a4", "top", "bottom"].map ("f.a1." ++ ·) ++
      ["f.a1.hole.k1.k1", "f.p1.p1", "f.p1.top", "f.p1.bottom"])
  named check "two circles, one with a name of digits alone" (circles [("7", 0), ("k.r", 5)])
    ["f.line7.7", "f.line7.top", "f.line7.bottom", "f.k_r.k_r", "f.k_r.top", "f.k_r.bottom"]
  named check "two circles, one called as the word for holes" (circles [("hole", 0), ("k", 5)])
    ["f.linehole.hole", "f.linehole.top", "f.linehole.bottom", "f.k.k", "f.k.top", "f.k.bottom"]
  -- two edges of one name, and one without a name, tell no outline apart
  for (what, l) in [("of one name", [("k", 0), ("k", 5)]),
      ("without a name", [("", 0), ("", 5)])] do
    let made : Res (List (Res EdgePick)) := do
      let s ← feature ((circles l).extrude 0 3) "f"
      let b ← Brep.make s
      return b.edgePicks s (List.range b.edges.length)
    match made with
    | .error e => check s!"outlines: two circles {what}" false e.why
    | .ok picks =>
      check s!"outlines: a click on an edge of two circles {what} gives no pick"
        (picks.length == 4 && picks.all fun p => !p.isOk) s!"{picks.length}"

/-! ## Random sketches -/

/-- The next of a row of numbers below `n`. -/
def draw (n : Nat) : StateM Nat Nat := modifyGet fun s =>
  let s := (s * 1103515245 + 12345) % 2147483648
  (s / 65536 % n, s)

/-- An outline with the letter `letter`, a large one in one of three times. -/
def outline (letter : String) (round : Bool) : StateM Nat Drawn := do
  let (x, y, w, h) := (← draw 14, ← draw 3, ← draw 3, ← draw 3)
  let more := if (← draw 3) == 0 then 8 else 0
  let start ← draw 4
  return { letter, round, start, x := 1 + x, y := y - 1,
           w := 2 * (w + 1) + more, h := 4 + h + more }

/-- A sketch of two to four outlines, with circles where `circles` allows them. -/
def random (circles : Bool) : StateM Nat (List Drawn) := do
  let n := 2 + (← draw 3)
  ["a", "b", "c", "d"].take n |>.mapM fun a => do outline a (circles && (← draw 4) == 0)

/-- One change of a sketch, and what it is. -/
def change (l : List Drawn) : StateM Nat (Nat × List Drawn) := do
  let i ← draw l.length
  let by_ : Int := (← draw 21) - 10
  match ← draw 6 with
  | 0 => return (0, l.modify i fun o => { o with x := max 1 (o.x + by_) })
  | 1 => return (0, l.modify i fun o =>
      { o with w := max 2 (o.w + 2 * (by_ / 2)), h := max 4 (o.h + by_) })
  | 2 => return (1, (l.drop i) ++ l.take i)
  | 3 => return (2, l.eraseIdx i)
  | 4 => return (3, l.modify i fun o => { o with start := (o.start + 1) % 4 })
  | _ => return (4, l.modify i fun o => { o with other := o.letter ++ "9" })

/-- What the changes are called. -/
def kinds : List String := ["moved or of another size", "another order", "one deleted",
  "drawn from another corner", "an edge renamed"]

/-- `wanted` sketches from the seed `seed`, each made in one of the ways `ws` and changed four
times; outlines that meet are drawn again, up to ten times as often. How many were parts, and what
became of their picks of edges and faces for each kind of change. -/
def campaign (ws : List Way) (circles : Bool) (seed wanted : Nat) : Nat × List Tally := Id.run do
  let mut state := seed
  let mut parts := 0
  let mut tallies : List Tally := kinds.map fun _ => {}
  for _ in [0:10 * wanted] do
    if parts == wanted then break
    let (l, s) := (random circles).run state
    state := s
    let some w := ws[parts % ws.length]? | continue
    let .ok (_, picks) := clicks w l 3 | continue
    let .ok faces := faceClicks w l 3 | continue
    parts := parts + 1
    for _ in [0:4] do
      let ((kind, l'), s) := (change l).run state
      state := s
      let .ok r := tried w l l' 3 picks | continue
      let .ok r' := triedFaces w l l' 3 faces | continue
      tallies := tallies.modify kind fun a => (a.and r).and r'
  return (parts, tallies)

/-- The checks of random sketches. -/
def randoms (check : Check) (wanted : Nat := 15) : IO Unit := do
  for (what, ws, circles) in [("carried up", ways, true), ("turned", turns, false)] do
    let (parts, l) := campaign ws circles 7 wanted
    check s!"outlines, random sketches {what}: enough of them are parts" (parts == wanted)
      s!"{parts} of {wanted}"
    for (t, kind) in l.zip kinds do
      check s!"outlines, random sketches {what}, {kind}: no pick on another outline"
        t.wrong.isEmpty s!"{t.wrong.length}: {t.wrong.take 3}"
      check s!"outlines, random sketches {what}, {kind}: picks stay" (t.kept > 0)
        s!"{t.kept} kept, {t.refused} refused"

/-- All checks of the module. -/
def run (check : Check) : IO Unit := do
  naming check
  single check
  pierce check
  randoms check

end LeanTests.SketchOutlines
