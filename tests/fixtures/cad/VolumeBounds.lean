/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# The reported volume against the bounds that leancad computes for its recipe

`#cad` compares the volume that leancad reports for a solid with the bounds that leancad computes
for its recipe (`LeanKernel.Solid.volumeBetween`) at the depth `cad.boundsDepth`. A volume outside
the bounds, and a negative volume or area, show an error and no value; a comparison that does not
decide, and a recipe that gives no box, show the values with a warning. A term that gives a part a
box by hand, or a surface of most kinds, is approximate, with a warning at the part that gives it.
-/

open LeanKernel Solid CadView.Cad set_option cad.bounds false

/-- A block cut by a cone. -/
def roof : Solid :=
  block (vec 0 0 0) (vec 10 10 40) ∩ prim [(.cone (vec 5 5 30) (vec 0 0 (-1)) 1, false)] none

/-- A square post with a round notch along one edge. -/
def corner : Solid := block (vec 0 0 0) (vec 3 3 40) \ cylinder (vec 3 3 0) (vec 3 3 40) 3

/-- The roof with the post taken out. -/
def roundedRoof : Solid := roof \ corner

-- a cone cut by a cylinder, whose volume lies within the bounds at the default depth: its values
set_option cad.timeout 600000 in
#cad roundedRoof

-- the same solid at depth 4, where the bounds are wider: the same values
set_option cad.timeout 600000 in
set_option cad.boundsDepth 4 in
#cad roundedRoof

-- the part of the post under the roof: its volume and that above add up to the roof's, 2617.402142
set_option cad.timeout 600000 in
#cad roof ∩ corner

-- the outside of a ball has no end and the kernel refuses it before measuring
#cad prim [(.sphere (vec 0 0 0) 1, true)] none

-- a ball whose box, given by hand, misses most of it: an error that says to check that box first
#cad prim [(.sphere (vec 0 0 0) 1, false)] (some ⟨(0, 0, 0), (1, 1, 1)⟩)

-- the outside of a ball given a box by hand: the error for a negative volume quotes the bounds made
-- from that box, and says to check it first
#cad prim [(.sphere (vec 0 0 0) 1, true)] (some ⟨(-2, -2, -2), (2, 2, 2)⟩)

/-- A plate of 4 by 2 by 1/2 with two round holes. -/
def plate : Solid :=
  cuts (block (vec 0 0 0) (vec 4 2 (1 / 2)))
    [cylinder (vec 1 1 (-1)) (vec 1 1 1) (1 / 4), cylinder (vec 3 1 (-1)) (vec 3 1 1) (1 / 4)]

-- within its bounds: its values
#cad plate

-- a ball that gives no box: its values, with a warning that they were not compared with bounds
#cad prim [(.sphere (vec 0 0 0) 1, false)] none

-- leancad's own constructors keep the label: a box that `moved` computes, and `prim … none` in a
-- definition
#cad (ball (vec 0 0 0) 1).moved (vec 5 0 0)

set_option cad.timeout 600000 in
#cad roof

/-! ### The comparison itself -/

/-- The outcome of a comparison with the bounds, in words. -/
def outcomeWords : Except Contradiction BoundsCheck → String
  | .error (.outside v lo hi) => s!"outside: {v.val} against [{lo}, {hi}]"
  | .error (.negative q v _) => s!"negative {q.words}: {v.val}"
  | .ok (.within lo hi) => s!"within [{lo}, {hi}]"
  | .ok (.undecided lo hi) => s!"undecided against [{lo}, {hi}]"
  | .ok .noBounds => "no bounds" | .ok .notCompared => "not compared"

/-- The comparison of the solid `s` at the depth `depth`, with its reported volume changed by
`change`, in words. -/
def compared (s : Solid) (change : Val → Val) (depth : Nat) : String :=
  match s.report with
  | .error e => s!"refused: {e.why}"
  | .ok r =>
    outcomeWords (compareWithBounds s (Measured.of { r with volume := change r.volume }) depth)

/-- The comparison of the solid `s` at the depth `depth`, with its reported area replaced by
`area`, in words. -/
def comparedArea (s : Solid) (area : Val) (depth : Nat) : String :=
  match s.report with
  | .error e => s!"refused: {e.why}"
  | .ok r => outcomeWords (compareWithBounds s (Measured.of { r with area := some area }) depth)

/-- The unit block. -/
def unitBlock : Solid := block (vec 0 0 0) (vec 1 1 1)

-- the unit block's volume raised by 10⁻³⁰ lies outside its bounds in exact arithmetic (in floating
-- point, 1 + 10⁻³⁰ is 1)
#eval compared unitBlock (· + Val.ofSurd (Surd.ofRat (1 / 10 ^ 30))) 8

-- the unit block's volume as it is lies within them
#eval compared unitBlock id 8

/-- The lower bound that leancad computes for the volume of the unit block at depth 8. -/
def unitLo : Rat := 1099511627767 / 1099511627776

-- a volume 10⁻³⁰ below the lower bound lies outside the bounds in exact arithmetic (in floating
-- point, it is the lower bound)
#eval compared unitBlock (fun _ => Val.ofSurd (Surd.ofRat (unitLo - 1 / 10 ^ 30))) 8

-- a volume equal to the lower bound lies within them
#eval compared unitBlock (fun _ => Val.ofSurd (Surd.ofRat unitLo)) 8

-- a negative area with a volume within the bounds: a contradiction, which needs no bounds
#eval comparedArea unitBlock (Val.ofSurd (Surd.ofRat (-1))) 8

/-- The value 2 with texts that are not its own, to show which texts a message reads. -/
def markedTwo : Enclosed :=
  { Enclosed.of (Val.ofSurd (Surd.ofRat 2)) with
    decimal := some "the decimal computed with the value"
    form := "the form computed with the value" }

-- the messages read the texts computed with the value in the task, and compute nothing from it
#eval contradictionText (.outside markedTwo 0 1) 8 #[]
#eval contradictionText (.negative .area markedTwo none) 8 #[] #[``Surf.lathe]
#eval valueText .exact markedTwo

/-- A value equal to zero, `acos (1/3)·acos (1/5) - acos (1/5)·acos (1/3)`, written so that no sign
that leancad computes decides it. -/
def hiddenZero : Val :=
  ⟨[(⟨0, [Surd.ofRat (1 / 3), Surd.ofRat (1 / 5)], []⟩, 1),
    (⟨0, [Surd.ofRat (1 / 5), Surd.ofRat (1 / 3)], []⟩, -1)]⟩

-- a volume whose place against the upper bound is not decided: no contradiction, and the warning
#eval compared unitBlock (· + hiddenZero) 8
#eval match unitBlock.report with
  | .ok r =>
    let m := Measured.of { r with volume := r.volume + hiddenZero }
    match compareWithBounds unitBlock m 8 with
    | .ok check => boundsWarning? check 8
    | .error _ => none
  | .error _ => none

-- at the largest depth, the warning says that #cad accepts no greater depth
#eval boundsWarning? (.undecided 0 1) maxBoundsDepth

/-! ### Boxes given by hand -/

-- the unit block given the box from (100, 100, 100) to (101, 101, 101)
#cad prim [(.plane (vec 1 0 0) 1, false), (.plane (vec 0 1 0) 1, false),
    (.plane (vec 0 0 1) 1, false), (.plane (vec (-1) 0 0) 0, false),
    (.plane (vec 0 (-1) 0) 0, false), (.plane (vec 0 0 (-1)) 0, false)]
  (some ⟨(100, 100, 100), (101, 101, 101)⟩)

-- a cylinder with one end, given the flat box of its end, cut with a block
#cad prim [(.cyl (vec 0 0 0) (vec 0 0 1) 1, false), (.plane (vec 0 0 (-1)) 0, false)]
    (some ⟨(-1, -1, 0), (1, 1, 0)⟩) ∩ block (vec (-5) (-5) 0) (vec 5 5 10)

-- the unit block mapped with a function that gives every part a box far from it
#cad (block (vec 0 0 0) (vec 1 1 1)).mapped (fun s => .ok (s, false))
  (fun _ => ⟨(100, 100, 100), (101, 101, 101)⟩)

/-- The six planes of the unit block. -/
def unitSides : List (Surf × Bool) :=
  [(.plane (vec 1 0 0) 1, false), (.plane (vec 0 1 0) 1, false), (.plane (vec 0 0 1) 1, false),
    (.plane (vec (-1) 0 0) 0, false), (.plane (vec 0 (-1) 0) 0, false),
    (.plane (vec 0 0 (-1)) 0, false)]

/-- A ball given a box by hand that holds it. -/
def handBall : Solid := prim [(.sphere (vec 0 0 0) 1, false)] (some ⟨(-1, -1, -1), (1, 1, 1)⟩)

-- a box given by hand in a definition, even one that holds its part: approximate, at the use
#cad handBall ∪ block (vec 5 5 5) (vec 6 6 6)

/-- The unit block's box. -/
abbrev unitBox : Option Box := some ⟨(0, 0, 0), (1, 1, 1)⟩

-- a box given through a name
#cad prim unitSides unitBox

-- a box given through a `let`
#cad let b : Option Box := some ⟨(0, 0, 0), (1, 1, 1)⟩; prim unitSides b

/-- A solid with the box `b`. -/
def withBox (b : Box) : Solid := prim unitSides (some b)

-- a box given to a function of the file
#cad withBox ⟨(0, 0, 0), (1, 1, 1)⟩

-- `prim` passed on as a function
#cad (fun (f : List (Surf × Bool) → Option Box → Solid) =>
    f unitSides (some ⟨(0, 0, 0), (1, 1, 1)⟩))
  Solid.prim

/-- The unit block as a number. -/
instance unitBlockOne : OfNat Solid 1 := ⟨prim unitSides (some ⟨(0, 0, 0), (1, 1, 1)⟩)⟩

-- a box given in an instance
#cad (1 : Solid)

-- the same sides with no box keep the label
#cad prim unitSides none

/-- True for a solid made by `prim`: a pattern on `prim` gives no part a box. -/
def isPrim : Solid → Bool
  | .prim .. => true
  | _ => false

-- a term that takes a solid apart with a pattern on `prim` keeps the label
#cad if isPrim unitBlock then unitBlock else ball (vec 0 0 0) 1

/-- True for a solid made by `prim` with a box: a pattern that names a constructor in a field. -/
def hasBox : Solid → Bool
  | .prim _ (some _) => true
  | _ => false

/-- True for a solid made by `prim` with no box. -/
def noBoxGiven : Solid → Bool
  | .prim _ none => true
  | _ => false

/-- The solid itself, named by a pattern on `prim` with a box. -/
def samePart : Solid → Solid
  | x@(.prim _ (some _)) => x
  | x => x

/-- True for two solids made by `prim`. -/
def bothPrim : Solid → Solid → Bool
  | .prim .., .prim .. => true
  | _, _ => false

/-- True for a solid made by `prim` with a box, matched with a name for the equation. -/
def hasBoxEq (t : Solid) : Bool :=
  match _h : t with
  | .prim _ (some _) => true
  | _ => false

-- patterns that rebuild the solid or name a constructor in a field keep the label too: the
-- definitions that Lean makes for a match only pass on what the solid already holds
#cad if hasBox unitBlock then unitBlock else ball (vec 0 0 0) 1
#cad if noBoxGiven unitBlock then ball (vec 0 0 0) 1 else unitBlock
#cad samePart unitBlock
#cad if bothPrim unitBlock unitBlock then unitBlock else ball (vec 0 0 0) 1
#cad if hasBoxEq unitBlock then unitBlock else ball (vec 0 0 0) 1

-- a box given by hand in one part of a union: the warning at that part only; the other part gives
-- no box, so leancad computes no bounds for the whole recipe
#cad prim unitSides none ∪ prim unitSides (some ⟨(0, 0, 0), (1, 1, 1)⟩)

-- a block beside a ball that gives no box: leancad computes no bounds for the union
#cad block (vec 0 0 0) (vec 1 1 1) ∪ prim [(.sphere (vec 5 5 5) 1, false)] none

-- a box given by hand whose lower corner lies above its upper one holds no point: no bounds
#cad prim unitSides (some ⟨(1, 1, 1), (0, 0, 0)⟩)

/-! ### The depth of the bounds -/

-- the largest depth that #cad accepts
set_option cad.boundsDepth 16 in
#cad unitBlock

-- a greater depth is refused before anything is computed
set_option cad.boundsDepth 17 in
#cad unitBlock

-- Exercise the negative-volume comparison without a supplied box. The kernel refuses
-- the exterior before measuring it. Supply the negated report of the interior here.
#eval match (ball (vec 0 0 0) 1).report with
  | .error e => e.why
  | .ok r =>
    let exterior := prim [(.sphere (vec 0 0 0) 1, true)] none
    match compareWithBounds exterior (Measured.of { r with volume := -r.volume }) 8 with
    | .error (.negative .volume v none) => contradictionText (.negative .volume v none) 8 #[]
    | _ => "expected a negative volume with no bounds"

/-! ### Surfaces given by hand -/

/-- The cube [-3, 3]³, which gives a recipe a box. -/
def room : Solid := block (vec (-3) (-3) (-3)) (vec 3 3 3)

-- kinds whose surfaces leancad does not check in full, or is not known to measure right however
-- they are cut (`CadView.Cad.surfaceKinds`): approximate, with the reason at the part

-- an ellipsoid: whole, lying aslant, one half of it, and slid by leancad
#cad prim [(.egg (vec 0 0 0) (vec 1 0 0) (vec 0 2 0) (vec 0 0 3), false)] none ∩ room
#cad prim [(.egg (vec 0 0 0) (vec (ratio 1 2) 1 1) (vec 2 1 (-2)) (vec 6 (-6) 3), false)] none ∩
  block (vec (-9) (-9) (-9)) (vec 9 9 9)
#cad prim [(.egg (vec 0 0 0) (vec 1 0 0) (vec 0 2 0) (vec 0 0 3), false),
  (.plane (vec 1 1 1) 0, false)] none ∩ block (vec (-4) (-4) (-4)) (vec 4 4 4)
#cad slidEgg (vec 0 0 0) (vec 1 0 0) (vec 0 2 0) (vec 0 0 3) (vec 1 1 1)

-- two caps of an ellipsoid beside a larger solid, which leancad refuses to measure
#cad block (vec (-4) (-4) (-1)) (vec 4 4 1) ∪
  prim [(.egg (vec 0 0 0) (vec 1 0 0) (vec 0 2 0) (vec 0 0 3), false)] none ∩ room

-- a saddle cut by a plane
#cad prim [(.saddle (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 1), false)] none ∩
  block (vec 0 0 (-1)) (vec 1 1 (ratio 1 2))

-- a cone on both sides of its apex, of area (5/4 + 5/4·√5)·π
#cad prim [(.horn (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 2), false)] none ∩
  block (vec (-3) (-3) (-1)) (vec 3 3 2)

-- the parallel of a ball
#cad prim [(.husk (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 1) false 1, false)] none ∩ room

-- one of each other kind, measured right
#cad prim [(.tube (vec 0 0 0) (vec 1 0 0) (vec 1 1 0), false)] none ∩
  block (vec (-3) (-3) 0) (vec 3 3 1)
#cad prim [(.trough (vec 0 0 0) (vec 1 0 0) (vec 0 1 0), false)] none ∩
  block (vec (-2) 0 0) (vec 2 1 1)
#cad prim [(.wall (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) 1, false)] none ∩
  block (vec (-1) (-3) 0) (vec 1 3 1)
#cad prim [(.plate (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (ratio 1 2), false)] none ∩ room
#cad prim [(.spun (vec 0 0 0) (vec 0 0 1) ⟨4, 0, 1, -16, 0, 15⟩, false)] none
#cad prim [(.lathe (vec 0 0 0) (vec 0 0 1) (2, 0) (-1, 0) (0, 1) 1, false),
  (.plane (vec 0 0 1) 2, false), (.plane (vec 0 0 (-1)) 2, false)] none

-- a slope round an ellipse, given by hand: leancad does not measure this one, whose edges are
-- circles, and the label asks only whether the term gives such a surface, so the solid here is the
-- unit block
#cad let _ := Surf.eave (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 1); unitBlock

-- leancad does not measure a round along an ellipse here, so only the name is given
#cad let _ := Surf.bead (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 1) false; unitBlock

/-- The parallel of an elliptic plate, given by hand. -/
def handPlate : Solid :=
  prim [(.plate (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (ratio 1 2), false)] none

-- a surface in a definition: the warning at the use
#cad handPlate ∩ room

/-- The same parallel with a box given by hand. -/
def boxedPlate : Solid :=
  prim [(.plate (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (ratio 1 2), false)]
    (some ⟨(-3, -3, -3), (3, 3, 3)⟩)

-- a box and a surface in one definition: both reasons in one warning
#cad boxedPlate

-- functions of leancad that make a surface of what they are given
#cad prim [((Surf.sphere (vec 0 0 0) 1).placed (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 1) 1 1,
  false)] none ∩ room

-- a slope round an ellipse whose semi-axes are not perpendicular to each other, which is no
-- surface of its kind: refused
#cad prim [(.eave (vec 0 0 0) (vec 1 0 0) (vec 1 1 0) (vec 0 0 1), false),
  (.plane (vec 0 0 1) (ratio 1 4), false), (.plane (vec 0 0 (-1)) 0, false)]
    (some ⟨(-3, -3, 0), (3, 3, 1)⟩)

-- a volume outside the bounds in a term that gives a surface by hand: the advice to check it
#cad let _ := Surf.bead (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 1) false
  prim [(.sphere (vec 0 0 0) 1, false)] (some ⟨(0, 0, 0), (1, 1, 1)⟩)

-- a turned cubic whose edge at the rim comes to a point: its volume, 142/35·π, and no area
#cad prim [(.lathe (vec 0 0 0) (vec 0 0 1) (2, 0) (-1, 0) (0, 1) 0, false),
  (.plane (vec 0 0 1) 1, false), (.plane (vec 0 0 (-1)) 1, false)] none

-- the kinds that leancad's own constructors make from the same numbers keep the label: a cone, a
-- cylinder and a sphere, a torus, and a quadric
#cad (prim [(.cone (vec 0 0 0) (vec 0 0 1) 1, false), (.plane (vec 0 0 1) 1, false)] none ∪
    prim [(.cyl (vec 3 0 0) (vec 0 0 1) 1, false), (.plane (vec 0 0 1) 1, false),
      (.plane (vec 0 0 (-1)) 0, false)] none ∪
    prim [(.sphere (vec 6 0 0) 1, false)] none) ∩
  block (vec (-2) (-2) (-2)) (vec 8 2 2)
#cad prim [(.torus (vec 0 0 0) (vec 0 0 1) 2 1, false)] none
#cad prim [(.quad (vec 0 0 0) (vec 0 0 1) 1 0 1, false)] none ∩
  block (vec (-2) (-2) (-1)) (vec 2 2 1)

-- so do the solids that leancad's own constructors make of the other kinds
#cad ellipticCylinder 2 1 0 1

/-- True for an ellipsoid: a pattern on a surface gives the recipe none. -/
def isEgg : Surf → Bool
  | .egg .. => true
  | _ => false

-- and a term that takes a surface apart
#cad if isEgg (.sphere (vec 0 0 0) 1) then ball (vec 0 0 0) 1 else unitBlock

/-! ### Surfaces that leancad refuses -/

-- numbers that are not those of a surface of its kind: semi-axes that are not perpendicular to each
-- other, in a part, in a definition of leancad and in the parallels of an ellipse and of a plate, a
-- plate's shorter semi-axis first, and a circle turned about its own axis
#cad prim [(.egg (vec 0 0 0) (vec 1 0 0) (vec 1 1 0) (vec 0 0 1), false)] none ∩ room
#cad slidEgg (vec 0 0 0) (vec 1 0 0) (vec 1 1 0) (vec 0 0 1) (vec 3 0 0)
#cad prim [(.husk (vec 0 0 0) (vec 1 0 0) (vec 1 1 0) (vec 0 0 2) true 1, false)] none ∩ room
#cad prim [(.plate (vec 0 0 0) (vec 1 0 0) (vec 1 1 0) (ratio 1 2), false)] none ∩ room
#cad prim [(.plate (vec 0 0 0) (vec 1 0 0) (vec 0 2 0) (ratio 1 2), false)] none ∩ room
#cad prim [(.spun (vec 0 0 0) (vec 0 0 1) ⟨1, 0, 1, 0, 0, -1⟩, false)] none ∩ room

-- a turned conic whose face reaches the axis that the conic crosses, or whose curve goes past the
-- axis: a filled curve, a hollow under two of them, a curve through the axis, one with a weight
-- below zero, and the surface of a curve in a part of its own
#cad revolvePath (0, 0) [.bend (3, 1) 1 (0, 2), .to (0, 0)]
#cad revolvePath (0, -1) [.to (2, -1), .to (2, 3), .to (0, 3), .to (0, 2),
  .bend (1, 1) 1 (0, 0), .to (0, -1)]
#cad revolvePath (0, -1) [.to (2, -1), .to (2, 3), .to (0, 3), .to (0, 2),
  .bend (1, 1) (ratio 1 4) (0, 0), .to (0, -1)]
#cad revolvePath (1, 0) [.bend (-3, 1) 1 (1, 2), .to (1, 0)]
#cad revolvePath (0, 0) [.bend (3, 1) (-1) (0, 2), .to (0, 0)]
#cad do match ← revolvePath (1, 0) [.bend (3, 1) (ratio 1 4) (1, 2), .to (1, 0)] with
  | .prim (x :: _) _ => return prim [x] none
  | s => return s

/-! ### Surfaces taken out of a solid -/

/-- The first surface of `s` for which `p` holds, in a part of its own with the sides `cut`. -/
def alone (s : Res Solid) (p : Surf → Bool) (cut : List (Surf × Bool)) : Res Solid := do
  let some x := (← s).surfsOf.find? p | refuse .invalid "no such surface"
  return prim ((x, false) :: cut) none

/-- The sides of the slab where `z` is from `a` to `b`. -/
def between (a b : Surd) : List (Surf × Bool) :=
  [(.plane (vec 0 0 1) b, false), (.plane (vec 0 0 (-1)) (-a), false)]

/-- True for an elliptic cylinder. -/
def isTube : Surf → Bool
  | .tube .. => true
  | _ => false

/-- True for a parabolic cylinder. -/
def isTrough : Surf → Bool
  | .trough .. => true
  | _ => false

/-- True for a turned conic. -/
def isSpun : Surf → Bool
  | .spun .. => true
  | _ => false

-- the surfaces that leancad's own constructors make keep the label in a part of their own, cut in
-- another way, and are measured right there: an elliptic cylinder under a slanted plane and beside
-- one along it, a parabolic cylinder beside a plane along it, an ellipse turned about an axis that
-- it does not cross, whole and below a plane, one that it crosses, cut before it does; an ellipsoid
-- that `slidEgg` made is approximate
#cad alone (.ok (ellipticCylinder 2 1 0 1)) isTube
  [(.plane (vec (-1) 0 2) 4, false), (.plane (vec 0 0 (-1)) 0, false)]
#cad alone (.ok (ellipticCylinder 2 1 0 1)) isTube ((.plane (vec 1 0 0) 1, false) :: between 0 1)
#cad return (← alone (.ok (parabolic (-1, 1) (0, -1) (1, 1))) isTrough
  [(.plane (vec (-1) 2 0) 2, false)]) ∩ block (vec (-3) (-3) 0) (vec 3 3 1)
#cad alone (revolvePath (1, 0) [.to (2, 0), .bend (3, 0) (ratio 1 2) (3, 2), .to (1, 2),
  .to (1, 0)]) isSpun []
#cad alone (revolvePath (1, 0) [.to (2, 0), .bend (3, 0) (ratio 1 2) (3, 2), .to (1, 2),
  .to (1, 0)]) isSpun (between (-1) 1)
#cad alone (revolvePath (1, 0) [.bend (3, 1) (ratio 1 4) (1, 2), .to (1, 0)]) isSpun
  (between (ratio 1 2) 2)
#cad alone (slidEgg (vec 0 0 0) (vec 1 0 0) (vec 0 2 0) (vec 0 0 3) (vec 1 1 1)) isEgg []

/-! ### Bounds that are longer than a report holds -/

/-- A cylinder about a slanted line. -/
def slanted : Solid := cylinder (vec 0 0 0) (vec 1 2 3) 1

-- parts that lie aslant keep the label: a cylinder, a frustum, and a cylinder turned by an angle
-- whose cosine and sine are square roots
#cad slanted
#cad frustum (vec 0 0 0) (vec 1 2 3) 2 1
#cad (cylinder (vec 0 0 0) (vec 2 0 0) 1).turned (degrees 45).1 (degrees 45).2

/-- True if each number of the bounds `lo` and `hi` has at most 4096 bits, as many as a report
holds. -/
def fits (lo hi : Rat) : Bool :=
  [lo.num.natAbs, lo.den, hi.num.natAbs, hi.den].all (· < 2 ^ 4096)

-- leancad's own bounds on the slanted cylinder are longer; its outcome holds them rounded outward,
-- so a report holds it
#eval (slanted.volumeBetween 8).map fun (lo, hi) => fits lo hi
#eval (Measure.comparable? (measureSolid 8 slanted)).isSome

-- outward: the lower bound down and the upper bound up, each by less than one unit of the last place
#eval outward 2 (-3 / 8) (3 / 8)
#eval outward 2 (-1 / 4) (3 / 4)
#eval (slanted.volumeBetween 8).map fun (lo, hi) =>
  let (a, b) := outward 64 lo hi
  decide (a ≤ lo ∧ lo < a + 1 / 2 ^ 64 ∧ hi ≤ b ∧ b < hi + 1 / 2 ^ 64)

/-- The comparison of the slanted cylinder with its volume replaced by `v`: when `v` contradicts the
bounds, whether it lies outside those that the outcome names, and whether a report holds these. -/
def outsideNamed (v : Rat) : Option (Bool × Bool) :=
  match slanted.report with
  | .error _ => none
  | .ok r =>
    let m := Measured.of { r with volume := Val.ofSurd (Surd.ofRat v) }
    match compareWithBounds slanted m 8 with
    | .error (.outside _ lo hi) => some (v < lo || hi < v, fits lo hi)
    | _ => none

-- a volume 2⁻¹⁰⁰ outside leancad's own bounds, less than they are rounded by at first, lies outside
-- the bounds that the outcome names too; one of the bounds themselves does not
#eval (slanted.volumeBetween 8).bind fun (lo, _) => outsideNamed (lo - 1 / 2 ^ 100)
#eval (slanted.volumeBetween 8).bind fun (_, hi) => outsideNamed (hi + 1 / 2 ^ 100)
#eval (slanted.volumeBetween 8).bind fun (lo, _) => outsideNamed lo

-- a recipe that Lean does not confirm, with an angle that leancad marks exact: the warning says
-- that the mark could not be confirmed, not that `degrees` rounds the angle
opaque turns : Nat := 1 -- the compiled code has its value, Lean's kernel does not
def tipped (s : Solid) (cos sin : Surd) : Res Solid := if turns = 1 then s.turned cos sin else .ok s
#cad tipped (block (vec 0 0 0) (vec 3 1 1)) (degrees 22.5).1 (degrees 22.5).2

-- A command that waits no time (`cad.timeout 0`) shows the result that the same command with bounds
-- has left in the memo; one for another solid, or with another value of a definition, has none:
-- it shows no value, or one that was ready at once, with the weak label.
open Lean Elab Command in
run_cmd do
  let run := fun (ms : Nat) (t : Term) => do
    let before := (← get).messages
    modify ({ · with messages := {} })
    withScope (fun s => { s with
        opts := cad.bounds.set (cad.timeout.set s.opts ms) true }) do
      elabCommand (← `(command| #cad $t))
    let said ← (← get).messages.toList.mapM (·.data.toString)
    modify ({ · with messages := before })
    return said
  let shows := fun (said : List String) (v : String) =>
    said.any fun t => t.startsWith s!"volume {v}" || t.startsWith s!"volume about {v}."
  let late := fun (said : List String) (kept : String) => !shows said kept &&
    said.any fun t => t.contains "has not finished" || t.contains "could not confirm within"
  let first ← run 600000 (← `(block (vec 0 0 0) (vec 2 3 41)))
  unless shows first "246" do throwError "the first command: {first}"
  let again ← run 0 (← `(block (vec 0 0 0) (vec 2 3 41)))
  unless shows again "246" do throwError "the same command without waiting: {again}"
  let other ← run 0 (← `(block (vec 0 0 0) (vec 2 3 43)))
  unless late other "246" do throwError "another solid without waiting: {other}"
  -- one name with two values, each in a state of its own
  for (n, v, kept) in [(47, "282", "246"), (53, "318", "282")] do
    let state ← get
    elabCommand (← `(command| def memoHeight : Rat := $(quote n)))
    let t ← `(block (vec 0 0 0) (vec 2 3 (Surd.ofRat memoHeight)))
    let before ← run 0 t
    unless late before kept do throwError "memoHeight = {n}, before its value is there: {before}"
    let value ← run 600000 t
    unless shows value v do throwError "memoHeight = {n}: {value}"
    let after ← run 0 t
    unless shows after v do throwError "memoHeight = {n}, without waiting: {after}"
    set state

/-- A ring and a ball without a box: `LeanKernel.Solid.volumeBetween` has no bounds for it, and
close ones by `LeanKernel.Solid.volumeWithin` take long. -/
def slow : Solid := ring (vec 0 0 0) (vec 0 0 1) 3 1 ∪
  prim [(.sphere (vec 23 3 3) 16, false)] none

-- Bounds that the time limit cuts short can be so wide that they hold a wrong volume, and do not
-- take the place of the comparison: here its warning shows that it was made.
open Lean Elab Command in
run_cmd do
  -- the whole numbers before and after the sign of the printed bounds
  let whole := fun (t : String) => ((t.takeWhile Char.isDigit).toString.toNat?).getD 0
  let run := fun (ms : Nat) => do
    let before := (← get).messages
    modify ({ · with messages := {} })
    withScope (fun s => { s with
        opts := cad.bounds.set (cad.timeout.set s.opts ms) true }) do
      elabCommand (← `(command| #cad slow))
    let said ← (← get).messages.toList.mapM (·.data.toString)
    modify ({ · with messages := before })
    return said
  for ms in [100, 200, 400, 800, 1600, 3200, 6400, 12800] do
    let mut said ← run ms
    -- the editor shows the value first; the bounds are there when their time is over
    if said.any (·.contains "are being computed") then
      IO.sleep (ms + 1000).toUInt32
      said ← run ms
    let some text := said.find? fun t => (t.splitOn "\n").any (·.startsWith "area ") | continue
    -- the bounds stand beside the value, or in its place once Lean has checked them
    let shown := if (text.splitOn "confirmed: ").length == 2 then
      (text.splitOn "confirmed: ").getD 1 "" else (text.dropPrefix "volume ").toString
    let [x, y] := shown.splitOn " ± " | continue
    if whole y * 50 > whole x then
      unless said.any fun t => (t.splitOn "was not compared with bounds:").length == 2 do
        throwError "with a limit of {ms} ms: {said}"
      return
  throwError "no limit gave wide bounds"
