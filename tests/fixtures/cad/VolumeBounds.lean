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

open LeanKernel Solid CadView.Cad

/-- A block cut by a cone. -/
def roof : Solid :=
  block (vec 0 0 0) (vec 10 10 40) ∩ prim [(.cone (vec 5 5 30) (vec 0 0 (-1)) 1, false)] none

/-- A square post with a round notch along one edge. -/
def corner : Solid := block (vec 0 0 0) (vec 3 3 40) \ cylinder (vec 3 3 0) (vec 3 3 40) 3

/-- The roof with the post taken out: leancad reports a volume above the bounds it computes. -/
def roundedRoof : Solid := roof \ corner

-- a volume outside the bounds at the default depth: an error with both numbers, and no value
set_option cad.timeout 600000 in
#cad roundedRoof

-- the same solid at depth 4, where the bounds are too wide to show the error: its values
set_option cad.timeout 600000 in
set_option cad.boundsDepth 4 in
#cad roundedRoof

-- a negative volume, with the bounds of the recipe
set_option cad.timeout 600000 in
#cad roof ∩ corner

-- a negative volume of a recipe that gives no box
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
  | .ok .noBounds => "no bounds"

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
#eval contradictionText (.negative .area markedTwo none) 8 #[]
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

/-! ### Surfaces given by hand -/

-- kinds whose surfaces leancad does not check in full, or does not measure right however they are
-- cut (`CadView.Cad.surfaceKinds`): approximate, with the reason at the part

-- an ellipsoid whose semi-axes are not perpendicular to each other: leancad gives 4/3·π for 8/3·π
#cad prim [(.egg (vec 0 0 0) (vec 1 0 0) (vec 1 1 0) (vec 0 0 1), false)] none ∩
  block (vec (-3) (-3) (-3)) (vec 3 3 3)

-- a saddle cut by a plane: leancad gives 1.219581 for 1.225857
#cad prim [(.saddle (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 1), false)] none ∩
  block (vec 0 0 (-1)) (vec 1 1 (ratio 1 2))

-- a cone on both sides of its apex: leancad gives the area (5/4 + 3/4·√5)·π for (5/4 + 5/4·√5)·π
#cad prim [(.horn (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 2), false),
  (.plane (vec 0 0 1) 2, false), (.plane (vec 0 0 (-1)) 1, false)] none

-- the parallel of a ball: leancad gives 20/3·π for 32/3·π
#cad prim [(.husk (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 1) false 1, false)] none

-- a ball as a turned circle: leancad gives 0 for 4/3·π
#cad prim [(.spun (vec 0 0 0) (vec 0 0 1) ⟨1, 0, 1, 0, 0, -1⟩, false)] none

-- one of each other kind, measured right
#cad prim [(.tube (vec 0 0 0) (vec 1 0 0) (vec 1 1 0), false)] none ∩
  block (vec (-3) (-3) 0) (vec 3 3 1)
#cad prim [(.trough (vec 0 0 0) (vec 1 0 0) (vec 0 1 0), false)] none ∩
  block (vec (-2) 0 0) (vec 2 1 1)
#cad prim [(.wall (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) 1, false), (.plane (vec 1 0 0) 1, false),
  (.plane (vec 0 0 1) 1, false), (.plane (vec 0 0 (-1)) 0, false)] none
#cad prim [(.plate (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (ratio 1 2), false)] none
#cad prim [(.eave (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 1), false),
  (.plane (vec 0 0 1) (ratio 1 2), false), (.plane (vec 0 0 (-1)) 0, false)] none
#cad prim [(.lathe (vec 0 0 0) (vec 0 0 1) (2, 0) (-1, 0) (0, 1) 1, false),
  (.plane (vec 0 0 1) 2, false), (.plane (vec 0 0 (-1)) 2, false)] none

-- leancad does not measure a round along an ellipse here, so only the name is given
#cad let _ := Surf.bead (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 1) false; unitBlock

/-- An ellipsoid with skew semi-axes, given by hand. -/
def skewEgg : Solid := prim [(.egg (vec 0 0 0) (vec 1 0 0) (vec 1 1 0) (vec 0 0 1), false)] none

-- a surface in a definition: the warning at the use
#cad skewEgg ∩ block (vec (-3) (-3) (-3)) (vec 3 3 3)

/-- The same ellipsoid with a box given by hand. -/
def boxedEgg : Solid :=
  prim [(.egg (vec 0 0 0) (vec 1 0 0) (vec 1 1 0) (vec 0 0 1), false)]
    (some ⟨(-3, -3, -3), (3, 3, 3)⟩)

-- a box and a surface in one definition: both reasons in one warning
#cad boxedEgg

-- functions of leancad that make a surface of what they are given
#cad prim [((Surf.sphere (vec 0 0 0) 1).placed (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 1) 1 1,
  false)] none ∩ block (vec (-3) (-3) (-3)) (vec 3 3 3)

-- the ellipsoid slid by leancad: a volume outside its bounds, with the advice to check the surface
#cad slidEgg (vec 0 0 0) (vec 1 0 0) (vec 1 1 0) (vec 0 0 1) (vec 3 0 0)

-- a turned cubic with a negative volume, with the same advice
#cad prim [(.lathe (vec 0 0 0) (vec 0 0 1) (2, 0) (-1, 0) (0, 1) 0, false),
  (.plane (vec 0 0 1) 1, false), (.plane (vec 0 0 (-1)) 1, false)] none

-- the kinds that leancad checks and measures in full keep the label: a cone, a cylinder and a
-- sphere, a torus, and a quadric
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
def tipped (s : Solid) (cos sin : Surd) : Res Solid := s.turned cos sin
#cad tipped (block (vec 0 0 0) (vec 3 1 1)) (degrees 22.5).1 (degrees 22.5).2
