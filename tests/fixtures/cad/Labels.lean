/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView

/-!
# Values, labels, refusals and links of `#cad`

What a user sees for each kind of solid: an exact closed form, approximate values with the reason
at the part that made them so, a refusal at the refused part (in a term over several lines, after
text that is not ASCII), a failure of the boundary at the whole term, an operation's result, and
theorems linked to a solid or refused by the link check.
-/
set_option cad.timeout 600000 -- so that no message depends on how long leancad takes
open LeanKernel Solid set_option cad.bounds false

/-- The unit cube with a ball of radius 1 about its corner. -/
def cubeAndBall : Solid := block (vec 0 0 0) (vec 1 1 1) ∪ ball (vec 0 0 0) 1

#cad cubeAndBall

-- Ünïcödé text, 𝔸𝔹, before the refused part on the next line
#cad block (vec 0 0 0) (vec 2 2 2) \
  (ball (vec 1 1 1) (1 / 2) ∪ /- 𝔸 -/ cylinder (vec 0 0 0) (vec 0 0 0) 1)

/-- A part with a ball of no radius inside its definition. -/
def badPart : Solid := block (vec 0 0 0) (vec 1 1 1) ∪ ball (vec 0 0 0) 0

#cad badPart ∩ block (vec 0 0 0) (vec 1 1 1)

#cad frustum (vec 0 0 (-2)) (vec 0 0 2) 1 (1 / 2) ∪
  frustum (vec (-2) (1 / 4) 0) (vec 2 (1 / 4) 0) 1 (1 / 2)

#cad (block (vec 0 0 0) (vec 1 1 1)).moved (vec 1 0 0)

/-- Two rings, each through the hole of the other. -/
def rings : Solid :=
  ring (vec 0 0 0) (vec 0 0 1) 2 (1 / 2) ∪ ring (vec 2 0 0) (vec 0 1 0) 2 (1 / 2)

#cad rings

#cad (2 : Nat)

@[cad_proves cubeAndBall]
theorem cubeAndBall_holds_corner : cubeAndBall.holds (vec 1 1 1) = true := by
  decide +kernel

@[cad_proves cubeAndBall]
theorem cubeAndBall_unproved : cubeAndBall.holds (vec 2 2 2) = true := by
  sorry

@[cad_proves cubeAndBall]
theorem cubeAndBall_compiled : cubeAndBall.holds (vec 0 0 0) = true := by
  native_decide

@[cad_proves cubeAndBall]
theorem not_about_it : (1 : Nat) + 1 = 2 := rfl

@[cad_proves cubeAndBall]
theorem about_the_rings : rings = rings := rfl

@[cad_proves cubeAndBall]
def notATheorem : Nat := 1

#cad cubeAndBall

open Lean in
#eval show CoreM Unit from do
  let text := (← getFileMap).source.toUTF8
  let env ← getEnv
  for r in CadView.Cad.records env do
    let term := String.fromUTF8! (text.extract r.start r.stop)
    IO.println s!"record: {term.length} characters, result {r.result}, held {env.contains r.decl}"

/-!
The label comes from leancad's mark on the boundary, and the signs of floating point that the
boundary shows say where: an edge whose ends leancad knows only approximately (one warning on a part
of the term, one on the whole), and a pair of surfaces whose crossing leancad traces (on the part
that holds them). A curve split at points on two surfaces only is exact by leancad's mark, and so
are its values. Tube crossings come next: leancad builds them but does not measure a solid that has
them, so their check is shown on the boundary itself; where the solid is part of a larger term,
leancad's reason names the ring, and the part that makes the ring has an error too. Then a term that
reaches more constants than the scan looks through. Last, a boundary that leancad marks exact with
an edge whose ends it knows only approximately: the certain signs of floating point keep it inexact.
-/

-- the ends of the edges where the cylinder meets each ball are known only approximately
#cad cylinder (vec 0 0 (-3)) (vec 0 0 3) 1 ∩ ball (vec (1 / 2) 0 0) 1 ∩ ball (vec 0 (1 / 2) 0) 1

-- the curve where the ball meets the cylinder is split at points on these two surfaces only, which
-- leancad finds exactly
#cad ball (vec (1 / 2) 0 0) 1 ∩ cylinder (vec 0 0 (-3)) (vec 0 0 3) 1

#cad block (vec 5 5 5) (vec 6 6 6) ∪ rings

/-- A ring cut by an inclined plane through its centre: edges around the tube. -/
def cutRing : Solid := ring (vec 0 0 0) (vec 0 0 1) 2 (1 / 2) ∩ halfSpace (vec 1 0 1) 0

#cad cutRing

#cad block (vec 5 5 5) (vec 6 6 6) ∪
  (ring (vec 0 0 0) (vec 0 0 1) 2 (1 / 2) ∩ halfSpace (vec 1 0 1) 0)

open CadView.Cad in
#eval match Brep.make cutRing with
  | .ok b => (kernelWord b).inexact.toList.map fun
    | Inexact.traced .. => "traced" | Inexact.tips .. => "tips" | Inexact.tracer .. => "tracer"
    | .vertex .. => "vertex" | .tube .. => "tube" | .saddle .. => "saddle"
  | .error e => [e.why]

set_option cad.scanBudget 3 in
#cad cubeAndBall

-- the certain signs keep the word inexact, against a kernel whose mark misses such an edge
/-- A boundary that leancad marks exact, with an edge whose ends it knows only approximately. -/
def markedExact : Brep where
  surfs := []
  whole := []
  exactness := .exact
  edges := [{ curve := .line (vec 0 0 0) (vec 1 0 0), ends := none, uses := [],
              tips := some (vec 0 0 0, vec 1 0 0) }]

open CadView.Cad in
#eval (kernelWord markedExact).exact

-- Only an occurrence outside plate = plate counts. Read the statement even when a link passes.
/-- A plate with a corner at the origin. -/
def plate : Solid := block (vec 0 0 0) (vec 4 2 1)

/-- A different solid that contains the origin. -/
def other : Solid := ball (vec 0 0 0) 1

@[cad_proves plate]
theorem plate_is_plate : plate = plate := rfl

@[cad_proves plate]
theorem plate_or_true : plate.holds (vec 100 100 100) = true ∨ True := .inr trivial

@[cad_proves plate]
theorem about_other : other.holds (vec 0 0 0) = true ∧ plate = plate := by
  exact ⟨by decide +kernel, rfl⟩

@[cad_proves plate]
theorem plate_corner : plate = plate ∧ plate.holds (vec 0 0 0) = true :=
  ⟨rfl, by decide +kernel⟩

@[cad_proves plate]
theorem plate_points :
    plate.holds (vec 0 0 0) = true ∨ plate.holds (vec 1 0 0) = true ∨
    plate.holds (vec 2 0 0) = true ∨ plate.holds (vec 3 0 0) = true ∨
    plate.holds (vec 4 0 0) = true ∨ plate.holds (vec 4 1 0) = true ∨
    plate.holds (vec 4 2 0) = true ∨ plate.holds (vec 4 2 1) = true ∨
    plate.holds (vec 3 2 1) = true ∨ plate.holds (vec 2 2 1) = true :=
  .inl (by decide +kernel)

#cad plate

-- Check the tracer independently of the parameterized curves of a plane cutting a ring.
open CadView.Cad in
#eval match Brep.make
    (cylinder (vec (-1) (-4) 1) (vec 0 6 1) 3 ∪ ring (vec (-2) 2 1) (vec 0 1 0) 4 2) with
  | .ok b =>
    let w := kernelWord b
    (!w.exact, w.inexact.any (· matches .traced ..), w.inexact.any (· matches .tracer ..))
  | .error _ => (false, false, false)

-- A coefficient of one nested root keeps its brackets with the sign inside them, in the last term
-- and in the first. The sign of a coefficient without a nested root is the sign of its term.
#cad block (vec 0 0 0) (vec 3 3 3) \
  (cylinder (vec 1.5 1.5 (-1)) (vec 1.5 1.5 4) 1 ∩ halfSpace (vec 0 0 1) (degrees 22.5).1)

#cad cylinder (vec 0 0 0) (vec 0 0 1) 1 ∩ halfSpace (vec (-1) 0 0) (-(degrees 18).1)

-- Numbers that are all rational give such coefficients too: a hole beside the centre of a ball, with
-- integrals, and a cone cut beside its axis, with a logarithm.
#cad ball (vec 0 0 0) 2 \
  cylinder (vec (1 / 2) (1 / 2) (-3)) (vec (1 / 2) (1 / 2) 3) (1 / 2)

#cad frustum (vec 0 0 0) (vec 0 0 2) 2 1 ∩ halfSpace (vec 1 0 0) (1 / 2)

/-!
A number with the root of a number that is not above zero is not of the form that leancad's exact
arithmetic covers. A recipe with such a number is refused, with an error at the term and one at the
smallest part that has the surface. The number `√-1`, for one, is written `Surd.ext 0 1 (-1)`.
-/

-- in the term
#cad cylinder (vec 0 0 0) (vec 0 0 1) (Surd.ext 2 1 (-1))

/-- The number 2 with the root of -1. -/
def rawRadius : Surd := .ext 2 1 (-1)

-- by a definition: in a part of a union, and in a solid that leancad moved
#cad block (vec 5 5 5) (vec 6 6 6) ∪ ball (vec 0 0 0) rawRadius
#cad (ball (vec 0 0 0) rawRadius).moved (vec 1 0 0)

-- under a note of leancad, which holds a mark and names and no number
#cad (ball (vec 0 0 0) rawRadius).tagged "ball"

/-- The number 2 with the root of `1 - √2`, which is below zero, written by hand. -/
def bareRadius : Surd := 2 + .ext 0 1 (1 - Surd.sqrtRat 2)

#cad ball (vec 0 0 0) bareRadius

-- the root of 0 in a flat sum, and two roots that are not in leancad's order
#cad block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec 1 0 0) (.flat ⟨[(0, 1), (1, 1 / 2)]⟩)
#cad block (vec 0 0 0) (vec 4 1 1) ∩ halfSpace (vec 1 0 0) (.ext (.ext 0 1 3) 1 2)

-- a number written in the same way keeps the label when it is of the form
#cad cylinder (vec 0 0 0) (vec 0 0 1) (Surd.ext 2 1 (1 + Surd.sqrtRat 2))

/-- True if leancad's exact arithmetic covers the number `x`. -/
def covered (x : Surd) : Bool := (CadView.Cad.formFault? x).isNone

-- the numbers that leancad makes are of the form: sines and cosines, roots, and what comes of them
#eval (List.range 1440).all fun k => covered (degrees (k / 4)).1 && covered (degrees (k / 4)).2
#eval
  let flat := [-1, 0, 2].flatMap fun a => [-1, 1 / 2, 3].flatMap fun b => [2, 3].map fun d =>
    Surd.ofRat a + Surd.ofRat b * Surd.sqrtRat d
  let roots := fun (l : List Surd) => l.filterMap Surd.sqrt? ++ l.filterMap Surd.root?
  let mixed := (roots flat).flatMap fun x => flat.flatMap fun y => [x + y, x - y, x * y, y / x]
  let all := flat ++ roots flat ++ mixed ++ roots mixed
  (all.length, all.all covered)

-- each number of each kind of surface is looked at: every kind is here, with the numbers from 101 on,
-- and the text that Lean derives for a surface shows them all
open Lean in
#eval show CoreM Unit from do
  let n := fun (k : Nat) => Surd.ofRat (100 + k)
  let p := fun (k : Nat) => vec (n k) (n (k + 1)) (n (k + 2))
  let all : List Surf := [.plane (p 1) (n 4), .sphere (p 1) (n 4), .cyl (p 1) (p 4) (n 7),
    .cone (p 1) (p 4) (n 7), .torus (p 1) (p 4) (n 7) (n 8), .quad (p 1) (p 4) (n 7) (n 8) (n 9),
    .tube (p 1) (p 4) (p 7), .trough (p 1) (p 4) (p 7), .wall (p 1) (p 4) (p 7) (n 10),
    .horn (p 1) (p 4) (p 7) (p 10), .egg (p 1) (p 4) (p 7) (p 10),
    .husk (p 1) (p 4) (p 7) (p 10) true (n 13), .plate (p 1) (p 4) (p 7) (n 10),
    .eave (p 1) (p 4) (p 7) (p 10), .bead (p 1) (p 4) (p 7) (p 10) true,
    .spun (p 1) (p 4) ⟨n 7, n 8, n 9, n 10, n 11, n 12⟩,
    .lathe (p 1) (p 4) (n 7, n 8) (n 9, n 10) (n 11, n 12) (n 13), .saddle (p 1) (p 4) (p 7) (p 10)]
  let kinds := (← getConstInfoInduct ``Surf).ctors.length
  let good := all.filter fun s =>
    let held := (List.range 20).filter fun k => (toString (repr s)).contains (toString (101 + k))
    CadView.Cad.numbersOf s == held.map (n <| · + 1) && held.length ≥ 4
  IO.println s!"{kinds} kinds, {all.eraseDups.length} here, {good.length} with every number"
