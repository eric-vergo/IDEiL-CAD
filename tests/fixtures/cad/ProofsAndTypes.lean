/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# What compiled code erases does not change the label

Compiled code erases the proofs and the types in a term, so a constant named only there builds no
part and runs no code. `#cad` reads a term, and the definitions it reaches, as compiled code keeps
them: a box given by hand, floating point or a function of the weakening list that appears only in
a proof or a type keeps the label "exact, not proved", and the same term with another proof gets
the same label. Each solid below is the unit block, whose values are exact. A box given by hand, or
floating point, in a part that compiled code keeps still makes the label approximate, with the
warning at that part only; an angle of `degrees` named only in a type is not asked about, and the
error of a refused solid names no part of a type.
-/

open LeanKernel Solid CadView.Cad set_option cad.bounds false
set_option cad.timeout 600000 -- so that no message depends on how long the check of a recipe takes
/-- The six planes of the unit block. -/
def unitSides : List (Surf × Bool) :=
  [(.plane (vec 1 0 0) 1, false), (.plane (vec 0 1 0) 1, false), (.plane (vec 0 0 1) 1, false),
    (.plane (vec (-1) 0 0) 0, false), (.plane (vec 0 (-1) 0) 0, false),
    (.plane (vec 0 0 (-1)) 0, false)]

/-- The unit block. -/
def unitBlock : Solid := block (vec 0 0 0) (vec 1 1 1)

/-- A box far from the unit block. -/
def far : Box := ⟨(100, 100, 100), (101, 101, 101)⟩

-- the same value with four proofs of `True`: one label
#cad (fun (_ : True) => unitBlock) trivial
#cad (fun (_ : True) => unitBlock)
  ((fun (_ : prim unitSides (some far) = prim unitSides (some far)) => trivial) rfl)
#cad (fun (_ : True) => unitBlock) ((fun (_ : (1.5 : Float) = 1.5) => trivial) rfl)
#cad (fun (_ : True) => unitBlock)
  ((fun (_ : @LeanKernel.acosDeg = @LeanKernel.acosDeg) => trivial) rfl)

-- a box given by hand only in the type of a bound variable and in the proof given for it
#cad (fun (_ : prim unitSides (some far) = prim unitSides (some far)) => unitBlock) rfl

/-- One for a solid made by `prim` with a box, else zero. -/
def g (s : Solid) : Nat :=
  match s with
  | .prim _ (some _) => 1
  | _ => 0

/-- `g` is at most one. -/
theorem g_le (s : Solid) : g s ≤ 1 := by unfold g; split <;> decide

-- a proof by a theorem, and the same proof written in the term, where it reaches the definition
-- that Lean makes to split the match of `g`
#cad if (⟨g unitBlock, g_le unitBlock⟩ : {n : Nat // n ≤ 1}).val > 5 then ball (vec 0 0 0) 1
  else unitBlock
#cad if (⟨g unitBlock, by unfold g; split <;> decide⟩ : {n : Nat // n ≤ 1}).val > 5 then
    ball (vec 0 0 0) 1
  else unitBlock

-- a box given by hand only in the predicate of a subtype, in the term and in a definition
#cad (⟨unitBlock, Or.inl rfl⟩ : {s : Solid // s = s ∨ s = prim unitSides (some far)}).val

/-- The unit block, in a subtype whose predicate names a box given by hand. -/
def sub : {s : Solid // s = s ∨ s = prim unitSides (some far)} := ⟨unitBlock, Or.inl rfl⟩

#cad sub.val

/-- The unit block, through a proof about floating point. -/
def blockAfterFloatProof : Solid := (fun (_ : (1.5 : Float) = 1.5) => unitBlock) rfl

-- floating point only in a proof inside a definition
#cad blockAfterFloatProof

-- a box given by hand that builds the part and holds it, beside one in a type: a warning at the part
#cad (fun (_ : prim unitSides (some far) = prim unitSides (some far)) =>
  prim unitSides (some ⟨(-1, -1, -1), (2, 2, 2)⟩)) rfl

-- a floating-point number that the code computes, though the solid does not use it
#cad (fun (_ : Float) => unitBlock) 1.5

-- an angle of `degrees` that leancad marks exact in the solid, and one that it rounds only in the
-- type of a bound variable: exact, not proved
#cad (fun (_ : degrees 20 = degrees 20) =>
  block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec (-(degrees 47.25).2) (degrees 47.25).1 0) 0) rfl

-- an angle that leancad rounds in the solid, and another only in the type of a bound variable:
-- approximate, with the warning of the first angle only, as without the second
#cad (fun (_ : degrees 19 = degrees 19) =>
  block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec (-(degrees 20).2) (degrees 20).1 0) 0) rfl
#cad block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec (-(degrees 20).2) (degrees 20).1 0) 0

/-- The solid `s`, given a proposition `_p`. -/
def afterProp (_p : Prop) (s : Solid) : Solid := s

/-- A block with a side of no length, given a proposition about another such block. -/
def flatAfterProof : Solid :=
  afterProp (block (vec 0 0 0) (vec 0 1 1) = block (vec 0 0 0) (vec 0 1 1))
    (block (vec 0 0 0) (vec 2 2 0))

-- leancad refuses the solid: the error names the block that the solid is, not the block of the
-- proposition
#cad flatAfterProof
