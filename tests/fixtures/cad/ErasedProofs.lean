/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Terms that rest on `sorry` or on an axiom of the file

Compiled code erases proofs and relies on what they say: an index proved to be in bounds is read
without a check, and a case proved impossible has no code. With a proof by `sorry`, or by an axiom
that the file declares, the code that runs can read outside an array or take a case that does not
exist, so what it computes need not be the value of the term, and the process can crash. `#cad`
does not evaluate such a term: it shows no values, and at each part that brings the proof in it
says which constant rests on which axiom. The proof is in the term itself, in a definition that the
term reaches, in one that such a definition reaches, in a theorem used as the proof, in a field of a
`Fin` value, in a `Decidable` instance, in the termination proof of a definition by well-founded
recursion, a proof by compiled code (`native_decide`), a proof that Lean puts in a lemma of a
definition, the body of a `partial` definition (also one that a macro makes), the code that
`implemented_by` puts in a definition's place, a twin that the file declares and that the compiler
runs in a definition's place, or a `@[csimp]` lemma, on whose equation the compiler relies as on a
proof. A term whose scan stopped at its budget has not had every proof seen, and it is not
evaluated either. Last, the same terms with real proofs in the same places keep "exact, not
proved".
-/

open LeanKernel Solid set_option cad.bounds false

/-- A third for `0` and a half for `1`; no other number is a case. -/
def pick (n : Nat) (h : n < 2) : Rat :=
  match n, h with
  | 0, _ => 1 / 3
  | 1, _ => 1 / 2

-- a case that does not exist, with the proof written in the term
#cad block (vec 0 0 0) (vec (Surd.ofRat (pick 5 sorry)) 1 1)

/-- A size from a case that does not exist. -/
def pickedSize : Rat := pick 5 sorry

#cad block (vec 0 0 0) (vec (Surd.ofRat pickedSize) 1 1)

/-- The same size, through another definition. -/
def pickedAgain : Rat := pickedSize + 0

#cad block (vec 0 0 0) (vec (Surd.ofRat pickedAgain) 1 1)

/-- A false statement, as an axiom of the file. -/
axiom five_lt_two : 5 < 2

#cad block (vec 0 0 0) (vec (Surd.ofRat (pick 5 five_lt_two)) 1 1)

/-- A false statement, as a theorem that rests on `sorry`. -/
theorem five_lt_two' : 5 < 2 := sorry

#cad block (vec 0 0 0) (vec (Surd.ofRat (pick 5 five_lt_two')) 1 1)

/-- One size. -/
def sizes : Array Rat := #[1 / 3]

/-- The fourth size, which does not exist, read without a check. -/
def fourthSize : Rat := sizes[3]'sorry

#cad block (vec 0 0 0) (vec (Surd.ofRat fourthSize) 1 1)

/-- A false statement about the sizes, as an axiom of the file. -/
axiom three_lt_size : 3 < sizes.size

#cad block (vec 0 0 0) (vec (Surd.ofRat (sizes[3]'three_lt_size)) 1 1)

/-- An index of the sizes that is out of bounds, with a proof by `sorry` that it is not. -/
def outside : Fin sizes.size := ⟨3, sorry⟩

#cad block (vec 0 0 0) (vec (Surd.ofRat sizes[outside]) 1 1)

/-- A statement about a number. -/
def Small (n : Nat) : Prop := n < 2

/-- A decision that five is small, by `sorry`. -/
instance : Decidable (Small 5) := isTrue sorry

#cad block (vec 0 0 0) (vec (Surd.ofRat (if Small 5 then 1 / 3 else 1 / 2)) 1 1)

/-- A third, found by a search whose end rests on `sorry`. -/
def growing (n : Nat) : Rat := if n ≥ 3 then 1 / 3 else growing (n + 1)
decreasing_by sorry

#cad block (vec 0 0 0) (vec (Surd.ofRat (growing 0)) 1 1)

-- a proof by compiled code
#cad block (vec 0 0 0) (vec (Surd.ofRat (pick 1 (by native_decide))) 1 1)

/-- A size read past the end, with a proof that Lean puts in a lemma of the definition and that
rests on the axiom of the file. -/
def pastEnd : Rat := sizes[3]'(by have := three_lt_size; omega)

#cad block (vec 0 0 0) (vec (Surd.ofRat pastEnd) 1 1)

/-- A half, found by a search whose body, which compiled code runs, takes a case that does not
exist. -/
partial def search (n : Nat) : Rat := if n ≥ 3 then pick 5 sorry else search (n + 1)

#cad block (vec 0 0 0) (vec (Surd.ofRat (search 0)) 1 1)

/-- A half, from a case that does not exist. -/
def pickedImpl : Rat := pick 5 sorry

/-- A third, run as `pickedImpl` in compiled code. -/
@[implemented_by pickedImpl] def viaImpl : Rat := 1 / 3

#cad block (vec 0 0 0) (vec (Surd.ofRat viaImpl) 1 1)

/-- Makes a `partial` definition whose body takes a case that does not exist, and a definition
that uses it, as a macro does: the name of the `partial` definition has macro scopes. -/
macro "partial_pick " n:ident : command => `(
  partial def helper (k : Nat) : Rat := if k ≥ 3 then pick 5 sorry else helper (k + 1)
  def $n : Rat := helper 0)

partial_pick pickedByMacro

#cad block (vec 0 0 0) (vec (Surd.ofRat pickedByMacro) 1 1)

/-- A half from a case that does not exist, declared as the twin of `twinPicked`, which the
compiler runs in its place. -/
def twinPicked._unsafe_rec : Rat := pick 5 sorry

/-- A third, whose compiled code is its twin. -/
def twinPicked : Rat := 1 / 3

#cad block (vec 0 0 0) (vec (Surd.ofRat twinPicked) 1 1)

section

/-- Two sizes. -/
def twoSizes : Array Rat := #[1 / 3, 1 / 2]

/-- An index of the two sizes. -/
def wrapIdx (n : Nat) : Nat := n % 2

/-- An index far past the end of the two sizes. -/
def farIdx (n : Nat) : Nat := n + 1000000

/-- A false lemma that makes compiled code run `farIdx` in the place of `wrapIdx`. -/
@[local csimp] theorem wrapIdx_eq_farIdx : @wrapIdx = @farIdx := sorry

/-- Each index of `wrapIdx` is in bounds. -/
theorem wrapIdx_lt (n : Nat) : wrapIdx n < twoSizes.size := by
  simp only [wrapIdx, twoSizes, List.size_toArray, List.length_cons, List.length_nil]; omega

/-- One of the two sizes, read without a check, by a proof that holds. -/
def wrappedSize (n : Nat) : Rat := twoSizes[wrapIdx n]'(wrapIdx_lt n)

-- the compiler relies on the lemma as on a proof: here it reads far past the end
#cad block (vec 0 0 0) (vec (Surd.ofRat (wrappedSize 3)) 1 1)

end

/-- A size found by a search whose body reads past the end of the sizes. -/
partial def growPast (n : Nat) : Rat := if n ≥ 3 then sizes[5]'sorry else growPast (n + 1)

-- a scan that stops at its budget has not seen every proof: here not the body of a partial
-- definition, nor the code put in the place of a definition, nor the read past the end
set_option cad.scanBudget 1 in
#cad block (vec 0 0 0) (vec (Surd.ofRat (search 0)) 1 1)

set_option cad.scanBudget 1 in
#cad block (vec 0 0 0) (vec (Surd.ofRat viaImpl) 1 1)

set_option cad.scanBudget 1 in
#cad block (vec 0 0 0) (vec (Surd.ofRat (growPast 0)) 1 1)

/-!
The same places with real proofs: "exact, not proved".
-/

/-- A true statement, as a theorem. -/
theorem one_lt_two : 1 < 2 := by decide

/-- An index of the sizes in bounds. -/
def inside : Fin sizes.size := ⟨0, by decide⟩

/-- A third, found by a search that ends by well-founded recursion. -/
def growingWF (n : Nat) : Rat := if n ≥ 3 then 1 / 3 else growingWF (n + 1)
termination_by 3 - n

#cad block (vec 0 0 0) (vec (Surd.ofRat (pick 1 one_lt_two)) (Surd.ofRat sizes[inside])
  (Surd.ofRat (growingWF 0 + sizes[0]'(by decide) + pick 0 (by decide))))
