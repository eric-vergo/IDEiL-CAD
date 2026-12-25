/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Definitions by recursion beside other code for a recursor

A `@[csimp]` lemma can give the recursor of a type compiled code, as Mathlib does for `List`. Here
such a lemma puts `listRec` in the place of `List.rec`, another one `listBrecOn` in the place of
`List.brecOn`, and both run as other code. A definition by recursion on a list has `List.brecOn` in
its value, a function made of `List.rec`, and neither in its compiled code. So the scan of `#cad`
gives it no reason, and gives one to each term whose compiled code reaches the recursor, or a twin
or a replacement that the file declares.

Each entry is checked twice: against what the scan says, and against the code that Lean's compiler
made, which either reaches other code of this file or does not. No command `#cad` runs.

## Tags

CAD, exactness, recursion, test
-/

open Lean Meta Elab Command LeanKernel CadView.Cad

/-- Other code for the recursor of lists: it forgets the list. -/
@[noinline] unsafe def otherRec.{v, u} {α : Type u} {motive : List α → Sort v} (nil : motive [])
    (_cons : ∀ a l, motive l → motive (a :: l)) (l : List α) : motive l := unsafeCast nil

/-- The recursor of lists by pattern matching, run as `otherRec`. -/
@[implemented_by otherRec]
def listRec.{v, u} {α : Type u} {motive : List α → Sort v} (nil : motive [])
    (cons : ∀ a l, motive l → motive (a :: l)) : (l : List α) → motive l
  | [] => nil
  | a :: l => cons a l (listRec nil cons l)

/-- What Lean's compiler relies on, with a proof. -/
@[csimp] theorem rec_eq_listRec.{v, u} : @List.rec.{v, u} = @listRec.{v, u} := by
  funext α motive nil cons l
  induction l with
  | nil => rfl
  | cons a l h => rw [listRec, ← h]

/-- Other code for the function that Lean writes a structural recursion with: it does not end. -/
@[noinline] unsafe def otherBrecOn.{v, u} {α : Type u} {motive : List α → Sort v} (t : List α)
    (F : ∀ t, List.below (motive := motive) t → motive t) : motive t := otherBrecOn t F

/-- The function that Lean writes a structural recursion on lists with, run as `otherBrecOn`. -/
@[implemented_by otherBrecOn]
def listBrecOn.{v, u} {α : Type u} {motive : List α → Sort v} (t : List α)
    (F : ∀ t, List.below (motive := motive) t → motive t) : motive t := List.brecOn t F

/-- The same for it. -/
@[csimp] theorem brecOn_eq_listBrecOn.{v, u} : @List.brecOn.{v, u} = @listBrecOn.{v, u} := rfl

/-! ### Without the recursor in the compiled code -/

/-- By recursion on the list. -/
def total : List Surd → Surd
  | [] => 0
  | a :: l => a + total l

/-- By a measure. -/
def measured (l : List Surd) : Surd :=
  match l with
  | [] => 0
  | a :: l => a + measured l
termination_by sizeOf l

mutual
/-- The heights at even places. -/
def even : List Surd → Surd
  | [] => 0
  | a :: l => a + odd l
/-- The heights at odd places. -/
def odd : List Surd → Surd
  | [] => 0
  | _ :: l => even l
end

/-- A match with a rest: Lean writes it with a sparse `casesOn`, whose value names the recursor. -/
def headOr : List Surd → Surd
  | a :: _ => a
  | _ => 0

/-- Uses `total`. -/
def usesTotal (l : List Surd) : Surd := total l + total []

/-! ### With it -/

/-- The function of a structural recursion written by hand. -/
def byBrecOn (l : List Surd) : Surd := List.brecOn l fun
  | [], _ => 0
  | a :: _, r => a + r.1

/-- The recursor written by hand. -/
def byRec (l : List Surd) : Surd := List.rec 0 (fun a _ r => a + r) l

/-- A recursion whose body names the recursor. -/
def inBody : List Surd → Surd
  | [] => 0
  | a :: l => a + List.rec 0 (fun a _ r => a + r) l + inBody l

/-- A recursion whose body calls `byRec`. -/
def helped : List Surd → Surd
  | [] => 0
  | a :: l => a + byRec l + helped l

/-- The recursor under a name such as Lean gives a sparse `casesOn`. -/
def named._sparseCasesOn_1 (l : List Surd) : Surd := List.rec 0 (fun a _ r => a + r) l

/-- The recursor under the name of a `casesOn`. -/
def named.casesOn (l : List Surd) : Surd := List.rec 0 (fun a _ r => a + r) l

/-- Uses both. -/
def named (l : List Surd) : Surd := named._sparseCasesOn_1 l + named.casesOn l

/-! ### With other code of the file -/

/-- Another sum, which is none. -/
unsafe def otherSum (_ : List Surd) : Surd := 9

/-- A recursion run as other code. -/
@[implemented_by otherSum]
def replaced : List Surd → Surd
  | [] => 0
  | a :: l => a + replaced l

mutual
/-- The first of two, and it calls the second. -/
def first : List Surd → Surd
  | [] => 0
  | a :: l => a + second l
/-- The second of two, run as other code. -/
@[implemented_by otherSum]
def second : List Surd → Surd
  | [] => 0
  | a :: l => a + first l
end

/-- A definition by the recursor, whose twin the file declares. -/
def twinned (l : List Surd) : Surd := List.rec 0 (fun a _ r => a + r) l
/-- That twin. -/
unsafe def twinned._unsafe_rec (_ : List Surd) : Surd := 7

/-- A recursion that Lean gives no code. -/
noncomputable def late : List Surd → Surd
  | [] => 0
  | a :: l => a + late l
/-- Code for it that the file declares. -/
unsafe def late._unsafe_rec (_ : List Surd) : Surd := 7

/-- Another height for every list. -/
def flat (_ : List Surd) : Surd := 5

section
/-- A sum with a lemma that is false. -/
def summed (l : List Surd) : Surd := total l
/-- The lemma. -/
theorem summed_eq_flat : @summed = @flat := sorry
attribute [local csimp] summed_eq_flat
/-- A recursion whose code has `flat` in the place of `summed`. -/
def swapped : List Surd → Surd
  | [] => 0
  | a :: l => a + summed l + swapped l
end

/-- What the scan says of the constant `c`. -/
def reasons (c : Name) : MetaM String := do
  otherCodeNames.set {}
  let s ← scan (← getEnv) (mkConst c) scanBudget #[] (← csimpForms)
  let hits := s.hits ++ (← unprovedHits s)
  return "; ".intercalate <| hits.toList.map (fun (w, _) => s!"{w.name} {w.why}") ++
    (if s.complete then [] else ["the scan stopped at its budget"])

/-- The constants that the compiled code of `c` reaches. -/
partial def codeOf (env : Environment) (c : Name) (seen : NameSet := {}) : NameSet :=
  if seen.contains c then seen else
    match IR.findEnvDecl env c with
    | some d => (IR.collectUsedDecls env [d]).toList.foldl (init := seen.insert c)
        fun seen c => codeOf env c seen
    | none => seen.insert c

/-- Reports an entry whose reasons do not name each of `want` (`want` empty: there is a reason).
With `code`, reports it also when its compiled code reaches other code of the file although `want`
is empty, or none although it is not. -/
def expect (name : String) (c : Name) (want : List String) (code := true) : MetaM Unit := do
  let got ← reasons c
  unless want.all (got.contains ·) && (!want.isEmpty || got.isEmpty) do
    logError m!"{name}: expected {want}, got: {got}"
  unless code do return
  let reached := (codeOf (← getEnv) c).toList
  let others := reached.filter fun n =>
    [``otherRec, ``otherBrecOn, ``otherSum, ``flat].any (·.isPrefixOf n)
  unless others.isEmpty == want.isEmpty do
    logError m!"{name}: expected {want}, and the compiled code reaches {others}"

set_option warn.sorry false in
#eval show MetaM Unit from do
  expect "recursion" ``_root_.total []
  expect "recursion by a measure" ``measured []
  expect "two recursions" ``even []
  expect "a match with a rest" ``headOr []
  unless (← getConstInfo ``headOr.match_1).value!.getUsedConstants.any (isSparseCasesOn (← getEnv))
    do logError "the match of headOr has no sparse casesOn"
  expect "a call of a recursion" ``usesTotal []
  expect "the recursor by hand" ``byRec ["listRec is run as otherRec"]
  expect "the function of a recursion by hand" ``byBrecOn ["listBrecOn is run as otherBrecOn"]
  expect "the recursor in a recursion" ``inBody ["listRec is run as otherRec"]
  expect "the recursor through a helper" ``helped ["listRec is run as otherRec"]
  expect "the name of a sparse casesOn" ``named._sparseCasesOn_1 ["listRec is run as otherRec"]
  expect "the name of a casesOn" ``named.casesOn ["listRec is run as otherRec"]
  expect "both" ``named ["listRec is run as otherRec"]
  expect "a recursion replaced" ``replaced ["replaced is run as otherSum"]
  expect "the other of two replaced" ``first ["second is run as otherSum"]
  expect "a twin of the file" ``twinned ["twinned is compiled from"]
    (code := false)
  expect "a twin of no code" ``late ["late is compiled from"] (code := false)
  expect "a false lemma, no more in force" ``swapped ["summed_eq_flat"]
  unless (← Core.getMessageLog).hasErrors do logInfo "CAD recursion controls passed"
