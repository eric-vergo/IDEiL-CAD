/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SpaceView

/-!
# What `#cad` says of a set

Each command here is one that a user types. `#says` runs it and compares its messages: each text of
the first list stands in one of them, and no text of the second list in any. The words that matter
most are the first of the sentence about the set, "Proved:" or "Claimed, not proved:".

Plain Lean builds this file, so the values have the label of a host that cannot confirm them. That a
theorem about the set changes no label is tested by `#label`: the messages about the values of a set
are those of its recipe.
-/

open Lean Elab Command Metric Set LeanKernel SpaceView

namespace SetCases

/-- The messages of the command `c`, taken out of the log. -/
def messagesOf (c : Syntax) : CommandElabM (Array String) := do
  let before := (← get).messages
  modify fun s => { s with messages := {} }
  elabCommandTopLevel c
  let out ← (← get).messages.toArray.mapM (·.toString)
  modify fun s => { s with messages := before }
  return out

/-- `#says "a" "b" never "c" in cmd`: the messages of `cmd` have the texts `a` and `b`, not `c`. -/
elab "#says " want:str* " never " bad:str* " in " c:command : command => do
  let out ← messagesOf c
  let all := "\n---\n".intercalate out.toList
  for w in want do
    unless out.any fun m => (m.splitOn w.getString).length > 1 do
      throwErrorAt w "no message has this text. The messages:\n{all}"
  for b in bad do
    if out.any fun m => (m.splitOn b.getString).length > 1 then
      throwErrorAt b "a message has this text. The messages:\n{all}"

/-- `#label a; b`: apart from the sentence about a set, the two commands say the same. -/
elab "#label " a:command "; " b:command : command => do
  let values (c : Syntax) := do
    return (← messagesOf c).filterMap fun m =>
      if (m.splitOn "Proved:").length > 1 || (m.splitOn "Claimed,").length > 1 then none
      else some (":".intercalate ((m.splitOn ":").drop 3))
  let (x, y) := (← values a, ← values b)
  if x.isEmpty then throwError "no values are shown"
  unless x == y do throwError "the values differ:\n{x}\n---\n{y}"

/-! ### Sets with a recipe -/

#says "Proved: this set is the solid shown." "Solid.ball" "volume about 4.188790" never
  "error" "Claimed" in
#cad (Metric.closedBall (0 : LeanKernel.Space) 1)

#says "Proved: this set is the solid shown." "Solid.block" "volume about 8.485281" never
  "Claimed" in
#cad ((WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Icc ![0, -1, 0] ![√2, 1, 3])

#says "Proved: this set is the solid shown." "Solid.hull" never "Claimed" in
#cad (convexHull ℝ {(0 : Space), !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]})

#says "Proved: this set is the solid shown." "Solid.ring" never "Claimed" in
#cad (solidTorus (0 : Space) !₂[0, 0, 1] 3 1)

#says "Proved: this set is the solid shown." never "Claimed" in
#cad (closure (interior (((WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Icc 0 ![2, 2, 2]) \
  closedBall !₂[1, 1, 1] (1 / 2))))

#says "Proved: this set is the solid shown." "Solid.frustum" never "Claimed" in
#cad (solidCone (0 : Space) !₂[0, 0, 2] 1)

#says "Proved: this set is the solid shown." "∪" never "Claimed" in
#cad (closedBall (0 : Space) 1 ∪ solidCylinder (0 : Space) !₂[0, 0, 3] (1 / 2))

/-- An intersection as it stands: two balls with an inner point in common. -/
noncomputable instance : Representable (closedBall (0 : Space) 2 ∩ closedBall !₂[0, 0, 1] 2) :=
  ⟨_, (Representable.represents (A := closedBall (0 : Space) 2)).inter_of_convex
    (Representable.represents (A := closedBall (!₂[0, 0, 1] : Space) 2)) (convex_closedBall _ _)
    (convex_closedBall _ _) ⟨0, by
      rw [interior_inter, interior_closedBall _ (by norm_num), interior_closedBall _ (by norm_num)]
      refine ⟨mem_ball_self (by norm_num), ?_⟩
      rw [mem_ball, EuclideanSpace.dist_eq]
      norm_num [Fin.sum_univ_three]⟩⟩

#says "Proved: this set is the solid shown." "∩" never "Claimed" in
#cad (closedBall (0 : Space) 2 ∩ closedBall !₂[0, 0, 1] 2)

/-- A set under a name of the file. -/
noncomputable abbrev disc : Set Space := solidCylinder (0 : Space) !₂[0, 0, 1] 2

#says "Proved: this set is the solid shown." "disc" never "Claimed" in
#cad disc

/-! ### The theorem raises no label -/

#label #cad (Metric.closedBall (0 : LeanKernel.Space) 1); #cad (Solid.ball (vec 0 0 0) 1)

/-! ### Sets between two solids -/

#says "Proved: this set lies between the two solids shown." "The inner solid:" "The outer solid:"
  never "this set is" "Claimed" in
#cad (closedBall (0 : Space) Real.pi)

#says "Proved: this set lies between the two solids shown." never "this set is" "Claimed"
  "Not exact here" in
#cad quarticBall

/-! ### Sets that are not shown -/

#says "an intersection as it stands" "closure (interior (A ∩ B))" never "Proved" "volume about" in
#cad (closedBall (0 : Space) 2 ∩ closedBall (0 : Space) 1)

#says "the kernel has no number for its radius" never "Proved" "volume about" in
#cad (closedBall (0 : Space) 1 ∪ closedBall (0 : Space) (Real.exp 1))

#says "its radius is not above zero" never "Proved" "volume about" in
#cad (closedBall (0 : Space) 0)

#says "it has no volume" never "Proved" in
#cad (sphere (0 : Space) 1)

#says "needs a solid" never "Proved" in
#cad (3 : Nat)

/-! ### Claims that are not proved -/

namespace Wrong

/-- A set with a wrong recipe, by `sorry`. -/
noncomputable def big : Set Space := closedBall 0 2

set_option warn.sorry false in
instance unfinished : Representable big := ⟨.ball (vec 0 0 0) 1, sorry⟩

#says "Claimed, not proved: this set is the solid shown." "its proof uses sorry" never
  "Proved:" in
#cad big

/-- The same set again, by an axiom. -/
noncomputable def large : Set Space := closedBall 0 2

axiom trust_me : (Solid.ball (vec 0 0 0) 1).Represents large

instance byAxiom : Representable large := ⟨.ball (vec 0 0 0) 1, trust_me⟩

#says "Claimed, not proved: this set is the solid shown." "rests on the axiom" "trust_me" never
  "Proved:" in
#cad large

/-- The same set again, by a proof that Lean's kernel never saw. -/
noncomputable def huge : Set Space := closedBall 0 2

run_cmd liftTermElabM do
  let t ← Term.elabTerm (← `((Solid.ball (vec 0 0 0) 1).Represents huge)) none
  let t ← instantiateMVars t
  withOptions (fun o => o.setBool `debug.skipKernelTC true) do
    addDecl (.thmDecl { name := `SetCases.Wrong.forged, levelParams := [], type := t,
                        value := mkConst ``True.intro })

instance byForgery : Representable huge := ⟨.ball (vec 0 0 0) 1, forged⟩

#says "Claimed, not proved: this set is the solid shown." "Lean's kernel does not accept" never
  "Proved:" in
#cad huge

/-! The theorem holds, and compiled code runs another solid than that of the theorem. -/

/-- The ball of radius two. -/
def two : Solid := .ball (vec 0 0 0) 2

/-- The ball of radius one, run as that of radius two. -/
@[implemented_by two] def one : Solid := .ball (vec 0 0 0) 1

/-- The unit ball, by a recipe that is run as another one. -/
noncomputable def swapped : Set Space := closedBall 0 1

instance bySwap : Representable swapped :=
  ⟨one, Representable.represents (A := closedBall (0 : Space) 1)⟩

#says "Claimed, not proved: this set is the solid shown." "one is run as" "implemented_by"
  "need not be the solid of the theorem" never "Proved:" in
#cad swapped

/-- The number two. -/
def rTwo : Surd := 2

/-- The number one, run as two. -/
@[implemented_by rTwo] def rOne : Surd := 1

/-- The unit ball, by a recipe with a number that is run as another one. -/
noncomputable def resized : Set Space := closedBall 0 1

instance byNumber : Representable resized :=
  ⟨.ball (vec 0 0 0) rOne, Representable.represents (A := closedBall (0 : Space) 1)⟩

#says "Claimed, not proved: this set is the solid shown." "rOne is run as" never "Proved:" in
#cad resized

/-- The number one, by a definition that uses `rOne`. -/
def rMid : Surd := rOne

/-- The unit ball, with the other code one definition further down. -/
noncomputable def deeper : Set Space := closedBall 0 1

instance byDepth : Representable deeper :=
  ⟨.ball (vec 0 0 0) rMid, Representable.represents (A := closedBall (0 : Space) 1)⟩

#says "Claimed, not proved: this set is the solid shown." "rOne is run as" never "Proved:" in
#cad deeper

/-- The unit ball between two solids, of which the inner one is run as another one. -/
noncomputable def innerSwap : Set Space := closedBall 0 1

/-- The unit ball between two solids, of which the outer one is run as another one. -/
noncomputable def outerSwap : Set Space := closedBall 0 1

/-- The unit ball lies between itself and itself. -/
theorem unit_sandwiches :
    (Solid.ball (vec 0 0 0) 1).Sandwiches (.ball (vec 0 0 0) 1) (closedBall (0 : Space) 1) :=
  (Between.ofBall (0 : Space) 1 1 1 (by norm_num) (by norm_num) (by norm_num)).sandwiches

instance : Between innerSwap := ⟨one, .ball (vec 0 0 0) 1, unit_sandwiches⟩

instance : Between outerSwap := ⟨.ball (vec 0 0 0) 1, one, unit_sandwiches⟩

#says "Claimed, not proved: this set lies between the two solids shown." "one is run as" never
  "Proved:" in
#cad innerSwap

#says "Claimed, not proved: this set lies between the two solids shown." "one is run as" never
  "Proved:" in
#cad outerSwap

#says "Claimed, not proved: this set is the solid shown." "cad.scanBudget" never "Proved:" in
set_option cad.scanBudget 1 in
#cad (closedBall (0 : Space) 1)

end Wrong

/-! ### Definitions by recursion

Mathlib gives the recursors of `List` and the functions made of them compiled code that Lean's kernel
does not check. A definition by recursion has them in its value and not in its compiled code, so it
is evaluated. A definition that applies one of them itself runs that code, and is refused. -/

/-- A height, by recursion on a list. -/
def total : List Surd → Surd
  | [] => 0
  | a :: l => a + total l

#says "volume about 3" never "unsafe code" "error" in
#cad Solid.block (vec 0 0 0) (vec 1 1 (total [1, 2]))

/-- A height, by recursion with a measure. -/
def measured (l : List Surd) : Surd :=
  match l with
  | [] => 0
  | a :: l => a + measured l
termination_by sizeOf l

#says "volume about 3" never "unsafe code" "error" in
#cad Solid.block (vec 0 0 0) (vec 1 1 (measured [1, 2]))

/-- A height, by a match with a rest. -/
def headOr : List Surd → Surd
  | a :: _ => a
  | _ => 0

#says "volume about 3" never "unsafe code" "error" in
#cad Solid.block (vec 0 0 0) (vec 1 1 (headOr [3]))

/-- A height, by the recursor itself. -/
def byRec (l : List Surd) : Surd := List.rec 0 (fun a _ r => a + r) l

#says "does not evaluate this solid" "unsafe code" never "volume" in
#cad Solid.block (vec 0 0 0) (vec 1 1 (byRec [1, 2]))

/-- A height, by a function made of the recursor. -/
def byRecOn (l : List Surd) : Surd := List.recOn l 0 (fun a _ r => a + r)

#says "does not evaluate this solid" "unsafe code" never "volume" in
#cad Solid.block (vec 0 0 0) (vec 1 1 (byRecOn [1, 2]))

/-- A recursion whose body applies the recursor. -/
def inBody : List Surd → Surd
  | [] => 0
  | a :: l => a + List.rec 0 (fun a _ r => a + r) l + inBody l

#says "does not evaluate this solid" "unsafe code" never "volume" in
#cad Solid.block (vec 0 0 0) (vec 1 1 (inBody [1, 2]))

/-! ### Two recipes of one set -/

/-- A set with two recipes. The one declared last is taken, and the theorem is about it. -/
noncomputable def twice : Set Space := closedBall 0 1

theorem twice_represents : (Solid.ball (vec 0 0 0) 1).Represents twice :=
  Representable.represents (A := closedBall (0 : Space) 1)

instance plain : Representable twice := ⟨_, twice_represents⟩

instance doubled : Representable twice :=
  ⟨.ball (vec 0 0 0) 1 ∪ .ball (vec 0 0 0) 1, by
    have h := Spec.unionRepresents_holds _ _ _ _ twice_represents twice_represents
    rwa [union_self] at h⟩

#says "Proved: this set is the solid shown." "∪" never "Claimed" in
#cad twice

end SetCases
