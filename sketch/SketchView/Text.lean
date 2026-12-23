/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchNumeric

/-!
# The state of a sketch in words

The sentences that `#sketch` shows and that a view shows with the sketch. "Exact" is said only of
values that `Sketch.check` accepts.

## Main definitions

* `SketchView.Judged`: a sketch, its states and its exact solution.
* `SketchView.summary`: the message at a `#sketch` command.
* `SketchView.constraintNote?`: the message at the statement of a constraint.
-/

namespace SketchView

open Sketch

/-- A sketch with its states and with its solution, or the refusal of it. -/
structure Judged where
  /-- The sketch. -/
  sketch : Sketch
  /-- Its states. -/
  status : Status
  /-- The exact solution, by the constraints or by the places, that the checker accepts. -/
  exact : Except Refusal Solution

/-- The states and the exact solution of `s`. -/
def judge (s : Sketch) : Judged :=
  { sketch := s, status := s.status, exact := Numeric.release s }

/-- `n` things in words, `one` or `many` of them. -/
def count (n : Nat) (one many : String) : String := s!"{n} {if n == 1 then one else many}"

/-- The names of the entities in the state `x`, at most `most` of them, points first. -/
def named (j : Judged) (x : State) (most : Nat := 8) : String :=
  let all := j.status.entities.toList.zipIdx.filterMap fun (y, i) =>
    if x == y then some i else none
  let (points, rest) := all.partition j.sketch.isPoint
  let ordered := points ++ rest
  let shown := ", ".intercalate ((ordered.take most).map j.sketch.nameOf)
  if ordered.length ≤ most then shown else s!"{shown} and {ordered.length - most} more"

/-- What the states and the solver say of a sketch, as the message at its `#sketch` command, and
whether it is an error. A sketch with freedom left is not one. -/
def summary (j : Judged) : String × Bool :=
  let st := j.status
  let size := s!"{count j.sketch.entities.length "entity" "entities"}, \
    {count j.sketch.constraints.length "constraint" "constraints"}"
  let conflicts := (st.constraints.filter (· == .conflict)).size
  let repeats := (st.repeats.filter id).size
  let freedom := count st.freedom.toNat "degree of freedom" "degrees of freedom"
  let reason := (st.refusal?.map (·.message)).getD ""
  let again := if repeats == 0 then "" else
    s!" {count repeats "constraint repeats" "constraints repeat"} what the others fix."
  if conflicts > 0 then
    let names := named j .conflict
    let about := if names.isEmpty then "" else s!", at {names}"
    let left := if st.freedom > 0 then s!" {freedom} left beside that." else ""
    (s!"Sketch in conflict: {count conflicts "constraint does" "constraints do"} not agree with \
      the others{about}.{left}{again} {reason}.", true)
  else match st.refusal?, j.exact with
    | none, .ok _ => (s!"Sketch solved: {size}, nothing left free. The values are exact.", false)
    | none, .error r => (s!"Sketch not solved: {r.message}.", true)
    | some { kind := .underDetermined, .. }, .ok _ =>
      (s!"Sketch free: {freedom} left ({named j .free}); {size}.{again} Its places give one exact \
        solution of many.", false)
    | some { kind := .underDetermined, message, .. }, .error _ =>
      (s!"Sketch free: {freedom} left ({named j .free}); {size}.{again} There is no exact solution \
        to show until places settle it, so a picture of it is approximate. {message}.", false)
    | some r, _ => (s!"Sketch not solved: {r.message}.", true)

/-- What to say at the statement of the constraint at place `k`, and whether it is an error: that it
is in conflict, or that it repeats the others. -/
def constraintNote? (j : Judged) (k : Nat) : Option (String × Bool) :=
  if j.status.constraints[k]? == some .conflict then
    some (s!"{j.sketch.describe k}: in conflict with the other constraints", true)
  else if j.status.repeats.getD k false then
    some (s!"{j.sketch.describe k}: repeats what the others fix; take one of them out", false)
  else none

end SketchView
