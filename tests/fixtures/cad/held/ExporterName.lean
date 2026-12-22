/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# A definition under a name of the exporter of declarations

The app's programs and Lake's library hold the code of `LeanExport.M.run`, which runs an action of
the exporter of declarations with its own first argument. Its compiled code runs in the place of
this file's definition of the same name: Lean's logic gives `runSize` the value six; the app's
engines compute five. The label is approximate in every process, with the reason.
-/

open LeanKernel Solid

/-- The outcome of an action: a value or an error. -/
inductive Out (α : Type) where
  | ok (a : α)
  | error (e : Nat)

namespace LeanExport

/-- `act` run with one more than `env`, never inlined. -/
@[noinline] def M.run (α : Type) (env : Nat) (act : Nat → Nat → Unit → Out (α × Nat))
    (w : Unit) : Out α :=
  match act (env + 1) 0 w with
  | .ok (a, _) => .ok a
  | .error e => .error e

end LeanExport

/-- The first of its arguments. -/
def act (c s : Nat) (_ : Unit) : Out (Nat × Nat) := .ok (c, s)

/-- Six in Lean's logic. -/
def runSize : Rat :=
  match LeanExport.M.run Nat 5 act () with
  | .ok a => a
  | .error _ => 0

example : runSize = 6 := by decide

#cad block (vec 0 0 0) (vec (Surd.ofRat runSize) 1 1)
