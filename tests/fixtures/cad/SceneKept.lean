/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# The boundary kept between two scenes

The CAD worker asks for a coarse scene of a solid and then for the settled one. The entry point
`CadView.Cad.View.scene` keeps the boundary between the two. Each scene here is compared, byte for byte,
with the one computed from the solid alone (`CadView.Cad.View.sceneBytesOf`): after another resolution,
after another solid, after a refusal, and in another environment.
The recipe of `slow` sleeps for `sleepMs` at each evaluation, so a scene that comes sooner was made
without an evaluation.
-/

open Lean LeanKernel Solid CadView.Cad

/-- How long one evaluation of `slow` takes, in milliseconds. -/
def sleepMs : Nat := 4000

/-- The divisions of the coarse scene here: few, since leancad can run interpreted. -/
def coarse : Nat := 10

/-- The divisions of the settled scene here. -/
def fine : Nat := 200

/-- A drilled block of height `n`. -/
def drilled (n : Nat) : Solid :=
  block (vec 0 0 0) (vec 4 2 (Surd.ofRat n)) \ cylinder (vec 1 1 (-1)) (vec 1 1 9) (1 / 4)

/-- The drilled block, after a sleep. -/
def slow (n : Nat) : Solid := dbgSleep sleepMs.toUInt32 fun _ => drilled n

set_option cad.evaluate false

#cad slow 1
#cad drilled 2
#cad block (vec 0 0 0) (vec 1 1 0)

/-- Throws `what` unless `ok`. -/
def must (what : String) (ok : Bool) : IO Unit := unless ok do throw (IO.userError what)

/-- The bytes of an answer, or its reason. -/
def same : Except String ByteArray → Except String ByteArray → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

run_cmd do
  let env ← getEnv
  let #[a, b, flat] := (records env).map (·.decl) | throwError "three solids are recorded"
  let ask (env : Environment) (d : Name) (n : Nat) : IO (Except String ByteArray × Nat) := do
    let t ← IO.monoMsNow
    let r ← View.scene env {} d n
    return (r, (← IO.monoMsNow) - t)
  let alone (s : Solid) (n : Nat) := View.sceneBytesOf (.ok s) n
  let (first, t) ← ask env a coarse
  must "the first scene evaluates the recipe" (t ≥ sleepMs)
  must "the coarse scene is the one of the solid" (same first (alone (drilled 1) coarse) && first.isOk)
  let (settled, t) ← ask env a fine
  must "the settled scene is made from the boundary kept" (t < sleepMs)
  must "the settled scene is the one of the solid" (same settled (alone (drilled 1) fine))
  must "the two scenes differ" (!same first settled)
  let (zero, _) ← ask env a 0
  must "a resolution of zero is refused" (!zero.isOk)
  let (again, t) ← ask env a fine
  must "a refused resolution leaves the boundary" (t < sleepMs && same again settled)
  let (other, _) ← ask env b fine
  must "another solid has its own scene" (same other (alone (drilled 2) fine) && !same other settled)
  let (no, _) ← ask env flat coarse
  let (no', _) ← ask env flat fine
  must "a solid without a boundary gives its reason both times" (!no.isOk && same no no')
  let before ← ask env b coarse
  let env' ← Lean.Elab.Command.liftCoreM do
    addAndCompile (.defnDecl
      { name := `unrelated, levelParams := [], type := mkConst ``Nat, value := mkNatLit 1
        hints := .abbrev, safety := .safe })
    getEnv
  let second ← ask env' b coarse
  must "a grown environment gives the same scene" (same before.1 second.1)
  let (cold, t) ← ask env' a fine
  must "after another solid the recipe is evaluated again" (t ≥ sleepMs && same cold settled)
  let (cold, t) ← ask env a fine
  must "the boundary of another environment is not used" (t ≥ sleepMs && same cold settled)
  IO.println "CAD kept boundary controls passed"
