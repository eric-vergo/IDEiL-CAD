/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Lean
import Sketch
import LeanKernel.Trace

/-!
# Floating-point isolation of the exact sketch library

Inspect the declarations that Lean imported from each module of `Sketch`. Visit all names
in their elaborated types and bodies, including the dependencies of each referenced constant.
A numeric import is an error even when no declaration uses it.
-/

open Lean

/-- Find a path from a root to either floating-point type in the imported declarations. -/
private def floating (env : Environment) (roots : Array Name) : Elab.Command.CommandElabM (Option (List Name)) := do
  let mut seen : NameSet := {}
  let mut todo := roots.map fun n => [n]
  while let some (name :: path) := todo.back? do
    todo := todo.pop
    if seen.contains name then continue
    if name == ``Float || name == ``Float32 then return some (name :: path).reverse
    seen := seen.insert name
    let some info := env.find? name | throwError "unavailable constant {name}"
    for next in info.getUsedConstantsAsSet do
      todo := todo.push (next :: name :: path)
  return none

/-- The result type is inferred. The scanner must see the conversion through its body. -/
private def inferred := (1 : LeanKernel.Surd).float

/-- Even with an integer result, a conversion in a referenced constant must be visible. -/
private def indirect : UInt64 := inferred.toUInt64

run_cmd do
  let env ← getEnv
  for name in #[``inferred, ``indirect] do
    unless (← floating env #[name]).isSome do throwError "missed a conversion in {name}"
  let mut roots := #[]
  for (m, i) in env.header.moduleNames.zipIdx do
    if `SketchNumeric |>.isPrefixOf m then throwError "unexpected numeric import {m}"
    if `Sketch |>.isPrefixOf m then
      roots := roots ++ env.header.moduleData[i]!.constNames
  unless roots.contains ``Sketch.check && roots.contains ``Sketch.solve do
    throwError "the exact solver or checker is absent"
  if let some path ← floating env roots then
    throwError "floating-point dependency: {path}"
