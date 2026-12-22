/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean

/-!
# Axiom check

Run by `scripts/sketch-proofs.sh gate` once the library is built, as
`lake env lean --run axioms.lean` in this folder. It reads the compiled library and fails when

* a file of `SketchProofs/` is not in the library, so that Lake did not build it;
* a declaration of the library depends on more than Lean's three standard axioms, as an unfinished
  proof (`sorryAx`) or a proof by compiled code (`Lean.ofReduceBool`) does;
* a statement of `SketchProofs/Statements.lean` (a proposition in the namespace `Sketch.Spec`) is
  not the type of a theorem of the library.

It prints the names of the declarations it read, and for each statement its theorem.
-/

open Lean

/-- The three axioms that Lean's own library and Mathlib rest on. -/
def standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- Reads the compiled library and checks it; the exit status is 0 when every check passes. -/
unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `SketchProofs }] {} (loadExts := true)
  let files := (← System.FilePath.walkDir "SketchProofs").filter (·.extension == some "lean")
  let modules := #[`SketchProofs] ++
    files.map fun f => (f.withExtension "").components.foldl .str .anonymous
  let mut bad := false
  for m in modules.filter fun m => !env.header.moduleNames.contains m do
    IO.eprintln s!"axioms: {m} is not part of the library (SketchProofs.lean does not import it)"
    bad := true
  let mine := env.constants.fold (init := #[]) fun (l : Array ConstantInfo) n c =>
    if (env.getModuleIdxFor? n).any fun i => modules.contains env.header.moduleNames[i]! then
      l.push c
    else l
  let (axiomsOf, _) ← (mine.mapM fun c => return (c.name, ← collectAxioms c.name) :
    CoreM _).toIO { fileName := "", fileMap := default } { env }
  for (n, axs) in axiomsOf do
    let more := axs.filter (!standard.contains ·)
    unless more.isEmpty do
      IO.eprintln s!"axioms: {n} rests on {more}"
      bad := true
  let named := mine.filter (!·.name.isInternalDetail) |>.map (·.name) |>.qsort Name.lt
  for n in named do IO.println s!"read {n}"
  let goals := mine.filter fun c => c.name.getPrefix == `Sketch.Spec && c.type.isProp
  if goals.isEmpty then
    IO.eprintln "axioms: no statement was found in the namespace Sketch.Spec"
    bad := true
  for g in goals do
    match mine.find? fun c => (c matches .thmInfo _) && c.type.isConstOf g.name with
    | some t => IO.println s!"{g.name} is proved by {t.name}"
    | none => IO.eprintln s!"axioms: no theorem proves {g.name}"; bad := true
  if mine.isEmpty then bad := true
  IO.println s!"axioms: {if bad then "FAIL" else "PASS"} ({mine.size} declarations, {named.size} \
    of them named above, in {modules.size} files; the others are Lean's own auxiliary ones)"
  return if bad then 1 else 0
