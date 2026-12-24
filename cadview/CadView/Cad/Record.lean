/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean

/-!
# The record that each `#cad` leaves

Each `#cad` command adds a definition that holds its term (`Record.decl`, of type
`LeanKernel.Solid` or `LeanKernel.Res LeanKernel.Solid`) and a record of it in the environment, so
that another tool can list the solids of a file and evaluate one without parsing the text again.
`CadView.Cad.records` gives the records of the file that is being elaborated, in the order of its
commands.

## Main definitions

* `CadView.Cad.Record`: one record.
* `CadView.Cad.records`: the records of a file.

## Tags

CAD, environment extension
-/

namespace CadView.Cad

open Lean

/-- The record of one `#cad` command. -/
structure Record where
  /-- The definition that holds the command's term. -/
  decl : Lean.Name
  /-- The offset of the term's first byte in the UTF-8 text that Lean reads: the file's text with
  its line endings made LF, which differs from the file's bytes when it has CRLF line endings. -/
  start : Nat
  /-- The offset one past the term's last byte. -/
  stop : Nat
  /-- True when the term is the result of an operation, of type `LeanKernel.Res LeanKernel.Solid`,
  false when it is of type `LeanKernel.Solid`. -/
  result : Bool
  /-- True when the term is a loft: of type `LeanKernel.Res LeanKernel.Loft` when `result` is true,
  else `LeanKernel.Loft`. -/
  loft : Bool := false
  /-- True when the loft is a recipe with solids, of type `LeanKernel.Loft.Built`. -/
  built : Bool := false
  /-- True when the term is a part of several bodies: of type `LeanKernel.Res LeanKernel.Bodies` when
  `result` is true, else `LeanKernel.Bodies`. -/
  bodies : Bool := false
  /-- The colors that the command gives to bodies: the name of the body and red, green and blue, a
  byte each. -/
  colors : Array (String × UInt32) := #[]
  /-- Why the term is not evaluated, in the words of `#cad`'s error, or `none`: a term that `#cad`
  does not evaluate (its error says why: a proof that rests on `sorry` or another axiom, a scan
  stopped at its budget, a declaration that Lean's kernel does not accept again or that it was not
  asked to check, a name of the compiler's own code) is not evaluated in any process, and the CAD
  worker, which records the term without evaluating it, draws no scene and no picture of it. -/
  refused? : Option String := none
  deriving Inhabited, Repr, BEq

/-- The records of the `#cad` commands. The records of imported modules are not kept. -/
initialize recordExt : SimplePersistentEnvExtension Record (Array Record) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun _ => #[]
  }

/-- The records of the `#cad` commands of the file that `env` elaborates, in the order of the
commands. -/
def records (env : Environment) : Array Record :=
  (recordExt.getEntries env).toArray.reverse

end CadView.Cad
