/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import SketchView.Source

/-!
# The record that each `#sketch` leaves

Each `#sketch` command adds a definition that holds its term, of type `Sketch`, and a record of it
in the environment, so that another tool can list the sketches of a file and evaluate one without
parsing the text again. `SketchView.records` gives the records of the file that is being elaborated,
in the order of its commands.

## Main definitions

* `SketchView.Record`: one record.
* `SketchView.records`: the records of a file.
-/

namespace SketchView

open Lean

/-- The record of one `#sketch` command. Offsets count the bytes of the text that Lean reads: the
file's text with its line endings made LF. -/
structure Record where
  /-- The definition that holds the command's term. -/
  decl : Name
  /-- The term. -/
  range : Span
  /-- The `sketch do` block of the file that writes the sketch, when there is one. -/
  block? : Option Block := none
  /-- Why the term is not evaluated, in the words of the command's error, or `none`. -/
  refused? : Option String := none
deriving Inhabited, Repr

/-- The records of the `#sketch` commands. The records of imported modules are not kept. -/
initialize recordExt : SimplePersistentEnvExtension Record (Array Record) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun _ => #[]
  }

/-- The records of the `#sketch` commands of the file that `env` elaborates, in the order of the
commands. -/
def records (env : Environment) : Array Record :=
  (recordExt.getEntries env).toArray.reverse

end SketchView
