/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean

/-!
# Which source text made a face

`CadView.Cad.Source.links` is an entry point of IDEiL's CAD worker, as those of
`CadView.Cad.View`: the worker finds it by name in the environment of the user's file and evaluates
it after it has checked that it is declared here with the type it expects. This version names no
source text.

## Main definitions

* `CadView.Cad.Source.links`: the entry point.

## Tags

CAD, source, information tree
-/

namespace CadView.Cad.Source

open Lean

/-- The source parts of the solid `decl` and, for each face in the order of the scene, the places
of the parts that made its surface, the innermost first. A part is: its key, the module that holds
it (`none`: this file), its byte offsets in the text that Lean reads there, and the part around
it. -/
def links (_env : Environment) (_opts : Options) (_trees : Array (Option Elab.InfoTree))
    (_decl : Name) : Except String
      (Array (String × Option Name × Nat × Nat × Option Nat) × Array (Array Nat)) :=
  .ok (#[], #[])

end CadView.Cad.Source
