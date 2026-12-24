/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.View

/-!
# A solid as a STEP file

`CadView.Cad.Step.file` is an entry point of IDEiL's CAD worker, as those of `CadView.Cad.View`: the
STEP file of one solid of a `#cad` command, with what leancad's check of that file gave. leancad
reads the text of the file back and compares it with the solid (`LeanKernel.Step.checked`). A file
that contradicts its solid is refused. What the check could not decide is in the answer, and in the
description that the file itself holds.

The arguments and results are of types of Lean's core library.
-/

namespace CadView.Cad.Step

open Lean LeanKernel

/-- A file and its check: the text; the accuracy of the check, as the power of ten that it is the
reciprocal of; what the check did not show, empty when it showed that the file is one of the solid;
and whether it showed at least that the edges fit. -/
abbrev Written := String × Int × List String × Bool

/-- What `LeanKernel.Step.checked` gives, as a `Written`. -/
def ofChecked (r : Res (String × Reread.Verdict)) : Except String Written :=
  match r with
  | .ok (text, v) => .ok (text, v.places, v.left, v.fitted)
  | .error e => .error (toString e)

/-- The file of a solid under the name `name`. -/
def ofSolid (name : String) (r : Res Solid) : Except String Written := do
  let (_, b) ← View.boundaryOf r
  ofChecked (LeanKernel.Step.fileChecked name [b])

/-- The file of a loft under the name `name`. -/
def ofLoft (name : String) (r : Res Loft) : Except String Written := do
  let t ← r.mapError (Measure.loftRefused ++ ·.why)
  let body ← t.written.mapError (Measure.loftRefused ++ ·)
  ofChecked (LeanKernel.Step.checked name body)

/-- The file of a loft with solids under the name `name`. -/
def ofBuilt (name : String) (b : Loft.Built) : Except String Written :=
  (b.making fun s => do ofChecked (LeanKernel.Step.checked name (← s.net).body)).mapError
    (Measure.loftRefused ++ ·.why)

/-- The STEP file of the solid of the `#cad` command whose definition is `decl`, with its check
(`Written`, spelled out as the worker compares the type), or why there is none. `name` is the name of
the product in the file. -/
def file (env : Environment) (opts : Options) (decl : Name) (name : String) :
    Except String (String × Int × List String × Bool) := do
  let r ← View.recordOf env decl
  let out ← if r.loft then
      if r.built then evalBuilt env opts decl (ofBuilt name)
      else evalLoft env opts decl r.result (ofLoft name)
    else evalWith env opts decl r.result (ofSolid name)
  out

end CadView.Cad.Step
