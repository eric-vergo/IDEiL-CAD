/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.CadAnswer

/-!
# The CAD worker's answers about a sketch

The answers to `Req.cadSketch` and `Req.cadDrag` (`Ideil.Engine.Protocol.CadSketchData`), through
entry points of the module `SketchView.View`. This version of the worker gives no sketches, and says
so.

## Main definitions

* `Ideil.Engine.SketchAnswer.Kept`: what the worker keeps of a sketch from one request to the next.
* `Ideil.Engine.SketchAnswer.answer`: the handler of the requests.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.Engine.SketchAnswer

open Protocol

/-- What the worker keeps of the last sketch, for the moves of a drag: its version and its
definition. -/
abbrev Kept := IO.Ref (Option (Nat × Lean.Name))

/-- Nothing kept yet. -/
def Kept.new : BaseIO Kept := IO.mkRef none

/-- The handler of `Req.cadSketch` and `Req.cadDrag`, `none` for any other request. -/
def answer (_kept : Kept) (_eng : Engine) (_doc : CadAnswer.Doc) : Req → Option (IO Resp)
  | .cadSketch .. | .cadDrag .. => some (return .error "this CAD worker reads no sketches")
  | _ => none

end Ideil.Engine.SketchAnswer
