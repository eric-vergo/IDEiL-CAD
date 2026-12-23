/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.CadAnswer

/-!
# The CAD worker's answer to which source text made a face

The answer to `Req.cadLinks` (`Ideil.Engine.Protocol.CadLinks`), from the information trees of the
document's commands (`Ideil.Kernel.CommandEnv.tree?`), through the entry point
`CadView.Cad.Source.links`. This version of the worker gives no links, and says so.

## Main definitions

* `Ideil.Engine.LinksAnswer.answer`: the handler of the request.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.Engine.LinksAnswer

open Protocol

/-- The handler of `Req.cadLinks`, `none` for any other request. `scenes` holds the last scene that
the worker sent. -/
def answer (_scenes : CadAnswer.Scenes) (_eng : Engine) (_doc : CadAnswer.Doc) :
    Req → Option (IO Resp)
  | .cadLinks .. => some (return .error "this CAD worker gives no links to the source")
  | _ => none

end Ideil.Engine.LinksAnswer
