/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Scene.Decode
import Ideil.Project.CadWorker

/-!
# A CAD worker's scene, decoded

The bytes of a scene answer (`Ideil.Project.CadWorker.Answer`), already checked against their hash,
decoded with the bounded decoder of the scene format (`CadView.Scene.decode`, its default caps).
The hash ties the bytes to the worker's answer, not to anything trusted: the worker runs the
folder's code, so every check of the decoder applies.

## Main definitions

* `Ideil.Project.CadWorker.Answer.scene`: the scene of an answer.
-/

namespace Ideil.Project.CadWorker

/-- The scene of the answer `a` (`CadView.Scene.decode`), or why there is none: `a` is a picture, or
the decoder refuses its bytes. -/
def Answer.scene (a : Answer) : Except String CadView.Scene :=
  match a.kind with
  | .scene .. =>
    match CadView.Scene.decode a.bytes with
    | .ok s => .ok s
    | .error e => .error s!"the CAD worker's scene is refused: {e.text}"
  | .picture .. => .error "a picture, not a scene"

end Ideil.Project.CadWorker
