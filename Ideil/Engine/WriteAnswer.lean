/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.CadAnswer

/-!
# The CAD worker's answer to a change of the features

The answer to `Req.cadEdit` (`Ideil.Engine.Protocol.CadEdits`), from the information trees of the
document's commands, through the entry point `CadView.Cad.Write.write`, which the document's own
import of `CadView` brings (`Ideil.Engine.CadAnswer.evalEntry`). The request and the answer pass
through it as JSON. Nothing is written here: the editor puts the edits into the document.

## Main definitions

* `Ideil.Engine.WriteAnswer.answer`: the handler of the request.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.Engine.WriteAnswer

open Lean Protocol CadAnswer

/-- The type of `CadView.Cad.Write.write`: `Lean.Environment → Lean.Options →
Array (Option Lean.Elab.InfoTree) → Lean.Json → BaseIO (Except String Lean.Json)`. -/
def writeType : Expr :=
  arrowT (tc ``Lean.Environment) <| arrowT (tc ``Lean.Options) <|
    arrowT (arrayT (mkApp (.const ``Option [.zero]) (tc ``Lean.Elab.InfoTree))) <|
      arrowT (tc ``Lean.Json) <| baseIOT (exceptT (tc ``Lean.Json))

/-- The answer `j` of the entry point for the document at `version`. -/
def editsOf (version : Nat) (j : Json) : Except String CadEdits := do
  let place (j : Json) (key : String) : Except String Pos := do
    match ← j.getObjValAs? (Array Nat) key with
    | #[line, col] => return ⟨line, col⟩
    | _ => throw "a place needs a line and a column"
  let edits ← (← j.getObjValAs? (Array Json) "edits").mapM fun e => do
    return { range := ⟨← place e "start", ← place e "stop"⟩
             oldText := ← e.getObjValAs? String "oldText"
             newText := ← e.getObjValAs? String "newText" : CadEdit }
  return { version, edits, select := ← j.getObjValAs? String "select"
           title := ← j.getObjValAs? String "title", note := ← j.getObjValAs? String "note" }

/-- The answer to `Req.cadEdit version edit`. -/
def editAt (eng : Engine) (doc : Doc) (version : Nat) (edit : Core.Cad.FeatureEdit) : IO Resp := do
  match ← elabAt eng doc version with
  | .error e => return .error e
  | .ok (r, _) =>
    match evalEntry (Environment → Options → Array (Option Elab.InfoTree) → Json →
        BaseIO (Except String Json)) r.finalEnv `CadView.Cad.Write.write writeType with
    | .error e => return .error e
    | .ok f =>
      match (← f r.finalEnv {} (r.commands.map (·.tree?)) (toJson edit)).bind (editsOf version) with
      | .error e => return .error e
      | .ok es => return .cadEdits es

/-- The handler of `Req.cadEdit`, `none` for any other request. -/
def answer (eng : Engine) (doc : Doc) : Req → Option (IO Resp)
  | .cadEdit v e => some (editAt eng doc v e)
  | _ => none

end Ideil.Engine.WriteAnswer
