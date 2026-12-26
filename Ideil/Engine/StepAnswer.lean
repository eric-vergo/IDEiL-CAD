/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.CadAnswer

/-!
# The CAD worker's answer with STEP files

The answer to `Req.cadStep`: the STEP files of a solid or of bodies of a part, written into the
folder of the CAD worker's files, and what leancad's check of each gave
(`Ideil.Engine.Protocol.CadStepCheck`). The entry point is `CadView.Cad.SeveralStep.files`, which
the document's own import of `CadView` brings (`Ideil.Engine.CadAnswer.evalEntry`).

## Main definitions

* `Ideil.Engine.StepAnswer.answer`: the handler of the request.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.Engine.StepAnswer

open Lean Protocol CadAnswer

/-- What the entry point gives for each file: the name of its body, the text, the accuracy of the
check as a power of ten, what the check did not show, and whether the edges fit. -/
abbrev Made := Array (String × String × Int × List String × Bool)

/-- The type of `CadView.Cad.SeveralStep.files`. -/
abbrev Files := Environment → Options → Name → String → Array String → Bool →
  BaseIO (Except String Made)

/-- The type of `CadView.Cad.SeveralStep.files`, as an expression: that of `Files`. -/
def filesType : Expr :=
  let listS := mkApp (.const ``List [.zero]) (tc ``String)
  let made := arrayT <| prodT (tc ``String) <| prodT (tc ``String) <| prodT (tc ``Int) <|
    prodT listS (tc ``Bool)
  arrowT (tc ``Lean.Environment) <| arrowT (tc ``Lean.Options) <| arrowT (tc ``Lean.Name) <|
    arrowT (tc ``String) <| arrowT (arrayT (tc ``String)) <| arrowT (tc ``Bool) <| baseIOT <|
      exceptT made

/-- The extension of a STEP file. -/
def stepExt : String := "step"

/-- The answer to `Req.cadStep version decl dir name only joined`. -/
def stepAt (eng : Engine) (doc : Doc) (version : Nat) (decl : Name) (dir : System.FilePath)
    (name : String) (only : Array String) (joined : Bool) : IO Resp := do
  match ← elabAt eng doc version with
  | .error e => return .error e
  | .ok (r, _) =>
    let env := envOf r decl
    match evalEntry Files env `CadView.Cad.SeveralStep.files filesType with
    | .error e => return .error e
    | .ok f =>
      match ← f env {} decl name only joined with
      | .error e => return .error e
      | .ok made =>
        let files ← made.mapM fun (body, text, places, left, fitted) => do
          let step := { places, left := left.toArray.extract 0 maxStepLeft, fitted : CadStepCheck }
          let sha256 ← writeAnswer dir stepExt text.toUTF8
          return { body, sha256, step? := some step : CadPrintFile }
        return .cadPrints version files

/-- The handler of `Req.cadStep`, `none` for any other request. -/
def answer (eng : Engine) (doc : Doc) : Req → Option (IO Resp)
  | .cadStep v decl dir name only joined => some (stepAt eng doc v decl dir name only joined)
  | _ => none

end Ideil.Engine.StepAnswer
