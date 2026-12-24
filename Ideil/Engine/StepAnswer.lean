/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.CadAnswer

/-!
# The CAD worker's answer with a STEP file

The answer to `Req.cadStep`: the STEP file of a solid or of bodies of a part, written into the
folder of the CAD worker's files, and what leancad's check of it gave
(`Ideil.Engine.Protocol.CadStepCheck`). The entry point is `CadView.Cad.SeveralStep.file`, which the
document's own import of `CadView` brings (`Ideil.Engine.CadAnswer.evalEntry`).

## Main definitions

* `Ideil.Engine.StepAnswer.answer`: the handler of the request.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.Engine.StepAnswer

open Lean Protocol CadAnswer

/-- What the entry point gives: the text of the file, the accuracy of the check as a power of ten,
what the check did not show, and whether the edges fit. -/
abbrev Written := String × Int × List String × Bool

/-- The type of `CadView.Cad.SeveralStep.file`: `Lean.Environment → Lean.Options → Lean.Name →
String → Array String → BaseIO (Except String Written)`. -/
def stepType : Expr :=
  let listS := mkApp (.const ``List [.zero]) (tc ``String)
  let written := prodT (tc ``String) <| prodT (tc ``Int) <| prodT listS (tc ``Bool)
  arrowT (tc ``Lean.Environment) <| arrowT (tc ``Lean.Options) <| arrowT (tc ``Lean.Name) <|
    arrowT (tc ``String) <| arrowT (arrayT (tc ``String)) <| baseIOT <| exceptT written

/-- The extension of a STEP file. -/
def stepExt : String := "step"

/-- The answer to `Req.cadStep version decl dir name only`. -/
def stepAt (eng : Engine) (doc : Doc) (version : Nat) (decl : Name) (dir : System.FilePath)
    (name : String) (only : Array String) : IO Resp := do
  match ← elabAt eng doc version with
  | .error e => return .error e
  | .ok (r, _) =>
    let env := envOf r decl
    match evalEntry (Environment → Options → Name → String → Array String →
        BaseIO (Except String Written)) env `CadView.Cad.SeveralStep.file stepType with
    | .error e => return .error e
    | .ok f =>
      match ← f env {} decl name only with
      | .error e => return .error e
      | .ok (text, places, left, fitted) =>
        let b := text.toUTF8
        let step := { places, left := left.toArray.extract 0 maxStepLeft, fitted : CadStepCheck }
        return .cadFile { version, sha256 := ← writeAnswer dir stepExt b, bytes := b.size,
                          step? := some step }

/-- The handler of `Req.cadStep`, `none` for any other request. -/
def answer (eng : Engine) (doc : Doc) : Req → Option (IO Resp)
  | .cadStep v decl dir name only => some (stepAt eng doc v decl dir name only)
  | _ => none

end Ideil.Engine.StepAnswer
