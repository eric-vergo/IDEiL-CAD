/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.CadAnswer

/-!
# The CAD worker's answer with files for a 3D printer

The answer to `Req.cadPrint`: the STL or 3MF files of a solid or of bodies of a part, written into
the folder of the CAD worker's files, with the lines that tell a user what each holds
(`Ideil.Engine.Protocol.CadPrintFile`). The entry point is `CadView.Cad.Print.files`, which the
document's own import of `CadView` brings (`Ideil.Engine.CadAnswer.evalEntry`).

## Main definitions

* `Ideil.Engine.PrintAnswer.answer`: the handler of the request.

## References

* `docs/design/cad-print.md`: the files for 3D printing.
-/

namespace Ideil.Engine.PrintAnswer

open Lean Protocol CadAnswer

/-- What the entry point gives for each file: the name of its body, its bytes, the number of its
triangles, the lines that a user needs first and the others. -/
abbrev Made := Array (String × ByteArray × Nat × Array String × Array String)

/-- The type of `CadView.Cad.Print.files`. -/
abbrev Files := Environment → Options → Name → String → Bool → UInt64 → Array String → Bool →
  BaseIO (Except String Made)

/-- The type of `CadView.Cad.Print.files`, as an expression: that of `Files`. -/
def filesType : Expr :=
  let made := arrayT <| prodT (tc ``String) <| prodT (tc ``ByteArray) <| prodT (tc ``Nat) <|
    prodT (arrayT (tc ``String)) (arrayT (tc ``String))
  arrowT (tc ``Lean.Environment) <| arrowT (tc ``Lean.Options) <| arrowT (tc ``Lean.Name) <|
    arrowT (tc ``String) <| arrowT (tc ``Bool) <| arrowT (tc ``UInt64) <|
      arrowT (arrayT (tc ``String)) <| arrowT (tc ``Bool) <| baseIOT <| exceptT made

/-- The extension of the files, 3MF or STL. -/
def extension (threeMf : Bool) : String := if threeMf then "3mf" else "stl"

/-- The answer to `Req.cadPrint version decl dir name threeMf deviation only joined`. -/
def printAt (eng : Engine) (doc : Doc) (version : Nat) (decl : Name) (dir : System.FilePath)
    (name : String) (threeMf : Bool) (deviation : UInt64) (only : Array String) (joined : Bool) :
    IO Resp := do
  match ← elabAt eng doc version with
  | .error e => return .error e
  | .ok (r, _) =>
    let env := envOf r decl
    match evalEntry Files env `CadView.Cad.Print.files filesType with
    | .error e => return .error e
    | .ok f =>
      match ← f env {} decl name threeMf deviation only joined with
      | .error e => return .error e
      | .ok made =>
        let files ← made.mapM fun (body, bytes, triangles, brief, words) => do
          let sha256 ← writeAnswer dir (extension threeMf) bytes
          return { body, sha256, triangles, brief, words : CadPrintFile }
        return .cadPrints version files

/-- The handler of `Req.cadPrint`, `none` for any other request. -/
def answer (eng : Engine) (doc : Doc) : Req → Option (IO Resp)
  | .cadPrint v decl dir name threeMf deviation only joined =>
    some (printAt eng doc v decl dir name threeMf deviation only joined)
  | _ => none

end Ideil.Engine.PrintAnswer
