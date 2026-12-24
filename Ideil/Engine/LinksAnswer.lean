/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.CadAnswer

/-!
# The CAD worker's answer to which source text made a face

The answer to `Req.cadLinks` (`Ideil.Engine.Protocol.CadLinks`), from the information trees of the
document's commands (`Ideil.Kernel.CommandEnv.tree?`), through the entry point
`CadView.Cad.Source.links`, which the document's own import of `CadView` brings
(`Ideil.Engine.CadAnswer.evalEntry`).

The answer counts the faces of one scene, so it is given only for a scene of the version that the
request names: the last one that the worker sent, or the one it makes again.

## Main definitions

* `Ideil.Engine.LinksAnswer.answer`: the handler of the request.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.Engine.LinksAnswer

open Lean Protocol CadAnswer

/-- A piece as the entry point gives it: its key, its module, the line and column of its start and
of its end, and the place of the piece around it. -/
abbrev Part := String × Option Name × (Nat × Nat) × (Nat × Nat) × Option Nat

/-- What the entry point gives: the pieces, those of each face, and for each face how many, at
the start of its list, made it. -/
abbrev Found := Array Part × Array (Array Nat) × Array Nat

/-- `Option α` of a type of `Type`. -/
def optionT (a : Expr) : Expr := mkApp (.const ``Option [.zero]) a

/-- The type of `CadView.Cad.Source.links`: `Lean.Environment → Lean.Options →
Array (Option Lean.Elab.InfoTree) → Lean.Name → BaseIO (Except String Found)`. -/
def linksType : Expr :=
  let place := prodT (tc ``Nat) (tc ``Nat)
  let part := prodT (tc ``String) <| prodT (optionT (tc ``Name)) <| prodT place <|
    prodT place (optionT (tc ``Nat))
  let found := prodT (arrayT part) <| prodT (arrayT (arrayT (tc ``Nat))) (arrayT (tc ``Nat))
  arrowT (tc ``Lean.Environment) <| arrowT (tc ``Lean.Options) <|
    arrowT (arrayT (optionT (tc ``Lean.Elab.InfoTree))) <| arrowT (tc ``Lean.Name) <|
      baseIOT (exceptT found)

/-- The answer to `Req.cadLinks version decl sceneHash`. -/
def linksAt (scenes : Scenes) (eng : Engine) (doc : Doc) (version : Nat) (decl : Name)
    (sceneHash : String) : IO Resp := do
  match ← elabAt eng doc version with
  | .error e => return .error e
  | .ok (r, _) =>
    let env := envOf r decl
    if sceneHash.isEmpty then return .error "links need the scene that they are of"
    if let .error e ← pictureScene scenes env version decl sceneHash then
      return .error s!"no links to the source: {e}"
    match evalEntry (Environment → Options → Array (Option Elab.InfoTree) → Name →
        BaseIO (Except String Found)) env `CadView.Cad.Source.links linksType with
    | .error e => return .error e
    | .ok f =>
      match ← f env {} (r.commands.map (·.tree?)) decl with
      | .error e => return .error s!"no links to the source: {e}"
      | .ok (parts, faces, made) =>
        if parts.size > maxLinkParts || faces.any (·.size > maxLinksPerFace) then
          return .error "no links to the source: too many pieces"
        let parts := parts.map fun (key, module?, a, b, parent?) =>
          { key, module?, range? := some ⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩⟩, parent? : CadLinkPart }
        return .cadLinks { version, decl, sceneHash, parts, faces, made }

/-- The handler of `Req.cadLinks`, `none` for any other request. `scenes` holds the last scene that
the worker sent. -/
def answer (scenes : Scenes) (eng : Engine) (doc : Doc) : Req → Option (IO Resp)
  | .cadLinks v decl h => some (linksAt scenes eng doc v decl h)
  | _ => none

end Ideil.Engine.LinksAnswer
