/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.CadAnswer

/-!
# The CAD worker's answer to which kinds a loft can have

The answer to `Req.cadLoft` (`Ideil.Engine.Protocol.CadLoftData`), from the information trees of the
document's commands (`Ideil.Kernel.CommandEnv.tree?`), through the entry point
`CadView.Cad.LoftKind.view`, which the document's own import of `CadView` brings
(`Ideil.Engine.CadAnswer.evalEntry`).

## Main definitions

* `Ideil.Engine.LoftAnswer.answer`: the handler of the request.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.Engine.LoftAnswer

open Lean Protocol CadAnswer

/-- What the entry point gives: the start of the call, the start and the end of its arguments,
their text now, and the choices: name, title, whether it is in force, why it cannot be made, and the
new text. -/
abbrev Found := (Nat × Nat) × (Nat × Nat) × (Nat × Nat) × String ×
  Array (String × String × Bool × Option String × String)

/-- The type of `CadView.Cad.LoftKind.view`: `Lean.Environment → Lean.Options →
Array (Option Lean.Elab.InfoTree) → Lean.Name → BaseIO (Except String Found)`. -/
def loftType : Expr :=
  let optionT (a : Expr) : Expr := mkApp (.const ``Option [.zero]) a
  let place := prodT (tc ``Nat) (tc ``Nat)
  let choice := prodT (tc ``String) <| prodT (tc ``String) <| prodT (tc ``Bool) <|
    prodT (optionT (tc ``String)) (tc ``String)
  let found := prodT place <| prodT place <| prodT place <|
    prodT (tc ``String) (arrayT choice)
  arrowT (tc ``Lean.Environment) <| arrowT (tc ``Lean.Options) <|
    arrowT (arrayT (optionT (tc ``Lean.Elab.InfoTree))) <| arrowT (tc ``Lean.Name) <|
      baseIOT (exceptT found)

/-- The answer to `Req.cadLoft version decl`. -/
def loftAt (eng : Engine) (doc : Doc) (version : Nat) (decl : Name) : IO Resp := do
  match ← elabAt eng doc version with
  | .error e => return .error e
  | .ok (r, _) =>
    let env := envOf r decl
    match evalEntry (Environment → Options → Array (Option Elab.InfoTree) → Name →
        BaseIO (Except String Found)) env `CadView.Cad.LoftKind.view loftType with
    | .error e => return .error e
    | .ok f =>
      match ← f env {} (r.commands.map (·.tree?)) decl with
      | .error e => return .error e
      | .ok (call, a, b, oldText, choices) =>
        if choices.size > maxLoftChoices then return .error "the loft has too many choices"
        let choices := choices.map fun (id, title, now, why?, newText) =>
          { id, title, now, why?, newText : CadLoftChoice }
        return .cadLoft { version, decl, call := ⟨call.1, call.2⟩
                          range := ⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩⟩, oldText, choices }

/-- The handler of `Req.cadLoft`, `none` for any other request. -/
def answer (eng : Engine) (doc : Doc) : Req → Option (IO Resp)
  | .cadLoft v decl => some (loftAt eng doc v decl)
  | _ => none

end Ideil.Engine.LoftAnswer
