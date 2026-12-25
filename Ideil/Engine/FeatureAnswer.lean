/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.CadAnswer

/-!
# The CAD worker's answers about the features of a part

The answers to `Req.cadFeatures`, `Req.cadState` and `Req.cadPicks`, through the entry points
`CadView.Cad.Feature.list`, `CadView.Cad.Feature.state` and `CadView.Cad.Picks.list`, which the
document's own import of `CadView` brings (`Ideil.Engine.CadAnswer.evalEntry`). Each gives one JSON
text, which is read here as `Ideil.Core.Cad.Features`, `Ideil.Core.Cad.Built` or
`Ideil.Core.Cad.PartPicks`.

The list comes from the elaborated commands alone. A document that does not import `CadView` has no
features: its answer is an empty list, and whoever shows its rows takes the commands from the text.

## Main definitions

* `Ideil.Engine.FeatureAnswer.answer`: the handler of the requests.

## References

* `docs/design/cad-features.md`: how the features are read and shown.
-/

namespace Ideil.Engine.FeatureAnswer

open Lean Protocol CadAnswer
open Ideil.Core.Cad (Features Feature Built)

/-- The type of `CadView.Cad.Feature.list`: `Lean.Environment → Lean.Options →
Array (Option Lean.Elab.InfoTree) → BaseIO (Except String String)`. -/
def listType : Expr :=
  let optionT (a : Expr) : Expr := mkApp (.const ``Option [.zero]) a
  arrowT (tc ``Lean.Environment) <| arrowT (tc ``Lean.Options) <|
    arrowT (arrayT (optionT (tc ``Lean.Elab.InfoTree))) <| baseIOT (exceptT (tc ``String))

/-- The type of `CadView.Cad.Feature.state`:
`Lean.Environment → Lean.Options → Lean.Name → BaseIO (Except String String)`. -/
def stateType : Expr :=
  arrowT (tc ``Lean.Environment) <| arrowT (tc ``Lean.Options) <| arrowT (tc ``Lean.Name) <|
    baseIOT (exceptT (tc ``String))

/-- The features in the JSON text `s`. -/
def readFeatures (version : Nat) (s : String) : Except String Features := do
  let j ← Json.parse s
  return { version, commands := ← j.getObjValAs? (Array Ideil.Core.Cad.Command) "commands"
           features := ← j.getObjValAs? (Array Feature) "features" }

/-- The answer to `Req.cadFeatures version`. -/
def featuresAt (eng : Engine) (doc : Doc) (version : Nat) : IO Resp := do
  match ← elabAt eng doc version with
  | .error e => return .error e
  | .ok (r, _) =>
    let entry := `CadView.Cad.Feature.list
    if (r.finalEnv.find? entry).isNone then return .cadFeatures { version }
    match evalEntry (Environment → Options → Array (Option Elab.InfoTree) →
        BaseIO (Except String String)) r.finalEnv entry listType with
    | .error e => return .error e
    | .ok f =>
      match (← f r.finalEnv {} (r.commands.map (·.tree?))).bind (readFeatures version) with
      | .error e => return .error s!"the features of this file are not known: {e}"
      | .ok fs => return .cadFeatures fs

/-- The entry point for the state of a sketch, `SketchView.View.state`, of the type `stateType`. -/
def sketchState : Name := `SketchView.View.state

/-- The state of a sketch in the JSON text `s`. -/
def readSketch (s : String) : Except String Built := do
  let j ← Json.parse s
  return .sketched (← j.getObjValAs? Ideil.Core.Cad.Drawn "state")
    (← j.getObjValAs? Int "freedom").toNat (← j.getObjValAs? String "why")

/-- The answer to `Req.cadState version decl`. A definition of the type `Sketch` is asked about in
the sketch library, any other one in that of the solids. -/
def stateAt (eng : Engine) (doc : Doc) (version : Nat) (decl : Name) : IO Resp := do
  match ← elabAt eng doc version with
  | .error e => return .error e
  | .ok (r, _) =>
    let env := envOf r decl
    let sketch := (env.find? decl).any (·.type == .const `Sketch []) && env.contains sketchState
    match evalEntry (Environment → Options → Name → BaseIO (Except String String)) env
        (if sketch then sketchState else `CadView.Cad.Feature.state) stateType with
    | .error e => return .error e
    | .ok f =>
      let read (s : String) : Except String Built := do
        if sketch then readSketch s else fromJson? (← Json.parse s)
      match (← f env {} decl).bind read with
      | .error e => return .error s!"the state of {decl} is not known: {e}"
      | .ok b => return .cadState version decl b

/-- The answer to `Req.cadPicks version decl`. -/
def picksAt (eng : Engine) (doc : Doc) (version : Nat) (decl : Name) : IO Resp := do
  match ← elabAt eng doc version with
  | .error e => return .error e
  | .ok (r, _) =>
    let env := envOf r decl
    match evalEntry (Environment → Options → Name → BaseIO (Except String String)) env
        `CadView.Cad.Picks.list stateType with
    | .error e => return .error e
    | .ok f =>
      let read (s : String) : Except String Ideil.Core.Cad.PartPicks := do
        fromJson? (← Json.parse s)
      match (← f env {} decl).bind read with
      | .error e => return .error s!"the names of the edges and faces of {decl} are not known: {e}"
      | .ok x => return .cadPicks version decl x

/-- The handler of the requests, `none` for any other request. -/
def answer (eng : Engine) (doc : Doc) : Req → Option (IO Resp)
  | .cadFeatures v => some (featuresAt eng doc v)
  | .cadState v decl => some (stateAt eng doc v decl)
  | .cadPicks v decl => some (picksAt eng doc v decl)
  | _ => none

end Ideil.Engine.FeatureAnswer
