/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Step

/-!
# The bodies of a part as STEP files

`CadView.Cad.SeveralStep.files` is an entry point of IDEiL's CAD worker: the STEP file of a solid or
a loft (`CadView.Cad.Step.file`), or those of the bodies of a part, or of the ones chosen: one file
with all of them or one for each. Each body is a solid with its name. leancad writes the solids,
reads the text back and compares it with them (`LeanKernel.Step.checked`), as for a single solid.
The names are in the text before it is read back. That each solid has the name of its own body is
not a part of leancad's comparison: `named` writes the name into the entities that the body made.

The arguments and results are of types of Lean's core library.

## Main definitions

* `CadView.Cad.SeveralStep.ofBodies`: the file of bodies.
* `CadView.Cad.SeveralStep.files`: the entry point.
-/

namespace CadView.Cad.SeveralStep

open Lean LeanKernel

/-- The four or eight hexadecimal digits of the code point `n`. -/
private def digits (n width : Nat) : String :=
  let ds := (Nat.toDigits 16 n).map Char.toUpper
  String.ofList (List.replicate (width - ds.length) '0' ++ ds)

/-- `t` as a text of a STEP file, without the quotes around it: a quote and a backslash stand twice,
and a character that is not a printing one of ASCII is written by its code point (ISO 10303-21,
with `\X` and the number of its bytes). -/
def text (t : String) : String :=
  t.foldl (init := "") fun out c =>
    if c == '\'' || c == '\\' then (out.push c).push c
    else if ' ' ≤ c && c ≤ '~' then out.push c
    else
      let bytes := if c.toNat < 0x10000 then 2 else 4
      s!"{out}\\X{bytes}\\{digits c.toNat (2 * bytes)}\\X0\\"

/-- What writes the solids that `body` writes, each under the name `name`. -/
def named (name : String) (body : LeanKernel.Step.W (List Nat)) :
    LeanKernel.Step.W (List Nat) := do
  modify ({ · with points := [] })
  let solids ← body
  for n in solids do
    let some line := (← get).lines[n - LeanKernel.Step.first]?
      | refuse .unsupported "a solid without an entity"
    let some kind := ["MANIFOLD_SOLID_BREP", "BREP_WITH_VOIDS"].find? fun k =>
        line.startsWith (k ++ "('',")
      | refuse .unsupported "a solid whose entity has no place for a name"
    let line := s!"{kind}('{text name}'," ++ (line.drop (kind.length + 4)).toString
    modify fun s => { s with lines := s.lines.set! (n - LeanKernel.Step.first) line }
  return solids

/-- The STEP file of the bodies `l` under the name `name`, each as a solid with its own name, and
what the check of the file gave. -/
def ofBodies (name : String) (l : List (String × Brep)) : Res (String × Reread.Verdict) := do
  if l.isEmpty then refuse .invalid "no body is chosen"
  if let some (n, _) := l.find? (!·.2.closed) then
    refuse .unclosed s!"the boundary of the body {n.quote} does not close"
  LeanKernel.Step.checked name do
    return (← l.mapM fun (n, b) => named n (LeanKernel.Step.body b)).flatten

/-- The STEP file of the one body `x` that is in floating point, as that of a single one
(`CadView.Cad.Step.ofBuilt`): the check of a file is about solids of one of the two kinds, so such a
body is not written beside others. -/
def ofShown (x : Body) (b : Loft.Built) : Res (String × Reread.Verdict) :=
  b.making fun s => do
    (LeanKernel.Step.checked x.name (named x.name (← s.net).body)).mapError toString

/-- The STEP file of the bodies `l`, of which one can be in floating point only when it is alone. -/
def ofChosen (name : String) (l : List Body) : Res (String × Reread.Verdict) := do
  if let some x := l.find? (·.shown.isSome) then
    let [y] := l | refuse .unsupported s!"the body {x.name} is in floating point, and is written \
      in a file of its own: choose one file for each body"
    if let some b := y.shown then return ← ofShown y b
  ofBodies name (← l.mapM fun x => return (x.name, ← x.boundary.get))

/-- The STEP files of the solid or the part `decl` (`CadView.Cad.View.shapeOf`). Of a part they hold
the bodies named in `only`, or all of them when it is empty: together in one file when `joined`,
else in one for each. `name` is the name of the product in a file with the whole; a file of one body
has that of the body. For each file the result has the name of its body, empty for a file with the
whole, the text, the accuracy of the check, what it did not show and whether the edges fit
(`Step.Written`, in full because IDEiL compares the type as it is written). When one body cannot be
written there is no file, and the reason names it. -/
def files (env : Environment) (opts : Options) (decl : Name) (name : String) (only : Array String)
    (joined : Bool) :
    BaseIO (Except String (Array (String × String × Int × List String × Bool))) := do
  let (env, r) ← match ← View.shapeOf env opts decl with
    | .error e => return .error e
    | .ok x => pure x
  if !r.bodies then return (Step.file env opts r name).map fun f => #[("", f)]
  return (evalBodies env opts r.decl r.result fun part => do
    let l ← ((do
      let bodies ← part
      bodies.refuseUnknown only.toList
      let l := bodies.list.filter fun x => View.exportBody only x.name
      if l.isEmpty then refuse .invalid "no body is chosen"
      return l : Res (List Body))).mapError toString
    if joined then return #[("", ← Step.ofChecked (ofChosen name l))]
    -- The bodies are independent of each other, so they are written side by side.
    let tasks := l.toArray.map fun x =>
      (x.name, Task.spawn fun _ => Step.ofChecked (ofChosen x.name [x]))
    tasks.mapM fun (n, t) => return (n, ← t.get.mapError (s!"the body “{n}”: {·}"))).bind id

end CadView.Cad.SeveralStep
