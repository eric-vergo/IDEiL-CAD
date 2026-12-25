/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Step

/-!
# Several bodies as one STEP file

`CadView.Cad.SeveralStep.file` is an entry point of IDEiL's CAD worker: the STEP file of a solid or
a loft (`CadView.Cad.Step.file`), or of the bodies of a part, or of the ones chosen, each as a solid
with the name of its body. leancad writes the
solids, reads the text back and compares it with them (`LeanKernel.Step.checked`), as for a single
solid. The names are in the text before it is read back. That each solid has the name of its own
body is not a part of leancad's comparison: `named` writes the name into the entities that the body
made.

The arguments and results are of types of Lean's core library.

## Main definitions

* `CadView.Cad.SeveralStep.ofBodies`: the file of bodies.
* `CadView.Cad.SeveralStep.file`: the entry point.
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

/-- The STEP file of the solid or the part `decl` (`CadView.Cad.View.shapeOf`). Of a part it holds
the bodies named in `only`, or all of them when it is empty. `name` is the name of the product in
the file. The result is the text; the accuracy of the check, as the power of ten that it is the
reciprocal of; what the check did not show, empty when it showed that the file is one of the bodies;
and whether it showed at least that the edges fit. -/
def file (env : Environment) (opts : Options) (decl : Name) (name : String) (only : Array String) :
    BaseIO (Except String (String × Int × List String × Bool)) := do
  let (env, r) ← match ← View.shapeOf env opts decl with
    | .error e => return .error e
    | .ok x => pure x
  if !r.bodies then return Step.file env opts r name
  return (evalBodies env opts r.decl r.result fun part => Id.run do
    match (do
      let bodies ← part
      bodies.refuseUnknown only.toList
      let l := bodies.list.filter fun x => only.isEmpty || only.contains x.name
      if let some x := l.find? (·.shown.isSome) then
        let [y] := l | refuse .unsupported s!"the body {x.name} is in floating point, and is \
          written in a file of its own: show it alone, or hide it, and export again"
        if let some b := y.shown then return ← ofShown y b
      ofBodies name (← l.mapM fun x => return (x.name, ← x.boundary.get)) : Res _) with
    | .error e => return Except.error (toString e)
    | .ok (t, v) => return .ok (t, v.places, v.left, v.fitted)).bind id

end CadView.Cad.SeveralStep
