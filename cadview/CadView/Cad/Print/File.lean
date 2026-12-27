/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Print.Body
import CadView.Cad.Print.ThreeMf

/-!
# The files made of the triangles of bodies

The last step of an export for a 3D printer: from the triangles of each body to the bytes of the STL
or 3MF files, one file for all bodies or one for each. A body without triangles refuses the whole
export, so no file lacks a body. The functions are pure, and this file imports no part of the
command `#cad`: the entry point that evaluates a declaration is `CadView.Cad.Print.files`.

## Main definitions

* `CadView.Cad.Print.Item`: a body to write.
* `CadView.Cad.Print.File`: a finished file.
* `CadView.Cad.Print.make`: the files of bodies.

## References

* `docs/design/cad-print.md`: the files for 3D printing.

## Tags

CAD, 3D printing, STL, 3MF
-/

namespace CadView.Cad.Print

open LeanKernel

/-- Each checked point supplies the three words written by the binary STL encoder.
The decimals on the corresponding 3MF vertex line represent the same coordinates. -/
theorem checked_point {s : Shell} {a : Accuracy} {e : Bool} {v : Except String Float}
    {δ : Float} {p : Printed} (ok : checked s a e v δ = .ok p)
    {i : Nat} {q : F3} (point : p.shell.points[i]? = some q) (b : ByteArray) :
    ∃ (t : Tree) (w : V3 Float32) (x y z : Decimal),
      p.shell.written.inspected = .ok (p.facts, t) ∧
      p.shell.written.points[i]? = some (liftPoint w) ∧
      pushPoint b q = push32 (push32 (push32 b w.x.toBits) w.y.toBits) w.z.toBits ∧
      vertexLine q = s!"<vertex x=\"{x.text}\" y=\"{y.text}\" z=\"{z.text}\"/>" ∧
      x.represents w.x.toFloat ∧ y.represents w.y.toFloat ∧ z.represents w.z.toFloat := by
  let w := writtenPoint q
  obtain ⟨t, ht⟩ := checked_written ok
  refine ⟨t, w, exactDecimal w.x.toFloat, exactDecimal w.y.toFloat, exactDecimal w.z.toFloat,
    ht, ?_, rfl, rfl, exactDecimal_represents _, exactDecimal_represents _,
    exactDecimal_represents _⟩
  simp [Shell.written, point, w]

/-- A format for a 3D printer. -/
inductive Kind where
  /-- Binary STL. -/
  | stl
  /-- 3MF. -/
  | threeMf
  deriving BEq, Repr, Inhabited

/-- The extension of a file of the kind `k`. -/
def Kind.extension : Kind → String
  | .stl => "stl"
  | .threeMf => "3mf"

/-- A body to write: its name (empty for a single solid), its color where it has one, and its
triangles or why there are none. -/
structure Item where
  /-- The name. -/
  name : String
  /-- The color, `0x00RRGGBB`. -/
  color : Option UInt32 := none
  /-- The triangles. -/
  printed : Except String Printed
  deriving Inhabited

/-- A finished file. -/
structure File where
  /-- The body that it holds, empty for a file with the whole part. -/
  body : String
  /-- The contents. -/
  bytes : ByteArray
  /-- The number of its triangles. -/
  triangles : Nat
  /-- What a user needs to know first, one line for each body. -/
  brief : Array String
  /-- What else a user is told of it. -/
  words : Array String
  deriving Inhabited

/-- The sentence in the file on its accuracy. -/
private def noteOf (l : Array (Item × Printed)) (δ : Float) : String :=
  if l.all fun (_, x) => x.exact && x.accuracy matches .within _ then
    s!"Triangles within {upText δ} mm of the solid. That bound is computed, not proved."
  else s!"Triangles made for an accuracy of {upText δ} mm. How far they are from the solid is not \
    stated."

/-- One file of the kind `kind` with the bodies `l`, which are in triangles. -/
def fileOf (kind : Kind) (title body : String) (l : Array (Item × Printed)) (δ : Float) :
    Except String File := do
  let bytes ← match kind with
    | .stl => pure (stl (l.map (·.2.shell)))
    | .threeMf => threeMf title (noteOf l δ) (l.map fun (i, x) =>
        { name := if i.name.isEmpty then title else i.name, color := i.color, shell := x.shell })
  -- what is true of each body is said once, before the rest
  let all := l.map fun (i, x) => (i.name, x.words δ)
  let same := (all[0]!.2).filter fun w => all.all (·.2.contains w)
  let words := if l.size == 1 then all[0]!.2 else
    (if same.isEmpty then #[] else #["Each body:"] ++ same) ++ all.flatMap fun (n, ws) =>
      #[s!"“{n}”:"] ++ ws.filter (!same.contains ·)
  let brief := l.map fun (i, x) => (if l.size == 1 then "" else s!"“{i.name}”: ") ++ x.brief
  let triangles := l.foldl (fun n (_, x) => n + x.shell.tris.size) 0
  return { body, bytes, brief, words, triangles }

/-- The files of the kind `kind` for the bodies `items` with the accuracy `δ`: one with all of them
when `joined`, else one for each. `title` names the whole. -/
def make (kind : Kind) (title : String) (items : Array Item) (δ : Float) (joined : Bool) :
    Except String (Array File) := do
  if items.isEmpty then throw "no body is chosen"
  let l ← items.mapM fun i => do
    match i.printed with
    | .ok x => return (i, x)
    | .error why => throw (if i.name.isEmpty then why else s!"the body “{i.name}”: {why}")
  if joined || l.size == 1 then
    let body := if l.size == 1 then l[0]!.1.name else ""
    let f ← fileOf kind title body l δ
    if kind == .stl && l.size > 1 then
      return #[{ f with words := f.words.push s!"An STL file has no names and no bodies: a slicer \
        shows the {l.size} bodies as one object, and prints those that touch or overlap as one \
        piece. A 3MF file, or one file for each body, keeps them apart." }]
    return #[f]
  l.mapM fun (i, x) => fileOf kind (if i.name.isEmpty then title else i.name) i.name #[(i, x)] δ

end CadView.Cad.Print
