/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Print.Body
import CadView.Cad.Print.ThreeMf
import CadView.Cad.SeveralView

/-!
# Files for 3D printing

`CadView.Cad.Print.files` is an entry point of IDEiL's CAD worker: the STL or 3MF files of a solid,
a loft, or the bodies of a part, one file for all of them or one for each, with the lines that tell
a user what each holds (`Printed.words`). A body that cannot be written refuses the whole export,
with its name and the reason, so that no file lacks a body. Where the wanted accuracy is refused for
a body, finer ones are tried (`finest`), and the lines say which was used.

`CadView.Cad.Print.save` writes the files from a Lean file, for a script:
```
#eval CadView.Cad.Print.save part "/tmp" "cube" (kind := .threeMf) (accuracy := 0.01)
```

The arguments and results of the entry point are of types of Lean's core library.

## Main definitions

* `CadView.Cad.Print.make`: the files of bodies.
* `CadView.Cad.Print.files`: the entry point.
* `CadView.Cad.Print.save`: the files of a part, written to a folder.

## References

* `docs/design/cad-print.md`: the files for 3D printing.

## Tags

CAD, 3D printing, STL, 3MF, worker
-/

namespace CadView.Cad.Print

open Lean LeanKernel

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

/-- The triangles of the solid of `r` with the accuracy `δ` or a finer one, or why there are
none. -/
def ofResult (r : Res Solid) (δ : Float) : BaseIO (Except String Printed) := do
  match View.boundaryOf r with
  | .error why => return .error why
  | .ok (s, b) => finest (Printed.ofSolid s b) δ

/-- A body stored as a loft recipe has the same mesh and accuracy statement as when it is
printed alone. Only a solid needs a boundary. -/
private def printBody (x : SeveralView.Kept) (δ : Float) : BaseIO (Except String Printed) := do
  if let some b := x.shown? then return ← finest (Printed.ofBuilt b) δ
  match x.boundary.get with
  | .error why => return .error why
  | .ok b => finest (Printed.ofSolid x.solid b) δ

/-- The files for the solid, the loft or the part `decl` (`CadView.Cad.View.shapeOf`). `threeMf`
asks for 3MF files, else they are STL files; `deviation` holds the bits of the wanted accuracy in
millimetres; `only` names the bodies, all of them when it is empty; `joined` asks for one file with
all of them. `name` is the title of the whole. For each file the result has the name of its body,
its bytes, the number of its triangles, the lines that a user needs first and the others. -/
def files (env : Environment) (opts : Options) (decl : Name) (name : String) (threeMf : Bool)
    (deviation : UInt64) (only : Array String) (joined : Bool) :
    BaseIO (Except String (Array (String × ByteArray × Nat × Array String × Array String))) := do
  let (env, r) ← match ← View.shapeOf env opts decl with
    | .error e => return .error e
    | .ok x => pure x
  let δ := Float.ofBits deviation
  let items : Except String (Array Item) ← if r.bodies then do
      match ← SeveralView.bodiesOf env opts r with
      | .error e => pure (.error e)
      | .ok all =>
        if let some n := only.find? fun n => !all.any (·.name == n) then
          pure (.error s!"the part has no body “{n}”")
        else
          let chosen := all.filter fun x => View.exportBody only x.name
          -- The bodies are independent of each other, so they are made side by side.
          let tasks ← chosen.mapM fun x => BaseIO.asTask do
            let printed ← printBody x δ
            let color := (r.colors.find? (·.1 == x.name)).map (·.2)
            return { name := x.name, color, printed : Item }
          pure (.ok (tasks.map Task.get))
    else
      let one : Except String (BaseIO (Except String Printed)) := if r.loft then
          if r.built then evalBuilt env opts r.decl r.result fun b => finest (Printed.ofBuilt b) δ
          else evalLoft env opts r.decl r.result fun
            | .ok t => finest (Printed.ofBuilt (.loft t {})) δ
            | .error why => pure (.error (toString why))
        else evalWith env opts r.decl r.result (ofResult · δ)
      match one with
      | .error why => pure (.error why)
      | .ok act => pure (.ok #[{ name := "", printed := ← act }])
  return do
    let out ← make (if threeMf then .threeMf else .stl) name (← items) δ joined
    return out.map fun f => (f.body, f.bytes, f.triangles, f.brief, f.words)

/-! ### From a Lean file -/

/-- What can be written for a printer from a Lean file. -/
class Printable (α : Type) where
  /-- The bodies with the accuracy `δ`. -/
  items : α → Float → BaseIO (Except String (Array Item))

instance : Printable Solid :=
  ⟨fun s δ => return .ok #[{ name := "", printed := ← ofResult (.ok s) δ }]⟩

instance : Printable Bodies := ⟨fun b δ => do
  return .ok (← b.list.toArray.mapM fun x => do
    let printed ← printBody (SeveralView.keep x) δ
    return { name := x.name, printed : Item })⟩

instance : Printable Loft.Built :=
  ⟨fun b δ => return .ok #[{ name := "", printed := ← finest (Printed.ofBuilt b) δ }]⟩

instance {α : Type} [Printable α] : Printable (Res α) :=
  ⟨fun r δ => match r with
    | .error why => pure (.error (toString why))
    | .ok x => Printable.items x δ⟩

/-- `t` as a part of the name of a file: letters, digits, `_`, `-` and full stops stay, any other
character becomes `_`. -/
def fileWord (t : String) : String :=
  String.ofList (t.toList.map fun c =>
    if c.isAlphanum || c == '_' || c == '-' || c == '.' then c else '_')

/-- The names without extension of the files for `bodies`, of the part `name`; a file with the whole
part has an empty body. No two are the same, also where case does not count: the second gets a
number. -/
def stems (name : String) (bodies : Array String) : Array String := Id.run do
  let mut taken : Array String := #[]
  let mut out := #[]
  for b in bodies do
    let stem := if b.isEmpty then name else s!"{name}-{fileWord b}"
    let mut n := stem
    let mut k := 2
    while taken.contains n.toLower do
      n := s!"{stem}-{k}"
      k := k + 1
    taken := taken.push n.toLower
    out := out.push n
  return out

/-- Writes the part `x` for a printer into the folder `folder`: `<name>.<extension>`, or with
`joined := false` one file `<name>-<body>.<extension>` for each body (`stems`). Files with these
names are replaced. `accuracy` is in millimetres, a finer one is used where it is refused, and
`only` names the bodies, all of them when it is empty. It prints what each file holds, and writes
nothing when a body cannot be written. -/
def save {α : Type} [Printable α] (x : α) (folder : System.FilePath) (name : String)
    (kind : Kind := .stl) (accuracy : Float := 0.05) (joined : Bool := true)
    (only : List String := []) : IO Unit := do
  let items ← IO.ofExcept (← Printable.items x accuracy)
  if let some n := only.find? fun n => !items.any (·.name == n) then
    throw (.userError s!"the part has no body “{n}”")
  let items := items.filter fun i => only.isEmpty || only.contains i.name
  let made ← IO.ofExcept (make kind name items accuracy joined)
  let names := stems name (made.map fun f => if joined then "" else f.body)
  for (f, stem) in made.zip names do
    let path := folder / s!"{stem}.{kind.extension}"
    IO.FS.writeBinFile path f.bytes
    IO.println s!"{path}: {f.bytes.size} bytes, {grouped f.triangles} triangles"
    for w in f.brief ++ f.words do IO.println s!"  {w}"

end CadView.Cad.Print
