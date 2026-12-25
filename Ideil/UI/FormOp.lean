/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.CadOps
import Ideil.UI.Form.Basic
import Ideil.UI.SketchPlane

/-!
# The form of an operation of the table

`Form.ofOp` makes the form of an entry of `Ideil.Core.Cad.Ops.table`: its fields, their defaults and
notes, and what the table says of a value. `Form.opValues` gives the values of a form back as the
table's own, which `Ideil.Core.Cad.Op.make` reads.

## References

* `docs/design/form.md`: the form.
-/

namespace Ideil.UI

open Ideil.Core (Cad.Op)

namespace Form

/-- A list of selectors in the text of a feature for the edges or faces `ps`:
`[.edge "base.top" "base.left"]`. An edge is named by a name of each of its faces, a face by one of
its own. -/
def selectorText (ps : Array Picked) : String :=
  let one (p : Picked) : String :=
    let word := if p.kind == .edges then ".edge" else ".face"
    " ".intercalate (word :: (p.names.map fun ns => (ns[0]?.getD "").quote).toList)
  s!"[{", ".intercalate (ps.map one).toList}]"

/-- The plane picked, as the sketch language writes it: `.xz`, or `.face slab (.face "slab.top")`;
or why the source cannot tell it. -/
def sketchPlane (p : Picked) : Except String String := do
  if p.decl.isEmpty then return s!".{p.label.toLower}"
  let names := p.names[0]?.getD #[]
  if names.isEmpty then throw "This face has no name, so the source cannot tell it"
  if p.place.2 > 1 then
    throw s!"The part has {p.place.2} faces called {names[0]!}, so the source cannot tell this one"
  return Cad.PlaneText.ofFace p.decl names

/-- The plane that the source writes as the values of the form of a sketch, or `none` when it is
written in another way. -/
def ofSketchPlane? (text : String) : Option (Array (String × Value)) := do
  let t := Cad.PlaneText.ofText text
  let plane ← match t.basePlane? with
    | some b => some { named .plane b.title with decl := "" }
    | none => do
      let (part, names) ← t.onFace?
      some { kind := .plane, names := #[names], label := names[0]?.getD "", decl := part }
  return #[("plane", .picks #[plane]), ("offset", .text t.offset), ("turn", .choice s!"{t.turn}")]

/-- The value `v` as a value of the table. -/
def opValue : Value → Core.Cad.Value
  | .text t => .text t.trimAscii.toString
  | .vector ts => .triple (ts.getD 0 "") (ts.getD 1 "") (ts.getD 2 "")
  | .choice id => .chosen id
  | .flag on => .flag on
  | .picks ps =>
    match (ps[0]?).map Picked.kind with
    | none | some .feature | some .body => .names (ps.map (·.label))
    | some .edges | some .faces => .text (selectorText ps)
    | some .plane => .text (if ps.all (·.decl.isEmpty) then
        ((ps[0]?.map fun p => s!".{p.label.toLower}")).getD "" else selectorText ps)
    | some .sketch | some .axis => .text ((ps[0]?.map (·.label)).getD "")

/-- The values `vs` as values of the table. -/
def opValues (vs : Values) : Array (String × Core.Cad.Value) :=
  vs.map fun (id, v) => (id, opValue v)

/-- A value of the table as a value of a form. The names of features come back as things picked. -/
def ofOpValue : Core.Cad.Value → Value
  | .text t => .text t
  | .triple x y z => .vector #[x, y, z]
  | .chosen id => .choice id
  | .flag on => .flag on
  | .names ns => .picks (ns.map (named .feature))

/-- The sentence `why` of the table without the label before it. -/
private def sentence (label why : String) : String :=
  let start := label ++ ": "
  let t := if why.startsWith start then (why.drop start.length).toString else why
  match t.toList with
  | [] => ""
  | c :: rest =>
    let t := String.ofList (c.toUpper :: rest)
    if t.endsWith "." then t else t ++ "."

/-- The coordinate axes, or the coordinate planes, as things picked. -/
private def offers (kind : PickKind) (names : Array String) : Array Picked :=
  names.map fun n => { named kind n with decl := "" }

/-- The kind of a field of the table, and its value when the table gives none. -/
private def kindOf (d : Core.Cad.Field) : FieldKind × Value :=
  let least := if d.check == .optional then 0 else 1
  let pick (k : PickKind) (many : Bool) (os : Array Picked := #[]) : FieldKind × Value :=
    (.pick k least (if many then none else some 1) os, .picks #[])
  match d.kind with
  | .number => (.number, .text "")
  | .point | .vector => (.vector, .vector #["0", "0", "0"])
  | .choice os =>
    (.choice (os.map fun o => (o.id, o.title)), .choice ((os[0]?.map (·.id)).getD ""))
  | .check => (.check, .flag false)
  | .name => (.name, .text "")
  | .term | .texts => (.term, .text "")
  | .feature many => pick .feature many
  | .body many => pick .body many
  | .edges => pick .edges true
  | .faces => pick .faces true
  | .sketch => pick .sketch false
  | .axis => pick .axis false (offers .axis #["X", "Y", "Z"])
  | .plane => pick .plane false (offers .plane #["XY", "XZ", "YZ"])

/-- The value `v` of the table as the value of a field of the kind `k`. In a field for things
picked, an axis or a plane of the coordinates (`.z`, `.xy`) is the offer with its name (`Z`,
`XY`). -/
def initOf (k : FieldKind) (v : Core.Cad.Value) : Value :=
  match k, v with
  | .pick what _ _ os, .text t =>
    let word := (t.dropPrefix ".").toString.toUpper
    .picks ((os.find? (·.label == word)).elim (if t.isEmpty then #[] else #[named what t])
      (#[·]))
  | .pick what .., .names ns => .picks (ns.map (named what))
  | _, _ => ofOpValue v

/-- The field of a form for the field `d` of the table. -/
def ofOpField (d : Core.Cad.Field) : Field :=
  let (kind, empty) := kindOf d
  { id := d.id, label := d.label, kind, init := (d.default?.map (initOf kind)).getD empty
    optional := d.check == .optional
    note := if d.note.isEmpty || d.note.endsWith "." then d.note else d.note ++ "."
    check := fun vs =>
      let ops := opValues vs
      ((ops.find? (·.1 == d.id)).bind fun (_, v) => d.refusal? v ops).map (sentence d.label)
    shown := fun vs => d.shown (opValues vs) }

/-- The form of the operation `o`. -/
def ofOp (o : Cad.Op) (previews : Bool := false) : Spec :=
  { op := o.id, title := o.title, icon := o.icon
    fields := o.fields.map ofOpField, previews }

end Form

end Ideil.UI
