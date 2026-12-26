/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.CadPickTerm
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

/-- The picks `ps` of edges or of faces as the source writes them: each with the text that the CAD
worker gave for it. A pick without one is told by the names of its faces alone. -/
def selectorText (ps : Array Picked) : String :=
  let one (p : Picked) : String :=
    if !p.text.isEmpty then p.text else
    let word := if p.kind == .edges then ".edge" else ".face"
    " ".intercalate (word :: (p.names.map fun ns => (ns[0]?.getD "").quote).toList)
  s!"[{", ".intercalate (ps.map one).toList}]"

/-- The pick `t` of the source, with its text, as a thing picked. What it means in the picture is
told later (`State.formPicks`). -/
def ofTerm (text : String) (t : Core.Cad.PickTerm) : Picked :=
  let (kind, names, grouped) : PickKind × Array (Array String) × Bool := match t with
    | .edge a b nth count _ => (.edges, #[#[a], #[b]], nth == 0 && count > 1)
    | .around a _ => (.edges, #[#[a]], true)
    | .face a also _ => (.faces, #[#[a] ++ also], false)
  { kind, names, label := t.words, text, grouped }

/-- The list `t` of picks of the source as things picked of the kind `kind`; `none` when a member is
written in another way. -/
def picksOfText? (kind : PickKind) (t : String) : Option (Array Picked) := do
  let ps := (← Core.Cad.pickTermsOf? t).map fun (text, p) => ofTerm text p
  if ps.all (·.kind == kind) then some ps else none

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

/-- The axis picked as the source writes it: `.line "s2"` for a line of a sketch. A coordinate axis
is its plain name. -/
def axisText (p : Picked) : String :=
  match p.names[0]? with
  | some #[_, line] => s!".line {line.quote}"
  | _ => p.label

/-- The thing picked that the text `t` of the field `d` stands for, with the sketch `sketch` for a
line; `none` when a form has no pick for it. -/
def pickedOfText? (d : Core.Cad.Field) (sketch t : String) : Option Value :=
  let t := Core.Cad.bare t
  let one (p : Picked) : Option Value := some (.picks #[p])
  let read (kind : PickKind) (r : Core.Cad.Read) : Picked :=
    { kind, names := r.names.map (#[·]), label := " – ".intercalate r.names.toList
      decl := r.part, read := r.word }
  match d.kind with
  | .sketch => one (named .sketch t)
  | .axis | .direction =>
    let name? := (Core.Cad.directions.find? fun (x, v) => t == x || t == v).map (·.1)
    let name? := name?.orElse fun _ => if [".x", ".y", ".z"].contains t then
      some (t.drop 1).toString.toUpper else none
    match name? with
    | some x => one { named .along x with decl := "" }
    | none => (Core.Cad.Read.ofText? t).bind (one <| read .along ·)
  | .frame =>
    match (Core.Cad.Read.ofText? t) with
    | some r => one (read .place r)
    | none => if [".xy", ".xz", ".yz"].contains t then
        one { named .place (t.drop 1).toString.toUpper with decl := "" } else none
  | .copies => some (.picks ((Core.Cad.wordsOf t).map fun n =>
      { named .copy n with decl := "" }))
  | .line =>
    if [".x", ".y", ".z"].contains t then
      one { named .axis (t.drop 1).toString.toUpper with decl := "" }
    else match Core.Cad.piecesOf t with
      | some [".line", q] =>
        let line := ((q.drop 1).dropEnd 1).toString
        if q.quote != line.quote.quote || sketch.isEmpty then none else
        one { named .axis s!"{sketch}.{line}" with names := #[#[sketch, line]], decl := sketch }
      | _ => none
  | .edges => (picksOfText? .edges t).map .picks
  | .faces => (picksOfText? .faces t).map .picks
  | .face => match Core.Cad.piecesOf t with
    | some [".face", q] =>
      let name := ((q.drop 1).dropEnd 1).toString
      if q != name.quote then none else
      one { kind := .faces, names := #[#[name]], label := name, decl := "" }
    | _ => none
  | .plane => (ofSketchPlane? t).bind fun vs => (vs.find? (·.1 == "plane")).map (·.2)
  | _ => none

/-- The place in space that `p` stands for, as the source writes it. An edge or a face that was just
clicked is one of the part `input`, when the operation changes one: the picture can show a later
one. -/
def placeText (input : String) (p : Picked) : String :=
  if p.read.isEmpty then p.label else
  let part := if p.ref?.isSome && !input.isEmpty then input else p.decl
  Core.Cad.Read.text { part, word := p.read, names := p.names.map (·[0]?.getD "") }

/-- The value `v` as a value of the table, `input` being the part that the operation changes, or
empty. -/
def opValue (v : Value) (input : String := "") : Core.Cad.Value :=
  match v with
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
    | some .sketch => if ps.size > 1 then .names (ps.map (·.label)) else
        .text ((ps[0]?.map (·.label)).getD "")
    | some .along | some .place => .text ((ps[0]?.map (placeText input)).getD "")
    | some .copy => .text (", ".intercalate (ps.map (·.label)).toList)
    | some .heading => .text ""
    | some .axis => .text (((ps[0]?).map axisText).getD "")

/-- The part that the values `vs` say is changed; empty for a new part. -/
def inputName (vs : Values) : String :=
  if vs.choice "result" == "new" then "" else ((vs.picks "input")[0]?.map (·.label)).getD ""

/-- The values `vs` as values of the table. -/
def opValues (vs : Values) : Array (String × Core.Cad.Value) :=
  let input := inputName vs
  vs.map fun (id, v) => (id, opValue v input)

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
  | .point => (.vector, .vector #["0", "0", "0"])
  | .vector => (.vector (clicks := true), .vector #["0", "0", "0"])
  | .choice os =>
    (.choice (os.map fun o => (o.id, o.title)), .choice ((os[0]?.map (·.id)).getD ""))
  | .check => (.check, .flag false)
  | .name => (.name, .text "")
  | .term | .texts | .places => (.term, .text "")
  | .feature many => pick .feature many
  | .makers => pick .feature true
  | .body many => pick .body many
  | .edges => pick .edges true
  | .faces => pick .faces true
  | .face => pick .faces false
  | .sketch => pick .sketch false
  | .axis => pick .along false (offers .along #["X", "Y", "Z"])
  | .line => pick .axis false (offers .axis #["X", "Y"])
  | .direction => pick .along false (offers .along #["X", "Y", "Z"])
  | .frame => pick .place false (offers .place #["XY", "XZ", "YZ"])
  | .copies => pick .copy true
  | .sketches => (.pick .sketch 2, .picks #[])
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

/-- The words `t` of `Core.Cad.Field.twice?` with twice the number `n`. A number that is not above 0
leaves no room, and of an expression only Lean knows the value. -/
def twiceText (t n : String) : String :=
  match number? n with
  | some x => if x ≤ 0 then "" else s!"{t}: {writeNumber (2 * x) true}."
  | none => if (numberProblem? n).isSome then "" else s!"{t}: twice this."

/-- The field of a form for the field `d` of the table. -/
def ofOpField (d : Core.Cad.Field) : Field :=
  let (kind, empty) := kindOf d
  -- (a pick has its first value as the text of a term)
  let first (v : Core.Cad.Value) : Value := match kind, v with
    | .pick .., .text t => (pickedOfText? d "" t).getD (initOf kind v)
    | _, v => initOf kind v
  { id := d.id, label := d.label, kind, init := (d.default?.map first).getD empty
    optional := d.check == .optional
    note := if d.note.isEmpty || d.note.endsWith "." then d.note else d.note ++ "."
    tells := fun vs => d.twice?.elim "" fun (t, choice, ids) =>
      if ids.contains (vs.choice choice) then twiceText t (vs.text d.id) else ""
    check := fun vs =>
      let ops := opValues vs
      ((ops.find? (·.1 == d.id)).bind fun (_, v) => d.refusal? v ops).map (sentence d.label)
    shown := fun vs => d.shown (opValues vs) }

/-- The sizes of a gear that follow from the values `vs` of its form, under the field `id`: the
diameters of its pitch, tip and root circles, with a word on many teeth, and the distance between
its axis and that of the gear beside it. Empty while they cannot be told. -/
def gearText (id : String) (vs : Values) : String := Id.run do
  let num (id : String) : Option Rat := (number? (vs.text id)).filter (0 < ·)
  let some m := num "module" | return ""
  let some z := num "teeth" | return ""
  let show_ (x : Rat) : String := writeNumber x true
  match id with
  | "teeth" =>
    if z ≤ 5 / 2 then return "" else
    let slow := if z > 30 then " So many teeth take a minute or more." else ""
    return s!"Pitch diameter {show_ (m * z)}, tip {show_ (m * (z + 2))}, \
      root {show_ (m * (z - 5 / 2))}.{slow}"
  | "beside" => match num "beside" with
    | some y => return s!"Distance of the axes: {show_ (m * (z + y) / 2)}."
    | none => return ""
  | _ => return ""

/-- The form of the operation `o`, of the feature `name` when it is one that is there already. -/
def ofOp (o : Cad.Op) (previews : Bool := false) (name : String := "") : Spec :=
  let title := if name.isEmpty then o.title else s!"{o.title} {name}"
  let fields := (o.fields.map ofOpField).map fun d =>
    if o.id == "gear" then { d with tells := gearText d.id } else d
  { op := o.id, title := if o.approximate then s!"{title} ({approximateWord})" else title
    icon := o.icon, fields, previews, approximate := o.approximate }

end Form

end Ideil.UI
