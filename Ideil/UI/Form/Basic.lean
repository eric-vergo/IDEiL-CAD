/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.CadOps
import Ideil.Lang.Lex
import Ideil.UI.CadSelect
import Ideil.UI.Form.TextField
import Ideil.UI.SketchEdit

/-!
# The form of an operation

A form asks for the values of an operation, such as a hole or a round. It is built from data
(`Form.Spec`: a list of fields), and it gives back a value for each field, or says that it was
cancelled (`Form.Answer`). It never writes to a document, and it is not modal: the picture and the
text stay live, and a pick field takes what is clicked there.

A typed number is only screened (`Form.numberProblem?`): one line without a comment, a string or a
command, its brackets closed. What it means is for Lean to say.

## Main definitions

* `Ideil.UI.Form.Spec`, `Ideil.UI.Form.Field`, `Ideil.UI.Form.FieldKind`: what a form asks.
* `Ideil.UI.Form.Value`, `Ideil.UI.Form.Picked`, `Ideil.UI.Form.Answer`: what it gives back.
* `Ideil.UI.Form`: an open form.
* `Ideil.UI.Form.troubles`, `Ideil.UI.Form.status`: what is wrong or missing, and the state line.
* `Ideil.UI.Form.key`: what a key does.

## References

* `docs/design/form.md`: the form.
-/

namespace Ideil.UI

open Ideil.Term

namespace Form

/-! ## What a form asks and gives back -/

/-- What a pick field takes. -/
inductive PickKind
  /-- A feature: a definition of the part. -/
  | feature
  /-- A body. -/
  | body
  /-- Edges. -/
  | edges
  /-- Faces. -/
  | faces
  /-- A sketch. -/
  | sketch
  /-- An axis in the plane of a sketch: a line of it, or its X or Y axis. -/
  | axis
  /-- A plane: a flat face, or a base plane. -/
  | plane
  /-- A direction: that of a flat face or of a straight edge. It is not kept as a thing picked; its
  numbers go into a vector (`FieldKind.vector`). -/
  | heading
  /-- A direction or an axis in space: a coordinate axis, an edge, a round face or a flat one. -/
  | along
  /-- A place in space: a base plane, a flat face, or a round edge. -/
  | place
  /-- A copy of the pattern that the form makes. -/
  | copy
deriving Repr, BEq, DecidableEq, Inhabited

/-- One thing picked. -/
structure Picked where
  /-- What it is. -/
  kind : PickKind
  /-- Its names. For a face or a plane: the names of that one face. For an edge: one entry for each
  face that meets in it. For the others: one entry with the one name. -/
  names : Array (Array String)
  /-- Its place among the parts with the same names, and how many those are. -/
  place : Nat × Nat := (0, 1)
  /-- As the form shows it. -/
  label : String
  /-- The definition whose shape it was picked on; empty when there is none. -/
  decl : String := ""
  /-- What tells the part again in another scene. -/
  ref? : Option Cad.PartRef := none
  /-- For edges and faces: the pick as the source writes it, from the CAD worker or from the
  document. -/
  text : String := ""
  /-- The other parts that it stands for: the edges that a round goes along with it, or all edges of
  a group. -/
  more : Array Cad.PartRef := #[]
  /-- True for a pick of several edges, each of which could be picked by itself. -/
  grouped : Bool := false
  /-- What the source reads from the edge or the face for a place in space (`Core.Cad.Read.word`);
  empty for a thing of another kind. -/
  read : String := ""
deriving Repr, Inhabited

/-- True when `a` and `b` tell the same face of one solid. Faces without a name and without a known
piece of source are told by their centres. -/
private def sameFace (a b : Cad.FaceRef) : Bool :=
  a.tags == b.tags && a.surface == b.surface && a.tagPlace == b.tagPlace &&
    (!a.tags.isEmpty || (a.centre.x == b.centre.x && a.centre.y == b.centre.y &&
      a.centre.z == b.centre.z))

/-- True when `a` and `b` are the same thing of the same shape. -/
def Picked.same (a b : Picked) : Bool :=
  if !a.text.isEmpty && !b.text.isEmpty then a.kind == b.kind && a.text == b.text else
  a.kind == b.kind && a.decl == b.decl && a.names == b.names && a.place == b.place &&
    match a.ref?, b.ref? with
    | some (.face x), some (.face y) => sameFace x y
    | some (.edge xs n _ _), some (.edge ys k _ _) =>
      n == k && xs.size == ys.size && (xs.zip ys).all fun (x, y) => sameFace x y
    | none, none => a.label == b.label
    | _, _ => false

/-- The value of a field. -/
inductive Value
  /-- A number or an expression, or a name, as typed. -/
  | text (t : String)
  /-- The parts of a point or vector, as typed. -/
  | vector (ts : Array String)
  /-- The id of an option. -/
  | choice (id : String)
  /-- A check box. -/
  | flag (on : Bool)
  /-- The things picked, in their order. -/
  | picks (ps : Array Picked)
deriving Repr, Inhabited

/-- True when `a` and `b` are the same value. -/
def Value.same : Value → Value → Bool
  | .text a, .text b | .choice a, .choice b => a == b
  | .vector a, .vector b => a == b
  | .flag a, .flag b => a == b
  | .picks a, .picks b => a.size == b.size && (a.zip b).all fun (x, y) => x.same y
  | _, _ => false

/-- The values of a form by the id of the field, in the order of the fields. -/
abbrev Values := Array (String × Value)

namespace Values

/-- The value of the field `id`. -/
def get? (vs : Values) (id : String) : Option Value := (vs.find? (·.1 == id)).map (·.2)

/-- The text of the field `id`; empty for a field of another kind. -/
def text (vs : Values) (id : String) : String :=
  match vs.get? id with | some (.text t) => t | _ => ""

/-- The chosen option of the field `id`; empty for a field of another kind. -/
def choice (vs : Values) (id : String) : String :=
  match vs.get? id with | some (.choice c) => c | _ => ""

/-- True when the check box `id` is on. -/
def flag (vs : Values) (id : String) : Bool :=
  match vs.get? id with | some (.flag b) => b | _ => false

/-- The things picked in the field `id`. -/
def picks (vs : Values) (id : String) : Array Picked :=
  match vs.get? id with | some (.picks ps) => ps | _ => #[]

end Values

/-- The kind of a field. -/
inductive FieldKind
  /-- A number or an expression (`Value.text`); its buttons change a plain number by `step`. -/
  | number (step : Rat := 1 / 8)
  /-- A point or a vector (`Value.vector`): a number for each of `parts`. With `clicks` a click on a
  flat face or a straight edge gives the numbers, once the field had the keys. -/
  | vector (parts : Array String := #["x", "y", "z"]) (step : Rat := 1 / 8) (clicks : Bool := false)
  /-- One of some options (`Value.choice`), each with its id and its words. -/
  | choice (options : Array (String × String))
  /-- A check box (`Value.flag`). -/
  | check
  /-- A name for a new definition (`Value.text`). -/
  | name
  /-- Any text on one line, such as a folder (`Value.text`). -/
  | line
  /-- A term of Lean that the document computes, shown as its text (`Value.text`). -/
  | term
  /-- Things picked (`Value.picks`): at least `least`, at most `most`. `offers` are shown as buttons
  under the box, such as the base planes. -/
  | pick (what : PickKind) (least : Nat := 1) (most : Option Nat := none)
      (offers : Array Picked := #[])
deriving Inhabited

/-- One field of a form. -/
structure Field where
  /-- Its id, the name of its value. -/
  id : String
  /-- Its label. -/
  label : String
  /-- Its kind. -/
  kind : FieldKind
  /-- Its value when the form opens. -/
  init : Value
  /-- True when a number, a name or a term may be left empty. -/
  optional : Bool := false
  /-- A sentence on a limit, always shown under the field; empty for none. -/
  note : String := ""
  /-- What follows from the values, in a sentence under the field; empty for nothing. -/
  tells : Values → String := fun _ => ""
  /-- What the picture says of the value, in a sentence under the field; empty for nothing. -/
  seen : String := ""
  /-- What is wrong with the value, in a sentence. It is asked only while the value is well formed
  in itself, and it may read the other fields. -/
  check : Values → Option String := fun _ => none
  /-- True while the field is shown. A field that is not shown keeps its value and is not
  checked. -/
  shown : Values → Bool := fun _ => true
deriving Inhabited

/-- What a form is made of. -/
structure Spec where
  /-- The operation, handed back in the answer. -/
  op : String
  /-- The title. -/
  title : String
  /-- The icon beside the title: a name of `Ideil.UI.RingIcons` or of a Codicon. A name that is
  neither shows none. -/
  icon : String := ""
  /-- The fields, from the top. -/
  fields : Array Field
  /-- True for a form with an Apply button: OK, and then the same form again. -/
  apply : Bool := false
  /-- True when a preview answers each change of the values (`Form.preview?`). -/
  previews : Bool := false
  /-- True when the shape is only near the one meant. The title and the state line say so. -/
  approximate : Bool := false
deriving Inhabited

/-- What a form gives back. -/
structure Answer where
  /-- `Spec.op`. -/
  op : String
  /-- The document that the form is about. -/
  src : System.FilePath
  /-- The document tab's identity and edit generation when the form opened. -/
  gen : Option (Nat × Nat)
  /-- The definition that is edited, `none` for a new one. -/
  target? : Option String
  /-- The value of every field, `none` when the form was cancelled. -/
  values? : Option Values
  /-- True when Apply was pressed. -/
  again : Bool := false
deriving Inhabited

/-- What the preview of the values says. -/
inductive Preview
  /-- It is being made. -/
  | working
  /-- `drawn` of the `total` bodies of the part are shown, and the others come. OK works. -/
  | drawing (drawn total : Nat)
  /-- It is shown. -/
  | built
  /-- The kernel or Lean refuses the values. -/
  | refused (why : String)
  /-- It was given up. OK still works. -/
  | unfinished (why : String)
  /-- The values can be written, but they do nothing to the part, or leave nothing of it. OK works
  once the sentence was there to read. -/
  | idle (why : String)
deriving Repr, BEq, Inhabited

/-! ## Numbers as typed -/

/-- `t` as an unsigned number in decimals. -/
private def decimal? (t : String) : Option Rat :=
  match t.splitOn "." with
  | [a] => if !a.isEmpty && a.all Char.isDigit then a.toNat?.map fun n => (n : Rat) else none
  | [a, b] =>
    if !a.isEmpty && !b.isEmpty && a.all Char.isDigit && b.all Char.isDigit then
      (a ++ b).toNat?.map fun n => mkRat n (10 ^ b.length)
    else none
  | _ => none

/-- The number that `t` writes out: decimals or a fraction, with a sign and brackets round it.
`none` for an expression, whose value only Lean knows. -/
def number? (t : String) : Option Rat :=
  let t := t.trimAscii.toString
  let t := if t.startsWith "(" && t.endsWith ")" then ((t.drop 1).dropEnd 1).trimAscii.toString
    else t
  let (sign, t) : Rat × String :=
    if t.startsWith "-" then (-1, (t.drop 1).trimAscii.toString) else (1, t)
  match (t.splitOn "/").map fun x => x.trimAscii.toString with
  | [a] => (decimal? a).map (sign * ·)
  | [a, b] => do
    let (x, y) := (← decimal? a, ← decimal? b)
    if y == 0 then none else return sign * x / y
  | _ => none

/-- `x` written out: a whole number, decimals when `points` asks for them and they end, else a
fraction. -/
def writeNumber (x : Rat) (points : Bool := false) : String := Id.run do
  let sign := if x < 0 then "-" else ""
  let (n, d) := (x.num.natAbs, x.den)
  if d == 1 then return s!"{sign}{n}"
  if points then
    for k in [1:10] do
      if 10 ^ k % d == 0 then
        let digits := toString (n * (10 ^ k / d))
        let digits := "".pushn '0' (k + 1 - digits.length) ++ digits
        let cs := digits.toList
        return sign ++ String.ofList (cs.take (cs.length - k)) ++ "." ++
          String.ofList (cs.drop (cs.length - k))
  return s!"{sign}{n}/{d}"

/-- The units that a user may write after a number. -/
private def units : List String :=
  ["mm", "cm", "dm", "m", "um", "µm", "in", "inch", "inches", "ft", "°", "deg", "\"", "''"]

/-- The unit written behind the number at the end of `t`. -/
private def unitOf? (t : String) : Option String :=
  units.find? fun u => t.endsWith u && Id.run do
    let before := (t.dropEnd u.length).trimAsciiEnd.toString
    return before.toList.getLast?.any fun c => c.isDigit || c == '.'

/-- What is wrong with `t` as a number, in a sentence; `none` when it can stand as one. -/
def numberProblem? (t : String) : Option String :=
  let t := t.trimAscii.toString
  if let some u := unitOf? t then
    some s!"Write the number without a unit ({u}): sizes are in the model's own unit."
  else if t.toList.getLast?.any (fun c => "+-*/^".toList.contains c) then
    some "The number stops in the middle: something is missing at its end."
  else if t.contains ',' then some "Write a decimal point, not a comma."
  else if t.startsWith "." || (t.splitOn "-.").length > 1 then
    some "Write a digit before the point, such as 0.5."
  else if Cad.dimensionOk t then none
  else if (t.toList.filter (· == '(')).length != (t.toList.filter (· == ')')).length then
    some "A bracket is not closed."
  else some "This cannot stand as one number: write 3/8, 0.375, or an expression such as w / 2."

/-- What a number field takes, in words. -/
def numberHelp : String :=
  "A number is written as 3/8 or 0.375, or as an expression with names of this file, such as w / 2."

/-- True when `why` is a message of Lean about a term that it cannot read, and not a sentence for a
user. -/
def isLeanWords (why : String) : Bool :=
  ["function expected", "unknown identifier", "unknown constant", "but this term has type",
    "has type", "failed to synthesize", "unexpected token", "expected token", "elaboration",
    "unexpected end of input", "expected to have type", "invalid field", "numeral"].any fun w =>
      (why.toLower.splitOn w).length > 1

/-- The words of `t` that start with a letter: `w` and `depth` of `w / 2 + depth`. -/
def wordsOf (t : String) : Array String :=
  ((t.split fun c => !(Lang.Lex.isIdRest c || c == '.')).toArray.map (·.toString)).filter fun w =>
    w.toList.head?.any Lang.Lex.isIdFirst

/-- A check for a field `id` of the kind number: a number that is written out must be above 0. -/
def above0 (id : String) (vs : Values) : Option String :=
  match number? (vs.text id) with
  | some x => if x > 0 then none else some "This must be above 0."
  | none => none

/-- What is wrong with `t` as a term of Lean on one line, as far as the text alone shows it. -/
def termProblem? (t : String) : Option String :=
  (Core.Cad.textRefusal? t).map fun why => s!"This cannot be written into the code: {why}."

/-! ## Names -/

/-- The words of the statements of a sketch (`Sketch.Build`). A sketch on a face of a feature writes
the feature's name among them, where one of these words has two meanings. -/
def sketchWords : Array String :=
  #["sketch", "entity", "constrain", "choose", "place", "point", "segment", "line", "circle", "arc",
    "construction", "fix", "coincident", "distance", "distanceTo", "radius", "angle", "parallel",
    "perpendicular", "horizontal", "vertical", "equalLength", "equalRadius", "onLine", "onCircle",
    "tangent", "touches", "left", "right", "ahead", "behind", "east", "west", "north", "south"]

/-- The most characters of a name of a feature, the bound of `CadView.Cad.Write.checkName`. -/
def maxName : Nat := 64

/-- What is wrong with `t` as the name of a new definition, `taken` being the names in use. The
letters are those that Lean takes in a name (`Ideil.Lang.Lex.isIdRest`), so `Gehäuse` is a name. -/
def nameProblem? (taken : Array String) (t : String) : Option String :=
  match t.toList with
  | [] => none
  | c :: rest =>
    let letter (c : Char) : Bool := c.isAlpha || Lang.Lex.isLetterLike c
    let plain (c : Char) : Bool := Lang.Lex.isIdRest c && !['\'', '!', '?'].contains c
    let joined := t.replace " " "_"
    if t.contains ' ' && letter c && joined.toList.all plain then
      some s!"A name has no blanks: {joined}"
    else if !(letter c && rest.all plain) then
      some "A name starts with a letter and holds only letters, digits and _."
    else if t.length > maxName then some s!"A name has at most {maxName} letters."
    else if Ideil.Lang.Lex.isKeyword t then some s!"{t} is a word of Lean."
    else if sketchWords.contains t then some s!"{t} is a word of the sketches: take another name."
    else if taken.contains t then some s!"The name {t} is taken."
    else none

/-! ## Words for picks -/

/-- The kind in words, for `n` of them. -/
def PickKind.word (k : PickKind) (n : Nat := 1) : String :=
  let one := n == 1
  match k with
  | .feature => if one then "feature" else "features"
  | .body => if one then "body" else "bodies"
  | .edges => if one then "edge" else "edges"
  | .faces => if one then "face" else "faces"
  | .sketch => if one then "sketch" else "sketches"
  | .axis => if one then "axis" else "axes"
  | .plane => if one then "plane" else "planes"
  | .heading => if one then "direction" else "directions"
  | .along => if one then "axis" else "axes"
  | .place => if one then "place" else "places"
  | .copy => if one then "copy" else "copies"

/-- `2 edges`, `one edge`. -/
def PickKind.count (k : PickKind) (n : Nat) : String :=
  s!"{if n == 1 then "one" else toString n} {k.word n}"

/-- The number of edges or faces that the things `ps` stand for: a thing for all edges of a face
stands for each of them. -/
def Picked.total (ps : Array Picked) : Nat :=
  ps.foldl (fun n p => n + (if p.grouped then max 1 p.more.size else 1)) 0

/-- The feature, sketch or offer called `name` as a thing picked. -/
def named (kind : PickKind) (name : String) : Picked :=
  { kind, names := #[#[name]], label := name, decl := name }

/-- Where a thing of the kind is picked. -/
def PickKind.where_ : PickKind → String
  | .edges | .faces => "in the picture"
  | .plane => "in the picture: a base plane or a flat face"
  | .heading => "in the picture: a flat face or a straight edge"
  | .axis => "in the picture: a line or an axis of the sketch"
  | .along => "in the picture: an edge, or a round or flat face"
  | .place => "in the picture: a flat face or a round edge"
  | .copy => "in the preview"
  | .feature | .body | .sketch => "in the list or in the picture"

/-- The sentence that asks for a pick. -/
def askPick (k : PickKind) (least : Nat) (most : Option Nat) (have_ : Nat) : String :=
  let what :=
    if most == some 1 then
      (if k matches .edges | .axis | .along then s!"an {k.word}" else s!"a {k.word}")
    else if have_ == 0 && least ≤ 1 then s!"one or more {k.word 2}"
    else s!"at least {k.count least}"
  s!"Pick {what} {k.where_}."

/-! ## An open form -/

/-- The value of a field while the form is open. -/
inductive Entry
  /-- A number or a name. -/
  | text (t : TextField)
  /-- A point or vector. -/
  | vector (ts : Array TextField)
  /-- The option chosen. -/
  | choice (id : String)
  /-- A check box. -/
  | flag (on : Bool)
  /-- The things picked. -/
  | picks (ps : Array Picked)
deriving Inhabited

/-- The entry of a field with the value `v`. -/
def Entry.of : Value → Entry
  | .text t => .text (.ofText t)
  | .vector ts => .vector (ts.map .ofText)
  | .choice id => .choice id
  | .flag on => .flag on
  | .picks ps => .picks ps

/-- The value of an entry. -/
def Entry.value : Entry → Value
  | .text t => .text t.text
  | .vector ts => .vector (ts.map (·.text))
  | .choice id => .choice id
  | .flag on => .flag on
  | .picks ps => .picks ps

/-- A place in a form that can have the keys. -/
inductive Spot
  /-- The part `part` of the field `field` (0 but for a vector). -/
  | at (field : Nat) (part : Nat := 0)
  /-- The Cancel button. -/
  | cancel
  /-- The Apply button. -/
  | apply
  /-- The OK button. -/
  | ok
deriving Repr, BEq, DecidableEq, Inhabited

/-- What is wrong or missing in a form. -/
structure Trouble where
  /-- The place of the field. -/
  field : Nat
  /-- The part of a vector that it is about. -/
  part : Nat := 0
  /-- The sentence. -/
  say : String
  /-- True when a value is missing, false when it is wrong. -/
  missing : Bool := false
deriving Repr, BEq, Inhabited

/-- A sketch shown in the picture while a line of it is picked as an axis. -/
structure AxisPeek where
  /-- The document. -/
  src : System.FilePath
  /-- The feature up to which the picture showed the part, `none` for the whole. -/
  back : Option Lean.Name
  /-- The axis that the form had. -/
  was : Array String
  /-- True when the picture shows the part again, while the field still has the keys. -/
  over : Bool := false
deriving Repr, BEq, Inhabited

/-- The part up to the feature that a form changes, shown in the picture while its edges or faces
are picked. -/
structure InputPeek where
  /-- The document. -/
  src : System.FilePath
  /-- The feature up to which the picture showed the part before, `none` for the whole. -/
  back : Option Lean.Name
  /-- The feature shown for the form. -/
  shown : Lean.Name
deriving Repr, BEq, Inhabited

/-- A change of the values that answers a refusal, offered as a button at the foot. -/
structure Fix where
  /-- The words of the button. -/
  label : String
  /-- The new values of the fields. -/
  values : Values
deriving Repr, Inhabited

/-- What the host of a form does after a key or a click. -/
inductive Act
  /-- Nothing. -/
  | none
  /-- Put this text on the clipboard. -/
  | copy (text : String)
  /-- Paste the clipboard. -/
  | paste
  /-- The form is done with this answer. -/
  | answer (a : Answer)
  /-- The key is not for the form. -/
  | pass
deriving Inhabited

/-- A click that came before the picks of its scene. -/
structure HeldClick where
  /-- The scene (`Cad.SceneData.id`). -/
  scene : Nat
  /-- The version of the text that the scene shows. -/
  version : Nat := 0
  /-- The solid that the scene shows. -/
  decl : Lean.Name := .anonymous
  /-- The field that took clicks when it came. -/
  field : Nat
  /-- The parts under the pointer, the front one first. Each has its reference beside it, which
  tells it in a later scene. -/
  hits : Array (Cad.Part × Option Cad.PartRef)
  /-- How many bodies the scene had. -/
  bodies : Nat := 0
deriving Inhabited

end Form

/-- An open form. -/
structure Form where
  /-- What it is made of. -/
  spec : Form.Spec
  /-- The values, one for each field. -/
  entries : Array Form.Entry
  /-- The document that it is about. -/
  src : System.FilePath := ""
  /-- The document tab's identity and edit generation when the form opened. -/
  srcGen : Option (Nat × Nat) := none
  /-- The definition that is edited, `none` for a new one. -/
  target? : Option String := none
  /-- The names that a name field refuses. -/
  taken : Array String := #[]
  /-- True while the form has the keys. -/
  focused : Bool := true
  /-- The place that has them. -/
  focus : Form.Spot := .ok
  /-- The pick field that takes clicks. -/
  live : Option Nat := none
  /-- The choice whose list is open, and the option marked in it. -/
  list? : Option (Nat × Nat) := none
  /-- The generation of the values: one more for each change. -/
  gen : Nat := 0
  /-- The last word of the preview, and the generation that it is about. -/
  preview? : Option (Nat × Form.Preview) := none
  /-- What answers the refusal of the preview, and the generation of the values that it is about. -/
  fix? : Option (Nat × Form.Fix) := none
  /-- The thing picked whose line is under the pointer: the field and its place. The picture marks
  it alone. -/
  over? : Option (Nat × Nat) := none
  /-- The generation and the scene (`Cad.SceneData.id`) for which the edges and faces picked have
  their names. -/
  named? : Option (Nat × Nat) := none
  /-- The first faces of a chamfer as the form chose them, by their texts. -/
  firstFaces : Array String := #[]
  /-- For a form that takes edges: `some true` while each edge picked runs straight out from one and
  the same tip of a cone, `some false` while only some do. -/
  fromTip? : Option Bool := none
  /-- Clicks that wait for the picks, in their order. -/
  held : Array Form.HeldClick := #[]
  /-- Why clicks that waited gave nothing. It stays while values are typed, until the next click. -/
  missed : String := ""
  /-- The last click that waited and is taken now: when (`State.nowMs`), its scene and the front
  part. -/
  late? : Option (Nat × Nat × Cad.Part) := none
  /-- OK was pressed while the preview was being made; `true` for Apply. -/
  waiting? : Option Bool := none
  /-- What the form says of the last click, such as a part that the field does not take. -/
  note : String := ""
  /-- The lines that OK would write, shown at the foot; none are shown when it is empty. -/
  text : Array String := #[]
  /-- The points by which the fields are scrolled. -/
  scroll : Nat := 0
  /-- The text field in which the left button is held. -/
  drag? : Option Form.Spot := none
  /-- The place of a press of the middle button in the picture, while it can be a click. -/
  middle? : Option (Nat × Nat) := none
  /-- The last key or click may have moved the caret or the focus: they are brought into view. -/
  reveal : Bool := true
  /-- The generation of the values whose picks are marked in the picture, with the line under the
  pointer then (`over?`), the scene (`Cad.SceneData.id`), and whether its links to the source were
  there. -/
  marked : Option (Nat × Option (Nat × Nat) × Nat × Bool) := none
  /-- After Apply: the next change of the document is the form's own, so `srcGen` follows it. -/
  renew : Bool := false
  /-- The values that the form opened with. When the text changes, a value that is still the same
  takes the new one of the text. -/
  base : Form.Values := #[]
  /-- The number of the change of the document that OK asked for (`Cad.Writing.serial`), and `true`
  for Apply. The form closes when the change is made, and stays when it is refused. -/
  writing? : Option (Nat × Bool) := none
deriving Inhabited

namespace Form

/-- The values. -/
def values (f : Form) : Values :=
  (f.spec.fields.zip f.entries).map fun (d, e) => (d.id, e.value)

/-- True when a value is another one than the form opened with. -/
def touched (f : Form) : Bool :=
  f.values.any fun (id, v) => !(f.base.get? id).any v.same

/-- The kind of the field `i`. -/
def kindAt? (f : Form) (i : Nat) : Option FieldKind := (f.spec.fields[i]?).map Field.kind

/-- True when the field `i` is shown. -/
def isShown (f : Form) (i : Nat) : Bool := (f.spec.fields[i]?).any (·.shown f.values)

/-- What is wrong with the field `d` at the place `i`, its entry `e` and the values `vs`. -/
private def troubleOf (taken : Array String) (vs : Values) (i : Nat) (d : Field) (e : Entry) :
    Option Trouble :=
  let checked : Option Trouble := (d.check vs).map ({ field := i, say := · })
  match d.kind, e with
  | .number _, .text t =>
    if t.text.trimAscii.isEmpty then
      if d.optional then none else
        some { field := i, say := s!"{d.label}: write a number, such as 3/8.", missing := true }
    else (numberProblem? t.text).elim checked fun say => some { field := i, say }
  | .vector parts _ _, .vector ts =>
    let bad := ts.mapIdx fun k t =>
      let name := parts.getD k ""
      if t.text.trimAscii.isEmpty then
        some { field := i, part := k, say := s!"{d.label}: write a number for {name}.",
               missing := true : Trouble }
      else (numberProblem? t.text).map fun say =>
        { field := i, part := k, say := s!"{name}: {say}" }
    (bad.findSome? id).orElse fun _ => checked
  | .name, .text t =>
    if t.text.isEmpty then
      if d.optional then none else
        some { field := i, say := s!"{d.label}: write a name.", missing := true }
    else (nameProblem? taken t.text).elim checked fun say => some { field := i, say }
  | .line, .text t =>
    if t.text.trimAscii.isEmpty && !d.optional then
      some { field := i, say := s!"{d.label}: write something.", missing := true }
    else checked
  | .term, .text t =>
    if t.text.trimAscii.isEmpty then
      if d.optional then none else
        some { field := i, say := s!"{d.label}: write its value.", missing := true }
    else (termProblem? t.text).elim checked fun say => some { field := i, say }
  | .pick what least most _, .picks ps =>
    if ps.size < least then
      some { field := i, say := askPick what least most ps.size, missing := true }
    else checked
  | _, _ => checked

/-- Everything wrong or missing in the fields shown, from the top. -/
def troubles (f : Form) : Array Trouble :=
  let vs := f.values
  ((f.spec.fields.zip f.entries).mapIdx fun i (d, e) =>
    if d.shown vs then troubleOf f.taken vs i d e else none).filterMap id

/-- `why` in words for a user. A message of Lean about a term that it cannot read names the field
whose number has a word that the file does not have, else one with a word, and says what a number
is. -/
def explained (f : Form) (why : String) : String :=
  if !isLeanWords why then why else
  let numbers : Array (String × String) := (f.spec.fields.zip f.entries).flatMap fun (d, e) =>
    if !d.shown f.values then #[] else match d.kind, e with
    | .number _, .text t => #[(d.label, t.text)]
    | .vector parts _, .vector ts => ts.mapIdx fun k t => (s!"{d.label} {parts.getD k ""}", t.text)
    | _, _ => #[]
  let odd (strange : String → Bool) := numbers.find? fun (_, t) => (wordsOf t).any strange
  match (odd (!f.taken.contains ·)).orElse fun _ => odd fun _ => true with
  | some (label, t) => s!"{label}: “{t.trimAscii}” is no number that Lean can read. {numberHelp}"
  | none => why

/-- What keeps the values from being tried, in a sentence; `none` when a preview is worth making. -/
def problem? (f : Form) : Option String := (f.troubles[0]?).map (·.say)

/-- What the preview says of the present values; `none` for a form without one. -/
def previewNow? (f : Form) : Option Preview :=
  if !f.spec.previews then none else
  match f.preview? with
  | some (g, p) => some (if g == f.gen then p else .working)
  | none => some .working

/-- `t` as the end of a sentence: with a full stop. -/
private def stopped (t : String) : String :=
  if t.endsWith "." || t.endsWith "!" || t.endsWith "?" then t else t ++ "."

/-- The state line of a form. -/
structure Status where
  /-- The line. -/
  say : String
  /-- True when a value is wrong or refused. -/
  bad : Bool := false
  /-- True while OK works. -/
  ok : Bool := false
deriving Repr, BEq, Inhabited

/-- The word of the title and the state line for a shape that is only near the one meant. -/
def approximateWord : String := "approximate"

/-- What the form says while clicks wait for the names of the edges and faces of a part of `bodies`
bodies. -/
def readingNames (bodies : Nat) : String :=
  let part := if bodies > 1 then s!" of {bodies} bodies" else ""
  s!"Reading the names of the edges and faces{part}. What you clicked follows."

/-- The state line, and whether OK works. While it does not, the line has the reason. -/
def status (f : Form) : Status :=
  let ts := f.troubles
  let shape := if f.spec.approximate then s!" The shape is {approximateWord}." else ""
  let base : Status :=
    match ts.find? (!·.missing) with
    | some t =>
      { say := s!"OK waits for this value: {(f.spec.fields[t.field]?.map (·.label)).getD ""}.",
        bad := true }
    | none =>
      match ts[0]? with
      | some t => { say := t.say }
      | none =>
        match f.previewNow? with
        | none => { say := s!"Nothing is written yet.{shape}", ok := true }
        | some .working =>
          { say := if f.waiting?.isSome then
              "Working on the preview. OK follows it; press OK again to write without it."
              else s!"Working on the preview. Nothing is written yet.{shape}", ok := true }
        | some (.drawing k n) =>
          { say := s!"Preview: {k} of {n} bodies so far. Nothing is written yet, and OK need not \
              wait.{shape}", ok := true }
        | some .built => { say := s!"Preview. Nothing is written yet.{shape}", ok := true }
        | some (.refused why) => { say := s!"Refused: {stopped why}", bad := true }
        | some (.unfinished why) =>
          { say := s!"No preview: {stopped why} OK writes it all the same.{shape}", ok := true }
        | some (.idle why) =>
          { say := s!"{stopped why} OK writes it all the same.{shape}", bad := true, ok := true }
  -- (an OK before the clicks that wait are taken would write without them)
  if let some c := f.held.back? then
    let reading := readingNames c.bodies
    { say := if f.note.isEmpty then reading else s!"{f.note} {reading}" }
  else if !f.note.isEmpty then { base with say := f.note, bad := false }
  else if f.missed.isEmpty then base else { base with say := s!"{f.missed} {base.say}" }

/-- The answer with the present values. -/
def answer (f : Form) (again : Bool := false) : Answer :=
  { op := f.spec.op, src := f.src, gen := f.srcGen, target? := f.target?,
    values? := some f.values, again }

/-- The answer of a cancelled form. -/
def cancelled (f : Form) : Answer :=
  { op := f.spec.op, src := f.src, gen := f.srcGen, target? := f.target?, values? := none }

/-- The places that can have the keys, in the order of Tab. -/
def spots (f : Form) : Array Spot :=
  let fields := (Array.range f.spec.fields.size).flatMap fun i =>
    if !f.isShown i then #[] else
    match f.entries[i]? with
    | some (.vector ts) => (Array.range ts.size).map (.at i ·)
    | some _ => #[.at i]
    | none => #[]
  fields ++ #[.cancel] ++ (if f.spec.apply then #[.apply] else #[]) ++ #[.ok]

/-- The text field at `s`. -/
def textAt? (f : Form) (s : Spot) : Option TextField :=
  match s with
  | .at i k => match f.entries[i]? with
    | some (.text t) => some t
    | some (.vector ts) => ts[k]?
    | _ => none
  | _ => none

/-- The form with the text field at `s` changed by `g`, the values as they are. -/
def mapText (f : Form) (s : Spot) (g : TextField → TextField) : Form :=
  match s with
  | .at i k =>
    { f with entries := f.entries.modify i fun
        | .text t => .text (g t)
        | .vector ts => .vector (ts.modify k g)
        | e => e }
  | _ => f

/-- The place of the pick field of `f` that takes clicks, with its kind and the most that it
holds. -/
def pickField? (f : Form) (i : Nat) : Option (PickKind × Nat × Option Nat) :=
  match f.spec.fields[i]? with
  | some { kind := .pick what least most _, .. } => some (what, least, most)
  | _ => none

/-- The things picked in the field `i`. -/
def picksAt (f : Form) (i : Nat) : Array Picked :=
  match f.entries[i]? with | some (.picks ps) => ps | _ => #[]

/-- True when the field `i` is a vector whose numbers a click can give (`FieldKind.vector`). -/
def takesHeading (f : Form) (i : Nat) : Bool := (f.kindAt? i) matches some (.vector _ _ true)

/-- The kind that a click gives to the form; `none` when no field takes clicks. -/
def wants? (f : Form) : Option PickKind := do
  let i ← f.live
  if !f.isShown i then none
  if f.takesHeading i then return .heading
  return (← f.pickField? i).1

/-- The first pick field shown that has too little. -/
private def openPick? (f : Form) : Option Nat :=
  (Array.range f.spec.fields.size).find? fun i =>
    f.isShown i && (f.pickField? i).any fun (_, least, _) => (f.picksAt i).size < least

/-- The first empty pick field shown. -/
private def emptyPick? (f : Form) : Option Nat :=
  (Array.range f.spec.fields.size).find? fun i =>
    f.isShown i && (f.pickField? i).isSome && (f.picksAt i).isEmpty

/-- The first field shown that takes any number of edges or faces. -/
private def openEnded? (f : Form) : Option Nat :=
  (Array.range f.spec.fields.size).find? fun i =>
    f.isShown i && (f.pickField? i).any fun (k, _, most) =>
      (k == .edges || k == .faces) && most.isNone

/-- The form with the keys at `s`. The text there is selected when `select` holds. A pick field
that gets them takes the clicks from then on, and so does a vector that a click can give. -/
def focusOn (f : Form) (s : Spot) (select : Bool := true) : Form :=
  let f := { f with focus := s, focused := true, list? := none, note := "", reveal := true }
  let f := if select then f.mapText s (·.selectAll) else f
  match s with
  | .at i _ =>
    if (f.pickField? i).isSome || f.takesHeading i then { f with live := some i } else f
  | _ => f

/-- The form after a change of a value. -/
def changed (f : Form) : Form :=
  let f := { f with gen := f.gen + 1, waiting? := none, note := "", reveal := true }
  -- what a change hid neither has the keys nor takes clicks
  let f := if f.live.any f.isShown then f else { f with live := f.openPick? }
  match f.focus with
  | .at i _ => if f.isShown i then f else { f with focus := f.spots[0]?.getD .ok }
  | _ => f

/-- The open form of `spec` with the values `preset` where they are given, else the fields' own. The
first number has the keys, with its text selected; the first pick field that has too little takes
the clicks, or the first one for any number of edges or faces, or the first empty one. -/
def start (spec : Spec) (src : System.FilePath) (preset : Values := #[])
    (srcGen : Option (Nat × Nat) := none) (target? : Option String := none)
    (taken : Array String := #[]) : Form :=
  let entries := spec.fields.map fun d => .of ((preset.get? d.id).getD d.init)
  let f : Form := { spec, entries, src, srcGen, target?, taken }
  let f := { f with base := f.values }
  let f := { f with live := f.openPick? <|> f.openEnded? <|> f.emptyPick? }
  let isNumber : Spot → Bool
    | .at i _ => match f.kindAt? i with
      | some (.number _) | some (.vector ..) => true
      | _ => false
    | _ => false
  let s := ((f.spots.find? isNumber).orElse fun _ =>
    f.spots.find? fun s => (f.textAt? s).isSome).getD (f.spots[0]?.getD .ok)
  let live := f.live
  let f := f.focusOn s
  { f with live := if live.isSome then live else f.live }

/-- The keys to the next place, or to the one before. -/
def step (f : Form) (forward : Bool) : Form :=
  let ss := f.spots
  let n := ss.size
  let i := (ss.findIdx? (· == f.focus)).getD (if forward then n - 1 else 0)
  f.focusOn (ss[(if forward then i + 1 else i + n - 1) % n]?.getD .ok)

/-- The number at `s` changed by `by_` steps; only a number that is written out. -/
def nudge (f : Form) (s : Spot) (by_ : Int) : Form :=
  match s, f.textAt? s with
  | .at i _, some t =>
    let step? := match f.kindAt? i with
      | some (.number d) | some (.vector _ d _) => some d
      | _ => none
    match step?, number? t.text with
    | some d, some x =>
      let new := writeNumber (x + by_ * d) (t.text.contains '.')
      (f.mapText s fun t => (t.selectAll.replace new).selectAll).changed
    | _, _ => f
  | _, _ => f

/-- The option `k` of the choice `i` chosen. -/
def choose (f : Form) (i k : Nat) : Form :=
  match f.kindAt? i with
  | some (.choice os) => match os[k]? with
    | some (id, _) =>
      { f with entries := f.entries.set! i (.choice id), list? := none }.changed
    | none => f
  | _ => f

/-- The place of the option chosen in the choice `i`, and how many there are. -/
def chosen (f : Form) (i : Nat) : Nat × Nat :=
  match f.kindAt? i, f.entries[i]? with
  | some (.choice os), some (.choice id) => ((os.findIdx? (·.1 == id)).getD 0, os.size)
  | _, _ => (0, 0)

/-- The check box `i` the other way. -/
def toggle (f : Form) (i : Nat) : Form :=
  { f with entries := f.entries.modify i fun | .flag b => .flag !b | e => e }.changed

/-- The fields named in `vs` with their new values. -/
def withValues (f : Form) (vs : Values) : Form :=
  { f with entries := (f.spec.fields.zip f.entries).map fun ((d, e) : Field × Entry) =>
      ((vs.get? d.id).map Entry.of).getD e }.changed

/-- The buttons under the pick field `i` changed to `ps`. The values stay as they are. -/
def setOffers (f : Form) (i : Nat) (ps : Array Picked) : Form :=
  let own (d : Field) : Field := match d.kind with
    | .pick what least most _ => { d with kind := .pick what least most ps }
    | _ => d
  { f with spec := { f.spec with fields := f.spec.fields.modify i own } }

/-- The change that answers the refusal of the present values. -/
def fixNow? (f : Form) : Option Fix := (f.fix?.filter (·.1 == f.gen)).map (·.2)

/-- The things picked in the field `i` changed to `ps`. -/
def setPicks (f : Form) (i : Nat) (ps : Array Picked) : Form :=
  { f with entries := f.entries.modify i fun | .picks _ => .picks ps | e => e }.changed

/-- `p` picked for the field that takes clicks: added, or taken out when it is there. A field for
one thing takes the new one in place of the old, and then the next pick field that has too little
takes the clicks. -/
def pick (f : Form) (p : Picked) : Form :=
  match f.live.bind fun i => (f.pickField? i).map (i, ·) with
  | none => f
  | some (i, what, _, most) =>
    if p.kind != what then { f with note := s!"This field takes {what.word 2}." } else
    let ps := f.picksAt i
    match ps.findIdx? (·.same p) with
    | some k => f.setPicks i (ps.eraseIdxIfInBounds k)
    | none =>
      if most == some 1 then
        let g := f.setPicks i #[p]
        match g.openPick? with
        | some j =>
          let onPick := match f.focus with | .at k _ => k == i | _ => false
          if onPick then g.focusOn (.at j) else { g with live := some j }
        | none => g
      else if most.any (ps.size ≥ ·) then
        { f with note := s!"This field takes at most {what.count (most.getD 0)}." }
      else f.setPicks i (ps.push p)

/-- The thing `k` taken out of the pick field `i`, or all of them. The field takes the clicks from
then on. -/
def drop (f : Form) (i : Nat) (k : Option Nat := none) : Form :=
  let ps := match k with
    | some k => (f.picksAt i).eraseIdxIfInBounds k
    | none => #[]
  { f.setPicks i ps with live := some i, over? := none, missed := "" }

/-- What OK does (`again`: Apply). A form with a wrong or missing value stays, with the keys at that
value, and so does one with clicks that wait. While the preview is being made, the first press waits
for it and the second does not. -/
def accept (f : Form) (again : Bool := false) : Form × Act :=
  if !f.held.isEmpty then (f, .none) else
  match f.troubles[0]? with
  | some t =>
    let i := ((f.troubles.find? (!·.missing)).getD t)
    (f.focusOn (.at i.field i.part), .none)
  | none =>
    match f.previewNow? with
    | some (.refused _) => (f, .none)
    | some .working =>
      if f.waiting?.isSome then (f, .answer (f.answer again))
      else ({ f with waiting? := some again, note := "" }, .none)
    | _ => (f, .answer (f.answer again))

/-- What the form says when an OK that waited does not count any more. -/
def okAgainText : String := "Press OK once more."

/-- The word `p` of the preview of the generation `gen`; one of older values is dropped. An OK that
waited for it follows, unless the values are refused or do nothing: the form then stays, and says
so. -/
def previewed (f : Form) (gen : Nat) (p : Preview) : Form × Act :=
  if gen != f.gen then (f, .none) else
  -- (the request to press OK again does not hide why it cannot be pressed)
  let refused := p matches .refused _ && f.note.endsWith okAgainText
  let g := { f with preview? := some (gen, p), note := if refused then "" else f.note }
  match p, f.waiting? with
  | .working, _ | _, none => (g, .none)  -- (an OK does not wait for the other bodies)
  | .refused _, _ | .idle _, _ => ({ g with waiting? := none }, .none)
  | _, some again => g.accept again

/-! ### An OK that waits while the form changes by itself -/

/-- `f` with no OK that waits, and with the reason before the request to press it again. -/
def withdrawOk (f : Form) : Form :=
  let why := if f.missed.isEmpty then "" else f.missed ++ " "
  let trouble := (f.problem?.map (· ++ " ")).getD ""
  { f with waiting? := none, note := why ++ trouble ++ okAgainText }

/-- True when `q` is the thing picked `p` with its name: a pick that has its text keeps it, and one
without gets a text for the same names at the same place. -/
def Picked.namedAs (p q : Picked) : Bool :=
  p.kind == q.kind &&
    if p.text.isEmpty then p.names == q.names && p.place == q.place else p.text == q.text

/-- True when `g` has the things picked of `f`, at most with their names told. -/
def onlyNames (f g : Form) : Bool :=
  f.entries.size == g.entries.size && (Array.range f.entries.size).all fun i =>
    let (ps, qs) := (f.picksAt i, g.picksAt i)
    ps.size == qs.size && (ps.zip qs).all fun (p, q) => p.namedAs q

/-- `g`, which is `f` after the names of its picks came, with the OK that waits in `f`. It goes on
when only the words of the picks are others. After a click that waited, a pick that was given up or
another value, and with a value that is wrong or missing, it is withdrawn, and the form says so. -/
def keepOk (f g : Form) : Form :=
  match f.waiting? with
  | none => g
  | some again =>
    if f.held.isEmpty && g.missed == f.missed && f.onlyNames g && g.problem?.isNone then
      { g with waiting? := some again }
    else g.withdrawOk

/-- Naming the picks never drops an OK that waits without a word: it goes on waiting in a form
without a wrong or missing value, or the note of the form ends with the request to press it
again. -/
theorem keepOk_waiting_or_note (f g : Form) {again : Bool} (h : f.waiting? = some again) :
    (f.keepOk g).waiting? = some again ∧ g.problem?.isNone = true ∨
      ∃ why, (f.keepOk g).note = why ++ okAgainText := by
  unfold keepOk
  rw [h]
  dsimp only
  split
  · next hc =>
    simp only [Bool.and_eq_true] at hc
    exact .inl ⟨rfl, hc.2⟩
  · exact .inr ⟨_, rfl⟩

/-- Runs the button at `s`. -/
def press (f : Form) (s : Spot) : Form × Act :=
  match s with
  | .cancel => (f, .answer f.cancelled)
  | .apply => f.accept true
  | .ok => f.accept
  | .at .. => (f, .none)

/-- A key while the list of the choice `i` is open, with the option `k` marked. -/
private def listKey (f : Form) (i k : Nat) (key : Key) : Form × Act :=
  let (_, n) := f.chosen i
  let mark (k : Nat) : Form × Act := ({ f with list? := some (i, k) }, .none)
  match key with
  | .esc => ({ f with list? := none }, .none)
  | .enter | .char ' ' => (f.choose i k, .none)
  | .up => mark (k - 1)
  | .down => mark (min (k + 1) (n - 1))
  | .home => mark 0
  | .endKey => mark (n - 1)
  | _ => (f, .none)

/-- What the key `k` does in a form that has the keys. Tab and Shift-Tab go round the places, Enter
is OK, Escape closes an open list and else cancels. Up and Down change a number by a step and a
choice by an option, Space opens a list, turns a check box and presses a button, Backspace takes out
the last thing picked. A key with Ctrl that no field takes is passed on (`Act.pass`). -/
def key (f : Form) (k : Key) (m : Mods) : Form × Act :=
  let f := { f with drag? := none }
  if let (some (i, o), true) := (f.list?, k != .tab) then f.listKey i o k else
  match k with
  | .esc => f.press .cancel
  | .tab => (f.step !m.shift, .none)
  | .enter => match f.focus with
    | .cancel => f.press .cancel
    | .apply => f.press .apply
    | _ => f.accept
  | _ =>
  match f.textAt? f.focus with
  | some t =>
    match t.key k m with
    | some (t', e) =>
      let g := f.mapText f.focus fun _ => t'
      let g := if t'.text == t.text then { g with note := "", reveal := true } else g.changed
      (g, match e with | .none => .none | .copy x => .copy x | .paste => .paste)
    | none =>
      match k with
      | .up => (f.nudge f.focus 1, .none)
      | .down => (f.nudge f.focus (-1), .none)
      | .ctrl _ | .fn _ => (f, .pass)
      | .char _ => if m.ctrl then (f, .pass) else (f, .none)
      | _ => (f, .none)
  | none =>
    match k, f.focus with
    | .ctrl _, _ | .fn _, _ => (f, .pass)
    | .char ' ', .at i _ =>
      match f.entries[i]? with
      | some (.flag _) => (f.toggle i, .none)
      | some (.choice _) => ({ f with list? := some (i, (f.chosen i).1) }, .none)
      | _ => (f, .none)
    | .char ' ', s => f.press s
    | .char _, _ => if m.ctrl then (f, .pass) else (f, .none)
    | .backspace, .at i _ | .delete, .at i _ =>
      let n := (f.picksAt i).size
      (if n == 0 then f else f.drop i (some (n - 1)), .none)
    | .up, .at i _ | .down, .at i _ =>
      let (c, n) := f.chosen i
      let c' := if k == .up then c - 1 else min (c + 1) (n - 1)
      (if c' == c then f else f.choose i c', .none)
    | .left, _ => (f.step false, .none)
    | .right, _ => (f.step true, .none)
    | _, _ => (f, .none)

end Form

end Ideil.UI
