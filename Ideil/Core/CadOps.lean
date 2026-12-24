/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
/-!
# The table of the operations of the CAD workspace

Every operation that a dialog offers is one entry of `Ops.table`: its name, its icon, its place in
the ribbon, its fields with their kinds, defaults and checks, and how its text is written. The
ribbon, the form, the rows of the tree and the writer of the source read this table, so a further
operation is a further entry. This module imports nothing.

The values of the fields go into a `Make`, which says in names and texts what the definition of a
feature is to be. The CAD worker, which knows the syntax and the types of the document, computes the
edits from it.

A value that is typed is a term of Lean. The checks here are the quick ones that need no worker: a
field that is left empty, a number that is plainly out of range, a text that could reach outside its
place. The worker parses every text as a term before it goes into the document.

## Main definitions

* `Ideil.Core.Cad.Field`, `Ideil.Core.Cad.Value`: a field and what a form gives for it.
* `Ideil.Core.Cad.Op`: an operation.
* `Ideil.Core.Cad.Ops.table`: the table.
* `Ideil.Core.Cad.Op.make`: the values of a form as a `Make`.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.Core.Cad

/-- One of the possibilities of a drop-down. -/
structure Choice where
  /-- The name by which a value refers to it. -/
  id : String
  /-- What the form shows. -/
  title : String
  /-- The text that it stands for in the source, when it stands for one. -/
  text : String := ""
  deriving Repr, BEq, Inhabited

/-- What a field asks for. -/
inductive FieldKind where
  /-- A number, or an expression with a number as its value. -/
  | number
  /-- A point: three numbers. -/
  | point
  /-- A direction: three numbers, not all of them zero. -/
  | vector
  /-- One of several possibilities. -/
  | choice (options : Array Choice)
  /-- Yes or no. -/
  | check
  /-- The name of a definition. -/
  | name
  /-- A term of another kind, as its text: a list of points, a path. -/
  | term
  /-- A feature of the file; several with `many`. -/
  | feature (many : Bool := false)
  /-- A body of a part that has several; several bodies with `many`. -/
  | body (many : Bool := false)
  /-- Edges, picked in the picture. -/
  | edges
  /-- Faces, picked in the picture. -/
  | faces
  /-- A sketch of the file. -/
  | sketch
  /-- An axis: a line of a sketch, an edge, or a coordinate axis. -/
  | axis
  /-- A plane: a coordinate plane with an offset, or a flat face. -/
  | plane
  deriving Repr, BEq, Inhabited

/-- What a value must satisfy, as far as the text alone shows it. leancad judges the rest. -/
inductive FieldCheck where
  /-- Anything that is not empty. -/
  | given
  /-- A number above zero. -/
  | positive
  /-- A number that is not below zero. -/
  | notNegative
  /-- Three numbers, not all of them zero. -/
  | notZero
  /-- Another value than that of the field named. -/
  | differs (other : String)
  /-- The field may be left empty. -/
  | optional
  deriving Repr, BEq, Inhabited

/-- What a form gives for a field. -/
inductive Value where
  /-- The text of a number, an expression, a name, or the text that a pick stands for. -/
  | text (t : String)
  /-- The texts of three numbers. -/
  | triple (x y z : String)
  /-- `Choice.id` of the possibility chosen. -/
  | chosen (id : String)
  /-- Yes or no. -/
  | flag (on : Bool)
  /-- Names of features or bodies, in the order picked. -/
  | names (ns : Array String)
  deriving Repr, BEq, Inhabited

/-- A field of a form. -/
structure Field where
  /-- Its name in the values of a form. -/
  id : String
  /-- What the form shows before it. -/
  label : String
  /-- What it asks for. -/
  kind : FieldKind
  /-- The value of a new form; none for a pick. -/
  default? : Option Value := none
  /-- What is checked while the user types. -/
  check : FieldCheck := .given
  /-- A limit or a hint that the form shows before OK. -/
  note : String := ""
  /-- The field is shown only while the choice field `.1` has one of the values `.2`. -/
  when? : Option (String × Array String) := none
  deriving Repr, BEq, Inhabited

/-- The groups of the ribbon, in their order. -/
inductive OpGroup where
  /-- Solids that numbers give. -/
  | solids
  /-- What a sketch becomes. -/
  | sketch
  /-- Two features become one. -/
  | combine
  /-- Edges and faces of a feature. -/
  | detail
  /-- Copies. -/
  | copies
  /-- Lofts and approximate shapes. -/
  | surface
  deriving Repr, BEq, Inhabited

namespace OpGroup

/-- Every group, in the order of the ribbon. -/
def all : Array OpGroup := #[.solids, .sketch, .combine, .detail, .copies, .surface]

/-- The title of the group. -/
def title : OpGroup → String
  | .solids => "Solids"
  | .sketch => "Sketch"
  | .combine => "Combine"
  | .detail => "Detail"
  | .copies => "Copies"
  | .surface => "Surface"

end OpGroup

/-- An argument of the call that an operation writes. -/
structure OpArg where
  /-- The parameter of the function. -/
  param : String
  /-- The field that gives it. -/
  field : String
  /-- True when it is written `(param := value)`. -/
  named : Bool := false
  /-- The value that the call has without the argument: with this text it is not written. -/
  dflt? : Option String := none
  deriving Repr, BEq, Inhabited

/-- How the definition of a feature is written. The texts are those for a leancad that has the word
`feature`; without it they start at `do`, and a solid of its own is `.ok (f a b)`. -/
inductive OpShape where
  /-- A solid of its own, `feature do return f a b`. It can also be joined to an earlier feature,
  cut from it or kept where the two meet: `feature do return (← base) \ f a b`. The fields are
  those of `Ops.placing`. -/
  | makes
  /-- An earlier feature with a change, `feature do (← base).f a b`. The feature is in the field
  `input`. -/
  | changes
  /-- Two earlier features with a sign between them, `feature do return (← a) ∪ (← b)`. The features
  are in the fields `input` and `other`. -/
  | joins (sign : String)
  deriving Repr, BEq, Inhabited

/-- An operation. -/
structure Op where
  /-- Its name for the program. It does not change when the title does. -/
  id : String
  /-- What the ribbon, the form and the tree show. -/
  title : String
  /-- Its icon: a name of `Ideil.UI.RingIcons` or of a Codicon. -/
  icon : String
  /-- Its place in the ribbon. -/
  group : OpGroup
  /-- One sentence for the tooltip. -/
  help : String
  /-- The function that the text calls, with its whole name. The CAD worker recognises the
  operation by it. For `OpShape.joins` the function behind the sign. -/
  decl : String
  /-- How the text is written. -/
  shape : OpShape
  /-- The stem of the names of new features: `hole` gives `hole1`, `hole2`. -/
  stem : String
  /-- The fields of its form, in order. -/
  fields : Array Field
  /-- The arguments of the call, in the order of the function's parameters. -/
  args : Array OpArg := #[]
  deriving Repr, BEq, Inhabited

/-- An argument as text. -/
structure MakeArg where
  /-- The parameter of the function. -/
  param : String
  /-- The term. -/
  text : String
  /-- True when a new argument is written `(param := text)`. -/
  named : Bool := false
  /-- True when the text is the value that the call has without the argument. -/
  dflt : Bool := false
  deriving Repr, BEq, Inhabited

/-- What the definition of a feature is to be, in names and texts. -/
structure Make where
  /-- `Op.id`. -/
  op : String
  /-- `Op.stem`. -/
  stem : String := ""
  /-- The function called, empty for two features with a sign between them. -/
  decl : String := ""
  /-- The sign between the earlier feature and the new part: `∪`, `\`, `∩`, or empty. -/
  sign : String := ""
  /-- The earlier feature, empty for a solid of its own. -/
  input : String := ""
  /-- The second earlier feature, for two features with a sign between them. -/
  other : String := ""
  /-- True when the function is applied to the earlier feature: `(← input).f a b`. -/
  method : Bool := false
  /-- The arguments of the call. -/
  args : Array MakeArg := #[]
  deriving Repr, BEq, Inhabited

/-- The longest text of a field, in bytes. -/
def maxFieldBytes : Nat := 4096

/-- Why the typed text `t` cannot go into a source file, when it cannot: it could reach outside its
place, or hide something. The CAD worker parses what passes. -/
def textRefusal? (t : String) : Option String :=
  if t.trimAscii.isEmpty then some "a value is missing"
  else if t.utf8ByteSize > maxFieldBytes then some "the text is too long"
  else if t.any (fun c => c.val < 32 || c.val == 127) then some "a value is one line of text"
  else if (t.splitOn "--").length > 1 || (t.splitOn "/-").length > 1 ||
      (t.splitOn "-/").length > 1 then
    some "a value has no comment in it"
  else none

/-- The number that a plain numeral stands for: digits, with a point, a sign or one bar. `none` for
every other expression. -/
def plainNumber? (t : String) : Option Float :=
  let digits (s : String) : Option Float :=
    match s.splitOn "." with
    | [a] => if !a.isEmpty && a.all Char.isDigit then a.toNat?.map Nat.toFloat else none
    | [a, b] =>
      if !a.isEmpty && !b.isEmpty && a.all Char.isDigit && b.all Char.isDigit && b.length ≤ 40 then
        (a ++ b).toNat?.map fun n => n.toFloat / (10 : Float) ^ b.length.toFloat
      else none
    | _ => none
  let signed (s : String) : Option Float :=
    let s := s.trimAscii.toString
    if s.startsWith "-" then (digits (s.drop 1).trimAscii.toString).map (- ·) else digits s
  let t := t.trimAscii.toString
  let t := if t.startsWith "(" && t.endsWith ")" then ((t.drop 1).dropEnd 1).toString else t
  match t.splitOn "/" with
  | [a] => signed a
  | [a, b] => do
    let (x, y) := (← signed a, ← digits b.trimAscii.toString)
    if y == 0 then none else some (x / y)
  | _ => none

namespace Field

/-- True while the form shows the field, with the values `vs`. -/
def shown (f : Field) (vs : Array (String × Value)) : Bool :=
  match f.when? with
  | none => true
  | some (other, ids) =>
    match (vs.find? (·.1 == other)).map (·.2) with
    | some (Value.chosen id) => ids.contains id
    | _ => false

/-- Why `v` is not a value of the field `f` among the values `vs`, when that shows without the
worker. -/
def refusal? (f : Field) (v : Value) (vs : Array (String × Value) := #[]) : Option String :=
  let one (t : String) : Option String :=
    if f.check == .optional && t.trimAscii.isEmpty then none else textRefusal? t
  let why? : Option String :=
    match f.kind, v with
    | .number, .text t => one t <|> match f.check, plainNumber? t with
      | .positive, some x => if x > 0 then none else some "the number has to be above 0"
      | .notNegative, some x => if x ≥ 0 then none else some "the number cannot be below 0"
      | _, _ => none
    | .point, .triple x y z => one x <|> one y <|> one z
    | .vector, .triple x y z => one x <|> one y <|> one z <|>
        if [x, y, z].all fun t => plainNumber? t == some 0 then
          some "a direction needs a number that is not 0" else none
    | .choice os, .chosen id => if os.any (·.id == id) then none else some "choose one of the list"
    | .check, .flag _ => none
    | .feature many, .names ns | .body many, .names ns =>
      if ns.isEmpty then (if f.check == .optional then none else some "nothing is picked")
      else if !many && ns.size > 1 then some "pick one only" else none
    | .number, _ | .point, _ | .vector, _ | .choice _, _ | .check, _ | .feature _, _ | .body _, _ =>
      some "a value is missing"
    | _, .text t => one t
    | _, _ => some "a value is missing"
  let same? : Option String := do
    let .differs other := f.check | none
    if (vs.find? (·.1 == other)).map (·.2) == some v then some "the two have to differ" else none
  (why? <|> same?).map fun why => s!"{f.label}: {why}"

end Field

/-- `t` as an argument of a call: with brackets unless it is one numeral or one name. -/
def asArgument (t : String) : String :=
  let t := t.trimAscii.toString
  let plain := t.all fun c => c.isAlphanum || c == '.' || c == '_' || c == '\''
  if plain && !t.startsWith "." && !t.endsWith "." then t else s!"({t})"

namespace Value

/-- The term that the value `v` of the field `f` stands for. -/
def term (f : Field) : Value → String
  | .text t => t.trimAscii.toString
  | .triple x y z => s!"vec {asArgument x} {asArgument y} {asArgument z}"
  | .chosen id =>
    match f.kind with
    | .choice os => ((os.find? (·.id == id)).map (·.text)).getD ""
    | _ => ""
  | .flag on => toString on
  | .names ns => ", ".intercalate ns.toList

end Value

namespace Ops

/-- The fields of a solid that can also be joined to an earlier feature: what becomes of it, and the
feature. -/
def placing : Array Field := #[
  { id := "result", label := "Result", default? := some (.chosen "new")
    kind := .choice #[⟨"new", "New body", ""⟩, ⟨"join", "Join", "∪"⟩, ⟨"cut", "Cut", "\\"⟩,
      ⟨"common", "Common part", "∩"⟩] },
  { id := "input", label := "Feature", kind := .feature
    when? := some ("result", #["join", "cut", "common"]) }]

/-- The field of the feature that an operation changes. -/
def inputField : Field := { id := "input", label := "Feature", kind := .feature }

/-- The fields of two features. -/
def pair (first second : String) : Array Field := #[
  { id := "input", label := first, kind := .feature },
  { id := "other", label := second, kind := .feature, check := .differs "input" }]

private def at_ (x y z : String) : Option Value := some (.triple x y z)
private def num (t : String) : Option Value := some (.text t)

/-- The plane that a shape in floating point stands on. -/
private def standsOn : Field :=
  { id := "plane", label := "Plane", kind := .term, default? := num "Approx.flat"
    note := "Its origin and directions; Approx.flat is the plane XY" }

/-- The operations, in the order of the ribbon. -/
def table : Array Op := #[
  { id := "block", title := "Block", icon := "solid-block", group := .solids
    help := "A block between two corners"
    decl := "LeanKernel.Solid.block", shape := .makes, stem := "block"
    fields := #[
      { id := "lo", label := "Low corner", kind := .point, default? := at_ "0" "0" "0" },
      { id := "hi", label := "High corner", kind := .point, default? := at_ "10" "10" "10"
        check := .differs "lo", note := "Each number is larger than that of the low corner" }]
        ++ placing
    args := #[⟨"lo", "lo", false, none⟩, ⟨"hi", "hi", false, none⟩] },
  { id := "cylinder", title := "Cylinder", icon := "solid-cylinder", group := .solids
    help := "A cylinder between the middles of its two ends"
    decl := "LeanKernel.Solid.cylinder", shape := .makes, stem := "cylinder"
    fields := #[
      { id := "p", label := "From", kind := .point, default? := at_ "0" "0" "0" },
      { id := "q", label := "To", kind := .point, default? := at_ "0" "0" "10"
        check := .differs "p" },
      { id := "r", label := "Radius", kind := .number, default? := num "5", check := .positive }]
        ++ placing
    args := #[⟨"p", "p", false, none⟩, ⟨"q", "q", false, none⟩, ⟨"r", "r", false, none⟩] },
  { id := "cone", title := "Cone", icon := "solid-cone", group := .solids
    help := "A cone, whole or cut off, between the middles of its two ends"
    decl := "LeanKernel.Solid.frustum", shape := .makes, stem := "cone"
    fields := #[
      { id := "p", label := "From", kind := .point, default? := at_ "0" "0" "0" },
      { id := "q", label := "To", kind := .point, default? := at_ "0" "0" "10"
        check := .differs "p" },
      { id := "r", label := "Radius at the start", kind := .number, default? := num "5"
        check := .notNegative },
      { id := "s", label := "Radius at the end", kind := .number, default? := num "0"
        check := .notNegative, note := "0 gives a point" }]
        ++ placing
    args := #[⟨"p", "p", false, none⟩, ⟨"q", "q", false, none⟩, ⟨"r", "r", false, none⟩,
      ⟨"s", "s", false, none⟩] },
  { id := "ball", title := "Ball", icon := "solid-ball", group := .solids
    help := "A ball"
    decl := "LeanKernel.Solid.ball", shape := .makes, stem := "ball"
    fields := #[
      { id := "c", label := "Centre", kind := .point, default? := at_ "0" "0" "0" },
      { id := "r", label := "Radius", kind := .number, default? := num "5", check := .positive }]
        ++ placing
    args := #[⟨"c", "c", false, none⟩, ⟨"r", "r", false, none⟩] },
  { id := "ring", title := "Ring", icon := "solid-ring", group := .solids
    help := "A round ring about an axis"
    decl := "LeanKernel.Solid.ring", shape := .makes, stem := "ring"
    fields := #[
      { id := "c", label := "Centre", kind := .point, default? := at_ "0" "0" "0" },
      { id := "a", label := "Axis", kind := .vector, default? := at_ "0" "0" "1"
        check := .notZero },
      { id := "R", label := "Radius of the ring", kind := .number, default? := num "10"
        check := .positive, note := "From the centre to the middle of the tube" },
      { id := "r", label := "Radius of the tube", kind := .number, default? := num "2"
        check := .positive }]
        ++ placing
    args := #[⟨"c", "c", false, none⟩, ⟨"a", "a", false, none⟩, ⟨"R", "R", false, none⟩,
      ⟨"r", "r", false, none⟩] },
  { id := "thread", title := "Thread", icon := "loft-smooth", group := .surface
    help := "A thread to join to a shaft or to cut from a hole; the result is approximate"
    decl := "LeanKernel.Approx.thread", shape := .makes, stem := "thread"
    fields := #[
      { id := "diameter", label := "Diameter", kind := .number, default? := num "10"
        check := .positive, note := "The outer diameter: 10 for M10" },
      { id := "pitch", label := "Pitch", kind := .number, default? := num "3/2"
        check := .positive, note := "The way along the axis in one turn" },
      { id := "length", label := "Length", kind := .number, default? := num "20"
        check := .positive },
      { id := "hand", label := "Hand", default? := some (.chosen "right")
        kind := .choice #[⟨"right", "Right", ".right"⟩, ⟨"left", "Left", ".left"⟩] },
      { id := "side", label := "Side", default? := some (.chosen "outside")
        kind := .choice #[⟨"outside", "Outside, for a bolt", ".outside"⟩,
          ⟨"inside", "Inside, to cut from a hole", ".inside"⟩] },
      { id := "clearance", label := "Clearance", kind := .number, default? := num "0"
        check := .notNegative, note := "Makes a bolt thinner or a hole wider" }, standsOn]
        ++ placing
    args := #[⟨"diameter", "diameter", false, none⟩, ⟨"pitch", "pitch", false, none⟩,
      ⟨"length", "length", false, none⟩, ⟨"hand", "hand", true, some ".right"⟩,
      ⟨"side", "side", true, some ".outside"⟩, ⟨"clearance", "clearance", true, some "0"⟩,
      ⟨"plane", "plane", true, some "Approx.flat"⟩] },
  { id := "pipe", title := "Pipe", icon := "loft-smooth", group := .surface
    help := "A round pipe or a wire along a path; the result is approximate"
    decl := "LeanKernel.Approx.pipe", shape := .makes, stem := "pipe"
    fields := #[
      { id := "path", label := "Path", kind := .term
        default? := num ".bent [vec 0 0 0, vec 40 0 0, vec 40 30 0] 8"
        note := ".bent [points] radius rounds the corners, .through [points] is a smooth curve" },
      { id := "radius", label := "Radius", kind := .number, default? := num "3"
        check := .positive, note := "The outer radius" },
      { id := "wall", label := "Wall", kind := .number, default? := num "0"
        check := .notNegative, note := "0 gives a solid bar" }, standsOn]
        ++ placing
    args := #[⟨"path", "path", false, none⟩, ⟨"radius", "radius", false, none⟩,
      ⟨"wall", "wall", true, some "0"⟩, ⟨"plane", "plane", true, some "Approx.flat"⟩] },
  { id := "smoothExtrude", title := "Smooth outline", icon := "loft-smooth", group := .surface
    help := "A smooth closed curve through points, drawn up to a solid; the result is approximate"
    decl := "LeanKernel.Approx.extruded", shape := .makes, stem := "smooth"
    fields := #[
      { id := "points", label := "Points", kind := .term
        default? := num "[(10, 0), (0, 8), (-10, 0), (0, -8)]"
        note := "The curve goes through them in order and closes" },
      { id := "lo", label := "From height", kind := .number, default? := num "0" },
      { id := "hi", label := "To height", kind := .number, default? := num "10"
        check := .differs "lo" }, standsOn]
        ++ placing
    args := #[⟨"points", "points", false, none⟩, ⟨"lo", "lo", false, none⟩,
      ⟨"hi", "hi", false, none⟩, ⟨"plane", "plane", true, some "Approx.flat"⟩] },
  { id := "smoothRevolve", title := "Smooth outline turned", icon := "loft-smooth"
    group := .surface
    help := "A smooth closed curve through points, turned about an axis; the result is approximate"
    decl := "LeanKernel.Approx.revolved", shape := .makes, stem := "turned"
    fields := #[
      { id := "points", label := "Points", kind := .term
        default? := num "[(10, 0), (13, 4), (10, 9), (6, 4)]"
        note := "The distance from the axis and the height of each" },
      { id := "degrees", label := "Angle", kind := .number, default? := num "360"
        check := .positive, note := "In degrees; 360 is a whole turn" }, standsOn]
        ++ placing
    args := #[⟨"points", "points", false, none⟩, ⟨"degrees", "degrees", true, some "360"⟩,
      ⟨"plane", "plane", true, some "Approx.flat"⟩] },
  { id := "union", title := "Join", icon := "solid-union", group := .combine
    help := "Two features as one"
    decl := "Union.union", shape := .joins "∪", stem := "joined"
    fields := pair "First feature" "Second feature" },
  { id := "difference", title := "Cut", icon := "solid-difference", group := .combine
    help := "One feature without the other"
    decl := "SDiff.sdiff", shape := .joins "\\", stem := "cut"
    fields := pair "Feature" "Cut away" },
  { id := "intersection", title := "Common", icon := "solid-intersection", group := .combine
    help := "What two features have in common"
    decl := "Inter.inter", shape := .joins "∩", stem := "common"
    fields := pair "First feature" "Second feature" }]

/-- The operation named `id`. -/
def find? (id : String) : Option Op := table.find? (·.id == id)

/-- The operation whose text calls the function `decl`, or has the sign that stands for it. -/
def ofDecl? (decl : String) : Option Op := table.find? (·.decl == decl)

end Ops

namespace Op

/-- The values of a new form of the operation. -/
def defaults (o : Op) : Array (String × Value) :=
  o.fields.filterMap fun f => f.default?.map (f.id, ·)

/-- What is wrong with the values `vs`, field by field, as far as it shows without the worker. -/
def refusals (o : Op) (vs : Array (String × Value)) : Array (String × String) :=
  o.fields.filterMap fun f =>
    if !f.shown vs then none else
    match vs.find? (·.1 == f.id) with
    | some (_, v) => (f.refusal? v vs).map (f.id, ·)
    | none => if f.check == .optional then none else some (f.id, s!"{f.label}: a value is missing")

/-- The definition that the values `vs` of the form of `o` stand for, or the first thing that is
wrong with them. -/
def make (o : Op) (vs : Array (String × Value)) : Except String Make := do
  if let some (_, why) := (o.refusals vs)[0]? then throw why
  let value? (id : String) : Option (Field × Value) := do
    let f ← o.fields.find? (·.id == id)
    if !f.shown vs then none
    return (f, (← vs.find? (·.1 == id)).2)
  let first (name : String) : String := match value? name with
    | some (_, Value.names ns) => ns[0]?.getD ""
    | _ => ""
  let args ← o.args.filterMapM fun a => do
    let some (f, v) := value? a.field | return none
    let text := v.term f
    if text.isEmpty then
      if f.check == .optional then return none
      throw s!"{f.label}: a value is missing"
    return some { param := a.param, text, named := a.named, dflt := a.dflt? == some text }
  match o.shape with
  | .makes =>
    let sign := match value? "result" with | some (f, v) => v.term f | none => ""
    return { op := o.id, stem := o.stem, decl := o.decl, sign, args
             input := if sign.isEmpty then "" else first "input" }
  | .changes =>
    return { op := o.id, stem := o.stem, decl := o.decl, input := first "input", method := true
             args }
  | .joins sign =>
    return { op := o.id, stem := o.stem, sign, input := first "input", other := first "other" }

end Op

end Ideil.Core.Cad
