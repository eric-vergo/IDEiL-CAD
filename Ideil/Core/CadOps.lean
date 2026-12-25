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
* `Ideil.Core.Cad.Op.read`: the arguments of a call in the text as the values of a form.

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
  /-- A term of another kind, as its text: a list of points, a path, a value that the document
  computes. A form shows an argument so too when its own field cannot hold it (`Op.withTerms`). -/
  | term
  /-- Several words with commas between them, as in `3, 2-2`. The source has a list of texts. -/
  | texts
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
  /-- A whole number, 1 or more. -/
  | whole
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

/-- A part of the text of an argument that several fields give. -/
inductive ArgPart where
  /-- The text `t` as it stands. -/
  | text (t : String)
  /-- The value of the field `field`. -/
  | value (field : String)
  /-- ` (param := value)` with the value of `field`, left out when that is `dflt`. -/
  | option (param field dflt : String)
  deriving Repr, BEq, Inhabited

/-- An argument of the call that an operation writes. A parameter can have several entries, each
with a `when?`: they are the ways to give it, and the form chooses one. -/
structure OpArg where
  /-- The parameter of the function. -/
  param : String
  /-- The field that gives it. With `form` the field that it belongs to in messages. -/
  field : String
  /-- True when it is written `(param := value)`. -/
  named : Bool := false
  /-- The value that the call has without the argument: with this text it is not written. -/
  dflt? : Option String := none
  /-- The parts of the text, when it is more than the value of `field`: `.two 1 2`. -/
  form : Array ArgPart := #[]
  /-- The argument is written only while the choice field `.1` has one of the values `.2`. -/
  when? : Option (String × Array String) := none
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
  /-- The sign of an operation of the shape `OpShape.makes` that always changes an earlier feature,
  as a hole does. -/
  sign : String := ""
  /-- The field with the sketch that the function is applied to, `plan.extrude 0 5`. -/
  on : String := ""
  /-- The function that a part of several bodies has in the place of `decl`. -/
  several : String := ""
  deriving Repr, BEq, Inhabited

/-- An argument as text. -/
structure MakeArg where
  /-- The parameter of the function. -/
  param : String
  /-- The term. -/
  text : String
  /-- True when a new argument is written `(param := text)`. -/
  named : Bool := false
  /-- True when the text is the value that the call has without the argument. An empty text with it
  stands for that value whatever it is. -/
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
  /-- The sketch that the function is applied to, or empty: `plan.extrude 0 5`. -/
  on : String := ""
  /-- The function in the place of `decl` when the earlier feature has several bodies, or empty. -/
  several : String := ""
  /-- The bodies of the earlier feature that change, by their names; none for a feature of one body:
  `(← input).on "top.inside" fun s => s.f a b`. -/
  bodies : Array String := #[]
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
      | .whole, some x =>
        if x ≥ 1 && x == x.floor then none else some "a whole number is needed, 1 or more"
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
    | .edges, .text t | .faces, .text t =>
      if t.trimAscii.toString == "[]" then
        if f.check == .optional then none else some "nothing is picked"
      else one t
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
  let dot := t.startsWith "." && !((t.toList[1]?).any Char.isAlpha)
  if plain && !dot && !t.endsWith "." then t else s!"({t})"

/-- The words of `3, 2-2`. -/
def wordsOf (t : String) : Array String :=
  (((t.splitOn ",").map (·.trimAscii.toString)).filter (!·.isEmpty)).toArray

/-- The list of the texts `ts` as a term. -/
def listTerm (ts : Array String) : String := s!"[{", ".intercalate (ts.map String.quote).toList}]"

/-- The words that a form takes for an axis or a plane of the coordinates, as `X` and `XY`. In a
document they are names like others, and a definition can have one of them. -/
def FieldKind.words : FieldKind → List String
  | .axis => ["X", "Y", "Z"]
  | .plane => ["XY", "XZ", "YZ"]
  | _ => []

/-- What stands in the round brackets around the whole of `t`, when they are one pair. -/
def inBrackets? (t : String) : Option String := Id.run do
  let t := t.trimAscii.toString
  unless t.startsWith "(" do return none
  let mut depth := 0
  let mut quoted := false
  let mut escaped := false
  let mut left := t.length
  for c in t.toList do
    left := left - 1
    if quoted then
      quoted := escaped || c != '"'
      escaped := !escaped && c == '\\'
    else if c == '"' then quoted := true
    else if c == '(' then depth := depth + 1
    else if c == ')' then depth := depth - 1
    if depth == 0 then
      return if left == 0 then some ((t.drop 1).dropEnd 1).trimAscii.toString else none
  return none

namespace Value

/-- The term that the value `v` of the field `f` stands for. The axes and planes of the coordinates
can have their plain names (`FieldKind.words`), and a list of texts its words. A text in brackets is
a term as it stands: `(X)` is the definition `X` of the document. -/
def term (f : Field) : Value → String
  | .text t =>
    let t := t.trimAscii.toString
    match f.kind, inBrackets? t with
    | .texts, some t | .axis, some t | .plane, some t | .term, some t => t
    | .texts, none => listTerm (wordsOf t)
    | k, _ => if k.words.contains t then "." ++ t.toLower else t
  | .triple x y z => s!"vec {asArgument x} {asArgument y} {asArgument z}"
  | .chosen id =>
    match f.kind with
    | .choice os => ((os.find? (·.id == id)).map (·.text)).getD ""
    | _ => ""
  | .flag on => toString on
  | .names ns =>
    match f.kind with
    | .body true => listTerm ns
    | .body false => (ns[0]?).elim "" String.quote
    | _ => ", ".intercalate ns.toList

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

/-- An argument that is the value of the field `field`, its parameter having the same name. -/
private def plain (field : String) : OpArg := { param := field, field }

/-- The same, written with its name, and only when it is not `dflt`. -/
private def option (field dflt : String) : OpArg :=
  { param := field, field, named := true, dflt? := some dflt }

/-- The bodies that an operation on edges or faces changes. -/
private def bodiesField : Field :=
  { id := "bodies", label := "Bodies", kind := .body true, check := .optional
    note := "Only for a part of several bodies: those that change" }

/-- The sketch that a solid or a cut is made from. -/
private def sketchField : Field := { id := "sketch", label := "Sketch", kind := .sketch }

/-- The plane that a sketch stands on. -/
private def sketchPlane : Field :=
  { id := "plane", label := "Plane", kind := .plane, default? := num ".xy"
    note := "Where the sketch stands: a coordinate plane or a flat face" }

/-- The number of copies. -/
private def countField : Field :=
  { id := "count", label := "Count", kind := .number, default? := num "4", check := .whole
    note := "The first copy is the original" }

/-- The fields of copies along one or two directions. -/
private def alongFields : Array Field := #[
  { id := "dir", label := "Direction", kind := .vector, default? := at_ "1" "0" "0"
    check := .notZero, note := "Its length does not matter" },
  { id := "distance", label := "Distance", kind := .number, default? := num "10"
    note := "From one copy to the next, not 0; below 0 it goes the other way" },
  countField,
  { id := "rows", label := "Second direction", default? := some (.chosen "one")
    kind := .choice #[⟨"one", "No", ""⟩, ⟨"two", "Yes", ""⟩] },
  { id := "dir2", label := "Direction 2", kind := .vector, default? := at_ "0" "1" "0"
    check := .notZero, note := "Not along the first direction", when? := some ("rows", #["two"]) },
  { id := "distance2", label := "Distance 2", kind := .number, default? := num "10"
    when? := some ("rows", #["two"]) },
  { id := "count2", label := "Count 2", kind := .number, default? := num "2", check := .whole
    when? := some ("rows", #["two"]) }]

/-- Their arguments. -/
private def alongArgs : Array OpArg := #[plain "dir", plain "distance", plain "count",
  option "dir2" "vec 0 1 0", option "distance2" "1", option "count2" "1"]

/-- The fields of copies round an axis. -/
private def aroundFields : Array Field := #[
  { id := "axis", label := "Axis", kind := .axis, default? := num ".z" }, countField,
  { id := "spread", label := "Spread", default? := some (.chosen "whole")
    kind := .choice #[⟨"whole", "Evenly round a whole turn", ""⟩, ⟨"angle", "By an angle", ""⟩] },
  { id := "angle", label := "Angle between copies", kind := .number, default? := num "30"
    when? := some ("spread", #["angle"])
    note := "In degrees. Multiples of 3 and halves of them are exact, others are rounded" }]

/-- Their arguments. -/
private def aroundArgs : Array OpArg :=
  #[plain "axis", plain "count", { param := "angle", field := "angle", named := true }]

/-- The copies that are left out. -/
private def withoutField : Field :=
  { id := "without", label := "Leave out", kind := .texts, check := .optional
    note := "Numbers of copies: 3, or 2-2 for the second in the second row" }

/-- The bodies that an operation on a part of several bodies is about. -/
private def onlyField : Field :=
  { id := "only", label := "Bodies", kind := .body true, check := .optional
    note := "None picked: all" }

/-- An entry for copies: the function `decl` of `LeanKernel`, the fields and arguments beside those
of the pattern, and the pattern along directions or round an axis. -/
private def copies (id title decl stem help : String) (around : Bool)
    (first : Array Field := #[]) (bodies : Bool := false) : Op :=
  { id, title, icon := "pattern-copies", group := .copies, help, decl := "LeanKernel." ++ decl
    shape := .changes, stem
    fields := #[inputField] ++ first ++ (if around then aroundFields else alongFields) ++
      (if bodies then #[onlyField] else #[]) ++ #[withoutField]
    args := first.map (plain ·.id) ++ (if around then aroundArgs else alongArgs) ++
      (if bodies then #[option "only" "[]"] else #[]) ++ #[option "without" "[]"] }

/-- The tool whose copies are cut away. -/
private def toolField : Field :=
  { id := "tool", label := "Tool to cut with", kind := .feature, check := .differs "input" }

/-- The plane of a mirror. -/
private def mirrorPlane : Field :=
  { id := "plane", label := "Plane", kind := .plane, default? := num ".yz"
    note := "A coordinate plane or a flat face" }

/-- The piece whose copies are joined. -/
private def pieceField : Field :=
  { id := "piece", label := "Piece to add", kind := .feature, check := .differs "input" }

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
    args := #[plain "lo", plain "hi"] },
  { id := "cylinder", title := "Cylinder", icon := "solid-cylinder", group := .solids
    help := "A cylinder between the middles of its two ends"
    decl := "LeanKernel.Solid.cylinder", shape := .makes, stem := "cylinder"
    fields := #[
      { id := "p", label := "From", kind := .point, default? := at_ "0" "0" "0" },
      { id := "q", label := "To", kind := .point, default? := at_ "0" "0" "10"
        check := .differs "p" },
      { id := "r", label := "Radius", kind := .number, default? := num "5", check := .positive }]
        ++ placing
    args := #[plain "p", plain "q", plain "r"] },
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
    args := #[plain "p", plain "q", plain "r",
      plain "s"] },
  { id := "ball", title := "Ball", icon := "solid-ball", group := .solids
    help := "A ball"
    decl := "LeanKernel.Solid.ball", shape := .makes, stem := "ball"
    fields := #[
      { id := "c", label := "Centre", kind := .point, default? := at_ "0" "0" "0" },
      { id := "r", label := "Radius", kind := .number, default? := num "5", check := .positive }]
        ++ placing
    args := #[plain "c", plain "r"] },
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
    args := #[plain "c", plain "a", plain "R",
      plain "r"] },
  { id := "sketch", title := "Sketch", icon := "sketch-new", group := .sketch
    help := "A drawing in a plane or on a flat face"
    decl := "Sketch.Build.sketch", shape := .makes, stem := "sketch"
    fields := #[
      { id := "plane", label := "Plane or flat face", kind := .plane
        note := "Click a plane or a flat face in the picture" },
      { id := "offset", label := "Distance from it", kind := .number, default? := num "0"
        note := "Along the normal; below 0 it goes the other way" },
      { id := "turn", label := "Turn the axes by", default? := some (.chosen "0")
        kind := .choice #[⟨"0", "0°", "0"⟩, ⟨"1", "90°", "1"⟩, ⟨"2", "180°", "2"⟩,
          ⟨"3", "270°", "3"⟩] }]
    -- (the writer makes one term of the three)
    args := #[{ plain "plane" with named := true }, option "offset" "0", option "turn" "0"] },
  { id := "thread", title := "Thread", icon := "loft-smooth", group := .surface
    help := "A thread to join to a shaft or to cut from a hole; the result is approximate"
    decl := "LeanKernel.Approx.thread", shape := .makes, stem := "thread"
    fields := #[
      { id := "diameter", label := "Diameter", kind := .number, default? := num "10"
        check := .positive, note := "The outer diameter" },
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
    args := #[plain "diameter", plain "pitch",
      plain "length", option "hand" ".right",
      option "side" ".outside", option "clearance" "0",
      option "plane" "Approx.flat"] },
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
    args := #[plain "path", plain "radius",
      option "wall" "0", option "plane" "Approx.flat"] },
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
    args := #[plain "points", plain "lo",
      plain "hi", option "plane" "Approx.flat"] },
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
    args := #[plain "points", option "degrees" "360",
      option "plane" "Approx.flat"] },
  { id := "extrude", title := "Extrude", icon := "feature-extrude", group := .sketch
    help := "A sketch drawn up to a solid"
    decl := "Sketch.extrude", shape := .makes, stem := "extrude", on := "sketch"
    fields := #[sketchField,
      { id := "lo", label := "From height", kind := .number, default? := num "0" },
      { id := "hi", label := "To height", kind := .number, default? := num "10"
        check := .differs "lo", note := "Both are measured along the normal of the plane" },
      sketchPlane] ++ placing
    args := #[plain "lo", plain "hi", option "plane" ".xy"] },
  { id := "revolve", title := "Revolve", icon := "feature-revolve", group := .sketch
    help := "A sketch turned about an axis in its plane"
    decl := "Sketch.revolve", shape := .makes, stem := "revolve", on := "sketch"
    fields := #[sketchField,
      { id := "axis", label := "Axis", kind := .axis, default? := num ".y"
        note := "An axis of the sketch, or a line of it by its name: .line \"axis\"" },
      { id := "turn", label := "Turn", default? := some (.chosen "whole")
        kind := .choice #[⟨"whole", "A whole turn", ""⟩, ⟨"angle", "By an angle", ""⟩] },
      { id := "degrees", label := "Angle", kind := .number, default? := num "90"
        when? := some ("turn", #["angle"])
        note := "In degrees. 90, 180 and 270 are exact, others are approximate" },
      sketchPlane] ++ placing
    args := #[plain "axis", { param := "degrees", field := "degrees", named := true },
      option "plane" ".xy"] },
  { id := "hole", title := "Hole", icon := "feature-hole", group := .detail
    help := "A round hole between two points"
    decl := "LeanKernel.Solid.cylinder", shape := .makes, stem := "hole", sign := "\\"
    fields := #[inputField,
      { id := "p", label := "From", kind := .point, default? := at_ "0" "0" "0"
        note := "Start a little outside of the part" },
      { id := "q", label := "To", kind := .point, default? := at_ "0" "0" "10"
        check := .differs "p" },
      { id := "r", label := "Radius", kind := .number, default? := num "1", check := .positive }]
    args := #[plain "p", plain "q", plain "r"] },
  { id := "round", title := "Round", icon := "feature-round", group := .detail
    help := "Rounds the edges picked"
    decl := "LeanKernel.Solid.filletedOn", shape := .changes, stem := "round"
    fields := #[inputField, { id := "edges", label := "Edges", kind := .edges },
      { id := "r", label := "Radius", kind := .number, default? := num "1", check := .positive },
      bodiesField]
    args := #[plain "edges", plain "r"] },
  { id := "chamfer", title := "Chamfer", icon := "feature-chamfer", group := .detail
    help := "Cuts the edges picked off at a slant"
    decl := "LeanKernel.Solid.chamferedOn", shape := .changes, stem := "chamfer"
    fields := #[inputField, { id := "edges", label := "Edges", kind := .edges },
      { id := "how", label := "Sizes", default? := some (.chosen "even")
        kind := .choice #[⟨"even", "Both the same", ""⟩, ⟨"two", "Two sizes", ""⟩,
          ⟨"angle", "A size and an angle", ""⟩] },
      { id := "d", label := "Size", kind := .number, default? := num "1", check := .positive },
      { id := "e", label := "Second size", kind := .number, default? := num "1"
        check := .positive, when? := some ("how", #["two"]) },
      { id := "a", label := "Angle", kind := .number, default? := num "45", check := .positive
        when? := some ("how", #["angle"]), note := "In degrees, to the first face" },
      { id := "first", label := "First faces", kind := .faces
        when? := some ("how", #["two", "angle"])
        note := "One face of each edge: the first size is measured on it" }, bodiesField]
    args := #[plain "edges",
      { param := "b", field := "d", form := #[.text ".two ", .value "d", .text " ", .value "d"]
        when? := some ("how", #["even"]) },
      { param := "b", field := "d", form := #[.text ".two ", .value "d", .text " ", .value "e"]
        when? := some ("how", #["two"]) },
      { param := "b", field := "d", when? := some ("how", #["angle"])
        form := #[.text ".angled ", .value "d", .text " (.ofDegrees ", .value "a", .text ")"] },
      { param := "first", field := "first", named := true }] },
  { id := "shell", title := "Shell", icon := "feature-shell", group := .detail
    help := "Hollows a solid out to a wall, open at the faces picked"
    decl := "LeanKernel.Solid.shelledOn", shape := .changes, stem := "shell"
    fields := #[inputField,
      { id := "faces", label := "Open faces", kind := .faces, default? := num "[]"
        check := .optional, note := "None picked: a closed hollow" },
      { id := "t", label := "Wall", kind := .number, default? := num "1", check := .positive },
      { id := "outward", label := "Wall on the outside", kind := .check
        default? := some (.flag false) }, bodiesField]
    args := #[plain "faces", plain "t", option "outward" "false"] },
  { id := "draft", title := "Draft", icon := "feature-draft", group := .detail
    help := "Tilts the faces picked, so that a part leaves its mould"
    decl := "LeanKernel.Solid.draftedOn", shape := .changes, stem := "draft"
    fields := #[inputField, { id := "faces", label := "Faces", kind := .faces },
      { id := "pull", label := "Direction of pull", kind := .vector, default? := at_ "0" "0" "1"
        check := .notZero },
      { id := "level", label := "Level", kind := .number, default? := num "0"
        note := "Where the size of the part stays: direction · point = level" },
      { id := "a", label := "Angle", kind := .number, default? := num "3"
        note := "In degrees. The faces lean in along the pull, below 0 out" }, bodiesField]
    args := #[plain "faces", plain "pull", plain "level",
      { param := "a", field := "a", form := #[.text ".ofDegrees ", .value "a"] }] },
  { id := "split", title := "Split", icon := "feature-split", group := .detail
    help := "Parts a solid into bodies, which all stay"
    decl := "LeanKernel.Solid.split", several := "LeanKernel.Bodies.split", shape := .changes
    stem := "split"
    fields := #[inputField,
      { id := "by", label := "Split by", default? := some (.chosen "solid")
        kind := .choice #[⟨"solid", "A solid", ""⟩, ⟨"plane", "A plane", ""⟩,
          ⟨"sketch", "A sketch, straight through", ""⟩, ⟨"turned", "A sketch, turned", ""⟩] },
      { id := "tool", label := "Solid", kind := .feature, check := .differs "input"
        when? := some ("by", #["solid"]) },
      { id := "point", label := "Point of the plane", kind := .point, default? := at_ "0" "0" "0"
        when? := some ("by", #["plane"]) },
      { id := "normal", label := "Direction", kind := .vector, default? := at_ "0" "0" "1"
        check := .notZero, note := "Square to the plane; it points to the inside"
        when? := some ("by", #["plane"]) },
      { sketchField with when? := some ("by", #["sketch", "turned"])
                         note := "An open line has its inside to the left" },
      { id := "axis", label := "Axis", kind := .axis, default? := num ".y"
        when? := some ("by", #["turned"]) },
      { sketchPlane with when? := some ("by", #["sketch", "turned"]) },
      { id := "only", label := "Bodies", kind := .body true, check := .optional
        note := "For a part of several bodies: those that are split. None picked: all" }]
    args := #[
      { param := "tool", field := "tool", when? := some ("by", #["solid"]) },
      { param := "tool", field := "point", when? := some ("by", #["plane"])
        form := #[.text "Cutter.plane ", .value "point", .text " ", .value "normal"] },
      { param := "tool", field := "sketch", when? := some ("by", #["sketch"])
        form := #[.text "← ", .value "sketch", .text ".extrudeCutter",
          .option "plane" "plane" ".xy"] },
      { param := "tool", field := "sketch", when? := some ("by", #["turned"])
        form := #[.text "← ", .value "sketch", .text ".revolveCutter ", .value "axis",
          .option "plane" "plane" ".xy"] },
      option "only" "[]"] },
  { id := "mirror", title := "Mirror", icon := "pattern-mirror", group := .copies
    help := "A part and its mirror image at a plane, as one part"
    decl := "LeanKernel.Solid.mirrored", shape := .changes, stem := "mirror"
    fields := #[inputField, mirrorPlane,
      { id := "keep", label := "Keep the original and join the two", kind := .check
        default? := some (.flag true) }]
    args := #[plain "plane", option "keep" "true"] },
  { id := "mirrorApart", title := "Mirror as Bodies", icon := "pattern-mirror", group := .copies
    help := "A part and its mirror image as two bodies"
    decl := "LeanKernel.Solid.mirroredApart", shape := .changes, stem := "mirror"
    fields := #[inputField, mirrorPlane], args := #[plain "plane"] },
  { id := "mirrorBodies", title := "Mirror Bodies", icon := "pattern-mirror", group := .copies
    help := "Mirror images of bodies"
    decl := "LeanKernel.Bodies.mirrored", shape := .changes, stem := "mirror"
    fields := #[inputField, mirrorPlane, onlyField,
      { id := "keep", label := "Keep the originals", kind := .check
        default? := some (.flag true) }]
    args := #[plain "plane", option "only" "[]", option "keep" "true"] },
  copies "cutAlong" "Hole Pattern in Rows" "Solid.cutAlong" "holes"
    "Copies of a tool cut away, along one or two directions" false #[toolField],
  copies "cutAround" "Hole Pattern in a Circle" "Solid.cutAround" "holes"
    "Copies of a tool cut away, round an axis" true #[toolField],
  copies "joinAlong" "Pieces in Rows" "Solid.joinAlong" "pieces"
    "Copies of a piece joined to a part, along one or two directions" false #[pieceField],
  copies "joinAround" "Pieces in a Circle" "Solid.joinAround" "pieces"
    "Copies of a piece joined to a part, round an axis" true #[pieceField],
  copies "copiedAlong" "Part in Rows" "Solid.copiedAlong" "copies"
    "Copies of a whole part, joined to one" false,
  copies "copiedAround" "Part in a Circle" "Solid.copiedAround" "copies"
    "Copies of a whole part round an axis, joined to one" true,
  copies "apartAlong" "Bodies in Rows" "Solid.apartAlong" "bodies"
    "Copies of a part as bodies of their own, along one or two directions" false,
  copies "apartAround" "Bodies in a Circle" "Solid.apartAround" "bodies"
    "Copies of a part as bodies of their own, round an axis" true,
  copies "bodiesAlong" "Copy Bodies in Rows" "Bodies.copiedAlong" "copies"
    "Copies of bodies along one or two directions" false (bodies := true),
  copies "bodiesAround" "Copy Bodies in a Circle" "Bodies.copiedAround" "copies"
    "Copies of bodies round an axis" true (bodies := true),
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
def ofDecl? (decl : String) : Option Op :=
  if decl.isEmpty then none else table.find? fun o => o.decl == decl || o.several == decl

end Ops

namespace Op

/-- The values of a new form of the operation. -/
def defaults (o : Op) : Array (String × Value) :=
  o.fields.filterMap fun f => f.default?.map (f.id, ·)

/-- The operation with the fields `ids` shown as the text of their terms. -/
def withTerms (o : Op) (ids : Array String) : Op :=
  { o with fields := o.fields.map fun f =>
      if ids.contains f.id then { f with kind := .term, check := .given, note := "" } else f }

/-- What is wrong with the values `vs`, field by field, as far as it shows without the worker. -/
def refusals (o : Op) (vs : Array (String × Value)) : Array (String × String) :=
  o.fields.filterMap fun f =>
    if !f.shown vs then none else
    match vs.find? (·.1 == f.id) with
    | some (_, v) => (f.refusal? v vs).map (f.id, ·)
    | none => if f.check == .optional then none else some (f.id, s!"{f.label}: a value is missing")

/-- True while the condition `when?` holds among the values `vs`. -/
private def holds (vs : Array (String × Value)) : Option (String × Array String) → Bool
  | none => true
  | some (field, ids) => match (vs.find? (·.1 == field)).map (·.2) with
    | some (Value.chosen id) => ids.contains id
    | _ => false

/-- The definition that the values `vs` of the form of `o` stand for, or the first thing that is
wrong with them. An argument that the form does not show goes back to its default. -/
def make (o : Op) (vs : Array (String × Value)) : Except String Make := do
  if let some (_, why) := (o.refusals vs)[0]? then throw why
  let value? (id : String) : Option (Field × Value) := do
    let f ← o.fields.find? (·.id == id)
    if !f.shown vs then none
    -- (an open field that is empty has its first value)
    let v? := ((vs.find? (·.1 == id)).map (·.2)).filter (· != .text "")
    return (f, ← v? <|> if f.check == .optional then f.default? else none)
  let names (id : String) : Array String := match value? id with
    | some (_, Value.names ns) => ns
    | some (_, Value.text t) => #[t.trimAscii.toString]
    | _ => #[]
  let first (id : String) : String := (names id)[0]?.getD ""
  let textOf (id : String) : Except String String := do
    let some (f, v) := value? id | throw s!"{id}: a value is missing"
    let t := v.term f
    if t.isEmpty then throw s!"{f.label}: a value is missing"
    return t
  let mut args := #[]
  for a in o.args do
    if args.any fun (b : MakeArg) => b.param == a.param then continue
    let ways := o.args.filter (·.param == a.param)
    let way? := ways.find? fun w => holds vs w.when? && (!w.form.isEmpty || (value? w.field).isSome)
    let back : MakeArg := { param := a.param, text := "", named := a.named, dflt := true }
    let some w := way? | args := args.push back; continue
    let mut text := ""
    if w.form.isEmpty then
      let some (f, v) := value? w.field | continue
      text := v.term f
      if text.isEmpty then
        if f.check == .optional then args := args.push back; continue
        throw s!"{f.label}: a value is missing"
    else
      for p in w.form do
        match p with
        | .text t => text := text ++ t
        | .value field => text := text ++ asArgument (← textOf field)
        | .option param field dflt =>
          let t ← textOf field
          if t != dflt then text := text ++ s!" ({param} := {t})"
      if text.startsWith "←" then text := s!"({text})"
    args := args.push { param := a.param, text, named := w.named, dflt := w.dflt? == some text }
  let m : Make := { op := o.id, stem := o.stem, decl := o.decl, args, several := o.several }
  match o.shape with
  | .makes =>
    let sign := if !o.sign.isEmpty then o.sign else
      match value? "result" with | some (f, v) => v.term f | none => ""
    return { m with sign, on := if o.on.isEmpty then "" else first o.on
                    input := if sign.isEmpty then "" else first "input" }
  | .changes => return { m with input := first "input", method := true, bodies := names "bodies" }
  | .joins sign =>
    return { m with decl := "", sign, input := first "input", other := first "other" }

/-- The first piece of the text `t` and the rest: what stands before a blank or a closing bracket
outside of all brackets and quotes. -/
def firstPiece (t : List Char) : String × List Char := Id.run do
  let mut out := ""
  let mut rest := t.dropWhile Char.isWhitespace
  let mut depth := 0
  let mut quoted := false
  let mut escaped := false
  for c in rest do
    if quoted then
      quoted := escaped || c != '"'
      escaped := !escaped && c == '\\'
    else
      if depth == 0 && (c.isWhitespace || ")]}⟩,".contains c) then break
      if c == '"' then quoted := true
      else if "([{⟨".contains c then depth := depth + 1
      else if ")]}⟩".contains c then depth := depth - 1
    out := out.push c
    rest := rest.drop 1
  return (out, rest)

/-- `t` without the round brackets around it. -/
def bare (t : String) : String := Id.run do
  let mut t := t.trimAscii.toString
  for _ in [0:8] do
    let some inner := inBrackets? t | break
    t := inner
  return t

/-- The pieces of the text `t` that stand between blanks, or none when it has more. -/
private def piecesOf (t : String) : Option (List String) := Id.run do
  let mut rest := t.toList.dropWhile Char.isWhitespace
  let mut out := []
  for _ in [0:t.length + 1] do
    if rest.isEmpty then return some out.reverse
    let (a, more) := firstPiece rest
    if a.isEmpty then return none
    out := a :: out
    rest := more.dropWhile Char.isWhitespace
  return none

/-- The texts in the list `t` of texts, as `["3", "2-2"]`. -/
def textsOf? (t : String) : Option (Array String) := do
  let t := bare t
  guard (t.startsWith "[" && t.endsWith "]")
  let inner := ((t.drop 1).dropEnd 1).trimAscii.toString
  if inner.isEmpty then return #[]
  let words : List String ← (inner.splitOn ",").mapM fun (w : String) => do
    let w := w.trimAscii.toString
    let word := ((w.drop 1).dropEnd 1).toString
    guard (w.length > 2 && w.startsWith "\"" && w.endsWith "\"")
    guard (word.all fun c => c != '"' && c != '\\')
    return word
  return words.toArray

/-- The value of the field `f` that the term `t` of the document is, or none when only a field for
terms can hold it, as for a definition `X` that a form would take for the axis. `isNumber` tells the
texts that a field for a number takes. -/
def valueOf? (f : Field) (isNumber : String → Bool) (t : String) : Option Value :=
  let t := bare t
  match f.kind with
  | .number => if isNumber t then some (.text t) else none
  | .point | .vector => do
    let ["vec", x, y, z] ← piecesOf t | none
    let (x, y, z) := (bare x, bare y, bare z)
    if isNumber x && isNumber y && isNumber z then some (.triple x y z) else none
  | .choice os => (os.find? (·.text == t)).map (.chosen ·.id)
  | .check => if t == "true" || t == "false" then some (.flag (t == "true")) else none
  | .texts => do
    -- (a blank at the end of a text would not come back)
    let ts ← textsOf? t
    let words := ", ".intercalate ts.toList
    if wordsOf words == ts then some (.text words) else none
  | .body true => (textsOf? t).map .names
  | .body false => (textsOf? s!"[{t}]").map .names
  | .feature _ =>
    let name := bare (if t.startsWith "←" then (t.drop 1).toString else t)
    let plain (c : Char) : Bool := c.isAlphanum || "._'".contains c || c.val > 127
    if !name.isEmpty && name.all plain then some (.names #[name]) else none
  | k => if k.words.contains t then none else some (.text t)

/-- The texts of the fields in the text `t` of an argument with the parts `form`. -/
private def partsOf? (form : Array ArgPart) (t : String) : Option (Array (String × String)) := do
  let blank := Char.isWhitespace
  let mut rest := (bare t).toList
  let mut out : Array (String × String) := #[]
  for i in [0:form.size] do
    rest := rest.dropWhile blank
    match form[i]? with
    | some (.text t) =>
      for w in (t.splitOn " ").filter (!·.isEmpty) do
        rest := rest.dropWhile blank
        guard (w.toList.isPrefixOf rest)
        rest := rest.drop w.length
    | some (.value field) =>
      -- (a name in front of `.f` ends where that starts)
      let behind : String := match form[i + 1]? with
        | some (ArgPart.text u) => if u.startsWith "." then ((u.splitOn " ")[0]?).getD "" else ""
        | _ => ""
      let (a, more) := firstPiece rest
      let ends := behind.toList.isSuffixOf a.toList
      guard (ends && a.length > behind.length)
      let a := bare (a.dropEnd behind.length).toString
      rest := behind.toList ++ more
      match out.find? (·.1 == field) with
      | some (_, b) => guard (a == b)
      | none => out := out.push (field, a)
    | some (.option param field dflt) =>
      if rest.isEmpty then out := out.push (field, dflt) else
      let (a, more) := firstPiece rest
      let (n, value) := firstPiece (bare a).toList
      let value := value.dropWhile blank
      guard (n == param && value.take 2 == [':', '='])
      out := out.push (field, bare (String.ofList (value.drop 2)))
      rest := more
    | none => pure ()
  guard (rest.all blank)
  return out

/-- The values that the form of `o` has for a call with the arguments `texts`, each a parameter and
its text, and the fields that can hold their value only as the text of a term. Where the field of
the table would take that text for a word of its own, it is in brackets. `isNumber` tells the
texts that a field for a number takes. This is the way back from `Op.make`, but for the features and
the sketch that the call is applied to; the reason for a call without a form follows the name of the
feature in a sentence. -/
def read (o : Op) (texts : Array (String × String)) (isNumber : String → Bool) :
    Except String (Array (String × Value) × Array String) := do
  let field? (id : String) : Option Field := o.fields.find? (·.id == id)
  let textOf (param : String) : Option String :=
    ((texts.find? (·.1 == param)).map (·.2)).filter (!·.trimAscii.isEmpty)
  let mut values : Array (String × Value) := #[]
  let mut terms : Array String := #[]
  -- the fields that are written say which choice was made
  let mut wanted : Array (String × Array String) := o.args.filterMap fun a =>
    if a.when?.isNone && (textOf a.param).isSome then (field? a.field).bind (·.when?) else none
  let mut done : Array String := #[]
  for a in o.args do
    if done.contains a.param then continue
    done := done.push a.param
    let some text := textOf a.param | continue
    let fits (w : OpArg) : Bool := w.when?.all fun (c, ids) =>
      wanted.all fun (d, js) => c != d || ids.any js.contains
    let ways := o.args.filter fun w => w.param == a.param && fits w
    -- the fields of each way with their values, none for one that takes a term
    let readings : Array (OpArg × Array (String × String × Option Value)) := ways.filterMap fun w =>
      let texts? := if w.form.isEmpty then some #[(w.field, bare text)] else partsOf? w.form text
      texts?.map fun ts => (w, ts.map fun (id, t) =>
        (id, t, (field? id).bind (valueOf? · isNumber t)))
    let full := readings.filter fun (_, vs) => vs.all (·.2.2.isSome)
    let made := fun (r : OpArg × Array (String × String × Option Value)) => !r.1.form.isEmpty
    let some (w, vs) := full.find? made <|> full[0]? <|> readings.find? made <|> readings[0]?
      | let what := (field? a.field).elim a.param (·.label)
        throw s!"has no form: {what.toLower} is code of its own"
    for (id, t, v?) in vs do
      match v? with
      | some v => values := values.push (id, v)
      | none =>
        let asWord := (field? id).any fun f => match f.kind with
          | .texts | .axis | .plane => true
          | _ => false
        values := values.push (id, .text (if asWord then s!"({t})" else t))
        terms := terms.push id
    if let some way := w.when? then wanted := wanted.push way
  -- the choices
  for f in o.fields do
    let .choice os := f.kind | continue
    if values.any (·.1 == f.id) then continue
    let mine := wanted.filter (·.1 == f.id)
    if mine.isEmpty then
      if let some v := f.default? then values := values.push (f.id, v)
    else
      let some c := os.find? fun c => mine.all (·.2.contains c.id)
        | throw s!"has no form: {f.label.toLower} cannot be told from its code"
      values := values.push (f.id, .chosen c.id)
  -- what is not written has its default
  for a in o.args do
    if !a.form.isEmpty || (textOf a.param).isSome then continue
    let some f := field? a.field | continue
    if !holds values a.when? || !f.shown values then continue
    if let some v := a.dflt?.bind (valueOf? f isNumber) then values := values.push (f.id, v)
    else if f.check != .optional then
      throw s!"has no form: its code gives no {f.label.toLower}"
  return (values, terms)

end Op

end Ideil.Core.Cad
