/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.FormOp
import Ideil.UI.RunCadTree

/-!
# Between the text of a feature and the form of its operation

`State.formEdit` turns the answer of a form into the change that the writer of the source is asked
for. OK writes that change and the preview shows it, so both ask for the same thing.

`FormEdit.read` goes the other way: it gives the operation of a feature that the document has, and
the values of its form. An argument that the field of the table cannot hold, such as a computed
corner, becomes a field with its text (`Ideil.Core.Cad.Op.withTerms`). A feature that is no single
operation of the table has no form; the sentence says why.

A form names features as the document writes them. Here they are looked up in the features that the
CAD worker found in the text of now, and the writer gets their whole names.

## Main definitions

* `Ideil.UI.FormEdit.read`: a feature as an operation and its values.
* `Ideil.UI.State.formEdit`: an answer as a change.

## References

* `docs/design/form.md`: the form.
-/

namespace Ideil.UI

open Ideil.Core
open Ideil.Core.Cad (Arg Call Feature Features FeatureEdit Op)

namespace FormEdit

/-- The hidden field of a new feature: the feature below which it is written, empty for the last
one. -/
def afterId : String := "after"

/-- The field of a new feature with its name. -/
def nameId : String := "name"

/-- `t` as one line: a line break and the blanks round it become one blank. -/
def oneLine (t : String) : String :=
  " ".intercalate (((t.splitOn "\n").map (·.trimAscii.toString)).filter (!·.isEmpty))

/-- The parts of `t` between the blanks that stand in no brackets: three of `f (a b) c`. -/
def pieces (t : String) : Array String := Id.run do
  let mut out := #[]
  let mut now := ""
  let mut depth := 0
  for c in t.toList do
    if c.isWhitespace && depth == 0 then
      if !now.isEmpty then out := out.push now
      now := ""
    else
      now := now.push c
      if "([{⟨".contains c then depth := depth + 1
      else if ")]}⟩".contains c then depth := depth - 1
  return if now.isEmpty then out else out.push now

/-- The three numbers of the point or vector `t`, written `vec x y z`. -/
def point? (t : String) : Option (String × String × String) :=
  match (pieces (RunCadTree.bare t)).map RunCadTree.bare with
  | #["vec", x, y, z] =>
    if [x, y, z].all fun t => (Form.numberProblem? t).isNone then some (x, y, z) else none
  | _ => none

/-- The value of the field `d` that the term `t` of the document is, and whether the field can hold
it only as the text of a term. -/
def valueOf (d : Cad.Field) (t : String) : Cad.Value × Bool :=
  let t := RunCadTree.bare (oneLine t)
  let term : Cad.Value × Bool := (.text t, true)
  match d.kind with
  | .number => if (Form.numberProblem? t).isNone then (.text t, false) else term
  | .point | .vector => match point? t with
    | some (x, y, z) => (.triple x y z, false)
    | none => term
  | .choice os => match os.find? (·.text == t) with
    | some o => (.chosen o.id, false)
    | none => term
  | .check => if t == "true" || t == "false" then (.flag (t == "true"), false) else term
  | _ => term

/-- The operation and the values of a form. -/
structure Reading where
  /-- The operation, with the fields that show a term. -/
  op : Op
  /-- The values. The features have the names that the document writes. -/
  values : Array (String × Cad.Value)

/-- The values of the arguments of the call `c` of `o`. -/
private def arguments (o : Op) (c : Call) :
    Except String (Array (String × Cad.Value) × Array String) := do
  let mut values := #[]
  let mut terms := #[]
  for a in o.args do
    let some d := o.fields.find? (·.id == a.field) | continue
    let text := ((c.args.find? (·.name == a.param)).map (·.text)).getD ""
    let text := if text.isEmpty then a.dflt?.getD "" else text
    if text.isEmpty then
      if d.check == .optional then continue
      throw s!"its code gives no {d.label.toLower}"
    if (Cad.textRefusal? (oneLine text)).isSome then
      throw s!"the {d.label.toLower} has a comment in it, or is too long for a form"
    let (v, asTerm) := valueOf d text
    values := values.push (d.id, v)
    if asTerm then terms := terms.push d.id
  return (values, terms)

/-- The feature `f` of `fs` as an operation of the table with its values, or why it has no form. The
sentence follows the name of the feature. -/
def read (fs : Features) (f : Feature) : Except String Reading := do
  let nameOf (i : Nat) : String := (fs.features[i]?.map (·.name)).getD ""
  match f.kind with
  | .function => throw "is a function with parameters"
  | .sketch =>
    let some o := Cad.Ops.find? "sketch" | throw "is a sketch"
    let some c := f.calls.find? (·.callee == o.decl)
      | throw "is a sketch that the word sketch does not begin"
    let text := ((c.args.find? (·.name == "plane")).map (·.text)).getD ".xy"
    let text := oneLine (if text.isEmpty then ".xy" else text)
    if (Form.ofSketchPlane? text).isNone then throw "has a plane that is code of its own"
    -- (the plane whole, which `Form.ofSketchPlane?` takes apart)
    return { op := o, values := #[("plane", .text text)] }
  | .group => throw "holds several solids"
  | .loft => throw "is a loft"
  | .solid | .bodies => pure ()
  let some c := f.calls[0]? | throw "is not made by one operation"
  let some o := Cad.Ops.ofDecl? c.callee
    | throw (if c.operation == "call" then "calls a function of its own"
        else if c.operation == "same" then "is another feature under a new name"
        else s!"is made by {c.operation}, which has no form")
  let reading (o : Op) (c : Call) (more : Array (String × Cad.Value)) : Except String Reading := do
    match arguments o c with
    | .ok (vs, terms) => return { op := o.withTerms terms, values := vs ++ more }
    | .error why => throw s!"has no form: {why}"
  match o.shape with
  | .makes => reading o c #[("result", .chosen "new")]
  | .changes =>
    let some i := c.args.findSome? fun a =>
        if o.args.any (·.param == a.name) then none else a.feature?
      | throw "changes a solid that has no name of its own"
    reading o c #[("input", .names #[nameOf i])]
  | .joins sign =>
    let some i := (c.args[0]?).bind (·.feature?)
      | throw "does not start with an earlier feature"
    if let some j := (c.args[1]?).bind (·.feature?) then
      return { op := o, values := #[("input", .names #[nameOf i]), ("other", .names #[nameOf j])] }
    let no := "takes more than one operation"
    let some #[k] := (c.args[1]?).map (·.calls) | throw no
    let some c' := f.calls[k]? | throw no
    let some o' := Cad.Ops.ofDecl? c'.callee | throw no
    unless o'.shape matches .makes do throw no
    let some result := Cad.Ops.placing.findSome? fun d => match d.kind with
        | .choice os => os.find? (·.text == sign)
        | _ => none
      | throw no
    reading o' c' #[("result", .chosen result.id), ("input", .names #[nameOf i])]

/-- The feature of `fs` that a form calls `name`: by its name in the document, by its whole name, or
by the end of that. -/
def feature? (fs : Features) (name : String) : Except String Nat := do
  let one (p : Feature → Bool) : Option Nat :=
    match (fs.features.zipIdx.filter fun (f, _) => p f).map (·.2) with
    | #[i] => some i
    | _ => none
  let whole (f : Feature) : String := f.decl.toString
  match (one (whole · == name)).orElse fun _ => (one (·.name == name)).orElse fun _ =>
      one fun f => (whole f).endsWith s!".{name}" with
  | some i => return i
  | none =>
    if fs.features.any fun f => f.name == name || (whole f).endsWith s!".{name}" then
      throw s!"There are several features called {name}: change it in the text"
    throw s!"{name} is no feature of this file"

/-- The names that the document `fs` gives to anything. -/
def taken (fs : Features) : Array String :=
  fs.commands.filterMap (fun c =>
    if c.kind matches .feature | .statement | .definition then some c.name else none) ++
    fs.features.map (·.name)

/-- The first of `stem1`, `stem2`, … that is not among `taken`. -/
def freeName (taken : Array String) (stem : String) : String := Id.run do
  let mut k := 1
  for _ in [0:taken.size] do
    if taken.contains s!"{stem}{k}" then k := k + 1 else break
  return s!"{stem}{k}"

/-- The operation `o` with the fields as terms that have a text in `vs` where the table wants
another value. -/
private def termed (o : Op) (vs : Array (String × Cad.Value)) : Op :=
  o.withTerms <| o.fields.filterMap fun d =>
    match d.kind, (vs.find? (·.1 == d.id)).map (·.2) with
    | .point, some (.text _) | .vector, some (.text _) | .choice _, some (.text _)
    | .check, some (.text _) => some d.id
    | _, _ => none

/-- The change that the values `vs` of a form of the operation `o` ask for, in a document with the
features `fs`. `target?` is the feature that is changed, `none` for a new one. -/
def edit (fs : Features) (o : Op) (target? : Option String) (vs : Form.Values) :
    Except String FeatureEdit := do
  let named := (Form.opValues vs).filter fun (id, _) => id != afterId && id != nameId
  -- the plane of a sketch is a term of the sketch language
  let planes := vs.filterMap fun
    | (_, .picks ps) => ps[0]?.filter (·.kind == .plane)
    | _ => none
  let named ← if o.id != "sketch" then pure named else named.mapM fun (id, v) => do
    if id != "plane" then return (id, v)
    let some p := planes[0]? | return (id, v)
    return (id, Cad.Value.text (← Form.sketchPlane p))
  let make ← (termed o named).make named
  let resolve (n : String) : Except String (Option Nat) :=
    if n.isEmpty then pure none else some <$> feature? fs n
  let input? ← resolve make.input
  let other? ← resolve make.other
  let whole (i? : Option Nat) : String :=
    ((i?.bind (fs.features[·]?)).map (·.decl.toString)).getD ""
  let make := { make with input := whole input?, other := whole other? }
  match target? with
  | some t =>
    let i ← feature? fs t
    for j? in [input?, other?] do
      if j?.any (· ≥ i) then
        throw s!"{t} can only use features that stand above it"
    if o.id == "sketch" then
      if let some j := planes[0]?.bind fun p => (feature? fs p.decl).toOption then
        if j ≥ i then throw s!"{t} can only lie on a face of a part that stands above it"
    return .change (whole (some i)) make
  | none =>
    -- below the row where the form was opened, and below what the feature uses
    let after? ← resolve (vs.text afterId)
    let onto? := if o.id != "sketch" then none else
      planes[0]?.bind fun p => (feature? fs p.decl).toOption
    let at_ := [after?, input?, other?, onto?].filterMap id |>.foldl max 0
    let last := at_ + 1 ≥ fs.features.size || (vs.text afterId).isEmpty
    return .insert make (vs.text nameId).trimAscii.toString (if last then "" else whole (some at_))
      .all

end FormEdit

/-- The answer `a` of a form as the change of the document that OK writes and the preview shows, or
a sentence for the user. -/
def State.formEdit (s : State) (a : Form.Answer) : Except String FeatureEdit := do
  let some vs := a.values? | throw "The form was cancelled"
  let some o := Cad.Ops.find? a.op | throw s!"No writer takes the form of {a.op}"
  if (s.cadPane? a.src).isNone then throw RunCadFeatures.noViewText
  let some fs := s.cadFeaturesNow? a.src | throw RunCadFeatures.readingText
  FormEdit.edit fs o a.target? vs

end Ideil.UI
