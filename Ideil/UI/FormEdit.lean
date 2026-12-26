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
operation of the table has no form; the sentence says why. Neither has one whose code holds more
than the form would write back: OK changes what was changed in the form and nothing else.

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

/-- The operation `o` with the fields as terms that have a text in `vs` where the table wants
another value. -/
private def termed (o : Op) (vs : Array (String × Cad.Value)) : Op :=
  o.withTerms <| o.fields.filterMap fun d =>
    match d.kind, (vs.find? (·.1 == d.id)).map (·.2) with
    | .point, some (.text _) | .vector, some (.text _) | .choice _, some (.text _)
    | .check, some (.text _) => some d.id
    | _, _ => none

/-- The operation and the values of a form. -/
structure Reading where
  /-- The operation, with the fields that show a term. -/
  op : Op
  /-- The values. The features have the names that the document writes. -/
  values : Array (String × Cad.Value)
  /-- The arguments of the call that they are read from, each a parameter and its text. -/
  texts : Array (String × String) := #[]

/-- The operation and the values of the call `c`, but for the features that it is about. -/
private def ofCall (o : Op) (c : Call) : Except String Reading := do
  for a in c.args do
    if !a.text.isEmpty && (Cad.textRefusal? (Cad.oneLine a.text)).isSome then
      throw s!"has no form: the argument {a.name} has a comment in it, or is too long for a form"
  let texts := c.args.map fun a => (a.name, Cad.oneLine a.text)
  let (values, terms) ← o.read texts (fun t => (Form.numberProblem? t).isNone) c.callee
  -- the sketch that the function is applied to
  let taken := o.args.map (·.param)
  let on := if o.on.isEmpty then #[] else
    ((c.args.find? fun a => a.kind == .sketch && !taken.contains a.name).map fun a =>
      (o.on, Cad.Value.text (Cad.bare (Cad.oneLine a.text)))).toArray
  return { op := o.withTerms terms, values := values ++ on, texts }

/-- The names of bodies in the arguments of `c`, a call of one of `Cad.Ops.onBodies` or
`Cad.Ops.intoBodies`; these arguments are among `params`. The code can give them in another way than
one by one; then there is no form. -/
private def bodiesIn (c : Call) (params : List String := ["only", "t", "l"]) :
    Except String (Array String) := do
  let some a := c.args.find? fun a => params.contains a.name && !a.text.isEmpty
    | return #[]
  let some names := (Cad.Op.textsOf? a.text).orElse fun _ =>
      Cad.Op.textsOf? s!"[{Cad.bare a.text}]"
    | throw "has no form: its bodies are given by code of its own"
  return names

/-- Refuses the reading `r` when the call has an argument that the form does not show and would take
away, or when the feature is only about some bodies and the form would not say so: OK without a
change has to leave the feature as it is. -/
private def refuseLoss (r : Reading) : Except String Unit := do
  let bodies := match r.values.find? (·.1 == "bodies") with
    | some (_, .names ns) => ns
    | _ => #[]
  let m ← match (termed r.op r.values).make r.values with
    | .ok m => pure m
    -- (a form whose values are not complete writes nothing)
    | .error why => if bodies.isEmpty then return else throw s!"has no form: {why}"
  if m.bodies != bodies then
    let named := ", ".intercalate bodies.toList
    throw s!"has no form: a form does not show that it is only about {named}"
  for (param, text) in r.texts do
    if text.isEmpty then continue
    let some a := m.args.find? (·.param == param) | continue
    if a.dflt && a.text.isEmpty &&
        !r.op.args.any fun w => w.param == param && w.dflt? == some (Cad.bare text) then
      throw s!"has no form: a form does not show its argument {param}"

/-- True when the function `a`, which makes the call `c`, is written `fun x => x.op args`, with
nothing round it, before it or behind it, no comment and no `(change := …)` either: the one shape
that a form writes. -/
private def isStep (a : Cad.Arg) (c : Call) : Bool := Id.run do
  let some span := a.span? | return false
  if a.named || c.span.stop != span.stop then return false
  -- (what stands before the call)
  let lines := (a.text.splitOn "\n").toArray
  let n := c.span.start.line - span.start.line
  let col := if n == 0 then c.span.start.col - span.start.col else c.span.start.col
  let last := lines.getD n ""
  let lead := " ".intercalate ((lines.extract 0 n).push (last.take col).toString).toList
  let #["fun", x, "=>"] := ((lead.split Char.isWhitespace).toArray.map (·.toString)).filter
      (!·.isEmpty)
    | return false
  return (last.drop col).toString.startsWith s!"{x}."

/-- `read` without the last look at what the form would take away. -/
private def reading (fs : Features) (f : Feature) : Except String Reading := do
  let nameOf (i : Nat) : String := (fs.features[i]?.map (·.name)).getD ""
  match f.kind with
  | .function => throw "is a function with parameters"
  | .sketch =>
    let some o := Cad.Ops.find? "sketch" | throw "is a sketch"
    let some c := f.calls.find? (·.callee == o.decl)
      | throw "is a sketch that the word sketch does not begin"
    let text := ((c.args.find? (·.name == "plane")).map (·.text)).getD ".xy"
    let text := Cad.oneLine (if text.isEmpty then ".xy" else text)
    if (Form.ofSketchPlane? text).isNone then throw "has a plane that is code of its own"
    -- (the plane whole, which `Form.ofSketchPlane?` takes apart)
    return { op := o, values := #[("plane", .text text)] }
  | .group => throw "holds several solids"
  | .solid | .bodies | .loft => pure ()
  let some c := f.calls[0]? | throw "is not made by one operation"
  let on := Cad.Ops.onBodies.contains c.callee
  if !on && f.calls.any (·.callee == "LeanKernel.suppressed") then
    throw "has no form: a step inside it is switched off"
  if let some a := f.calls.findSome? (·.args.find? (!·.fits)) then
    throw s!"has no form: it is not clear what {Cad.oneLine a.text} is for in its call"
  let no := "takes more than one operation"
  let inputOf (c : Call) : Except String (String × Cad.Value) := do
    let some i := (c.args[0]?).bind (·.feature?) | throw "does not start with an earlier feature"
    return ("input", .names #[nameOf i])
  /- The feature with the values `more`, whose new part is the argument `a`: another feature, or the
  call of an operation that makes a solid. -/
  let outer := c
  let made (a : Cad.Arg) (result : String) (more : Array (String × Cad.Value)) :
      Except String Reading := do
    if let some j := a.feature? then
      let some o := Cad.Ops.table.find? fun o => match o.shape with
          | .joins sign => Cad.Ops.placing.any fun d => match d.kind with
            | .choice os => os.any fun x => x.id == result && x.text == sign
            | _ => false
          | _ => false
        | throw no
      return { op := o, values := more.push ("other", .names #[nameOf j]) }
    let #[k] := a.calls | throw no
    let some c := f.calls[k]? | throw no
    let some o := Cad.Ops.ofDecl? c.callee | throw no
    unless o.shape matches .makes do throw no
    let r ← ofCall o c
    -- (through all of the feature that it changes, not of another one)
    if let some (_, .names ns) := r.values.find? (·.1 == "input") then
      for n in ns do
        if (feature? fs n).toOption != (outer.args[0]?).bind (·.feature?) then
          throw s!"has no form: it goes as far as {n}, which is not the feature that it changes"
    let own := r.values.filter (·.1 != "input")
    return { r with values := #[("result", .chosen result)] ++ more ++ own }
  if let some (_, result) := Cad.Ops.intoBodies.find? (·.1 == c.callee) then
    let some a := (c.args.extract 1 c.args.size).find? (·.kind == .solid) | throw no
    if c.args.any fun a => a.name == "name" && !a.text.isEmpty then
      throw "has no form: its new part has a name that is given by code"
    return ← made a result #[← inputOf c, ("bodies", .names (← bodiesIn c))]
  let bodies ← if on then bodiesIn c else pure #[]
  let c ← if !on then pure c else do
    if bodies.isEmpty then throw "has no form: it names no body"
    let other := "has no form: it is typed by hand in a form that this dialog would not keep"
    let some (a, k) := c.args.findSome? fun a => a.calls[0]?.map (a, ·) | throw other
    let some inner := f.calls[k]? | throw other
    unless isStep a inner do throw other
    pure inner
  let some o := Cad.Ops.ofDecl? c.callee
    | throw (if c.operation == "call" then "calls a function of its own"
        else if c.operation == "same" then "is another feature under a new name"
        else s!"is made by {c.operation}, which has no form")
  -- (some of the bodies, which the form names one by one)
  if !on then let _ ← bodiesIn c ["only"]
  match o.shape with
  | .makes =>
    let r ← ofCall o c
    return { r with values := #[("result", .chosen "new")] ++ r.values }
  | .changes =>
    let r ← ofCall o c
    return { r with values := #[← inputOf outer] ++ (if on then
      #[("bodies", .names bodies)] else #[]) ++ r.values }
  | .joins sign =>
    let some a := c.args[1]? | throw no
    let some result := Cad.Ops.placing.findSome? fun d => match d.kind with
        | .choice os => os.find? (·.text == sign)
        | _ => none
      | throw no
    made a result.id #[← inputOf c]

/-- The feature `f` of `fs` as an operation of the table with its values, or why it has no form. The
sentence follows the name of the feature. -/
def read (fs : Features) (f : Feature) : Except String Reading := do
  let r ← reading fs f
  refuseLoss r
  return r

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

/-- The change that the values `vs` of a form of the operation `o` ask for, in a document with the
features `fs`. `target?` is the feature that is changed, `none` for a new one. -/
def edit (fs : Features) (o : Op) (target? : Option String) (vs : Form.Values) :
    Except String FeatureEdit := do
  let named := (Form.opValues vs).filter fun (id, _) => id != afterId && id != nameId
  let pickOf (id : String) : Option Form.Picked := match vs.get? id with
    | some (.picks ps) => ps[0]?
    | _ => none
  -- a plane of the sketch language is a term of it
  let planeId := if o.id == "sketch" then "plane" else if o.id == "split" then "cut" else ""
  let plane? := pickOf planeId
  let named ← named.mapM fun (id, v) => do
    if id != planeId then return (id, v)
    let some p := plane? | return (id, v)
    return (id, Cad.Value.text (← Form.sketchPlane p))
  if let (some sketch, some axis) := (pickOf "sketch", pickOf "axis") then
    if !axis.decl.isEmpty && axis.decl != sketch.label then
      throw s!"The axis {axis.label} is a line of another sketch than {sketch.label}"
  let make ← (termed o named).make named
  let resolve (n : String) : Except String (Option Nat) :=
    if n.isEmpty then pure none else some <$> feature? fs n
  let input? ← resolve make.input
  let other? ← resolve make.other
  let on? ← resolve make.on
  -- a sketch in the arguments
  let sketch? ← match pickOf "sketch" with
    | some p => resolve p.label
    | none => pure none
  -- the features whose edges or faces a place in space is read from, those that an argument names,
  -- as the tool of a pattern, and the sketches of a loft
  let own := match target? with
    | some t => (feature? fs t).toOption
    | none => none
  let reads : Array (String × Nat) := make.args.flatMap fun a =>
    (Cad.partsRead a.text).filterMap fun n => ((feature? fs n).toOption).map ((n, ·))
  let drawn := match vs.get? "sketches" with
    | some (.picks ps) => ps.filterMap fun p =>
      ((feature? fs p.label).toOption).map ((p.label, ·))
    | _ => #[]
  let named := make.args.filterMap fun a => ((feature? fs a.text).toOption).map ((a.text, ·))
  let read := reads ++ named ++ drawn
  if let some (n, _) := read.find? fun (_, j) => own.any (j ≥ ·) then
    throw s!"{target?.getD ""} stands above {n}, so it cannot use it"
  let whole (i? : Option Nat) : String :=
    ((i?.bind (fs.features[·]?)).map (·.decl.toString)).getD ""
  let make := { make with input := whole input?, other := whole other?, on := whole on? }
  match target? with
  | some t =>
    let i ← feature? fs t
    for j? in [input?, other?, sketch?] do
      if j?.any (· ≥ i) then
        throw s!"{t} can only use features that stand above it"
    if let some j := plane?.bind fun p => (feature? fs p.decl).toOption then
      if j ≥ i then throw s!"{t} can only lie on a face of a part that stands above it"
    return .change (whole (some i)) make
  | none =>
    -- at the end, or below the feature named
    let after? ← resolve (vs.text afterId)
    let onto? := plane?.bind fun p => (feature? fs p.decl).toOption
    let at_ := [after?, input?, other?, sketch?, onto?].filterMap id |>.foldl max 0
    let at_ := read.foldl (init := at_) fun k (_, j) => max k j
    if let some a := after? then
      if at_ > a then
        throw s!"{(fs.features[at_]?.map (·.name)).getD ""} stands below {vs.text afterId}, so a \
          feature after {vs.text afterId} cannot use it"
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
