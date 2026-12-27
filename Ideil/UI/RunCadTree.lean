/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Core.CadOps
import Ideil.Core.CadPickTerm
import Ideil.Core.Text
import Ideil.UI.Form.Basic
import Ideil.UI.Ribbon
import Ideil.UI.RowHeaders
import Ideil.UI.RunCadFeatures

/-!
# The rows of the CAD layout and its picture

In the CAD layout the text is shown as rows (`State.setRowMode`), and the rows are the tree of the
part. `State.treeFollow` runs after each event. It keeps these in step:

* **the mode**: a Lean text is shown as rows, and as plain text while *Lean Text* is on;
* **the headers**: what the CAD worker says of each feature (`Ideil.Core.Cad.Features`,
  `Ideil.Core.Cad.Built`) is given to its row as a fact (`RowFact`);
* **the states asked for**: those of the features whose rows are on the screen;
* **the selection**: a row that the user selects selects the faces that its feature made, and a face
  selected in the picture selects the row of the feature that made it. That row stays closed when it
  is closed.

A state word says what the worker found and never that something is proved. The tick of a theorem is
the one of the gutter (`Ideil.UI.RowView.ticked`), and is not made here. Beside it stands the mark
of the solid that the theorem is linked to (`markOfPart`).

## Main definitions

* `Ideil.UI.RunCadTree.header`: what the row of a feature shows.
* `Ideil.UI.State.treeFollow`.

## References

* `docs/design/cad-features.md`: how the features are read and shown.
-/

namespace Ideil.UI

open Ideil.Core
open Ideil.Core.Cad (Arg Built Call Feature Features ShapeMark)
open Ideil.Core.Text (plural)

namespace RunCadTree

/-- `t` without the brackets round it: `(vec 1 2 3)`, but not `(a) (b)`. -/
def bare (t : String) : String :=
  let inside := ((t.drop 1).dropEnd 1).toString
  let (_, whole) := inside.foldl (init := ((0 : Int), true)) fun (depth, ok) c =>
    let depth := if c == '(' then depth + 1 else if c == ')' then depth - 1 else depth
    (depth, ok && depth ≥ 0)
  if t.startsWith "(" && t.endsWith ")" && whole then inside else t

/-- The numbers of the call `c` in words, by the labels of the operation `o`: `radius 1/4`. -/
def numbers (o : Cad.Op) (c : Call) : Array String :=
  c.args.filterMap fun a => do
    if a.kind != .number || a.text.isEmpty then none
    let x ← o.args.find? (·.param == a.name)
    let f ← o.fields.find? (·.id == x.field)
    return s!"{f.label.toLower} {bare a.text}"

/-- The three numbers of the argument `name` of `c`, when it is a point or a vector of numbers. -/
def triple? (c : Call) (name : String) : Option (Array Rat) := do
  let a ← c.args.find? (·.name == name)
  match (((bare a.text).split Char.isWhitespace).toList.map (·.toString)).filter (· != "") with
  | "vec" :: words =>
    if words.length == 3 then words.toArray.mapM fun w => Form.number? (bare w) else none
  | _ => none

/-- The numbers that tell a solid of the table at a glance, the most important ones first: the sides
of a block, the two radii of a cone, the module and the teeth of a gear, a height along a coordinate
axis, how far a sketch is drawn up, and where a sketch that splits points to. For another operation,
or when a number of a solid is computed, it is `none`. -/
def size? (o : Cad.Op) (c : Call) : Option String := do
  let text (name : String) : Option String := do
    let a ← c.args.find? (·.name == name)
    if a.text.isEmpty then none else some (bare a.text)
  let height : String := Id.run do
    let some p := triple? c "p" | return ""
    let some q := triple? c "q" | return ""
    match ((q.zip p).map fun (y, x) => y - x).filter (· != 0) with
    | #[h] => return s!", height {Form.writeNumber (if h < 0 then -h else h)}"
    | _ => return ""
  match o.id with
  | "block" =>
    let lo ← triple? c "lo"
    let hi ← triple? c "hi"
    return " " ++ " × ".intercalate ((hi.zip lo).map fun (h, l) => Form.writeNumber (h - l)).toList
  | "cylinder" => return s!", radius {← text "r"}{height}"
  | "cone" => return s!" {← text "r"} → {← text "s"}{height}"
  | "ball" => return s!", radius {← text "r"}"
  | "ring" => return s!", radius {← text "R"}, tube {← text "r"}"
  | "gear" => return s!", module {← text "module"}, {← text "teeth"} teeth"
  | "extrude" =>
    let texts := c.args.map fun a => (a.name, a.text)
    let (vs, _) ← (o.read texts (fun t => (Form.numberProblem? t).isNone) c.callee).toOption
    let value (id : String) : Option String := vs.findSome? fun
      | (i, .text t) | (i, .chosen t) => if i == id then some t else none
      | _ => none
    match ← value "extent" with
    | "one" => return s!", distance {← value "d"}"
    | "even" => return s!", distance {← value "d"}, half on each side"
    | "both" => return s!", distance {← value "d"} and {← value "back"} back"
    | "heights" => return s!", from {← value "lo"} to {← value "hi"}"
    | _ => return ", through all"
  | "split" =>
    let texts := c.args.map fun a => (a.name, a.text)
    let (vs, _) ← (o.read texts (fun t => (Form.numberProblem? t).isNone) c.callee).toOption
    let way (id : String) : Option String := do
      let (_, .chosen v) ← vs.find? (·.1 == id) | none
      let f ← o.fields.find? (·.id == id)
      let .choice os := f.kind | none
      let w ← os.find? (·.id == v)
      if v == "drawn" then none else
        some (if v == "six" then ", all six directions" else s!", to {w.title}")
    way "plane" <|> way "stand"
  | _ => none

/-- The names of bodies `ns` in words: the name of a single one, else how many there are. -/
def bodiesText : Array String → String
  | #[n] => n
  | ns => plural ns.size "body" "bodies"

/-- The picks in the text `t` in words: how many edges they are, or the edges of how many faces.
Edges that are named one by one are counted. Two faces can have an edge in common, so the edges of
several faces are not. It is empty for picks that are code of their own. -/
def edgesText (t : String) : String := Id.run do
  let some ps := Cad.pickTermsOf? (Cad.oneLine t) | return ""
  let mut edges := 0
  let mut faces : Array Nat := #[]
  for (_, p) in ps do
    match p with
    | .edge _ _ nth count _ => edges := edges + if nth > 0 then 1 else count
    | .around _ n => faces := faces.push n
    | .face .. => return ""
  match edges, faces with
  | 0, #[] => return ""
  | 0, #[n] => return plural n "edge"
  | 0, fs => return s!"edges of {fs.size} faces"
  | n, #[] => return plural n "edge"
  | n, fs => return s!"{plural n "edge"} and those of {plural fs.size "face"}"

/-- What the operation `o` of the table with the call `c` does to a part, in two pieces: the one
that matters most (`hole Ø3.4 through`), and more of it (`counterbore Ø6.2 × 12`, `at 0, 0`). The
bodies that it is for come between the two. `none` for an operation that has no words of its own
here, and for a call whose numbers cannot be told from its text. -/
def does? (o : Cad.Op) (c : Call) : Option (String × List String) := do
  let texts := c.args.map fun a => (a.name, Cad.oneLine a.text)
  let (vs, _) ← (o.read texts (fun t => (Form.numberProblem? t).isNone) c.callee).toOption
  let value (id : String) : Option String := vs.findSome? fun
    | (i, .text t) | (i, .chosen t) => if i == id && !t.isEmpty then some t else none
    | _ => none
  let named (id : String) : Array String := (vs.findSome? fun
    | (i, .names ns) => if i == id then some ns else none
    | _ => none).getD #[]
  let some_ (ts : List String) : List String := ts.filter (!·.isEmpty)
  let faces (id : String) : String :=
    match (value id).bind fun t => Cad.pickTermsOf? t with
    | some ps => if ps.isEmpty then "" else plural ps.size "face"
    | none => ""
  match o.id with
  | "hole" =>
    let goes := match value "goes", value "depth" with
      | some "blind", some h => s!", {h} deep"
      | _, _ => " through"
    let mouth := match value "head", value "wide" with
      | some "bore", some w => s!"counterbore Ø{w} × {(value "deep").getD "?"}"
      | some "sink", some w => s!"countersink Ø{w}"
      | _, _ => ""
    let where_ := match value "places", value "sketch" with
      | some ps, _ =>
        match Cad.membersOf ps with
        | #[p] => s!"at {", ".intercalate ((Cad.piecesOf p).getD [p])}"
        | l => s!"{l.size} places"
      | none, some plan => s!"at the points of {bare plan}"
      | none, none => ""
    return (s!"hole Ø{← value "d"}{goes}", some_ [mouth, where_])
  | "round" =>
    let sets := ["", "2", "3", "4"].filterMap fun k => (value ("r" ++ k)).map fun r =>
      (r, edgesText ((value ("edges" ++ k)).getD ""))
    match sets with
    | [] => none
    | [(r, edges)] => return (s!"round {r}", some_ [edges])
    | l => return (s!"round {" and ".intercalate (l.map (·.1))}", [])
  | "chamfer" =>
    let size := match value "how", value "e", value "a" with
      | some "two", some e, _ => s!" × {e}"
      | some "angle", _, some a => s!" at {a}°"
      | _, _, _ => ""
    return (s!"chamfer {← value "d"}{size}", some_ [edgesText ((value "edges").getD "")])
  | "shell" =>
    let open_ := faces "faces"
    return (s!"shell, wall {← value "t"}", if open_.isEmpty then [] else [s!"open at {open_}"])
  | "draft" => return (s!"draft {← value "a"}°", some_ [faces "faces"])
  | "setback" =>
    return (s!"set back {← value "t"}",
      some_ [faces "faces", if (named "only").isEmpty then "" else bodiesText (named "only")])
  | "keep" =>
    let ns := named "only"
    if ns.isEmpty then none else
    return (s!"{if value "mode" == some "delete" then "without" else "keep"} {bodiesText ns}", [])
  | _ => none

/-- The names of bodies in the arguments `params` of `c`; empty when it has none, or when they are
code of their own. -/
def bodiesOf (c : Call) (params : List String) : Array String :=
  match c.args.find? fun a => params.contains a.name && !a.text.isEmpty with
  | none => #[]
  | some a =>
    ((Cad.Op.textsOf? a.text).orElse fun _ => Cad.Op.textsOf? s!"[{Cad.bare a.text}]").getD #[]

/-- What the row of `f` is about when its call works on several bodies: the place of the call inside
it, or the name of the feature that goes into the part, the words before it (`cut: `), and the
bodies. A change of bodies that is code of its own has no call inside it. -/
def onBodies? (f : Feature) : Option ((Nat ⊕ String) × String × Array String) := do
  let c ← f.calls[0]?
  if Cad.Ops.onBodies.contains c.callee then
    let inner := match c.args.findSome? (·.calls[0]?) with
      | some i => .inl i
      | none => .inr "changed by code"
    return (inner, "", bodiesOf c ["s", "t", "l", "only"])
  let (_, result) ← Cad.Ops.intoBodies.find? (·.1 == c.callee)
  let a ← (c.args.extract 1 c.args.size).find? (·.kind == .solid)
  let bodies := bodiesOf c ["only"]
  match a.calls with
  | #[k] => return (.inl k, s!"{result}: ", bodies)
  | _ =>
    let t := bare (Cad.oneLine a.text)
    return (.inr (if t.startsWith "←" then (t.drop 1).trimAscii.toString else t), s!"{result}: ",
      bodies)

/-- The operation that the row of `f` is named for: that of the call that makes the feature. For two
solids with a sign between them of which one is a call of its own, it is the call, with the title of
the sign before it. -/
def operation? (f : Feature) : Option (Cad.Op × Call × String) := do
  let (i, before) := match onBodies? f with
    | some (.inl i, before, _) => (i, before)
    | _ => (0, "")
  let c ← f.calls[i]?
  let o ← Cad.Ops.ofDecl? c.callee
  if o.shape matches .joins _ then
    let parts := f.calls.filter fun x => x.parent? == some i && x.operation != "same"
    if h : parts.size = 1 then
      if let some o' := Cad.Ops.ofDecl? parts[0].callee then
        unless o'.shape matches .joins _ do return (o', parts[0], before ++ o.title.toLower ++ ": ")
  return (o, c, before)

/-- The icon and the words after the name in the row of `f`. `count` is how many bodies the feature
has, 0 when that is not known. -/
def looks (f : Feature) (count : Nat := 0) : String × String :=
  let bodies := match onBodies? f with
    | some (_, _, ns) => if ns.isEmpty then [] else [s!"on {bodiesText ns}"]
    | none => []
  match operation? f with
  | some (o, c, before) =>
    let what := match does? o c with
      | some (first, more) =>
        let all := if o.id == "setback" && bodies.isEmpty && more.isEmpty && count > 1 then
          [s!"{count} bodies"] else []
        ", ".intercalate (first :: bodies ++ more ++ all)
      | none =>
        let own := match size? o c with
          | some t => o.title.toLower ++ t
          | none => ", ".intercalate (o.title.toLower :: (numbers o c).toList)
        ", ".intercalate (own :: bodies)
    if f.kind == .function then ("symbol-method", s!"function: {before}{o.title.toLower}") else
    (o.icon, before ++ what)
  | none =>
    if let some (.inr name, before, _) := onBodies? f then
      ("feature-split", ", ".intercalate (s!"{before}{name}" :: bodies)) else
    match f.kind with
    | .sketch => ("symbol-ruler", "sketch")
    | .loft => ("loft-smooth", "loft")
    | .bodies => ("feature-split", "bodies")
    | .function => ("symbol-method", "function")
    | .group => ("symbol-array", "solids")
    | .solid =>
      let call := f.operation
      ("symbol-misc", if call.isEmpty || call == "call" || call == "same" then "code" else call)

/-- The features of `fs` that the feature `i` rests on, itself among them. -/
partial def restsOn (fs : Features) (i : Nat) (seen : Array Nat := #[]) : Array Nat :=
  if seen.contains i then seen else
  ((fs.features[i]?.map (·.uses)).getD #[]).foldl (init := seen.push i) fun seen j =>
    restsOn fs j seen

/-- The features that the `#cad` commands of `fs` show. -/
def shownBy (fs : Features) : Array Nat :=
  (fs.commands.filter (·.kind == .shown)).flatMap (·.features)

/-- The sign of `f` and the place of its input, when it is two solids with a sign between them of
which the first is an earlier feature. -/
def signed? (f : Feature) : Option (String × Nat) := do
  let c ← f.calls[0]?
  let .joins sign := (← Cad.Ops.ofDecl? c.callee).shape | none
  return (sign, ← (← c.args[0]?).feature?)

/-- What is said of a feature with the sign `sign` that leaves its input as it was. -/
def idleText? : String → Option String
  | "\\" => some "Removes nothing: the tool misses the part."
  | "∪" => some "Adds nothing: the part has it already."
  | "∩" => some "Takes nothing away: the part lies inside the tool."
  | _ => none

/-- What is said of a feature that leaves nothing. -/
def nothingText : String := "Nothing is left of the part."

/-- What is said of the feature `f` of `fs` in the state `b` when it is built and does nothing: it
gives its input again (`Cad.Effect.sameAs`), or nothing is left of it. -/
def idle? (fs : Features) (f : Feature) (b : Built) : Option String := do
  if f.suppressed then none
  let .built _ _ effect := b | none
  let (sign, i) ← signed? f
  match effect with
  | .untold | .overlap .. | .mixed .. => none
  | .nothing => some nothingText
  | .sameAs of => if of.contains (← fs.features[i]?).decl then idleText? sign else none

/-- Distinguish names from the punctuation and words between them. -/
private def bodyWord (s : String) : String :=
  if !s.isEmpty && s.all (fun (c : Char) => c.isAlphanum || "._-".contains c) then s
  else reprStr s

/-- What is said of the feature `i` of `fs` in the state `b` when some of its bodies overlap
(`Cad.Effect.overlap`), and whether it is a warning: it is one until a later feature is made from
this one, which can make room. -/
def overlaps? (fs : Features) (i : Nat) (b : Built) : Option (String × Bool) := do
  let .built _ names effect := b | none
  let (pairs, seems, missing) ← match effect with
    | .overlap pairs seems => some (pairs, seems, false)
    | .mixed _ pairs seems .. =>
      let known := pairs.filterMap fun (i, j) => do return (← names[i]?, ← names[j]?)
      some (known, seems, known.size < pairs.size)
    | _ => none
  let warns := !fs.features.any (·.uses.contains i)
  guard (missing || !pairs.isEmpty)
  let shown := pairs.extract 0 2
  let more := if !missing && pairs.size ≤ shown.size then "" else " and others"
  let told := "; ".intercalate (shown.map fun (a, b) => s!"{bodyWord a} and {bodyWord b}").toList
  let word := if seems then "seem to overlap" else "overlap"
  if pairs.isEmpty then return (s!"Some bodies {word}. The list of names is incomplete.", warns)
  return (s!"{told}{more} {word}.", warns)

/-- Quoted names from positions in a worker reply. If the list was clipped, say so. -/
private def indexedNames? (names : Array String) (indices : Array Nat) : Option String := do
  let omitted := indices.filterMap fun i => names[i]?
  guard !indices.isEmpty
  if omitted.isEmpty then return "some bodies beyond the list of names"
  let more := if omitted.size < indices.size then " and other bodies" else ""
  return ", ".intercalate (omitted.map (fun n => reprStr n)).toList ++ more

/-- Names omitted from the kernel's overlap check and from an implicit split. -/
def skipped? (b : Built) : Option String := do
  let .built _ names (.mixed indices ..) := b | none
  indexedNames? names indices

/-- A quick check can leave pairs undecided even for bodies that Split can cut. -/
private def unresolved? (b : Built) : Option String := do
  let .built _ names (.mixed _ _ _ indices limited) := b | none
  let bodies ← indexedNames? names indices
  if limited then return s!"Too many pairs to check overlap for {bodies}."
  return s!"Overlap undecided for {bodies}."

/-- What the pointer says of the word "approximate" in the row of a feature. -/
def approximateText : String :=
  "Approximate: leancad does not call this shape exact, since some of its numbers can be rounded. \
    That is no fault to repair. The row of the #cad command says more."

/-- The state word, its tone and the lines under the header for the state `b`, where `nameOf` gives
the name of a feature. With `awaited` the worker is still to say the state for the present text. -/
def stateOf (nameOf : Lean.Name → String) (b : Built) (awaited : Bool := false) :
    String × RowTone × Array String :=
  if awaited then ("checking…", .muted, #[]) else
  match b with
  | .notChecked => ("", .muted, #[])
  | .built .exact bodies _ => ("built", .plain, bodyNotes bodies)
  | .built .rounded bodies _ => ("built, rounded", .plain, bodyNotes bodies)
  | .built .approximate bodies _ => ("approximate", .plain, bodyNotes bodies)
  | .refused why operation origin? =>
    let at_ := match origin? with
      | some d => s!"{nameOf d} was refused first: "
      | none => if operation.isEmpty then "" else s!"{operation}: "
    ("refused", .bad, #[s!"{at_}{why}"])
  | .broken => ("error", .bad, #[])
  | .notEvaluated why => ("not evaluated", .warn, #[why])
  | .outOfDate => ("out of date", .warn, #[])
  | .sketched .fixed .. => ("fully defined", .plain, #[])
  | .sketched .free n _ =>
    (if n == 0 then "free" else s!"free: {n} {if n == 1 then "degree" else "degrees"}", .plain, #[])
  | .sketched .conflict _ why => ("conflict", .bad, if why.isEmpty then #[] else #[why])
where
  /-- The names of several bodies as one line. -/
  bodyNotes (bodies : Array String) : Array String :=
    if bodies.isEmpty then #[] else #[s!"bodies: {", ".intercalate (bodies.map bodyWord).toList}"]

/-- What the row of the feature `f` in the state `b` shows. `idle?` is what is said of a feature
that does nothing: its first words take the place of the state word. `overlaps?` is what is said of
bodies that overlap (`overlaps?`): as a warning it is also shown while the row is closed. With
`awaited` the worker is still to say the state for the present text. -/
def header (nameOf : Lean.Name → String) (f : Feature) (b : Built)
    (idle? : Option String := none) (awaited : Bool := false)
    (overlaps? : Option (String × Bool) := none) : RowHeader :=
  let count := match b with
    | .built _ bodies _ => bodies.size
    | _ => 0
  let (icon, detail) := looks f count
  let (state, tone, notes) := stateOf nameOf b awaited
  let notes := if awaited then notes else
    match skipped? b with
    | none => notes
    | some names =>
      let split := (operation? f).any fun (o, _, _) => o.id == "split"
      let skipped := if split then s!"Split leaves {names} unchanged. " else ""
      notes.push s!"{skipped}Overlap was not checked for {names}."
  let notes := if awaited then notes else
    match unresolved? b with
    | none => notes
    | some text => notes.push text
  let whyWord := if awaited then #[] else match b with
    | .built .approximate .. => #[approximateText]
    | .built .rounded .. =>
      #["The model contains rounded numbers. Read the #cad row for the volume and its limits."]
    | _ => #[]
  if let some why := idle? then
    let word := (((why.splitOn ":").headD why).dropEndWhile (· == '.')).toString
    { icon, detail, state := word.decapitalize, tone := .warn, notes, said := #[why]
      why := whyWord }
  else
  if f.suppressed && !(b matches .refused .. | .broken) then
    { icon, detail, state := "suppressed", tone := .muted, struck := true }
  else
    let h : RowHeader := { icon, detail, state, tone, notes, struck := f.suppressed
                           why := whyWord }
    match overlaps? with
    | some (told, warns) => if awaited then h else
      if warns then { h with tone := .warn, said := #[told] }
      else { h with notes := notes.push told }
    | none => h

/-- The word in the row of a theorem for the part `f` in the state `b` that it is linked to. The
theorem is about the recipe of the part, so the mark of the solid stands beside the theorem. -/
def markOfPart (f : Feature) (b : Built) : String × RowTone :=
  match b with
  | .built .exact .. => (s!"{f.name}: exact", .plain)
  | .built .rounded .. => (s!"{f.name}: rounded", .plain)
  | .built .approximate .. => (s!"{f.name}: approximate", .plain)
  | .notChecked | .outOfDate => ("", .muted)
  | _ => (s!"{f.name}: no solid", .warn)

/-- The header `h` of a feature whose state for this text did not come and is not asked for any
more, because of `why` (`Cad.Pane.unmeasured?`). It is grey, as nothing is wrong with the text. -/
def unmeasured (h : RowHeader) (why : String) : RowHeader :=
  if h.struck then h else
  let (state, line) :=
    if why == Cad.Pane.lateState then ("not measured in time",
      "The state of this step took too long to find.")
    else if Cad.Pane.isHalt why then ("not measured",
      "The drawing ended before the state of this step was asked for.")
    else ("not measured", s!"The state of this step did not come: {RunCad.shownWords why}.")
  { h with state, tone := .muted, notes := #[], why := #[line, "Refresh View asks for it again."] }

/-- The facts of the rows for the features `fs`, whose states `built` gives, of the text of
generation `gen`. A theorem linked to a feature is one step to the right and has the mark of the
feature beside it; of several features the last one leads, since it is made from the others. `said`
gives the lines that the row of a feature shows also while it is closed, `awaited` says of which
features the state for this text is still to come, and `unmeasured?` of which it does not come. -/
def facts (fs : Features) (built : Lean.Name → Built) (gen : Nat)
    (said : String → Array String := fun _ => #[]) (awaited : Lean.Name → Bool := fun _ => false)
    (unmeasured? : Lean.Name → Option String := fun _ => none) : Array RowFact := Id.run do
  let nameOf (d : Lean.Name) : String :=
    ((fs.features.find? (·.decl == d)).map (·.name)).getD d.toString
  let mut out := fs.features.mapIdx fun i f =>
    let b := built f.decl
    let h := header nameOf f b (idle? fs f b) (awaited f.decl) (overlaps? fs i b)
    let h := match unmeasured? f.decl with
      | some why => unmeasured h why
      | none => h
    { key := f.name, gen? := some gen, header := { h with said := said f.decl.toString ++ h.said } }
  let mut seen : Array String := #[]
  for f in fs.features.reverse do
    let (state, tone) := markOfPart f (built f.decl)
    for t in f.theorems do
      if t.line?.isNone || seen.contains t.name then continue
      seen := seen.push t.name
      out := out.push
        { key := t.name, header := { indent := 1, state, tone }, gen? := some gen }
  return out

end RunCadTree

namespace State

open RunCadTree

/-- `f` on the state whose focused group shows the text of the CAD layout. -/
def onTree (s : State) (f : State → State) : State :=
  if s.cur.kind == .text then f s
  else if s.otherCur?.any (·.kind == .text) then (f s.swapped).swapped else s

/-- The rows, with the only one of a text that has no command yet open, so that the user can write
the first command there. The caret stays at `p`. -/
private def openOnlyRow (p : Core.Pos) (s : State) : State :=
  if s.cur.fold.rows.size > 1 || !s.asRows then s else
  let s := s.enterRow 0
  s.setBuf (s.buf.setCursor p)

/-- The text shown as rows, or as plain text while *Lean Text* is on. When the layout opens, the
list stands at its first row, wherever the caret is. -/
private def treeMode (s : State) : State :=
  let rows := !s.cadLayout.leanText
  match Ribbon.text? s with
  | some d => Id.run do
    if d.lang != .lean || d.fold.rowsOn == rows then return s
    let opens := rows && d.fold.rows.isEmpty && s.cadLayout.kept?.any (·.carets.isEmpty)
    let s := s.onTree fun t =>
      let t := (t.setRowMode rows).openOnlyRow d.buf.cur
      if opens then t.setTopRow 0 0 else t
    let some k := s.cadLayout.kept? | return s
    let some now := Ribbon.text? s | return s
    if !rows || k.carets.any (·.1 == d.uid) then return s
    let kept := { k with carets := k.carets.push (d.uid, d.buf.cur, now.buf.cur) }
    return { s with cadLayout := { s.cadLayout with kept? := some kept } }
  | none => s

/-- The features of the text shown given to its rows, when something came since. While the view has
an older text, the rows keep what they show, and `RowView.headerOf` says that it is out of date. -/
private def treeFacts (s : State) : State := Id.run do
  let some d := Ribbon.text? s | return s
  if !d.fold.rowsOn then return s
  let some p := s.cadPane? d.doc.path | return s
  let some (uid, gen) := p.srcGen | return s
  if uid != d.uid then return s
  let now := some (uid, d.editGen, p.version, p.parts.stamp)
  if s.cadLayout.tree.facts? == now then return s
  let tree := { s.cadLayout.tree with facts? := now }
  let some fs := (p.parts.of? p.version).filter (fun _ => gen == d.editGen && !p.srcGone)
    | -- Invalidate the fact itself before remapping the open rows. The notes and wrapped
      -- details under a header also come from it. A restart need not edit the text.
      let old := d.fold.facts.map fun x =>
        if x.gen?.isNone then x else
        { x with header := if x.header.state.isEmpty then {} else
            { state := "out of date", tone := .warn } }
      let s := (s.setRowFacts d.doc.path old).fitResults
      return { s with cadLayout := { s.cadLayout with tree } }
  let inPart (d' : String) : Bool := (shownBy fs).any fun j => (restsOn fs j).any fun i =>
    (fs.features[i]?).any (·.decl.toString == d')
  let said (d' : String) : Array String :=
    (match s.cadLayout.tree.said? with
      | some (src, v, x, why) =>
        if src == d.doc.path && v == p.version && x == d' then #[why] else #[]
      | none => #[]) ++
    (if p.picksSketch || !p.parts.upTo?.any (·.toString == d') then #[] else
      match p.parts.stopped? with
      | some x => #[s!"The picture shows the part up to here: {x.step} is refused."]
      | none => if inPart d' then #["The picture shows the part up to here."] else
          #["The picture shows only this: it is a part of its own."])
  let s := s.setRowFacts d.doc.path
    (facts fs (p.parts.stateOf p.version) gen said p.awaitsState p.unmeasured?)
  return { s with cadLayout := { s.cadLayout with tree } }

/-- The feature of row `r`: the first whose definition starts in it. -/
private def featureOfRow? (fs : Features) (r : FoldRow) : Option Feature :=
  fs.features.find? fun f => r.holds f.span.start.line || r.holds f.span.stop.line

/-- Asks for the states of the features whose rows, or the rows of whose theorems, are on the
screen. Ask for the selected row first, even when scrolled out of view. -/
private def treeStates (s : State) : State := Id.run do
  let some d := Ribbon.text? s | return s
  if !d.fold.rowsOn then return s
  let some fs := s.cadFeaturesNow? d.doc.path | return s
  let t := if s.cur.kind == .text then s else s.swapped
  let mut rows : Array Nat := #[]
  for (line, _) in (t.viewRows t.editorRows).rows do
    if let some i := d.fold.rowIdx? line then
      if rows.back? != some i then rows := rows.push i
  if let some i := t.selectedRow? then rows := #[i] ++ rows.filter (· != i)
  let decls := rows.flatMap fun i => match d.fold.rows[i]? with
    | none => #[]
    | some r => match featureOfRow? fs r with
      | some f => #[f.decl]
      | none =>
        (fs.features.filter (·.theorems.any (·.line?.any r.holds))).map (·.decl)
  -- (an open form offers the bodies of the feature that it changes)
  let input? : Option Feature := do
    let f ← s.form?
    if f.src != d.doc.path || !f.spec.fields.any (·.kind matches .pick .body _ _ _) then none
    let p ← (f.values.picks "input")[0]?
    fs.features.find? fun x : Feature => x.name == p.label || x.decl.toString == p.label
  let decls := match input? with
    | some x => if decls.contains x.decl then decls else decls.push x.decl
    | none => decls
  return s.cadWantStates d.doc.path decls

/-- The row selected and the parts selected in the picture brought together: the one that the user
changed leads. What cannot be answered yet, because the worker still reads the text, waits. -/
private def treeSelection (s : State) : State := Id.run do
  let some d := Ribbon.text? s | return s
  let src := d.doc.path
  let some p := s.cadPane? src | return s
  if p.outOfDate then return s
  let onText := s.cur.kind == .text
  let t := if onText then s else s.swapped
  let some i := t.selectedRow? | return s
  let some r := d.fold.rows[i]? | return s
  let was := s.cadLayout.tree
  let sel := p.sel
  let keep (s : State) (x : CadLayout.Tree) : State :=
    { s with cadLayout := { s.cadLayout with tree := { x with facts? := was.facts? } } }
  let now : CadLayout.Tree :=
    { row := (d.uid, r.key), parts := sel.shown, scene := sel.scene, byRow := was.byRow, onText }
  -- a press in the picture: its row, which stays closed
  if sel.scene == was.scene && sel.shown != was.parts then
    if sel.shown.isEmpty then return keep s { now with byRow := false }
    let row? := do
      let fs ← s.cadFeaturesNow? src
      let f ← fs.features[← s.cadFeatureOfSelection? src]?
      d.fold.rowIdx? f.span.stop.line
    -- (a face whose source the links do not know yet)
    if row?.isNone && p.shownLinks?.isNone then return s
    let s := match row? with
      | some j => if j == i then s else s.onTree fun t => (t.selectRow j).scrollToCaretRow
      | none => s
    let key := (row?.bind (d.fold.rows[·]?)).getD r
    return keep s { now with row := (d.uid, key.key), byRow := false }
  -- a row that was selected, or a new solid under a row that selected its faces
  let again := was.byRow && sel.scene != was.scene
  let back := onText && !was.onText && sel.shown.isEmpty
  -- A face may already have selected this row. Pressing its header now selects the
  -- feature, even when the row number did not change.
  let pressed := !was.byRow && s.rowDrag?.any fun a => a.uid == d.uid && a.key == r.key
  if now.row != was.row || again || back || pressed then
    let some fs := s.cadFeaturesNow? src | return s
    if p.shownLinks?.isNone then return s
    let s := match featureOfRow? fs r with
      | none => s.cadClearSelection src
      | some f => match s.cadSelectFeature src f.decl with
        | .ok s => s
        | .error _ => s.cadClearSelection src
    let sel := ((s.cadPane? src).map (·.sel)).getD {}
    return keep s { now with parts := sel.shown, scene := sel.scene, byRow := true }
  return if now == { was with facts? := none } then s else keep s now

/-- Between the last event and drawing, the shell can replace the worker, refresh imports
or reload a tab from disk. Drop old selections and row facts before showing that frame. -/
def beforeCadFrame (s : State) : State :=
  if !s.cadViewOpen then s else
  let s := s.refreshCadViews
  if s.cadLayout.on then s.treeFacts else s

/-- The rows of the CAD layout in step with its picture, after an event (see the module
docstring). -/
def treeFollow (s : State) : State :=
  if !s.cadLayout.on then s else s.treeMode.treeFacts.treeStates.treeSelection

end State

end Ideil.UI
