/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.RunCadBodies
import Ideil.UI.RunCadPrint
import Ideil.UI.RunForm
import Ideil.UI.RunSketch

/-!
# Solids and features by commands

The commands that make and change the features of a part, for the ribbon, the menus, the keys at
the header of a row and the palette:

* **a new feature** (`Command.cadOperation`): the form of an operation of the table opens below the
  selected row, with values to begin with and a free name;
* **Edit**: the form of the feature of a row, with the values of its text. A double click on the row
  does the same. A feature that no form knows opens its code instead, and the message line says why;
* **Rename**, **Delete**, **Suppress**. A feature that others use is deleted only after a question,
  and those then take its input.

A command is about the selected row, also while the picture has the focus; in the ordinary window it
is about the feature at the text cursor, or the one that made the selection of a CAD view. While the
text is being read, the command waits for it (`State.partWait?`).

Nothing here writes: a form asks for its change on OK, and every change goes through
`State.writeFeature`.

## Main definitions

* `Ideil.UI.RunFeatureOps.handle`: the commands.
* `Ideil.UI.State.openOperation`: the form of a new feature.
* `Ideil.UI.State.featureRowKey`, `Ideil.UI.State.featureRowMouse`: the keys and the double click.
* `Ideil.UI.State.partFollow`: what follows each event.

## References

* `docs/design/form.md`: the form.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term
open Ideil.Core.Cad (Feature Features FeatureEdit Op)

namespace RunFeatureOps

/-- True when the preview of a form is made (`State.trialFollow`): OK then waits for it. -/
def previews : Bool := true

/-- The question for a new name. -/
def newNamePrompt : String := "New name of the feature (Enter renames it everywhere, Esc cancels)"

export RunCadTree (restsOn shownBy)

/-- The sketch that a new form begins with: the feature `sel?` when it is one, else the last sketch
that nothing uses yet, else the last, all of the first `stop` features. True when nothing uses
it. -/
def firstSketch? (fs : Features) (sel? : Option Nat) (stop : Nat := fs.features.size) :
    Option (Nat × Bool) :=
  let isSketch (i : Nat) : Bool := (fs.features[i]?).any (·.kind == .sketch)
  let free (i : Nat) : Bool := !fs.features.any (·.uses.contains i)
  let all := (Array.range stop).filter isSketch
  match sel?.filter isSketch with
  | some i => some (i, true)
  | none => match all.findRev? free with
    | some i => some (i, true)
    | none => all.back?.map ((·, false))

/-- Those of the features that the feature `i` rests on, itself included, that call one of the
functions `calls`, in their order. -/
def restsCalling (fs : Features) (i : Nat) (calls : Array String) : Array String :=
  ((restsOn fs i).qsort (· < ·)).filterMap fun j => do
    let f ← fs.features[j]?
    if calls.contains f.operation then some f.name else none

/-- The splits among the features that the feature `i` rests on, itself included, in their order. -/
def splitsOf (fs : Features) (i : Nat) : Array String := restsCalling fs i #["split", "splitEach"]

/-- The holes among the features that the feature `i` rests on, itself included, in their order. -/
def holesOf (fs : Features) (i : Nat) : Array String :=
  restsCalling fs i #["drilledBy", "drilledOn", "drilled"]

/-- What the field `id` of a form offers of the features that the feature `i` rests on: the splits
that made faces, or the holes that can be repeated. None for another field. -/
def madeOffers? (fs : Features) (i? : Option Nat) (id : String) : Option (Array String) :=
  let of (f : Features → Nat → Array String) := some ((i?.map (f fs)).getD #[])
  match id with
  | "makers" => of splitsOf
  | "holes" => of holesOf
  | _ => none

/-- The values of the gear that the feature `i` is, with those of a form for a gear in mesh with it:
the same module, width, pressure angle and backlash, and 12 teeth. `none` for another feature, for
a gear away from the Z axis, and for one whose code has no form. -/
def gearBeside? (fs : Features) (o : Op) (i : Nat) : Option (Array (String × Cad.Value)) := do
  let f ← fs.features[i]?
  let c ← f.calls.find? (·.callee == o.decl)
  let (vs, _) ← (o.read (c.args.map fun a => (a.name, a.text))
    (fun t => (Form.numberProblem? t).isNone) c.callee).toOption
  let value? (id : String) : Option Cad.Value := (vs.find? (·.1 == id)).map (·.2)
  guard (value? "stands" == some (.chosen "axis"))
  let teeth ← value? "teeth"
  return #[("result", .chosen "body"), ("stands", .chosen "mesh"), ("beside", teeth),
      ("teeth", .text "12")] ++
    vs.filter fun (id, _) => ["module", "width", "pressure", "backlash"].contains id

/-- The values that a new form of `o` begins with, beside those of the table. A solid is joined to
the part shown, whatever row is selected. With two features the other one is `sel?`, the feature of
the selected row, when the part does not rest on it, else the last solid of which that is true. For
a feature that goes below the feature `after?`, the part is that of this feature, and nothing below
it is taken. A form with a sketch begins with that of `firstSketch?`;
without one a split begins with a plane, and a hole with a typed place. Faces are set back that the
splits of the part made, or in a part without a split those that are picked. A gear is a body of its
own, in mesh with that of the selected row, or else with the first gear of the part. -/
def firstValues (fs : Features) (o : Op) (sel? : Option Nat) (after? : Option Nat := none) :
    Array (String × Cad.Value) :=
  let above := Array.range (after?.elim fs.features.size (· + 1))
  let solid (i : Nat) : Bool := (fs.features[i]?).any (·.shows)
  let nameOf (i : Nat) : String := (fs.features[i]?.map (·.name)).getD ""
  let name (i : Nat) : Cad.Value := .names #[nameOf i]
  let sel? := sel?.filter above.contains
  let sketch? := firstSketch? fs sel? above.size
  let sel? := sel?.filter solid
  let last? := above.findRev? solid
  let shown? := if after?.isSome then last? else
    ((shownBy fs).findRev? solid).orElse fun _ => last?
  let asks := o.fields.any (·.kind == .sketch)
  let free (i : Nat) : Bool := !fs.features.any (·.uses.contains i)
  let bodies (i : Nat) : Bool := (fs.features[i]?).any (·.kind == .bodies)
  let sketched := match sketch? with
    | some (i, free) => if !asks then #[] else #[("sketch", Cad.Value.text (nameOf i))] ++
        if o.id == "hole" && !free then #[("at", .chosen "typed")] else #[]
    | none =>
      if o.id == "split" then #[("by", .chosen "plane")]
      else if o.id == "hole" then #[("at", .chosen "typed")]
      else if o.fields.any (·.id == "from") then #[("from", .chosen "typed")] else #[]
  -- a loft goes through the sketches that nothing uses yet
  let drawn := above.filter fun i =>
    (fs.features[i]?).any (·.kind == .sketch) && free i
  let sketched := if o.id == "loft" && drawn.size ≥ 2 then
    sketched ++ #[("sketches", .names (drawn.map nameOf))] else sketched
  /- copies: a solid that stands alone beside the part shown is the tool, and a part of several
  bodies has its bodies copied -/
  if o.id == "pattern" || o.id == "mirror" then
    let alone (i : Nat) : Bool := solid i && !bodies i && free i && some i != shown?
    let tool? := if o.id == "mirror" || !shown?.any (solid ·) then none else
      (sel?.filter alone).orElse fun _ =>
        if sel?.isSome && sel? != shown? then none else above.findRev? alone
    let input? := shown?
    -- the hole of the selected row, or the part shown when that is a hole and there is no tool
    let holes := (shown?.map (holesOf fs)).getD #[]
    let hole? := if o.id == "mirror" then none else
      ((sel?.map nameOf).filter holes.contains).orElse fun _ =>
        if tool?.isSome || sel?.isSome then none else (shown?.map nameOf).filter holes.contains
    let what := if input?.any bodies then #[("what", .chosen "bodies")] ++
        (if o.id == "mirror" then #[("keeps", .chosen "apart")] else #[])
      else if o.id == "mirror" then #[] else
        #[("what", .chosen (if tool?.isSome then "cut" else "part"))]
    let tool := match tool? with
      | some i => if input?.any bodies then #[] else #[("tool", name i), ("piece", name i)]
      | none => #[]
    let copied := match hole? with
      | some h => #[("what", .chosen "hole"), ("holes", .names #[h])]
      | none => what ++ tool
    copied ++ (input?.map fun i => ("input", name i)).toArray
  else if o.id == "setback" then
    let made := (shown?.map (splitsOf fs)).getD #[]
    (if made.isEmpty then #[("which", Cad.Value.chosen "picked")] else #[("makers", .names made)])
      ++ (shown?.map fun i => ("input", name i)).toArray
  else sketched ++ match o.shape with
  | .makes =>
    match shown? with
    | some i =>
      let gear? := if o.id != "gear" then none else
        ((sel?.toArray ++ (restsOn fs i).qsort (· < ·)).filter above.contains).findSome?
          (gearBeside? fs o)
      gear?.getD #[("result", .chosen (if o.id == "gear" then "body" else "join"))] ++
        #[("input", name i)]
    | none => #[("result", .chosen "new")]
  | .changes => match shown? with
    | some i => #[("input", name i)]
    | none => #[]
  | .joins _ => match shown? with
    | none => #[]
    | some i =>
      let own := restsOn fs i
      let other (j : Nat) : Bool := solid j && !own.contains j
      match (sel?.filter other).orElse fun _ =>
          above.findRev? other with
      | some j => #[("input", name i), ("other", name j)]
      | none => #[("input", name i)]

/-- The values `vs` of the operation `o` as those of its form. -/
def formValues (o : Op) (vs : Array (String × Cad.Value)) : Form.Values :=
  let sketch := (vs.findSome? fun
    | ("sketch", .text t) => some (Cad.bare t)
    | _ => none).getD ""
  vs.filterMap fun (id, v) =>
    match o.fields.find? (·.id == id), v with
    | some d, .names ns => match d.kind with
      | .body _ => some (id, .picks (ns.map (Form.named .body)))
      | .sketches => some (id, .picks (ns.map (Form.named .sketch)))
      | _ => some (id, Form.ofOpValue v)
    | some d, .text t => match d.kind with
      | .sketch | .axis | .direction | .frame | .copies | .line | .face | .plane | .edges
      | .faces => (Form.pickedOfText? d sketch t).map ((id, ·))
      | _ => some (id, Form.ofOpValue v)
    | _, _ => some (id, Form.ofOpValue v)

/-- The most bodies that a form offers by their names; more are picked in the picture, but for the
one in the middle of a part that is cut from all sides, which no click reaches. -/
def maxOffers : Nat := 6

/-- The bodies called `bodies` as a field offers them: all when they are few, else the one that no
click reaches. -/
def bodyOffers (bodies : Array String) : Array Form.Picked :=
  (if bodies.size > maxOffers then bodies.filter (·.endsWith ".core") else bodies).map
    (Form.named .body)

/-- `spec` for a document with the features `fs`: the sketches of the file are offered below a field
for one, and a field for bodies is there only while the feature that changes has several. `bodies`
are offered when they are few; `State.formOffers` keeps them to those of the feature chosen. -/
def fitted (fs : Features) (bodies : Array String) (o : Op) (spec : Form.Spec) : Form.Spec :=
  let kindOf (id : String) := (o.fields.find? (·.id == id)).map (·.kind)
  let sketches := (fs.features.filter (·.kind == .sketch)).map fun f => Form.named .sketch f.name
  let offered := bodyOffers bodies
  let several (vs : Form.Values) : Bool := (vs.picks "input").any fun p =>
    (FormEdit.feature? fs p.label).toOption.any fun i =>
      (fs.features[i]?).any (·.kind == .bodies)
  { spec with fields := spec.fields.map fun d => match kindOf d.id, d.kind with
      | some .sketch, .pick what least most _ | some .sketches, .pick what least most _ =>
        { d with kind := .pick what least most sketches }
      | some (.body _), .pick what least most _ =>
        { d with kind := .pick what least most offered
                 shown := fun vs => d.shown vs && several vs }
      -- (what copies a part of several bodies has to be about its bodies)
      | some (.choice _), .choice _ => if d.id != "what" then d else
        { d with check := fun vs => (d.check vs).orElse fun _ =>
            if (vs.picks "input").isEmpty || several vs == (vs.choice "what" == "bodies") then none
            else if several vs then
              some "This part has several bodies: choose Bodies of the part."
            else some "This part has one body: choose the whole part." }
      | _, _ => d }

/-- The form of a new feature by the operation `o` in a document with the features `fs`, the
feature `sel?` being that of the selected row and `bodies` those of the part shown: what it asks,
its first values, and the names in use. The feature goes to the end of the part, or below the
feature `after?`, which it then changes. -/
def newForm (fs : Features) (o : Op) (sel? : Option Nat) (bodies : Array String := #[])
    (after? : Option Nat := none) : Form.Spec × Form.Values × Array String :=
  let taken := FormEdit.taken fs
  let spec := fitted fs bodies o (Form.ofOp o previews)
  let after := (after?.bind (fs.features[·]?)).map (·.decl.toString)
  let spec := { spec with fields := spec.fields ++ #[
    { id := FormEdit.nameId, label := "Name", kind := .name
      init := .text (FormEdit.freeName taken o.stem) },
    { id := FormEdit.afterId, label := "", kind := .name, optional := true
      init := .text (after.getD ""), shown := fun _ => false }] }
  let values := formValues o (firstValues fs o sel? after?)
  (FormPick.beforeScene spec values, values, taken)

/-- The form of the feature `f` of `fs` with the values of its text, or why it has none. `bodies`
are those of the feature that it changes. -/
def editForm (fs : Features) (f : Feature) (bodies : Array String := #[]) :
    Except String (Form.Spec × Form.Values) := do
  let r ← FormEdit.read fs f
  let values := formValues r.op r.values
  -- (what no click stands for is shown as its text)
  let lost := r.values.filterMap fun (id, v) =>
    if v matches .text _ && !values.any (·.1 == id) then some id else none
  let op := r.op.withTerms lost
  return (FormPick.beforeScene (fitted fs bodies op (Form.ofOp op previews f.name)) values,
    -- (the plane of a sketch comes with the things picked that its term names)
    if r.op.id == "sketch" then
      ((r.values.findSome? fun | ("plane", .text t) => Form.ofSketchPlane? t | _ => none).getD #[])
    else formValues op r.values)

end RunFeatureOps

namespace State

open RunFeatureOps RunCadFeatures

/-! ### The feature that a command is about -/

/-- The document of the part in the focused tab. -/
private def partSrc? (s : State) : Option System.FilePath :=
  s.cur.kind.cadSrc?.orElse fun _ =>
    if s.cur.kind == .text && s.cur.lang == .lean then some s.cur.doc.path else none

/-- `s` with the text of the CAD layout as the focused column. The flag says that the columns have
changed places. -/
private def onPartText (s : State) : State × Bool :=
  if s.cadLayout.on && s.cur.kind.isCad && s.otherCur?.any (·.kind == .text) then (s.swapped, true)
  else (s, false)

/-- What `go` does with the features of the document in the focused tab, as they are in its text
now. While the text is being read, the command `c` waits for it. -/
private def withFeatures (s : State) (c : Command)
    (go : State → System.FilePath → Features → State × Array Cmd) : State × Array Cmd :=
  match s.partSrc? with
  | none => s.say "Open a part, or its CAD view, first"
  | some src =>
    match s.cadPane? src with
    | none => s.say noViewText
    | some p =>
      if let some why := p.restricted then s.say (RunCad.shownWords why) else
      match s.cadFeaturesNow? src with
      | some fs => go s src fs
      | none =>
        { s with partWait? := some (src, c) }.say
          s!"{(RingSets.face c).2}: the text of the part is being read"

/-- The feature of the row or the line with the text cursor, else the one that made the selection of
the picture. -/
private def featureAimed? (s : State) (fs : Features) : Option Nat :=
  let (t, _) := s.onPartText
  if t.cur.kind == .text then Cad.featureAt? fs t.buf.cur.line
  else t.cur.kind.cadSrc?.bind s.cadFeatureOfSelection?

/-- What `go` does with the feature that the command `c` is about. -/
private def onFeature (s : State) (c : Command)
    (go : State → System.FilePath → Features → Feature → State × Array Cmd) : State × Array Cmd :=
  s.withFeatures c fun s src fs =>
    match (s.featureAimed? fs).bind (fs.features[·]?) with
    | some f => go s src fs f
    | none => s.say (if s.cadLayout.on then "Select the row of a feature first"
        else if s.cur.kind.isCad then "Select a face first: its feature is the one meant"
        else "The text cursor stands in no feature of the part")

/-! ### Forms -/

/-- What `go` does, unless the open form has values that are not written: then a dialog asks whether
to keep that form or to drop its values, and the command `c` runs after they are dropped
(`dropForm`). -/
private def oneForm (s : State) (c : Command) (go : State → State × Array Cmd) :
    State × Array Cmd :=
  match s.form?.filter fun f => f.touched || f.writing?.isSome || f.waiting?.isSome with
  | none => go s
  | some f =>
    -- (OK was pressed: the change is on its way)
    if f.writing?.isSome || f.waiting?.isSome then s.say RunFeature.busyText else
    let d : Dialog :=
      { title := "Another form is open"
        body := #[s!"{f.spec.title}: its values are not written into the part.",
          "Keep the form and go on there, or drop its values?"]
        buttons := #[("Keep", .cancel), ("Drop the Values", .run .cadFormDrop)] }
    ({ s with formNext? := some c }.openDialog d, #[])

/-- The lines of the text of `src` before its first command, and the number of the last one of them
that begins with an import. -/
private def importLines (s : State) (src : System.FilePath) (fs : Features) :
    Array String × Option Nat :=
  match s.allDocs.find? (fun d => d.kind == .text && d.doc.path == src) with
  | none => (#[], none)
  | some d =>
    let stop := match fs.commands.find? (·.kind != .header) with
      | some c => c.span.start.line
      | none => d.buf.lines.size
    let ls := d.buf.lines.extract 0 stop
    let isImport (l : String) : Bool :=
      ["import ", "public import ", "meta import ", "public meta import "].any (l.startsWith ·)
    (ls, (Array.range ls.size).foldl (init := none) fun m i =>
      if isImport ls[i]! then some i else m)

/-- True when the document `src` imports the sketcher. -/
private def knowsSketches (s : State) (src : System.FilePath) (fs : Features) : Bool :=
  let (ls, last?) := s.importLines src fs
  last?.any fun n => (ls.extract 0 (n + 1)).any fun l => (Core.codeWords l).contains "SketchView"

/-- `s` with the import of the sketcher after the imports of the document `src`. The form of the
operation `id` opens when the new text is read. -/
private def importSketches (s : State) (src : System.FilePath) (fs : Features) (id : String) :
    State × Array Cmd :=
  match s.importLines src fs with
  | (_, none) => s.say "This file imports nothing: a sketch needs the line import SketchView"
  | (ls, some n) =>
    let at_ : Pos := ⟨n, ls[n]!.length⟩
    let g : Cad.Gesture := #[{ start := at_, stop := at_, newText := "\nimport SketchView" }]
    let (s, c) := s.writeSource src g
    let (s, c') := { s with partWait? := some (src, .cadOperation id) }.say
      "The part takes sketches now (import SketchView); its text is being read"
    (s, c ++ c')

/-- True when the picture that `p` has is of the feature `decl` as the text has it now: the feature
itself, or what a command with its name shows, as `#cad split1`. -/
private def showsFeature (p : Cad.Pane) (decl : Lean.Name) : Bool := Id.run do
  let (some shown, some sc, some fs) := (p.sceneOf?, p.shownScene?, p.parts.of? p.version)
    | return false
  if sc.version != p.version then return false
  if shown == decl then return true
  let .ok name := RunForm.writtenName p shown | return false
  let .ok i := FormEdit.feature? fs name | return false
  return (fs.features[i]?).any (·.decl == decl)

/-- The names of the bodies of the feature `decl?` of `src`, as leancad built it or as the view
shows it; none while they are not known. -/
private def bodyNames (s : State) (src : System.FilePath) (decl? : Option Lean.Name) :
    Array String := Id.run do
  let (some decl, some p) := (decl?, s.cadPane? src) | return #[]
  if let .built _ bodies _ := p.parts.stateOf p.version decl then
    if !bodies.isEmpty then return bodies
  if showsFeature p decl then return (s.cadBodyRows src).map (·.name)
  return #[]

/-- True when one of `features` stands in front of the last part of the name `t` of a face: it made
the face, or a copy of it. -/
def madeBy (features : Array String) (t : String) : Bool :=
  (t.splitOn ".").dropLast.any features.contains

/-- What the picture of the feature `decl?` says of a set-back of the faces that features made: how
many faces move, on how many bodies. Empty for another form, and while the picture shows another
shape. -/
private def facesTold (s : State) (f : Form) (decl? : Option Lean.Name) : String := Id.run do
  let makers := (f.values.picks "makers").map (·.label)
  if makers.isEmpty || !["made", "both"].contains (f.values.choice "which") then return ""
  let some p := s.cadPane? f.src | return ""
  let (some decl, some sc) := (decl?, p.shownScene?) | return ""
  if !showsFeature p decl then return ""
  let field := if f.values.choice "which" == "made" then "only" else "bodies"
  let only := (f.values.picks field).map (·.label)
  let mut bodies : Array String := #[]
  let mut n := 0
  for i in [0:sc.scene.faces.size] do
    let body := (((sc.scene.bodyOf? (.face i)).bind (sc.scene.bodies[·]?)).map (·.name)).getD ""
    if (only.isEmpty || only.contains body) &&
        (sc.scene.faces.getD i {}).tags.any (madeBy makers) then
      n := n + 1
      if !bodies.contains body then bodies := bodies.push body
  if n == 0 then return ""
  let faces := if n == 1 then "1 face" else s!"{n} faces"
  let on := if sc.scene.bodies.size < 2 then "" else
    if bodies.size == 1 then " on 1 body" else s!" on {bodies.size} bodies"
  return s!"{faces}{on} made by {" and ".intercalate makers.toList}."

/-- The first feature that `f` uses: the one that it changes. -/
private def inputDecl? (fs : Features) (f : Feature) : Option Lean.Name :=
  ((f.calls[0]?.bind (·.args[0]?)).bind (·.feature?)).bind fun i => (fs.features[i]?).map (·.decl)

/-- `s` with the view of `src` as a form of the part needs it: an open sketch is left, and a view
without a solid shows the base planes from a corner. -/
private def planesInView (s : State) (src : System.FilePath) : State :=
  let s := if (s.cadPane? src).any (·.picksSketch) then (s.sketchFinish src).1 else s
  s.modifyCad src fun p =>
    if p.sceneOf?.isSome || p.shownScene?.isSome then p else
    { p with camera := { p.camera.standard .iso with target := ⟨0, 0, 0⟩, half := 40 }
             fitted := false, manualFrame := false }

/-- The sketch that the view `p` shows, by its place among the features `fs`: a feature, or the one
that the `#sketch` command shown names. -/
private def sketchDrawn? (fs : Features) (p : Cad.Pane) : Option Nat := do
  if !p.picksSketch then none
  fs.features.findIdx? (some ·.decl == p.pick) <|> do
    let line ← (← p.solids.find? (some ·.decl == p.pick)).line?
    let c ← fs.commands.find? fun c =>
      c.kind == .shown && c.span.start.line ≤ line && line ≤ c.span.stop.line
    c.features[0]?

/-- Opens the form of a new feature by the operation of the table called `id`. -/
def openOperation (s : State) (id : String) : State × Array Cmd :=
  match Cad.Ops.find? id with
  | none => s.say s!"There is no operation {id}"
  | some o => s.withFeatures (.cadOperation id) fun s src fs =>
    s.oneForm (.cadOperation id) fun s =>
    let sketches := id == "split" || id == "sketch" ||
      o.fields.any (·.kind matches .sketch | .sketches)
    if sketches && !s.knowsSketches src fs then s.importSketches src fs id else
    -- (the sketch that is open is the one meant, and the picture shows the part again)
    let drawn? := (s.cadPane? src).bind (sketchDrawn? fs)
    let s := if id == "sketch" || (s.cadPane? src).any (·.picksSketch) then s.planesInView src
      else s
    let after? := s.partAfter?.bind fun d => fs.features.findIdx? (·.decl.toString == d)
    let s := { s with partAfter? := none }
    let (spec, values, taken) := newForm fs o (drawn?.orElse fun _ => s.featureAimed? fs)
      (after? := after?)
    -- (a hole on the one face that is selected)
    let onFace := id == "hole" && drawn?.isNone && (s.cadPane? src).any fun p =>
      p.sel.shown.size == 1 && p.sel.shown[0]? matches some (.face _)
    let values := if !onFace then values else
      (values.filter (·.1 != "at")).push ("at", .choice "typed")
    s.openForm spec src none values taken

/-- Opens the form of the operation `id` for a feature that goes below the one called `after`. -/
def insertOperation (s : State) (id after : String) : State × Array Cmd :=
  { s with partAfter? := some after }.openOperation id

/-- Asks for the operation of a new feature that goes below the one that the command is about. -/
def insertAfter (s : State) : State × Array Cmd :=
  s.onFeature .cadInsertAfter fun s _ _ f =>
    let items : Array PickItem := Cad.Ops.table.map fun o =>
      { label := o.title, action := .cadInsert o.id f.decl.toString }
    let q := ({ mode := .symbols, symbols := items, gui := s.isGui,
                titleOverride? := some s!"Insert after {f.name}" } : QuickPickState).refresh
    ({ s with overlay := some (.quickPick q), hover? := none, completion? := none }, #[.redraw])

/-- The code of the feature `f` opened in the text, with `why` in the message line. -/
private def openCode (s : State) (f : Feature) (why : String) : State × Array Cmd :=
  let (t, other) := s.onPartText
  let t := if !t.asRows then t else
    match t.cur.fold.rowIdx? f.span.stop.line with
    | some i => (t.openRow i).revealRow i
    | none => t
  (if other then t.swapped else t).say why

/-- Opens the sketch `f` of `src` to draw in it: the picture shows it square, and has the keys. -/
private def openSketch (s : State) (src : System.FilePath) (f : Feature) : State × Array Cmd :=
  let s := s.cadShowPart src (some f.decl)
  let s := if s.cadLayout.on && !s.cur.kind.isCad && s.otherCur?.any (·.kind == .cad src) then
    s.swapped else s
  (s.withMessage s!"{f.name}: draw in the picture; Finish Sketch goes back to the part", #[.redraw])

/-- Opens the form with the plane of the sketch shown, or of the sketch that the command is about.
-/
def sketchPlane (s : State) : State × Array Cmd :=
  s.withFeatures .cadSketchPlane fun s src fs =>
    let shown? := do
      let p ← s.cadPane? src
      if !p.picksSketch then none
      fs.features.find? fun (x : Feature) => some x.decl == p.pick
    let f? : Option Feature := shown?.orElse fun _ => (s.featureAimed? fs).bind (fs.features[·]?)
    match f?.filter (·.kind == .sketch) with
    | none => s.say "Open a sketch of the part first: its plane is the one to change"
    | some f =>
      s.oneForm .cadSketchPlane fun s =>
      match editForm fs f with
      | .ok (spec, values) =>
        s.openForm spec src (some f.decl.toString) values (FormEdit.taken fs)
      | .error why => s.openCode f s!"{f.name} {why}, so its code is open"

/-- Opens the form of the feature that the command is about, or its code when it has no form. A
sketch opens to draw in it. The form of that feature that is open already gets the keys. -/
def editFeature (s : State) : State × Array Cmd :=
  s.onFeature .cadFeatureEdit fun s src fs f =>
    let target := f.decl.toString
    if s.form?.any fun x => x.src == src && x.target? == some target then
      (s.modifyForm ({ · with focused := true }), #[.redraw]) else
    s.oneForm .cadFeatureEdit fun s =>
    if f.kind == .sketch && !f.broken then s.openSketch src f else
    match editForm fs f (s.bodyNames src (inputDecl? fs f)) with
    | .ok (spec, values) =>
      let s := if (s.cadPane? src).any (·.picksSketch) then s.planesInView src else s
      s.openForm spec src (some target) values (FormEdit.taken fs)
    | .error why => s.openCode f s!"{f.name} {why}, so its code is open"

/-- The open form goes without its values, and the command that asked for another form runs. -/
def dropForm (s : State) : State × Array Cmd :=
  let next? := s.formNext?
  let s := { s with formNext? := none }.modifyForm fun f => { f with base := f.values }
  match next? with
  | some (.cadOperation id) => s.openOperation id
  | some .cadFeatureEdit => s.editFeature
  | some .cadSketchPlane => s.sketchPlane
  | some .cadExportPrint => RunCadPrint.openExport false s
  | some .cadExportStep => RunCadPrint.openExport true s
  | _ => (s.closeForm, #[.redraw])

/-! ### Changes without a form -/

/-- Asks for the new name of the feature that the command is about, then for the change. -/
def renameFeature (s : State) : State × Array Cmd :=
  match s.pickAccepted? with
  | none => s.onFeature .cadFeatureRename fun s _ _ f =>
    ((s.openQuickPick (.input newNamePrompt fun _ => some .cadFeatureRename)
      (query := f.name)).withInputRow "[Rename]", #[])
  | some ans =>
    let s := { s with pickAccepted? := none }
    let new := ans.trimAscii.toString
    if new.isEmpty then s.say "Rename cancelled: empty name" else
    let (s, c) := s.onFeature .cadFeatureRename fun s src fs f =>
      if new == f.name then s.say s!"{f.name} is as it was" else
      let edit := FeatureEdit.rename f.decl.toString new
      match Form.nameProblem? (FormEdit.taken fs) new with
      | some why => (s.saidAtRow src edit why).say why
      | none => s.writeFeature src edit
    -- (the name is not asked for a second time when the text was changed meanwhile)
    if s.partWait?.isNone then (s, c) else { s with partWait? := none }.say readingText

/-- Switches the feature that the command is about off, or on again. -/
def suppressFeature (s : State) : State × Array Cmd :=
  s.onFeature .cadFeatureSuppress fun s src _ f =>
    s.writeFeature src (.suppress f.decl.toString !f.suppressed)

/-- Moves the feature that the command is about above the one before it, or with `down` below the
one after it. The writer refuses a place where something would stand above what it uses. -/
def moveFeature (s : State) (down : Bool) : State × Array Cmd :=
  s.onFeature (if down then .cadFeatureDown else .cadFeatureUp) fun s src fs f =>
    let i := (fs.features.findIdx? (·.decl == f.decl)).getD 0
    let to? := if down then fs.features[i + 1]? else if i == 0 then none else fs.features[i - 1]?
    match to? with
    | some to => s.writeFeature src (.move f.decl.toString to.decl.toString down)
    | none => s.say s!"{f.name} is the {if down then "last" else "first"} feature already"

/-- Deletes the feature that the command is about. When other features use it, a dialog lists them
and offers to give them its input, or the refusal says that it has no single one. With `reconnect`
the question is answered. -/
def deleteFeature (s : State) (reconnect : Bool) : State × Array Cmd :=
  s.onFeature (if reconnect then .cadFeatureReconnect else .cadFeatureDelete) fun s src fs f =>
    let edit := FeatureEdit.delete f.decl.toString reconnect
    let i? := fs.features.findIdx? (·.decl == f.decl)
    let users := (fs.features.filter fun x => i?.any x.uses.contains).map (·.name)
    if reconnect || users.isEmpty then s.writeFeature src edit else
    let named := ", ".intercalate users.toList
    match f.uses with
    | #[j] =>
      let input := (fs.features[j]?.map (·.name)).getD ""
      let d : Dialog :=
        { title := s!"Delete {f.name}?"
          body := #[s!"{f.name} is used by {named}.",
            s!"{if users.size == 1 then "It takes" else "They take"} {input} in its place."]
          buttons := #[("Delete and Reconnect", .run .cadFeatureReconnect), ("Cancel", .cancel)] }
      (s.openDialog d, #[])
    | _ =>
      let why := s!"{f.name} is used by {named}. Delete those first, or let them use another \
        feature."
      (s.saidAtRow src edit why).say why

/-- Shows the part up to the feature that the command is about, and the whole part when it is
shown up to there already. -/
def showUpToFeature (s : State) : State × Array Cmd :=
  s.onFeature .cadShowUpTo fun s src _ f =>
    if ((s.cadPane? src).bind (·.parts.upTo?)) == some f.decl then
      ((s.cadWholeShown src).withMessage "The whole part", #[.redraw]) else
    match noShape? f with
    | some why => s.say why
    | none => ((s.cadShowPart src (some f.decl)).withMessage s!"The part up to {f.name}",
        #[.redraw])

/-! ### Rows -/

/-- A key of the commands on features (`KeyMap.lookupRow`) while the keyboard is with the header of
a row, closed or open. A row that is no feature says so. `none` in a file that is not shown as a
part. -/
def featureRowKey (run : Command → State → State × Array Cmd) (s : State) (k : Key) (m : Mods) :
    Option (State × Array Cmd) := do
  let c ← KeyMap.lookupRow (.key k m) (KeyMap.macGui s.isGui)
  if !s.atHeader || s.focus != .editor then none
  let r ← s.cur.fold.rows[← s.selectedRow?]?
  let p ← s.cadPane? s.cur.doc.path
  if p.parts.list?.any fun fs => !fs.features.any (·.name == r.key) then
    let name := if r.key.isEmpty then "This row" else r.key
    return s.say s!"{name} is no feature of the part: Enter goes into its code"
  return run c s

/-- The same keys in the picture of the CAD layout: with a face or an edge selected they are for the
feature of the selected row. Without one they change nothing. `none` for the tools of a sketch or a
loft, and for another key. -/
def featureFaceKey (run : Command → State → State × Array Cmd) (s : State) (k : Key) (m : Mods) :
    Option (State × Array Cmd) := do
  if !s.cadLayout.on || !s.cadTakesInput || s.focus != .editor || s.cur.cad.picksSketch then none
  let c ← KeyMap.lookupRow (.key k m) (KeyMap.macGui s.isGui)
  if s.cur.cad.sel.shown.isEmpty then
    return s.say "Select a face or the row of a feature first"
  return run c s

/-- A left press on the header of the row of a feature. While a form wants a feature, the one of the
row is picked. Else the first press opens or closes the row, and holds it for a drag
(`State.rowDrag?`). A second press in the time of a double click puts the row back as it was before
the first one (`State.clickRow`), and the form of the feature opens. Any other press is for
`State.foldMouse`. -/
def featureRowMouse (run : Command → State → State × Array Cmd) (s : State) (m : Mouse) :
    Option (State × Array Cmd) := do
  let (i, clicks) ← s.headerPress? m
  let row ← s.cur.fold.rows[i]?
  let src := s.cur.doc.path
  let pane ← s.cadPane? src
  let edit (_ : Unit) : State × Array Cmd :=
    let s := { s.clickRow i clicks (m.col, m.row) with focus := .editor, drag := none }
    let isOpen := (s.cur.fold.rows[i]?).any (·.isOpen)
    run .cadFeatureEdit { (if isOpen then s else s.selectRow i) with rowDrag? := none }
  let some f := pane.parts.list?.bind (·.features.find? (·.name == row.key))
    -- (a feature so new that the text with it is still being read: its form waits for that)
    | if clicks == 2 && row.found.kind == .decl && (s.cadFeaturesNow? src).isNone &&
          (s.formWants? src).isNone then return edit () else none
  match s.formWants? src with
  | some what =>
    if !(what matches .feature | .body) && !(what == .sketch && f.kind == .sketch) then none
    if clicks > 1 then return (s, #[])
    return ((s.formPicked src (Form.named what f.name)).modifyForm ({ · with focused := true }),
      #[.redraw])
  | none =>
    match clicks with
    | 1 =>
      -- (held and moved, the row goes to another place: `State.rowDragMouse`)
      let held := { uid := s.cur.uid, key := row.key, start := m.pt.getD (m.col, m.row) }
      return ({ s.clickRow i 1 (m.col, m.row) with
          focus := .editor, drag := none, rowDrag? := some held }, #[])
    | 2 => return edit ()
    | _ => none

/-! ### What follows an event -/

/-- The view `p` after a new feature: the whole part is brought into the picture, unless the user
has moved the camera. A scene that is still to come is framed when it comes. -/
private def framed (p : Cad.Pane) : Cad.Pane :=
  if p.manualFrame then p else
  match p.scene with
  | some sc =>
    if sc.version == p.version then
      (p.fitScene sc.scene).refreshOverlay
    else { p with fitted := false }
  | none => { p with fitted := false }

/-- The picture on a feature that was just written: the whole part when the feature is in it, else
the feature, which is a part of its own then. Either way the whole of it is in the picture
(`framed`). -/
private def partShown (s : State) : State := Id.run do
  let some (src, decl) := s.partNew? | return s
  let some fs := s.cadFeaturesNow? src | return s
  let s := { s with partNew? := none }.modifyCad src framed
  let some i := fs.features.findIdx? (·.decl.toString == decl) | return s
  let some f := fs.features[i]? | return s
  let whole := ((s.cadPane? src).bind (·.parts.upTo?)).isNone
  if (shownBy fs).any fun j => (restsOn fs j).contains i then
    return if whole then s else s.cadShowPart src none
  if (noShape? f).isSome then return s
  let s := s.cadShowPart src (some f.decl)
  -- a new sketch is drawn in at once
  if f.kind != .sketch then
    -- (the camera fits the scene before, which can be another part)
    return s.modifyCad src fun p =>
      if p.scene.isNone && !p.manualFrame then { p with fitted := false } else p
  return (s.sketchTool src .run).1

/-- The features that hold the solid shown in the view `p`, and the place of the one that gives it:
that of the `#cad` command of the solid, else the last one that a command shows. -/
private def shownFeature? (p : Cad.Pane) (fs : Features) (pick : Lean.Name) : Option Nat :=
  let line? := (p.solids.find? (·.decl == pick)).bind (·.line?)
  let own? := line?.bind fun l => fs.commands.find? fun c =>
    c.kind == .shown && c.span.start.line ≤ l && l ≤ c.span.stop.line
  (own?.bind (·.features.back?)).orElse fun _ => (shownBy fs).back?

/-- While leancad refuses a step of the part, the picture of the CAD layout shows the part up to the
last step before it that is built, and says so (`Cad.Parts.stopped?`); it never goes empty for that.
The states of the steps are asked for first. The next text is tried as a whole again
(`State.cadListedMsg`). -/
def partStopped (s : State) : State := Id.run do
  let some d := Ribbon.text? s | return s
  let src := d.doc.path
  let some p := s.cadPane? src | return s
  let some pick := p.pick | return s
  if !p.inLayout || p.picksSketch || p.parts.upTo?.isSome then return s
  let refused := p.failed.any fun (a, _) => match a with
    | .scene v x _ => v == p.version && x == pick
    | _ => false
  if !refused || p.scene.any (fun o => o.decl == pick && o.version == p.version) then return s
  let some fs := s.cadFeaturesNow? src | return s
  let some last := shownFeature? p fs pick | return s
  let steps := ((restsOn fs last).qsort (· < ·)).filter fun i =>
    (fs.features[i]?).any (·.kind matches .solid | .loft | .bodies)
  let mut step? : Option Feature := none
  for i in steps.reverse do
    let some f := fs.features[i]? | continue
    match p.parts.stateOf p.version f.decl with
    | .built .. =>
      -- (a solid that is built and gives no scene has another trouble, which the view tells)
      let some step := step? | return s
      if (noShape? f).isSome then continue
      return s.modifyCad src fun p =>
        let scene := p.scene.map ({ · with decl := f.decl })
        let stopped := { step := step.name, last := f.name, solid := pick }
        let parts := { p.parts with
          upTo? := some f.decl, stopped? := some stopped
          stamp := p.parts.stamp + 1 }
        ({ p with parts, scene, pick := some f.decl, picture := none, links := none
                  sel := p.sel.cleared } : Cad.Pane).refreshOverlay
    | .notChecked | .outOfDate =>
      let first := (steps.filterMap (fs.features[·]?)).map (·.decl)
      if p.parts.first == first then return s
      return s.modifyCad src fun p => { p with parts := { p.parts with first } }
    | _ => step? := some f
  -- no step is built: the picture of the text before says nothing of this one
  if p.scene.isNone then return s
  return s.modifyCad src fun p =>
    ({ p.forget pick with scene := none, picture := none } : Cad.Pane).refreshOverlay

/-- `g`, which is the form `f` built anew after a change of the text, with the clicks that wait in
`f` and what `f` says of those that gave nothing and of an OK that was withdrawn. A click stays with
its field, which can have another place now; when the field is gone, the form says so. -/
private def keepClicks (g f : Form) : Form := Id.run do
  let mut held := #[]
  let mut missed := f.missed
  for c in f.held do
    let i? := f.spec.fields[c.field]?.bind fun d => g.spec.fields.findIdx? (·.id == d.id)
    match i? with
    | some i => held := held.push { c with field := i }
    | none => missed := "What you clicked is not taken: the text changed, and its field is gone."
  let note := if f.note.endsWith Form.okAgainText then f.note else g.note
  return { g with held, missed, note }

/-- The form `f` of a new feature after a change of the text to the features `fs`: when its name is
in use now (as after Apply), it gets a free one, and the features that it has not picked are those
of a new form. One that went below a feature goes below the one just written. -/
private def formRenewed (s : State) (f : Form) (fs : Features) (gen? : Option (Nat × Nat)) :
    Form := Id.run do
  let taken := FormEdit.taken fs
  let f := { f with srcGen := gen?, taken }
  let name := f.values.text FormEdit.nameId
  let some o := Cad.Ops.find? f.spec.op | return f
  if !taken.contains name then return f
  let after? := if (f.values.text FormEdit.afterId).isEmpty then none else
    fs.features.findIdx? (·.name == name)
  let (spec, first, _) := newForm fs o (s.featureAimed? fs) (after? := after?)
  let own := #[FormEdit.nameId, FormEdit.afterId]
  let values := f.values.map fun (id, v) =>
    let init := (spec.fields.find? (·.id == id)).map (·.init)
    if own.contains id then (id, init.getD v) else match v with
    | .picks #[] => (id, (first.get? id).getD v)
    | _ => (id, v)
  let g := Form.start (FormPick.beforeScene spec values) f.src values gen? none taken
  let g := keepClicks g f
  let g := { g with
    focused := f.focused, focus := f.focus, live := f.live, scroll := f.scroll
    gen := f.gen + 1, reveal := false, base := if f.touched then f.base else g.base }
  -- (an OK that waited was for the part before the change)
  return if f.waiting?.isSome then g.withdrawOk else g

/-- The open form after a change of its document that it did not make: it takes the new values of
the feature that it edits, and keeps those that the user has changed. When the feature is gone, or
has another operation now, the form closes. -/
private def formRefresh (s : State) : State × Array Cmd := Id.run do
  let some f := s.form? | return (s, #[])
  if f.writing?.isSome || f.srcGen.isNone || (Cad.Ops.find? f.spec.op).isNone then return (s, #[])
  let gen? := (s.allDocs.find? fun d => d.kind == .text && d.doc.path == f.src).map fun d =>
    (d.uid, d.editGen)
  if gen? == f.srcGen then return (s, #[])
  let some fs := s.cadFeaturesNow? f.src | return (s, #[])
  let some target := f.target?
    | return ({ s with form? := some (s.formRenewed f fs gen?) }, #[.redraw])
  let close (why : String) : State × Array Cmd := s.closeForm.say s!"The form was closed: {why}"
  let some x := fs.features.find? (·.decl.toString == target)
    | return close s!"{target} is no longer in the text"
  match editForm fs x (s.bodyNames f.src (inputDecl? fs x)) with
  | .error why => return close s!"{x.name} {why}"
  | .ok (spec, new) =>
    if spec.op != f.spec.op then return close s!"{x.name} has another operation now"
    let same (id : String) : Bool :=
      (f.values.get? id).map (Form.opValue ·) == (f.base.get? id).map (Form.opValue ·)
    let values := new.map fun (id, v) => if same id then (id, v) else
      (id, (f.values.get? id).getD v)
    let g := Form.start (FormPick.beforeScene spec values) f.src values gen? f.target? f.taken
    let g := keepClicks g f
    let fresh := Form.start spec f.src new gen? f.target? f.taken
    let g := { g with
      base := fresh.values, focused := f.focused, focus := f.focus, live := f.live
      scroll := f.scroll, gen := f.gen + 1, reveal := false }
    let g := if f.waiting?.isSome then g.withdrawOk else g
    return ({ s with form? := some g }, #[.redraw])

/-- `s` with the bodies, the splits and the holes offered in the open form that are those of the
feature chosen in it: of the part that a split parts, not of what the split makes of it. No bodies
are offered while they are not known. -/
private def formOffers (s : State) : State := Id.run do
  let some f := s.form? | return s
  let made? (d : Form.Field) : Option (Array String) := RunFeatureOps.madeOffers? {} none d.id
  let asks (d : Form.Field) : Bool := (made? d).isSome || d.kind matches .pick .body _ _ _
  if !f.spec.fields.any asks then return s
  let some fs := s.cadFeaturesNow? f.src | return s
  let some input := (f.values.picks "input")[0]? | return s
  let i? := (FormEdit.feature? fs input.label).toOption
  let decl? := i?.bind fun i => (fs.features[i]?).map (·.decl)
  let bodies := RunFeatureOps.bodyOffers (s.bodyNames f.src decl?)
  let made? (d : Form.Field) : Option (Array Form.Picked) :=
    (RunFeatureOps.madeOffers? fs i? d.id).map (·.map (Form.named .feature))
  let fits (d : Form.Field) : Bool := match d.kind with
    | .pick .body _ _ now => now.map (·.label) == bodies.map (·.label)
    | .pick _ _ _ now => (made? d).all (·.map (·.label) == now.map (·.label))
    | _ => true
  let told := s.facesTold f decl?
  let says (d : Form.Field) : String := if d.id == "makers" then told else d.seen
  if f.spec.fields.all fun d => fits d && says d == d.seen then return s
  return s.modifyForm fun f => { f with spec := { f.spec with fields := f.spec.fields.map fun d =>
    let d := { d with seen := says d }
    match d.kind with
    | .pick .body least most _ => { d with kind := .pick .body least most bodies }
    | .pick what least most _ =>
      match made? d with
      | some os => { d with kind := .pick what least most os }
      | none => d
    | _ => d } }

/-- `s` after the event `e`, `old` being the state before it: a command that waited for the features
runs when they are there, and the picture and an open form follow a change of the text. -/
def partFollow (run : Command → State → State × Array Cmd) (s old : State) (e : Event) :
    State × Array Cmd := Id.run do
  let mut s := s
  let mut out := #[]
  if let some (src, c) := s.partWait? then
    let pressed := match e with
      | .key .. => true
      | .mouse m => m.kind == .press
      | _ => false
    if (pressed && old.partWait?.isSome) || s.partSrc? != some src then
      s := { s with partWait? := none, partAfter? := none }
    else if (s.cadFeaturesNow? src).isSome then
      let t := { s with partWait? := none, message := "" }
      let (t, cs) := match c, t.partAfter? with
        | .cadOperation id, some after => t.insertOperation id after
        | _, _ => run c t
      s := t
      out := cs
  let (t, cs) := s.partShown.partStopped.formRefresh
  return (t.formOffers, out ++ cs)

end State

namespace RunFeatureOps

/-- The commands of this module. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  -- (a feature goes to the end unless the command to insert one says where)
  | .cadOperation id => some ({ s with partAfter? := none }.openOperation id)
  | .cadFeatureEdit => some s.editFeature
  | .cadSketchPlane => some s.sketchPlane
  | .cadFeatureRename => some s.renameFeature
  | .cadFeatureSuppress => some s.suppressFeature
  | .cadInsertAfter => some s.insertAfter
  | .cadFeatureUp => some (s.moveFeature false)
  | .cadFeatureDown => some (s.moveFeature true)
  | .cadFeatureDelete => some (s.deleteFeature false)
  | .cadFeatureReconnect => some (s.deleteFeature true)
  | .cadShowUpTo => some s.showUpToFeature
  | .cadFormDrop => some s.dropForm
  | .cadExportPrint => some (s.oneForm c (RunCadPrint.openExport false))
  | .cadExportStep => some (s.oneForm c (RunCadPrint.openExport true))
  | _ => none

end RunFeatureOps

end Ideil.UI
