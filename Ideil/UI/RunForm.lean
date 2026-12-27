/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.FormAnswer
import Ideil.UI.FormFix
import Ideil.UI.FormPick
import Ideil.UI.FormPlace
import Ideil.UI.RunCadSelect
import Ideil.UI.RunSketch

/-!
# The form of an operation: keys, pointer and picks

The form takes the keys while it has the focus, and the pointer over it. It is not modal: every
other event goes on. A click in the picture, or on a solid's name in the view's list, goes to the
pick field that takes clicks, and the keys stay with the form. A press in a text or in another pane
takes them away; a press in the form gives them back.

In the picture a click of the middle button, without a drag, is OK.

## Main definitions

* `Ideil.UI.State.openForm`, `Ideil.UI.State.closeForm`.
* `Ideil.UI.State.formKey`, `Ideil.UI.State.formMouse`.
* `Ideil.UI.State.formWants?`, `Ideil.UI.State.formPicked`: the picks of any pane.
* `Ideil.UI.State.formCamera`, `Ideil.UI.State.formSketch`, `Ideil.UI.State.formSelect`: the layers
  of a CAD view under an open form.
* `Ideil.UI.State.formPreview`: the word of the preview.
* `Ideil.UI.State.formFollow`: what follows each event, such as the end of a change of the
  document that OK asked for.

## References

* `docs/design/form.md`: the form.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace RunForm

/-- What the form says while its change of the document is being made. -/
def writingText : String := "Writing it into the part…"

/-- What the form of `op` says while it waits for what OK asked for. -/
def waitText (op : String) : String :=
  if op == CadPrint.formOp then CadPrint.workText
  else if op == CadPrint.stepOp then CadPrint.stepWorkText else writingText

/-- What the form says when its change of the document was given up. -/
def lostText : String := "Nothing was written. Press OK once more."

/-- True when `t` is a name as a user writes it: parts of letters, digits and `_` with dots between
them. -/
private def isWritten (t : String) : Bool :=
  (t.splitOn ".").all fun part => match part.toList with
    | [] => false
    | c :: rest => Lang.Lex.isIdFirst c && rest.all Lang.Lex.isIdRest

/-- The name by which the document of `p` can speak of the solid or sketch `decl`, or why it has
none. The definition that a `#cad` or `#sketch` command makes has a name of the command's own,
so the name is read from the command: `plate` in `#cad plate`. -/
def writtenName (p : Cad.Pane) (decl : Lean.Name) : Except String String := do
  let own := toString decl
  let line? := (p.solids.find? (·.decl == decl)).bind (·.line?)
  let text := (line?.bind ((p.text.splitOn "\n")[·]?)).getD ""
  let words := (text.splitOn " ").filter (!·.isEmpty)
  let name? := match words with
    | ["#cad", n] => some n
    | "#cad" :: n :: "--" :: _ => some n
    | "#cad" :: _ => none
    | "#sketch" :: n :: _ => some n
    | _ => some own
  match name? with
  | some n => if isWritten n then return n
  | none => pure ()
  let place := (line?.map fun l => s!"The one of line {l + 1}").getD "This one"
  throw s!"{place} has no name in the document. Give it one with def, and show that."

/-- The number of the copy that the feature called `feature` made, in the name `t` of a face or a
body: `2-1` in `holes.2-1.wall`. -/
def copyIn? (feature t : String) : Option String := do
  let parts := t.splitOn "."
  let (_, n) ← (parts.zip (parts.drop 1)).find? fun (a, n) => a == feature &&
    (n.splitOn "-").all fun k => !k.isEmpty && k.all Char.isDigit
  return n

end RunForm

namespace State

open RunForm RunCadSelect FormPick

/-! ### Opening, closing and answers -/

/-- `s` with the open form changed by `g`. -/
def modifyForm (s : State) (g : Form → Form) : State := { s with form? := s.form?.map g }

/-- The CAD view of `src` in either editor group. -/
private def formPane? (s : State) (src : System.FilePath) : Option Cad.Pane :=
  (s.allDocs.find? (·.kind == .cad src)).map (·.cad)

/-- The tab and the edit generation of the document `src`. -/
private def genOf (s : State) (src : System.FilePath) : Option (Nat × Nat) :=
  (s.allDocs.find? fun d => d.kind == .text && d.doc.path == src).map fun d => (d.uid, d.editGen)

/-- `s` without its form, preview or selection for the form. A successful write can close
the form after `trialFollow` has already run. Drop its trial here so the next form cannot
inherit a pending scene for the same document and generation. -/
def closeForm (s : State) : State :=
  let t := match s.form? with
    | none => s
    | some f => ({ s with form? := none }.cadUnselect f.src).modifyCad f.src
        ({ · with wantPicks := false })
  { t with trial? := none }

/-- `s` without the change that the form `f` waits for, when it is not made yet. -/
private def dropWriting (s : State) (f : Form) : State :=
  match f.writing? with
  | none => s
  | some (n, _) => s.modifyCad f.src fun p =>
    let p := if p.printing.any (·.of.serial == n) then { p with printing := none } else p
    if p.writing?.any (·.serial == n) then { p with writing? := none } else p

/-- `s` after an answer of its form that is done with: the form closes, or with `again` (Apply)
stays with its values and without the things picked. `renew`: the next change of the document is the
form's own. -/
private def formDone (s : State) (again : Bool) (renew : Bool := true) : State :=
  match s.form? with
  | none => s
  | some f =>
    if !again then s.closeForm else
    let values := f.values.map fun
      | (id, .picks _) => (id, Form.Value.picks #[])
      | x => x
    let g := Form.start f.spec f.src values f.srcGen f.target? f.taken
    { s with form? := some { g with renew, gen := f.gen + 1 } }

/-- The form `f` of `s` cancelled. A change that it asked for and that is not made yet is dropped.
-/
private def formCancel (s : State) (f : Form) : State × Array Cmd :=
  match (s.dropWriting f).formAnswered f.cancelled with
  | .ok (s, c, _) => (s, c)
  | .error _ => (s, #[])

/-- What `act` asks of the app, `f` being the form after it. A cancelled form closes. So does one
that nothing is written for; the form of an operation of the part stays until its change is made
(`State.formFollow`), and when that is refused, it says why. The form of an export whose bodies are
others by now stays for the user to look (`State.exportReview?`). After Apply the form stays with
its values, without the things picked. -/
def formAct (s : State) (f : Form) (act : Form.Act) : State × Array Cmd :=
  let s := { s with form? := some f }
  match act with
  | .none | .pass => (s, #[])
  | .copy t => ({ s with clipboard := t }, #[.setClipboard t])
  | .paste => (s, #[.requestPaste])
  | .answer a =>
    let f := { f with waiting? := none }
    if a.values?.isNone then s.closeForm.formCancel f else
    if f.writing?.isSome then
      let f := { f with note := waitText f.spec.op }
      ({ s with form? := some f }, #[]) else
    if let some f := s.exportReview? f then ({ s with form? := some f }, #[.redraw]) else
    match s.formAnswered a with
    | .error why => ({ s with form? := some { f with note := why } }, #[.redraw])
    | .ok (s, c, none) => (s.formDone a.again, c)
    | .ok (s, c, some n) =>
      let f := { f with writing? := some (n, a.again), note := waitText f.spec.op }
      ({ s with form? := some f }, c)

/-- Opens the form `spec` about the document `src`. An open form is cancelled first. `target?` is
the definition that is edited, `preset` the values that differ from the fields' own, and `taken` the
names that a name field refuses. The edges or faces selected by clicks in the view of `src` go into
the first field that takes them; those that the row of a feature lights up do not. -/
def openForm (s : State) (spec : Form.Spec) (src : System.FilePath)
    (target? : Option String := none) (preset : Form.Values := #[]) (taken : Array String := #[]) :
    State × Array Cmd :=
  if !s.isGui then s.say "The form of an operation is shown in the app's window only" else
  -- (the values of one form are never taken for those of the form before it)
  let gen := (s.form?.map (·.gen + 1)).getD 0
  let (s, c) := match s.form? with
    -- (without the room of the old form, so that the new one goes to its own row)
    | some f => s.closeForm.formBlock.formCancel f
    | none => (s, #[])
  let chosen : Form.Values := Id.run do
    let some p := s.formPane? src | return #[]
    let some sc := p.facts? | return #[]
    if p.outOfDate || p.sel.ofRow || p.sel.shown.isEmpty then return #[]
    let .ok decl := writtenName p (p.pick.getD .anonymous) | return #[]
    for d in spec.fields do
      let .pick what _ most _ := d.kind | continue
      if (preset.get? d.id).isSome then continue
      if !(what matches .edges | .faces | .plane | .place) then continue
      let ps := p.sel.shown.filterMap fun q => (pickedOf sc decl what q).toOption
      if !ps.isEmpty && most.all (ps.size ≤ ·) then return #[(d.id, .picks ps)]
    return #[]
  let f := { Form.start spec src (preset ++ chosen) (s.genOf src) target? taken with gen }
  -- the room of the form before it goes, so that this one gets the row that it is about
  let s := { s with form? := none }.formBlock
  let s := { s with form? := some f, focus := .editor }.formBlock
  let (s, c') := if s.formShown then (s, #[]) else
    s.say s!"{spec.title}: the form is beside the picture; show the CAD view of this file"
  -- The form owns the picks now, even if it closes before the new links arrive.
  (s.modifyCad src ({ · with seek? := none }), c ++ c' ++ #[.redraw])

/-- The word `p` of the preview of the values of the generation `gen` (`Form.gen`). -/
def formPreview (s : State) (gen : Nat) (p : Form.Preview) : State × Array Cmd :=
  match s.form? with
  | none => (s, #[])
  | some f =>
    -- (a refusal is said in the words of the form, with what answers it)
    let (p, fix?) := match p with
      | .refused why =>
        let fs := ((s.formPane? f.src).bind (·.parts.list?)).getD {}
        let (words, fix?) := FormFix.about fs f why
        (Form.Preview.refused words, fix?)
      | p => (p, none)
    let f := if gen != f.gen then f else { f with fix? := fix?.map (gen, ·) }
    let (f, act) := f.previewed gen p
    let (s, c) := s.formAct f act
    (s, c.push .redraw)

/-! ### Keys -/

/-- A key for the form. `none`: the form does not have the keys. A key that no field takes runs its
command unless that edits the text. -/
def formKey (run : Command → State → State × Array Cmd) (s : State) (k : Key) (m : Mods) :
    Option (State × Array Cmd) := do
  if !s.formHasKeys then none
  let f ← s.form?
  match f.key k m with
  | (_, .pass) =>
    return match KeyMap.lookup .panel (.key k m) (KeyMap.macGui s.isGui) with
      | some c => run c s
      | none => (s, #[])
  | (f, act) => return s.formAct f act

/-- The command `c` of the Edit menu for the form that has the keys. -/
def formCommand? (run : Command → State → State × Array Cmd) (s : State) (c : Command) :
    Option (State × Array Cmd) :=
  let key? : Option (Key × Mods) := match c with
    | .copy => some (.ctrl 'c', {})
    | .cut => some (.ctrl 'x', {})
    | .paste => some (.ctrl 'v', {})
    | .undo => some (.ctrl 'z', {})
    | .redo => some (.ctrl 'z', { shift := true })
    | .selectAll => some (.ctrl 'a', {})
    | _ => none
  key?.bind fun (k, m) => match s.formHasKeys, s.form? with
    | true, some f =>
      match f.key k m with
      | (_, .pass) => some (s, #[])  -- a place without a text: the text behind is not edited
      | _ => s.formKey run k m
    | _, _ => none

/-! ### Picks -/

/-- What a click gives to the form about `src`, `none` when the click is not for it. -/
def formWants? (s : State) (src : System.FilePath) : Option Form.PickKind := do
  let f ← s.form?
  if f.src != src || !s.formShown then none
  f.wants?

/-- `p` picked for the form about `src`: added to the field that takes clicks, or taken out of it
when it is there. -/
def formPicked (s : State) (src : System.FilePath) (p : Form.Picked) : State :=
  if s.form?.any (·.src == src) then s.modifyForm ({ · with missed := "" }.pick p) else s

/-- The sentence `t` in the form, such as why a click gave nothing. -/
def formNote (s : State) (t : String) : State :=
  s.modifyForm fun f => { f with note := t, missed := "" }

/-- The scene of the view `p` with its picks, for the form `f`. `none` while they are not there. -/
private def named? (f : Form) (p : Cad.Pane) : Option Named := do
  let decl := match f.values.picks "input" with
    | #[q] => q.label
    | _ => ((writtenName p (p.pick.getD .anonymous)).toOption).getD ""
  return { sc := ← p.facts?, picks := ← p.shownPicks?, decl
           bodies := (f.values.picks "bodies").map (·.label) }

/-- The places of the fields of `f` for edges that are shown. -/
private def edgeFields (f : Form) : Array Nat :=
  (Array.range f.spec.fields.size).filter fun i =>
    f.isShown i && (f.pickField? i).any (·.1 == .edges)

/-- The form `f` with the edges `ps` in the field `i`. An edge has one radius, so what is new in `i`
goes out of the other fields for edges. -/
private def withEdges (x : Named) (f : Form) (i : Nat) (ps : Array Form.Picked) : Form := Id.run do
  let new := (ps.filter fun p => !(f.picksAt i).any (·.same p)).flatMap x.covers
  let mut g := f
  for j in edgeFields f do
    if j == i then continue
    for q in new do
      let .edge e := q | continue
      let at_ := g.picksAt j
      if let some k := at_.findIdx? fun p => (x.covers p).contains q then
        g := g.setPicks j (without x at_ k e)
  return g.setPicks i ps

/-- The form `f` with the body of the part `q` in its field for bodies, or why the part cannot be
picked together with the others: an operation changes edges or faces of one body. -/
private def onBody (x : Named) (f : Form) (q : Cad.Part) : Except String Form := do
  let some i := f.spec.fields.findIdx? (·.id == "bodies") | return f
  if !f.isShown i then return f
  let some b := (x.sc.shape.bodyOf? q).bind (x.sc.shape.bodies[·]?) | return f
  if x.bodies.contains b.name then return f
  let empty := (Array.range f.spec.fields.size).all fun j =>
    !(f.pickField? j).any (fun k => k.1 == .edges || k.1 == .faces) || (f.picksAt j).isEmpty
  if x.bodies.isEmpty || empty then return f.setPicks i #[Form.named .body b.name]
  throw s!"This belongs to the body {b.name}, and what is picked belongs to \
    {" and ".intercalate x.bodies.toList}. Change one body at a time."

/-- What the parts `hits` under the pointer, the front one first, give to the field that takes
clicks. -/
private def taken (x : Named) (f : Form) (hits : Array Cad.Part) : Form := Id.run do
  let say (t : String) : Form := { f with note := t }
  let some i := f.live | return f
  let some what := f.wants? | return f
  let faceIn := hits.find? (· matches .face _)
  let some front := (if what == .edges || what == .heading then hits[0]? else faceIn <|> hits[0]?)
    | return say "Nothing is there. What was picked stays."
  match what, front with
  | .heading, q =>
    let h := match q with
      | .edge e => (x.picks.edges.getD e {}).heading
      | .face k => (x.picks.faces.getD k {}).heading
    if h.numbers.isEmpty then
      return say s!"This {if q matches .edge _ then "edge" else "face"} gives no direction in \
        whole numbers. Click a flat face or a straight edge."
    let id := (f.spec.fields[i]?.map (·.id)).getD ""
    let level : Form.Values := if h.level.isEmpty || id != "pull" then #[] else
      #[("level", .text h.level)]
    let g := f.withValues (#[(id, .vector h.numbers)] ++ level)
    let faces? := (Array.range g.spec.fields.size).find? fun j =>
      g.isShown j && (g.pickField? j).isSome && (g.picksAt j).isEmpty
    return { g with live := faces?.orElse fun _ => g.live }
  | _, q =>
    match onBody x f q with
    | .error why => return say why
    | .ok g =>
      let x := { x with bodies := (g.values.picks "bodies").map (·.label) }
      match what, q with
      | .edges, .edge e => match toggled x (f.picksAt i) e with
        | .ok ps =>
          let out := withEdges x g i ps
          let n := lostWith x (f.picksAt i) ps e
          return if n == 0 then out else
            { out with note := s!"{n} more went with it: they have no name of their own." }
        | .error (why, more?) =>
          -- the pick for all that look the same is offered as a button
          return { f.setOffers i more?.toArray with note := why }
      | .edges, .face k => match toggledAround x (f.picksAt i) k with
        | .ok (ps, n) =>
          let out := withEdges x g i ps
          return if n == 0 then out else
            { out with note := s!"{n} of its edges stay out: they have no name of their own." }
        | .error why => return say why
      | _, .face k => match face x what k with
        | .ok p => return g.pick p
        | .error why => return say why
      | _, .edge _ => return say s!"This is an edge. The field takes {what.word 2} {what.where_}."

/-- What a click says while the view has no picture of the part. -/
def noPicture : String := "The picture is not there yet. Click again when it is."

/-- The time in ms after a click that waited is taken in which another one on the same part is not
taken for a new one: who sees nothing clicks twice. -/
def lateClickMs : Nat := 700

/-- True for the kinds of picks that the CAD worker has to name. -/
private def isNamed (what : Form.PickKind) : Bool :=
  what matches .edges | .faces | .heading

/-- A click at the place `a` of the picture for the copies that a pattern leaves out: the copy that
is under the pointer in the preview. -/
private def formCopy (s : State) (a : Cad.At) : State := Id.run do
  let some f := s.form? | return s
  let p := s.cur.cad
  -- the preview, or the part itself while it has the pattern already
  let sc? := match s.trialShown? p with
    | some r => some r.scene
    | none => if f.target?.isSome then p.shownScene? else none
  let some sc := sc?
    | return s.formNote "The copies can be clicked when the preview is there."
  let name := match f.target? with
    | some t => ((t.splitOn ".").getLast?).getD t
    | none => f.values.text "name"
  let shape := sc.scene
  let namesAt (part : Cad.Part) : Array String :=
    let faces := match part with
      | .face i => #[i]
      | .edge e => (shape.edgeParts.getD e {}).faces
    faces.flatMap (fun i => (shape.faces.getD i {}).tags) ++
      ((shape.bodyOf? part).bind (shape.bodies[·]?)).toArray.map (·.name)
  let hits := shape.hits p.camera a.u a.v (RunCadCamera.edgeReach * a.pt)
  let found := hits.findSome? fun h => (namesAt h.part).findSome? (copyIn? name)
  match found with
  | some n => return s.formPicked a.src { Form.named .copy n with decl := "" }
  | none => return s.formNote "This is no copy of the pattern. Click the wall or the rim of one."

/-- The feature of `fs` that the name `t` begins with, the longest when there are several. -/
private def featureWithin? (fs : Core.Cad.Features) (t : String) : Option String :=
  let names := (fs.features.map (·.name)).filter fun n => t == n || t.startsWith (n ++ ".")
  names.foldl (init := none) fun best n =>
    if best.any (·.length ≥ n.length) then best else some n

/-- A click at the place `a` of the picture for a field that takes the kind `what`: an edge must be
in front, and a field for faces takes the face beside an edge that is under the pointer too. A click
on a face gives all its edges to a field for edges. -/
private def formClick (s : State) (a : Cad.At) (what : Form.PickKind) : State :=
  let p := s.cur.cad
  if p.outOfDate then
    s.formNote "The picture is out of date. Pick again when the new one is there." else
  if what == .copy then s.formCopy a else
  -- a base plane is taken where no face is in front
  let planes := what matches .plane | .place
  let base? := if !planes then none else Cad.planeAt? (p.camera.ray a.u a.v) p.planeReach
  let onBase (b : Cad.BasePlane) : State :=
    s.formPicked a.src { Form.named what b.title with decl := "" }
  match p.facts? with
  | none => match base? with
    | some b => onBase b
    | none => s.formNote <|
      if planes then "Click a plane, or a flat face of the part." else noPicture
  | some sc =>
    if let (some b, true) := (base?, (s.cadHits a).isEmpty) then onBase b else
    let hits := (s.cadHits a).map (·.part)
    if hits.isEmpty then s.formNote "Nothing is there. What was picked stays." else
    if isNamed what then
      match s.form?.bind (named? · p) with
      | some x => s.modifyForm fun f =>
          let twice := f.late?.any fun (t, id, q) =>
            id == sc.id && hits[0]? == some q && s.nowMs < t + lateClickMs
          if twice then { f with late? := none } else
            taken x { f with missed := "", late? := none } hits
      | none =>
        -- (names that did not come are asked for once more, and the click waits for them)
        let s := s.modifyCad a.src fun p =>
          { p with failed := p.failed.filter fun (b, _) => !(b matches .picks ..) }
        s.modifyForm fun f =>
          let hits := hits.map fun q => (q, sc.refOf q)
          let click : Form.HeldClick :=
            { scene := sc.id, version := sc.version, decl := sc.decl, field := f.live.getD 0
              hits, bodies := sc.shape.bodies.size }
          { f with held := f.held.push click, note := "", missed := "" }
    else
    let part? := match what with
      | .along | .place => hits[0]?
      | _ => (hits.find? (· matches .face _)).orElse fun _ => hits[0]?
    match part? with
    | none => s
    | some part =>
      match (writtenName p (p.pick.getD .anonymous)).bind (pickedOf sc · what part) with
      | .ok q =>
        -- (a name of a face can have more in front of its side than the feature: `split1.up.s2`)
        let named := if !(what matches .feature) then none else
          (p.parts.list?).bind fun fs => featureWithin? fs q.label
        s.formPicked a.src (named.elim q (Form.named what ·))
      | .error why => s.formNote why

/-- The mouse of the selection under a form: a left click goes to the field that takes clicks. Only
the release of a press that this layer took is a click (`Cad.Pane.owner`): one that began on a
button of the view, in a list or in a menu leaves the form as it is. -/
def formSelect (s : State) (a : Cad.At) (m : Mouse) : Option (State × Array Cmd) :=
  let p := s.cur.cad
  match s.formWants? a.src, m.kind, m.button with
  | some _, .press, .left =>
    if p.shownScene?.isNone && !p.picksSketch && p.restricted.isNone then
      some (s.formNote noPicture, #[]) else s.cadSelectMouse a m
  | some what, .release, .left =>
    if p.owner != some .select then some (s, #[]) else
    match p.sel.hold with
    -- (there was no picture at the press, and the form said so)
    | none => some (s, #[])
    | some h =>
      let s := s.modifyCad a.src fun p => { p with sel := { p.sel with hold := none } }
      if h.moved || (a.x - h.x).abs + (a.y - h.y).abs > clickReach then some (s, #[]) else
      some (s.formClick a what, #[])
  | _, _, _ => s.cadSelectMouse a m

/-- The axis of the sketch at the pointer `a`, `X` or `Y`, where no line of the sketch is. A line
can lie on an axis, and it is then the line that is meant. -/
private def sketchAxis? (s : State) (a : Cad.At) : Option String := do
  let p := s.cur.cad
  if !p.picksSketch || p.sketch.barAt.isSome then none
  let d ← p.sketch.data?
  let g ← RunCad.geom? (layout s) p
  if let some e := (d.under? p.camera g (a.x, a.y)).bind (d.entities[·]?) then
    if e.kind == .line || e.kind == .segment then none
  d.axisUnder? p.camera g (a.x, a.y)

/-- `p`, an axis or a line, picked as the axis for the form about `src`. The one that the field has
stays, and the part comes back as after another pick. -/
private def formTurnsAbout (s : State) (src : System.FilePath) (p : Form.Picked) : State :=
  let had := s.form?.any fun f => f.live.any fun i => (f.picksAt i).any (·.same p)
  if !had then s.formPicked src p else
  { s with axisPeek? := s.axisPeek?.map ({ · with was := #[] }) }

/-- The axis `name` of the sketch shown, picked for the form about `src`. -/
private def formAxis (s : State) (src : System.FilePath) (name : String) : State :=
  let shown? := s.cur.cad.sketch.data?.bind fun d => (writtenName s.cur.cad d.decl).toOption
  let ours? := s.form?.bind fun f => ((f.values.picks "sketch")[0]?).map (·.label)
  if ours?.isSome && shown? != ours? then
    s.formNote "This is an axis of another sketch than the one of the form." else
  s.formTurnsAbout src { Form.named .axis name with decl := "" }

/-- A click in a sketch for a field that takes the kind `what`: a line or an axis of the sketch as
an axis, or the sketch. An axis under the pointer lights up. -/
private def formSketchPick (run : Command → State → State × Array Cmd) (s : State) (a : Cad.At)
    (m : Mouse) (what : Form.PickKind) : Option (State × Array Cmd) :=
  match m.kind, m.button with
  | .drag, .none =>
    let axisAt? := if what == .axis then s.sketchAxis? a else none
    let lit := s.cur.cad.sketch.axisAt? != axisAt?
    let s := if !lit then s else
      s.modifyCad a.src fun p => { p with sketch := { p.sketch with axisAt? } }
    match s.sketchLayer run a m with
    | some (s, c) => some (s, if lit then c.push .redraw else c)
    | none => if lit then some (s, #[.redraw]) else none
  | .press, .left =>
    if let some name := (if what == .axis then s.sketchAxis? a else none) then
      some (s.formAxis a.src name, #[.redraw]) else
    let p := s.cur.cad
    let line? := do
      if !p.picksSketch then none
      let d ← p.sketch.data?
      let g ← RunCad.geom? (layout s) p
      return (d, (d.under? p.camera g (a.x, a.y)).bind (d.entities[·]?))
    let name := (line?.map fun (d, _) => writtenName p d.decl).getD (.error "")
    match what, line? with
    | .sketch, some _ =>
      match name with
      | .ok n => some (s.formPicked a.src (Form.named .sketch n), #[])
      | .error why => some (s.formNote why, #[])
    | .axis, some (_, e?) =>
      match e?, name with
      | some _, .error why => some (s.formNote why, #[])
      | some e, .ok n =>
        if e.kind != .line && e.kind != .segment then
          some (s.formNote "This is no line. Pick a line or an axis of the sketch.", #[]) else
        some (s.formTurnsAbout a.src { Form.named .axis s!"{n}.{e.name}" with
          names := #[#[n, e.name]], decl := n }, #[])
      | none, _ => some (s.formNote "Nothing is there. Pick a line or an axis of the sketch.", #[])
    | _, _ => s.sketchLayer run a m
  | _, _ => s.sketchLayer run a m

/-- The mouse of a sketch under a form: a click takes a line or an axis of the sketch as an axis, or
the sketch itself. The row of tools runs its commands with `run`. -/
def formSketch (run : Command → State → State × Array Cmd) (s : State) (a : Cad.At) (m : Mouse) :
    Option (State × Array Cmd) :=
  match s.formWants? a.src, m.kind, m.button with
  | some what, kind, button =>
    if !(what matches .plane | .place) then s.formSketchPick run a m what else
    -- the planes take the pointer where the selection does not: over a sketch and in an empty part
    if !s.cur.cad.picksSketch && s.cur.cad.shownScene?.isSome then s.sketchLayer run a m else
    match kind, button with
    | .press, .left => some (s.formClick a what, #[])
    | .drag, .none =>
      let pointer? := some (a.x.toUInt64.toNat, a.y.toUInt64.toNat)
      some (s.modifyCad a.src fun p => { p with sel := { p.sel with pointer? } }, #[])
    | _, .left => some (s, #[])
    | _, _ => none
  | none, _, _ => s.sketchLayer run a m

/-- The mouse of the camera under a form: a click of the middle button is OK. -/
def formCamera (s : State) (a : Cad.At) (m : Mouse) : Option (State × Array Cmd) :=
  if m.button != .middle || !(s.form?.any (·.src == a.src) && s.formShown) then
    s.cadCameraMouse a m else
  let at_ := (a.x.toUInt64.toNat, a.y.toUInt64.toNat)
  -- (a release whose press the camera did not take is no click)
  let near : Bool := (m.kind != .release || s.cur.cad.owner == some .camera) &&
    (s.form?.bind (·.middle?)).any fun (x, y) =>
      (a.x - .ofNat x).abs + (a.y - .ofNat y).abs ≤ clickReach
  match m.kind with
  | .press => (s.modifyForm ({ · with middle? := some at_ })).cadCameraMouse a m
  | .drag =>
    if near then some (s, #[]) else (s.modifyForm ({ · with middle? := none })).cadCameraMouse a m
  | .release => do
    let (s, c) ← s.cadCameraMouse a m
    if !near then return (s, c)
    let f ← s.form?
    let (f, act) := { f with middle? := none }.accept
    let (s, c') := s.formAct f act
    return (s, c ++ c')
  | _ => s.cadCameraMouse a m

/-! ### The pointer -/

/-- A left press on the target `t` of the form. -/
private def formPress (s : State) (F : PxForm.Frame) (t : PxForm.Target) (x : Nat) (m : Mouse) :
    State × Array Cmd :=
  let open_ := F.form.list?
  let f := { F.form with focused := true, list? := none, note := "", reveal := true }
  let set (f : Form) : State × Array Cmd := ({ s with form? := some f }, #[])
  match t with
  | .text i k =>
    let spot := Form.Spot.at i k
    let had := F.form.focused && F.form.focus == spot
    match f.textAt? spot, F.sheet.body.get? (.text i k) with
    | some t, some r =>
      let (rx, _) := PxForm.textRoom s f i k r
      let x := ((x : Int) - F.place.x - rx + t.scroll).toNat
      let n := t.placeAt (s.uiMetrics.widthPt PxForm.textSize 400) x
      let f := f.focusOn spot (select := false)
      let g (t : TextField) : TextField :=
        if m.clicks ≥ 3 then t.selectAll else if m.clicks == 2 then t.selectWord n
        else t.goTo n (m.mods.shift && had)
      set { f.mapText spot g with drag? := if m.clicks == 1 then some spot else none }
    | _, _ => set f
  | .less i => set ((f.focusOn (.at i)).nudge (.at i) (-1))
  | .more i => set ((f.focusOn (.at i)).nudge (.at i) 1)
  | .check i => set ((f.focusOn (.at i)).toggle i)
  | .choice i =>
    let f := f.focusOn (.at i)
    set (if open_.any (·.1 == i) then f else { f with list? := some (i, (f.chosen i).1) })
  | .option i k => set (f.choose i k)
  | .box i => set (f.focusOn (.at i))
  | .drop i k => set ((f.focusOn (.at i)).drop i (some k))
  | .clear i => set ((f.focusOn (.at i)).drop i)
  | .offer i k =>
    match f.kindAt? i with
    | some (.pick .edges _ _ offers) =>
      match offers[k]?, (s.formPane? f.src).bind (named? f) with
      | some p, some x =>
        set (withEdges x { f with live := some i } i (withOffer x (f.picksAt i) p))
      | _, _ => set f
    | some (.pick _ _ _ offers) =>
      -- (one that is there already stays, and the clicks in the picture go to this field)
      match offers[k]? with
      | none => set f
      | some p =>
        let there := (f.picksAt i).any fun q => q.kind == p.kind && q.label == p.label
        if there && (f.pickField? i).any (·.2.2 == some 1) then set f else
        set (Form.pick { f with live := some i } p)
    | _ => set f
  | .close | .cancel => let (f, act) := f.press .cancel; s.formAct f act
  | .apply => let (f, act) := f.press .apply; s.formAct f act
  | .ok => let (f, act) := f.press .ok; s.formAct f act
  | .fix => match f.fixNow? with
    | some x => set (f.withValues x.values)
    | none => set f
  | .sheet => set f

/-- The event `m` while the left button is held in the text field at `spot`: the selection goes to
the pointer. -/
private def formDrag (s : State) (F : PxForm.Frame) (spot : Form.Spot) (x : Nat) (m : Mouse) :
    State × Option (State × Array Cmd) :=
  let f := F.form
  let ended := s.modifyForm ({ · with drag? := none })
  match m.kind, m.button, spot with
  | .drag, .left, .at i k =>
    match f.textAt? spot, F.sheet.body.get? (.text i k) with
    | some t, some r =>
      let (rx, _) := PxForm.textRoom s f i k r
      let n := t.placeAt (s.uiMetrics.widthPt PxForm.textSize 400)
        ((x : Int) - F.place.x - rx + t.scroll).toNat
      let f := { f.mapText spot (·.goTo n true) with reveal := true }
      (s, some ({ s with form? := some f }, #[]))
    | _, _ => (s, some (s, #[]))
  | .release, _, _ => (ended, some (ended, #[]))
  | _, _, _ => (ended, none)

/-- True when a press at the event `m`, outside the form, leaves it the keys: in the CAD view of its
document and in the side bar. -/
private def formKeeps (s : State) (f : Form) (m : Mouse) : Bool :=
  let inView (t : State) (l : Layout) : Bool :=
    t.cur.kind == .cad f.src && (RunCad.area l).contains m.col m.row
  (layout s).sidebar.contains m.col m.row || inView s (layout s) ||
    (s.isSplit && inView s.swapped (layout s.inactiveLook))

/-- The definition whose name in the list of the CAD view is under `m`, for a field that takes
it. -/
private def formSolid? (s : State) (f : Form) (m : Mouse) : Option State := do
  let what ← s.formWants? f.src
  if !(what matches .feature | .body | .sketch) then none
  let (t, l) := if s.cur.kind == .cad f.src then (s, layout s) else
    (s.swapped, layout s.inactiveLook)
  if t.cur.kind != .cad f.src then none
  let sd ← t.cur.cad.solids[← RunCad.solidAt l t.cur.cad m.col m.row]?
  return if sd.sketch != (what == .sketch) then
      s.formNote (if sd.sketch then s!"This is a sketch. The field takes {what.word 2}."
        else "This is no sketch.")
    else match writtenName t.cur.cad sd.decl with
      | .ok n => s.formPicked f.src (Form.named what n)
      | .error why => s.formNote why

/-- The mouse of the form, before every other pane. The state goes on to the others when nothing is
given back. -/
def formMouse (s : State) (m : Mouse) : State × Option (State × Array Cmd) :=
  if s.form?.isNone then (s, none) else
  let l := layout s
  match PxForm.frame? s l, mousePt? l m with
  | none, _ | _, none => (s, none)
  | some F, some (x, y) =>
  let f := F.form
  -- a drag that began in a text of the form, or in the picture, is its own to the end
  match f.drag? with
  | some spot => s.formDrag F spot x m
  | none =>
  if s.allDocs.any (·.cad.owner.isSome) && m.kind != .press then (s, none) else
  match F.hits.at? x y with
  | some t =>
    let s := s.modifyCad f.src fun p => { p with sel := { p.sel with pointed := none } }
    let s := s.modifyForm ({ · with over? := F.sheet.chipAt? F.form F.place x y })
    match m.kind with
    | .press =>
      if m.button == .left then (s, some (s.formPress F t x m)) else (s, some (s, #[]))
    | .wheelUp | .wheelDown =>
      -- the rows scroll with a form that shows all its fields: its points stand for no cell of the
      -- text, so the editor does not get the event
      if let (0, some (.row other)) := (F.sheet.scrollMax F.place, s.formHost?) then
        let t := if other then s.swapped else s
        let (d, t) := t.wheelRows (.editor t.activeGroup) m Wheel.unitsPerPt
        let t := t.scrollByPt d
        (s, some (if other then t.swapped else t, #[]))
      else
      let (d, s) := s.wheelRows .form m Wheel.unitsPerPt
      let most := F.sheet.scrollMax F.place
      let at_ : Int := min f.scroll most
      let to := (max 0 (min (most : Int) (at_ + d))).toNat
      (s, some (s.modifyForm ({ · with scroll := to, list? := none }), #[]))
    | .drag =>
      match t, m.button with
      | .option i k, .none => (s, some (s.modifyForm ({ · with list? := some (i, k) }), #[]))
      | _, _ => (s, some (s, #[]))
    | _ => (s, some (s, #[]))
  | none =>
    let s := if f.over?.isNone then s else s.modifyForm ({ · with over? := none })
    if m.kind != .press then (s, none) else
    let s := s.modifyForm ({ · with list? := none })
    if m.button == .left then
      match s.formSolid? f m with
      | some s => (s, some (s, #[]))
      | none => (if s.formKeeps f m then s else s.modifyForm ({ · with focused := false }), none)
    else (if s.formKeeps f m then s else s.modifyForm ({ · with focused := false }), none)

/-! ### What follows an event -/

/-- The form after the end of the change of the document that it waits for: it closes when the
change was made, and says why when it was not. -/
private def formWritten (s : State) : State := Id.run do
  let some f := s.form? | return s
  let some (n, again) := f.writing? | return s
  let p? := s.formPane? f.src
  if p?.any fun p => p.writing?.any (·.serial == n) || p.printing.any (·.of.serial == n) then
    return s
  let stay (why : String) : State :=
    { s with form? := some { f with writing? := none, note := why } }
  match p?.bind (·.written?) with
  | some { serial, result } =>
    if serial != n then return stay lostText
    match result with
    -- (the features are read again: `State.partFollow` gives the form a free name and new picks)
    | .ok _ => return s.formDone again (renew := false)
    | .error why => return stay why
  | none => return stay lostText

/-- The things picked in the form, marked in the picture. -/
private def formMarks (s : State) (f : Form) : State :=
  let all := f.entries.flatMap fun
    | .picks ps => ps
    | _ => #[]
  let shown := match f.over?.bind fun (i, k) => (f.picksAt i)[k]? with
    | some p => #[p]
    | none => all
  let refs := shown.flatMap fun p => p.ref?.toArray ++ p.more
  s.modifyCad f.src fun p =>
    match p.facts? with
    | none => p
    | some sc =>
      let found := refs.filterMap fun r => match sc.find none r with
        | .one q => some (r, q)
        | _ => none
      -- (a body is marked by all its faces)
      -- (but for the body of the edges and faces picked, which would hide them)
      let parts := all.any fun q => q.kind == .edges || q.kind == .faces
      let bodies := shown.filterMap fun q =>
        if q.kind == .body && (!parts || f.over?.isSome) then some q.label else none
      let ofBodies := if bodies.isEmpty then #[] else
        (Array.range sc.shape.faces.size).filterMap fun i =>
          let b? := (sc.shape.bodyOf? (.face i)).bind (sc.shape.bodies[·]?)
          if b?.any (bodies.contains ·.name) then some (Cad.Part.face i) else none
      { p with sel := { p.sel.cleared with
          picked := found.map (·.1), shown := found.map (·.2) ++ ofBodies, scene := sc.id,
          version := sc.version, text := sc.text, linked := sc.links?.isSome } }

/-- The place with the keys in the form of `F`, in the points of its fields. -/
private def focusBox? (F : PxForm.Frame) : Option (PxForm.Target × PxRect) := do
  let .at i k := F.form.focus | none
  F.sheet.body.find? fun (t, _) => match t with
    | .text a b => a == i && b == k
    | .check a | .choice a | .box a => a == i
    | _ => false

/-- `s` with its rows scrolled so that the place with the keys is on screen, when a row has the form
and the form is higher than the view. It can be that the header of the row is then out of sight. -/
private def formRowsFollow (s : State) : State := Id.run do
  let some (.row other) := s.formHost? | return s.formInView
  let s := if (PxForm.frame? s).isSome then s else s.formInView
  let some F := PxForm.frame? s | return s
  let some (_, r) := focusBox? F | return s
  let top := PxForm.bodyTop F.form F.sheet F.place + r.y
  let c := F.place.clip
  let over := top + r.h + 8 - (c.y + c.h : Int)
  let d := if top - 8 < c.y then top - 8 - c.y else if over > 0 then over else 0
  if d == 0 then return s
  let t := (if other then s.swapped else s).scrollByPt d
  return if other then t.swapped else t

/-- The fields of the form in the frame `F` scrolled so that the place with the keys shows, and its
text so that the caret does. -/
private def formReveal (s : State) (F : PxForm.Frame) : Form := Id.run do
  let mut f := { F.form with reveal := false }
  let .at i k := f.focus | return f
  let some (t, r) := focusBox? F | return f
  if t matches .text .. then
    let (_, room) := PxForm.textRoom s f i k r
    f := f.mapText f.focus (·.scrolled (s.uiMetrics.widthPt PxForm.textSize 400) room)
  let view := F.sheet.bodyView F.place
  let at_ := min f.scroll (F.sheet.scrollMax F.place)
  let low := r.y + r.h + 8
  let at_ := if low > at_ + view then low - view else at_
  return { f with scroll := min at_ (r.y - min r.y 8) }

/-- An axis of the sketch is lit only while a form takes one. -/
private def axisUnlit (s : State) : State :=
  if s.cur.cad.sketch.axisAt?.isNone then s else
  match s.cur.kind.cadSrc? with
  | some src => if s.formWants? src == some .axis then s else
    s.modifyCad src fun p => { p with sketch := { p.sketch with axisAt? := none } }
  | none => s

/-- The sketch of the form `f` while its field for an axis has the keys: the field, the sketch, and
the axis there. -/
private def axisWanted? (s : State) (f : Form) : Option (Lean.Name × Array Form.Picked) := do
  if !f.focused || !s.formShown then none
  let .at i _ := f.focus | none
  if f.live != some i || (f.wants? != some .axis) then none
  let .picks ps ← f.values.get? "sketch" | none
  let fs ← (← s.formPane? f.src).parts.list?
  let x ← fs.features.find? (·.name == (← ps[0]?).label)
  return (x.decl, f.picksAt i)

/-- A field for an axis that is clicked has the sketch of its form in the picture, so that a line of
it can be picked. With an axis picked, or the keys elsewhere, the part comes back. -/
private def axisPeek (s : State) : State :=
  let want? := do
    let f ← s.form?
    return (f.src, ← s.axisWanted? f)
  match s.axisPeek?, want? with
  | none, none => s
  | none, some (src, decl, was) =>
    let back := (s.formPane? src).bind (·.parts.upTo?)
    if (s.formPane? src).any (·.pick == some decl) then s else
    let s := s.cadShowPart src (some decl)
    { s.modifyCad src fun p => { p with sketch := { p.sketch with axes := true } } with
      axisPeek? := some { src, back, was := was.map (·.label) } }
  | some k, none =>
    let s := { s with axisPeek? := none }
    if k.over then s else s.cadShowPart k.src k.back
  | some k, some (_, _, now) =>
    if k.over || now.map (·.label) == k.was then s else
    { s.cadShowPart k.src k.back with axisPeek? := some { k with over := true } }

/-! ### The edges and faces of the feature that changes -/

/-- The feature whose edges or faces the form `f` picks, when the picture shows another shape: the
picks are names of that feature's own faces. -/
private def inputWanted? (s : State) (f : Form) : Option Lean.Name := do
  if !s.formShown then none
  if !#["round", "chamfer", "shell", "draft", "setback"].contains f.spec.op then none
  let p ← s.formPane? f.src
  let fs ← p.parts.list?
  let #[q] := f.values.picks "input" | none
  let x ← fs.features.find? fun x => x.name == q.label || x.decl.toString == q.label
  return x.decl

/-- True when the view `p` shows the feature `decl`, called `name`: as the part up to it, or as the
solid of its command. -/
private def showsFeature (p : Cad.Pane) (decl : Lean.Name) (name : String) : Bool :=
  match p.parts.upTo? with
  | some d => d == decl
  | none => match p.pick with
    | some d => d == decl || (writtenName p d).toOption == some name
    | none => false

/-- `s` with the feature in the picture whose edges or faces the form picks, and with what was there
before when the form is gone or asks for none. -/
private def inputPeek (s : State) : State :=
  let want? : Option (System.FilePath × Lean.Name × String) := do
    let f ← s.form?
    let q ← (f.values.picks "input")[0]?
    return (f.src, ← s.inputWanted? f, q.label)
  match s.inputPeek?, want? with
  | none, none => s
  | none, some (src, decl, name) =>
    match s.formPane? src with
    | none => s
    | some p =>
      if showsFeature p decl name || p.solids.isEmpty then s else
      { s.cadShowPart src (some decl) with
        inputPeek? := some { src, back := p.parts.upTo?, shown := decl } }
  | some k, none =>
    -- (the picture that the user chose meanwhile stays)
    let mine := (s.formPane? k.src).any fun p => p.parts.upTo? == some k.shown
    let s := { s with inputPeek? := none }
    if mine then s.cadShowPart k.src k.back else s
  | some k, some (src, decl, _) =>
    if k.src != src || k.shown == decl then s else
    { s.cadShowPart src (some decl) with inputPeek? := some { k with shown := decl } }

/-- The form `f` with its edges and faces told in the scene of `x`: those of the document and those
that were selected before the form opened have their parts there, and the clicks that waited are
taken. -/
private def nameInto (x : Named) (f : Form) : Form := Id.run do
  let mut f := f
  let mut lost : Option String := none
  for i in [0:f.spec.fields.size] do
    let some (kind, _, most) := f.pickField? i | continue
    if kind != .edges && kind != .faces then continue
    let mut ps := #[]
    for p in f.picksAt i do
      if !p.text.isEmpty then
        ps := ps.push (resolved x p)
        continue
      -- picked by its place in the scene: it gets its pick now, or it is given up with the reason
      match x.covers p with
      | #[.edge e] => match edge x e with
        | .ok q => if !ps.any fun q' => (x.covers q').contains (.edge e) then ps := ps.push q
        | .error (why, _) => lost := some why
      | #[.face k] => match face x .faces k with
        | .ok q => ps := ps.push q
        | .error why => lost := some why
      | _ => if p.ref?.isNone then ps := ps.push p
    if most.any (ps.size > ·) then ps := ps.extract 0 (most.getD 0)
    let texts (l : Array Form.Picked) : Array String := l.map (·.text)
    if texts ps != texts (f.picksAt i) then f := f.setPicks i ps
    else f := { f with entries := f.entries.setIfInBounds i (.picks ps) }
  if let some why := lost then f := { f with missed := why }
  return f

/-- The form `f` with what follows from its picks: the edges that its buttons offer, for a round the
radius that grows from the tip of a cone where the edges allow it, and the first faces of a chamfer
with two sizes while the user has picked none. In a finer scene of the same values the buttons stay
(`Form.named?`): a click that was refused can have left one. -/
private def suggested (x : Named) (f : Form) : Form := Id.run do
  let mut f := f
  unless f.named?.any (·.1 == f.gen) do
    for i in edgeFields f do
      f := f.setOffers i (between? x (f.picksAt i)).toArray
  let fromTip? := fromTip? x (f.values.picks "edges")
  let there := fromTip? == some true || f.values.choice "sets" == tipWay
  f := { f with fromTip?, spec := withTipWay f.spec there }
  if f.spec.op != "chamfer" || f.values.choice "how" == "even" then return f
  let some i := f.spec.fields.findIdx? (·.id == "first") | return f
  let edges := f.values.picks "edges"
  if edges.isEmpty then return f
  let now := f.picksAt i
  let new := firstFaces x edges
  -- (those of a chamfer that is opened again can be the form's own choice too)
  if new.map (·.text) == now.map (·.text) then return { f with firstFaces := now.map (·.text) }
  if !now.isEmpty && now.map (·.text) != f.firstFaces then return f
  let live := f.live
  return { f.setPicks i new with live, firstFaces := new.map (·.text) }

/-- Why the names of the edges and faces of the part in the view `p` do not come, when they do not:
the worker refused them, or there is no picture to name. Beside it stands what the user can do. -/
private def namesFailed? (p : Cad.Pane) : Option (String × String) :=
  let refresh := "Refresh the view, then click again."
  let failed? := p.failed.findSome? fun (a, why) => match a with
    | .picks v d =>
      if v == p.version && p.pick == some d then
        some (why, "Click there again, or wait until no row is being checked and click then.")
      else none
    | .scene v d _ =>
      -- (without the finer scene the names of the coarse one come)
      if v == p.version && p.pick == some d && (p.outOfDate || p.shownScene?.isNone) then
        some (why, refresh)
      else none
    | _ => none
  let unfit := !p.outOfDate && p.asking.isNone && p.shownPicks?.isNone &&
    (p.shownScene?.any fun sc => sc.scene.coming == 0 &&
      p.picks.any fun x => x.version == sc.version && x.decl == sc.decl)
  p.restricted.map (·, "") <|> failed? <|> p.halted?.map (·, refresh) <|>
    if unfit then some ("the names do not fit the picture", refresh) else none

/-- The form `f` with the clicks that waited, now that `x` has the names: each is taken in its order
by the field that took clicks when it came, or `Form.missed` says why not. A click on another text
or another solid is not taken. In a finer scene each part under the pointer must be found again by
its reference.
The next click for the same field goes where the one before it led, as it does without a wait. A
click that would only take out what one before it picked is that click made twice, and changes
nothing. -/
private def takeHeld (x : Named) (nowMs : Nat) (f : Form) : Form := Id.run do
  let covered (g : Form) : Array Cad.Part :=
    (Array.range g.spec.fields.size).flatMap fun i => (g.picksAt i).flatMap x.covers
  let foundAgain (hit : Cad.Part × Option Cad.PartRef) : Option Cad.Part :=
    match hit.2.map (x.sc.find none) with
    | some (.one q) => some q
    | _ => none
  let mut g := { f with held := #[], note := "" }
  let mut said := #[f.note, f.missed].filter (!·.isEmpty)
  let mut mine : Array Cad.Part := #[]
  let mut last? : Option (Nat × Nat × Option Cad.Part) := none
  for c in f.held do
    -- (the finer scene of the same solid can come between the click and the names)
    let parts := if c.version != x.sc.version || c.decl != x.sc.decl then #[] else
      if c.scene == x.sc.id then c.hits.map (·.1) else
      -- (when one part is not found, one behind it would be taken in its place)
      (c.hits.mapM foundAgain).getD #[]
    if last?.any fun (i, _, q?) => i == c.field && q?.isSome && q? == parts[0]? then continue
    let start := match last? with
      | some (i, j, _) => if i == c.field then j else c.field
      | none => c.field
    let h : Form :=
      if parts.isEmpty then { g with note := "The picture has changed. Click there again." } else
      if !g.isShown start then { g with note := "The field that was clicked for is gone." } else
      taken { x with bodies := (g.values.picks "bodies").map (·.label) }
        { g with live := some start } parts
    -- (a click that is refused leaves the offer that it made)
    let h := if h.gen != g.gen then suggested x h else h
    if !h.note.isEmpty && !said.contains h.note then said := said.push h.note
    let (old, new) := (covered g, covered h)
    let more := new.filter (!old.contains ·)
    let undone := more.isEmpty && mine.any fun q => old.contains q && !new.contains q
    last? := some (c.field, if undone then start else h.live.getD start, parts[0]?)
    if undone then continue
    mine := mine ++ more
    -- (a field that the user chose since keeps the clicks to come)
    let live := if f.live == some c.field then h.live else g.live
    g := { h with note := "", live }
  let late? := last?.bind fun (_, _, q?) => q?.map (nowMs, x.sc.id, ·)
  return { g with missed := " ".intercalate said.toList, late? }

/-- `s` with the edges and faces of its form named and told in the picture. The view asks for the
names while a form takes edges or faces. Clicks that wait for names that will not come are given up
with the reason. -/
private def formPicks (s : State) : State := Id.run do
  let some f := s.form? | return s
  -- (a direction alone asks for them when a click can give it now)
  let takes := f.live.any f.takesHeading || (Array.range f.spec.fields.size).any fun i =>
    (f.pickField? i).any fun k => k.1 == .edges || k.1 == .faces
  if !takes then return s
  -- (a view opened later numbers its scenes from 1 again: no click can wait for it)
  let some p := s.formPane? f.src
    | if f.held.isEmpty then return s
      return { s with form? := some <| f.keepOk { f with
        held := #[], note := "", missed := "What you clicked is not taken: its view was closed." } }
  let s := if p.wantPicks then s else s.modifyCad f.src ({ · with wantPicks := true })
  let some x := named? f p
    | match (if f.held.isEmpty then none else namesFailed? p) with
      | none => return s
      | some (why, advice) =>
        let why := RunCad.shownWords why
        let stop := if why.endsWith "." then "" else "."
        let more := if advice.isEmpty then "" else s!" {advice}"
        let missed := s!"What you clicked is not taken: {why}{stop}{more}"
        return { s with form? := some (f.keepOk { f with held := #[], note := "", missed }) }
  let key := (f.gen, x.sc.id)
  if f.named? == some key && f.held.isEmpty then return s
  let g := nameInto x f
  let g := if g.held.isEmpty then suggested x g else takeHeld x s.nowMs (suggested x g)
  -- (an OK that waits outlasts the names of what is picked already)
  let g := f.keepOk g
  return { s with form? := some { g with named? := some (g.gen, x.sc.id), marked := none } }

/-- `s` with an OK of its form withdrawn when the clicks that waited in `old` were dropped with
their picture. -/
private def okWithoutClicks (s old : State) : State :=
  let had := old.form?.any fun f => !f.held.isEmpty
  match s.form? with
  | some f =>
    if had && f.held.isEmpty && f.waiting?.isSome then { s with form? := some f.withdrawOk } else s
  | none => s

/-- `s` after an event, `old` being the state before it: the things picked are marked in the
picture, the place with the keys is in view, and the form gives up the keys when the event went to
another pane or tab. A form whose document and view are both closed is cancelled. -/
def formFollow (s old : State) : State × Array Cmd := Id.run do
  let s := ((s.okWithoutClicks old).axisPeek.axisUnlit.inputPeek).formPicks
  let some f := s.form? | return (if old.form?.isSome then s.formBlock else s, #[])
  if !s.allDocs.any (fun d => d.kind == .cad f.src || (d.kind == .text && d.doc.path == f.src)) then
    return { s with form? := none }.formBlock.formCancel f
  let mut s := s.formWritten
  let some f' := s.form? | return (s.formBlock, #[.redraw])
  let mut f := f'
  if old.form?.isSome && f.focused &&
      ((s.focus != old.focus && s.focus != .editor && s.focus != .sidebar) ||
        (s.cur.uid != old.cur.uid && s.cur.kind != .cad f.src)) then
    f := { f with focused := false }
    s := { s with form? := some f }
  if f.renew && s.genOf f.src != f.srcGen then
    f := { f with srcGen := s.genOf f.src, renew := false }
    s := { s with form? := some f }
  let scene := ((s.formPane? f.src).bind (·.shownScene?.map (·.id))).getD 0
  -- (the links to the source make the selection again, so the marks are set once more after them)
  let linked := (s.formPane? f.src).any (·.shownLinks?.isSome)
  if f.marked != some (f.gen, f.over?, scene, linked) then
    f := { f with marked := some (f.gen, f.over?, scene, linked) }
    s := { s with form? := some f }.formMarks f
  s := s.formBlock
  if f.reveal then
    s := s.formRowsFollow
    if let some F := PxForm.frame? s then s := { s with form? := some (s.formReveal F) }
  return (s, #[])

end State

end Ideil.UI
