/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.FormAnswer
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

/-- What the form says when its change of the document was given up. -/
def lostText : String := "Nothing was written. Press OK once more."

/-- True when `t` is a name as a user writes it: parts of letters, digits and `_` with dots between
them. -/
private def isWritten (t : String) : Bool :=
  (t.splitOn ".").all fun part => match part.toList with
    | [] => false
    | c :: rest => c.isAlpha && rest.all fun c => c.isAlphanum || c == '_' || c == '\''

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

/-- The first name of a face for a user, or the kind of its surface. -/
private def faceWord (f : Cad.FacePart) : String := f.names[0]?.getD f.kindText

/-- The number of the copy that the feature called `feature` made, in the name `t` of a face or a
body: `2-1` in `holes.2-1.wall`. -/
def copyIn? (feature t : String) : Option String := do
  let parts := t.splitOn "."
  let (_, n) ← (parts.zip (parts.drop 1)).find? fun (a, n) => a == feature &&
    (n.splitOn "-").all fun k => !k.isEmpty && k.all Char.isDigit
  return n

/-- The part `part` of the scene `sc` of the definition `decl` as a thing of the kind `kind`, or why
it is none. -/
partial def pickedOf (sc : Cad.SceneFacts) (decl : String) (kind : Form.PickKind)
    (part : Cad.Part) :
    Except String Form.Picked := do
  let ref? := sc.refOf part
  let word := match part with | .face _ => "a face" | .edge _ => "an edge"
  match kind, part with
  | .edges, .edge e =>
    let own := (sc.shape.edgeParts.getD e {}).faces
    let faces := own.map (sc.shape.faces.getD · {})
    let all := sc.shape.edgesBetween own
    let place := ((all.findIdx? (· == e)).getD 0, max 1 all.size)
    let label := " – ".intercalate (faces.map faceWord).toList
    let label := if faces.isEmpty then "edge" else
      if place.2 > 1 then s!"{label} ({place.1 + 1} of {place.2})" else label
    return { kind, names := faces.map (·.names), place, label, decl, ref? }
  | .faces, .face i | .plane, .face i =>
    let f := sc.shape.faces.getD i {}
    if kind == .plane && f.surface != "plane" then
      throw s!"This face is not flat: it is a {f.kindText}."
    let place := match sc.shape.faceRef? #[] i with | some r => r.tagPlace | none => (0, 1)
    let label := if place.2 > 1 then s!"{faceWord f} ({place.1 + 1} of {place.2})" else faceWord f
    return { kind, names := #[f.names], place, label, decl, ref? }
  | .along, .edge _ | .place, .edge _ =>
    let p ← pickedOf sc decl .edges part
    if p.place.2 > 1 then
      throw s!"The part has {p.place.2} edges between these faces, so the source cannot tell \
        this one."
    if p.names.size != 2 || p.names.any (·.isEmpty) then
      throw "A face at this edge has no name, so the source cannot tell the edge."
    return { p with kind, read := if kind == .along then "edgeAxis" else "edgeFrame" }
  | .along, .face i | .place, .face i =>
    let p ← pickedOf sc decl .faces part
    let f := sc.shape.faces.getD i {}
    let flat := f.surface == "plane"
    if kind == .place && !flat then
      throw s!"This face is not flat: it is a {f.kindText}. Click its round edge, or a flat face."
    if f.surface == "sphere" then throw "A ball has no axis of its own."
    if p.names.any (·.isEmpty) then
      throw "This face has no name, so the source cannot tell it."
    if p.place.2 > 1 then
      throw s!"The part has {p.place.2} faces called {faceWord f}, so the source cannot tell \
        this one."
    return { p with kind, read := if flat then "faceFrame" else "faceAxis" }
  | .feature, .face i =>
    -- a face of a feature is named `feature.face`
    let name := (((sc.shape.faces.getD i {}).names[0]?).map fun t =>
      ".".intercalate (t.splitOn ".").dropLast).getD ""
    return Form.named kind (if name.isEmpty then decl else name)
  | .feature, .edge _ => return Form.named kind decl
  | .body, _ =>
    let some b := (sc.shape.bodyOf? part).bind (sc.shape.bodies[·]?)
      | throw "This part is one solid, so it has no bodies to pick."
    return { Form.named kind b.name with label := b.name, decl }
  | _, _ => throw s!"This is {word}. The field takes {kind.word 2} {kind.where_}."

end RunForm

namespace State

open RunForm RunCadSelect

/-! ### Opening, closing and answers -/

/-- `s` with the open form changed by `g`. -/
def modifyForm (s : State) (g : Form → Form) : State := { s with form? := s.form?.map g }

/-- The CAD view of `src` in either editor group. -/
private def formPane? (s : State) (src : System.FilePath) : Option Cad.Pane :=
  (s.allDocs.find? (·.kind == .cad src)).map (·.cad)

/-- The tab and the edit generation of the document `src`. -/
private def genOf (s : State) (src : System.FilePath) : Option (Nat × Nat) :=
  (s.allDocs.find? fun d => d.kind == .text && d.doc.path == src).map fun d => (d.uid, d.editGen)

/-- `s` without its form. What was selected for it in the picture is selected no more. -/
def closeForm (s : State) : State :=
  match s.form? with
  | none => s
  | some f => { s with form? := none }.cadUnselect f.src

/-- `s` without the change that the form `f` waits for, when it is not made yet. -/
private def dropWriting (s : State) (f : Form) : State :=
  match f.writing? with
  | none => s
  | some (n, _) => s.modifyCad f.src fun p =>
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
(`State.formFollow`), and when that is refused, it says why. After Apply the form stays with its
values, without the things picked. -/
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
      ({ s with form? := some { f with note := writingText } }, #[]) else
    match s.formAnswered a with
    | .error why => ({ s with form? := some { f with note := why } }, #[.redraw])
    | .ok (s, c, none) => (s.formDone a.again, c)
    | .ok (s, c, some n) =>
      ({ s with form? := some { f with writing? := some (n, a.again), note := writingText } }, c)

/-- Opens the form `spec` about the document `src`. An open form is cancelled first. `target?` is
the definition that is edited, `preset` the values that differ from the fields' own, and `taken` the
names that a name field refuses. The edges or faces selected in the view of `src` go into the first
field that takes them. -/
def openForm (s : State) (spec : Form.Spec) (src : System.FilePath)
    (target? : Option String := none) (preset : Form.Values := #[]) (taken : Array String := #[]) :
    State × Array Cmd :=
  if !s.isGui then s.say "The form of an operation is shown in the app's window only" else
  -- (the values of one form are never taken for those of the form before it)
  let gen := (s.form?.map (·.gen + 1)).getD 0
  let (s, c) := match s.form? with
    | some f => s.closeForm.formCancel f
    | none => (s, #[])
  let chosen : Form.Values := Id.run do
    let some p := s.formPane? src | return #[]
    let some sc := p.facts? | return #[]
    if p.outOfDate || p.sel.shown.isEmpty then return #[]
    let .ok decl := writtenName p (p.pick.getD .anonymous) | return #[]
    for d in spec.fields do
      let .pick what _ most _ := d.kind | continue
      if (preset.get? d.id).isSome then continue
      if !(what matches .edges | .faces | .plane | .place) then continue
      let ps := p.sel.shown.filterMap fun q => (pickedOf sc decl what q).toOption
      if !ps.isEmpty && most.all (ps.size ≤ ·) then return #[(d.id, .picks ps)]
    return #[]
  let f := { Form.start spec src (preset ++ chosen) (s.genOf src) target? taken with gen }
  let s := { s with form? := some f, focus := .editor }.formBlock
  let (s, c') := if s.formShown then (s, #[]) else
    s.say s!"{spec.title}: the form is beside the picture; show the CAD view of this file"
  (s, c ++ c' ++ #[.redraw])

/-- The word `p` of the preview of the values of the generation `gen` (`Form.gen`). -/
def formPreview (s : State) (gen : Nat) (p : Form.Preview) : State × Array Cmd :=
  match s.form? with
  | none => (s, #[])
  | some f =>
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
  if s.form?.any (·.src == src) then s.modifyForm (·.pick p) else s

/-- The sentence `t` in the form, such as why a click gave nothing. -/
def formNote (s : State) (t : String) : State := s.modifyForm fun f => { f with note := t }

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

/-- A click at the place `a` of the picture for a field that takes the kind `what`: an edge must be
in front, and a field for faces takes the face beside an edge that is under the pointer too. -/
private def formClick (s : State) (a : Cad.At) (what : Form.PickKind) : State :=
  if what == .copy then s.formCopy a else
  let p := s.cur.cad
  -- a base plane is taken where no face is in front
  let planes := what matches .plane | .place
  let base? := if !planes then none else Cad.planeAt? (p.camera.ray a.u a.v) p.planeReach
  let onBase (b : Cad.BasePlane) : State :=
    s.formPicked a.src { Form.named what b.title with decl := "" }
  match p.facts? with
  | none => match base? with
    | some b => onBase b
    | none => if planes then s.formNote "Click a plane, or a flat face of the part." else s
  | some sc =>
    if let (some b, true) := (base?, (s.cadHits a).isEmpty) then onBase b else
    if p.outOfDate then
      s.formNote "The picture is out of date. Pick again when the new one is there." else
    let hits := (s.cadHits a).map (·.part)
    let part? := match what with
      | .edges | .along | .place => hits[0]?
      | _ => (hits.find? (· matches .face _)).orElse fun _ => hits[0]?
    match part? with
    | none => s.formNote "Nothing is there. What was picked stays."
    | some part =>
      match (writtenName p (p.pick.getD .anonymous)).bind (pickedOf sc · what part) with
      | .ok q => s.formPicked a.src q
      | .error why => s.formNote why

/-- The mouse of the selection under a form: a left click goes to the field that takes clicks. -/
def formSelect (s : State) (a : Cad.At) (m : Mouse) : Option (State × Array Cmd) :=
  match s.formWants? a.src, m.kind, m.button with
  | some what, .release, .left =>
    match s.cur.cad.sel.hold with
    | none => s.cadSelectMouse a m
    | some h =>
      let s := s.modifyCad a.src fun p => { p with sel := { p.sel with hold := none } }
      if h.moved || (a.x - h.x).abs + (a.y - h.y).abs > clickReach then some (s, #[]) else
      some (s.formClick a what, #[])
  | _, _, _ => s.cadSelectMouse a m

/-- A click in a sketch for a field that takes the kind `what`: a line as an axis, or the sketch. -/
private def formSketchPick (s : State) (a : Cad.At) (m : Mouse) (what : Form.PickKind) :
    Option (State × Array Cmd) :=
  match m.kind, m.button with
  | .press, .left =>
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
          some (s.formNote "This is no line. Pick a line of the sketch.", #[]) else
        some (s.formPicked a.src { Form.named .axis s!"{n}.{e.name}" with
          names := #[#[n, e.name]], decl := n }, #[])
      | none, _ => some (s.formNote "Nothing is there. Pick a line of the sketch.", #[])
    | _, _ => s.sketchLayer a m
  | _, _ => s.sketchLayer a m

/-- The mouse of a sketch under a form: a click takes a line as an axis, or the sketch itself. -/
def formSketch (s : State) (a : Cad.At) (m : Mouse) : Option (State × Array Cmd) :=
  match s.formWants? a.src, m.kind, m.button with
  | some what, kind, button =>
    if !(what matches .plane | .place) then s.formSketchPick a m what else
    -- the planes take the pointer where the selection does not: over a sketch and in an empty part
    if !s.cur.cad.picksSketch && s.cur.cad.shownScene?.isSome then s.sketchLayer a m else
    match kind, button with
    | .press, .left => some (s.formClick a what, #[])
    | .drag, .none =>
      let pointer? := some (a.x.toUInt64.toNat, a.y.toUInt64.toNat)
      some (s.modifyCad a.src fun p => { p with sel := { p.sel with pointer? } }, #[])
    | _, .left => some (s, #[])
    | _, _ => none
  | none, _, _ => s.sketchLayer a m

/-- The mouse of the camera under a form: a click of the middle button is OK. -/
def formCamera (s : State) (a : Cad.At) (m : Mouse) : Option (State × Array Cmd) :=
  if m.button != .middle || !(s.form?.any (·.src == a.src) && s.formShown) then
    s.cadCameraMouse a m else
  let at_ := (a.x.toUInt64.toNat, a.y.toUInt64.toNat)
  let near : Bool := (s.form?.bind (·.middle?)).any fun (x, y) =>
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
  if p?.any fun p => p.writing?.any (·.serial == n) then return s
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
  let refs := f.entries.flatMap fun
    | .picks ps => ps.filterMap (·.ref?)
    | _ => #[]
  s.modifyCad f.src fun p =>
    match p.facts? with
    | none => p
    | some sc =>
      let found := refs.filterMap fun r => match sc.find none r with
        | .one q => some (r, q)
        | _ => none
      -- (a body is marked by all its faces)
      let bodies := f.entries.flatMap fun
        | .picks ps => ps.filterMap fun q => if q.kind == .body then some q.label else none
        | _ => #[]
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
    { s.cadShowPart src (some decl) with
      axisPeek? := some { src, back, was := was.map (·.label) } }
  | some k, none =>
    let s := { s with axisPeek? := none }
    if k.over then s else s.cadShowPart k.src k.back
  | some k, some (_, _, now) =>
    if k.over || now.map (·.label) == k.was then s else
    { s.cadShowPart k.src k.back with axisPeek? := some { k with over := true } }

/-- `s` after an event, `old` being the state before it: the things picked are marked in the
picture, the place with the keys is in view, and the form gives up the keys when the event went to
another pane or tab. A form whose document and view are both closed is cancelled. -/
def formFollow (s old : State) : State × Array Cmd := Id.run do
  let s := s.axisPeek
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
  if f.marked != some f.gen then
    f := { f with marked := some f.gen }
    s := { s with form? := some f }.formMarks f
  s := s.formBlock
  if f.reveal then
    s := s.formRowsFollow
    if let some F := PxForm.frame? s then s := { s with form? := some (s.formReveal F) }
  return (s, #[])

end State

end Ideil.UI
