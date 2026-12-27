/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.PxTargets
import Ideil.UI.VM.Hit
import LeanTests.CadPointer

/-!
# The form of an operation, as a user fills it in

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.CadForm.run`). The state is
that of `LeanTests/CadPointer.lean`: a plate with two holes in the editor and its CAD view beside.
Keys and mouse events go through `update` at the places of the form's named targets. The checks read
the state, the answer and the composed frame.

* the first number has the keys and is selected; typing, Tab, Shift+Tab, Enter and Escape;
* the caret, the selection, the clipboard and the undo of a text field; the document stays as it is,
  also with the commands of the Edit menu;
* edges and faces clicked in the picture; one taken out by its ×, by a second click and by
  Backspace; Clear; a face for all its edges; the line of an edge under the pointer; an edge that
  has no name, and a click before the names are known; a solid's name in the list of the view;
* a choice, a check box, the buttons of a number, a field that shows only with a choice;
* a wrong or missing value: the sentence, and an OK that does not answer;
* the preview: OK waits for it, a refusal stops it, an old answer is dropped;
* a click of the middle button is OK, a drag of it turns the solid;
* the buttons in the corner of the picture, and a release that began elsewhere, leave what the form
  says and what it has;
* a press in the text takes the keys, a press in the form gives them back;
* a window too low for the form: the fields scroll and the buttons stay;
* a document shown as rows has the form as a block below a row; as text, the picture has it;
* the form of every operation of the table gives back values that the table accepts.
-/

namespace LeanTests.CadForm

open Ideil.Core Ideil.Term Ideil.UI
open LeanTests.CadView (Worker settle frame shows samplePath start pump opener)
open LeanTests.CadPointer (pane at_ mice ev click seenAt shown names)
open LeanTests.Support (Check cmd evs keys typed)
open LeanTests.Support.CadModel

/-! ## A user's hand -/

/-- The middle of the target `name`, `(0, 0)` when it is not on screen. -/
private def spot (s : State) (name : String) : Nat × Nat :=
  ((PxTargets.find? s name).map PxRect.centre).getD (0, 0)

/-- True when the target `name` is on screen. -/
private def there (s : State) (name : String) : Bool := (PxTargets.find? s name).isSome

/-- A left click on the target `name`. -/
private def on (s : State) (name : String) : State := click s (spot s name)

/-- The keys `ks` one after the other. -/
private def key (s : State) (ks : List Key) (m : Mods := {}) : State :=
  settle (evs s (ks.map (.key · m))).1

private def shift : Mods := { shift := true }

/-- The text of the field `id`. -/
private def value (s : State) (id : String) : String :=
  (s.form?.map fun f => f.values.text id).getD ""

/-- The number of things picked in the field `id`. -/
private def picked (s : State) (id : String) : Array Form.Picked :=
  (s.form?.map fun f => f.values.picks id).getD #[]

/-- The state line of the form. -/
private def line (s : State) : String := (s.form?.map (·.status.say)).getD ""

/-- True when the frame has a text of the form that holds `t`. -/
private def says (s : State) (t : String) : Bool :=
  (frame s).chrome.any fun
    | .text _ _ x .. | .shift _ _ (.text _ _ x ..) => (x.splitOn t).length > 1
    | _ => false

/-- The text of the document. -/
private def source (s : State) : String :=
  ((s.allDocs.find? (·.kind == .text)).map (·.buf.toString)).getD ""

private def round : Form.Spec where
  op := "a round of the test"
  title := "Round edges"
  icon := "sketch-circle"
  fields := #[
    { id := "edges", label := "Edges", kind := .pick .edges, init := .picks #[] },
    { id := "r", label := "Radius", kind := .number, init := .text "1/4", check := Form.above0 "r",
      note := "In the model's own unit: 3/8 or 0.375, without mm." },
    { id := "end", label := "At the ends", init := .choice "stop"
      kind := .choice #[("stop", "Stop"), ("run", "Run on"), ("far", "Up to a distance")] },
    { id := "far", label := "Distance", kind := .number, init := .text "1"
      shown := fun vs => vs.choice "end" == "far" },
    { id := "chain", label := "Smooth neighbours too", kind := .check, init := .flag true },
    { id := "name", label := "Name", kind := .name, init := .text "rounded" }]
  apply := true

private def everything : Form.Spec where
  op := "everything"
  title := "Hole"
  fields := #[
    { id := "body", label := "Feature", kind := .pick .feature (most := some 1)
      init := .picks #[] },
    { id := "face", label := "Start face", kind := .pick .plane (most := some 1)
        (offers := #["XY", "XZ", "YZ"].map (Form.named .plane)), init := .picks #[] },
    { id := "faces", label := "Faces", kind := .pick .faces (least := 0), init := .picks #[] },
    { id := "at", label := "Middle", kind := .vector, init := .vector #["1", "0.5", "0"] },
    { id := "d", label := "Diameter", kind := .number, init := .text "0.5" }]

/-- The form `spec` opened over the view of `s`. -/
private def opened (s : State) (spec : Form.Spec) : State :=
  settle (s.openForm spec samplePath (taken := #["plate"])).1

/-- Two fields for one face each, and one for edges. -/
private def pairOfFaces : Form.Spec where
  op := "two faces"
  title := "Two faces"
  fields := #[
    { id := "one", label := "First", kind := .pick .faces (most := some 1), init := .picks #[] },
    { id := "two", label := "Second", kind := .pick .faces (most := some 1), init := .picks #[] },
    { id := "r", label := "Size", kind := .number, init := .text "1" }]

/-! ## The checks -/

private def typing (check : Check) (s0 : State) : IO Unit := do
  let s := opened s0 round
  check "cad form: it is on screen with its title, fields and buttons"
    (["form", "form.field:r", "form.pick:edges", "form.ok", "form.cancel", "form.apply"].all
      (there s) && says s "Round edges" && says s "Radius" && says s "Click edges") ""
  check "cad form: its drawn icon stands beside the title, with a mask for the shell"
    (((frame s).chrome.any fun
      | .bitmap k .. | .shift _ _ (.bitmap k ..) => k.startsWith "ring.sketch-circle."
      | _ => false) && (PxCad.formulaMasks s).any fun d =>
        d.masks.any (·.key.startsWith "ring.sketch-circle.")) ""
  check "cad form: the first number has the keys, and what is missing is said"
    (s.form?.any (·.focus == .at 1) && line s == "Pick one or more edges in the picture.")
    (line s)
  let t := typed s "3/8"
  check "cad form: typing replaces the number" (value t "r" == "3/8") (value t "r")
  check "cad form: the caret is in the field"
    ((PxChrome.cursor? t).any fun p => ((PxTargets.find? t "form.field:r").getD {}).contains
      p.1 p.2) s!"{PxChrome.cursor? t}"
  check "cad form: the document stays as it is" (source t == source s0) ""
  let order := (List.range 9).foldl (fun (s, out) _ =>
    let s := key s [.tab]; (s, out ++ (s.form?.map (·.focus)).toList)) (t, [])
  let want : List Form.Spot := [.at 2, .at 4, .at 5, .cancel, .apply, .ok, .at 0, .at 1, .at 2]
  check "cad form: Tab goes round the fields shown and the buttons" (order.2 == want)
    s!"{repr order.2}"
  let back := key t [.tab, .tab] shift
  check "cad form: Shift+Tab goes back" (back.form?.any (·.focus == .ok))
    s!"{repr (back.form?.map (·.focus))}"
  let ended := key t [.esc]
  check "cad form: Escape cancels, and nothing is written"
    (ended.form?.isNone && ended.formAnswer?.any (·.values?.isNone) && source ended == source s0 &&
      ended.cur.kind.isCad) ""
  let shut := on t "form.close"
  check "cad form: the × cancels" (shut.form?.isNone && shut.formAnswer?.isSome) ""
  -- the text field
  let u := key (typed s "w + 12") [.left, .left] shift
  let cut := evs u [.key (.ctrl 'x') {}]
  check "cad form: Shift+Left selects and Cut takes it"
    (value cut.1 "r" == "w + " && cut.2.contains (.setClipboard "12")) (value cut.1 "r")
  let put := key cut.1 [.paste "3\n4"]
  check "cad form: a paste is one line" (value put "r" == "w + 3 4") (value put "r")
  let undone := key put [.ctrl 'z', .ctrl 'z']
  let first := key undone [.ctrl 'z']
  check "cad form: undo goes back step by step within the field, and redo forward"
    (value undone "r" == "w + 12" && value first "r" == "1/4" &&
      value (key first [.ctrl 'z'] shift) "r" == "w + 12") s!"{value undone "r"} {value first "r"}"
  let menu := evs u [.app (.command .selectAll), .app (.command .copy), .app (.command .cut)]
  check "cad form: the Edit menu acts on the field"
    (value menu.1 "r" == "" && menu.2.contains (.setClipboard "w + 12") && source menu.1 == source
      s0) ""
  let asks := evs t [.key (.ctrl 'v') {}]
  check "cad form: Cmd-V asks for the clipboard" (asks.2.contains .requestPaste) ""
  let word := mice u [({ ev .press .left with clicks := 2 },
    ((PxTargets.find? u "form.field:r").map fun r => (r.x + 9, r.y + 12)).getD (0, 0))]
  check "cad form: a double click selects the word"
    (word.form?.any fun f => (f.textAt? (.at 1)).any (·.selected == "w")) ""
  let r := (PxTargets.find? u "form.field:r").getD {}
  let dragged := mice u [(ev .press .left, (r.x + 7, r.y + 12)),
    (ev .drag .left, (r.x + r.w + 80, r.y + 90)), (ev .release .left, (r.x + r.w + 80, r.y + 90))]
  check "cad form: a drag selects, also past the field"
    (dragged.form?.any fun f => (f.textAt? (.at 1)).any (·.selected == "w + 12") && f.drag?.isNone)
    ""
  let long := typed s (String.ofList (List.replicate 90 '7'))
  check "cad form: a long text scrolls and its caret stays in the field"
    ((PxChrome.cursor? long).any fun p => ((PxTargets.find? long "form.field:r").getD {}).contains
      p.1 p.2) s!"{PxChrome.cursor? long}"

private def wrong (check : Check) (s0 : State) : IO Unit := do
  let s := opened s0 round
  let bad (t : String) (say : String) : IO Unit := do
    let u := typed s t
    check s!"cad form: the number «{t}» is refused with a sentence"
      (says u say && !(u.form?.any (·.status.ok)) && line u == "OK waits for this value: Radius.")
      s!"{repr (u.form?.map (·.troubles))} {line u}"
  bad "5 mm" "without a unit"
  bad "0" "above 0"
  bad "(1 + 2" "bracket"
  bad "1 -- x" "one number"
  bad "2 /" "stops in the"
  let u := on (typed s "5 mm") "form.ok"
  check "cad form: OK with a wrong value leaves the form open and goes to the value"
    (u.form?.any (·.focus == .at 1) && u.formAnswer?.isNone) ""
  let named (t : String) : State := typed (on s "form.field:name" |> (key · [.ctrl 'a'])) t
  check "cad form: a name that is taken, a word of Lean and a name with a space are refused"
    (says (named "plate") "is taken" && says (named "theorem") "word of Lean" &&
      says (named "a b") "A name has no blanks: a_b" &&
      says (named "1a") "A name starts") ""

/-- Clicks made before the names of the edges and faces are there. -/
private def waiting (check : Check) (s0 : State) : IO Unit := do
  let has (t part : String) : Bool := (t.splitOn part).length > 1
  let edge (s : State) (p : Cad.Vec3) : State := click s (seenAt s p)
  let bare := s0.modifyCad samplePath ({ · with picks := none })
  let start := opened bare round
  -- the names come, each edge changed by `f`
  let named (s : State) (f : Ideil.Core.Cad.EdgeWay → Ideil.Core.Cad.EdgeWay := id) : State :=
    settle (evs (s.modifyCad samplePath fun p => { p with picks := (pane s0).picks.map fun x =>
      { x with picks := { x.picks with edges := x.picks.edges.map f } } })
      [.tick (s.nowMs + 20)]).1
  let (a, b, face) : Cad.Vec3 × Cad.Vec3 × Cad.Vec3 := (⟨2, 0, 0.5⟩, ⟨2, 2, 0.5⟩, ⟨2, 1, 0.5⟩)
  let texts (s : State) (id : String) : Array String := (picked s id).map (·.text)
  let sure := edge (edge (opened s0 round) a) b
  let two := typed (on (edge (edge start a) b) "form.field:r" |> (key · [.ctrl 'a'])) "1/8"
  check "cad form: clicks that wait outlast typing, and OK waits for them"
    (says two "Reading the names" && !(two.form?.any (·.status.ok)) &&
      (key two [.enter]).formAnswer?.isNone && (key two [.enter]).form?.isSome) (line two)
  let changed := LeanTests.CadPointer.edited two (source two ++ "\n")
  for u in [changed, two.modifyCad samplePath (·.again)] do
    -- the scene of the new version comes with its names
    let come (s : State) : State :=
      let s := settle (evs s [.tick s.nowMs, .tick (s.nowMs + 2000)]).1
      settle (evs (s.modifyCad samplePath fun p =>
        let scene := (pane s0).scene.map ({ · with id := p.scenes + 1, version := p.version })
        { p with
          listed := some p.version, scenes := p.scenes + 1, scene
          picks := (pane s0).picks.map ({ · with version := p.version }) })
        [.tick (s.nowMs + 20)]).1
    let kept := settle (evs u [.tick u.nowMs]).1
    check "cad form: after an edit or a restart a click waits by its reference alone"
      (two.form?.any (·.held.size == 2) && kept.form?.any fun f => f.held.size == 2 &&
        f.missed.isEmpty && f.held.all fun c => c.scene == 0 && (c.hits[0]?.bind (·.2)).isSome)
      (line kept)
    check "cad form: and it is taken when the names of the new text come"
      (texts (come u) "edges" == texts sure "edges" && (come u).form?.any (·.held.isEmpty))
      s!"{texts (come u) "edges"} {line (come u)}"
    -- the first click has no reference for the part in front, only for those behind it
    let u := u.modifyForm fun f => { f with held := f.held.modify 0 fun c =>
      { c with hits := (c.hits[0]?.map fun (q, _) => (q, none)).toArray ++ c.hits } }
    check "cad form: a click without a reference is dropped then, and the form says so"
      ((picked (come u) "edges").size == 1 &&
        says (come u) "The picture has changed. Click there again.") (line (come u))
  check "cad form: clicks that waited are taken in their order"
    (texts (named two) "edges" == texts sure "edges" && (picked sure "edges").size == 2 &&
      value (named two) "r" == "1/8") s!"{texts (named two) "edges"} {texts sure "edges"}"
  check "cad form: a second click on the same edge while waiting does not take it out"
    (texts (named (edge (edge start a) a)) "edges" == texts (edge (opened s0 round) a) "edges") ""
  check "cad form: nor does one on an edge of a face clicked before it"
    (texts (named (edge (edge start face) a)) "edges" ==
      texts (edge (opened s0 round) face) "edges") ""
  check "cad form: nor does one just after the names came; a later one does"
    ((picked (edge (named (edge start a)) a) "edges").size == 1 &&
      (picked (edge (settle (evs (named (edge start a)) [.tick (start.nowMs + 5000)]).1) a)
        "edges").isEmpty) ""
  let lost := typed (named (edge start a) fun e =>
    { e with pick := { why := "2 edges have these names" }, group := {} }) "9"
  check "cad form: a click that waited and is refused says why, also after more typing"
    ((picked lost "edges").isEmpty && says lost "cannot be picked" && says lost "2 edges have")
    (line lost)
  let next := edge lost ⟨2, 1, 0.5⟩
  check "cad form: until the next click" (!says next "2 edges have") (line next)
  let failed := settle (evs ((edge start a).modifyCad samplePath fun p =>
    { p with
      failed := p.failed.push (.picks p.version (p.pick.getD .anonymous), "it took too long") })
    [.tick (start.nowMs + 20)]).1
  check "cad form: when the names do not come, the click is given up with the reason"
    (has (line failed) "is not taken: it took too long. Click there again, or wait until" &&
      failed.form?.any (·.held.isEmpty)) (line failed)
  let again := edge failed a
  check "cad form: a click after names that did not come asks for them once more and waits"
    (says again "Reading the names" && !says again "is not taken" &&
      !(pane again).failed.any (·.1 matches .picks ..) && (pane again).wantPicks &&
      texts (named again) "edges" == texts (edge (opened s0 round) a) "edges")
    s!"{line again}; {texts (named again) "edges"}"
  -- the sentence tells how many bodies there are to read, when there are several
  let parted (n : Nat) : State := (edge start a).modifyForm fun f =>
    { f with held := f.held.map ({ · with bodies := n }) }
  check "cad form: the form says of how many bodies it reads the names"
    (has (line (parted 4)) "the edges and faces of 4 bodies. What you clicked follows." &&
      has (line (parted 1)) "the edges and faces. What you clicked follows.")
    s!"{line (parted 4)} {line (parted 1)}"
  let at_ := seenAt start a
  let gone := start.modifyCad samplePath ({ · with scene := none })
  check "cad form: a click before the picture is there says so"
    (says (click gone at_) "The picture is not there yet") (line (click gone at_))
  -- where a click goes is settled when it is made
  let both := edge (edge (opened bare pairOfFaces) face) ⟨2, 0, 0.25⟩
  let there_ := named both
  let quick := edge (edge (opened s0 pairOfFaces) face) ⟨2, 0, 0.25⟩
  check "cad form: the second click that waited goes to the next field, as without a wait"
    ((picked there_ "one").size == 1 && (picked there_ "two").size == 1 &&
      texts there_ "one" == texts quick "one" && texts there_ "two" == texts quick "two")
    s!"{texts there_ "one"} {texts there_ "two"}; {texts quick "one"} {texts quick "two"}"
  let moved := named (on (edge (opened bare pairOfFaces) face) "form.pick:two")
  check "cad form: a click that waited stays with the field that it was made for"
    ((picked moved "one").size == 1 && (picked moved "two").isEmpty &&
      moved.form?.any (·.live == some 1)) s!"{moved.form?.map (·.live)}"

private def picks (check : Check) (s0 : State) : IO Unit := do
  let s := typed (opened s0 round) "1/8"
  let edge (s : State) (p : Cad.Vec3) : State := click s (seenAt s p)
  let one := edge s ⟨2, 0, 0.5⟩
  check "cad form: a click on an edge in the picture picks it, and the keys stay in the form"
    ((picked one "edges").size == 1 && value (typed one "9") "r" == "1/89" &&
      says one "one edge" && one.form?.any (·.status.ok))
    s!"{repr ((picked one "edges").map (·.label))} {line one}"
  check "cad form: the edge is marked in the picture" ((pane one).sel.shown.size == 1) ""
  let two := edge one ⟨2, 2, 0.5⟩
  check "cad form: a second click adds without Shift"
    ((picked two "edges").size == 2 && says two "2 edges" && there two "form.clear:edges")
    s!"{repr ((picked two "edges").map (·.label))} {line two} {seenAt one ⟨2, 2, 0.5⟩} \
      {repr (PxTargets.find? one "form")}"
  check "cad form: a second click on the same edge takes it out"
    ((picked (edge two ⟨2, 0, 0.5⟩) "edges").size == 1) ""
  check "cad form: both edges are marked in the picture" ((pane two).sel.shown.size == 2) ""
  let stale := settle (evs (two.modifyCad samplePath (·.again)) [.tick two.nowMs]).1
  let fresh := settle (evs (stale.modifyCad samplePath fun p =>
    { p with listed := some p.version, scene := p.scene.map fun sc =>
      { sc with version := p.version, id := sc.id + 1 } }) [.tick stale.nowMs]).1
  let named := settle (evs (fresh.modifyCad samplePath fun p =>
    { p with picks := (pane two).picks.map fun x => { x with version := p.version } })
    [.tick fresh.nowMs]).1
  check "cad form: a fresh scene waits for its own names to mark the edges again"
    ((picked fresh "edges").map (·.text) == (picked two "edges").map (·.text) &&
      (pane fresh).facts?.isSome && (pane fresh).shownPicks?.isNone &&
      (pane fresh).sel.shown.isEmpty && (pane named).sel.shown.size == 2)
    s!"{(pane fresh).sel.shown.size} {(pane named).sel.shown.size}"
  let dropped := on two "form.drop:edges.0"
  check "cad form: the × takes out its own edge"
    ((picked dropped "edges").map (·.label) == ((picked two "edges").extract 1 2).map (·.label) &&
      (pane dropped).sel.shown.size == 1) ""
  check "cad form: Backspace in the box takes out the last"
    ((picked (key (on two "form.pick:edges") [.backspace]) "edges").size == 1) ""
  let none_ := on two "form.clear:edges"
  check "cad form: Clear takes out all" ((picked none_ "edges").isEmpty &&
    (pane none_).sel.shown.isEmpty && line none_ == "Pick one or more edges in the picture.") ""
  -- the plate's top has its four edges and the two of the holes
  let face := edge two ⟨2, 1, 0.5⟩
  check "cad form: a click on a face takes all its edges as one, in the place of those picked"
    ((picked face "edges").size == 1 && (pane face).sel.shown.size == 6 &&
      (picked face "edges").all (·.text.startsWith ".around "))
    s!"{repr ((picked face "edges").map (·.text))} {(pane face).sel.shown.size} {line face}"
  check "cad form: a second click on the face takes them out"
    ((picked (edge face ⟨2, 1, 0.5⟩) "edges").isEmpty) ""
  let apart := edge face ⟨2, 0, 0.5⟩
  check "cad form: a click on an edge of the face leaves the others that can be named alone"
    ((picked apart "edges").size == 5 && (pane apart).sel.shown.size == 5)
    s!"{repr ((picked apart "edges").map (·.text))}"
  -- a line of the list is lit up alone while the pointer is on it
  let r := (PxTargets.find? two "form.drop:edges.1").getD {}
  let over := mice two [(ev .drag .none, (r.x - 40, r.y + 8))]
  check "cad form: the edge of the line under the pointer is marked alone, then all again"
    ((pane over).sel.shown.size == 1 &&
      (pane (mice over [(ev .drag .none, (1400, 850))])).sel.shown.size == 2)
    s!"{(pane over).sel.shown.size}"
  -- an edge that no pick means alone
  let hidden (s : State) (f : Ideil.Core.Cad.EdgeWay → Ideil.Core.Cad.EdgeWay) : State :=
    s.modifyCad samplePath fun p => { p with picks := p.picks.map fun x =>
      { x with picks := { x.picks with edges := x.picks.edges.map f } } }
  let unnamed := edge (opened (hidden s0 fun e =>
      { e with pick := { why := "2 edges have these names" }
               group := { text := ".edge \"a\" \"b\" (count := 2)", edges := #[0, 1] } }) round)
    ⟨2, 0, 0.5⟩
  check "cad form: an edge without a name is not taken, and the form says why"
    ((picked unnamed "edges").isEmpty && says unnamed "cannot be picked" &&
      says unnamed "2 edges have") (line unnamed)
  let stale := settle (evs (unnamed.modifyCad samplePath (·.again)) [.tick unnamed.nowMs]).1
  check "cad form: a restart drops the offer of all edges with the old names"
    (there unnamed "form.offer:edges.0" && !there stale "form.offer:edges.0") ""
  let all := on unnamed "form.offer:edges.0"
  check "cad form: its button takes all that look the same"
    ((picked all "edges").map (·.text) == #[".edge \"a\" \"b\" (count := 2)"] &&
      (pane all).sel.shown.size == 2) s!"{repr ((picked all "edges").map (·.text))}"
  -- a click before the names are there
  let bare := s0.modifyCad samplePath ({ · with picks := none })
  let early := edge (opened bare round) ⟨2, 0, 0.5⟩
  let late := settle (evs (early.modifyCad samplePath fun p =>
    { p with picks := (pane s0).picks }) [.tick (early.nowMs + 20)]).1
  check "cad form: a click before the names are known waits for them"
    ((picked early "edges").isEmpty && says early "Reading the names" &&
      (picked late "edges").size == 1 && !says late "Reading the names" && (pane early).wantPicks)
    s!"{early.form?.map (·.note)} {late.form?.map (·.note)} {(picked late "edges").size}"
  waiting check s0
  let turned := mice two [(ev .press .left, seenAt two ⟨2, 1, 0.5⟩),
    (ev .drag .left, (900, 700)), (ev .release .left, (900, 700))]
  check "cad form: a drag picks nothing" ((picked turned "edges").size == 2) ""
  let done := key two [.enter]
  check "cad form: Enter is OK, and the answer has every value"
    (done.form?.isNone && (pane done).sel.shown.isEmpty && done.formAnswer?.any fun a =>
      a.op == round.op && a.gen.isSome && a.values?.any fun vs =>
        (vs.picks "edges").size == 2 && vs.text "r" == "1/8" && vs.choice "end" == "stop" &&
          vs.flag "chain" && vs.text "name" == "rounded" && vs.text "far" == "1") ""
  let mid (n : Nat) (s : State) : State :=
    let (x, y) := seenAt s ⟨2, 1, 0.5⟩
    mice s [(ev .press .middle, (x, y)), (ev .drag .middle, (x + n, y)),
      (ev .release .middle, (x + n, y))]
  check "cad form: a click of the middle button in the picture is OK"
    ((mid 1 two).form?.isNone && (mid 1 two).formAnswer?.any (·.values?.isSome) &&
      (pane (mid 1 two)).camera == (pane two).camera) ""
  check "cad form: a drag of the middle button turns the solid and is no OK"
    ((mid 60 two).form?.isSome && (pane (mid 60 two)).camera != (pane two).camera) ""
  let again := on two "form.apply"
  check "cad form: Apply answers and keeps the form, with nothing picked"
    (again.formAnswer?.any (·.again) && (picked again "edges").isEmpty && value again "r" == "1/8")
    ""
  -- chosen first, then the operation
  let before := click (click s0 (seenAt s0 ⟨2, 0, 0.5⟩))
    (seenAt s0 ⟨2, 2, 0.5⟩) (shift := true)
  check "cad form: edges selected before the form opens are in it"
    ((picked (opened before round) "edges").size == 2) ""

private def others (check : Check) (s0 : State) : IO Unit := do
  let s := opened s0 round
  let list := on s "form.choice:end"
  check "cad form: a press opens the list of a choice"
    (there list "form.option:end.far" && !there s "form.option:end.far" && says list "Run on") ""
  let far := on list "form.option:end.far"
  check "cad form: an option is chosen, and its field appears"
    (there far "form.field:far" && !there s "form.field:far" && !there far "form.option:end.run") ""
  let byKeys := key (on s "form.choice:end") [.down, .down, .enter]
  check "cad form: the list by the keys" (byKeys.form?.any (·.values.choice "end" == "far")) ""
  check "cad form: Escape closes the list and not the form"
    ((key list [.esc]).form?.any (·.list?.isNone)) ""
  let off := on s "form.check:chain"
  check "cad form: the check box by a click and by Space"
    (off.form?.any (!·.values.flag "chain") && (key off [.char ' ']).form?.any
      (·.values.flag "chain")) ""
  let more := on s "form.more:r"
  check "cad form: the buttons and the arrows change a number by a step"
    (value more "r" == "3/8" && value (on (on more "form.less:r") "form.less:r") "r" == "1/8" &&
      value (key s [.up, .up]) "r" == "1/2" && value (key (typed s "0.5") [.down]) "r" == "0.375")
    s!"{value more "r"}"
  -- faces, a plane, a body, a vector
  let e := opened s0 everything
  check "cad form: the first number has the keys, the first pick field takes the clicks"
    (e.form?.any fun f => f.focus == .at 3 0 && f.live == some 0) ""
  let body := click e (seenAt e ⟨2, 1, 0.5⟩)
  check "cad form: one feature fills its field, and the next empty field takes the clicks"
    ((picked body "body").map (·.label) == #["plate"] && body.form?.any (·.live == some 1)) ""
  let alone := opened s0 { everything with fields := #[
    { id := "body", label := "Body", kind := .pick .body (most := some 1), init := .picks #[] }] }
  let alone := click alone (seenAt alone ⟨2, 1, 0.5⟩)
  check "cad form: a part that is one solid has no body to pick, and the form says so"
    ((picked alone "body").isEmpty && says alone "one solid") (line alone)
  let plane := on body "form.offer:face.0"
  check "cad form: a base plane is picked by its button"
    ((picked plane "face").map (·.label) == #["XY"]) ""
  let top := click plane (seenAt plane ⟨2, 1, 0.5⟩)
  check "cad form: a flat face takes the place of the base plane"
    ((picked top "face").size == 1 && (picked top "face")[0]?.any (·.ref?.isSome))
    s!"{repr ((picked top "face").map (·.label))}"
  let faces := click (on top "form.pick:faces") (seenAt top ⟨2, 1, 0.5⟩)
  check "cad form: a press in a pick field lets it take the clicks"
    ((picked faces "faces").size == 1 && (picked faces "face").size == 1) ""
  let v := typed (key (typed (on e "form.field:at.1") "") [.ctrl 'a']) "2/3"
  check "cad form: a part of a point is typed on its own"
    (v.form?.any fun f => f.values.get? "at" matches some (.vector #["1", "2/3", "0"])) ""
  let solids := settle (e.modifyCad samplePath fun p =>
    { p with solids := #[{ decl := `plate },
        { decl := `lid }] })
  let l := layout solids
  let label := (RunCad.solidLabels solids.cur.cad).getD 1 (0, "", 0)
  let cell := (l.text.x + label.1 + 1, l.text.y + 1)
  let at? := l.px.map fun px =>
    let (x, y) := px.cellPt px.tiles cell.1 cell.2
    (x + 2, y + 6)
  let listed := settle (evs solids
    [.mouse { kind := .press, button := .left, col := cell.1, row := cell.2, pt := at? }]).1
  check "cad form: a name in the list of the view fills the field, and the view stays"
    ((picked listed "body").map (·.label) == #["lid"] && (pane listed).pick == (pane e).pick)
    s!"{repr ((picked listed "body").map (·.label))}"

private def preview (check : Check) (s0 : State) : IO Unit := do
  let s := click (opened s0 { round with previews := true }) (seenAt s0 ⟨2, 0, 0.5⟩)
  let gen := (s.form?.map (·.gen)).getD 0
  check "cad form: the preview is being made" (says s "Working on the preview") (line s)
  let wait := key s [.enter]
  check "cad form: OK waits for the preview" (wait.form?.isSome && wait.formAnswer?.isNone) ""
  check "cad form: the preview comes and OK follows"
    ((wait.formPreview gen .built).1.formAnswer?.any (·.values?.isSome)) ""
  check "cad form: a second OK does not wait" ((key wait [.enter]).form?.isNone) ""
  let no := settle (wait.formPreview gen (.refused "the radius is too large")).1
  check "cad form: a refusal is shown, and OK does nothing"
    (says no "Refused: the radius is too" && no.formAnswer?.isNone &&
      (key no [.enter]).form?.isSome) (line no)
  let old := (s.formPreview (gen - 1) .built).1
  check "cad form: an answer about older values is dropped" (line old == line s) (line old)
  let gave := (s.formPreview gen (.unfinished "it took too long")).1
  check "cad form: a preview that was given up does not stop OK"
    ((key gave [.enter]).formAnswer?.any (·.values?.isSome)) ""

/-- OK while the names of what is picked are still to come: it outlasts them, or the form says that
it does not. -/
private def okWaits (check : Check) (s0 : State) : IO Unit := do
  let spec : Form.Spec := { op := "a face of the test", title := "On a face", previews := true
                            fields := #[
    { id := "face", label := "Face", kind := .pick .faces (most := some 1), init := .picks #[] },
    { id := "d", label := "Diameter", kind := .number, init := .text "12" }] }
  let face := click s0 (seenAt s0 ⟨2, 1, 0.5⟩)
  let bare := face.modifyCad samplePath ({ · with picks := none })
  let start := opened bare spec
  let waits := key start [.enter]
  let naming (s : State) (f : Ideil.Core.Cad.PartPicks → Ideil.Core.Cad.PartPicks := id) : State :=
    settle (evs (s.modifyCad samplePath fun p => { p with picks := (pane s0).picks.map fun x =>
      { x with picks := f x.picks } }) [.tick (s.nowMs + 20)]).1
  let waiting (s : State) : Bool := s.form?.any (·.waiting?.isSome)
  let built (s : State) : State :=
    settle (s.formPreview ((s.form?.map (·.gen)).getD 0) .built).1
  let again (s : State) : Bool := ((line s).splitOn "Press OK once more.").length > 1
  let answered (s : State) : Bool := s.formAnswer?.any (·.values?.isSome)
  check "cad form: a face selected before is picked before it has its name, and OK waits"
    ((picked start "face").map (·.text) == #[""] && waiting waits && !answered waits) (line waits)
  let named := naming waits
  check "cad form: OK goes on waiting when the names come, and the preview is made again"
    ((picked named "face").all (!·.text.isEmpty) && waiting named &&
      named.form?.any (fun f => some f.gen != waits.form?.map (·.gen))) (line named)
  check "cad form: and it is carried out with the preview" (answered (built named))
    (line (built named))
  let given := naming waits fun x => { x with faces := x.faces.map fun w =>
    { w with pick := { why := "2 faces have this name" } } }
  check "cad form: a pick that is given up withdraws the OK, and the form says why"
    ((picked given "face").isEmpty && !waiting given && again given &&
      ((line given).splitOn "cannot be picked").length > 1 && !answered (built given)) (line given)
  -- a click after OK, whose names are still to come
  let more := click (waits.modifyForm ({ · with live := some 0 })) (seenAt waits ⟨2, 1, 0.5⟩)
  let taken := naming more
  check "cad form: a click that waited withdraws the OK before it, and the form says so"
    (more.form?.any (!·.held.isEmpty) && !waiting taken && again taken) (line taken)
  let edited :=
    let note : State → State := fun s =>
      (s.editRanges #[⟨⟨0, 0⟩, ⟨0, 0⟩, "-- a note\n"⟩] none).1
    let i? := more.docs.findIdx? (·.kind == .text)
    let s := match i? with
      | some i => { note { more with active := i } with active := more.active }
      | none => (note more.swapped).swapped
    settle (evs s [.tick (s.nowMs + 20)]).1
  check "cad form: after an edit no OK waits without the click that came after it"
    (source edited != source more &&
      (edited.form?.any (!·.held.isEmpty) || !waiting edited && again edited)) (line edited)
  -- the document closed after OK, before the worker was asked for the change
  let asked := (start.modifyCad samplePath fun p =>
      { p with writings := 7, writing? := some { serial := 7, edit := .delete "bore" false
                                                 gen := p.srcGen.getD (0, 0), use := .write } })
    |>.modifyForm ({ · with writing? := some (7, false) })
  let shut (s : State) : State := match s.docs.findIdx? (·.kind == .text) with
    | some i => (s.closeTabNow i).1
    | none => match s.swapped.docs.findIdx? (·.kind == .text) with
      | some i => (s.swapped.closeTabNow i).1.swapped
      | none => s
  let gone := settle (evs (shut asked) [.tick (asked.nowMs + 20)]).1
  check "cad form: a change whose document is closed before it is made ends, and the form says so"
    ((pane gone).srcGone && (pane gone).writing?.isNone &&
      gone.form?.any (fun f => f.writing?.isNone && f.note == RunCad.changeDroppedText))
    s!"{(pane gone).srcGone} {(pane gone).writing?.isSome} {line gone}"
  -- a value that was wrong when the trial began, and is right now without another generation
  let blank := start.modifyForm fun f =>
    { f with gen := f.gen + 1, entries := f.entries.modify 1 fun _ => .of (.text "") }
  let blank := settle (evs blank [.tick (start.nowMs + 20)]).1
  let right := blank.modifyForm fun f =>
    { f with entries := (start.form?.map (·.entries)).getD f.entries }
  let right := settle (evs right [.tick (blank.nowMs + 20)]).1
  let resting (s : State) : Bool := s.trial?.any (·.stage == .rest)
  check "cad form: values that are right again get their preview"
    (resting blank && right.trial?.isSome && !resting right) (line right)

/-- What did not begin as a press on the part changes nothing in the form: the buttons in the corner
of the picture, whose press is a command and whose release comes to the picture, and presses in
other places. -/
private def elsewhere (check : Check) (s0 : State) : IO Unit := do
  let s0 := settle (cmd s0 .cadLayout).1
  let edge (s : State) (p : Cad.Vec3) : State := click s (seenAt s p)
  -- (an edge that cannot be picked, for a click that is refused)
  let vague := s0.modifyCad samplePath fun p => { p with picks := p.picks.map fun x =>
    { x with picks := { x.picks with edges := x.picks.edges.map fun e =>
      { e with pick := { why := "2 edges have these names" }, group := {} } } } }
  let bare := s0.modifyCad samplePath ({ · with picks := none })
  let (a, face) : Cad.Vec3 × Cad.Vec3 := (⟨2, 0, 0.5⟩, ⟨2, 1, 0.5⟩)
  let one := edge (opened s0 round) a
  let refused :=
    let s := edge (opened s0 { round with previews := true }) a
    settle (s.formPreview ((s.form?.map (·.gen)).getD 0) (.refused "the radius is too large")).1
  let waits := edge (opened bare round) a
  let about (s : State) : String := match s.form? with
    | some f => s!"{f.status.say} {f.status.ok} {f.held.size} {f.gen} {repr f.live} \
        {(picked s "edges").map (·.text)}"
    | none => "no form"
  let cases := #[("a form just opened", opened s0 round, ""), ("an edge picked", one, ""),
    ("a value refused", typed (opened s0 round) "0", "Radius"),
    ("a click refused", edge (opened vague round) a, "cannot be picked"),
    ("a preview refused", refused, "Refused: the radius is too"),
    ("a click that waits", waits, "Reading the names")]
  for (what, s, say) in cases do
    check s!"cad form: with {what} the form says so"
      (((line s).splitOn say).length > 1 || say.isEmpty) (line s)
    for (c, _) in PxCorner.entries false do
      let name := s!"corner.{c.key}"
      let p := spot s name
      let pressed? := match (VM.Hit.Map.of s).actionAt? p.1 p.2 with
        | some (.cmd c) => some (settle (cmd s c).1)
        | _ => none
      let after? := pressed?.map (mice · [(ev .release .left, p)])
      check s!"cad form: with {what}, the button {name} moves the camera and not the form"
        (after?.any fun t => about t == about s &&
          (c == .cadIso || (pane t).camera != (pane s).camera))
        s!"{about s} → {after?.map about}"
    let q := seenAt s face
    let after := mice s [(ev .release .left, q)]
    check s!"cad form: with {what}, a release after a press in another place changes nothing"
      (about after == about s) s!"{about s} → {about after}"
  let there_ := mice one [(ev .release .left, seenAt one face)]
  check "cad form: the next click is taken" ((picked (edge there_ ⟨2, 2, 0.5⟩) "edges").size == 2)
    (line there_)
  -- a middle press that let go far away, then a release alone where it was
  let q := seenAt one face
  let lost := mice one [(ev .press .middle, q), (ev .release .middle, (q.1, q.2 + 60)),
    (ev .release .middle, q)]
  check "cad form: a middle button that came up over the picture alone is no OK"
    (lost.form?.isSome && lost.formAnswer?.isNone) ""
  -- the view of a click that waits is closed
  let closed := settle (cmd (edge (opened (settle (cmd bare .cadLayout).1) round) a) .closeTab).1
  check "cad form: a click that waits ends with its view, and the form says so"
    (closed.form?.any (·.held.isEmpty) && ((line closed).splitOn "its view was closed").length > 1)
    (about closed)

private def focus (check : Check) (s0 : State) : IO Unit := do
  let s := opened s0 round
  let p : Nat × Nat := match (PxTargets.find? s "tile:editor2").orElse fun _ =>
      (layout s).px.bind fun px => px.tiles.findRev? (·.name == "editor") |>.map px.tileRect with
    | some r => (r.x + 200, r.y + r.h / 2)
    | none => (400, 450)
  let p := if ((PxTargets.find? s "form").getD {}).contains p.1 p.2 then (400, 450) else p
  let out := mice s [(ev .press .left, (400, p.2)), (ev .release .left, (400, p.2))]
  let t := typed out "Q"
  check "cad form: a press in the text takes the keys, and the form stays"
    (t.form?.any (!·.focused) && value t "r" == "1/4" && source t != source s0) ""
  let back := typed (on t "form.field:r" |> (key · [.ctrl 'a'])) "7"
  check "cad form: a press in the form gives them back" (value back "r" == "7") (value back "r")
  let small := settle (evs s [.resize s.cols s.rows]).1
  let low := match small.pxGeom with
    | some g => settle { small with pxGeom := some { g with winH := 420 } }
    | none => small
  let box := (PxTargets.find? low "form").getD {}
  check "cad form: in a low window the buttons stay in the form"
    (there low "form.ok" && box.contains (spot low "form.ok").1 (spot low "form.ok").2 &&
      !there low "form.field:name") s!"{repr box}"
  let tabbed := key low [.tab, .tab, .tab]
  check "cad form: Tab brings a field into view" (there tabbed "form.field:name") ""
  let wheel := mice low [({ ev .wheelDown with amount := 100 }, spot low "form.field:r"),
    ({ ev .wheelDown with amount := 100 }, spot low "form")]
  check "cad form: the wheel scrolls the fields and not the picture"
    (wheel.form?.any (·.scroll > 0) && (pane wheel).camera == (pane low).camera) ""
  let closed := settle (cmd s .closeTab).1
  check "cad form: with its view closed the form is not on screen, and takes no keys"
    (!there closed "form" && !closed.formHasKeys) ""

private def written (check : Check) (_ : State) : IO Unit := do
  let own := Lean.Name.mkSimple "external:file:///x.lean._cad_28"
  let name (line : String) : String :=
    let p : Cad.Pane := { text := "import CadView\n" ++ line,
                          solids := #[{ decl := own, line? := some 1 }] }
    match RunForm.writtenName p own with | .ok n => n | .error e => e
  check "cad form: a picked solid has the name that the document gives it"
    (name "#cad plate" == "plate" && name "#cad Parts.lid -- the lid" == "Parts.lid" &&
      name "#sketch side where" == "side") (name "#cad plate")
  check "cad form: an expression without a name is not taken, and the form says why"
    (name "#cad plate ∪ lid" ==
      "The one of line 2 has no name in the document. Give it one with def, and show that.")
    (name "#cad plate ∪ lid")

private def rows (check : Check) (s0 : State) : IO Unit := do
  let s0 := settle ((s0.swapped.setRowMode true).swapped)
  let s := opened s0 round
  let box (s : State) : PxRect := (PxTargets.find? s "form").getD {}
  let room (s : State) : Nat := (s.allDocs.map fun d =>
    (d.fold.rows.map (·.blockRows)).foldl (· + ·) 0).foldl (· + ·) 0
  let view := (PxTargets.find? s "tile:editor").getD {}
  check "cad form: with the document as rows it is a block below a row, beside the view"
    (s.formHost? == some (.row true) && (box s).w > 200 && there s "form.ok" &&
      ((box s).x + (box s).w ≤ view.x || view.x + view.w ≤ (box s).x)) s!"{repr (box s)}"
  let named := settle (s0.openForm round samplePath (target? := some "plate")).1
  check "cad form: it stands below the row of the definition that is edited"
    ((named.swapped.blockRow?.bind (named.swapped.cur.fold.rows[·]?)).any (·.key == "plate")) ""
  let t := typed s "3/8"
  let one := click t (seenAt t ⟨2, 0, 0.5⟩)
  check "cad form: below a row it is typed in and takes a click in the picture"
    (value one "r" == "3/8" && (picked one "edges").size == 1 && source one == source s0) (line one)
  let wrong := typed (key one [.ctrl 'a']) "0"
  check "cad form: the row gives the room for one more line"
    ((box wrong).h > (box one).h && there wrong "form.ok") s!"{(box one).h} {(box wrong).h}"
  let small := settle (evs s [.resize s.cols s.rows]).1
  let low := match small.pxGeom with
    | some g => settle { small with pxGeom := some { g with winH := 420 } }
    | none => small
  -- (as in the window, a point of the form stands for no cell)
  let turned (s : State) (n : Nat) : State := (List.range n).foldl (init := s) fun s _ =>
    settle (evs s [.mouse { ev .wheelDown with
      amount := 100, col := s.cols, row := s.rows, pt := some (spot s "form") }]).1
  let far := turned low 4
  check "cad form: in a low window the wheel over it brings its last line into view"
    (!there low "form.ok" && there far "form.ok") s!"{repr (box low)} {repr (box far)}"
  let tabbed := key low [.tab, .tab, .tab]
  check "cad form: in a low window Tab brings a field below the edge into view"
    (tabbed.form?.any fun f => match f.focus with
      | .at i _ => (f.spec.fields[i]?).any fun d => (PxTargets.targets tabbed).any fun (n, _) =>
          n.startsWith "form." && n.endsWith s!":{d.id}"
      | _ => true) ""
  let longer := typed (key far [.ctrl 'a']) "0"
  check "cad form: a line more or less does not take the rows back to its header"
    ((PxTargets.find? longer "form").all (·.y ≤ (box far).y)) s!"{repr (box longer)}"
  let done := key one [.enter]
  check "cad form: OK takes the block away"
    (done.form?.isNone && room done == 0 && room one > 0 &&
      done.formAnswer?.any (·.values?.isSome)) s!"{room done}"
  let plain := (one.swapped.setRowMode false).swapped
  let plain := settle (evs plain [.resize plain.cols plain.rows]).1
  check "cad form: with the text shown again it goes to the picture, and keeps its values"
    (plain.formHost? == some (.picture false) && there plain "form.ok" &&
      value plain "r" == "3/8" && room plain == 0) s!"{room plain}"

private def table (check : Check) (s0 : State) : IO Unit := do
  for o in Cad.Ops.table do
    let s := settle (s0.openForm (Form.ofOp o) samplePath).1
    let opened := says s o.title && s.form?.any (·.spec.op == o.id)
    -- fill what the defaults leave open: the things picked
    let f := s.form?.getD default
    let vs := (f.values.zip f.spec.fields).mapIdx fun i ((id, v), d) => match d.kind, v with
      | .pick what least .., .picks #[] =>
        (id, Form.Value.picks ((Array.range (max least 1)).map fun k =>
          Form.named what s!"part{i}{k}"))
      | _, _ => (id, v)
    let made := o.make (Form.opValues vs)
    let bad := match f.spec.fields.findIdx? (·.id == "r") with
      | some i => (f.mapText (.at i) (·.selectAll.replace "-1")).changed.troubles.any (!·.missing)
      | none => true
    check s!"cad form: a default of {o.title} for a thing picked is a thing picked"
      (o.fields.all fun d => d.default?.isNone || d.check == .optional ||
        match f.spec.fields.find? (·.id == d.id) with
        | some { kind := .pick .., init := .picks ps, .. } => !ps.isEmpty
        | some { kind := .pick .., .. } => false
        | x => x.isSome) ""
    check s!"cad form: the form of {o.title} asks for no field that may stay empty"
      (f.troubles.all fun x => !(f.spec.fields[x.field]?).any (·.optional)) ""
    check s!"cad form: the form of {o.title} gives the table what it needs"
      (opened && bad && made matches .ok _) s!"{repr made.toOption} {line s}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := LeanTests.CadView.withSceneFolder check do
  let m : Model := { holes := #[{ x := 1, name := "bore" }, { x := 3, name := "bore" }] }
  let w ← Worker.new
  let s := settle (cmd (start m.text) .cadViewSide).1
  let sh ← pump { st := s, cadOpen? := some (opener w) }
  let s := shown sh.st m
  let s := settle (s.modifyCad samplePath fun p =>
    { p with camera := (p.camera.standard .iso).fit ((p.shownScene?.map (·.scene.box)).getD {}) })
  -- the form covers the left of the picture: the solid goes to the right of it
  let s := settle (s.modifyCad samplePath fun p =>
    { p with camera := (p.camera.zoomAt 0 0 0.5).pan 0.5 0 })
  -- the CAD worker has named the edges and faces (the form asks for that)
  let s := s.modifyCad samplePath fun p => match p.shownScene? with
    | some sc => { p with picks := some { version := sc.version, decl := sc.decl
                                          picks := LeanTests.CadView.picksIn sc.scene } }
    | none => p
  check "cad form: the view of the test shows the plate"
    ((pane s).shownScene?.any (·.scene.faces.size == 8) && s.cur.kind.isCad) ""
  typing check s
  wrong check s
  picks check s
  others check s
  preview check s
  okWaits check s
  elsewhere check s
  focus check s
  written check s
  rows check s
  table check s
  App.Cad.closeAll sh

end LeanTests.CadForm
