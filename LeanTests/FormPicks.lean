/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.FormFix
import Ideil.UI.FormPick
import LeanKernel
import LeanTests.CadView
import LeanTests.Support.CadModel
import Sketch

/-!
# Edges and faces by name: the picks of the source, their words, and what answers a refusal

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.FormPicks.run`).

* The picks that the source can hold are read and said in words, and what is no pick is not.
* All edges between two features, and all of a face, are one button or one click.
* A pick of the document is found in the scene, also with its names the other way round, and one
  that means nothing there is said to be lost.
* The refusals of leancad's own rounds, chamfers, shells and drafts, made here by leancad, are read:
  the size that fits is a button, and the preview of that size is not refused.
* A pick over an outline of a sketch that is gone is refused, and the form says what may have
  changed in the sketch.
* Edges that run out from the tip of a cone have a round of their own, whose radius grows.
-/

namespace LeanTests.FormPicks

open Ideil.Core.Cad (PickTerm pickTermsOf? PartPicks)
open Ideil.UI Ideil.UI.Form
open LeanTests.Support (Check)
open LeanTests.Support.CadModel

private def reading (check : Check) : IO Unit := do
  let words (t : String) : Array String := ((pickTermsOf? t).getD #[]).map (·.2.words)
  let same (t : String) (want : Array String) : IO Unit :=
    check s!"form picks: the words of {t}" (words t == want) s!"{words t}"
  same "[.edge \"base.top\" \"base.right\"]" #["top and right of base"]
  same "[.edge \"base.top\" \"wall.front\", .face \"base.top\"]"
    #["top of base and front of wall", "top of base"]
  same "[]" #[]
  same "[.face \"soft.base:front&base:right&wall:front\"]"
    #["soft at front and right of base and front of wall"]
  let told := Ideil.Core.Cad.plainNames
    "the face base.right is 1.5 off, not hole.3.wall, at (0.5, 2)."
  check "form picks: leancad's names in a sentence are told in words"
    (told == "the face right of base is 1.5 off, not wall of hole.3, at (0.5, 2).") told
  same "[.around \"base.top\" 4]" #["all 4 edges of top of base"]
  for bad in ["edges", "[.edge \"a\"]", "[fun e => true]", "[.edge \"a\" \"b\"] ++ more",
      "[.vertex \"a\"]"] do
    check s!"form picks: no list of picks: {bad}" ((pickTermsOf? bad).isNone) ""
  let t := "[.edge \"a.top\" \"a.right\" (count := 2), .around \"a.top\" 4]"
  check "form picks: what is read is written the same"
    (((picksOfText? .edges t).map selectorText) == some t &&
      (picksOfText? .faces t).isNone) s!"{(picksOfText? .edges t).map selectorText}"

/-- The plate's scene with names for its edges as if `feature i` had made face `i`. -/
private def named (feature : Nat → String) : IO FormPick.Named := do
  let sh ← IO.ofExcept (({} : Model).shape.mapError IO.userError)
  let name (i : Nat) : String := s!"{feature i}.f{i}"
  let old := LeanTests.CadView.picksIn sh
  let swap (t : String) : String := (Array.range sh.faces.size).foldl (init := t) fun t i =>
    t.replace s!"\"plate.f{i}\"" s!"\"{name i}\""
  let picks : PartPicks :=
    { edges := old.edges.map fun e =>
        { e with pick.text := swap e.pick.text, group.text := swap e.group.text }
      faces := old.faces.map fun f =>
        { f with pick.text := swap f.pick.text
                 around := f.around.map fun g => { g with text := swap g.text } } }
  let faces := sh.faces.mapIdx fun i f => { f with tags := #[name i] }
  return { sc := { id := 1, version := 1, text := "", shape := { sh with faces } }
           picks, decl := "part" }

private def picking (check : Check) : IO Unit := do
  let x ← named fun i => if i % 2 == 0 then "base" else "wall"
  let good := (Array.range x.picks.edges.size).filter fun e =>
    !(x.picks.edges.getD e {}).pick.text.isEmpty
  let e := good[0]!
  let .ok ps := FormPick.toggled x #[] e | check "form picks: an edge is taken" false ""
  let some offer := FormPick.between? x ps | check "form picks: the button is offered" false ""
  let all := FormPick.withOffer x ps offer
  let kind (p : Picked) : Array String := (pickTermsOf? s!"[{p.text}]").getD #[] |>.flatMap fun
    | (_, .edge a b ..) => #[Ideil.Core.Cad.featureOfName a, Ideil.Core.Cad.featureOfName b].qsort
        (· < ·)
    | _ => #[]
  let want := good.filter fun k => match FormPick.edge x k with
    | .ok q => kind q == kind ps[0]!
    | .error _ => false
  check "form picks: one press takes every edge between the same two features, and no other"
    (all.size == want.size && all.size > 1 && all.all (kind · == kind ps[0]!) &&
      (FormPick.between? x all).isNone) s!"{all.map (·.text)} of {want.size}"
  -- the document's own picks
  let p := ps[0]!
  let back := FormPick.resolved x (ofTerm p.text ((pickTermsOf? s!"[{p.text}]").getD #[])[0]!.2)
  check "form picks: a pick of the document is found in the scene"
    (x.covers back == x.covers p && back.ref?.isSome) back.label
  let lost := FormPick.resolved x (ofTerm "" (.edge "gone.top" "base.f0" 0 1 #[]))
  let lost' := FormPick.resolved x { lost with text := ".edge \"gone.top\" \"base.f0\"" }
  check "form picks: one that means nothing there says so"
    (lost'.ref?.isNone && lost'.more.isEmpty && (lost'.label.splitOn "not found").length == 2)
    lost'.label
  -- the first faces of a chamfer
  let first := FormPick.firstFaces x ps
  check "form picks: one edge has one first face" (first.size == 1) s!"{first.map (·.text)}"

private def answers (check : Check) : IO Unit := do
  let v (t : String) : Option Float := FormFix.value? t
  let near (a : Option Float) (b : Float) : Bool := a.any fun a => (a - b).abs < 1e-9
  check "form picks: leancad's numbers are read"
    (near (v "7/2") 3.5 && near (v "√2") (Float.sqrt 2) && near (v "-1/2 + 3/2·√5")
      (-0.5 + 1.5 * Float.sqrt 5) && (v "√(2 + √3)").isNone) s!"{v "-1/2 + 3/2·√5"}"
  check "form picks: a number with a root is rounded down"
    (FormFix.rounded (Float.sqrt 2) == "1.41" && FormFix.rounded 3.5 == "3.5" &&
      FormFix.rounded 18 == "18") (FormFix.rounded 18)
  -- leancad refuses, and what the button puts in is not refused
  let box : LeanKernel.Res LeanKernel.Solid := .ok
    ((LeanKernel.Solid.block (LeanKernel.vec 0 0 0) (LeanKernel.vec 6 4 2)).called "base")
  let edge : LeanKernel.EdgePick := .edge "base.top" "base.right"
  let why (r : LeanKernel.Res LeanKernel.Solid) : String := match r with
    | .ok _ => ""
    | .error e => e.why
  let tried (op : String) (vs : Values) (again : Values → LeanKernel.Res LeanKernel.Solid) :
      IO Unit := do
    let mut now := vs
    let mut said := #[why (again vs)]
    -- (a shell names the first face that is too near, so a second size can follow)
    for _ in [0:3] do
      let some (_, x) := FormFix.size? op now said.back! | break
      now := now.map fun (k, w) => (k, ((x.values.find? (·.1 == k)).map (·.2)).getD w)
      said := said.push (why (again now))
    check s!"form picks: {op}: the refusal gives a size, and it is not refused"
      (said.size > 1 && !said[0]!.isEmpty && said.back!.isEmpty) s!"{said}"
  let num (vs : Values) (k : String) : LeanKernel.Surd :=
    .ofRat ((number? (vs.text k)).getD 0)
  tried "round" #[("r", .text "9")] fun vs => do (← box).filletedOn [edge] (num vs "r")
  tried "chamfer" #[("how", .choice "even"), ("d", .text "9")] fun vs => do
    (← box).chamferedOn [edge] (.two (num vs "d") (num vs "d"))
  tried "chamfer" #[("how", .choice "two"), ("d", .text "9"), ("e", .text "8")] fun vs => do
    (← box).chamferedOn [edge] (.two (num vs "d") (num vs "e")) (first := [.face "base.top"])
  tried "shell" #[("t", .text "5")] fun vs => do
    (← box).shelledOn [.face "base.top"] (num vs "t")

/-- A round on an edge over a sketched outline that is not there any more, refused by leancad, and
the words of the form for it. -/
private def redrawn (check : Check) : IO Unit := do
  let drawn (l : List (String × LeanKernel.Surd)) : Sketch := Sketch.Build.sketch do
    for (n, x) in l do
      let c ← Sketch.Build.point ""
      let k ← Sketch.Build.circle n c
      Sketch.Build.fix c x 0
      Sketch.Build.radius k 1
  let feature (name : String) (kind : Ideil.Core.Cad.FeatureKind) (uses : Array Nat) :
      Ideil.Core.Cad.Feature :=
    { decl := .mkSimple name, name, kind, uses, span := default }
  let fs : Ideil.Core.Cad.Features :=
    { features := #[feature "sketch1" .sketch #[], feature "pad" .solid #[0]] }
  let form : Form := { spec := { op := "round", title := "Round", fields := #[] }, entries := #[] }
  let told (l : List (String × LeanKernel.Surd)) (a b : String) : String :=
    let s := do
      (← LeanKernel.feature ((drawn l).extrude 0 2) "pad").filletedOn [.edge a b] (1 / 8)
    match s with
    | .ok _ => "made"
    | .error e => (FormFix.about fs form e.why).1
  let three := [("k", 0), ("m", 5), ("n", 10)]
  check "form picks: the edge over an outline is found by the outline's name"
    (told three "pad.m.top" "pad.m.m" == "made") (told three "pad.m.top" "pad.m.m")
  let gone := told (three.eraseIdx 1) "pad.m.top" "pad.m.m"
  check "form picks: a pick on an outline that is gone says so"
    (gone == "a round of radius 1/8 cannot be made: no edge between top of pad.m and m of pad.m, \
      where 1 is expected; there is no face top of pad.m or m of pad.m. The outline m of sketch1 \
      is gone, is a hole now, or begins with another line. Pick again") gone
  let hole := told three "pad.k.hole.m.m" "pad.k.top"
  check "form picks: a pick on a hole that is gone says so"
    (hole.endsWith "The hole m in the outline k of sketch1 is gone, is not in that outline any \
      more, or one of the two begins with another line. Pick again") hole
  let one := told [("k", 0)] "pad.hole.m" "pad.top"
  check "form picks: a pick on the hole of a single outline says that it is gone"
    (one.endsWith "The holes of sketch1 have changed. Pick again") one
  let more := told three "pad.top" "pad.k"
  check "form picks: a pick from when the sketch had one outline says so"
    (more.endsWith "The outlines or the lines of sketch1 have changed. Pick again") more

/-- Edges that run out from the tip of a cone: which rounds are offered, and what the form says when
leancad refuses one radius. -/
private def growing (check : Check) : IO Unit := do
  let x ← named fun _ => "base"
  let good := (Array.range x.picks.edges.size).filter fun e =>
    !(x.picks.edges.getD e {}).pick.text.isEmpty
  let (a, b, c) := (good[0]!, good[1]!, good[2]!)
  let x := { x with picks := { x.picks with edges := x.picks.edges.mapIdx fun i e =>
    if i == a || i == b then { e with tip? := some a } else if i == c then { e with tip? := some c }
      else e } }
  let told (es : Array Nat) : Option Bool :=
    FormPick.fromTip? x (es.filterMap fun e => (FormPick.edge x e).toOption)
  check "form picks: edges from one tip" (told #[a, b] == some true && told #[c] == some true)
    s!"{told #[a, b]} {told #[c]}"
  check "form picks: edges from two tips, or one beside an edge of another kind"
    (told #[a, c] == some false && told #[a, good[3]!] == some false) ""
  check "form picks: other edges" ((told #[good[3]!]).isNone && (told #[]).isNone) ""
  let some o := Ideil.Core.Cad.Ops.find? "round" | check "form picks: the round" false ""
  let ways (s : Spec) : Array String := s.fields.flatMap fun d => match d.id, d.kind with
    | "sets", .choice os => os.map (·.1)
    | _, _ => #[]
  let spec := Form.ofOp o
  check "form picks: the radius that grows is a choice only where it is wanted"
    (!(ways (FormPick.withTipWay spec false)).contains "tip" &&
      (ways (FormPick.withTipWay (FormPick.withTipWay spec true) true)).count "tip" == 1)
    s!"{ways spec}"
  -- leancad's own refusal
  let cone (q : LeanKernel.P3) : LeanKernel.Solid :=
    LeanKernel.Solid.frustum (LeanKernel.vec 0 0 0) q 0 8
  let part : LeanKernel.Solid :=
    ((cone (LeanKernel.vec 0 0 6)).called "up" ∩ (cone (LeanKernel.vec 6 0 0)).called "side" ∩
      (LeanKernel.Solid.ball (LeanKernel.vec 0 0 0) 3).called "out") \
        (LeanKernel.Solid.ball (LeanKernel.vec 0 0 0) 1).called "in"
  let edges : List LeanKernel.EdgePick := [.edge "up.wall" "side.wall" (count := 2)]
  let why (r : LeanKernel.Res LeanKernel.Solid) : String := match r with
    | .ok _ => ""
    | .error e => e.why
  let form (fromTip? : Option Bool) : Form :=
    { Form.start spec "a.lean" (spec.fields.map fun d => (d.id, d.init)) none none #[] with
      fromTip? }
  let no := why (part.filletedOn edges 1)
  let (words, fix?) := FormFix.about {} (form (some true)) no
  check "form picks: one radius along two cones: the button lets it grow"
    (fix?.any fun f => f.values.choice "sets" == "tip" && f.values.text "far" == "1") s!"{no}"
  check "form picks: no function of leancad is named" ((words.splitOn "eased").length == 1 &&
    ((FormFix.about {} (form none) no).1.splitOn "eased").length == 1) words
  check "form picks: beside other edges there is no button"
    ((FormFix.about {} (form (some false)) no).2.isNone && !no.isEmpty) no
  let grown := why (part.easedOn edges (2 / 5))
  check "form picks: leancad makes the round that grows" grown.isEmpty grown

/-- The checks of this file. -/
def run (check : Check) : IO Unit := do
  reading check
  picking check
  answers check
  redrawn check
  growing check

end LeanTests.FormPicks
