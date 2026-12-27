/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.CadDrawn
import Ideil.UI.Update

/-! # Framing a growing part and a preview -/

namespace LeanTests.CadFit

open Ideil.UI

private def src : System.FilePath := "/work/Part.lean"

private def start (layout : Bool) : State :=
  let doc : EditorDoc := { uid := 7, doc := { path := src } }
  let s : State := { docs := #[doc, (State.newCadView doc).withUid 8], active := 1 }
  let s := if layout then s.enterCadLayout else s
  s.modifyCad src fun p => { p with
    sid := 4, listed := some 1, pick := some `part
    solids := #[{ decl := `part }], inLayout := layout }

private def cap : Cad.Box := ⟨⟨-4, -4, 24⟩, ⟨4, 4, 26⟩⟩
private def middle : Cad.Box := ⟨⟨-12, -12, 0⟩, ⟨12, 12, 26⟩⟩
private def cube : Cad.Box := ⟨⟨-26, -26, -26⟩, ⟨26, 26, 26⟩⟩
private def patternBox : Cad.Box := ⟨⟨-40, -40, -1⟩, ⟨40, 40, 9⟩⟩

/-- A triangle for each body that has arrived, followed by any pending bodies. -/
private def shape (b : Cad.Box) (left : Nat) (earlier : Array Cad.Box := #[]) : Cad.Shape :=
  let boxes := earlier.push b
  let done := boxes.mapIdx fun i x =>
    ({ name := s!"body{i}", box? := some x, firstTri := i, drawTri := i, triCount := 1 } :
      Cad.BodyPart)
  let rest := (Array.range left).map fun i =>
    ({ name := s!"body{done.size + i}", state := .coming } : Cad.BodyPart)
  let verts := boxes.flatMap fun x =>
    #[x.lo.x, x.lo.y, x.lo.z, 0, 0, 1, x.hi.x, x.lo.y, x.lo.z, 0, 0, 1,
      x.hi.x, x.hi.y, x.hi.z, 0, 0, 1]
  { box := b, bodies := done ++ rest, verts := ⟨verts⟩
    tris := (Array.range (3 * boxes.size)).map Nat.toUInt32 }

private def scene (s : State) (n : Nat) (b : Cad.Box) (left : Nat := 0)
    (earlier : Array Cad.Box := #[]) : State :=
  let s := s.modifyCad src fun p => { p with asking := some n }
  let msg : Cad.SceneMsg := { scene := shape b left earlier }
  (s.updateCore (.app (.cadSceneRead src 4 n 1 `part msg))).1

private def preview (s : State) (n : Nat) (b : Cad.Box) (left : Nat := 0) : State :=
  let t := s.trial?.getD { src }
  let s := { s with trial? := some { t with stage := .shape, sid := 9, asking := some n } }
  (s.updateCore (.app (.cadSceneRead src 9 n 1 `pattern { scene := shape b left }))).1

/-- Inspect all eight projected corners independently of the fitting decision. -/
private def inside (c : Cad.Camera) (b : Cad.Box) : Bool :=
  c.half.isFinite && c.half > 0 && (Cad.Camera.corners b).all fun v =>
    let (x, y) := c.project v
    x.abs ≤ 1 && y.abs ≤ 1

private def covers (s : State) (b : Cad.Box) : Bool := inside s.cur.cad.camera b

private def command (s : State) (c : Command) : State := (c.run s).1

private def stable (s t : State) : Bool := s.cur.cad.camera == t.cur.cad.camera

/-- Check projection in every standard direction and a box whose centre overflows. -/
private def directions (cam : Cad.Camera) : Array (String × Bool) :=
  let big := Float.ofBits 0x7fefffffffffffff
  let overflow : Cad.Box := ⟨⟨big, 0, 0⟩, ⟨big, 1, 1⟩⟩
  let views := #[Cad.StdView.front, .top, .right, .iso, .back, .left, .bottom]
  #[("all standard views fit", views.all fun v =>
      ((cam.standard v).fit? patternBox).any fun c => inside c patternBox),
    ("overflow keeps the camera", (cam.fit? overflow).isNone && cam.fit overflow == cam)]

/-- The same scene messages and commands for an ordinary CAD view and a layout picture. -/
def casesFor (layout : Bool) : Array (String × Bool) := Id.run do
  let first := scene (start layout) 1 cap 4
  let more := scene first 2 middle 3 #[cap]
  let last := scene more 3 cube 0 #[cap, middle, ⟨⟨6, 0, 0⟩, ⟨10, 3, 4⟩⟩,
    ⟨⟨10, 0, 0⟩, ⟨14, 3, 4⟩⟩]
  let zoom := command first .cadZoomIn
  let early := zoom.modifyCad src fun p => { p with fitted := false }
  let small := scene (start layout) 1 cap
  let trial := preview small 2 patternBox
  let manually := command trial .cadZoomIn
  let closed := ({ manually with trial? := none } : State).afterPreview manually
  let autoClosed := ({ trial with trial? := none } : State).afterPreview trial
  let draft := preview first 3 cap 4
  let part := zoom.cadShowPart src (some `step)
  let back := part.cadShowPart src none
  let ask := zoom.modifyCad src fun p => { p with asking := some 4 }
  let edited := (ask.cadListedMsg src 4 4 1 #[{ decl := `newStep }]).1
  let multi := zoom.modifyCad src fun p => { p with solids := p.solids.push { decl := `other } }
  let other := (multi.cadPick 1).1
  let mid := preview draft 4 middle 2
  let stopped := command more .cadStop
  let partialZoom := command more .cadZoomIn
  let hidden := #["body1", "body2", "body3", "body4"]
  let justCap := last.modifyCad src (·.withHidden hidden)
  let whole := justCap.modifyCad src (·.withHidden #[])
  let lastZoom := command last .cadZoomIn
  let mut checks := directions first.cur.cad.camera ++ #[
    ("first body visible", covers first cap && !covers first cube),
    ("no intervening jump", stable first more && more.cur.cad.scenes == 2),
    ("all bodies in view", covers last cube && last.cur.cad.scenes == 3 &&
      last.cur.cad.meshScene?.any (·.scene.bodies.size == 5)),
    ("a new whole scene fits again", covers (scene small 2 cube) cube),
    ("stop frames all available bodies", stopped.cur.cad.halted?.isSome && covers stopped middle),
    ("stop keeps a manual zoom", stable partialZoom (command partialZoom .cadStop)),
    ("hiding and revealing reframe", stable small justCap && stable whole last),
    ("hiding respects a manual zoom",
      stable lastZoom (lastZoom.modifyCad src (·.withHidden hidden))),
    ("user zoom wins", !stable zoom first && zoom.cur.cad.manualFrame &&
      stable zoom (scene zoom 3 cube)),
    ("manual frame before the first fit wins", stable early (scene early 3 cube)),
    ("the preview is drawn", (trial.cadDrawn trial.cur.cad).scene.any (·.decl == `pattern)),
    ("a larger preview fits", covers trial patternBox),
    ("same part keeps zoom across steps", part.cur.cad.pick == some `step &&
      part.cur.cad.manualFrame && back.cur.cad.manualFrame && stable zoom part && stable zoom back),
    ("a new list keeps zoom after editing", edited.cur.cad.pick == some `newStep &&
      edited.cur.cad.manualFrame && stable zoom edited),
    ("another solid starts a new fit", other.cur.cad.pick == some `other &&
      !other.cur.cad.manualFrame && !other.cur.cad.fitted),
    ("opening a preview keeps the zoom", stable zoom (preview zoom 3 patternBox)),
    ("the preview holds, then fits", stable draft mid && covers (preview mid 5 cube) cube),
    ("a document answer behind a preview keeps its camera", stable trial (scene trial 3 cap)),
    ("closing a preview keeps the zoom", stable manually closed && closed.cur.cad.manualFrame),
    ("closing an automatic preview fits the document", stable small autoClosed),
    ("a user zoom during preview stands", !stable manually trial &&
      stable manually (preview manually 3 cube))]
  for (c, v) in #[(Command.cadFit, Cad.StdView.front), (.cadIso, .iso),
      (.cadFront, .front), (.cadTop, .top)] do
    let framed := command manually c
    let expected := (manually.cur.cad.camera.standard v).dir
    checks := checks.push (s!"{c.title} frames the entire preview", covers framed patternBox &&
      Cad.V.same expected framed.cur.cad.camera.dir && !framed.cur.cad.manualFrame)
    if layout then
      let routed := command manually.swapped c
      checks := checks.push (s!"{c.title} with the text column focused", routed.cur.uid == 7 &&
        routed.otherCur?.any fun d => d.uid == 8 && inside d.cad.camera patternBox &&
          Cad.V.same expected d.cad.camera.dir)
    checks := checks.push (s!"{c.title} frames the document", covers (command zoom c) cap)
  return checks

end LeanTests.CadFit
