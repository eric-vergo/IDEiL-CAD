/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadColor
import LeanTests.CadViewGpu

/-!
# The pointer, the camera and the messages of a CAD view

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.CadInput.run`).

* The camera: what is under the pointer stays there while the view zooms, the pivot of a turn stays
  where it is on the screen, and a line of sight goes through the place it was made from.
* The layers: the first one that takes a press has every event until the release, also outside the
  picture; a dialog keeps the pointer from all of them; Escape goes down the order. Stand-in layers
  record what they get.
* The colours: each reads on the background of every built-in theme that sets one.
* The requests to the CAD worker and its answers go through JSON and come back the same, and an
  answer with a place outside its lists is refused.
* The names of a scene's faces and edges reach the view.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace LeanTests.CadInput

open Lean (toJson fromJson? ToJson FromJson)
open Ideil.Core Ideil.Term Ideil.UI Ideil.UI.Cad
open Ideil.Engine Ideil.Engine.Protocol
open Ideil.Project.CadWorker (checkLinks checkPicks checkSketch maxPickBytes)
open LeanTests.Support (Check cmd evs)

/-! ## The camera -/

/-- Cameras that differ in target, direction, roll and scale. -/
def cameras : Array Camera :=
  let turned : Camera := ({ target := ⟨3, -2, 5⟩, half := 7 } : Camera).orbit ⟨1, 1, 1⟩ 0.7 (-0.4)
  let far : Camera := { target := ⟨1e6, -1e6, 10⟩, half := 1e-2 }
  #[{}, ({} : Camera).standard .iso, ({} : Camera).standard .top, turned, far.standard .left,
    { turned with half := 1e5 }]

/-- Places of the view, corners and outside among them. -/
def places : Array (Float × Float) := #[(0, 0), (0.5, -0.25), (-1, 1), (1, 1), (1.75, -2)]

/-- Whether two places of a view are the same within `tol` halves of its side. -/
def close (a b : Float × Float) (tol : Float) : Bool :=
  (a.1 - b.1).abs ≤ tol && (a.2 - b.2).abs ≤ tol

/-- The rounding of `project` for the camera `c`, in halves of its side. -/
def slack (c : Camera) : Float := 1e-9 + 1e-15 * V.norm c.target / c.half

/-- The motions of the camera. -/
def camera (check : Check) : IO Unit := do
  for (c, i) in cameras.zipIdx do
    let mut ray := true
    let mut zoom := true
    let mut pan := true
    for (u, v) in places do
      let r := c.ray u v
      let at_ (t : Float) := c.project (V.add r.origin (V.smul (t * c.half) r.dir))
      unless close (at_ 0) (u, v) (slack c) && close (at_ 3) (u, v) (slack c) do ray := false
      unless (c.depth r.origin).abs ≤ slack c * c.half do ray := false
      for k in [0.5, 1.25, 8] do
        let z := c.zoomAt u v k
        unless close (z.project r.origin) (u, v) (8 * slack c) &&
            (z.half * k - c.half).abs ≤ 1e-12 * c.half do zoom := false
      unless close ((c.pan 0.25 (-0.5)).project r.origin) (u + 0.25, v - 0.5) (4 * slack c) do
        pan := false
    check s!"cad input: a line of sight of camera {i} goes through its place" ray ""
    check s!"cad input: what is under the pointer stays there while camera {i} zooms" zoom ""
    check s!"cad input: what is under the pointer moves with it while camera {i} moves" pan ""
    let pivot := (c.ray 0.4 (-0.6)).origin
    let pivot := V.add pivot (V.smul (2 * c.half) c.dir)
    let mut kept := true
    let mut square := true
    for (dx, dy) in [((0.3 : Float), (0 : Float)), (0, 0.2), (-1.1, 0.9), (3, -2)] do
      let o := c.orbit pivot dx dy
      unless close (o.project pivot) (c.project pivot) (64 * slack c) do kept := false
      unless (V.norm o.dir - 1).abs < 1e-12 && (V.norm o.up - 1).abs < 1e-12 &&
          (V.dot o.dir o.up).abs < 1e-12 && o.half == c.half do square := false
    check s!"cad input: the pivot of a turn of camera {i} stays where it is" kept ""
    check s!"cad input: a turn of camera {i} keeps its axes and its scale" square ""
  let c := ({} : Camera).standard .iso
  let nan : Float := 0 / 0
  check "cad input: a motion with no finite result leaves the camera"
    (c.zoomAt 0 0 0 == c && c.zoomAt 0 0 (-1) == c && c.zoomAt 0 0 nan == c &&
      c.zoomAt nan 0 2 == c && c.pan nan 0 == c && c.orbit ⟨nan, 0, 0⟩ 1 1 == c &&
      c.orbit ⟨0, 0, 0⟩ nan 0 == c) ""
  -- The near side of a scene goes with the pointer: right and down for positive angles.
  let front : Camera := {}
  let near : Vec3 := ⟨0, -1, 0⟩
  let (right, _) := (front.orbit ⟨0, 0, 0⟩ 0.1 0).project near
  let (_, down) := (front.orbit ⟨0, 0, 0⟩ 0 0.1).project near
  check "cad input: a turn moves the near side right and down" (right > 0 && down < 0)
    s!"{right}, {down}"
  let dirs := #[StdView.front, .top, .right, .back, .left, .bottom].map (front.standard ·)
  check "cad input: the views from opposite sides look in opposite directions"
    (#[(0, 3), (1, 5), (2, 4)].all fun (a, b) =>
      V.same (V.add dirs[a]!.dir dirs[b]!.dir) ⟨0, 0, 0⟩) ""

/-! ## The layers -/

/-- A runner of commands for the layers that runs none. -/
def noRun (_ : Command) (s : State) : State × Array Cmd := (s, #[])

/-- Stand-in layers: each named one takes what `takes` says, and its answer carries its name, so
that the order and the holder show. Each writes its place to `noneAt` of the view. -/
def stand (takes : Array Layer) : Array LayerHandler :=
  (cadLayers noRun).map fun h =>
    let ok := takes.contains h.layer
    let n := (cadLayers noRun).findIdx (·.layer == h.layer)
    let mark (s : State) : State × Array Cmd :=
      (s.modifyDoc fun d => { d with cad := { d.cad with noneAt := some n } }, #[])
    { layer := h.layer
      mouse := fun s _ _ => if ok then some (mark s) else none
      key := fun s _ => if ok then some (mark s) else none }

/-- The layer whose stand-in got the last event. -/
def got (s : State) : Option Layer := do (← (cadLayers noRun)[(← s.cur.cad.noneAt)]?).layer

/-- `s` with no record of an event. -/
def fresh (s : State) : State :=
  s.modifyDoc fun d => { d with cad := { d.cad with noneAt := none } }

/-- A left button event at the window point `p`. -/
def at_ (kind : MouseKind) (p : Nat × Nat) (button : MouseButton := .left) : Mouse :=
  { kind, button, col := 0, row := 0, pt := some p }

/-- The checks of the dispatcher over the open view `s`. -/
def layers (check : Check) (s : State) : IO Unit := do
  let some r := RunCad.picturePt? (layout s) s.cur.cad
    | check "cad input: the view has a picture" false ""
  let mid := (r.x + r.w / 2, r.y + r.h / 2)
  let out := (0, 0)
  let all := stand #[.ring, .sketch, .camera, .select]
  let two := stand #[.camera, .select]
  let some (held, _) := s.cadPointer noRun (at_ .press mid) two
    | check "cad input: a layer takes a press" false ""
  check "cad input: the first layer that takes a press gets it and holds the pointer"
    (got held == some .camera && held.cur.cad.owner == some .camera &&
      ((s.cadPointer noRun (at_ .press mid) all).map (got ·.1)) == some (some .ring)) ""
  check "cad input: a press outside the picture, or one that no layer takes, is not theirs"
    ((s.cadPointer noRun (at_ .press out) all).isNone &&
      (s.cadPointer noRun (at_ .press mid) (stand #[])).isNone) ""
  -- every event until the release goes to the holder, also outside the picture
  let (s1, r1) := (fresh held).cadOwned noRun (at_ .drag out) all
  let s1 := (r1.map (·.1)).getD s1
  check "cad input: the holder gets a motion outside the picture, before the layers above it"
    (got s1 == some .camera && s1.cur.cad.owner == some .camera) ""
  let (s2, r2) := (fresh s1).cadOwned noRun (at_ .press mid .right) all
  let s2 := (r2.map (·.1)).getD s2
  let (s3, r3) := (fresh s2).cadOwned noRun (at_ .release mid .right) all
  let s3 := (r3.map (·.1)).getD s3
  check "cad input: another button goes to the holder and ends nothing"
    (got s2 == some .camera && got s3 == some .camera && s3.cur.cad.owner == some .camera) ""
  let (s4, r4) := (fresh s3).cadOwned noRun (at_ .release out) all
  let s4 := (r4.map (·.1)).getD s4
  check "cad input: the release goes to the holder and frees the pointer"
    (got s4 == some .camera && s4.cur.cad.owner.isNone &&
      (s4.cadOwned noRun (at_ .drag mid) all).2.isNone) ""
  let (lost, none1) := (fresh held).cadOwned noRun (at_ .drag mid .none) all
  let (again, none2) := (fresh held).cadOwned noRun (at_ .press mid) all
  check "cad input: a motion with no button, or a new press of the same one, ends a lost hold"
    (none1.isNone && lost.cur.cad.owner.isNone && got lost == none &&
      none2.isNone && again.cur.cad.owner.isNone) ""
  -- a dialog, the palette
  let palette := (cmd s .palette).1
  let heldUnder := (cmd held .palette).1
  check "cad input: an overlay keeps the pointer and the keys from every layer"
    (palette.overlay.isSome && (palette.cadPointer noRun (at_ .press mid) all).isNone &&
      (heldUnder.cadOwned noRun (at_ .drag mid) all).2.isNone &&
      (palette.cadLayerKey noRun .esc {} all).isNone && !palette.finePointer mid) ""
  -- Escape
  let esc (takes : Array Layer) : Option Layer := do
    got (← s.cadLayerKey noRun .esc {} (stand takes)).1
  check "cad input: Escape goes to the first layer that takes it"
    (esc #[.ring, .sketch, .camera, .select] == some .ring &&
      esc #[.sketch, .select] == some .sketch && esc #[.select] == some .select &&
      esc #[] == none) ""
  check "cad input: each motion counts over the picture and while a layer holds the pointer"
    (s.finePointer mid && !s.finePointer out && held.finePointer out) ""
  -- the layers as they are: a right click opens the ordinary menu, on its release
  let right (k : MouseKind) : Event := .mouse { at_ k mid .right with
    col := (layout s).text.x + 4, row := (layout s).text.y + 4 }
  let (pressed, _) := update s (right .press)
  let (menu, _) := update pressed (right .release)
  check "cad input: a right click over the picture opens the ordinary menu"
    (pressed.overlay.isNone && pressed.cur.cad.owner == some .ring &&
      (menu.overlay matches some (.contextMenu _)) && menu.cur.cad.owner.isNone) ""
  let (after, cmds) := update s (.mouse { at_ .pinch mid .none with
    col := (layout s).text.x + 4, row := (layout s).text.y + 4 })
  check "cad input: a pinch that no layer takes changes nothing"
    (after.cur.cad.camera == s.cur.cad.camera && cmds.isEmpty) ""
  -- a point goes to the view and back
  let some a := s.cadAt? (layout s) mid.1 mid.2 | check "cad input: a place in the view" false ""
  let some g := RunCad.geom? (layout s) s.cur.cad | check "cad input: a geometry" false ""
  let (x, y) := g.ofView a.u a.v
  check "cad input: a window point goes to the view and back"
    ((x - a.x).abs < 1e-6 && (y - a.y).abs < 1e-6 && a.pt > 0 &&
      a.src == LeanTests.CadView.samplePath) s!"{x}, {y}"
  let turns (c : Command) (v : StdView) : Bool :=
    let want := s.cur.cad.scene.map fun d => (s.cur.cad.camera.standard v).fit d.scene.box
    some (cmd s c).1.cur.cad.camera == want
  check "cad input: CAD: Back View turns the view" (turns .cadBack .back) ""
  check "cad input: CAD: Left View turns the view" (turns .cadLeft .left) ""
  check "cad input: CAD: Bottom View turns the view" (turns .cadBottom .bottom) ""

/-! ## The colours -/

/-- The contrast of two explicit colours, `0` when one is not explicit. -/
def ratio : Ideil.Term.Color → Ideil.Term.Color → Float
  | .rgb r g b, .rgb r' g' b' => Ideil.Core.Color.contrast ⟨r, g, b⟩ ⟨r', g', b'⟩
  | _, _ => 0

/-- The colours on the background of every built-in theme. -/
def colours (check : Check) : IO Unit := do
  let named := #[("fixed", SketchState.color .fixed), ("free", SketchState.color .free),
    ("conflict", SketchState.color .conflict), ("selected", Mark.color .selected),
    ("pointed at", Mark.color .pointed)]
  for p in ThemeSpec.presets do
    let bg := (Theme.ofSpec p {}).editor.bg
    -- a theme that leaves the background to the terminal has no colour to compare with
    unless bg matches .rgb .. do continue
    for (what, c) in named do
      let k := ratio c bg
      check s!"cad input: the colour of what is {what} reads at 3:1 or more in {p.name}"
        (k ≥ 3) s!"{k}"
  let words := #[SketchState.fixed, .free, .conflict].map (·.word)
  check "cad input: each state has a word of its own"
    (words.toList.eraseDups.length == 3 && words.all (!·.isEmpty)) ""
  let sel : Selection := { shown := #[.face 1, .edge 2], pointed := some (.face 1),
                           fromText := #[.face 3, .edge 2] }
  check "cad input: a selected part is not marked twice"
    (sel.marks == #[(.face 1, .selected), (.edge 2, .selected), (.face 3, .pointed)]) ""

/-- The commands of a part of the view that is not complete are out of the palette, and do nothing
in the view `s`. -/
def commands (check : Check) (s : State) : IO Unit := do
  let of (part : Command → Bool) : Array Command := Command.all.filter part
  check "cad input: a command of a part of the view that is not complete is not in the palette"
    ((of (·.isCadSelect)).all (·.hidden != Ready.select) &&
      (of (·.isCadRing)).all (·.hidden != Ready.ring) &&
      (of (·.isCadSketch)).all (·.hidden != Ready.sketch) &&
      (of (·.isCadSelect)).size == 5 && (of (·.isCadRing)).size == 3 &&
      (of (·.isCadSketch)).size == 17 + ConstraintKind.all.size) ""
  let parts := of fun c => (c.isCadSelect || c.isCadRing || c.isCadSketch) && c.hidden
  check "cad input: a command that is not complete changes nothing in the view"
    (parts.all fun c =>
      let (s', cmds) := cmd s c
      cmds.isEmpty && s'.cur.cad.camera == s.cur.cad.camera && s'.cur.cad.pick == s.cur.cad.pick) ""

/-! ## The messages -/

/-- Whether `a` goes through its JSON text and comes back the same. -/
def trip {α : Type} [ToJson α] [FromJson α] [BEq α] (a : α) : Bool :=
  match Lean.Json.parse (toJson a).compress >>= fromJson? with
  | .ok b => a == b
  | .error _ => false

/-- Whether `a` has the same JSON after a trip. -/
def tripText {α : Type} [ToJson α] [FromJson α] (a : α) : Bool :=
  let t := (toJson a).compress
  match (Lean.Json.parse t >>= fromJson? : Except String α) with
  | .ok b => (toJson b).compress == t
  | .error _ => false

/-- The text of the answers below. -/
def text : String := "def a := 1\n#cad a\n"

/-- Links of a scene of two faces. -/
def links : CadLinks :=
  { version := 3, decl := `a, sceneHash := "ab"
    parts := #[{ key := "a", range? := some ⟨⟨0, 4⟩, ⟨0, 5⟩⟩ },
      { key := "a.0", range? := some ⟨⟨9, 0⟩, ⟨9, 1⟩⟩, parent? := some 0 },
      { key := "b", module? := some `Part.B, range? := some ⟨⟨9, 0⟩, ⟨9, 1⟩⟩ }]
    faces := #[#[1, 0], #[2]], made := #[1, 1] }

/-- A definition with one call, whose argument is a call of another feature. -/
def features : Ideil.Core.Cad.Features :=
  let span (a b : Nat) : Ideil.Core.Cad.Span := ⟨⟨0, a⟩, ⟨0, b⟩⟩
  { version := 5
    commands := #[{ span := span 0 10, kind := .feature, name := "a", features := #[0] }]
    features := #[{ decl := `a, name := "a", kind := .solid, doc := "α", span := span 0 10
                    nameSpan? := some (span 4 5), uses := #[0], grade := .partly
                    calls := #[{ operation := "union", callee := "Union.union", span := span 9 10
                                 args := #[{ name := "a", kind := .solid, feature? := some 0
                                             span? := some (span 9 10), text := "1" }] }]
                    theorems := #[{ decl := "t", name := "t", line? := some 0 }] }] }

/-- A sketch of two points, the segment between them and a circle, with one place. -/
def sketch : CadSketchData :=
  let bits (x : Float) : UInt64 := x.toBits
  { version := 3, decl := `a
    entities := #[{ kind := .point, name := "p", var := "a", state := .fixed },
      { kind := .point, name := "q" },
      { kind := .segment, name := "s", points := #[0, 1], state := .conflict },
      { kind := .circle, name := "c", points := #[0], range? := some ⟨⟨7, 0⟩, ⟨8, 0⟩⟩,
        construction := true, marked? := some ⟨⟨0, 0⟩, ⟨7, 0⟩⟩ }]
    constraints := #[{ text := "p is fixed", entities := #[0], repeats := true
                       dimension? := some ⟨⟨0, 9⟩, ⟨0, 10⟩⟩ }]
    places := #[{ point := 1, x? := some ⟨⟨0, 9⟩, ⟨0, 10⟩⟩, y? := some ⟨⟨7, 0⟩, ⟨7, 1⟩⟩ }]
    values := #[bits 0, bits 0.5, bits (-1), bits 1e300, bits 2], freedom := 3
    refusal := "no", insert? := some (1, 1, 2), outlines := #[#[(3, true)]] }

/-- The picks of a part with two edges and a face, every field filled. -/
def picks : Ideil.Core.Cad.PartPicks where
  edges := #[
    { pick := { text := ".edge \"a.top\" \"a.right\"" }, chain := #[1]
      heading := { numbers := #["0", "-1", "0"] } },
    { pick := { why := "two edges have these names" }
      group := { text := ".edge \"a.top\" \"a.side\" (count := 2)", edges := #[0, 1] } }]
  faces := #[{ pick := { text := ".face \"a.top\"" }
               around := #[{ text := ".around \"a.top\" 2", edges := #[0, 1] }]
               heading := { numbers := #["0", "0", "1"], level := "3/2" } }]

/-- The requests and the answers, and the checks of an answer's places. -/
def messages (check : Check) : IO Unit := do
  let v : UInt64 := (0.1 : Float).toBits
  let reqs : Array Req := #[.cadScene 1 `a "/tmp/x" 40, .cadLinks 2 `a "ab", .cadSketch 3 `a.b,
    .cadDrag 4 `a 3 7 1 v 0xFFFFFFFFFFFFFFFF, .cadFeatures 5, .cadState 6 `a.b,
    .cadPicks 7 `a.b]
  for (r, i) in reqs.zipIdx do
    check s!"cad input: request {i} to the CAD worker comes back the same" (tripText r)
      (toJson r).compress
  check "cad input: links and a sketch come back the same" (trip links && trip sketch) ""
  let resps : Array Resp := #[.cadLinks links, .cadSketch sketch, .cadDrag 7 #[v] "note",
    .cadFeatures features, .cadState 6 `a.b (.refused "too large" "filleted" (some `a)),
    .cadState 6 `a (.built .rounded #["x"]), .cadPicks 7 `a.b picks]
  for (r, i) in resps.zipIdx do
    check s!"cad input: answer {i} of the CAD worker comes back the same" (tripText r) ""
  let one (f : Ideil.Core.Cad.EdgeWay → Ideil.Core.Cad.EdgeWay) : Ideil.Core.Cad.PartPicks :=
    { picks with edges := picks.edges.modify 0 f }
  check "cad input: a pick of an edge that is not there is refused, and a long one is no pick"
    ((checkPicks picks).toOption == some picks &&
      (checkPicks (one ({ · with chain := #[2] }))).toOption.isNone &&
      match checkPicks (one ({ · with pick.text := "".pushn 'x' (maxPickBytes + 1) })) with
        | .ok x => x.edges[0]?.any fun e => e.pick.text.isEmpty && !e.pick.why.isEmpty
        | .error _ => false) ""
  -- the places of an answer
  let ok := checkLinks text links
  check "cad input: a range outside the text is dropped, and one of another module kept"
    (match ok with
      | .ok l => l.parts.map (·.range?.isSome) == #[true, false, true] && l.faces == links.faces
      | .error _ => false) ""
  let bad (l : CadLinks) : Bool := (checkLinks text l).toOption.isNone
  check "cad input: links with a place outside their lists, or too many, are refused"
    (bad { links with faces := #[#[3]] } &&
      bad { links with parts := links.parts.map ({ · with parent? := some 2 }) } &&
      bad { links with faces := #[Array.replicate (maxLinksPerFace + 1) 0] } &&
      bad { links with parts := Array.replicate (maxLinkParts + 1) { key := "a" } }) ""
  check "cad input: a sketch keeps its parts and only the ranges of the text"
    (match checkSketch text sketch with
      | .ok d => d.entities.all (fun e => e.range?.isNone && e.marked?.isNone) &&
        d.outlines == sketch.outlines && d.values == sketch.values &&
        d.constraints.all (·.dimension?.isSome) &&
        d.places.all (fun p => p.x?.isSome && p.y?.isNone) && d.insert? == sketch.insert?
      | .error _ => false) ""
  let bad (d : CadSketchData) : Bool := (checkSketch text d).toOption.isNone
  let more (e : CadSketchEntity) : CadSketchData :=
    { sketch with entities := sketch.entities.push e }
  check "cad input: a sketch with a wrong place, count or number is refused"
    (bad { sketch with values := sketch.values.pop } &&
      bad { sketch with values := sketch.values.set! 0 (0 / 0 : Float).toBits } &&
      bad { sketch with constraints := #[{ entities := #[4] }] } &&
      bad { sketch with outlines := #[#[(4, true)]] } &&
      bad { sketch with outlines := #[#[(0, true)]] } &&
      bad { sketch with outlines := Array.replicate 5 #[(3, true)] } &&
      bad { sketch with places := #[{ point := 2 }] } &&
      bad { sketch with places := #[{ point := 9 }] } &&
      bad (more { kind := .segment, points := #[0, 2] }) &&
      bad (more { kind := .arc, points := #[0] })) ""

/-! ## The names of a scene -/

/-- The parts of the recorded plate as the view gets them, and texts made safe to show. -/
def parts (check : Check) : IO Unit := do
  let bytes ← IO.FS.readBinFile LeanTests.CadViewGpu.platePath
  let .ok scene := CadView.Scene.decode bytes | check "cad input: the plate reads" false ""
  let faces := scene.faces.set! 0 { scene.faces[0]! with tags := #["base", "a\x1b[2J"] }
  let shape := App.Cad.shapeOf { scene with faces }
  check "cad input: each face of the plate has its kind, and its triangles one after the other"
    (shape.faces.size == scene.faces.size && shape.faces.all (!·.surface.isEmpty) &&
      (shape.faces.foldl (fun n f => if f.firstTri == n then n + f.triCount else 0) 0) * 3 ==
        shape.tris.size) ""
  check "cad input: each edge of the plate names two faces and the place among theirs"
    (shape.edgeParts.size == scene.edges.size && shape.edgeParts.all fun e =>
      e.faces.size == 2 && e.faces.all (· < shape.faces.size) && e.steady) ""
  check "cad input: a name reaches the view without a control character"
    (shape.faces[0]!.tags[0]? == some "base" &&
      shape.faces[0]!.tags.all (·.all fun c => c.toNat ≥ 0x20 && c.toNat != 0x7F))
    s!"{shape.faces[0]!.tags}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  camera check
  colours check
  messages check
  parts check
  LeanTests.CadView.withSceneFolder check do
    let w ← LeanTests.CadView.Worker.new
    let sh ← LeanTests.CadView.opened w
    layers check sh.st
    commands check sh.st
    App.Cad.closeAll sh

end LeanTests.CadInput
