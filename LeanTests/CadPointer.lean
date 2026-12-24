/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.CadView
import LeanTests.Support.CadModel

/-!
# The pointer in a CAD view, as a user moves it

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.CadPointer.run`). A user has
a plate with two holes open in the editor and its CAD view beside. The mouse and trackpad events go
through `update` at window points, and the checks read the camera, the selection, the view's words
and the composed frame. The scene and the links are those of `Support.CadModel`, put in the place of
the worker's answers.

* a middle drag turns about the point under the pointer, also when it leaves the view and ends
  outside; with Shift it moves the solid by the pointer's way;
* the wheel and a pinch keep the point under the pointer; two fingers turn, and with Shift move;
  what the system sends after the fingers are lifted does nothing;
* pointing lights a part and names it; a click selects, Shift adds and takes away, a click beside
  the solid clears, and a drag selects nothing; the next part behind; the keys;
* the source of the selection is marked in the text and brought into view, the text cursor stays;
  Reveal Source moves it; the cursor in a hole's source lights its wall;
* an edit: nothing is marked in the text while the view is out of date; the selected wall is found
  in the new solid; the hole deleted, the view says what became of it;
* the view says "Approximate" all the time.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace LeanTests.CadPointer

open Ideil.Core Ideil.Term Ideil.UI
open LeanTests.CadView (Worker opened settle pane? frame shows samplePath start pump opener)
open LeanTests.Support (Check cmd evs keys)
open LeanTests.Support.CadModel

/-- The pane of the view. -/
def pane (s : State) : Cad.Pane := (pane? s).getD {}

/-- The state with `f` for its CAD view in the focus. -/
def inView (s : State) (f : State → State) : State :=
  if s.cur.kind.isCad then f s else (f s.swapped).swapped

/-- The window point of the place `(u, v)` of the view. -/
def pointAt (s : State) (u v : Float) : Nat × Nat :=
  let s := if s.cur.kind.isCad then s else s.swapped
  match RunCad.geom? (layout s) s.cur.cad with
  | some g => let (x, y) := g.ofView u v; (LeanTests.CadView.rnd x, LeanTests.CadView.rnd y)
  | none => (0, 0)

/-- The window point where the point `p` of the solid is seen. -/
def seenAt (s : State) (p : Cad.Vec3) : Nat × Nat :=
  let (u, v) := (pane s).camera.project p
  pointAt s u v

/-- The mouse event `m` at the window point `(x, y)`, with the cell under it as the window gives it.
-/
def at_ (s : State) (m : Mouse) (p : Nat × Nat) : Event :=
  let (col, row) := match (layout s).px with
    | some px => px.bandCell p.1 p.2
    | none => (0, 0)
  .mouse { m with col, row, pt := some p }

/-- `s` after the mouse events `ms`, each at its window point. -/
def mice (s : State) (ms : List (Mouse × (Nat × Nat))) : State :=
  ms.foldl (fun s (m, p) => settle (evs s [at_ s m p]).1) s

/-- An event of `kind` with `button` and, with `shift`, the Shift key held. -/
def ev (kind : MouseKind) (button : MouseButton := .none) (shift := false) : Mouse :=
  { kind, button, col := 0, row := 0, mods := { shift } }

/-- The pointer moved to `p` with no button held. -/
def point (s : State) (p : Nat × Nat) : State := mice s [(ev .drag, p)]

/-- A left click at `p`. -/
def click (s : State) (p : Nat × Nat) (shift := false) : State :=
  mice s [(ev .drag, p), (ev .press .left shift, p), (ev .release .left shift, p)]

/-- `s` with the scene of `m` shown and its links known, as the worker's answers put them there. -/
def shown (s : State) (m : Model) : State :=
  match m.shape with
  | .error _ => s
  | .ok sh =>
    let s := s.modifyCad samplePath fun p =>
      let id := p.scenes + 1
      let decl := p.pick.getD `plate
      let p := { p with
        scene := some { id, version := p.version, decl, scene := sh }, scenes := id, pick :=
            some decl,
        links := some (m.links sh), sel := p.sel.follow sh none false, picture := none }
      (if p.fitted && id > 2 then p else
        { p with camera := p.camera.fit sh.box, fitted := true }).refreshOverlay
    settle (evs s [.tick s.nowMs]).1

/-- The text `t` in the editor of the document, as an edit leaves it, and the view on its version.
-/
def edited (s : State) (t : String) : State :=
  let put (g : State) : State := g.modifyDoc fun d =>
    if d.kind == .text then { d with buf := (Buffer.ofString t).setCursor d.buf.cur, editGen :=
        d.editGen + 1 }
    else d
  if s.cur.kind == .text then put s else (put s.swapped).swapped

/-- The names of the parts lit or selected. -/
def names (s : State) (ps : Array Cad.Part) : Array String :=
  match (pane s).shownScene? with
  | some sc => ps.map sc.scene.partName
  | none => #[]

/-- The distance of two window points. -/
def apart (a b : Nat × Nat) : Nat :=
  ((a.1 : Int) - b.1).natAbs + ((a.2 : Int) - b.2).natAbs

/-- True when the camera has no roll: its right is level. -/
def level (c : Cad.Camera) : Bool := c.right.z.abs < 1e-9 && c.valid

/-! ## The checks -/

/-- The camera by the mouse and the trackpad. -/
def camera (check : Check) (s : State) : IO Unit := do
  let s := (s.modifyCad samplePath fun p =>
    { p with camera := (p.camera.standard .iso).fit ((p.shownScene?.map (·.scene.box)).getD {}) })
  let cam (s : State) : Cad.Camera := (pane s).camera
  let corner : Cad.Vec3 := ⟨4, 0, 0.5⟩
  let p := seenAt s corner
  let q := (p.1 + 60, p.2 + 25)
  let mid := ev .drag .middle
  let turned := mice s [(ev .press .middle, p), (mid, (p.1 + 20, p.2 + 5)), (mid, q)]
  check "cad pointer: a middle drag turns about the point under the pointer, without roll"
    ((cam turned).dir.x != (cam s).dir.x && apart (seenAt turned corner) p ≤ 2 &&
        level (cam turned))
    s!"{seenAt turned corner} from {p}"
  -- the near side goes with the pointer: a drag to the right turns the front of the solid right
  check "cad pointer: the solid turns with the pointer"
    (((cam turned).project (Cad.V.sub corner (cam s).dir)).1 > ((cam turned).project corner).1)
    s!"{repr (cam turned)}"
  let out := mice turned [(mid, (30, 300)), (mid, (30, 860))]
  check "cad pointer: the drag goes on outside the view"
    ((cam out).dir.x != (cam turned).dir.x && level (cam out) && (pane out).owner == some .camera)
        ""
  let ended := mice out [(ev .release .middle, (30, 860)), (ev .drag, (300, 300)),
      (ev .drag, (500, 320))]
  check "cad pointer: the release outside ends it"
    (cam ended == cam out && (pane ended).owner.isNone && (pane ended).sel.hold.isNone) ""
  let c0 := (cam s)
  let panned := mice s [(ev .press .middle true, p), (ev .drag .middle true, (p.1 + 40, p.2 - 30)),
    (ev .release .middle true, (p.1 + 40, p.2 - 30))]
  check "cad pointer: Shift with the middle button moves the solid with the pointer"
    (apart (seenAt panned corner) (p.1 + 40, p.2 - 30) ≤ 2 && (cam panned).half == c0.half &&
      Cad.V.same (cam panned).dir c0.dir) s!"{seenAt panned corner} from {p}"
  let wheel (k : MouseKind) (amount := 100) : Mouse := { ev k with amount }
  let inwards := mice s [(wheel .wheelUp, p), (wheel .wheelUp, p)]
  let back := mice inwards [(wheel .wheelDown 200, p)]
  check "cad pointer: the wheel zooms at the pointer, and back"
    ((cam inwards).half < 0.8 * c0.half && apart (seenAt inwards corner) p ≤ 2 &&
      ((cam back).half - c0.half).abs < 1e-9 * c0.half) s!"{(cam inwards).half} of {c0.half}"
  let far := mice s ((List.replicate 200 (wheel .wheelDown 1000, p)))
  let close := mice s ((List.replicate 200 (wheel .wheelUp 1000, p)))
  check "cad pointer: a zoom ends before the solid is lost, both ways"
    ((cam far).valid && (cam close).valid && (cam far).half ≤ 5000 && (cam close).half ≥ 0.001)
    s!"{(cam far).half} {(cam close).half}"
  let two (phase : ScrollPhase) (dx dy : Int) (shift := false) : Mouse :=
    { ev .wheelDown (shift := shift) with precise := true, phase, dx, dy, amount := 40 }
  let fingers := mice s [(two .began 0 0, p), (two .changed 3000 1000, p),
      (two .changed 3000 1000, p)]
  check "cad pointer: two fingers turn about the point under the pointer and do not zoom"
    ((cam fingers).half == c0.half && (cam fingers).dir.x != c0.dir.x && level (cam fingers) &&
      apart (seenAt fingers corner) p ≤ 2) ""
  let lifted := mice fingers [(two .ended 0 0, p), (two .momentum 9000 9000, p),
      (two .momentum 900 0, p)]
  check "cad pointer: the solid stops when the fingers are lifted"
    (cam lifted == cam fingers && (pane lifted).sel.hold.isNone) ""
  let slid := mice s [(two .began 0 0 true, p), (two .changed 4000 (-3000) true, p)]
  check "cad pointer: two fingers with Shift move the solid"
    (apart (seenAt slid corner) (p.1 + 40, p.2 - 30) ≤ 2 && (cam slid).half == c0.half)
    s!"{seenAt slid corner} from {p}"
  let pinched := mice s [({ ev .pinch with magnify := 250000, phase := .changed }, p)]
  check "cad pointer: a pinch zooms at the pointer"
    (((cam pinched).half * 1.25 - c0.half).abs < 1e-9 && apart (seenAt pinched corner) p ≤ 2) ""
  let byKeys := settle (keys s [.char '1', .right, .up, .char '+']).1
  check "cad pointer: the keys turn and zoom"
    (level (cam byKeys) && (cam byKeys).half < c0.half && (cam byKeys).dir.z != 0) ""
  let views := ['1', '2', '3', '4', '5', '6', '7'].map fun k =>
    let d := (cam (settle (keys s [.char k]).1)).dir
    (Cad.roundInt d.x, Cad.roundInt d.y, Cad.roundInt d.z)
  check "cad pointer: the keys 1 to 7 give seven views" (views.eraseDups.length == 7) s!"{views}"

/-- Pointing, clicking and the source. -/
def select (check : Check) (s : State) (m : Model) : IO Unit := do
  let s := settle (evs (cmd s .cadTop).1 []).1
  let sel (s : State) : Cad.Selection := (pane s).sel
  let some sc := (pane s).shownScene? | check "cad pointer: the scene is shown" false ""
  let sh := sc.scene
  let top := (planeTo sh ⟨0, 0, 1⟩).map Cad.Part.face
  let wall (sh : Ideil.UI.Cad.Shape) (x : Nat) := (bore sh x).map Cad.Part.face
  let (onTop, inHole, beside) :=
      (seenAt s ⟨2, 1, 0.5⟩, seenAt s ⟨1, 1, 0.5⟩, seenAt s ⟨2, 2.6, 0.5⟩)
  let rim := seenAt s ⟨1.25, 1, 0.5⟩
  let p := point s onTop
  check "cad pointer: the face under the pointer is lit and named"
    ((sel p).pointed.toArray == top && (sel p).shown.isEmpty &&
      ((pane p).partText?.any fun t => t == "Pointing at: plane.") && shows (frame p)
          "Pointing at: plane")
    s!"{repr (sel p).pointed} {(pane p).partText?}"
  let beside? : ChromeOp → Bool := fun
    | .text x y t .. => t == "plane" && apart (x, y) onTop < 80
    | _ => false
  check "cad pointer: the name is beside the pointer" ((frame p).chrome.any beside?) ""
  let tip := sel (point p rim)
  check "cad pointer: the edge of the hole is lit, and its words name its faces"
    ((names p tip.pointed.toArray).any fun t =>
      t == "edge between bore and plane" || t == "edge between plane and bore")
    s!"{names p tip.pointed.toArray}"
  check "cad pointer: nothing is lit beside the solid, in a hole, or off the view"
    ((sel (point p beside)).pointed.isNone && (sel (point p inHole)).pointed.isNone &&
      (sel (point p (30, 400))).pointed.isNone) ""
  let c := click s onTop
  check "cad pointer: a click selects the face" ((sel c).shown == top && (sel c).picked.size == 1)
      ""
  check "cad pointer: the selected face is filled over the picture of the CPU, around the holes"
    ((pane c).gpuWanted || (!(sel c).fill.runs.isEmpty &&
      (sel c).fill.runs.any (fun r => (sel c).fill.runs.any fun r' => r'.2.1 == r.2.1 &&
          r'.2.2.1 != r.2.2.1)))
    s!"{(sel c).fill.runs.size} runs"
  let both := click c rim (shift := true)
  check "cad pointer: Shift adds a part" ((sel both).shown.size == 2) s!"{repr (sel both).shown}"
  check "cad pointer: Shift takes it away again" ((sel (click both rim (shift :=
      true))).shown == top) ""
  check "cad pointer: Shift beside the solid changes nothing"
    ((sel (click both beside (shift := true))).shown.size == 2) ""
  check "cad pointer: a click beside the solid clears"
    ((sel (click both beside)).shown.isEmpty && (sel (click both beside)).picked.isEmpty) ""
  let dragged := mice both [(ev .press .left, beside), (ev .drag .left, onTop),
      (ev .release .left, onTop)]
  check "cad pointer: a drag of the left button selects nothing and clears nothing"
    ((sel dragged).shown.size == 2 && (pane dragged).owner.isNone) ""
  let next := settle (keys c [.char 'n']).1
  let bottom := (planeTo sh ⟨0, 0, -1⟩).map Cad.Part.face
  check "cad pointer: n goes to the face behind, and round again"
    ((sel next).shown == bottom && (sel (settle (keys next [.char 'n']).1)).shown == top)
    s!"{names s (sel next).shown}"
  check "cad pointer: Escape clears the selection and leaves the view open"
    (let e := settle (keys c [.esc]).1; e.cur.kind.isCad && (sel e).shown.isEmpty) ""
  let fitted := settle (keys (click s rim) [.char 'F']).1
  check "cad pointer: F frames the selection" ((pane fitted).camera.half < 0.5)
      s!"{(pane fitted).camera.half}"
  -- the source
  let iso := settle (cmd s .cadIso).1
  -- the inside of the hole at 1, seen through its mouth on the far side
  let dir := (pane iso).camera.dir
  let flat := Cad.V.unit ⟨dir.x, dir.y, 0⟩
  let w := click iso (seenAt iso ⟨1 + 0.25 * flat.x, 1 + 0.25 * flat.y, 0.42⟩)
  check "cad pointer: the wall of the hole is selected and named"
    ((sel w).shown == wall sh 1 && names w (sel w).shown == #["bore (cylinder)"])
    s!"{names w (sel w).shown}"
  let line := m.holeLine 0
  let want := (⟨line, 4⟩, ⟨line, 4 + (Model.holeText m.holes[0]!).length⟩)
  check "cad pointer: the words say which line made it"
    ((pane w).partText?.any fun t => (t.splitOn s!"made by line {line + 1}").length == 2)
    s!"{(pane w).partText?}"
  check "cad pointer: its source is marked in the text"
    (w.cadSpans samplePath == #[want]) s!"{repr (w.cadSpans samplePath)}"
  check "cad pointer: the marked text has a background of its own on screen"
    (let bg := Cad.sourceBg w.theme
      let scr := frame w
      (List.range scr.rows).any fun r => (List.range scr.cols).any fun c =>
          (scr.get c r).style.bg == bg)
    ""
  let away := (w.swapped.setScrollLine 6).swapped
  let shownThere := settle (away.cadShowSource samplePath)
  check "cad pointer: selecting brings the source into view and leaves the text cursor"
    (shownThere.swapped.buf.cur == w.swapped.buf.cur && shownThere.swapped.scrollLine ≤ line) ""
  let r := settle (cmd w .cadRevealSource).1
  check "cad pointer: Reveal Source puts the text cursor there"
    (r.cur.kind == .text && r.buf.cur == ⟨line, 4⟩ && r.focus == .editor) s!"{repr r.buf.cur}"
  -- from the text to the solid
  let t := settle ((settle (keys r [.down, .right, .right]).1))
  check "cad pointer: the cursor in the source of the other hole lights its wall"
    ((sel t).fromText == wall sh 3 && (sel t).shown == wall sh 1) s!"{names t (sel t).fromText}"
  let i := settle (cmd t .cadRevealInView).1
  check "cad pointer: Reveal in View selects it" ((sel i).shown == wall sh 3)
      s!"{names i (sel i).shown}"
  check "cad pointer: the view says that it is approximate"
    ([s, p, c, w, r, t].all fun s => shows (frame s) "Approximate:") ""
  -- an edit
  let wide : Model := { m with length := 6 }
  let e := edited w wide.text
  let e := settle (evs e [.tick e.nowMs]).1
  check "cad pointer: out of date, no text is marked" ((pane e).outOfDate &&
      (e.cadSpans samplePath).isEmpty) ""
  let e := settle (evs e [.tick (e.nowMs + 5000)]).1
  let n := shown e wide
  let sh' := ((pane n).shownScene?.map (·.scene)).getD {}
  check "cad pointer: after the edit the same wall is selected and its source is marked again"
    ((sel n).shown == wall sh' 1 && (sel n).note.isEmpty && (n.cadSpans samplePath).size == 1)
    s!"{names n (sel n).shown} {(sel n).note} v{(pane n).version}"
  let less : Model := { wide with holes := wide.holes.extract 1 }
  let g := edited n less.text
  let g := settle (evs g [.tick g.nowMs]).1
  let g := shown (settle (evs g [.tick (g.nowMs + 5000)]).1) less
  check "cad pointer: the hole deleted, nothing is selected and the view says why"
    ((sel g).shown.isEmpty && ((pane g).partText?.any fun t =>
        (t.splitOn "no longer selected").length == 2))
    s!"{names g (sel g).shown} {(pane g).partText?}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := LeanTests.CadView.withSceneFolder check do
  let m : Model := { holes := #[{ x := 1, name := "bore" }, { x := 3, name := "bore" }] }
  let w ← Worker.new
  let s := settle (cmd (start m.text) .cadViewSide).1
  let sh ← pump { st := s, cadOpen? := some (opener w) }
  let s := shown sh.st m
  check "cad pointer: the view shows the plate"
    ((pane s).shownScene?.any (·.scene.faces.size == 8) && s.cur.kind.isCad) ""
  camera check s
  select check s m
  App.Cad.closeAll sh

end LeanTests.CadPointer
