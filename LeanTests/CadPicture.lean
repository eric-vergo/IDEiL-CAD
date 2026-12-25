/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.VM.Hit
import LeanTests.CadViewGpu

/-!
# The picture of the CAD layout

What the picture has only in the CAD layout: the grid of the ground under the part, the sign of the
axes and the buttons in the corner; and the light, which gives each side of a block a brightness of
its own. The picture is that of the recorded plate, sent to the stub of the GPU; the buttons are
pressed with the mouse.
-/

namespace LeanTests.CadPicture

open Ideil.Core Ideil.Term Ideil.UI IdeilGui IdeilGui.Pass3D IdeilGui.Pass3DCamera
open LeanTests.Support (Check cmd)
open LeanTests.CadView (opened pump settle pane? frame)
open LeanTests.CadViewGpu (openedWith newStub gpuFrame draws platePath)

/-- The step of the grid and the plane that it lies on. -/
def grid (check : Check) : IO Unit := do
  for (size, step) in [(8.0, 1.0), (9.0, 2.0), (16.0, 2.0), (30.0, 5.0), (41.0, 10.0),
      (0.4, 0.05), (4000.0, 500.0)] do
    let got := CadGpu.groundStep size
    check s!"cad picture: the step of the grid under a part {size} wide is {step}"
      ((got - step).abs < step * 1e-9) s!"{got}"
  let b : Bounds := ⟨⟨-3, 1, 2⟩, ⟨5, 4, 9⟩⟩
  match CadGpu.groundOf b with
  | none => check "cad picture: a part has a grid" false ""
  | some (box, lines) =>
    check "cad picture: the grid lies on the plane of the lowest point and is wider than the part"
      (lines.all (fun l => l.size == 6 && l[2]! == 2 && l[5]! == 2) && box.lo.z == 2 &&
        box.hi.z == 2 && box.lo.x < -3 && box.lo.y < 1 && box.hi.x > 5 && box.hi.y > 4)
      s!"{lines.size} lines"
    check "cad picture: the lines of the grid are at the multiples of its step"
      (lines.size == 15 + 10 && lines.any (fun l => l[0]! == 0 && l[3]! == 0)) s!"{lines.size}"
  for (what, b) in [("a point", (⟨⟨1, 1, 1⟩, ⟨1, 1, 1⟩⟩ : Bounds)),
      ("a part without an end", ⟨⟨0, 0, 0⟩, ⟨1.0 / 0.0, 1, 1⟩⟩),
      ("a small part far away", ⟨⟨1e17, 0, 0⟩, ⟨1e17 + 16, 1, 1⟩⟩)] do
    check s!"cad picture: {what} has no grid" (CadGpu.groundOf b).isNone ""

/-- The light: the six sides of a block, and that turning the camera does not change them. -/
def light (check : Check) : IO Unit := do
  let b : Bounds := ⟨⟨0, 0, 0⟩, ⟨4, 2, 1⟩⟩
  let shades (c : Cad.Camera) : Array Float := Id.run do
    let (_, n) := (CadGpu.cameraOf c).matrices b 400 400
    -- the third row of the matrix, by columns, is the direction to the light
    let at_ (i : Nat) : Float := (Float32.ofBits n[i]!).toFloat
    let to := #[at_ 2, at_ 5, at_ 8]
    return #[1.0, -1.0].flatMap fun sign =>
      to.map fun d => 0.3 + 0.7 * (0.5 + 0.5 * sign * d)
  let c : Cad.Camera := {}
  let first := shades c
  let sorted := first.qsort (· < ·)
  check "cad picture: the six sides of a block have six brightnesses that differ"
    (first.size == 6 && (Array.range 5).all fun i => sorted[i + 1]! - sorted[i]! > 0.05)
    s!"{first}"
  let turned := shades (c.orbit ⟨0, 0, 0⟩ 0.7 0.3)
  check "cad picture: a side keeps its brightness when the camera turns"
    (turned.size == 6 && (first.zip turned).all fun (a, b) => (a - b).abs < 1e-4) s!"{turned}"

/-- The state after a press on the target `name`, as the window's shell gives it: a button's command
runs before the picture sees the press. -/
def click (s : State) (name : String) : Option State := do
  let r ← PxTargets.find? s name
  match (VM.Hit.Map.of s).actionAt? (r.x + r.w / 2) (r.y + r.h / 2) with
  | some (.cmd c) => return settle (cmd s c).1
  | _ => none

/-- The words that the window's own drawing shows. -/
def drawnWords (s : State) : Array String := Id.run do
  let mut out := #[]
  for op in (frame s).chrome do
    let mut op := op
    for _ in [0:4] do
      if let .shift _ _ o := op then op := o
    if let .text _ _ t _ _ .. := op then out := out.push t
  return out

/-- The grid's draw, the sign and the buttons in the CAD layout, and none of them outside. -/
def inLayout (check : Check) (bytes : ByteArray) : IO Unit := do
  let (_, sh) ← openedWith bytes
  let r ← newStub
  let (s, held, c0) ← gpuFrame r {} sh.st
  check "cad picture: outside the CAD layout the picture has no grid and no buttons"
    ((draws c0).size == 1 && (PxTargets.find? s "corner.cadTop").isNone &&
      !(drawnWords s).contains "z") s!"{(draws c0).size}"
  let sh ← pump { sh with st := settle (cmd s .cadLayout).1 }
  let sh := { sh with st := settle (cmd sh.st .cadIso).1 }
  let (s, held, c1) ← gpuFrame r held sh.st
  let ds := draws c1
  check "cad picture: in the CAD layout the grid is drawn before the part seen from above, and \
      only the first draw clears"
    (ds.size == 2 && ds.map (·.style.clear &&& 0xFF) == #[0xFF, 0] &&
      (ds.map (·.style.edge)).toList.eraseDups.length == 2) s!"{ds.size}"
  let (s, held, c2) ← gpuFrame r held s
  check "cad picture: a frame with nothing changed sends nothing" c2.isEmpty s!"{c2.size}"
  let ws := drawnWords s
  check "cad picture: the sign of the axes and the buttons are there"
    (["x", "y", "z", "Corner", "Front", "Top", "◂", "▸", "−", "+"].all ws.contains) s!"{ws}"
  -- the buttons
  let some src := s.allDocs.findSome? (·.kind.cadSrc?) | check "cad picture: a picture" false ""
  let camera (s : State) : Cad.Camera := ((s.cadPane? src).map (·.camera)).getD {}
  let some top := click s "corner.cadTop" | check "cad picture: the button Top" false ""
  check "cad picture: the button Top looks down" ((camera top).dir.z < -0.999) ""
  let some turned := click top "corner.cadTurnLeft" | check "cad picture: a turn button" false ""
  let some back := click turned "corner.cadTurnRight" | check "cad picture: a turn button" false ""
  let near (a b : Cad.Camera) : Bool := Cad.V.norm (Cad.V.sub a.dir b.dir) < 1e-6 &&
    Cad.V.norm (Cad.V.sub a.up b.up) < 1e-6
  check "cad picture: the turn buttons turn the camera to one side and back"
    (!near (camera turned) (camera top) && near (camera back) (camera top)) ""
  let some closer := click top "corner.cadZoomIn" | check "cad picture: the zoom button" false ""
  check "cad picture: + shows less of the scene, larger"
    ((camera closer).half < (camera top).half) s!"{(camera closer).half} {(camera top).half}"
  let some farther := click top "corner.cadZoomOut" | check "cad picture: the zoom button" false ""
  check "cad picture: − shows more of the scene, smaller"
    ((camera farther).half > (camera top).half) ""
  let some front := click top "corner.cadFront" | check "cad picture: the button Front" false ""
  let (_, held, c3) ← gpuFrame r held front
  check "cad picture: the grid is not drawn when its plane is seen from its edge"
    ((draws c3).size == 1 && (draws c3).all (·.style.clear &&& 0xFF == 0xFF)) s!"{(draws c3).size}"
  -- from below the part comes first
  let below := s.modifyCad src fun p =>
    { p with camera := { p.camera with dir := ⟨0, 0, 1⟩, up := ⟨0, 1, 0⟩ } }
  let (below, held, c4) ← gpuFrame r held below
  check "cad picture: seen from below the grid is drawn over the part"
    ((draws c4).size == 2 &&
      ((draws c4)[0]?.map (·.mesh)) == ds[1]?.map (·.mesh)) s!"{(draws c4).size}"
  -- the layout left: the grid goes; the tab closed: both meshes go
  let left := settle (cmd below .cadLayout).1
  let (left, held, _) ← gpuFrame r held left
  check "cad picture: without the CAD layout the buttons are gone"
    (PxTargets.find? left "corner.cadTop").isNone ""
  let closed := { left with
    other? := none, docs := left.allDocs.filter fun d => !d.kind.isCad, active := 0 }
  let (_, held, _) ← gpuFrame r held closed
  let model ← r.gpuRef.get
  check "cad picture: a closed picture leaves no mesh on the GPU"
    (held.views.isEmpty && model.meshes.isEmpty) s!"{model.meshes.size}"
  App.Cad.closeAll sh

/-- The marks beside the state words. -/
def marks (check : Check) : IO Unit := do
  for w in ["built", "built, rounded", "approximate", "refused", "suppressed", "out of date",
      "sorry", "not checked"] do
    check s!"cad picture: the state word `{w}` has a mark that is drawn"
      ((PxRows.stateMark? w).any fun n =>
        !(RingIcons.ops n 0 0 PxRows.markSize 200 .white 255).isEmpty) ""
  check "cad picture: a theorem without a proof has not the mark of a solid that was made"
    (PxRows.stateMark? "sorry" != PxRows.stateMark? "built" &&
      PxRows.stateMark? "not checked" != PxRows.stateMark? "built" &&
      (PxRows.stateMark? "a word of nobody").isNone) ""

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := LeanTests.CadView.withSceneFolder check do
  grid check
  light check
  marks check
  inLayout check (← IO.FS.readBinFile platePath)

end LeanTests.CadPicture
