/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.CadLayer

/-!
# The camera of a CAD view: the pointer and the keys

The pointer turns, moves and zooms the camera of the view (`Cad.Camera.orbit`, `Cad.Camera.pan`,
`Cad.Camera.zoomAt`):

* a middle drag turns the solid about the point under the pointer, or about the middle of the scene
  when nothing is there; with Shift it moves the solid;
* a mouse wheel zooms at the pointer;
* on a trackpad two fingers turn, two fingers with Shift move, and a pinch zooms at the pointer. The
  solid stops when the fingers are lifted.

The commands *Turn View Left*, *Turn View Right*, *Zoom In* and *Zoom Out*, and the buttons in the
corner of the picture that run them (`Ideil.UI.PxCorner`), are steps of the keys.

The keys `1` to `7` show the front, back, left, right, top, bottom and isometric view, the arrows
turn by `keyTurn`, and `+` and `-` zoom at the middle.

A turn is about the scene's `z` axis and the horizontal axis of the view, so it never rolls the
camera. A controller moves the same camera with rules of its own.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Term

namespace RunCadCamera

/-- The radians of a turn over one half of the view's side. -/
def turnRate : Float := 3.141592653589793 / 2

/-- The natural logarithm of the zoom of one step of a wheel. -/
def wheelRate : Float := 0.15

/-- The radians that an arrow key turns by: 15 degrees. -/
def keyTurn : Float := 3.141592653589793 / 12

/-- The zoom of the keys `+` and `-`. -/
def keyZoom : Float := 1.25

/-- The view shows at most this many times the scene's size, and at least one part of so many. -/
def zoomRange : Float := 1024

/-- The milliseconds without a motion before the picture of the CPU is asked for. -/
def settleMs : Nat := 200

/-- The reach of the pointer for an edge, in window points. -/
def edgeReach : Float := 5

/-- True for an event of a trackpad's two fingers: it says where the gesture stands. -/
def twoFingers (m : Mouse) : Bool := m.precise && m.phase != .none

/-- The view `p` with the camera `c` at the time `now`. The picture of the CPU is asked for when the
camera rests. -/
def moved (p : Cad.Pane) (c : Cad.Camera) (now : Nat) : Cad.Pane :=
  if c == p.camera then p else
  { p with
    camera := c, manualFrame := true,
    pictureAfter := if p.gpuWanted then p.pictureAfter else now + settleMs }.refreshOverlay

/-- The camera of `p` with the square that the view shows: larger than the camera's own while the
picture of the CPU needs it (`Cad.Pane.display`). The second number is the size of a half of it in
halves of the camera's. -/
def shownCamera (p : Cad.Pane) : Cad.Camera × Float :=
  let h := p.display.2.2
  if p.camera.half > 0 && h > 0 then ({ p.camera with half := h }, h / p.camera.half)
  else (p.camera, 1)

/-- The factor of a zoom kept so that the view stays in `zoomRange`. -/
def bounded (p : Cad.Pane) (c : Cad.Camera) (factor : Float) : Float :=
  match p.viewBox? with
  | none => factor
  | some box =>
    let whole := (c.fit box).half
    let half := max (whole / zoomRange) (min (whole * zoomRange) (c.half / factor))
    if half > 0 && half.isFinite then c.half / half else 1

/-- The point that a turn from the place `a` leaves where it is: the point of the solid under the
pointer, else the middle of the scene. -/
def pivotAt (p : Cad.Pane) (a : Cad.At) : Cad.Vec3 :=
  match p.shownScene? with
  | none => match p.viewBox? with
    | some b => Cad.V.smul 0.5 (Cad.V.add b.lo b.hi)
    | none => p.camera.target
  | some sc =>
    match sc.scene.pick? p.camera a.u a.v (edgeReach * a.pt) with
    | some h => h.at_
    | none => Cad.V.smul 0.5 (Cad.V.add sc.scene.box.lo sc.scene.box.hi)

/-- The camera `c` turned about `pivot` by a motion of (`du`, `dv`) halves of the view: the side of
the solid that is in front goes with the pointer, also when the camera is upside down. -/
def turned (c : Cad.Camera) (pivot : Cad.Vec3) (du dv : Float) : Cad.Camera :=
  let side : Float := if c.up.z < -1e-9 then -1 else 1
  c.orbit pivot (side * du * turnRate) (-dv * turnRate)

end RunCadCamera

namespace State

open RunCadCamera

/-- The mouse of the camera. `none` means that the event does not move it. -/
def cadCameraMouse (s : State) (a : Cad.At) (m : Mouse) : Option (State × Array Cmd) :=
  let p := s.cur.cad
  if (s.cadFitBox? p).isNone || p.restricted.isSome then none else
  let (c, z) := shownCamera p
  -- the place and one point, in halves of the square that is shown
  let (u, v, pt) := (a.u / z, a.v / z, a.pt / z)
  let set (hold : Option Cad.Hold) (c : Cad.Camera) : Option (State × Array Cmd) :=
    some (s.modifyCad a.src fun p =>
      let p := moved p c s.nowMs
      { p with sel := { p.sel with hold } }, #[])
  let here (pivot : Cad.Vec3) : Cad.Hold := { x := a.x, y := a.y, pivot, moved := true }
  match m.kind with
  | .press =>
    if m.button != .middle then none else
    some (s.modifyCad a.src fun p =>
      { p with sel := { p.sel with hold := some (here (pivotAt p a)), pointed := none } }, #[])
  | .drag =>
    if m.button != .middle || p.owner != some .camera then none else
    match p.sel.hold with
    | none => set (some (here (pivotAt p a))) p.camera
    | some h =>
      let (du, dv) := ((a.x - h.x) * pt, (h.y - a.y) * pt)
      if du == 0 && dv == 0 then some (s, #[]) else
      set (some (here h.pivot)) (if m.mods.shift then c.pan du dv else turned c h.pivot du dv)
  | .release => if m.button != .middle then none else set none p.camera
  | .pinch =>
    let factor := max 0.1 (1 + Float.ofInt m.magnify / 1000000)
    if m.magnify == 0 then some (s, #[]) else
    set p.sel.hold (c.zoomAt u v (bounded p c factor))
  | .wheelUp | .wheelDown | .wheelLeft | .wheelRight =>
    if twoFingers m then
      match m.phase with
      | .ended | .momentum => set none p.camera
      | _ =>
        let (du, dv) := (Float.ofInt m.dx / 100 * pt, -Float.ofInt m.dy / 100 * pt)
        -- one pivot for a gesture: the pointer rests while the fingers move
        let pivot := match (if m.phase == .began then none else p.sel.hold) with
          | some h => if (h.x - a.x).abs + (h.y - a.y).abs ≤ 2 then h.pivot else pivotAt p a
          | none => pivotAt p a
        set (some (here pivot)) (if du == 0 && dv == 0 then p.camera
          else if m.mods.shift then c.pan du dv else turned c pivot du dv)
    else
      -- macOS can make a horizontal scroll of a wheel turned with Shift held
      let up := match m.kind with
        | .wheelUp | .wheelLeft => true
        | _ => false
      let amount := if m.amount == 0 && !m.precise then 100 else m.amount
      let steps := Float.ofNat (min 1000 amount) / 100
      let factor := Float.exp ((if up then wheelRate else -wheelRate) * steps)
      set p.sel.hold (c.zoomAt u v (bounded p c factor))

/-- The keys of the camera. `none` means that the key does not move it. -/
def cadCameraKey (s : State) (k : Key) : Option (State × Array Cmd) :=
  let p := s.cur.cad
  match s.cur.kind.cadSrc?, s.cadFitBox? p with
  | some src, some box =>
    if p.restricted.isSome then none else
    let (c, _) := shownCamera p
    let set (c : Cad.Camera) : Option (State × Array Cmd) :=
      some (s.modifyCad src fun p => moved p c s.nowMs, #[])
    let turn (du dv : Float) : Option (State × Array Cmd) :=
      let middle := Cad.V.smul 0.5 (Cad.V.add box.lo box.hi)
      set (turned c middle (du * keyTurn / turnRate) (dv * keyTurn / turnRate))
    match k with
    | .char '1' => some (s.cadAct (.view .front))
    | .char '2' => some (s.cadAct (.view .back))
    | .char '3' => some (s.cadAct (.view .left))
    | .char '4' => some (s.cadAct (.view .right))
    | .char '5' => some (s.cadAct (.view .top))
    | .char '6' => some (s.cadAct (.view .bottom))
    | .char '7' => some (s.cadAct (.view .iso))
    | .char '+' | .char '=' => set (c.zoomAt 0 0 (bounded p c keyZoom))
    | .char '-' => set (c.zoomAt 0 0 (bounded p c (1 / keyZoom)))
    | .left => turn (-1) 0
    | .right => turn 1 0
    | .up => turn 0 1
    | .down => turn 0 (-1)
    | _ => none
  | _, _ => none

end State

/-- The commands of the camera: each is the step of a key. -/
def RunCadCamera.handle (c : Command) (s : State) : Option (State × Array Cmd) := do
  let k ← key? c
  if !s.cur.kind.isCad then return s.say "Not a CAD view"
  return (s.cadCameraKey k).getD (s, #[])
where
  /-- The key whose step the command `c` is. -/
  key? : Command → Option Key
    | .cadTurnLeft => some .left
    | .cadTurnRight => some .right
    | .cadZoomIn => some (.char '+')
    | .cadZoomOut => some (.char '-')
    | _ => none

end Ideil.UI
