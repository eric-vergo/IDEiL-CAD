/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.RunCad
import IdeilGui.Ndof.Reader

/-!
# Move the active CAD view with a multi-axis controller

The GUI keeps one controller per window. The window continues to read reports when its CAD
tabs are hidden. Only a visible CAD tab with focus takes input. The mapping is provisional.
-/

namespace IdeilGui.Ndof

open Ideil.UI Ideil.UI.Cad

/-- Raw displacement at the edge of the neutral zone. -/
def deadZone : Nat := 20

/-- Raw displacement at full speed on the Pro. -/
def fullScale : Nat := 350

/-- Half widths of translation per second at full displacement. -/
def panSpeed : Float := 2

/-- Natural logarithm of the zoom ratio per second at full displacement. -/
def zoomSpeed : Float := 2

/-- Radians per second at full displacement. -/
def turnSpeed : Float := 2

/-- Time without a report on an axis before it goes neutral, in milliseconds. -/
def releaseMs : Nat := 100

/-- Wait this many milliseconds after the last turn before asking for a CPU picture. -/
def settleMs : Nat := 200

/-- The six axes as (index, sign) in right, up, zoom, pitch, yaw and roll order. Buttons use
one-based HID usages. Unlisted buttons have no action. These conventions are
**not yet confirmed on a device**. -/
def mapping : Array (Nat × Float) × Array (Nat × RunCad.Action) :=
  (#[(0, 1), (2, -1), (1, 1), (3, -1), (5, 1), (4, -1)],
   #[(2, .fit), (3, .view .top), (5, .view .right), (6, .view .front)])

private def axis (axes : Array Int) (index : Nat) : Float :=
  let (i, sign) := mapping.1[index]!
  let v := axes.getD i 0
  let a := min fullScale v.natAbs - deadZone
  (if v < 0 then -sign else sign) * Float.ofNat a / Float.ofNat (fullScale - deadZone)

/-- Rotate two perpendicular vectors in their plane. -/
private def turn (a b : Vec3) (angle : Float) : Vec3 :=
  V.unit (V.add (V.smul angle.cos a) (V.smul angle.sin b))

private def freeTurn (c : Camera) (pitch yaw roll : Float) : Camera :=
  let tilted := turn c.dir c.up pitch
  let dir := turn tilted (V.smul (-1) c.right) yaw
  let right := turn c.right tilted yaw
  let up := turn (V.unit (V.cross right dir)) right roll
  { c with dir, up := V.unit (V.cross (V.cross dir up) dir) }

private def turntable (c : Camera) (pitch yaw : Float) : Camera :=
  if pitch == 0 && yaw == 0 then c else
  let z : Vec3 := ⟨0, 0, 1⟩
  let horizontal : Vec3 := ⟨c.dir.x, c.dir.y, 0⟩
  -- At a pole use the current screen right to choose the meridian.
  let forward := if V.norm horizontal == 0 then V.cross z c.right else V.unit horizontal
  let right := turn (V.cross forward z) forward yaw
  let limit := Float.acos 0
  let tilt := max (-limit) (min limit (Float.atan2 c.dir.z (V.norm horizontal) + pitch))
  let dir := if tilt.abs == limit then V.smul (if tilt < 0 then -1 else 1) z
    else turn (V.cross z right) z tilt
  { c with dir, up := V.unit (V.cross right dir) }

/-- Integrate a frame of cap motion. Limit the elapsed time to 50 ms after a stall.
An orthographic zoom changes the half width. Translation moves the object in the view. -/
def move (c : Camera) (axes : Array Int) (ms : Nat) (free : Bool) (extent : Float) : Camera :=
  let dt := Float.ofNat (min 50 ms) / 1000
  let a := axis axes
  let shift := V.add (V.smul (a 0) c.right) (V.smul (a 1) c.up)
  let target := V.sub c.target (V.smul (panSpeed * dt * c.half) shift)
  let scale := c.half * Float.exp (-zoomSpeed * dt * a 2)
  let half := if a 2 == 0 then c.half else max (extent / 128) (min (extent * 128) scale)
  let c := { c with target, half }
  let w := turnSpeed * dt
  let (pitch, yaw, roll) := (w * a 3, w * a 4, w * a 5)
  if pitch == 0 && yaw == 0 && roll == 0 then c
  else if free then freeTurn c pitch yaw roll else turntable c pitch yaw

/-- Session of a window. A change of tab or loss of focus ends the current movement. -/
structure Controller where
  /-- Slot and button state across polls. -/
  reader : Reader := {}
  /-- The tab that received the last frame. -/
  tab : Option Nat := none
  /-- Last frame in milliseconds. -/
  last : Nat := 0

private def activeTab (s : State) : Option Nat := do
  guard (s.activeCadView?.isSome && s.focus == .editor && s.mode == .normal &&
    s.overlay.isNone && s.pxGeom.any (·.focused) && s.cur.cad.restricted.isNone &&
    s.cur.cad.shownScene?.isSome && (RunCad.geom? (layout s) s.cur.cad).isSome)
  return s.cur.uid

private def clearMotion (r : Reader) : Reader :=
  { r with devices := r.devices.map fun d => { d with stamps := Array.replicate 6 none } }

-- Each standard view also fits. Only the last standard view (or a lone Fit) needs to
-- project the scene, even when a batch contains many button presses and releases.
private def pressed (before after : Reader) (input : Input)
    (pending : Option RunCad.Action) : Option RunCad.Action := Id.run do
  let .report slot .. := input | return pending
  let some d := after.currentDevice? | return pending
  if d.slot != slot || d.reading.status != .ready then return pending
  let old := ((before.devices.find? (·.slot == slot)).map (·.reading.buttons)).getD #[]
  let mut next := pending
  for (button, act) in mapping.2 do
    if d.reading.buttons.contains button && !old.contains button then
      if act != .fit || next.isNone then next := some act
  return next

private def steer (s : State) (r : Reader) (elapsed : Nat) : State := Id.run do
  let some d := r.currentDevice? | return s
  if d.reading.status != .ready then return s
  let axes := d.stamps.mapIdx fun i t =>
    if t.any (s.nowMs < · + releaseMs) then d.reading.axes.getD i 0 else 0
  if axes.all (·.natAbs ≤ deadZone) then return s
  let p := s.cur.cad
  let some sc := p.shownScene? | return s
  let extent := (p.camera.fit sc.scene.box).half
  let c := move p.camera axes elapsed p.gpuWanted extent
  if c == p.camera then return s
  let pictureAfter := if p.gpuWanted || pictureWay c == p.way then p.pictureAfter
    else s.nowMs + settleMs
  let pane := { p with camera := c, manualFrame := true, pictureAfter }
  return s.modifyDoc fun doc => { doc with cad := pane.refreshOverlay }

/-- Read the current batch. Give the view buttons priority over motion, then publish
the status to all open views. Return true when the window needs a new frame. -/
def Controller.poll (c : Controller) (b : Backend) (s : State) :
    IO (Controller × State × Bool) := do
  let enabled := s.spaceMouseChoice.orElse fun _ => s.configSaved.spaceMouse
  let (reader, inputs) ← c.reader.sync b s.cadViewOpen enabled
  if !reader.running && !c.reader.running then return ({}, s, false)
  let tab := if reader.running then activeTab s else none
  -- A transition poll can contain reports from before the focus change. Consume them
  -- for status and held buttons, without giving them a movement time or a view action.
  let steering := tab.isSome && tab == c.tab
  let tick := if steering then some s.nowMs else none
  let mut reader := if tab == c.tab then reader else clearMotion reader
  let mut pending := none
  for input in inputs do
    let before := reader
    reader := reader.feedAt tick input
    if steering then pending := pressed before reader input pending
  let mut st := s
  if let some act := pending then
    reader := clearMotion reader
    st := (s.cadAct act).1
  else if steering then
    st := steer s reader (s.nowMs - c.last)
  let status := reader.current.status
  let mut changed := tab.isSome && (st.cur.cad.camera != s.cur.cad.camera ||
    st.cur.cad.manualFrame != s.cur.cad.manualFrame)
  for doc in st.allDocs do
    let some src := doc.kind.cadSrc? | continue
    if doc.cad.controller != status then
      st := st.modifyCad src fun p => { p with controller := status }
      changed := true
  return (⟨reader, tab, s.nowMs⟩, st, changed)

/-- Stop the reader before the backend shuts down. -/
def Controller.close (c : Controller) (b : Backend) : IO Unit :=
  discard (c.reader.sync b false none)

end IdeilGui.Ndof
