/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import LeanTests.CadViewGpu
import IdeilGui.Ndof.Camera
import IdeilGui.Script

/-!
# Steering the sample plate in a CAD tab

Synthetic report bytes go through the reader on the recording backend. The CPU path uses
the same worker requests as the real GUI. The Metal path checks the actual draw commands.
-/

namespace LeanTests.SpaceMouseCamera

open Ideil.UI Ideil.UI.Cad IdeilGui IdeilGui.Ndof
open LeanTests.CadView (Worker opened pump frame shows sampleText start)
open LeanTests.Support (Check cmd)

private def replay (r : Stub.Rec) (name : String) : IO Unit := do
  unless ← Stub.replayNdof r s!"tests/fixtures/ndof/{name}.txt" do
    throw (IO.userError s!"missing controller fixture {name}")

private def buttons (r : Stub.Rec) (value : Nat) : IO Unit :=
  r.ndofRef.set #[.report 0 100 3 ⟨#[value.toUInt8, 0, 0, 0, 0, 0]⟩]

-- A report can already be in the ring when the window returns, a palette closes or a tab
-- changes. The batch still updates held buttons, but cannot steer the newly active view.
private def transitions (check : Check) (sh : Shell) : IO Unit := do
  let r ← Stub.new 100 60
  let b := Stub.backend r
  let st := sh.st.withUids
  let blur := { st with pxGeom := st.pxGeom.map fun (g : PxGeom) => { g with focused := false } }
  let palette := (cmd st .palette).1
  let back := (update palette (.key .esc {})).1
  let src : System.FilePath := "Second.lean"
  let other := { st.cur with
    uid := 0, kind := .cad src, cad := { st.cur.cad with src },
    doc := { st.cur.doc with path := RunCad.viewPath src } }
  let tabs := ({ st with docs := st.docs.push other } : State).withUids
  let next := (cmd tabs .nextTab).1
  check "controller: palette dismissal and switch to a second CAD view"
    (palette.overlay.isSome && back.overlay.isNone && next.activeCadView? == some src &&
      next.cur.uid != tabs.cur.uid) ""
  for (what, away, here) in [("window", blur, st), ("palette", palette, back),
      ("tab", tabs, next)] do
    let cam := here.cur.cad.camera
    let (c, _, _) ← ({} : Controller).poll b { away with nowMs := 240 }
    replay r "pan"
    let (p, moved, _) ← c.poll b { here with nowMs := 250 }
    let (_, later, _) ← p.poll b { moved with nowMs := 260 }
    check s!"controller: {what} ignores queued motion even on the next frame"
      (moved.cur.cad.camera == cam && later.cur.cad.camera == cam &&
        moved.cur.cad.controller == .ready) ""
    replay r "pan"
    r.ndofRef.modify (·.push (.report 0 11000 3 ⟨#[4, 0, 0, 0, 0, 0]⟩))
    let (c, returned, _) ← c.poll b { here with nowMs := 250 }
    let (c, still, _) ← c.poll b { returned with nowMs := 260 }
    buttons r 4
    let (c, held, _) ← c.poll b { still with nowMs := 270 }
    check s!"controller: {what} remembers a held Top without taking the action"
      (returned.cur.cad.camera == cam && still.cur.cad.camera == cam &&
        held.cur.cad.camera == cam && c.reader.current.buttons == #[3]) ""
    buttons r 0
    let (c, released, _) ← c.poll b { held with nowMs := 280 }
    buttons r 4
    let (c, top, _) ← c.poll b { released with nowMs := 290 }
    replay r "pan"
    let (c, pan, _) ← c.poll b { top with nowMs := 300 }
    check s!"controller: {what} takes a fresh press and movement"
      (released.cur.cad.camera == cam &&
        top.cur.cad.camera == (cmd here .cadTop).1.cur.cad.camera &&
        !V.same pan.cur.cad.camera.target top.cur.cad.camera.target) ""
    c.close b

private def controls (check : Check) (sh : Shell) : IO Unit := do
  let r ← Stub.new 100 60
  let b := Stub.backend r
  let (c, _, _) ← ({} : Controller).poll b (start (← sampleText))
  check "controller: opening the file alone does not start the reader" (← Stub.take r).isEmpty ""
  let (c, st, _) ← c.poll b sh.st
  let (c, st, _) ← c.poll b st
  check "controller: first view starts once and a missing device has no message"
    ((← Stub.take r) == #["ndof start", "ndof poll", "ndof poll"] &&
      !shows (frame st) "SpaceMouse") ""
  let cam := st.cur.cad.camera
  replay r "held"
  let (c, st, _) ← c.poll b st
  check "controller: exclusive access gives the reason without movement"
    (st.cur.cad.camera == cam && shows (frame st) "3Dconnexion driver" &&
      shows (frame st) "3DconnexionHelper") ""
  replay r "neutral"
  let (c, st, _) ← c.poll b { st with nowMs := 10 }
  check "controller: the neutral zone includes both signs"
    (st.cur.cad.camera == cam && shows (frame st) "SpaceMouse connected") ""
  replay r "pan"
  let (c, st, _) ← c.poll b { st with nowMs := 20 }
  let x := st.cur.cad.camera.target.x
  let (c, st, _) ← c.poll b { st with nowMs := 40 }
  check "controller: push right moves the model right at a rate per second"
    (x < cam.target.x && (st.cur.cad.camera.target.x - x - 2 * (x - cam.target.x)).abs < 1e-10)
    ""
  buttons r 1
  let (c, still, _) ← c.poll b { st with nowMs := 130 }
  check "controller: a button report does not sustain translation"
    (still.cur.cad.camera == st.cur.cad.camera) ""
  replay r "zoom"
  let (c, st, _) ← c.poll b { still with nowMs := 180 }
  check "controller: positive Y zooms into the CPU picture inside its clip"
    (st.cur.cad.camera.half < cam.half && (frame st).images.any fun d =>
      d.square?.any fun (_, _, size) => size > d.w) ""
  buttons r 2
  let (c, st, _) ← c.poll b { st with nowMs := 190 }
  let (c, st, _) ← c.poll b { st with nowMs := 195 }
  check "controller: Fit ends the last cap motion before the next frame"
    (st.cur.cad.camera == cam) ""
  replay r "pan"
  let (c, st, _) ← c.poll b { st with nowMs := 200 }
  replay r "fit"
  let (c, st, _) ← c.poll b st
  check "controller: Fit works even when released in the same frame"
    (st.cur.cad.camera == cam && c.reader.current.buttons.isEmpty) ""
  replay r "top"
  let (c, st, _) ← c.poll b st
  check "controller: Top follows the toolbar action"
    (st.cur.cad.camera == (cmd sh.st .cadTop).1.cur.cad.camera) ""
  buttons r 16
  let (c, st, _) ← c.poll b st
  check "controller: Right uses button five"
    (st.cur.cad.camera == (cmd sh.st .cadRight).1.cur.cad.camera) ""
  let st := (cmd st .cadIso).1
  buttons r 16
  let (c, st', _) ← c.poll b st
  check "controller: holding a view button does not repeat it"
    (st.cur.cad.camera == st'.cur.cad.camera) ""
  buttons r 32
  let (c, st, _) ← c.poll b st'
  check "controller: Front uses button six" (st.cur.cad.camera == cam) ""
  replay r "pan"
  let blur := { st with pxGeom := st.pxGeom.map fun (g : PxGeom) => { g with focused := false } }
  let (c, blur, _) ← c.poll b { blur with nowMs := 210 }
  let (c, st, _) ← c.poll b { blur with pxGeom := st.pxGeom, nowMs := 220 }
  let (c, st, _) ← c.poll b { st with nowMs := 230 }
  check "controller: returning to the window has no residual motion" (st.cur.cad.camera == cam) ""
  discard (Stub.take r)
  let off := (cmd st .toggleSpaceMouse).1
  let (c, off, _) ← c.poll b off
  let (_, _, _) ← ({} : Controller).poll b off
  check "controller: the palette switch stops the reader and persists"
    ((← Stub.take r) == #["ndof stop"] && off.uiConfig.spaceMouse == some false &&
      off.cur.cad.controller == .absent) ""
  let (c, st, _) ← c.poll b (cmd off .toggleSpaceMouse).1
  let closed := (update st (.key .esc {})).1
  let (_, _, _) ← c.poll b closed
  check "controller: enable and close the last view"
    (!closed.cadViewOpen && (← Stub.take r) == #["ndof start", "ndof poll", "ndof stop"]) ""

private def pictures (check : Check) (w : Worker) (sh : Shell) : IO Unit := do
  let r ← Stub.new 100 60
  let b := Stub.backend r
  let (c, st, _) ← ({} : Controller).poll b { sh.st with nowMs := 0 }
  replay r "roll"
  let (c, st, _) ← c.poll b { st with nowMs := 10 }
  check "controller: a roll leaves the CPU view upright"
    (st.cur.cad.camera == sh.st.cur.cad.camera) ""
  let before ← w.pictures.get
  let mut c := c
  let mut sh := { sh with st }
  let mut idle := true
  for i in [1:16] do
    replay r "turn"
    let (next, st, _) ← c.poll b { sh.st with nowMs := 10 + i * 20 }
    c := next
    sh ← App.Cad.sync { sh with st }
    idle := idle && sh.jobs.isEmpty && sh.st.cur.cad.asking.isNone
  let p := sh.st.cur.cad
  check "controller: a turn hides the stale picture, marks it out of date and redraws edges"
    (p.shownPicture?.isNone && p.camera.dir.x < 0 && p.camera.dir.z < 0 &&
      p.camera.up.z > 0 && p.camera.right.z.abs < 1e-10 &&
      shows (frame sh.st) "Picture out of date" &&
      !(LeanTests.CadView.edgeLines (frame sh.st)).isEmpty) ""
  sh ← App.Cad.sync { sh with st := { sh.st with nowMs := 509 } }
  check "controller: motion and the pause issue no picture requests"
    (idle && sh.jobs.isEmpty && (← w.pictures.get) == before) ""
  sh ← pump { sh with st := { sh.st with nowMs := 510 } }
  check "controller: the latest view gets exactly one preview and one refinement"
    ((← w.pictures.get) == before + 2 && sh.st.cur.cad.shownPicture?.any fun pic =>
      pic.way == p.way && pic.size > previewSize) ""
  let top := p.camera.standard .top
  check "controller: tilt stops at the pole and reverses"
    (V.same (move top #[0, 0, 0, 350, 0, 0] 50 false 1).dir top.dir &&
      (move top #[0, 0, 0, -350, 0, 0] 50 false 1).dir.y > 0) ""
  c.close b
  App.Cad.closeAll sh

private def mesh (check : Check) : IO Unit := do
  let r ← CadViewGpu.newStub
  let b := Stub.backend r
  let (w, sh) ← CadViewGpu.openedWith (← IO.FS.readBinFile CadViewGpu.platePath)
  let (c, st, _) ← ({} : Controller).poll b { sh.st.withUids with nowMs := 0 }
  let (st, held, _) ← CadViewGpu.gpuFrame r {} st
  replay r "roll"
  let (c, st, _) ← c.poll b { st with nowMs := 25 }
  let (st, _, sent) ← CadViewGpu.gpuFrame r held st
  let draws := CadViewGpu.draws sent
  check "controller: a free roll redraws Metal without an upload or a worker picture"
    (st.cur.cad.camera.up.x < 0 && draws.size == 1 &&
      draws.all (CadViewGpu.drawsCamera st) && (CadViewGpu.uploads sent).isEmpty &&
      (← w.pictures.get) == 0 && st.cur.cad.next?.isNone) ""
  let up := move {} #[0, 0, -350, 0, 0, 0] 10 true 1
  check "controller: lifting the cap raises the model" (up.target.z < 0) ""
  let far := move {} #[1000000000, 0, 0, 0, 0, 0] 5000 true 1
  check "controller: displacement and elapsed time are bounded"
    (far == move {} #[350, 0, 0, 0, 0, 0] 50 true 1) ""
  let mut cam := st.cur.cad.camera
  for _ in [0:1000] do cam := move cam #[0, 0, 0, 255, -182, 94] 20 true 1
  check "controller: the freely rotated axes stay perpendicular and normalized"
    ((V.norm cam.dir - 1).abs < 1e-12 && (V.norm cam.up - 1).abs < 1e-12 &&
      (V.dot cam.dir cam.up).abs < 1e-12) ""
  c.close b
  App.Cad.closeAll sh

/-- Use the same sample, shell sessions and backend operations as both drawing paths. -/
def run (check : Check) : IO Unit := CadView.withSceneFolder check do
  check "controller: fixture names cannot escape the recording folder"
    (["../held", "/held", "held.txt", String.ofList (List.replicate 33 'a')].all fun name =>
      match IdeilGui.Script.parseLine ("ndof " ++ name) with
      | .error _ => true
      | .ok _ => false) ""
  let w ← Worker.new
  let sh ← opened w
  controls check sh
  transitions check sh
  pictures check w sh
  mesh check

end LeanTests.SpaceMouseCamera
