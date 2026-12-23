/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunRing
import LeanTests.CadView
import LeanTests.Rings
import LeanTests.Support.Check
import LeanTests.Support.Events

/-!
# The rings over a CAD view as a user's hand meets them

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.RingsMouse.run`). The state
is the GUI of `LeanTests/CadView.lean`, 1440 by 900 points, with a CAD view beside its document.
Each test is a gesture: the events of a press, of motions and of a release, and the clock's ticks
between them, through `update`. The checks read the state and the composed frame.

* a stroke before the ring shows, also with press, stroke and release in one frame; a slow stroke;
* a ring moved inward from an edge, before and after it shows;
* a click without a stroke; the right button released where it was pressed; the way back; a release
  in the dead zone of a moved ring;
* a release outside the window; a dialog that opens meanwhile; Escape; a second button;
* the right button in a text tab and in the file tree: the menu on the press;
* the ring that a command opens: arrows, Enter, Escape, a click;
* the ring of the settings, with a name of no command;
* a button held still in the shell's loop.
-/

namespace LeanTests.RingsMouse

open Ideil.Core Ideil.Term Ideil.UI Ideil.UI.Ring
open LeanTests.Support (Check cmd evs)

/-- Ctrl and Shift. -/
private def chord : Mods := { ctrl := true, shift := true }

/-- An event of the pointer at the window point `(x, y)` with the cell under it. -/
private def pt (s : State) (kind : MouseKind) (b : MouseButton) (x y : Nat) (mods : Mods := {}) :
    Event :=
  let l := layout s
  let cell := (l.px.bind fun p => p.cellAt? p.tiles x y).getD (s.cols, s.rows)
  .mouse { kind, button := b, col := cell.1, row := cell.2, pt := some (x, y), mods }

/-- The editor with a CAD view, focused, the clock at 10000 ms. -/
private def viewState : IO State := do
  let s := (cmd (CadView.start (← CadView.sampleText)) .cadViewSide).1
  return (evs (CadView.settle s) [.tick 10000]).1

private def menu? (s : State) : Bool := s.overlay matches some (.contextMenu _)

/-- The camera's direction, which a view command changes. -/
private def dir (s : State) : Array Float :=
  let d := s.cur.cad.camera.dir
  #[d.x, d.y, d.z]

/-- What `c` leaves the camera looking along. -/
private def dirAfter (s : State) (c : Command) : Array Float := dir (cmd s c).1

/-- The texts of the ring's hub in the frame. -/
private def hub (s : State) : Array String :=
  (PxRing.ops s (layout s)).filterMap fun
    | .shift _ _ (.text _ _ t ..) | .text _ _ t .. => some t
    | _ => none

/-- Presses the button `b` at `(x, y)`, goes through `way`, and lets go at its end; `hold` is the
time in ms between the press and the first motion. -/
private def stroke (s : State) (b : MouseButton) (mods : Mods) (x y : Nat) (way : List (Nat × Nat))
    (hold : Nat := 0) : State :=
  let t := s.nowMs
  let (ex, ey) := way.getLastD (x, y)
  (evs s ([pt s .press b x y mods] ++ (if hold == 0 then [] else [.tick (t + hold)]) ++
    way.map (fun (x, y) => pt s .drag b x y mods) ++ [pt s .release b ex ey mods])).1

private def user (check : Check) (s : State) (cx cy : Nat) : IO Unit := do
  let top := dirAfter s .cadTop
  let right := dirAfter s .cadRight
  check "rings: the views differ, so a test can tell which command ran"
    (dir s != top && top != right && dir s != right) ""
  -- quick
  let q := stroke s .left chord cx cy [(cx, cy - 5), (cx, cy - 30)]
  check "rings: Ctrl+Shift+left and a quick stroke up shows the top view"
    (dir q == top && q.ring.isNone && q.overlay.isNone) ""
  check "rings: the status names the command of a quick stroke"
    ((q.message.splitOn "Top View").length > 1) q.message
  let one := stroke s .left chord cx cy [(cx + 20, cy - 20)]
  check "rings: press, stroke and release in one frame" (dir one == right) ""
  -- the press alone draws nothing until 160 ms have passed
  let p := (evs s [pt s .press .left cx cy chord]).1
  let p1 := (evs p [.tick 10159]).1
  let p2 := (evs p1 [.tick 10160]).1
  check "rings: the ring shows 160 ms after the press, with its name"
    (p.ring.isSome && (hub p1).isEmpty && hub (evs p2 [.tick 10300]).1 == #["Views"])
    s!"{hub p1} {hub p2}"
  check "rings: the shell is told when to come back for it" (p.cadWakeAt? == some 10160)
    s!"{p.cadWakeAt?}"
  check "rings: while it appears, the shell comes back every 8 ms and at the end of its appearance"
    (p2.cadWakeAt? == some 10168 && (evs p2 [.tick 10247]).1.cadWakeAt? == some 10250 &&
      (evs p2 [.tick 10250]).1.cadWakeAt?.isNone) ""
  check "rings: an open ring leaves the picture of the solid"
    (p2.overlay.isNone && (PxCad.gpuViews p2).size == (PxCad.gpuViews s).size) ""
  let slow := (evs p2 [pt s .drag .left cx (cy - 60) chord]).1
  check "rings: a slow stroke up marks the top view, and the hub names it"
    (hub (evs slow [.tick 10300]).1 == #["Top View"]) s!"{hub slow}"
  check "rings: its release shows the top view"
    (dir (evs slow [pt s .release .left cx (cy - 60) chord]).1 == top) ""
  let scr := CadView.frame (evs slow [.tick 10300]).1
  check "rings: the frame draws the icons, and asks for their masks"
    (scr.chrome.any (fun op => match op with
        | .bitmap k .. => k.startsWith "ring.view-top" | _ => false) &&
      scr.formulas.any (·.masks.any (·.key.startsWith "ring.view-top"))) ""
  -- a click, the way back
  let c := stroke s .left chord cx cy []
  let c2 := stroke s .left chord cx cy [(cx + 3, cy)] 400
  check "rings: a click without a stroke does nothing, short or long"
    (dir c == dir s && dir c2 == dir s && c.ring.isNone && c2.ring.isNone && !menu? c2) ""
  let b := stroke s .left chord cx cy [(cx, cy - 60), (cx + 2, cy - 3)] 400
  check "rings: back at the press, nothing runs" (dir b == dir s && b.ring.isNone) ""
  -- the keys Ctrl and Shift may be let go first
  let up := (evs slow [pt s .release .left cx (cy - 60)]).1
  check "rings: Ctrl and Shift let go before the button change nothing" (dir up == top) ""

private def moved (check : Check) (s : State) (vx cy : Nat) : IO Unit := do
  let x := vx + 6
  let right := dirAfter s .cadIso
  let quick := stroke s .left chord x cy [(x + 30, cy)]
  check "rings: at the left edge, a quick stroke to the right runs the command to the east"
    (dir quick == right) ""
  let o := (evs s [pt s .press .left x cy chord, .tick 10160]).1
  let centre := (o.ring.bind (·.centre?)).getD (0, 0)
  check "rings: at the left edge the ring is drawn moved in, whole"
    (centre.1 - 114 ≥ (vx : Int) && centre.2 == (cy : Int)) s!"{centre}"
  let marked (p : Nat × Nat) :=
    ((evs o [pt s .drag .left p.1 p.2 chord]).1.ring.bind (·.marked?)).map (·.val)
  check "rings: once it shows, a stroke counts from the drawn centre"
    (marked (x + 30, cy) == some 6) s!"{marked (x + 30, cy)}"
  let (mx, my) := (centre.1.toNat, centre.2.toNat)
  check "rings: pointing at a drawn button marks it"
    (marked (mx, my - 92) == some 0 && marked (mx + 92, my) == some 2 &&
      marked (mx + 65, my + 65) == some 3) ""
  let r := (evs o [pt s .drag .left mx (my + 4) chord, pt s .release .left mx (my + 4) chord]).1
  check "rings: a release in the dead zone of the moved ring does nothing"
    (dir r == dir s && r.ring.isNone) ""

private def context (check : Check) (s : State) (cx cy : Nat) : IO Unit := do
  let beside := (cmd s .focusOtherGroup).1
  let first := (evs beside [pt beside .press .right cx cy]).1
  check "rings: with the document focused beside the view, the first press over the view counts"
    (!beside.cur.kind.isCad && first.cur.kind.isCad && first.ring.isSome && !menu? first) ""
  let p := (evs s [pt s .press .right cx cy]).1
  check "rings: the right press opens no menu yet" (!menu? p && p.ring.isSome) ""
  check "rings: a right click opens the ordinary menu"
    (menu? (stroke s .right {} cx cy []) && menu? (stroke s .right {} cx cy [(cx + 4, cy + 4)])) ""
  let some (.contextMenu menu) := (stroke s .right {} cx cy []).overlay
    | check "rings: the ordinary menu of the view" false ""
  check "rings: the ordinary menu of the view has the standard views, and nothing of a part"
    (menu.items.any (·.title == "Top View") && !menu.items.any (·.title == "Reveal Source")) ""
  let held := stroke s .right {} cx cy [(cx + 1, cy)] 400
  check "rings: released where it was pressed after the ring showed, too"
    (menu? held && held.ring.isNone) ""
  let back := stroke s .right {} cx cy [(cx + 60, cy), (cx, cy)] 400
  check "rings: out and back opens no menu and runs nothing"
    (!menu? back && back.ring.isNone && dir back == dir s) ""
  check "rings: the right button on nothing has the ring of the view"
    (hub (evs p [.tick 10160, .tick 10300]).1 == #["View"]) ""
  let up := stroke s .right {} cx cy [(cx, cy - 40)]
  check "rings: a flick up with the right button there shows the top view"
    (dir up == dirAfter s .cadTop) ""

private def interrupted (check : Check) (s : State) (cx cy : Nat) : IO Unit := do
  let o := (evs s [pt s .press .left cx cy chord, .tick 10160]).1
  let away := (evs o [pt s .drag .left cx 0 chord, pt s .release .left cx 0 chord]).1
  check "rings: a release over the title bar still ends the stroke"
    (away.ring.isNone && dir away == dirAfter s .cadTop) ""
  let esc := (evs o [.key .esc {}]).1
  check "rings: Escape closes the ring and leaves the tab"
    (esc.ring.isNone && esc.cur.kind.isCad) ""
  check "rings: Escape closes it with Ctrl and Shift still held"
    ((evs o [.key .esc chord]).1.ring.isNone) ""
  let after := (evs esc [pt s .drag .left cx (cy - 60) chord,
    pt s .release .left cx (cy - 60) chord]).1
  check "rings: after Escape, the rest of the stroke runs nothing" (dir after == dir s) ""
  let dialog := { o with overlay := some (.quickPick {}) }
  let d := (evs dialog [.tick 10170]).1
  check "rings: a dialog that opens meanwhile closes the ring" d.ring.isNone ""
  let again := (evs o [pt s .press .left cx cy chord]).1
  check "rings: a press whose release was not seen gives way to the next press"
    ((again.ring.map (·.centre?.isNone)) == some true) ""
  let second := (evs o [pt s .press .right cx cy chord, pt s .release .right cx cy chord]).1
  check "rings: another button changes nothing while the ring is held open" second.ring.isSome ""

private def elsewhere (check : Check) (s : State) : IO Unit := do
  let l := layout s
  let some px := l.px | check "rings: the state has a pixel layout" false ""
  let text := CadView.start (← CadView.sampleText)
  let tl := layout text
  let (x, y) := (tl.px.map fun p => p.cellPt p.tiles (tl.text.x + 4) (tl.text.y + 3)).getD (0, 0)
  let t := (evs text [pt text .press .right (x + 2) (y + 2)]).1
  check "rings: in a text tab the right press opens the menu at once" (menu? t && t.ring.isNone) ""
  let (x, y) := px.cellPt px.tiles (l.sidebar.x + 2) l.sidebar.y
  let f := (evs s [pt s .press .right (x + 2) (y + 2)]).1
  check "rings: in the file tree, too" (menu? f && f.ring.isNone) ""
  let c := (evs text [pt text .press .left 600 400 chord, .tick 10500]).1
  check "rings: Ctrl+Shift+left in a text tab opens no ring" c.ring.isNone ""

private def byKey (check : Check) (s : State) : IO Unit := do
  let o := (cmd s (.cadRing 0)).1
  check "rings: the command opens the ring at once" (hub (evs o [.tick 10200]).1 == #["Views"]) ""
  let press (ks : List Key) := (evs o (ks.map fun k => .key k {})).1
  check "rings: Up and Enter show the top view" (dir (press [.up, .enter]) == dirAfter s .cadTop) ""
  check "rings: Up, Right and Enter show the right view"
    (dir (press [.up, .right, .enter]) == dirAfter s .cadRight) ""
  let e := press [.up, .esc]
  check "rings: Escape closes it" (e.ring.isNone && e.cur.kind.isCad && dir e == dir s) ""
  let (cx, cy) := ((o.ring.bind (·.centre?)).map fun (x, y) => (x.toNat, y.toNat)).getD (0, 0)
  check "rings: a click on a button runs it"
    (dir (evs o [pt s .press .left cx (cy - 92), pt s .release .left cx (cy - 92)]).1 ==
      dirAfter s .cadTop) ""
  let c := (evs o [pt s .press .left cx cy, pt s .release .left cx cy]).1
  check "rings: a click in the middle closes it" (c.ring.isNone && dir c == dir s) ""

private def settings (check : Check) (s : State) (cx cy : Nat) : IO Unit := do
  let set (t : String) : State := { s with configSaved := UIConfig.ofText t }
  let t := set "ring1 = cadRight, nothing ,cadIso\nringDelay = 300\n"
  let p := (evs t [pt t .press .left cx cy chord]).1
  check "rings: a name of no command is said when its ring opens"
    ((p.message.splitOn "ring1 in the settings has no command \"nothing\"").length > 1) p.message
  check "rings: the ring of the settings: right on top, an empty place, the isometric view"
    (((p.ring.map fun o => o.slots.toArray.map fun x => x.map (·.command)).getD #[]) ==
      #[some .cadRight, none, some .cadIso, none, none, none, none, none]) ""
  check "rings: a stroke up runs the command of the settings"
    (dir (stroke t .left chord cx cy [(cx, cy - 40)]) == dirAfter t .cadRight) ""
  check "rings: the time of the settings"
    ((evs p [.tick 10299]).1.ring.any (·.centre?.isNone) &&
      (evs p [.tick 10300]).1.ring.any (·.centre?.isSome)) ""

private def sets (check : Check) : IO Unit := do
  let all := ([0, 1, 2] : List (Fin 3)).toArray.flatMap RingSets.default
  check "rings: each default ring has eight different commands"
    (([0, 1, 2] : List (Fin 3)).all fun i =>
      (RingSets.default i).size == 8 && (RingSets.default i).toList.eraseDups.length == 8) ""
  let shown := Command.all.filter fun c => !c.hidden
  check "rings: the names of the settings give back the commands"
    (shown.all fun c => RingSets.command? c.key == some c) ""
  let tools := (Cad.EntityKind.all.map Cad.SketchTool.draw).push .run
  let icons := (all ++ Cad.ConstraintKind.all.map Command.cadConstrain ++
    tools.map Command.cadSketchTool).map RingSets.slotOf
  check "rings: every icon exists"
    (icons.all fun x => (RingIcons.icon? x.icon).isSome || (Codicon.cp? x.icon).isSome)
    s!"{icons.map (·.icon)}"
  check "rings: a sketch offers the constraint that fits, and the tools when none does"
    (((RingSets.context (.sketch #[.parallel])).2[0].map (·.command)) ==
        some (.cadConstrain .parallel) &&
      (RingSets.context (.sketch #[])).1 == "Sketch") ""
  check "rings: every ring of the right button has commands, and none that the palette hides"
    (([.face, .edge, .nothing, .sketch #[.radius]] : List RingSets.Under).all fun u =>
      let cs := (RingSets.context u).2.toArray.filterMap id
      cs.all fun x => !x.command.hidden && (cs.size > 0 || (u matches .sketch _))) ""

/-- The shell's own loop, in real time: a button held still. -/
private def held (check : Check) (s : State) (cx cy : Nat) : IO Unit := do
  let step (sh : Shell) (es : Array Event) : IO Shell :=
    applyEvents {} {} { sh with needFrame := false } es
  let sh ← step { st := s } #[pt s .press .left cx cy chord]
  let start := sh.st.nowMs
  -- the ticks of the loop until the ring shows and has appeared
  let mut sh := sh
  let mut shown? : Option (Nat × Bool) := none
  for _ in [0:400] do
    IO.sleep 5
    sh ← step sh #[]
    if shown?.isNone && !(hub sh.st).isEmpty then shown? := some (sh.st.nowMs - start, sh.needFrame)
    if sh.st.cadWakeAt?.isNone then break
  check "rings: a button held still: the ring shows in time, and the shell draws a frame for it"
    (shown?.any fun (ms, frame) => ms ≥ 150 && frame) s!"{shown?}"
  let last := sh.needFrame
  IO.sleep 5
  sh ← step sh #[]
  check "rings: a frame for the last step of its appearance, and none after that"
    (last && !sh.needFrame && sh.st.ring.isSome) ""

/-- The unit. -/
def run (check : Check) : IO Unit := do
  sets check
  let s ← viewState
  match s.ringView? with
  | none => check "rings: the CAD view has a picture's place" false ""
  | some (vx, vy, vw, vh) =>
    let (vx, vy, vw, vh) := (vx.toNat, vy.toNat, vw.toNat, vh.toNat)
    let (cx, cy) := (vx + vw / 2, vy + vh / 2)
    check "rings: the view of the test is large enough for a ring in its middle"
      (vw ≥ 260 && vh ≥ 260) s!"{vw} {vh}"
    user check s cx cy
    moved check s vx cy
    context check s cx cy
    interrupted check s cx cy
    settings check s cx cy
    held check s cx cy
  byKey check s
  elsewhere check s

end LeanTests.RingsMouse
