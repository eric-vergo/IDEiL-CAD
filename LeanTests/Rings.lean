/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.PxRing
import Ideil.UI.Config
import Ideil.UI.ThemeSpec
import LeanTests.Support.Check

/-!
# The parts of a ring: strokes, places, icons, drawing, settings

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.Rings.run`). The gestures of
a user are in `LeanTests/RingsMouse.lean`; here are the functions under them:

* the place that a stroke marks, against the angle of each stroke in a square of 121 by 121 points,
  and the shortest stroke that counts;
* where a ring is drawn near each edge, in a corner and in a view too small for it;
* a gesture step by step: marks before and after the ring shows, the way back, the release;
* the arrow keys, also over empty places;
* the drawn icons: each parses, draws something, and stays inside its square;
* the drawing: what is there, where, and in which colours, in a dark and a light theme;
* the settings: the lines are kept, bad values are ignored, the values stay in their bounds.
-/

namespace LeanTests.Rings

open Ideil.Core Ideil.Term Ideil.UI Ideil.UI.Ring
open LeanTests.Support (Check)

private def slot (c : Command) (icon name : String) : Slot := { command := c, icon, name }

/-- A ring of eight commands. -/
def eight : Vector (Option Slot) 8 :=
  #v[some (slot .cadTop "view-top" "Top View"), some (slot .cadRight "view-right" "Right View"),
     some (slot .cadIso "view-iso" "Isometric View"), some (slot .cadFront "view-back" "Back View"),
     some (slot .cadFront "view-bottom" "Bottom View"),
     some (slot .cadFront "view-front" "Front View"), some (slot .cadFit "screen-full" "Fit View"),
     some (slot .cadFront "view-left" "Left View")]

private def pressAt (x y : Int) (which : Which := .user 0) : Open :=
  { which, slots := eight, press := (x, y), pressMs := 1000, title := "Views" }

private def strokes (check : Check) : IO Unit := do
  -- the angle, clockwise from north, in eighths of a turn
  let mut wrong : Array (Int × Int) := #[]
  for i in [0:121] do
    for j in [0:121] do
      let dx : Int := i - 60
      let dy : Int := j - 60
      if dx == 0 && dy == 0 then continue
      let a := Float.atan2 (Float.ofInt dx) (Float.ofInt (-dy)) / (2 * 3.14159265358979323846) * 8
      let want := (a + 8.5).floor.toUInt64.toNat % 8
      if (sector dx dy).val != want then wrong := wrong.push (dx, dy)
  check "ring: the sector of a stroke is that of its angle" wrong.isEmpty s!"{wrong.extract 0 5}"
  let k : Look := {}
  let o := pressAt 400 300
  check "ring: a stroke of 14 points marks, one of 13 does not"
    (o.markAt k 414 300 == some 2 && o.markAt k 413 300 == none &&
      o.markAt k 410 310 == some 3 && o.markAt k 409 309 == none) ""
  -- the middle of each button is in its own sector
  check "ring: each button lies in the sector of its command"
    ((List.finRange 8).all fun i => let (dx, dy) := offset k.ringRadius i; sector dx dy == i) ""

private def placing (check : Check) : IO Unit := do
  let k : Look := {}
  check "ring: 228 points across" (2 * k.outer == 228) s!"{2 * k.outer}"
  let view := (200, 100, 720, 546)
  let at_ (x y : Int) := place k view (x, y)
  check "ring: in the middle it is at the press" (at_ 500 400 == (500, 400)) s!"{at_ 500 400}"
  check "ring: near an edge it is moved inward, 4 points from the edge"
    (at_ 210 400 == (318, 400) && at_ 915 400 == (802, 400) && at_ 500 105 == (500, 218) &&
      at_ 500 640 == (500, 528) && at_ 201 101 == (318, 218)) s!"{at_ 210 400} {at_ 915 640}"
  check "ring: in the middle of a view too small for it"
    (place k (0, 0, 100, 500) (3, 250) == (50, 250)) ""

private def gestures (check : Check) : IO Unit := do
  let k : Look := {}
  let view := (0, 0, 1000, 800)
  let quick := (pressAt 500 400).move k #[] 500 370
  check "ring: a stroke up before the ring shows runs the command there"
    (quick.release == .run ((eight[0]).get!)) ""
  -- a press at the left edge: the ring is drawn at (118, 400)
  let edge := pressAt 10 400
  let before := edge.move k #[] 40 400
  let shown := edge.show_ k view 1160
  let after := shown.move k #[] 40 400
  check "ring: moved in, a stroke counts from the press before it shows"
    (shown.centre? == some (118, 400) && before.marked? == some 2) s!"{shown.centre?}"
  check "ring: moved in, a stroke counts from the drawn centre after it shows"
    (after.marked? == some 6) s!"{after.marked?}"
  check "ring: showing it does not mark the button that lies over the press"
    (((pressAt 26 400).show_ k view 1160).marked? == none) ""
  check "ring: the mark follows when the ring shows under a pointer that has moved"
    ((before.show_ k view 1160).marked? == some 6) ""
  check "ring: a pointer on each drawn button marks it"
    ((List.finRange 8).all fun i =>
      let (dx, dy) := offset k.ringRadius i
      ((pressAt 10 10).show_ k view 1160 |>.move k #[] (118 + dx / 100) (118 + dy / 100)).marked?
        == some i) ""
  let back := (shown.move k #[] 60 400).move k #[] 12 401
  check "ring: back at the press, a release does nothing, also on a moved ring"
    (back.left && back.release == .nothing) ""
  check "ring: a release in the dead zone of a moved ring does nothing"
    ((shown.move k #[] 118 405).release == .nothing) ""
  let ctx := pressAt 500 400 .context
  check "ring: a right click opens the menu, before and after the ring shows"
    (ctx.release == .menu && ((ctx.show_ k view 1160).move k #[] 503 402).release == .menu) ""
  check "ring: out and back opens no menu, also when both are in one event"
    (((ctx.move k #[] 540 400).move k #[] 500 400).release == .nothing &&
      (ctx.move k #[(540, 400)] 500 400).release == .nothing) ""
  let hole := { pressAt 500 400 with slots := eight.set 0 none }
  check "ring: a stroke to an empty place marks nothing and does nothing"
    ((hole.move k #[] 500 300).marked? == none && (hole.move k #[] 500 300).release == .nothing) ""
  check "ring: it appears over 90 ms"
    (shown.appearPct k 1160 == 0 && shown.appearPct k 1205 == 88 && shown.appearPct k 1250 == 100)
    s!"{shown.appearPct k 1205}"
  -- the arrow keys
  let keys (o : Open) (ds : List (Fin 8)) := (ds.foldl (fun o d => o.arrow d) o).marked?
  check "ring: the arrow keys mark: up, then right goes round to the east"
    (keys shown [0] == some 0 && keys shown [0, 2] == some 1 && keys shown [0, 2, 2] == some 2 &&
      keys shown [0, 2, 2, 2] == some 2 && keys shown [0, 6] == some 7 &&
      keys shown [0, 4] == some 4) ""
  check "ring: the arrow keys step over an empty place"
    (keys { shown with slots := eight.set 1 none } [0, 2] == some 2 && keys hole [0] == some 1) ""

/-- The grid of an icon in a mask of 40 pixels, with a rim of one pixel around it. -/
private def icon40 : PathFill.Viewport :=
  { vbW := 16, vbH := 16, w := 38, h := 38, x := 1, y := 1, aspect := "none" }

private def icons (check : Check) : IO Unit := do
  for (name, _) in RingIcons.table do
    let ms := RingIcons.masks name 18 200
    let mut ink := 0
    let mut rim := 0
    let mut bad := ms.isEmpty
    for m in ms do
      match PathFill.mask m.data icon40 40 40 with
      | none => bad := true
      | some px =>
        for i in [0:40] do
          for j in [0:40] do
            let v := (px.get! (40 * i + j)).toNat
            if i == 0 || j == 0 || i == 39 || j == 39 then rim := rim + v else ink := ink + v
    -- at least the area of a line of one point across the icon
    check s!"ring icons: {name} draws inside its square" (!bad && rim == 0 && ink > 36 * 2 * 255)
      s!"ink {ink} rim {rim} bad {bad}"
    check s!"ring icons: the ops of {name} have its masks"
      ((RingIcons.ops name 0 0 18 200 .default 255).map (fun | .bitmap k .. => k | _ => "") ==
        ms.map (·.key) && ms.all (·.key.utf8ByteSize ≤ 63)) ""
  check "ring icons: a name of no drawn icon draws nothing"
    ((RingIcons.masks "refresh" 18 200).isEmpty &&
      (RingIcons.ops "refresh" 0 0 18 200 .default 255).isEmpty) ""

private def drawing (check : Check) : IO Unit := do
  let view := (0, 0, 1000, 800)
  let themes := [("dark", Theme.ofSpec .dark2026), ("light", Theme.ofSpec .light2026)]
  for (label, theme) in themes do
    let x : PxRing.Ctx :=
      { theme, metrics := { icons := true }, dpi := 200, look := {}, now := 2000 }
    let ink := PxRing.inks theme
    let contrast := match ink.mark, ink.markInk with
      | .rgb r g b, .rgb r' g' b' => Color.contrast ⟨r, g, b⟩ ⟨r', g', b'⟩ | _, _ => 0
    check s!"ring drawing: the icon on the marked button reads ({label})" (contrast ≥ 4.5)
      s!"{contrast}"
    let o := pressAt 500 400
    check s!"ring drawing: nothing before it shows ({label})"
      ((PxRing.draw x o).isEmpty && (PxRing.masks x o).isEmpty) ""
    let o := (o.show_ {} view 1160).move {} #[] 500 340
    let ops := PxRing.draw x o
    let discs := ops.filterMap fun
      | .shift dx dy (.rect 0 0 36 36 c 18 a) => some (dx, dy, c, a) | _ => none
    check s!"ring drawing: eight buttons, the one to the north filled with the accent ({label})"
      (discs.size == 8 && discs[0]? == some (48200, 29000, ink.mark, 255) &&
        (discs.extract 1 8).all fun (_, _, c, _) => c == ink.bg) s!"{repr discs}"
    let texts := ops.filterMap fun | .shift _ _ (.text _ _ t _ _ w _) => some (t, w) | _ => none
    check s!"ring drawing: the hub has the name of the marked command ({label})"
      (texts == #[("Top View", 600)]) s!"{texts}"
    let idle := PxRing.draw x (o.move {} #[] 500 400)
    check s!"ring drawing: with nothing marked, the hub has the ring's name ({label})"
      (idle.any fun | .shift _ _ (.text _ _ "Views" _ c _ _) => c == ink.dim | _ => false) ""
    let keys := (PxRing.masks x o).map (·.key)
    check s!"ring drawing: every mask that is drawn is asked for ({label})"
      (ops.all fun | .bitmap k .. => keys.contains k | _ => true) ""
    let far := slot .cadTop "view-top" "A command with a name that is far too long for a hub"
    let long := { o with slots := o.slots.set 0 (some far) }
    check s!"ring drawing: a name too long for the hub ends in … ({label})"
      ((PxRing.hubText x long).endsWith "…" &&
        x.metrics.widthPt 12 600 (PxRing.hubText x long) ≤ x.look.hubRoom) ""

private def settings (check : Check) : IO Unit := do
  let text := "ring1 = cadTop,cadRight,,cadFit\nringRadius = 110\nringTrack = 0\nringDelay = 5000\n"
  let c := UIConfig.ofText text
  check "ring settings: the lines of the file are kept as written"
    (c.rings == #[some "cadTop,cadRight,,cadFit", none, none] && UIConfig.ofText c.toText == c)
    c.toText
  let k := Look.ofValues c.ringLook
  check "ring settings: the values are cut to their bounds"
    (k.ringRadius == 110 && !k.track && k.delayMs == 1000 && k.buttonSize == 36) s!"{repr k}"
  let c := UIConfig.ofText <| "ringRadius = wide\nringRadius = -4\nringWidth = 9\n" ++
    "ringBorder = 1\nringBorder = 2\n"
  check "ring settings: a bad value and an unknown name are ignored, the last value counts"
    (c.ringLook == #[("border", 2)]) s!"{c.ringLook}"
  check "ring settings: a line of more than 1000 characters is ignored"
    ((UIConfig.ofText s!"ring2 = {"".pushn 'a' 1001}\n").rings == #[none, none, none]) ""
  check "ring settings: every key names a field of the look, with bounds"
    (ringLookKeys.all fun (_, f) => (({} : Look).set? f 0).isSome) ""
  check "ring settings: no set of values lets neighbouring buttons overlap"
    (let k := Look.ofValues #[("ringRadius", 0), ("buttonSize", 999), ("iconSize", 99)]
     k.buttonSize * 1000 ≤ k.ringRadius * 765 && k.iconSize < k.buttonSize) ""
  check "ring settings: the default look when the file says nothing"
    (Look.ofValues #[] == ({} : Look)) ""

/-- The unit. -/
def run (check : Check) : IO Unit := do
  strokes check
  placing check
  gestures check
  icons check
  drawing check
  settings check

end LeanTests.Rings
