/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunFeatureOps
import LeanTests.Support

/-!
# The planes of sketches: their text, their frames, the pointer and the form

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.SketchPlanes.run`).
-/

namespace LeanTests.SketchPlanes

open Ideil Ideil.Core Ideil.UI
open LeanTests.Support (Check)

/-- True when `a` and `b` are the same place, but for rounding. -/
private def near (a b : Cad.Vec3) : Bool := Cad.V.norm (Cad.V.sub a b) < 1e-9

/-- Planes as text. -/
private def texts (check : Check) : IO Unit := do
  for (t, base, offset, turn) in #[(".xz", ".xz", "0", 0), (".offset .xy 3", ".xy", "3", 0),
      ("(.offset .xy (-3))", ".xy", "-3", 0), (".turned .yz", ".yz", "0", 1),
      (".turned (.offset (.face slab (.face \"slab.top\")) (1/2)) 3",
        ".face slab (.face \"slab.top\")", "1/2", 3)] do
    let p := Cad.PlaneText.ofText t
    check s!"planes: {t} is read" (p.base == base && p.offset == offset && p.turn == turn)
      s!"{repr p}"
    check s!"planes: {t} is written and read again" (Cad.PlaneText.ofText p.text == p) p.text
  let two := Cad.PlaneText.ofFace "slab" #["a.top", "b.top"]
  check "planes: a face with two names" ((Cad.PlaneText.ofText two).onFace? ==
    some ("slab", #["a.top", "b.top"])) two
  check "planes: code of its own has no form" ((Form.ofSketchPlane? "myPlane 3").isNone) ""
  let some vs := Form.ofSketchPlane? ".turned (.offset .xz 5) 2"
    | check "planes: the values of the form" false ""
  check "planes: the values of the form"
    (Form.Values.text vs "offset" == "5" && Form.Values.choice vs "turn" == "2") ""

/-- Frames, which are those of leancad. -/
private def frames (check : Check) : IO Unit := do
  for b in Cad.BasePlane.all do
    let f := b.frame
    check s!"planes: {b.title} is right-handed" (near (Cad.V.cross f.i f.j) f.k) ""
    let g := Cad.Frame.ofPlane (f.point (3, 4)) f.k
    check s!"planes: the frame of a face in {b.title} is the plane's own"
      (near g.o f.o && near g.i f.i && near g.j f.j) s!"{repr g}"
    let c := ({ target := f.o, half := 10 } : Cad.Camera).square f
    let (u, v) := c.project (f.point (5, 2))
    check s!"planes: the camera square at {b.title} has x to the right and y up"
      ((u - 0.5).abs < 1e-9 && (v - 0.2).abs < 1e-9) s!"{u} {v}"
    check s!"planes: four quarter turns of {b.title} change nothing"
      (near ((((f.turned 1).turned 1).turned 1).turned 1).i f.i && near (f.turned 1).i f.j) ""
  let c := ({ target := ⟨0, 0, 0⟩, half := 40 } : Cad.Camera).standard .iso
  for b in Cad.BasePlane.all do
    -- a place of the square that the other two do not hide
    let hit := #[(15.0, 15.0), (15.0, -15.0), (-15.0, 15.0), (-15.0, -15.0)].any fun p =>
      let (u, v) := c.project (b.frame.point p)
      Cad.planeAt? (c.ray u v) 22 == some b
    check s!"planes: {b.title} can be pointed at from a corner" hit ""

/-- The run of the module. -/
def run (check : Check) : IO Unit := do
  texts check
  frames check

end LeanTests.SketchPlanes
