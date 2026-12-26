/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# A cube split in several directions in one feature, and the pieces that are kept

Split by a flat profile from two sides, a cube gives four bodies, and each of them is exact, also
after some were kept or left out. A profile whose pieces hold each other, from all six sides, gives
27 bodies whose recipes are marked exact. With one rounded number or one rounded axis, and where a
file loses or evades the mark of a rounded number, no line may say "exact".
-/
set_option cad.timeout 600000 -- so that no message depends on how long leancad takes
open LeanKernel Solid

def cube : Res Solid :=
  feature do return block (vec (-57/2) (-57/2) (-57/2)) (vec (57/2) (57/2) (57/2))

/-- How the recipes of the bodies are marked, without the scan of the term. -/
def marks (b : Res Bodies) : String :=
  match b with
  | .ok b => ", ".intercalate (b.list.map fun x => s!"{x.name}: {repr x.solid.exactness}")
  | .error e => e.why

def flat : List Leg := [.to (60, 19/2)]

def grid : Res Bodies := feature do
  (← cube).splitEach [
    ("right", .revolved (0, 19/2) flat (a := vec 1 0 0)),
    ("up", .revolved (0, 19/2) flat)]

#cad grid

def two : Res Bodies := feature do (← grid).keep ["grid.right.up", "grid.core"]

#cad two

def one : Res Bodies := feature do (← two).without ["grid.core"]

#cad one

/-- The profile from the height 2 on the axis: a cone, a ball, a cone, a larger ball, and flat. -/
def legs : List Leg :=
  [.to (21/5, 72/5), .arc (0, 0) false (351/25, 132/25), .to (22581/1250, 4246/625),
    .arc (0, 0) true (84/5, 19/2), .to (60, 19/2)]

def ways : Res Bodies := feature do
  (← cube).splitEach [
    ("right", .revolved (0, 2) legs (a := vec 1 0 0)),
    ("left", .revolved (0, 2) legs (a := vec (-1) 0 0)),
    ("back", .revolved (0, 2) legs (a := vec 0 1 0)),
    ("front", .revolved (0, 2) legs (a := vec 0 (-1) 0)),
    ("up", .revolved (0, 2) legs (a := vec 0 0 1)),
    ("down", .revolved (0, 2) legs (a := vec 0 0 (-1)))]

#eval marks ways

/-! One rounded number, one rounded axis. -/

/-- A height near 19/2 with the rounded cosine of 40° in it. -/
def height : Surd := (Angle.ofDegrees 40).cos + 8734/1000

def roundedProfile : Res Bodies := feature do
  (← cube).splitEach [
    ("right", .revolved (0, height) [.to (60, height)] (a := vec 1 0 0)),
    ("up", .revolved (0, 19/2) [.to (60, 19/2)])]

#cad roundedProfile

/-- An axis at 40° to the first one. -/
def tilted : P3 := vec (Angle.ofDegrees 40).cos (Angle.ofDegrees 40).sin 0

def roundedAxis : Res Bodies := feature do
  (← cube).splitEach [
    ("right", .revolved (0, 19/2) [.to (90, 19/2)] (a := tilted)),
    ("up", .revolved (0, 19/2) [.to (90, 19/2)])]

def roundedKept : Res Bodies := feature do (← roundedAxis).keep ["roundedAxis.core"]

#cad roundedKept

def roundedRest : Res Bodies := feature do (← roundedAxis).without ["roundedAxis.core"]

#cad roundedRest

/-- A corner of a profile at 72.1°, by its rounded cosine and sine. The cutter has no mark that says
so, and leancad marks the bodies exact. -/
def corner : Surd × Surd := (20 * (degrees (721 / 10)).1, 20 * (degrees (721 / 10)).2)

def slanted : Res Bodies := feature do
  (← cube).split (.revolved (0, 9) [.to corner, .to (60, corner.2)])

#eval marks slanted
#cad slanted

def slantedKept : Res Bodies := feature do
  (← (← cube).splitEach [("up", .extruded (-60, 0) [.to corner, .to (60, corner.2)])]).keep
    ["slantedKept.up"]

#cad slantedKept

/-! A rounded mark that the file takes off, before and after the three functions. -/

def plate : Solid := block (vec (-8) (-8) 0) (vec 8 8 1)
def seven : Res Solid := feature do plate.cutAround (cylinder (vec 5 0 (-1)) (vec 5 0 2) (1/2)) .z 7
def halves : Res Bodies := feature do (← seven).splitEach [("a", halfSpace (vec 1 0 0) 0)]
def bareFirst : Res Bodies := feature do
  (← seven).bare.splitEach [("a", halfSpace (vec 1 0 0) 0)]
def bareKept : Res Bodies := do
  return ⟨(← (← halves).keep ["halves.a"]).list.map fun x => .of x.name x.solid.bare⟩
def bareRest : Res Bodies := do
  return ⟨(← (← halves).without ["halves.a"]).list.map fun x => .of x.name x.solid.bare⟩

#cad bareFirst
#cad bareKept
#cad bareRest

/-! A tool with a rounded mark that only touches a body: the body stays whole, and is no more exact
than what tells so. -/

def angled : Res Bodies := feature do
  return ⟨[.of "plate" (block (vec 0 0 0) (vec 20 10 4) \ block (vec 10 5 (-1)) (vec 21 11 5)),
    .of "far" (block (vec 0 0 9) (vec 1 1 10))]⟩
def touching : Solid :=
  (block (vec 10 5 0) (vec 20 10 4) ∪ block (vec 0 0 9) (vec 1 1 (19/2))).withMark
    (Angle.ofDegrees 40).mark
def touched : Res Bodies := feature do (← angled).split touching
def touchedEach : Res Bodies := feature do (← angled).splitEach [("a", touching)]
def touchedKept : Res Bodies := feature do (← touchedEach).keep ["plate"]
def touchedRest : Res Bodies := feature do (← touchedEach).without ["far.touchedEach.a"]

#cad touchedKept
#cad touchedRest

#eval marks touched
#eval marks touchedEach
#eval marks touchedKept
#eval marks touchedRest

/-! Bounds wider than a tenth of the volume are not shown beside a value. -/

def wide (width : Rat) : CadView.Cad.VolumeBounds where
  lo := 185193 - width
  hi := 185193 + width
  reached := false
  cells := 1
  about := .recipe
  unsure := false

def row (width : Rat) : CadView.Cad.BodyRow where
  name := "body"
  value? := some (.approximate, .of 185193)
  bounds := .found (wide width) false

#eval (row 2000000).told.volume
#eval (row 9000).told.volume
#eval CadView.Cad.bodiesText #[row 2000000, row 2000000] .apart
