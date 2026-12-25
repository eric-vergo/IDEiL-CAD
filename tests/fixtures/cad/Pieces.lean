/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# A cube split in six directions by one profile, and the pieces that are kept

One feature splits a cube into 27 bodies, and another keeps four of them. With a flat profile every
body is exact. With the profile of a cube whose pieces hold each other every recipe is exact, and
the core too; of the other pieces leancad follows the edges between two cones in floating point, so
they are approximate by themselves. With one rounded number in the profile, with one rounded axis, and
where a file loses or evades the mark of a rounded number, no line may say "exact".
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
    ("left", .revolved (0, 19/2) flat (a := vec (-1) 0 0)),
    ("back", .revolved (0, 19/2) flat (a := vec 0 1 0)),
    ("front", .revolved (0, 19/2) flat (a := vec 0 (-1) 0)),
    ("up", .revolved (0, 19/2) flat (a := vec 0 0 1)),
    ("down", .revolved (0, 19/2) flat (a := vec 0 0 (-1)))]

#cad grid

def four : Res Bodies := feature do
  (← grid).keep ["grid.right.back.up", "grid.back.up", "grid.up", "grid.core"]

#cad four

def rest : Res Bodies := feature do (← four).without ["grid.core"]

#cad rest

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

def core : Res Bodies := feature do (← ways).keep ["ways.core"]

#cad core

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

#cad roundedAxis

def roundedKept : Res Bodies := feature do (← roundedAxis).keep ["roundedAxis.core"]

#cad roundedKept

def roundedRest : Res Bodies := feature do (← roundedAxis).without ["roundedAxis.core"]

#cad roundedRest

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

#cad halves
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

#cad touched
#cad touchedEach
#cad touchedKept
#cad touchedRest

#eval marks touched
#eval marks touchedEach
#eval marks touchedKept
#eval marks touchedRest
