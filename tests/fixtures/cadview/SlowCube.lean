import CadView
import SketchView

/-! A cube cut from six sides by one profile with cones and balls. The points of the profile are roots,
so each of the 27 bodies takes some time. -/

open LeanKernel Solid

def cube : Res Solid := feature do return block (vec (-28) (-28) (-28)) (vec 28 28 28)

def profile : Sketch := open Sketch.Build in sketch (plane := .xz) do
  let o ← point "O"
  let up ← point "up"
  let side ← point "side"
  let a ← point "a"
  let b ← point "b"
  let c ← point "c"
  let d ← point "d"
  let e ← point "e"
  let f ← point "f"
  let u ← segment "u" o up
  let v ← segment "v" o side
  let _ ← segment "s1" a b
  let inner ← arc "inner" o c b
  let _ ← segment "s2" c d
  let outer ← arc "outer" o d e
  let last ← segment "s3" e f
  construction u
  construction v
  fix o 0 0
  place up 0 25
  place side 25 0
  place a 0 2
  place b 4 14.5
  place c 14.5 4
  place d 18.3 5
  place e 16.7 9
  place f 32 9
  vertical u
  horizontal v
  distance o up 25
  distance o side 25
  onLine a u
  distance o a 2
  radius inner 15
  radius outer 19
  distanceTo b u 4
  distanceTo c v 4
  distanceTo d v 5
  distanceTo e v 9
  horizontal last
  distanceTo f u 32

def split1 : Res Bodies := feature do (← cube).splitEach (← profile.revolveCutters .y)

#cad split1
