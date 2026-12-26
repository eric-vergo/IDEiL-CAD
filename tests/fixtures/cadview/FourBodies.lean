import CadView
import SketchView

/-! Four pieces of a turning cube, in twelve steps: each change of its size or of its profile takes some time. -/

open LeanKernel Solid

def sketch1 : Sketch := open Sketch.Build in sketch (plane := .xy) do
  let o ← point "O"
  let p1 ← point "p1"
  let p2 ← point "p2"
  let p3 ← point "p3"
  let p4 ← point "p4"
  let s1 ← segment "s1" p1 p2
  let s2 ← segment "s2" p2 p3
  let s3 ← segment "s3" p3 p4
  let s4 ← segment "s4" p4 p1
  fix o 0 0
  place p1 (-19.6) (-14.1)
  place p2 20.7 (-14.1)
  place p3 20.7 15.2
  place p4 (-19.6) 15.2
  horizontal s1
  vertical s2
  horizontal s3
  vertical s4
  distance p1 p2 57
  distance p2 p3 57
  distanceTo o s1 28.5
  distanceTo o s2 (57/2)

def cube : Res Solid := feature do sketch1.extrude (-57 / 2) (57 / 2)

def profile : Sketch := open Sketch.Build in sketch (plane := .xz) do
  let o ← point "O"
  let p5 ← point "p5"
  let p6 ← point "p6"
  let _ ← segment "s5" p5 p6
  let p7 ← point "p7"
  let p8 ← point "p8"
  let _ ← segment "s6" p7 p8
  let p9 ← point "p9"
  let p10 ← point "p10"
  let s8 ← segment "s7" p9 p10
  let p11 ← point "p11"
  let a3 ← arc "a1" p11 p7 p6
  let p12 ← point "p12"
  let a4 ← arc "a2" p12 p8 p9
  let p13 ← point "p13"
  let s11 ← segment "s9" o p13
  let p14 ← point "p14"
  let s12 ← segment "s10" o p14
  let p15 ← point "p15"
  let s14 ← segment "s13" o p15
  fix o 0 0
  place p5 0 2
  place p6 4.2 14.5
  place p7 14.3 4.7
  place p8 18.4 6
  place p9 16.8 9.5
  place p10 30.1 9.5
  place p11 1.8 1.9
  place p12 15.5 6.8
  coincident o p11
  coincident o p12
  radius a3 15
  radius a4 19.3
  horizontal s8
  place p13 0.3 26.6
  place p14 35 (-0.4)
  construction s11
  vertical s11
  construction s12
  horizontal s12
  onLine p5 s11
  distance o p5 2
  distanceTo p6 s11 4.2
  distanceTo p11 s8 9.5
  place p15 28.8 7.6
  construction s14
  onLine p7 s14
  onLine p8 s14
  distanceTo p10 s11 30
  distance o p13 25
  distance o p14 30
  distanceTo p15 s11 17.6
  distanceTo p15 s12 5.7

def split1 : Res Bodies := feature do (← cube).splitEach (← profile.revolveCutters .y)

def four : Res Bodies :=
  feature do (← split1).keep ["split1.up.right.front", "split1.up.right", "split1.up", "split1.core"]

def setback1 : Res Bodies := feature do (← four).setback ["split1"] 0.1

def foot : Res Bodies :=
  feature do (← setback1).cutBy (block (vec (-10) (-10) 0) (vec 10 10 11.6)) (only := ["split1.up"])

def screw : Res Bodies :=
  feature do (← foot).on "split1.up" fun s => s.drilledOn (.face "cube.top") [(0, 0)] (.through 3.4 (head := .counterbore 6.2 12))

def seat : Res Bodies :=
  feature do (← screw).on "split1.up" fun s => s.drilledOn (.face "cube.top") [(0, 0)] (.blind 12 2)

def roundCorner : Res Bodies :=
  feature do (← seat).on "split1.up.right.front" fun s => s.filletedOn [.around "cube.top" 4, .around "cube.s1" 4, .around "cube.s2" 4] 1

def roundEdge : Res Bodies :=
  feature do (← roundCorner).on "split1.up.right" fun s => s.filletedOn [.around "cube.top" 4, .around "cube.s2" 4] 1

def roundCentre : Res Bodies :=
  feature do (← roundEdge).on "split1.up" fun s => s.filletedOn [.edge "cube.top" "split1.left.s7", .edge "cube.top" "split1.back.s7", .edge "cube.top" "split1.right.s7", .edge "cube.top" "split1.front.s7"] 1

#cad roundCentre
