import CadView
import SketchView

/-!
# A part of four bodies

Three pieces of a cube cut by a sketch turned about an axis, and a ball with holes, rounded and cut. The
state of each of its features takes long. `tests/gui/app-flows.sh cad-early` clicks in it early.
-/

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
  place p1 (-28.5) (-28.5)
  place p2 28.5 (-28.5)
  place p3 28.5 28.5
  place p4 (-28.5) 28.5
  horizontal s1
  vertical s2
  horizontal s3
  vertical s4
  across o [s1, s2, s3, s4] 57
  west p1 o
  south p1 o
  east p2 o
  north p3 o

def cube : Res Solid := feature do sketch1.extrude (-57 / 2) (57 / 2)

def profile : Sketch := open Sketch.Build in sketch (plane := .xz) do
  let o ← point "O"
  let p5 ← point "p5"
  let p6 ← point "p6"
  let _ ← segment "s5" p5 p6
  let p7 ← point "p7"
  let p8 ← point "p8"
  let a3 ← arc "a1" p8 p7 p6
  let p9 ← point "p9"
  let _ ← segment "s6" p7 p9
  let p10 ← point "p10"
  let p11 ← point "p11"
  let a4 ← arc "a2" p11 p9 p10
  let p12 ← point "p12"
  let s16 ← segment "s7" p10 p12
  let p13 ← point "p13"
  let p14 ← point "p14"
  let s12 ← segment "s8" o p13
  let s13 ← segment "s9" p13 p14
  let s14 ← segment "s10" p14 o
  let s15 ← segment "s11" o p5
  fix o 0 0
  place p5 0 2
  place p6 4.2 14.4
  place p7 14.3 4.7
  place p8 0.3 0.3
  place p9 18.4 6
  place p10 16.8 9.5
  place p11 4.6 2
  place p12 30.1 9.5
  coincident p8 o
  coincident p11 o
  place p13 10.6 0.3
  place p14 10.6 3.7
  construction s12
  construction s13
  construction s14
  construction s15
  horizontal s12
  vertical s13
  vertical s15
  horizontal s16
  distance o p13 17.6
  distance p13 p14 5.7
  radius a3 15
  radius a4 19.3
  onLine p7 s14
  onLine p9 s14
  distanceTo p10 s12 9.5
  distance p10 p12 13.2
  distance o p5 2
  distanceTo p6 s15 4.2

def split1 : Res Bodies := feature do (← cube).splitEach (← profile.revolveCutters .y)

def kept : Res Bodies :=
  feature do (← split1).keep ["split1.up.right.front", "split1.up.right", "split1.up"]

def core : Res Bodies := feature do (← kept).withBody (ball (vec 0 0 0) 14.9)

def flats : Res Bodies :=
  feature do (← core).keptIn (block (vec (-11.4) (-11.4) (-11.4)) (vec 11.4 11.4 11.4)) (only := ["core"])

def hx : Res Bodies :=
  feature do (← flats).cutBy (cylinder (vec 3.5 0 0) (vec 20 0 0) 1.3) (only := ["core"])

def hy : Res Bodies :=
  feature do (← hx).cutBy (cylinder (vec 0 3.5 0) (vec 0 20 0) 1.3) (only := ["core"])

def hz : Res Bodies :=
  feature do (← hy).cutBy (cylinder (vec 0 0 3.5) (vec 0 0 20) 1.3) (only := ["core"])

def hmx : Res Bodies :=
  feature do (← hz).cutBy (cylinder (vec (-3.5) 0 0) (vec (-20) 0 0) 1.3) (only := ["core"])

def hmy : Res Bodies :=
  feature do (← hmx).cutBy (cylinder (vec 0 (-3.5) 0) (vec 0 (-20) 0) 1.3) (only := ["core"])

def hmz : Res Bodies :=
  feature do (← hmy).cutBy (cylinder (vec 0 0 (-3.5)) (vec 0 0 (-20)) 1.3) (only := ["core"])

def clearance : Res Bodies := feature do (← hmz).setback ["split1"] 0.1

def roundCorner : Res Bodies :=
  feature do (← clearance).on "split1.up.right.front" fun s => s.filletedOn [.around "cube.top" 4, .around "cube.s1" 4, .around "cube.s2" 4] 1

def roundEdge : Res Bodies :=
  feature do (← roundCorner).on "split1.up.right" fun s => s.filletedOn [.around "cube.top" 4, .around "cube.s2" 4] 1

def foot : Res Bodies :=
  feature do (← roundEdge).cutBy (block (vec (-20) (-20) (-20)) (vec 20 20 11.6)) (only := ["split1.up"])

#cad foot
