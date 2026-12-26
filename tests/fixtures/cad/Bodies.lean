/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Parts of several bodies in `#cad`

What a user sees for a part of several bodies: the volumes added up under the weakest of the labels,
a line for each body, a color for a body, and the refusals. No body and no sum has a stronger label
than the body alone.
-/
set_option cad.timeout 600000 -- so that no message depends on how long leancad takes
open LeanKernel Solid

def cube : Res Solid := feature do return block (vec 0 0 0) (vec 4 4 4)
def lower : Solid := halfSpace (vec 0 0 1) 2
def halves : Res Bodies := feature do (← cube).split lower

#cad halves

/-- The same halves, with the bodies that the tool goes through given. -/
def told : Bodies :=
  (Bodies.mk [.of "cube" (block (vec 0 0 0) (vec 4 4 4))]).splitAs lower "told" ["cube"]

#cad told

set_option cad.bounds false in
#cad told

/-- An exact body, and one that leancad measures in floating point. -/
def uneven : Bodies :=
  ⟨[.of "block" (block (vec 0 0 0) (vec 1 1 1)),
    .of "rings" (ring (vec 0 0 0) (vec 0 0 1) 2 (1 / 2) ∪ ring (vec 2 0 0) (vec 0 1 0) 2 (1 / 2))]⟩

set_option cad.bounds false in
#cad uneven

/-- A body with a box given by hand. -/
def given : Bodies :=
  ⟨[.of "block" (block (vec 0 0 0) (vec 1 1 1)),
    .of "loose" (.prim [(.plane (vec 0 0 1) 1, true)] (some ⟨(0, 0, 0), (1, 1, 1)⟩))]⟩

set_option cad.bounds false in
#cad given

#cad told where "cube.told.inside" := "red"
#cad told where "nobody" := "red"
#cad halves where "halves.inside" := "mauve"
#cad cube where "cube" := "red"

/-- A tool that goes through no body. -/
def untouched : Res Bodies := feature do (← halves).split (halfSpace (vec 0 0 1) 9)

#cad untouched

/-- A body whose name rests on a proof that is missing. -/
def unproved : Bodies := ⟨told.list.map fun x => .of (Fin.mk 0 (sorry : 0 < 1)).val.repr x.solid⟩

#cad unproved

#cad (⟨[]⟩ : Bodies)

set_option cad.bounds false

/-- An exact block. -/
def part : Solid := block (vec 0 0 0) (vec 1 1 1)

-- A split says itself how exact the boundaries are that it decides by.
#cad let _ := @LeanKernel.Bodies.split; part
#cad let _ := @LeanKernel.Solid.split; part

/-- Two crossing rings, whose common edges are traced in floating point. -/
def crossing : Solid := ring (vec 0 0 0) (vec 0 0 1) 2 (1 / 2) ∪ ring (vec 0 0 0) (vec 1 0 0) 2 (1 / 2)

/-- An exact ball that fits into the rings, which go through another body only. Their traced boundary
decides that the ball is whole, so it is approximate. -/
def hub : Res Solid := do
  (← (Bodies.mk [.of "hub" (ball (vec 0 0 0) (3 / 2)),
    .of "post" (block (vec (-3) (-1) (-1)) (vec (-1) 1 1))]).split crossing).body "hub"

#cad hub

-- What takes the boundary out of a body, or decides by it without such a mark, makes the label weaker.
#cad let _ := @LeanKernel.Body.cut; part
#cad let _ := @LeanKernel.Body.isEmpty; part
#cad let _ := @LeanKernel.Body.box?; part
#cad let _ := @LeanKernel.Body.boundary; part
#cad let _ := @LeanKernel.Body.measures; part
#cad let _ := @LeanKernel.Body.rec fun _ => Nat; part
#cad let _ := @LeanKernel.Body.recOn fun _ => Nat; part
#cad let _ := @LeanKernel.Body.casesOn fun _ => Nat; part

-- Making a body does not, and neither does its solid.
#cad (Body.of "x" part).solid

/-- The bodies of `told`, taken apart. -/
def takenApart : Bodies := ⟨told.list.map fun | ⟨n, s, b, _, _, _, _⟩ => if b.get.isOk then .of n s else .of "" s⟩

#cad takenApart

/-- The bodies of `told`, with a field read by its place. -/
def byPlace : Bodies := ⟨told.list.map fun x => if x.3.get.isOk then x else .of "" x.solid⟩

#cad byPlace

/-- A split that the file makes of leancad's parts, without the marks. -/
def cutOnly : Res Bodies := do
  return ⟨(← told.list.mapM fun x => x.cut (halfSpace (vec 1 0 0) 2) [] "cutOnly").flatten⟩

#cad cutOnly

/-- A split that the file has under leancad's name, with a wrong decision. -/
def Mine.Bodies.split (b : Bodies) : Bodies := ⟨b.list.filter fun x => (floatRat 0.1 < 1 : Bool) && x.name != ""⟩

#cad Mine.Bodies.split told

/-- A name that imitates a line of the message: it stays on one line and stands in quotes. -/
def imitated : Bodies := ⟨[.of "x: 5, exact, not proved (guaranteed)\n  y" part]⟩

#cad imitated

/-! A cube taken apart by two cuts, as a user writes it: four exact bodies. A third cut would need
more of Lean's kernel than a command may use. -/

def solidCube : Res Bodies := feature do return ⟨[.of "cube" (block (vec 0 0 0) (vec 4 4 4))]⟩
def x1 : Res Bodies := feature do (← solidCube).split (halfSpace (vec 1 0 0) 2)
def y1 : Res Bodies := feature do (← x1).split (halfSpace (vec 0 1 0) 2)

#cad y1

/-! ### Bodies that overlap

The volumes are added up only where all bodies are shown to be apart, whatever made them. -/

/-- The piece above, whose foot reaches towards the centre. -/
def above : Solid := cylinder (vec 0 0 12) (vec 0 0 20) 6

/-- A ball that the foot of the other body reaches into. -/
def core : Res Bodies := feature do above.withBody (ball (vec 0 0 0) 15)

#cad core

/-- The ball with a flat under the foot. -/
def flat : Res Bodies := feature do
  (← core).keptIn (block (vec (-15) (-15) (-15)) (vec 15 15 12)) (only := ["core"])

#cad flat

/-- Two halves, and the faces of the cut moved out, each into the other body. -/
def swollen : Res Bodies := feature do (← halves).setback ["halves"] (-1 / 10)

#cad swollen

/-- Two approximate bodies that touch: nothing exact tells whether they overlap. -/
def near : Bodies :=
  ⟨[.of "a" ((ball (vec 0 0 0) 2).withMark .approximate), .of "b" (ball (vec (12 / 5) (16 / 5) 0) 2)]⟩

set_option cad.bounds false in
#cad near

/-- An approximate body in an exact one: they only seem to overlap. -/
def inside : Bodies :=
  ⟨[.of "a" (block (vec 0 0 0) (vec 2 2 2)),
    .of "b" ((block (vec 1 1 1) (vec 3 3 3)).withMark .approximate)]⟩

set_option cad.bounds false in
#cad inside

/-- The same beside it: no overlap is found, and the sum claims no more. -/
def beside : Bodies :=
  ⟨[.of "a" (block (vec 0 0 0) (vec 2 2 2)),
    .of "b" ((block (vec 5 5 5) (vec 6 6 6)).withMark .approximate)]⟩

#cad beside

/-- Two balls that overlap, with boxes given by hand that do not hold them: no box tells that they
are apart. -/
def lying : Bodies :=
  ⟨[.of "a" (.prim [(.sphere (vec 0 0 0) 4, false)] (some ⟨(0, 0, 0), (1, 1, 1)⟩)),
    .of "b" (.prim [(.sphere (vec 1 0 0) 4, false)] (some ⟨(9, 0, 0), (10, 1, 1)⟩))]⟩

set_option cad.bounds false in
#cad lying
