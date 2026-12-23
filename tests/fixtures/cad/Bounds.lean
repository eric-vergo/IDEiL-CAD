/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Bounds on the volume in the messages of `#cad`

Solids whose volumes are known. `BoundsText.lean` reads the messages and compares each number with its
± with the volume that the line of the command names. Where the line names a mark, the message has to
say beside the bounds that they are of a recipe with that mark, and where it says `can round`, that they
are of a recipe that can hold rounded numbers; on no other line does the label have such words.
-/

open LeanKernel Solid

/-- A block with a hole through a ball that is cut out of it, off the ball's middle: their common curve
is traced in floating point. -/
def pitted : Solid := block (vec 0 0 0) (vec 1 1 1) \
  (ball (vec (1/2) (1/2) (3/4)) (1/3) ∪ cylinder (vec (1/3) (2/5) (-1)) (vec (1/3) (2/5) 2) (1/5))

/-- A block that is turned by an angle inside a definition. The command measures no angle here. -/
def turnedInside : Solid :=
  block (vec (-1) (-1) 0) (vec 1 1 3) ∩ halfSpace (vec (degrees 37).1 (degrees 37).2 0) 0

set_option cad.timeout 60000

#cad block (vec 0 0 0) (vec 2 3 4) -- volume 24
#cad cylinder (vec 0 0 0) (vec 0 0 1) 2 -- volume 12.566370614359
#cad ball (vec 0 0 0) 1 -- volume 4.188790204786
-- no exact value: traced curves
#cad ring (vec 0 0 0) (vec 0 0 1) 2 (1 / 2) ∪ ring (vec 2 0 0) (vec 0 1 0) 2 (1 / 2) -- volume 19.739208802179
-- a boundary that leancad does not measure
#cad ring (vec 0 0 0) (vec 0 0 1) 2 (1 / 2) ∩ halfSpace (vec 1 0 1) 0 -- volume 4.934802200545
-- a bar cut by a plane at an angle that `degrees` rounds: half of it is left
#cad block (vec (-1) (-1) 0) (vec 1 1 3) ∩ halfSpace (vec (degrees 20).1 (degrees 20).2 0) 0 -- volume 6 -- marked rounded
-- recipes that leancad marks: a number, or the boundary that an edge was rounded from, is near the true one
#cad (block (vec 0 0 0) (vec 1 2 3)).turnedBy (.ofDegrees 10) -- volume 6 -- marked rounded
-- the angle is rounded, so the printed interval does not hold the volume at the true angle,
-- 0.00000087266462599805
#cad block (vec 0 0 0) (vec 1 (3 / 1000000) 1) ∩ sectorBy (Angle.ofDegrees (1 / 10000)) -- volume 0.0000008726646260722 -- marked rounded
-- an angle that leancad has exactly
#cad block (vec (-1) (-1) 0) (vec 1 1 3) ∩ halfSpace (vec (degrees 30).1 (degrees 30).2 0) 0 -- volume 6
-- functions that round with no mark on the recipe
#cad turnedInside -- volume 6 -- can round
#cad block (vec (-1) (-1) 0) (vec 1 1 3) ∩ halfSpace (vec (tanDeg 20) 1 0) 0 -- volume 6 -- can round
#cad block (vec (-1) (-1) 0) (vec 1 1 3) ∩ halfSpace (vec (acosDeg (1 / 3)) 1 0) 0 -- volume 6 -- can round
#cad pitted.filleted (fun p => p.x == 1 && p.y == 1) (1 / 10) -- marked approximate
-- a part that is refused has no bounds
#cad block (vec 0 0 0) (vec 2 3 4) ∪ ball (vec 0 0 0) 0
-- a box given by hand that does not hold its part gives none
#cad Solid.prim [(.sphere (vec 0 0 0) 1, false)] (some ⟨(-1/2, -1/2, -1/2), (1/2, 1/2, 1/2)⟩)
-- no bounds when they are turned off
set_option cad.bounds false in
#cad block (vec 0 0 0) (vec 1 3 4)
