/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Controls for the numbers of a recipe

`#cad` refuses a recipe with a number that leancad's exact arithmetic does not cover
(`CadView.Cad.badNumber?`). Each entry puts one such number at one place of a recipe and asks for
the refusal, or a number that is covered and asks for none. Nothing is measured but the last entry.

## Tags

CAD, exact arithmetic, nested radical, test
-/

open Lean LeanKernel Solid CadView.Cad

namespace NumberForms

/-- A point of the numbers `k`, `k + 1` and `k + 2`. -/
def point (f : Nat → Surd) (k : Nat) : P3 := vec (f k) (f (k + 1)) (f (k + 2))

/-- A surface of each kind as a function of its numbers, with how many it has. -/
def kinds : List (String × Nat × ((Nat → Surd) → Surf)) := [
  ("plane", 4, fun f => .plane (point f 0) (f 3)),
  ("sphere", 4, fun f => .sphere (point f 0) (f 3)),
  ("cylinder", 7, fun f => .cyl (point f 0) (point f 3) (f 6)),
  ("cone", 7, fun f => .cone (point f 0) (point f 3) (f 6)),
  ("torus", 8, fun f => .torus (point f 0) (point f 3) (f 6) (f 7)),
  ("quadric", 9, fun f => .quad (point f 0) (point f 3) (f 6) (f 7) (f 8)),
  ("elliptic cylinder", 9, fun f => .tube (point f 0) (point f 3) (point f 6)),
  ("parabolic cylinder", 9, fun f => .trough (point f 0) (point f 3) (point f 6)),
  ("cubic cylinder", 10, fun f => .wall (point f 0) (point f 3) (point f 6) (f 9)),
  ("oblique cone", 12, fun f => .horn (point f 0) (point f 3) (point f 6) (point f 9)),
  ("ellipsoid", 12, fun f => .egg (point f 0) (point f 3) (point f 6) (point f 9)),
  ("parallel of an ellipse", 13, fun f =>
    .husk (point f 0) (point f 3) (point f 6) (point f 9) false (f 12)),
  ("parallel of an elliptic plate", 10, fun f =>
    .plate (point f 0) (point f 3) (point f 6) (f 9)),
  ("slope round an ellipse", 12, fun f => .eave (point f 0) (point f 3) (point f 6) (point f 9)),
  ("round along an ellipse", 12, fun f =>
    .bead (point f 0) (point f 3) (point f 6) (point f 9) false),
  ("turned conic", 12, fun f =>
    .spun (point f 0) (point f 3) ⟨f 6, f 7, f 8, f 9, f 10, f 11⟩),
  ("turned cubic", 13, fun f =>
    .lathe (point f 0) (point f 3) (f 6, f 7) (f 8, f 9) (f 10, f 11) (f 12)),
  ("saddle", 12, fun f => .saddle (point f 0) (point f 3) (point f 6) (point f 9))]

/-- The number `√-1`, written by hand. -/
def raw : Surd := .ext 0 1 (-1)

/-- Numbers that leancad's exact arithmetic does not cover, one for each reason and each place
inside a number. -/
def notCovered : List (String × Surd) := [
  ("the root of -1", .ext 2 1 (-1)),
  ("the root of 1 - √2", .ext 2 1 (1 - Surd.sqrtRat 2)),
  ("a nested root of 0", .ext 2 1 0),
  ("the root of 0 in a flat sum", .flat ⟨[(0, 1), (1, 1)]⟩),
  ("a root of -1 in the first part", .ext raw 1 (.ext 3 1 (1 + Surd.sqrtRat 2))),
  ("a root of -1 in the factor", .ext 1 raw (.ext 3 1 (1 + Surd.sqrtRat 2))),
  ("a root of -1 under the root", .ext 1 1 (.ext 4 1 (-1))),
  ("roots out of order", .ext (.ext 0 1 3) 1 2),
  ("one root in two places", .ext (.ext 0 1 3) 1 3)]

/-- Numbers that it covers, some written in an unusual way. -/
def covered : List (String × Surd) := [
  ("a flat sum in any order", .flat ⟨[(3, 1), (2, 1)]⟩), ("√4 written so", .flat ⟨[(4, 1)]⟩),
  ("0·√2", .flat ⟨[(2, 0)]⟩), ("√(1 + √2)", .ext 0 1 (1 + Surd.sqrtRat 2)),
  ("two roots in order", .ext (.ext 0 1 2) 1 3),
  ("the cosine of 47.25°", (degrees 47.25).1)]

/-- A block without such a number. -/
def plain : Solid := block (vec 0 0 0) (vec 1 1 1)

/-- The places of a part in a recipe. -/
def places : List (String × (Solid → Solid)) := [
  ("the whole recipe", id),
  ("the left of a union", (· ∪ plain)), ("the right of a union", (plain ∪ ·)),
  ("the left of an intersection", (· ∩ plain)), ("the right of an intersection", (plain ∩ ·)),
  ("the left of a difference", (· \ plain)), ("the right of a difference", (plain \ ·)),
  ("a part of a part", fun s => plain ∪ (plain \ (s ∩ plain)))]

/-- A ball about the origin with the squared radius `x`. -/
def ballOf (x : Surd) : Solid := prim [(.sphere (vec 0 0 0) x, false)] none

/-- True if `#cad` refuses the recipe for one of its numbers. -/
def refused (s : Solid) : Bool := (badNumber? s).isSome

#eval show CoreM Unit from do
  let expect (what : String) (ok : Bool) : CoreM Unit := unless ok do logError m!"failed: {what}"
  expect "every kind of surface is here" <|
    (← getConstInfoInduct ``Surf).ctors.length == kinds.length
  for (kind, size, make) in kinds do
    for i in [0:size] do
      let with_ (x : Surd) := prim [(.plane (vec 0 0 1) 9, false),
        (make fun j => if j == i then x else Surd.ofRat (j + 1 : Nat), true)] none
      expect s!"√-1 as number {i + 1} of the {kind}" (refused (with_ raw))
      expect s!"√2 as number {i + 1} of the {kind}" (!refused (with_ (Surd.sqrtRat 2)))
  for (what, x) in notCovered do expect what (refused (ballOf x))
  for (what, x) in covered do expect what (!refused (ballOf x))
  for (what, put) in places do
    expect s!"√-1 in {what}" (refused (put (ballOf raw)))
    expect s!"no such number in {what}" (!refused (put (ballOf 2)))
  -- the function that `#cad` and the measuring program share gives the refusal, and no measurement
  expect "measureSolid" <| (measureSolid 4 (ballOf raw)) matches .failed _
  unless (← Core.getMessageLog).hasErrors do logInfo "CAD number controls passed"

end NumberForms
