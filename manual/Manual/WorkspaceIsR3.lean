/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta
import Manual.SpaceTheorems

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "Workspace is R^3" =>
%%%
tag := "workspace-is-real-space"
%%%

The CAD view shows solids. This chapter tells you which points of space a solid is, what has a
proof, and what does not have a proof. `#cad` can also show a set of Mathlib
({ref "workspace-sets"}[Sets of Mathlib]).

# One Theorem to Start With
%%%
tag := "workspace-theorem"
%%%

The theorem `Holds.workspace` in the file `space/Holds.lean` puts the main facts together. All the
sets in it are sets of points of `EuclideanSpace ℝ (Fin 3)`, Mathlib's space of three real
coordinates with the usual distance. It says:

* The three numbers of a point of the kernel are its three coordinates.
* The points that the kernel can write are dense: one of them is in each ball.
* A point is in a union, an intersection or a difference of recipes exactly when it is in one of
  the two, in the two, or in the first and not in the second.
* The solid of a recipe is the closure of the interior of its set of points. This is the
  definition, and the theorem only repeats it.
* The solid of a ball is all points whose distance from the center is not more than the radius.
* The solid of a block is all points with each coordinate between those of its corners.

The name of this chapter means these six facts and no more. The theorem does not say that each set
is the solid of a recipe. It does not say that the volume, the area and the faces that the kernel
reports are correct for each part. No theorem says that.

In the statement, `Fit` is a condition on numbers and points. It says that the kernel's expression
is in normal form: the number under each square root is positive, and the roots are in a fixed
order. A rational number has this form.

The file `space/Gallery/CornerCut.lean` shows these facts for one part, a cube without the part
that is in a ball. Open it in the app and select *View > CAD Layout*. The theorem `cornerCut_set` is
a row below the part. It gives the solid of the part as a set of points of space, with
inequalities. When the check of the app is complete, the row shows a double tick.

# From a Recipe to a Set of Points
%%%
tag := "workspace-recipe"
%%%

leancad is the kernel that calculates the solids of the CAD view. A solid is a *recipe*: a block, a
ball or a different shape with exact numbers, and unions, intersections and differences of recipes.

The proofs of leancad give each recipe a set of points of `EuclideanSpace ℝ (Fin 3)`. This is
Mathlib's space of three real coordinates with the usual distance. The points of a block are the
points between its corners, and the points of a union are the points of one part or of the other
part.

A difference of two sets can have loose parts, for example a face without the solid behind it. For
this reason, *the solid* of a recipe is the closure of the interior of its point set. The
statements write this set as `s.regular`, and the point set as `s.points`.

The kernel writes a coordinate with rational numbers, `+`, `-`, `·`, `/` and square roots. Thus
the kernel cannot write each point of space. But such points are in each ball, and the size of the
ball is not important.

# Three Solids
%%%
tag := "workspace-pictures"
%%%

Each picture shows a file and its solid in the CAD view. The CAD view draws triangles that are near
the solid. Thus a picture is an approximation, and it is not a part of a theorem.

:::shot "space-ball" "A file with a ball, and the ball in the CAD view"
The unit ball. The theorem `Holds.ball` tells you that a ball is a closed ball of Mathlib.
`Holds.unitBall` tells you that the volume that the kernel reports is correct for this ball.
:::

:::shot "space-difference" "A cube without the part that is in a ball, in the CAD view"
A cube without the part that is in a ball. The theorem `Holds.combined` is about a difference. The
part of the ball's surface that you see is in the solid, because a solid contains its boundary. The
theorem in the file `space/Gallery/CornerCut.lean` is about this part.
:::

:::shot "space-torus" "A file with a torus, and the torus in the CAD view"
A torus. The theorem `Holds.torus` tells you its set of points.
:::

# A Round of One Edge
%%%
tag := "workspace-round"
%%%

The chapter so far is about recipes that you write. An operation such as a round makes a new recipe
from an old one. leancad has a theorem about one case, `LeanKernel.Spec.round_of_readsRight`.

Take a solid whose faces are all flat, and round one straight outer edge of it with a radius above
0. If the kernel gives a solid, it is the old solid without some points near the edge. These are
exactly the points that no ball of that radius can reach when the ball is in the corner between the
two faces of the edge.

This is proved where these conditions are true:

1. The kernel rounds this one edge alone. No other edge is selected, and none continues smoothly
   from it.
2. The kernel read the edge correctly: its two ends, its two faces, the directions along the faces
   and the directions out of them. An exact test tells if this is true.
3. The ball touches each of the two faces before that face ends. Thus it does not roll on across a
   different face.
4. After the two ends of the edge, the solid has nothing in the part of the corner that the round
   changes.

The numbers and the surfaces of the recipe must also be well formed.

*The app does not test these conditions for your part.* It does not run the test of condition 2, and
it does not check conditions 3 and 4. Thus it cannot tell you that the theorem covers a round in
your file, and no message says so. Conditions 1 to 3 are shown to be true for one edge of a block of
4 by 2 by 3 with the radius 1.

The theorem is in leancad's package of proofs and uses only the three axioms below. It is not in the
list of this chapter, and the gate of that list does not give it to the two more checkers.

# What the Marks of This Chapter Tell
%%%
tag := "workspace-marks"
%%%

In the list below, *Proved* tells you these things:

* Lean accepted the theorem. It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
* con-leche and con-ron, two more checkers of the Lean toolchain, accepted an export of the theorem
  with all that it uses. The parts from Mathlib are in the export.
* The gate of the package compared the statement, and the definitions that it uses, with a record in
  the repository (`space/definitions.txt`).

The marks do not tell you that a statement says what you expect. For that, read the statement.

*The volume and the area that `#cad` shows as "exact" do not have a general proof.* That the
kernel reports the correct volume for each recipe is an open goal, and the same is true for the
area. The list has a theorem for some solids. For the area that the kernel reports, there is a
theorem for one solid, the unit cube.

{include 1 Manual.SpaceTheorems}
