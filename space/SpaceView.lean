/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SpaceView.Between
import SpaceView.Show

/-!
# Sets of Mathlib in the 3D view

A file that imports `SpaceView` can give `#cad` a set of Mathlib in Euclidean space, such as
`Metric.closedBall (0 : LeanKernel.Space) 1`. The command shows the solid of the kernel that is this
set, with the theorem that says so, and the volume and the area that the kernel computes for it with
the labels that they have without the theorem. A set between two solids is shown by the two.

* `SpaceView.Between`: a set between two solids.
* `SpaceView.Show`: how `#cad` finds the solid of a set, and what it says when there is none.
-/
