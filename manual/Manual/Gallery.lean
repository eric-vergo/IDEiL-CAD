/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta
import Manual.GalleryTheorems

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "Parts and Their Theorems" =>
%%%
tag := "gallery"
%%%

A part in the CAD view is a program in Lean, so Lean can prove theorems about it. A theorem is a
statement with a proof, and Lean checks each step of the proof. A test tries some cases. A theorem
is about all the cases that its statement names: for example, all motions of a peg.

This chapter shows parts with their theorems: what shape a part has, how parts fit and move, and
what volume they have. Each entry of the list first tells you in plain words what the theorem says.
Then it gives the limits, and last the exact statement in Lean. You can read the plain words
without the statements.

The first theorem of the list is `Gallery.General.revolvedCircle`: a revolved circle is a torus. It
is about each circle beside the axis that the kernel accepts. The surface is a torus exactly when
the radius is less than the distance of the center from the axis.

Here is a full example: a circle and a line in a sketch, and the circle revolved about the line. The
theorem says that the surface of the part is a torus. It is the file
`space/Gallery/SketchedRing.lean` of the repository:

```
import CadView
import Proofs.TorusTest
import SketchView
open LeanKernel Solid Sketch.Build Metric

def plan : Sketch := sketch do
  let o ← point "O"
  let top ← point "top"
  let c ← point "C"
  let _ ← line "axis" o top
  let ring ← circle "ring" c
  fix o 0 0
  fix top 0 1
  fix c 3 0
  radius ring 1

#sketch plan

def oring : Res Solid := feature do plan.revolve (.line "axis") (plane := .xz)

@[cad_proves oring]
theorem oring_torus : ∃ s, oring = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
    Nonempty (frontier s.regular ≃ₜ Circle × Circle) :=
  torus_of_isTorus (by decide +kernel)

#cad oring
```

`cad_proves` links the theorem to the part. Open the file in the app and select *View > CAD Layout*.
The theorem is a row below the part. When the check of the app is complete, the row shows a double
tick.

# How to Read a Theorem of This Chapter
%%%
tag := "gallery-read"
%%%

*The kernel accepts the part.* The kernel is leancad, which calculates the solids of the CAD view.
The statements write this as `oring = .ok s` and `s.no = none`: the part gives a recipe `s`, and
the kernel has no reason against it. In the examples, each part that a theorem calls accepted is
written with `feature`, as the parts that the app writes. Where the words of a theorem do not say
that the kernel accepts a solid, the theorem does not say it.

*The solid of the part.* `s.regular` is a set of points of Mathlib's Euclidean space, and
`frontier s.regular` is its surface. {ref "workspace-is-real-space"}[Workspace is R^3] tells you
which points these are. The set is closed, thus it contains its surface.

*Numbers and points.* The kernel has its own exact numbers and points. `x.val` is the real number
for the number `x` of the kernel, and `p.toSpace` is the point of space for its point `p`. `x.Fit`
and `p.Fit` tell you that the number or the point is well formed. `Space` is Mathlib's Euclidean
space. `Surd` is the type of these numbers, and `P2` is a pair of them. In the definitions, `E³` is
the same space as `Space`, and `E` is any space with an inner product.

*Other words.* After the theorems of a group, the list gives the definitions of leancad's proofs
that the statements use. The functions that a test calls are in leancad.

*Is a ball, a sphere, a solid torus, a torus.* A solid torus is the shape of a ring with its inside,
and a torus is the surface of a ring. A sphere is the surface of a ball. These words are used here
up to homeomorphism, which the statements write as `≃ₜ`. There is a one-to-one map of one set onto
the other that is continuous, and its inverse is also continuous. Thus an egg is a ball, and a mug
with one handle is a solid torus. A theorem with these words does not tell you the size, the
roundness or the position of a part.

*The volume.* `volume` is Mathlib's volume of a set of points. It is not the number that `#cad`
shows. The app calculates that number, and a theorem here does not tell you that the number is
correct. `ENNReal.ofReal` only puts a real number into the type of Mathlib's volumes.

*The recipe as it is written.* A theorem is about the numbers in the source. If you change a
number, Lean checks the theorem again. If the app marks a part *rounded* or *approximate*, this
mark does not change the theorem, and the theorem does not remove the mark.

# What the Marks of This Chapter Tell
%%%
tag := "gallery-marks"
%%%

In the list below, *Proved* tells you these things:

* Lean accepted the theorem. It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
* con-leche and con-ron, two more checkers of the Lean toolchain, accepted an export of the theorem
  with all that it uses.
* The gate of the package compared the statement, the recipe of the part and the definitions of
  leancad's proofs with a record in the repository (`space/gallery.txt`). The functions of the
  kernel are in this record by name only.

These marks are not the tick of the app. After each save, the app gives the theorems of the file to
con-leche, and shows a tick when con-leche accepts them. An export of a file of this chapter has
hundreds of megabytes. Thus this check is slow, and the status bar shows what it waits for.

The marks do not tell you that a statement says what you expect. For that, read the statement.

The pictures come from the app. The CAD view draws triangles that are near the solid. Thus a picture
is an approximation, and it is not a part of a theorem.

# What *approximate* Beside a Volume Means
%%%
tag := "gallery-approximate"
%%%

`#cad` shows the volume of a part as a number that the app calculates. The word *approximate* beside
it tells you that the app does not claim an exact value. The number can be rounded. For the O-ring,
`#cad` shows "volume about 59.217626, approximate".

The theorem about this O-ring gives the volume 6·π², with no rounding. It does not use the number of
the app, and it does not check that number. The word *approximate* is about the number of the app
only. It does not make the theorem weaker.

In the folder `space/`, `#cad` marks each volume *approximate*. There the app uses the leancad of
this folder, and not its own copy, and it claims an exact value only with its own copy. In a file
without the proofs, the app can mark the same volume *exact, not proved*. The app then calculated a
closed form, such as 6·π², and no proof checks it.

# Try the Files
%%%
tag := "gallery-try"
%%%

The theorems of the list are in the files of the folder `space/Gallery/` of the repository. These
files use leancad's proofs and Mathlib, which are not in the app. Thus you must open the folder
`space/` as the folder of the app, after its libraries are built. The cube is not in the default
build: its proof takes Lean about 14 GB of memory.

In a different place Lean does not find the import of the proofs, and the app shows no part. There
you can keep the part only: remove the theorems with the comments above them, the imports `Proofs…`
and `Gallery…`, and the names after `open` that Lean then does not know, for example `Metric`. This
does not apply to the cube, because its recipe is in leancad's examples.

{include 1 Manual.GalleryTheorems}
