# Solids and the sets of Euclidean space: the package `space/`

A solid in the CAD view is a recipe of leancad: a block, a ball, a cut. leancad's proofs (its folder
`proofs/`) give each recipe a set of points in Mathlib's Euclidean space `EuclideanSpace ℝ (Fin 3)`,
and prove theorems about that set. The package `space/` uses them for three things:

- `#cad` can take a set of Mathlib and show the solid that is this set, with the theorem that says so
  (the library `SpaceView`);
- the manual has a page, "Workspace is R^3", that lists the theorems and the open goals about the
  space of the CAD view (the libraries `Holds` and `SpacePage`);
- the files of `space/Gallery/` are parts with theorems about them, to open in the app, and the manual's
  page "Parts and Their Theorems" shows them (the libraries `Gallery` and `GalleryPage`).

## A package of its own

The package requires `cadview/` by path, leancad and leancad's proofs at one revision, and through the
proofs Mathlib and LeanCert, which finds bounds on functions of one variable (Apache License 2.0).
Nothing requires the package: not `cadview/`, not the root package, not the app. So the app and the
ordinary build stay free of both, and `import CadView` takes no more memory than before.

`scripts/space.sh` has the package's commands. It runs those of `scripts/sketch-proofs.sh` for this
package. `fill` makes the package folder from what is on the machine: leancad and its proofs are
copies, and Mathlib, LeanCert and what they need are links to one built folder without write permission,
which all worktrees read. Nothing is fetched, and neither of the two is built.

## A set in `#cad`

```lean
import SpaceView
#cad (Metric.closedBall (0 : LeanKernel.Space) 1)
```

shows the ball in the CAD view and prints two messages. The first is about the set:

```
Proved: this set is the solid shown.
theorem _cadSet : (Solid.ball …).Represents (Metric.closedBall 0 1)
…
It says nothing about the volume and the area that leancad computes for the solid: they have their own labels.
```

The second is the message that `#cad (Solid.ball 0 1)` prints by itself, with the same labels. A theorem
about the set raises no label of a number.

### How a set gets its solid

`#cad` takes a closed term that is no solid to the functions that carry the attribute `cad_shows`
(`cadview/CadView/Cad/Shown.lean`). `SpaceView.showSet` is such a function. For a set it looks, in this
order, for

1. a recipe whose solid is the set. The tactic `represent` of leancad's proofs finds it, by an instance
   of `LeanKernel.Representable` or by the form of the set (a hull of points, a union);
2. two recipes with the set between their solids, by an instance of `SpaceView.Between`.

With the second, `#cad` shows both solids under the words "The inner solid:" and "The outer solid:". It
says that the set lies between them, never that it is one of them.

A set with neither is an error that names the part that has no recipe and what is missing there: a
number that the kernel cannot write, such as `Real.exp 1`, or a form that no recipe has, such as an
open ball. For `A ∩ B` and `A \ B` it names the form that can be shown, `closure (interior (A ∩ B))`:
the intersection of two boxes that share a face is that face, and no recipe has it.

`SpaceView` imports the part of Mathlib that leancad's proofs of `Represents` and `Sandwiches` use, not
all of Mathlib: each file of the proofs names the modules that it needs. The time to the first picture
is nearly all the import, so a bare `import Mathlib` in one of those files would make it two to three
times as long. A file that needs another part of Mathlib imports it beside `SpaceView`.

A user's own set is shown when the file has an instance for it. When a set has several recipes, instance
search takes one, and the theorem is about that one.

### When it says "Proved"

The library gives a recipe and a proof. `#cad` writes the statement itself, from the very recipe that it
evaluates and the very term that was typed, and adds the theorem to the file. "Proved" stands before it
only when all of these hold (`CadView.Cad.judge`):

- the relation `LeanKernel.Solid.Represents` (or `Sandwiches`) is the one of leancad's proofs. `cadview/`
  does not import them, so it holds a digest of the definition with every definition behind it
  (`CadView.Cad.knownMeanings`). A relation of the same name that says less has another digest;
- the kernel of leancad in the file is the one that `cadview/` was built with;
- the theorem rests on `propext`, `Classical.choice` and `Quot.sound` alone. So it does not rest on
  `sorry`, on compiled code or on an axiom of the file;
- Lean's kernel accepts the theorem again, with every declaration that it uses outside Lean's own
  library, leancad's kernel and Mathlib (`CadView.Cad.recheck`). A declaration that was put into the file
  past the kernel is refused here. The modules of Mathlib that are taken as they were built are those
  that `SpaceView` imports, and `cadview/` holds a digest of their names (`CadView.Cad.knownMathlib`).
  So a module of a project under the name `Mathlib.…` is checked like the rest of the project;
- the scan of each recipe finds no compiled code that need not compute the value of a constant in Lean's
  logic (`CadView.Cad.otherSolid?`). The theorem is about the recipe in Lean's logic, and the drawing and
  the numbers come from compiled code. With `@[implemented_by two] def one`, for example, `#cad` shows
  the solid `two`.

Else the sentence begins "Claimed, not proved:" and gives the reason. Mathlib and Lean's library are
taken as they were built, and the message says so. The check runs in the process that elaborates the
file, so it does not hold against a file whose own code changes that process. The mark of IDEiL's
re-check after a save, which runs outside it (`docs/proved/MARKS.md`), covers the theorem as it covers
every theorem of the file.

The option `cad.claimBudget` limits how many declarations are checked again (20000). Over the limit, the
claim is not called proved.

## The page

`space/Holds.lean` states each theorem of the page in full, and closes it with a theorem of leancad's
proofs. `space/SpacePage/Sections.lean` has the headings, and for each theorem and each open goal one
sentence. `space/axioms.lean` reads the compiled libraries. `bash scripts/space.sh gate` builds these and
all of leancad's proofs, since any file of them can settle a goal of the page, then runs it, and fails when

- a theorem of leancad's proofs says less than it did: `Holds.lean` does not build;
- a definition behind a statement is another one: the record `space/definitions.txt` has the name and a
  digest of each, as far as leancad's kernel and Mathlib. The functions of the kernel and of the library of
  sketches (`sketch/`) are in it by name only, because the theorems are about whatever they compute;
- a theorem of `Holds` is not on the page, or a goal on the page has a theorem for it or against it;
- a goal of leancad's proofs that nothing settles is not on the page;
- a theorem has no mark of con-leche or con-ron for the proof that it has now (`space/marks.tsv`);
- `#cad` says another thing of one of the sets in `space/SetCases.lean`;
- a generated chapter, `manual/Manual/SpaceTheorems.lean` or `manual/Manual/GalleryTheorems.lean`, is
  not what the libraries give.

`bash scripts/space.sh selftest` checks the check, on copies in a temporary folder: a theorem with one
more hypothesis, a theorem with a weaker conclusion, another definition of the solid of a recipe, a goal
that has a theorem, a part of the second page with another number, and a theorem of that page with a weaker
conclusion. Each has to fail with its name.

After a change that is meant: read the differences that the gate prints, then run
`bash scripts/space.sh marks` and `bash scripts/space.sh record`.

`bash scripts/space.sh marks` exports the theorems with all that they use, Mathlib too, and has the two
checkers of the toolchain check the export. The mark is kept beside a digest of the whole proof, so it
does not pass to another proof.

## Parts with their theorems

Each file of `space/Gallery/` has parts written with `feature`, a `#cad` for each, and theorems that
`cad_proves` links to them. A proof is one line where leancad's proofs have a test that Lean's kernel
runs on the recipe (`Solid.isTorus`, `Solid.isConvex`). In the other files it carries a theorem about
one step over to the feature (`LeanKernel.feature_carries_regular`, and `Gallery.features_carry` for two
parts). `Gallery/General.lean` states the general theorems in full, as `Holds.lean` does.
`Gallery/SketchedRing.lean` makes its part from a sketch, so the package requires `sketch/` too.

`Gallery/TurningCube.lean` has neither the part nor the proof: it imports leancad's example and cites the
theorem, whose proof needs about 14 GB of memory. It is a library of its own (`GalleryCube`), which
`lake build` leaves out and the gate builds.

A file of the app imports `CadView` and leancad without this package, but not leancad's proofs, which use
Mathlib. So the files open as part of the folder `space/`, once its libraries are built.

`space/GalleryPage/Sections.lean` has the headings of the page: for each the text, the pictures, the parts
and, for each theorem, what it says and what it does not say, then the definitions of leancad's proofs
that the statements use. The gate treats this page as the first one,
with the record `space/gallery.txt` and the chapter `manual/Manual/GalleryTheorems.lean`. The recipe of
each part is among the definitions of the record, so a changed number is found too. The gate also fails
when a statement is about a part whose source is not under its heading, when it uses a definition of
leancad's proofs that the page neither prints nor explains (`GalleryPage.explained`), or when the file that a picture is
made from (`tests/gui/docs_gallery-*/`) has another source for the part.

`bash scripts/space.sh marks` exports the theorems of the two pages in one file. With the cube among them
each checker needs about 16 GB of memory.

## What is not proved

That the volume and the area which `#cad` prints are those of the solid is an open goal
(`LeanKernel.Spec.volume`, `LeanKernel.Spec.area`). It is proved for single solids, and for a reported
volume that lies between the kernel's bounds the distance of the bounds is a proved limit of the error.
For the area of a report there is a theorem for one solid, the unit cube. The page has these goals in the
same type as the theorems.
