/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Proofs.Split.Statements
import Sketch.Feature
import SketchProofs.Drawing

/-!
# What is proved about the sketcher

Each definition here is a statement, to be read on its own. The theorem that proves it is named in
its docstring.

A sketch does not in general have finitely many drawings that satisfy its constraints. Take `A` at
`(0, 0)`, `B` at `(2, 0)` and `D` at `(1, 1)`, a point `C` at the distance `√2` from both `A` and
`B`, and a point `E` at the distance `1` from both `C` and `D`. With `C` at `(1, 1)` the two circles
about `C` and `D` are one, and `E` can be anywhere on it. So the statements on uniqueness are about
the constraints together with the choices.

## Main definitions

* `Sketch.Spec.Fits`: a number that `Sketch.fits` accepts has the form leancad's proofs ask for.
* `Sketch.Spec.CosSin`: wherever the sketcher gives an exact cosine and sine, they are right.
* `Sketch.Spec.CheckSound`: values that the exact checker accepts satisfy the sketch, with the
  choices given as exceptions allowed on their boundary.
* `Sketch.Spec.SolveUnique`: the solver's values satisfy a solved sketch, and no other drawing does,
  with the choices that the solver lists as exceptions allowed on their boundary.
* `Sketch.Spec.ProposalUnique`: a proposal that the checker accepts is the one drawing that
  satisfies the sketch, with the same exceptions allowed.
* `Sketch.Spec.RevolveCutterTame`, `Sketch.Spec.RevolveCuttersTame`,
  `Sketch.Spec.ExtrudeCutterTame`: what a sketch cuts, turned about
  an axis or carried straight through, meets the condition of leancad's theorems about splits.
-/

namespace Sketch.Spec

open LeanKernel

/-- A number that `Sketch.fits` accepts is well formed as leancad's proofs ask, so that its exact
sign and equality are those of the real number it denotes. Proved by `Sketch.fits_spec`. -/
def Fits : Prop := ∀ x : Surd, fits x = true → x.Fit

/-- Wherever `Sketch.Exact.cosSin` answers, it gives the cosine and the sine of the angle, both well
formed. Proved by `Sketch.cosSin_spec`. -/
def CosSin : Prop := ∀ (a : ℚ) (z : Surd × Surd), Exact.cosSin a = some z →
  Val.IsTurn Real.cos Real.sin z (a * Real.pi / 180)

/-- **What the exact checker proves.** If the checker accepts the values `v` for the sketch `s`,
with the choices `moot` allowed on their boundary, then the drawing they denote satisfies the sketch
over the real numbers. Proved by `Sketch.check_sound`. -/
def CheckSound : Prop := ∀ (s : Sketch) (v : Values) (moot : List ℕ),
  s.check v moot = true → s.Satisfies moot v.drawing

/-- **A solved sketch has exactly one solution.** If the solver solves the sketch `s`, then its
values satisfy `s` over the real numbers, and every drawing that satisfies `s` agrees with them. In
both halves the choices at the places `sol.moot`, those of steps that found one position only, may
be on their boundary. So the first half does not say that the solver's values meet these choices
strictly, and the second half also covers every drawing that meets all choices strictly. Proved by
`Sketch.solve_unique`. -/
def SolveUnique : Prop := ∀ (s : Sketch) (b : Budget) (sol : Solution), s.solve b = .ok sol →
  s.Satisfies sol.moot sol.values.drawing ∧
    ∀ d : Drawing, s.Satisfies sol.moot d → s.Agree d sol.values.drawing

/-- If the checker accepts the solver's own proposal for `s`, the proposal satisfies `s` and is, up
to `Sketch.Agree`, the only drawing that does, with the choices that the solver lists as exceptions
(`s.proposal.2`) allowed on their boundary. Proved by `Sketch.proposal_unique`. -/
def ProposalUnique : Prop := ∀ s : Sketch, s.check s.proposal.1 s.proposal.2 = true →
  s.Satisfies s.proposal.2 s.proposal.1.drawing ∧
    ∀ d : Drawing, s.Satisfies s.proposal.2 d → s.Agree d s.proposal.1.drawing

/-- What a sketch cuts when it is turned about an axis meets the condition of leancad's theorems
about splits, for every sketch, axis and plane that are not refused. Proved by
`Sketch.tame_revolveCutter`. -/
def RevolveCutterTame : Prop :=
  ∀ (s : Sketch) (axis : Axis) (plane : Plane) (swap : Bool) (t : Cutter),
    s.revolveCutter axis plane swap = .ok t → t.Tame

/-- What a sketch cuts from all six sides meets the same condition, each of its six cutters. Proved
by `Sketch.tame_revolveCutters`. -/
def RevolveCuttersTame : Prop :=
  ∀ (s : Sketch) (axis : Axis) (swap : Bool) (l : List (String × Cutter)),
    s.revolveCutters axis swap = .ok l → Cutter.AllTame l

/-- What a sketch cuts when it is carried straight through all the bodies meets the same condition,
for every sketch and plane that are not refused. Proved by `Sketch.tame_extrudeCutter`. -/
def ExtrudeCutterTame : Prop := ∀ (s : Sketch) (plane : Plane) (swap : Bool) (t : Cutter),
  s.extrudeCutter plane swap = .ok t → t.Tame

end Sketch.Spec
