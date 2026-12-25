/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Proofs.Assembly.Examples

/-!
# A shaft in its hole, for every size in the tolerances

A shaft of a diameter from 9.986 to 9.995, and a hole from 10 to 10.015. The first two theorems are
about sets and not about one part: the diameters `d` and `D` are any real numbers in the tolerances,
and `z` says how far the shaft is pushed in. The third is about solids of the kernel, with any sizes
in the tolerances that the kernel can write. The shaft is on the axis of the hole, and both are
round and straight. Errors of form and position are not covered.
-/

open LeanKernel Solid Assembly Set

namespace Gallery.Shaft

/-- For every shaft from 9.986 to 9.995 and every hole from 10 to 10.015, however far the shaft is
pushed in, the two do not overlap, and each point of the shaft is at least 0.0025 from each point of
the plate. -/
theorem shaft_runs : ∀ d ∈ Icc (9.986 : ℝ) 9.995, ∀ D ∈ Icc (10 : ℝ) 10.015, ∀ z : ℝ,
    Disjoint (interior (shaft d 30 z)) (interior (holed 20 12 D)) ∧
    ∀ x ∈ shaft d 30 z, ∀ y ∈ holed 20 12 D, 0.0025 ≤ dist x y :=
  Examples.Assembly.shaft_runs

/-- It is not so that every shaft and every hole in these tolerances keep a gap of 0.003. -/
theorem shaft_not_more : ¬ ∀ d ∈ Icc (9.986 : ℝ) 9.995, ∀ D ∈ Icc (10 : ℝ) 10.015, ∀ z : ℝ,
    Disjoint (interior (shaft d 30 z)) (interior (holed 20 12 D)) ∧
    ∀ x ∈ shaft d 30 z, ∀ y ∈ holed 20 12 D, 0.003 ≤ dist x y :=
  Examples.Assembly.shaft_not_more

/-- The shaft of the diameter `d`, 30 long, whose lower end is at the height `z`. -/
def shaftOf (d z : Surd) : Solid := cylinder (vec 0 0 z) (vec 0 0 (z + 30)) (d * .ofRat (1 / 2))

/-- The plate, 12 thick, with a hole of the diameter `D`. -/
def plateOf (D : Surd) : Solid :=
  block (vec (-20) (-20) 0) (vec 20 20 12) \
    cylinder (vec 0 0 (-1)) (vec 0 0 (12 + 1)) (D * .ofRat (1 / 2))

/-- The same gap for the solids of the kernel, for all sizes in the tolerances that the kernel can
write. -/
theorem solids_run (d D z : Surd) (fd : d.Fit) (fD : D.Fit) (fz : z.Fit)
    (hd : d.val ∈ Icc (9.986 : ℝ) 9.995) (hD : D.val ∈ Icc (10 : ℝ) 10.015) :
    Disjoint (interior (shaftOf d z).regular) (interior (plateOf D).regular) ∧
    ∀ x ∈ (shaftOf d z).regular, ∀ y ∈ (plateOf D).regular, 0.0025 ≤ dist x y := by
  have v := Examples.Assembly.val_nat
  exact fit_of_solids (L := 30) (W := 20) (T := 12) (Surd.fit_ofRat _) (Surd.fit_ofRat _)
    (Surd.fit_ofRat _) (by norm_num) (by norm_num) (by norm_num) (by rw [v]; norm_num)
    (by rw [v]; norm_num) (by rw [v]; norm_num) (by norm_num) fd fD fz hd hD

/-- One shaft and one plate in the tolerances, for a picture: 9.99 in 10.01. -/
def runningShaft : Res Solid := feature do
  return plateOf (1001 / 100) ∪ shaftOf (999 / 100) (-10)

#cad runningShaft

end Gallery.Shaft
