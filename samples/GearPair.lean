/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Two gears in mesh

Two spur gears of module 2 with 20 and 12 teeth, as two bodies. The first stands on the Z axis. The
second stands beside it, at the distance `2 * (20 + 12) / 2`, which is 32, and turned so that a
tooth of the first goes into a gap of the second. The flanks follow the involute within a tolerance,
so the volumes are not exact. The picture takes some time. Change the module and both follow.
-/

open LeanKernel Solid

/-- The module of both gears: the pitch diameter divided by the number of teeth. -/
def m : Rat := 2

/-- The play between the teeth, for gears that are printed. -/
def play : Rat := 1 / 10

/-- The first gear, with a bore for a shaft. -/
def wheel : Res Solid := feature do Gear.spur m 20 10 (bore := 8) (backlash := play)

/-- The second gear beside it. -/
def pair : Res Bodies := feature do
  ((← wheel).bodies "wheel").withBody (← Gear.spur m 12 10 (bore := 8) (backlash := play)
    (beside := 20))

#cad pair
