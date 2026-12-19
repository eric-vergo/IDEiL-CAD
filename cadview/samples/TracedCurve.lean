/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Two linked rings

Two rings (tori), each through the hole of the other, without touching. leancad writes no curve in
which two tori meet, so it finds whether and where they meet by tracing in floating point. The
values that it reports are then approximate, and `#cad` says so with a warning that names the two
surfaces.
-/

open LeanKernel Solid

/-- Two rings of radius 2 and tube radius 1/2 at right angles, each through the hole of the other. -/
def rings : Solid :=
  ring (vec 0 0 0) (vec 0 0 1) 2 (1 / 2) ∪ ring (vec 2 0 0) (vec 0 1 0) 2 (1 / 2)

#cad rings
