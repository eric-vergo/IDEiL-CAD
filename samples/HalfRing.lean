/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Half a ring

A ring (a torus) cut in two by a slanted plane through its centre. The plane meets the tube in
curves along which leancad measures no face, so there is no exact volume and no area. `#cad` gives
bounds on the volume from the recipe alone. The right value is `π² / 2`, about 4.934802.
-/

open LeanKernel Solid

/-- Half of a ring of radius 2 with a tube of radius 1/2. -/
def halfRing : Solid := ring (vec 0 0 0) (vec 0 0 1) 2 (1 / 2) ∩ halfSpace (vec 1 0 1) 0

#cad halfRing
