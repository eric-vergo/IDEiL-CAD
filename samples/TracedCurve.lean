/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Traced curves: two linked rings, and a ring cut by a plane

Two rings (tori), each through the hole of the other, without touching. leancad writes no exact
curve for the crossing of two tori, so its tracer decides in floating point whether and where they
meet; it keeps no traced edge here. The values are approximate, and `#cad` says so with a warning
that names the two surfaces.
-/

open LeanKernel Solid

/-- Two rings of radius 2 and tube radius 1/2 at right angles, each through the other's hole. -/
def rings : Solid :=
  ring (vec 0 0 0) (vec 0 0 1) 2 (1 / 2) ∪ ring (vec 2 0 0) (vec 0 1 0) 2 (1 / 2)

#cad rings

/-- A ring cut by an inclined plane through its centre. leancad traces the two curves in which the
plane cuts the ring in floating point and builds the boundary, but it measures no solid with an
edge on a ring, so `#cad` gives leancad's reason as an error at the term. -/
def cutRing : Solid := ring (vec 0 0 0) (vec 0 0 1) 2 (1 / 2) ∩ halfSpace (vec 1 0 1) 0

#cad cutRing
