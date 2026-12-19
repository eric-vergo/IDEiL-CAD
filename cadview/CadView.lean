/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Scene

/-!
# CadView

The library of IDEiL's CAD view that Lean files and IDEiL's programs import. It holds the neutral
scene format (`CadView.Scene`): the geometry a CAD worker computes for the viewport, as plain
numbers and identifiers with nothing to evaluate. It imports nothing of IDEiL, so it builds and is
used on its own (`lake build` in `cadview/`).
-/
