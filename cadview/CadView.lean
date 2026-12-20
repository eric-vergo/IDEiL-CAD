/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Scene
import CadView.Cad

/-!
# CadView

The library of IDEiL's CAD view. A Lean file that imports it gets the command `#cad`
(`CadView.Cad`), which reports leancad's values for a solid with their labels, and the attribute
`cad_proves`. It also holds the neutral scene format (`CadView.Scene`): the geometry a CAD worker
computes for the viewport, as plain numbers and identifiers with nothing to evaluate. IDEiL's
programs import `CadView.Scene` alone, which needs nothing but Lean's core library. The library
depends on leancad and imports nothing of IDEiL, so it builds and is used on its own (`lake build`
in `cadview/`), also with plain Lean in another editor.
-/
