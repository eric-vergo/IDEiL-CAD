/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Scene.Basic
import CadView.Scene.Format
import CadView.Scene.Encode
import CadView.Scene.Decode
import CadView.Scene.Color
import CadView.Scene.Merge

/-!
# The neutral scene format

The geometry of a solid as plain data for the viewport, its binary file, the encoder and the bounded
decoder. These modules import Lean's core library only, so that IDEiL's programs read scenes
without linking the CAD kernel. The byte layout is in `docs/design/cad-scene-format.md`.

* `CadView.Scene.Basic`: the scene, its faces, edges and labels.
* `CadView.Scene.Format`: the constants of the file and the caps of the decoder.
* `CadView.Scene.Encode`: the encoder.
* `CadView.Scene.Decode`: the decoder and the checked encoder.
* `CadView.Scene.Color`: the colors of bodies, and their text.
* `CadView.Scene.Merge`: the bodies that a reader has, put back into a scene that leaves them out.
-/
