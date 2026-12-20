/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Pass3D

/-!
# The encoding of the commands of the 3D pass

These are properties of `IdeilGui.Pass3D.encode`, the bytes of the commands of the 3D pass that the
GUI sends to the C side, and of `IdeilGui.Pass3D.decode`, which reads them back in Lean. The
statements are about the words: a float travels as the bits of a 32-bit float, so a NaN with a
payload and a negative zero come back as the same words.

The encoder writes the bytes that the spec `Cmd.bytes` gives, one command after the other. The
decoder gives back the commands of those bytes, when the counts of every upload fit their words
(`Cmd.Fits`). It is not proved that the C side (`c/ideil_gui_pass3d.c`) reads the bytes as
`decode` does. This agreement is read from the source, and the test program `ideil-pass3d-test`
draws with the bytes that `encode` writes.

## Main statements

* `IdeilProofs.Gui.Pass3D.encode_data`: the bytes of `encode` are those of `Cmd.bytes`, in order.
* `IdeilProofs.Gui.Pass3D.decode_encode`: `decode` gives back the commands that `encode` wrote.
-/

namespace IdeilProofs.Gui.Pass3D

open IdeilGui IdeilGui.Pass3D

/-- The bytes of `encode cs` are the bytes `Cmd.bytes` of each command of `cs`, in order:
`(encode cs).data.toList = cs.toList.flatMap Cmd.bytes`. -/
theorem encode_data (cs : Array Cmd) :
    (Pass3D.encode cs).data.toList = cs.toList.flatMap Cmd.bytes := by
  sorry

/-- For every array of commands `cs` whose uploads have fewer than `2 ^ 32` records in each of
their arrays (`∀ c ∈ cs, c.Fits`), `decode (encode cs) = some cs`. -/
theorem decode_encode (cs : Array Cmd) (h : ∀ c ∈ cs, c.Fits) :
    Pass3D.decode (Pass3D.encode cs) = some cs := by
  sorry

/-- The hypothesis of `decode_encode` can be met: an upload of a mesh with one vertex, one triangle,
two points and one segment fits, and so does every free and every draw. -/
theorem fits_example (d : Draw) :
    ∀ c ∈ #[Cmd.upload 1 ⟨#[default], #[default], #[default, default], #[0]⟩, .free 1, .draw d],
      c.Fits := by
  sorry

end IdeilProofs.Gui.Pass3D
