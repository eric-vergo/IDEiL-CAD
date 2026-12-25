/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Proofs.Split.Chain

/-!
# Your own cut

A block, cut by a plane and then by a cone. The theorem says that the bodies are
together the block, that no two have an interior point in common, and that their volumes add up to
the volume of the block. The proof is one line, and its cost does not depend on the sizes or on the
number of bodies: `split_chain` reads that the part comes from the block by cuts alone.

Change the sizes, or add a cut as a further step: the line stays the same. The theorem is about the
bodies of a part that the kernel accepts. It does not say that the kernel accepts the part, how many
bodies there are, or that none of them is empty.
-/

open LeanKernel Solid

namespace Gallery.OwnCut

/-- A block 8 by 6 by 4, about the origin. -/
def stock : Res Solid := feature do return block (vec (-4) (-3) (-2)) (vec 4 3 2)

/-- The block, cut by the plane at the height 1. -/
def lid : Res Bodies := feature do (← stock).split (.plane (vec 0 0 1) (vec 0 0 1))

/-- The two bodies, cut by a cone about the z axis, with the radius 1 at the height -1 and the
radius 3 at the height 3, which is above the block. -/
def core : Res Bodies := feature do
  (← lid).split (.revolved (0, -1) [.to (1, -1), .to (3, 3), .to (9, 3)])

/-- Where the kernel gives the bodies of the part, it gives the block too, and the bodies are
together the block, no two have a common interior point, and their volumes add up to its volume. -/
@[cad_proves core, cad_proves stock]
theorem core_divides : core.Divides stock := by split_chain

#cad core

end Gallery.OwnCut
