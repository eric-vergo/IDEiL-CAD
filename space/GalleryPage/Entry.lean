/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean

/-!
# An entry of the page "Parts and Their Theorems"

The page shows parts with theorems about them. An entry names a theorem of the library `Gallery`,
says in plain words what it states, and says what it does not state. The words are about the theorem
as it is written there. The statement on the page, the source of the part and the mark are not
written in an entry: `axioms.lean` takes them from the compiled library, from the file and from the
record of the checkers.

## Main definitions

* `GalleryPage.Entry`: one theorem.
* `GalleryPage.Section`: a heading, with its parts, its pictures and its theorems.
* `GalleryPage.explained`: the definitions that the page explains and does not print.
-/

namespace GalleryPage

/-- One theorem of the page. -/
structure Entry where
  /-- The theorem. -/
  name : Lean.Name
  /-- What it says, in plain words, with each of its conditions. -/
  words : String
  /-- What it does not say. -/
  beyond : String := ""
  deriving Inhabited, Repr

/-- A picture of the page, a shot of the app. -/
structure Shot where
  /-- The name of the shot. -/
  name : String
  /-- What it shows, for a reader who cannot see it. -/
  alt : String
  /-- The words under it. -/
  caption : String
  /-- The parts whose source is in the file of the shot. -/
  parts : Array Lean.Name := #[]
  deriving Inhabited, Repr

/-- A heading of the page. -/
structure Section where
  /-- The heading. -/
  title : String
  /-- The text before the parts, by paragraphs. -/
  text : Array String := #[]
  /-- The pictures. -/
  shots : Array Shot := #[]
  /-- The parts whose source the page prints. -/
  parts : Array Lean.Name := #[]
  /-- The definitions of leancad's proofs that the statements use, whose source the page prints
  after the theorems. -/
  definitions : Array Lean.Name := #[]
  /-- The theorems. -/
  theorems : Array Entry
  deriving Inhabited, Repr

/-- The definitions of leancad's proofs that the statements use and `manual/Manual/Gallery.lean`
explains in words only. -/
def explained : Array Lean.Name := #[`LeanKernel.Space, `LeanKernel.Solid.regular,
  `LeanKernel.Surd.val, `LeanKernel.Surd.Fit, `LeanKernel.V3.toSpace, `LeanKernel.V3.Fit]

end GalleryPage
