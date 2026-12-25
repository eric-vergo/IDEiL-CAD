/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Term.Screen
import Ideil.UI.CadSelect

/-!
# The colours of a CAD view

One value for each meaning, the same in every theme: green for what is fixed, blue for what is free,
red for a conflict, and orange for the part selected (strong) or pointed at (lighter). A colour is
never the only sign: the status says the same in words.

## Main definitions

* `Ideil.UI.Cad.SketchState`, `Ideil.UI.Cad.SketchState.color`, `Ideil.UI.Cad.SketchState.word`.
* `Ideil.UI.Cad.Mark`, `Ideil.UI.Cad.Mark.color`, `Ideil.UI.Cad.Selection.marks`.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- The state of a sketch's entity or constraint. -/
inductive SketchState where
  /-- The constraints fix it. -/
  | fixed
  /-- It can still move. -/
  | free
  /-- It takes part in a conflict. -/
  | conflict
  deriving Repr, BEq, Inhabited

/-- The word shown beside the colour, in the status and in the tooltip. -/
def SketchState.word : SketchState → String
  | .fixed => "fixed"
  | .free => "free"
  | .conflict => "in conflict"

/-- How a part of a scene is marked. -/
inductive Mark where
  /-- Under the pointer, or made by the source under the text cursor. -/
  | pointed
  /-- Selected. -/
  | selected
  /-- In a preview: a face or an edge that the change adds. -/
  | added
  /-- In a preview: where the change cuts material away. -/
  | cut
  /-- In a preview of a split: a face of the body on the inside. -/
  | inside
  deriving Repr, BEq, Inhabited

/-- The colour of a mark: orange, strong for `selected` and lighter for `pointed`; in a preview
green for `added` and purple for `cut`, which also those tell apart who do not see red and green
well, and yellow for the `inside` of a split. -/
def Mark.color : Mark → Ideil.Term.Color
  | .pointed => .rgb 0xDB 0x74 0x28
  | .selected => .rgb 0xD0 0x50 0x00
  | .added => .rgb 0x2E 0xA0 0x4E
  | .cut => .rgb 0xC4 0x2B 0x78
  | .inside => .rgb 0xE3 0xA8 0x00

/-- The colour of a state: green, blue, red. -/
def SketchState.color : SketchState → Ideil.Term.Color
  | .fixed => .rgb 0x1F 0x8A 0x3B
  | .free => .rgb 0x2F 0x7F 0xE0
  | .conflict => .rgb 0xE0 0x35 0x35

/-- The marked parts of the scene shown; a selected part is not also `pointed`. -/
def Selection.marks (s : Selection) : Array (Part × Mark) := Id.run do
  let mut out := s.shown.map (·, Mark.selected)
  for p in s.pointed.toArray ++ s.fromText do
    unless out.any (·.1 == p) do out := out.push (p, .pointed)
  return out

end Ideil.UI.Cad
