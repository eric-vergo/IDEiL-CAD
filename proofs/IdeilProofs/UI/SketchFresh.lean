/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.RunSketch

/-!
# Starting a drag on the picked sketch

A view can have failures for other sketches, including ones drawn behind the part.
The numbers offered to the next gesture must belong to the sketch that is picked.
-/

namespace IdeilProofs.UI.SketchFresh

open Ideil.Core Ideil.UI

/-- A current, writable sketch is offered with its own source lines. Any number of failures
for other sketches or earlier versions may be present in the same view. -/
def Available : Prop :=
  ∀ (s : State) src (p : Cad.Pane) (d : Cad.SketchData) (tab : EditorDoc),
    let tabs := (s.sketchDocs src).filter (State.holds src)
    s.paneOf? src = some p → p.picksSketch = true → p.pick = some d.decl →
    p.sketch.data? = some d → d.version = p.version → d.locked? = none →
    p.dueAt = none → p.sketch.hold? = none → p.sketch.moved = false →
    tabs[0]? = some tab → tab.readOnly = false → p.srcGen = some (tab.uid, tab.editGen) →
    (∀ t ∈ tabs, t.buf.lines = tab.buf.lines) →
    (∀ e ∈ p.failed, e.1 ≠ .list p.version ∧ e.1 ≠ .sketch p.version d.decl) →
    s.sketchFresh? src = .ok (d, tab.buf.lines)

/-- Data from the wrong declaration cannot start a gesture even at the right version. -/
def WrongDeclaration : Prop :=
  ∀ (s : State) src (p : Cad.Pane) (d : Cad.SketchData),
    s.paneOf? src = some p → p.sketch.data? = some d → p.pick ≠ some d.decl →
    (s.sketchFresh? src).toOption = none

end IdeilProofs.UI.SketchFresh
