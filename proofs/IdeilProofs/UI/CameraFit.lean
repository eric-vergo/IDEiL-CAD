/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.RunCadPreview

/-!
# Fitting a picture

The camera uses finite precision. Check the actual projected coordinates of the corners,
including any rounding in the division by the size of the picture.
-/

namespace IdeilProofs.UI.CameraFit

open Ideil.UI Ideil.UI.Cad

/-- Every accepted fit puts all eight projected corners inside the picture. -/
def Corners (checked : Camera → Box → Option Camera) : Prop :=
  ∀ (c : Camera) (b : Box) (f : Camera), checked c b = some f →
    c.fit b = f ∧ f.valid = true ∧
      ∀ x ∈ Camera.corners b, (f.project x).1.abs ≤ 1 ∧ (f.project x).2.abs ≤ 1

/-- The last available scene and an explicit visibility change respect manual framing
and otherwise fit the visible box even if some bodies have yet to arrive. -/
def Visible (finish : Pane → Shape → Pane) : Prop :=
  ∀ (p : Pane) (sc : Shape),
    (p.manualFrame = true → finish p sc = p) ∧
    (p.manualFrame = false → (finish p sc).camera = p.camera.fit sc.box)

/-- The user's camera is preserved. An automatic camera holds its first frame until the
complete scene arrives, when it fits the box of all bodies shown in either layout. -/
def Arrivals (frame : Pane → Shape → Pane) : Prop :=
  ∀ (p : Pane) (sc : Shape),
    (p.manualFrame = true → (frame p sc).camera = p.camera) ∧
    (p.fitted = true → sc.coming ≠ 0 → (frame p sc).camera = p.camera) ∧
    (p.manualFrame = false → (p.fitted = false ∨ sc.coming = 0) →
      (frame p sc).camera = p.camera.fit sc.box)

/-- Fit and every standard direction use the preview when it is shown. -/
def Actions : Prop :=
  ∀ (s : State), s.active < s.docs.size → s.cur.kind.isCad = true →
    s.cur.cad.restricted = none →
    let p := s.cur.cad
    let box := match s.trialShown? p with
      | some r => some r.scene.scene.box
      | none => p.viewBox?
    ∀ (b : Box), box = some b →
      (s.cadAct .fit).1.cur.cad.camera = p.camera.fit b ∧
        ∀ v, (s.cadAct (.view v)).1.cur.cad.camera = (p.camera.standard v).fit b

/-- Every valid candidate whose projections fit is accepted. All other candidates
leave the input camera alone. -/
def Acceptance (checked : Camera → Box → Option Camera) (candidate : Camera → Box → Camera) :
    Prop :=
  ∀ (c : Camera) (b : Box),
    let f := candidate c b
    (checked c b = some f ↔ f.valid = true ∧ f.shows b = true) ∧
      (checked c b = none → c.fit b = c)

/-- The action either keeps the requested camera after an arithmetic failure, or
projects all the corners inside the picture, with a finite positive scale. -/
def ActionCorners (checked : Camera → Box → Option Camera) : Prop :=
  ∀ (s : State), s.active < s.docs.size → s.cur.kind.isCad = true →
    s.cur.cad.restricted = none →
    let p := s.cur.cad
    let box := match s.trialShown? p with
      | some r => some r.scene.scene.box
      | none => p.viewBox?
    ∀ (b : Box), box = some b →
      ∀ v : Option StdView,
        let c := v.elim p.camera p.camera.standard
        let f := (s.cadAct (v.elim .fit RunCad.Action.view)).1.cur.cad.camera
        match checked c b with
        | none => f = c
        | some g => f = g ∧ f.valid = true ∧
          ∀ x ∈ Camera.corners b, (f.project x).1.abs ≤ 1 ∧ (f.project x).2.abs ≤ 1

/-- On a first or complete arrival the automatic frame contains the projected box.
An arithmetic failure leaves the camera unchanged. -/
def SceneCorners (frame : Pane → Shape → Pane) (checked : Camera → Box → Option Camera) : Prop :=
  ∀ (p : Pane) (sc : Shape),
    p.manualFrame = false → (p.fitted = false ∨ sc.coming = 0) →
    let c := p.camera
    let b := sc.box
    let f := (frame p sc).camera
    match checked c b with
    | none => f = c
    | some g => f = g ∧ f.valid = true ∧
      ∀ x ∈ Camera.corners b, (f.project x).1.abs ≤ 1 ∧ (f.project x).2.abs ≤ 1

end IdeilProofs.UI.CameraFit
