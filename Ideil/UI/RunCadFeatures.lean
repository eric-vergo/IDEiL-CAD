/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.RunCadSelect

/-!
# The features of a CAD view: its answers, the part up to a feature, and the three-way selection

The CAD worker lists the features of the document (`Ideil.UI.Cad.Parts`), and gives the state of
those whose rows are on the screen, one by one. The rows of the CAD layout
(`Ideil/UI/RunCadTree.lean`) say which states they need (`State.cadWantStates`).

* **Showing the part up to a feature** shows the shape of that feature in the place of the solid of
  a `#cad` command. The text does not change. The worker evaluates it with every check of `#cad`.
  The view keeps its camera, and shows that feature until another solid is picked, *Show the Whole
  Part* runs, or the feature is gone from the text.
* **A row selected** (`State.cadSelectFeature`) selects the faces that its text made, and can bring
  the text into view.
* **A face selected** names its feature (`State.cadFeatureOfSelection?`), and **the text cursor**
  names the feature that it stands in (`Ideil.UI.Cad.featureAt?`).

## Main definitions

* `Ideil.UI.State.cadWantStates`, `Ideil.UI.State.cadFeatureState`.
* `Ideil.UI.State.cadShowPart`, `Ideil.UI.State.cadShowWhole`, `Ideil.UI.State.cadSelectFeature`.
* `Ideil.UI.RunCadFeatures.handle`: the commands.

## References

* `docs/design/cad-features.md`: how the features are read and shown.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term
open Ideil.Core.Cad (Feature Features FeatureKind)

namespace RunCadFeatures

/-- What a command is told while the features of an edited text are not known. -/
def readingText : String :=
  "The text changed, and its features are being read again: try once more"

/-- What a command is told without a CAD view of the document. -/
def noViewText : String := "No CAD view of this file is open (CAD: Open CAD View to the Side)"

/-- Why the feature `f` has no shape to show, or `none` when it has one. -/
def noShape? (f : Feature) : Option String :=
  if f.broken then some s!"{f.name} has an error, so there is no shape to show" else
  match f.kind with
  | .solid | .loft | .sketch | .bodies => none
  | .function =>
    some s!"{f.name} is a function: only a feature that calls it has a shape"
  | .group => some s!"{f.name} holds several solids: only one solid can be shown alone"

end RunCadFeatures

namespace State

open RunCadFeatures

/-- The CAD view of the document `src`. -/
def cadPane? (s : State) (src : System.FilePath) : Option Cad.Pane :=
  (s.allDocs.find? (·.kind == .cad src)).map (·.cad)

/-- The features of the document `src` as its tab holds it now: `none` while its CAD view has not
read the text of the tab, or without a view. -/
def cadFeaturesNow? (s : State) (src : System.FilePath) : Option Features := do
  let p ← s.cadPane? src
  let tab ← s.allDocs.find? fun d => d.kind == .text && d.doc.path == src
  if p.dueAt.isSome || p.srcGen != some (tab.uid, tab.editGen) then none
  p.parts.of? p.version

/-- What is known of the feature `decl` of `src` now: `outOfDate` from the first change of the text
on, until the worker has answered about the new text. -/
def cadFeatureState (s : State) (src : System.FilePath) (decl : Lean.Name) :
    Ideil.Core.Cad.Built :=
  match s.cadPane? src with
  | none => .notChecked
  | some p =>
    match p.featureState decl with
    | .notChecked => .notChecked
    | b => if (s.cadFeaturesNow? src).isNone then .outOfDate else b

/-- Asks for the states of the features `decls` of `src`, in that order: those whose rows are on the
screen. A state that is known for the text is not asked for again. -/
def cadWantStates (s : State) (src : System.FilePath) (decls : Array Lean.Name) : State :=
  match s.cadPane? src with
  | none => s
  | some p =>
    if p.parts.wanted == decls then s else
    s.modifyCad src fun p => { p with parts := { p.parts with wanted := decls } }

/-- The commands and the features of the document (`AppMsg.cadFeatured`). -/
def cadFeaturedMsg (s : State) (src : System.FilePath) (sid n : Nat) (f : Features) :
    State × Array Cmd :=
  s.cadReadAnswer src sid n fun p =>
    if f.version != p.version then p else
    let before := p.parts.upTo?
    let p := { p with parts := p.parts.withList f }
    -- the feature shown is gone: the solid of a command is shown again
    if before.isSome && p.parts.upTo?.isNone then
      (RunCad.picked { p with
        pick := none, scene := none, picture := none, links := none }).arriving
    else p

/-- What leancad gives for one feature (`AppMsg.cadStated`). -/
def cadStatedMsg (s : State) (src : System.FilePath) (sid n version : Nat) (decl : Lean.Name)
    (built : Ideil.Core.Cad.Built) : State × Array Cmd :=
  s.cadReadAnswer src sid n fun p =>
    if version != p.version then p else
    { p with parts := p.parts.withState version decl built }

/-- The picks of the edges and faces of a solid (`AppMsg.cadPicked`). -/
def cadPickedMsg (s : State) (src : System.FilePath) (sid n version : Nat) (decl : Lean.Name)
    (picks : Ideil.Core.Cad.PartPicks) : State × Array Cmd :=
  s.cadReadAnswer src sid n fun p =>
    if version != p.version then p else { p with picks := some { version, decl, picks } }

/-- Shows `decl?` in the view `src`: the part up to that feature, or with `none` the solid of a
`#cad` command. When the view showed that part before, its picture is there at once, dimmed when
the text changed since (`Cad.Pane.arriving`). The camera stays, but for a sketch: it is seen square,
and after it the part is seen as before it, or from a corner. -/
def cadShowPart (s : State) (src : System.FilePath) (decl? : Option Lean.Name) : State :=
  s.modifyCad src fun p =>
    let p := p.leaving
    let parts := { p.parts with upTo? := decl?, stopped? := none, stamp := p.parts.stamp + 1 }
    if decl?.isSome && decl? == p.pick then { p with parts } else
    let fitted := p.fitted
    let q := RunCad.picked { p with
      parts, pick := none, pickLine := none, noneAt := none, scene := none, picture := none
      links := none, loft := none, sketch := {}, sel := {} }
    if !q.picksSketch then
      if !p.picksSketch then ({ q with fitted } : Cad.Pane).arriving else
      match p.sketch.before? with
      | some camera => ({ q with camera, fitted := true } : Cad.Pane).arriving
      | none => ({ q with camera := q.camera.standard .iso, fitted := false } : Cad.Pane).arriving
    else
    let before? := if p.picksSketch then p.sketch.before? else if p.fitted then some p.camera
      else none
    ({ q with fitted := false, sketch := { q.sketch with before? } } : Cad.Pane).ofAbove

/-- The feature that made the face selected last in the view `src`. -/
def cadFeatureOfSelection? (s : State) (src : System.FilePath) : Option Nat := do
  let p ← s.cadPane? src
  let f ← p.parts.of? p.version
  let l ← p.shownLinks?
  let sc ← p.shownScene?
  if p.sel.waits sc.id then none
  p.sel.shown.reverse.findSome? fun
    | .face i => Cad.featureOfFace? f l i
    | .edge e => (sc.scene.edgeParts.getD e {}).faces.findSome? (Cad.featureOfFace? f l)

/-- The document and the feature that a command is about: in a CAD view the feature that made the
selection, in a text the one at the cursor. -/
def cadFeatureHere? (s : State) : Except String (System.FilePath × Features × Feature) := do
  if let some src := s.cur.kind.cadSrc? then
    let some f := s.cadFeaturesNow? src | throw readingText
    let some i := s.cadFeatureOfSelection? src
      | throw "Select a face first: its feature is the one meant"
    let some x := f.features[i]? | throw readingText
    return (src, f, x)
  let src := s.cur.doc.path
  if (s.cadPane? src).isNone then throw noViewText
  let some f := s.cadFeaturesNow? src | throw readingText
  let some x := (Cad.featureAt? f s.buf.cur.line).bind (f.features[·]?)
    | throw "The text cursor stands in no feature of the part"
  return (src, f, x)

/-- Shows the solid of a `#cad` command again in the view `src`. The whole of it comes into the
picture, unless the user has moved the camera. -/
def cadWholeShown (s : State) (src : System.FilePath) : State :=
  (s.cadShowPart src none).modifyCad src fun p =>
    if p.manualFrame || p.picksSketch then p else { p with fitted := false }

/-- Shows the solid of a `#cad` command again. -/
def cadShowWhole (s : State) : State × Array Cmd :=
  let src := s.cur.kind.cadSrc?.getD s.cur.doc.path
  match s.cadPane? src with
  | none => s.say noViewText
  | some p =>
    if p.parts.upTo?.isNone then s.say "The CAD view shows the whole part" else
    (s.cadWholeShown src, #[.redraw])

/-- Selects in the view `src` the faces that the text of the feature `decl` made, in the place of
the selection before; with `reveal` the text of the feature is brought into view in the group beside
as well. The result says why nothing could be selected. -/
def cadSelectFeature (s : State) (src : System.FilePath) (decl : Lean.Name) (reveal := false) :
    Except String State := do
  let some p := s.cadPane? src | throw noViewText
  let some f := s.cadFeaturesNow? src | throw readingText
  let some x := f.features.find? (·.decl == decl) | throw readingText
  let some l := p.shownLinks? | throw "The CAD view does not know which source made its faces"
  let some sc := p.facts? | throw "The CAD view shows no solid"
  let parts := l.ofSpan sc.shape x.span
  if parts.isEmpty then throw s!"{x.name} made no face of the solid shown"
  let s := s.modifyCad src fun p =>
    { p with sel := { parts.foldl (fun sel q => sel.pick sc q true) p.sel.cleared with
        ofRow := true } }
  return if reveal then s.cadShowSource src else s

end State

namespace RunCadFeatures

/-- The commands of the features. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .cadShowWhole => some s.cadShowWhole
  | .cadSelectFeature => some <|
    match s.cadFeatureHere?.bind fun (src, _, x) => s.cadSelectFeature src x.decl with
    | .error why => s.say why
    | .ok s => (s, #[.redraw])
  | _ => none

end RunCadFeatures

end Ideil.UI
