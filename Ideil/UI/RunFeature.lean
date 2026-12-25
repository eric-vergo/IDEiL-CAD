/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunSketch

/-!
# The features of a part, changed in the document

A command or a form that makes, changes, renames, deletes or switches off a feature asks for it with
`State.writeFeature`. The CAD worker computes the edits of the text (`Ideil.Core.Cad.FeatureEdits`),
and `State.featureEdits` puts them into the document as one undo step.

* The edits are made in the text for which they were asked, and in no other. When the document
  changes before they come, nothing is written and the user is told.
* What the worker refuses is shown in its words, and changes nothing.
* With `EditUse.keep` the edits stay with the view (`Cad.Pane.written?`), and the document stays as
  it is; `State.tentative?` is the text that they would give.

## Main definitions

* `Ideil.UI.State.writeFeature`: asks for a change.
* `Ideil.UI.State.featureEdits`, `Ideil.UI.State.featureRefused`: the answers.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace RunFeature

/-- What a change says when one before it is not made yet. -/
def busyText : String := "The last change of the part is not made yet: try once more"

end RunFeature

namespace State

open RunFeature

/-- The tab of the document `src` that a change of its features is written into, when it can be
written now; else why not. -/
def featureTab? (s : State) (src : System.FilePath) : Except String EditorDoc := do
  let some p := s.paneOf? src | throw "There is no CAD view of this document"
  if let some why := p.restricted then throw (RunCad.shownWords why)
  if p.sketch.hold?.isSome then throw busyText
  let tabs := s.allDocs.filter (holds src)
  let some tab := tabs[0]? | throw "The document's tab is closed, so the part cannot be changed"
  if tab.readOnly then throw readOnlyMessage
  unless tabs.all fun t => t.buf.lines == tab.buf.lines do
    throw "The document is open twice with different texts"
  return tab

/-- Why the features of the document `src` cannot be changed now, when they cannot. -/
def featureRefusal? (s : State) (src : System.FilePath) : Option String :=
  match s.featureTab? src with
  | .error why => some why
  | .ok _ =>
    if ((s.paneOf? src).bind (·.writing?)).any (·.use == .write) then some busyText else none

/-- `s` with the sentence `why` in the row of the feature that `edit` is about, until the text
changes. A change that a form asks for is told in the form. -/
def saidAtRow (s : State) (src : System.FilePath) (edit : Cad.FeatureEdit) (why : String) : State :=
  let decl? := match edit with
    | .insert .. | .change .. => none
    | .rename d _ | .delete d _ | .suppress d _ | .move d _ _ => some d
  match decl?, s.paneOf? src with
  | some d, some p =>
    let said? := some (src, p.version, d, s!"Nothing was changed: {why}")
    let tree := { s.cadLayout.tree with said?, facts? := none }
    { s with cadLayout := { s.cadLayout with tree } }
  | _, _ => s

/-- Asks for the change `edit` of the features of the document `src`. The CAD view of the document
sends it to the worker as soon as it has the present text. A change that waits already is a refusal,
unless it was only for a preview: then the new one takes its place. -/
def writeFeature (s : State) (src : System.FilePath) (edit : Cad.FeatureEdit)
    (use : Cad.EditUse := .write) : State × Array Cmd :=
  match s.featureTab? src, s.featureRefusal? src with
  | .error why, _ | _, some why => (s.saidAtRow src edit why).say why
  | .ok tab, none =>
    let s := if use == .keep then s else
      { s with cadLayout.tree := { s.cadLayout.tree with said? := none, facts? := none } }
    (s.modifyCad src fun p =>
      let serial := p.writings + 1
      -- (a text that waits for the typing to pause is taken now)
      { p with
        writings := serial
        writing? := some { serial, edit, gen := (tab.uid, tab.editGen), use }
        dueAt := p.dueAt.map (min s.nowMs) }, #[.redraw])

/-- The change number `serial` of the view of `src` ended with `result`. -/
private def featureEnd (s : State) (src : System.FilePath) (serial : Nat)
    (result : Except String Cad.FeatureEdits) : State :=
  s.modifyCad src fun p => { p with writing? := none, written? := some { serial, result } }

/-- `s` with the row of the feature `decl` selected where the document `src` is shown as rows. A
closed row stays closed. `decl` is a whole name, and a row has the name that the text writes. -/
def selectFeatureRow (s : State) (src : System.FilePath) (decl : String) : State :=
  if decl.isEmpty then s else
  let go (t : State) : State :=
    if !t.asRows || t.cur.doc.path != src then t else
    match t.cur.fold.rows.findIdx? fun r => r.found.kind == .decl && !r.key.isEmpty &&
        (r.key == decl || decl.endsWith ("." ++ r.key)) with
    | some i => (t.selectRow i).scrollToCaretRow
    | none => t
  let s := go s
  if s.isSplit then (go s.swapped).swapped else s

/-- `s` after the first feature of the document `src`: the row before it is closed where the
document is shown as rows. It was open as the only row, for a first command to be written there
(`State.treeFollow`). -/
private def closeOnlyRow (s : State) (src : System.FilePath) : State :=
  let go (t : State) : State := if t.asRows && t.cur.doc.path == src then t.closeRow 0 else t
  let s := go s
  if s.isSplit then (go s.swapped).swapped else s

/-- The edits of the change number `serial` (`AppMsg.cadEdits`): written into the document when it
still has the text that they were computed from, or kept for a preview. -/
def featureEdits (s : State) (src : System.FilePath) (sid n serial : Nat) (es : Cad.FeatureEdits) :
    State × Array Cmd := Id.run do
  let some p := s.paneOf? src | return (s, #[])
  if sid != p.sid || p.asking != some n then return (s, #[])
  let s := s.modifyCad src fun p => { p with asking := none }
  let some w := p.writing? | return (s, #[.redraw])
  if w.serial != serial then return (s, #[.redraw])
  let stop (why : String) : State × Array Cmd :=
    let s := s.featureEnd src serial (.error why)
    if w.use == .keep then (s, #[.redraw]) else (s.saidAtRow src w.edit why).say why
  match s.featureTab? src with
  | .error why => return stop why
  | .ok tab =>
    unless es.version == p.version && p.srcGen == some w.gen && w.gen == (tab.uid, tab.editGen) do
      return stop RunCad.changeDroppedText
    if let some why := Cad.editsRefusal? tab.buf.lines es.edits then return stop why
    if w.use == .keep then return (s.featureEnd src serial (.ok es), #[.redraw])
    let said := if es.note.isEmpty then es.title else s!"{es.title}. {es.note}"
    let s := s.featureEnd src serial (.ok es)
    if es.edits.isEmpty then return s.say said
    let first := (w.edit matches .insert ..) && tab.fold.rows.size == 1
    let r := s.tryWriteSource src <| es.edits.map fun e =>
      { start := e.start, stop := e.stop, newText := e.newText }
    let (s, c) ← match r with
      | .ok r => pure r
      | .error why => return stop why
    -- the picture follows a new feature, and the one that it ended at under its new name
    let shown := ((s.paneOf? src).bind (·.parts.upTo?)).map toString
    let follows := match w.edit with
      | .insert .. => true
      | .rename old _ => shown == some old
      | _ => false
    let s := if follows && !es.select.isEmpty then { s with partNew? := some (src, es.select) }
      else s
    let s := if first then s.closeOnlyRow src else s
    return ((s.selectFeatureRow src es.select).withMessage said, c)

/-- The change number `serial` is refused with `why` (`AppMsg.cadFailed`). `restricted`: the folder
is not trusted, and the view asks for nothing more. -/
def featureRefused (s : State) (src : System.FilePath) (sid n serial : Nat) (why : String)
    (restricted : Bool) : State × Array Cmd := Id.run do
  let some p := s.paneOf? src | return (s, #[])
  if sid != p.sid || p.asking != some n then return (s, #[])
  let s := s.modifyCad src fun p =>
    if restricted then { p.withoutWorker with restricted := some why, asking := none }
    else { p with asking := none }
  let some w := p.writing? | return (s, #[.redraw])
  if w.serial != serial then return (s, #[.redraw])
  let words := RunCad.shownWords why
  let s := s.featureEnd src serial (.error words)
  return if w.use == .keep then (s, #[.redraw]) else (s.saidAtRow src w.edit words).say words

/-- The text of the document with the edits kept last (`EditUse.keep`), while it still has the text
that they were computed from. -/
def tentative? (s : State) (src : System.FilePath) : Option String := do
  let p ← s.paneOf? src
  let .ok es := (← p.written?).result | none
  let tab ← (s.featureTab? src).toOption
  if es.version != p.version || p.srcGen != some (tab.uid, tab.editGen) then none
  if (Cad.editsRefusal? tab.buf.lines es.edits).isSome then none
  return Cad.applyEdits tab.buf.lines es.edits

end State

end Ideil.UI
