/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CodeActions
import Ideil.UI.RunSketch

/-!
# The kind of a loft, changed from its CAD view

The CAD worker says which choices the loft shown can have (`Ideil.UI.Cad.LoftData`), and why it
cannot have the others. A choice rewrites the arguments of the call in the document as one undo
step, and the view takes the new text at once. A choice that cannot be made says why and changes
nothing. A loft that leancad refuses has its choices too, so the view can mend it.

## Main definitions

* `Ideil.UI.State.loftChoose`: makes a choice.
* `Ideil.UI.RunLoft.handle`: the commands.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace RunLoft

/-- What a choice is told while the view reads the loft of an edited text. -/
def readingText : String := "The text changed, and the loft is being read again: try once more"

/-- What a choice is told when the solid shown is not a loft. -/
def noLoftText : String := "The CAD view shows no loft"

end RunLoft

namespace State

open RunLoft

/-- The choices for the loft that the view of `src` shows, when they are those of the document as
it stands; else why not. -/
def loftFresh? (s : State) (src : System.FilePath) : Except String Cad.LoftData := do
  let some p := s.paneOf? src | throw "There is no CAD view of this document"
  let some decl := p.pick | throw noLoftText
  let tabs := s.allDocs.filter (holds src)
  let some tab := tabs[0]? | throw "The document's tab is closed, so the loft cannot be changed"
  if tab.readOnly then throw readOnlyMessage
  unless p.dueAt.isNone && p.srcGen == some (tab.uid, tab.editGen) do throw readingText
  unless tabs.all fun t => t.buf.lines == tab.buf.lines do
    throw "The document is open twice with different texts"
  if let some why := p.failure? (.loft p.version decl) then
    throw s!"The kind of this solid cannot be changed here: {RunCad.shownWords why}"
  let some d := p.loft | throw (if p.asksLoft then readingText else noLoftText)
  unless d.version == p.version && d.decl == decl do throw readingText
  return d

/-- Makes the choice named `id` for the loft in the view of `src`. -/
def loftChoose (s : State) (src : System.FilePath) (id : String) : State × Array Cmd :=
  match s.loftFresh? src with
  | .error why => s.say why
  | .ok d =>
    match d.choices.find? (·.id == id) with
    | none => s.say "This loft does not have that choice"
    | some c =>
      if let some why := c.why? then s.say s!"{c.title}: {RunCad.shownWords why}" else
      let ((a, b), (l, m)) := d.range
      let edit : UITextEdit := { start := ⟨a, b⟩, stop := ⟨l, m⟩, newText := c.newText }
      match s.tryWriteSource src #[edit] with
      | .error why => s.say s!"{c.title}: {why}"
      | .ok (s, cs) => (s.withMessage c.title, cs)

/-- The pick of every choice for the loft in the view of `src`, those that cannot be made with the
reason. `none` when the choices are not known. -/
def loftPick? (s : State) (src : System.FilePath) : Option State := do
  let d ← (s.loftFresh? src).toOption
  let items : Array PickItem := d.choices.map fun c =>
    { label := c.title, detail := (c.why?.map RunCad.shownWords).getD "", action := .cadLoft c.id }
  let q := ({ mode := .symbols, symbols := items, gui := s.isGui,
              titleOverride? := some CodeActions.loftPickTitle } : QuickPickState).refresh
  return { s with overlay := some (.quickPick q), hover? := none, completion? := none }

end State

namespace RunLoft

/-- The commands of a loft. The pick of every kind is that of the code actions
(`Ideil.UI.CodeActions.loftKindCmd`) unless a CAD view shows a loft. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c, s.cur.kind.cadSrc? with
  | .cadLoft k, some src => some (s.loftChoose src k.id)
  | .cadLoft _, none => some (s.say "Loft commands act on a CAD view")
  | .cadLoftKind, some src => (s.loftPick? src).map (·, #[.redraw])
  | _, _ => none

end RunLoft

end Ideil.UI
