/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadBodyColor
import Ideil.UI.RunSketch

/-!
# The bodies of a part in its CAD view

The commands that hide, show and color the bodies of a part. They act on the bodies of the parts
selected, else on the body under the pointer; without one the command lists the bodies.

* Which bodies are hidden belongs to the view, not to the document: hiding changes no text, and a
  body stays hidden through edits while its name stays.
* A color is text of the document (`Ideil.UI.Cad.colorEdit`), so it is there when the file is opened
  again, and undo takes it back.

## Main definitions

* `Ideil.UI.State.cadHideBodies`, `State.cadOnlyBodies`, `State.cadAllBodies`: visibility.
* `Ideil.UI.State.cadBodyColorWrite`: a color, written into the document.
* `Ideil.UI.State.cadBodyRows`: the bodies of a view, for a list or a tree.
* `Ideil.UI.RunCadBodies.handle`: the commands.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Core

namespace RunCadBodies

/-- What a command says of a view that shows one solid or none. -/
def noBodiesText : String := "The CAD view shows no part of several bodies"

/-- The title of the list of the bodies. -/
def bodiesTitle : String := "Bodies (Enter hides or shows one, Esc closes)"

/-- The title of the list from which a color is given. -/
def whichTitle : String := "Which Body Gets a Color (Enter picks, Esc closes)"

/-- The title of the list of the colors. -/
def colorTitle : String := "Body Color (Enter writes it into the file, Esc closes)"

/-- What a color is told while the view reads an edited text. -/
def readingText : String := "The text changed, and the part is being read again: try once more"

/-- The bodies `names` in words: one by its name, more by their number. -/
def named (names : Array String) : String :=
  match names with
  | #[n] => s!"the body \"{Cad.shownName (Ideil.Term.Screen.safeText n)}\""
  | ns => s!"{ns.size} bodies"

/-- The names of the bodies that a command acts on in the view `p`: those of the parts selected,
else that of the part under the pointer. -/
def targets (p : Cad.Pane) : Array String := Id.run do
  let some sc := p.shownScene? | return #[]
  let sh := sc.scene
  let parts := if p.sel.waits sc.id then #[] else p.sel.shown
  let parts := if parts.isEmpty then p.sel.pointed.toArray else parts
  let mut out := #[]
  for q in parts do
    if let some b := (sh.bodyOf? q).bind (sh.bodies[·]?) then
      unless out.contains b.name do out := out.push b.name
  return out

end RunCadBodies

namespace State

open RunCadBodies

/-- The bodies of the part that the CAD view of `src` shows, in their order; none for a single solid
and without a view. Those of the part before the change are all being drawn, and none is
selected. -/
def cadBodyRows (s : State) (src : System.FilePath) : Array Cad.BodyRow :=
  match (s.paneOf? src).bind fun p => p.shownScene?.map (p, ·) with
  | some (p, sc) =>
    if p.showsBefore && sc.version != p.version then
      sc.scene.bodyRows.map ({ · with state := .coming, message := "" }) else
    sc.scene.bodyRows (if p.sel.waits sc.id then #[] else p.sel.shown)
  | none => #[]

/-- Hides the bodies named in `names` in the view of `src`, beside those that are hidden. -/
def cadHideBodies (s : State) (src : System.FilePath) (names : Array String) : State :=
  s.modifyCad src fun p => p.withHidden (p.hidden ++ names.filter (!p.hidden.contains ·))

/-- Shows the bodies named in `names` in the view of `src`; the others stay as they are. -/
def cadShowBodies (s : State) (src : System.FilePath) (names : Array String) : State :=
  s.modifyCad src fun p => p.withHidden (p.hidden.filter (!names.contains ·))

/-- Hides every body in the view of `src` but those named in `names`. -/
def cadOnlyBodies (s : State) (src : System.FilePath) (names : Array String) : State :=
  s.modifyCad src fun p =>
    let all := (p.shownScene?.map (·.scene.bodies.map (·.name))).getD #[]
    p.withHidden (all.filter (!names.contains ·))

/-- Shows every body in the view of `src`. -/
def cadAllBodies (s : State) (src : System.FilePath) : State :=
  s.modifyCad src fun p => p.withHidden #[]

/-- A list of the bodies of the active CAD view under `title`, each with the action `act`. -/
private def bodyPick (s : State) (rows : Array Cad.BodyRow) (title : String)
    (act : Cad.BodyRow → PickAction) : State × Array Cmd :=
  let items : Array PickItem := rows.map fun r =>
    { label := r.title, detail := r.note, action := act r }
  let q := ({ mode := .symbols, symbols := items, gui := s.isGui,
              titleOverride? := some title } : QuickPickState).refresh
  ({ s with overlay := some (.quickPick q), hover? := none, completion? := none }, #[.redraw])

/-- Hides the body `name` of the active CAD view, or shows it when it is hidden. -/
def cadBodyToggle (s : State) (name : String) : State × Array Cmd :=
  match s.cur.kind.cadSrc? with
  | none => (s, #[])
  | some src =>
    if s.cur.cad.hidden.contains name then
      ((s.cadShowBodies src #[name]).withMessage s!"Shown: {named #[name]}", #[.redraw])
    else ((s.cadHideBodies src #[name]).withMessage s!"Hidden: {named #[name]}", #[.redraw])

/-- The list of the colors for the bodies `names`: the words that a `#cad` command knows, and the
default color. Another color is written in the text as `#` and six digits. -/
def cadBodyColorPick (s : State) (names : Array String) : State × Array Cmd :=
  let items : Array PickItem := CadView.Scene.colorWords.map fun (w, c) =>
    { label := w, detail := "#" ++ CadView.Scene.hexDigits c,
      action := .cadBodyColor names (some w) }
  let items := items.push
    { label := "default", detail := "takes the color out of the file",
      action := .cadBodyColor names none }
  let q := ({ mode := .symbols, symbols := items, gui := s.isGui,
              titleOverride? := some colorTitle } : QuickPickState).refresh
  ({ s with overlay := some (.quickPick q), hover? := none, completion? := none }, #[.redraw])

/-- The change that gives the bodies `names` of the part in the view of `src` the color `color?`, or
why there is none. It is made only in the text that the part shown was read from. -/
def cadBodyColorEdit (s : State) (src : System.FilePath) (names : Array String)
    (color? : Option String) : Except String (Option UITextEdit) := do
  let some p := s.paneOf? src | throw "There is no CAD view of this document"
  let some decl := p.pick | throw noBodiesText
  let tabs := s.allDocs.filter (holds src)
  let some tab := tabs[0]? | throw "The document's tab is closed, so no color can be written"
  if tab.readOnly then throw readOnlyMessage
  unless p.dueAt.isNone && p.srcGen == some (tab.uid, tab.editGen) &&
      p.listed == some p.version do throw readingText
  unless tabs.all fun t => t.buf.lines == tab.buf.lines do
    throw "The document is open twice with different texts"
  let some (l, c) := (p.solids.find? (·.decl == decl)).bind (·.stop?) |
    throw "The place of this part's #cad command is not known"
  if tab.buf.lines[l]?.all (·.length < c) then throw readingText
  Cad.colorEdit tab.buf.lines ⟨l, c⟩ names color?

/-- Writes the color `color?` of the bodies `names` of the active CAD view into its document, as one
undo step; `none` takes it out of the text. -/
def cadBodyColorWrite (s : State) (names : Array String) (color? : Option String) :
    State × Array Cmd :=
  match s.cur.kind.cadSrc? with
  | none => (s, #[])
  | some src =>
    match s.cadBodyColorEdit src names color? with
    | .error why => s.say why
    | .ok none => s.say s!"The file gives {named names} that color already"
    | .ok (some e) =>
      let (s, cs) := s.writeSource src #[e]
      (s.withMessage s!"{color?.getD "default color"}: {named names}", cs)

end State

namespace RunCadBodies

/-- The commands of the bodies. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  let onBodies (f : System.FilePath → Array Cad.BodyRow → State × Array Cmd) :
      Option (State × Array Cmd) :=
    match s.cur.kind.cadSrc? with
    | none => some (s.say "Not a CAD view")
    | some src =>
      let rows := s.cadBodyRows src
      some (if rows.isEmpty then s.say noBodiesText else f src rows)
  let names := targets s.cur.cad
  match c with
  | .cadHideBody => onBodies fun src rows =>
    if names.isEmpty then s.bodyPick rows bodiesTitle (.cadBody ·.name) else
    ((s.cadHideBodies src names).withMessage s!"Hidden: {named names}", #[.redraw])
  | .cadOnlyBody => onBodies fun src _ =>
    if names.isEmpty then s.say "Select a face of the body, or point at it" else
    ((s.cadOnlyBodies src names).withMessage s!"Shown alone: {named names}", #[.redraw])
  | .cadAllBodies => onBodies fun src rows =>
    ((s.cadAllBodies src).withMessage s!"All {rows.size} bodies are shown", #[.redraw])
  | .cadBodies => onBodies fun _ rows => s.bodyPick rows bodiesTitle (.cadBody ·.name)
  | .cadBodyColor => onBodies fun _ rows =>
    if names.isEmpty then s.bodyPick rows whichTitle (.cadBodyColorOf #[·.name])
    else s.cadBodyColorPick names
  | _ => none

end RunCadBodies

end Ideil.UI
