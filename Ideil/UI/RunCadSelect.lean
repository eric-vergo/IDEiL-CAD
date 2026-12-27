/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.CadFill
import Ideil.UI.CadWords
import Ideil.UI.RunCadCamera
import Ideil.UI.RunPanel

/-!
# The selection of a CAD view: the pointer, the keys and the commands

The pointer lights and selects the parts of the solid shown, and the source text that made them is
marked in the editor (`Cad.Selection`, `Cad.Links`):

* the part under the pointer is lit; a left click selects it alone, with Shift (or Cmd) it is added
  or taken away, and a click beside the solid selects nothing;
* `n` selects the next part behind the one selected under the pointer, Enter goes to the source of
  the selection, `F` frames it, and Escape gives it up;
* a selection brings its source into view in the editor beside, without moving the text cursor;
* the text cursor in a piece of source lights the faces that the piece made.

`State.cadFollow` runs after each update: a new scene, its links and the text cursor change what is
marked.

## Implementation notes

A click is a press and a release within `clickReach` points. The selection is of the release, at the
place of the press.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace RunCadSelect

/-- How far the pointer can go between the press and the release of a click, in window points. -/
def clickReach : Float := 4

/-- The view's source ranges for its selection in its own document, in the order of the parts. -/
def ranges (p : Cad.Pane) : Array (Pos × Pos) := Id.run do
  let some l := p.shownLinks? | return #[]
  let some sc := p.shownScene? | return #[]
  if p.sel.waits sc.id then return #[]
  let mut out := #[]
  for q in p.sel.shown do
    for i in l.sources sc.scene q do
      let some part := l.parts[i]? | continue
      if part.module?.isSome then continue
      let some (a, b) := part.range? | continue
      let r := (⟨a.1, a.2⟩, ⟨b.1, b.2⟩)
      unless out.contains r do out := out.push r
  return out

/-- The rows of the text above a range that is brought into view. -/
def rowsAbove : Nat := 3

end RunCadSelect

/-- The background of the source of a selected part: the colour of the selection thinned over the
background of the editor. -/
def Cad.sourceBg (th : Theme) : Color :=
  let pal := ThemePalette.ofTheme th
  let mark := Cad.Mark.selected.color
  let over := ThemePalette.rgbOf (ThemePalette.wordIn pal mark ThemePalette.defaultBg)
  let base := ThemePalette.rgbOf (ThemePalette.wordIn pal th.editor.bg ThemePalette.defaultBg)
  let mix (a b : UInt8) : UInt8 := ((a.toNat * 35 + b.toNat * 65) / 100).toUInt8
  .rgb (mix over.r base.r) (mix over.g base.g) (mix over.b base.b)

namespace State

open RunCadSelect

/-- The ranges of the document `src` that made what is selected in its CAD view, for the text view
to mark. None while the view is out of date. -/
def cadSpans (s : State) (src : System.FilePath) : Array (Pos × Pos) :=
  match s.allDocs.find? (·.kind == .cad src) with
  | some d => ranges d.cad
  | none => #[]

/-- Scrolls the document of the view `src` in the group beside so that the first marked range is on
screen, when that document is the tab shown there. The text cursor stays. In a tab shown as rows,
the row of the range is selected. -/
def cadShowSource (s : State) (src : System.FilePath) : State :=
  match s.otherCur?, (s.cadSpans src)[0]? with
  | some d, some (a, _) =>
    if d.kind != .text || d.doc.path != src then s else
    let t := s.swapped
    -- a tab shown as rows selects the row; a closed one stays closed
    if t.asRows then
      match t.cur.fold.rowIdx? a.line with
      | some i => (t.selectRow i).scrollToCaretRow.swapped
      | none => s
    else
    if t.scrollLine ≤ a.line && a.line < t.scrollLine + t.editorRows then s else
    (t.setScrollLine (a.line - min a.line rowsAbove)).swapped
  | _, _ => s

/-- The part `h` selected in the view `src`, alone or with the others (`more`). -/
def cadSelect (s : State) (src : System.FilePath) (part : Cad.Part) (more : Bool) : State :=
  (s.modifyCad src fun p =>
    match p.facts? with
    | some sc => { p with sel := p.sel.pick sc part more, seek? := none }
    | none => p).cadShowSource src

/-- What a click on the part before the change says (`Cad.Pane.showsBefore`). -/
def cadBeforeNote : String :=
  Cad.Pane.beforeText ++ " can be turned, not picked. Pick again when the new one is there."

/-- Nothing selected in the view `src`. -/
def cadUnselect (s : State) (src : System.FilePath) : State :=
  s.modifyCad src fun p => { p with sel := p.sel.cleared }

/-- A user clearing the selection cancels a pending search for the old face too. -/
def cadClearSelection (s : State) (src : System.FilePath) : State :=
  s.modifyCad src fun p => { p with sel := p.sel.cleared, seek? := none }

/-- The parts of the active view under the place `a`, the front one first. -/
def cadHits (s : State) (a : Cad.At) : Array Cad.Hit :=
  let p := s.cur.cad
  match p.shownScene? with
  | some sc => sc.scene.hits p.camera a.u a.v (RunCadCamera.edgeReach * a.pt)
  | none => #[]

/-- The mouse of the selection. `none` means that the event is not for it. -/
def cadSelectMouse (s : State) (a : Cad.At) (m : Mouse) : Option (State × Array Cmd) :=
  let p := s.cur.cad
  if p.shownScene?.isNone || p.restricted.isSome then none else
  let sel (f : Cad.Selection → Cad.Selection) : State :=
    s.modifyCad a.src fun p => { p with sel := f p.sel }
  let at_ := (a.x.toUInt64.toNat, a.y.toUInt64.toNat)
  if p.showsBefore then
    match m.kind, m.button with
    | .drag, .none => some (sel ({ · with pointed := none, pointer? := some at_ }), #[])
    -- A fresh scene may arrive before release. Never arm a click on the old one.
    | .press, .left => some ((sel ({ · with hold := none })).say cadBeforeNote)
    | .release, .left => some (sel ({ · with hold := none }), #[])
    | .drag, .left => if p.owner == some .select then some (s, #[]) else none
    | _, _ => none
  else
  match m.kind, m.button with
  | .drag, .none =>
    let pointed := (s.cadHits a)[0]?.map fun (h : Cad.Hit) => h.part
    some (sel ({ · with pointed, pointer? := some at_ }), #[])
  | .press, .left => some (sel ({ · with hold := some { x := a.x, y := a.y } }), #[])
  | .drag, .left =>
    if p.owner != some .select then none else
    match p.sel.hold with
    | some h =>
      if h.moved || (a.x - h.x).abs + (a.y - h.y).abs ≤ clickReach then some (s, #[]) else
      some (sel ({ · with hold := some { h with moved := true } }), #[])
    | none => some (s, #[])
  | .release, .left =>
    match p.sel.hold with
    | none => some (s, #[])
    | some h =>
      let s := sel ({ · with hold := none })
      if h.moved || (a.x - h.x).abs + (a.y - h.y).abs > clickReach then some (s, #[]) else
      let more := m.mods.shift || m.mods.ctrl
      match (s.cadHits a)[0]? with
      | some hit => some (s.cadSelect a.src hit.part more, #[])
      | none => some (if more then s else s.cadClearSelection a.src, #[])
  | _, _ => none

/-- Selects the part behind the one selected under the pointer, the front one again after the last.
-/
def cadSelectNext (s : State) : State × Array Cmd :=
  let p := s.cur.cad
  if p.showsBefore then s.say cadBeforeNote else
  let hits? : Option (System.FilePath × Array Cad.Part) := do
    let (x, y) ← p.sel.pointer?
    let a ← s.cadAt? (layout s) x y
    return (a.src, (s.cadHits a).map (·.part))
  match hits? with
  | none => s.say "Point at the solid first"
  | some (src, hits) =>
    if hits.isEmpty then s.say "Nothing under the pointer" else
    let i := match hits.findIdx? p.sel.shown.contains with
      | some i => (i + 1) % hits.size
      | none => 0
    (s.cadSelect src hits[i]! false, #[])

/-- Goes to the source of the selection: the text cursor at the start of the piece that made the
part selected first, in the group that has the document. -/
def cadRevealSource (s : State) : State × Array Cmd :=
  let cad? := if s.cur.kind.isCad then some s.cur else
    s.allDocs.find? fun d => d.kind.isCad && d.kind.cadSrc? == some s.cur.doc.path
  match cad? with
  | none => s.say "Not a CAD view"
  | some d =>
    let p := d.cad
    if p.sel.picked.isEmpty then s.say "Nothing is selected in the CAD view" else
    if p.outOfDate then
      s.say "The CAD view is out of date: its source is known when the new solid is there" else
    let loft? := p.shownLoft?.filter (·.version == p.version)
    match p.shownLinks?, loft? with
    | none, none =>
      s.say "The CAD view does not know which source made the selection"
    | _, _ =>
      -- the faces of a loft are all made by its call
      match (ranges p)[0]? <|> loft?.map fun l => (⟨l.call.1, l.call.2⟩, ⟨l.call.1, l.call.2⟩) with
      | none => s.say s!"No place in this document made the selection{(p.shownScene?.map fun sc =>
          p.sourceText sc.scene p.sel.shown).getD ""}"
      | some (a, _) =>
        let src := d.kind.cadSrc?.getD ""
        let isDoc (x : EditorDoc) : Bool := x.kind == .text && x.doc.path == src
        let (s, c) := if s.docs.any isDoc then (s, #[]) else s.focusGroup (1 - s.activeGroup)
        match s.docs.findIdx? isDoc with
        | none => s.say "The document's tab is closed"
        | some i =>
          let (s, c1) := s.switchTab i
          let (s, c2) := s.jumpTo a
          (s, c ++ c1 ++ c2)

/-- Selects, in the CAD view of the active document, the faces made by the piece of source at the
text cursor and the pieces inside it. -/
def cadRevealInView (s : State) : State × Array Cmd :=
  let src := s.cur.doc.path
  match (s.allDocs.find? (·.kind == .cad src)).map (·.cad) with
  | none => s.say "No CAD view of this file is open"
  | some p =>
    match p.shownLinks?, p.facts? with
    | some l, some sc =>
      let c := s.buf.cur
      let parts := l.within sc.shape c.line c.col
      if parts.isEmpty then s.say "The source here made no face of the solid shown" else
      (s.modifyCad src fun p =>
        { p with sel := parts.foldl (fun sel q => sel.pick sc q true) p.sel.cleared }, #[])
    | _, _ => s.say "The CAD view does not know which source made its faces"

/-- Frames the selection of the active CAD view. -/
def cadFitSelection (s : State) : State × Array Cmd :=
  match s.cur.kind.cadSrc?, s.cur.cad.selectionBox? with
  | some src, some b =>
    (s.modifyCad src fun p => RunCadCamera.moved p (p.camera.fit b) s.nowMs, #[])
  | _, _ => s.say "Nothing is selected in the CAD view"

/-- The keys of the selection. `none` means that the key is not for it. -/
def cadSelectKey (s : State) (k : Key) : Option (State × Array Cmd) :=
  match s.cur.kind.cadSrc? with
  | none => none
  | some src =>
    let sel := s.cur.cad.sel
    match k with
    | .esc => if sel.picked.isEmpty && sel.note.isEmpty && s.cur.cad.seek?.isNone then none
        else some (s.cadClearSelection src, #[])
    | .char 'n' => some s.cadSelectNext
    | .char 'F' => some s.cadFitSelection
    | .enter => if sel.picked.isEmpty then none else some s.cadRevealSource
    | _ => none

/-- `s` with the selection of each CAD view of its focused group brought to the scene shown, its
links and the text cursor of `cursor?`: the document that has the focus and the place in it. -/
def cadFollowGroup (s : State) (cursor? : Option (System.FilePath × Nat × Nat)) : State := Id.run do
  if !s.docs.any (·.kind.isCad) then return s
  let mut s := s
  for i in [0:s.docs.size] do
    let d := s.docs[i]!
    let some src := d.kind.cadSrc? | continue
    let p := d.cad
    let some sc := p.facts? | continue
    let mut sel := p.sel
    let mut changed := false
    if sel.scene != sc.id || (!sel.linked && sc.links?.isSome) then
      sel := sel.settle sc
      changed := true
    let mut seek? := p.seek?
    if let some x := seek? then
      if !sel.picked.isEmpty || s.form?.isSome || p.sceneOf? != some x.decl then
        seek? := none
      else if sc.links?.isSome then
        sel := match p.findSource? x with
          | some part => sel.pick sc part false
          | none => { sel with note := Cad.lostText 1 0 }
        seek? := none
      else if !sc.linksDue then seek? := none
      if seek?.isNone then changed := true
    let place := do
      if p.shownLinks?.isNone then none
      let (f, at_) ← cursor?
      if f == src then some at_ else none
    if sel.cursor? != place then
      let fromText := match place, p.shownLinks? with
        | some (line, col), some l => l.at sc.shape line col
        | _, _ => #[]
      sel := { sel with cursor? := place, fromText }
      changed := true
    let q := if changed then { p with sel, seek? } else p
    -- the marks over the picture of the CPU
    let q := if q.gpuWanted && q.sel.fill.scene == 0 then q else
      q.refreshFill (sel.hold.any (·.moved) || s.nowMs < p.pictureAfter)
    if changed || !q.gpuWanted || p.sel.fill.scene != 0 then
      s := { s with docs := s.docs.set! i { d with cad := q } }
  return s

/-- The selections of the CAD views of both editor groups, after an update. -/
def cadFollow (s : State) : State :=
  if !s.allDocs.any (·.kind.isCad) then s else
  let cursor? := if s.focus == .editor && s.cur.kind == .text then
      some (s.cur.doc.path, s.buf.cur.line, s.buf.cur.col)
    else none
  let s := s.cadFollowGroup cursor?
  if s.isSplit then (s.swapped.cadFollowGroup cursor?).swapped else s

end State

namespace RunCadSelect

/-- The commands of the selection. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  let inView (f : State → State × Array Cmd) : Option (State × Array Cmd) :=
    some (if s.cur.kind.isCad then f s else s.say "Not a CAD view")
  match c with
  | .cadRevealSource => some s.cadRevealSource
  | .cadRevealInView => some s.cadRevealInView
  | .cadClearSelection => inView fun s => ((s.cur.kind.cadSrc?.map s.cadClearSelection).getD s, #[])
  | .cadSelectNext => inView (·.cadSelectNext)
  | .cadFitSelection => inView (·.cadFitSelection)
  | _ => none

end RunCadSelect

end Ideil.UI
