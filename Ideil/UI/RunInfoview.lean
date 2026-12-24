/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunCore
import Ideil.UI.RunPanel

/-!
# Infoview commands, mouse and keys

* `pinInfoview` (Ctrl-K Ctrl-P): pins the infoview at the cursor, or unpins it. When it is pinned,
  the goals stop to follow the cursor, and the title shows `[pinned]`.
* `toggleInfoview` (F9): the toggle of RunCore, with two more effects. A manual toggle ends the
  auto-show for the document. When IDEiL hides the focused pane, the focus goes back to the editor.
* `sidebarNarrower` and `sidebarWider` (Ctrl-Shift-Left and Ctrl-Shift-Right), when the infoview has
  the focus, resize the infoview instead. Left makes it narrower, and Right makes it wider, by 2
  columns for each step. The width is at least `Layout.minInfoWidth`, and at most what still fits
  the window.
* `press` (a left press in the pane, from `Update.updateCore` before `mouseEvent`) focuses the pane.
  On a body row, it selects the row and toggles its section or goal (as Enter does). On a `Messages`
  or `All messages` row, it moves the cursor to the start of the diagnostic (Go Back returns).
* `key` (from `Update.baseKey`): Enter on such a row jumps in the same way. Left and Right collapse
  and expand.
* `clickable` tells the GUI pointer (`IdeilGui.shapeAt`) which rows take a click.

* Hover inside the goals: a press on a goal span that has a hover selects it, and asks the engine
  for its hover. Ctrl-click, or Enter on a `const` span, goes to its definition. F4 or Ctrl-K Ctrl-I
  with the pane focused shows the hover of the span under the span cursor (`hoverCmd`).
* `infoviewWider` and `infoviewNarrower` resize the infoview from any pane when it is shown.

`press` and `key` are hooked in `Update.lean` (as `RunTree.treeMouse` and `treeKey` are), not in the
`.press` arm of `Reduce`. The reason is that `Reduce` is below this module in the import graph.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace RunInfoview

/-- Changes the infoview width by `d` columns, between `Layout.minInfoWidth` and what still fits
next to the sidebar. -/
def widthBy (s : State) (d : Int) : State × Array Cmd :=
  let fit := Layout.maxInfoWidth s.cols (layout s).sidebar.w
  let w := Int.toNat (Int.ofNat s.prefs.infoWidth + d)
  let w := max Layout.minInfoWidth (min w fit)
  ({ s with prefs := { s.prefs with infoWidth := w },
            message := s!"Infoview width {w}" }.clampScroll,
   #[.redraw])

/-- Pins the infoview at the cursor, or unpins it (Ctrl-K Ctrl-P). -/
def pin (s : State) : State × Array Cmd :=
  let info := s.cur.info.togglePin s.buf.cur
  let message := match info.pinned with
    | some p =>
      s!"Infoview pinned at Ln {p.line + 1}, Col {p.col + 1} ({s.keyOf .pinInfoview} unpins)"
    | none => "Infoview unpinned"
  ({ s.modifyDoc (fun d => { d with info }) with message }, #[])

/-- The infoview row (with the index of `render`, 0 = title) under screen cell `(col, row)`. The
value is `none` outside the text of the pane (its border column is `.infoBorder`). -/
def rowUnder (s : State) (col row : Nat) (next : Nat := 0) : Option Nat :=
  let l := layout s
  match l.hit col row with
  | some .infoview =>
    let rc := l.infoview
    if row == rc.y then some 0 else
    -- a row shown in part under the last whole one (`Mouse.nextRow`) stands for that one
    some (s.infoState.rowAt s.infoWidth s.infoBodyRows (row - rc.y - 1 + next))
  | _ => none

/-! ### Hover inside the goals -/

/-- The goal span with a hover under screen cell `(col, row)`. The value has its row (with the index
of `render`), its `[c0, c1)` cell columns in the pane, and what it refers to. -/
def spanUnder (s : State) (col row : Nat) (next : Nat := 0) :
    Option (Nat × Nat × Nat × SpanRef) := do
  let i ← rowUnder s col row next
  guard (i > 0)
  let rc := (layout s).infoview
  guard (col > rc.x)
  let (c0, c1, r) ← s.infoState.spanAtCell? s.infoWidth i (col - rc.x - 1)
  return (i, c0, c1, r)

/-- Asks the engine for the hover of span `r` on infoview row `i` (the box is anchored at cell
column `c0`). With `jump`, it goes to the definition instead (Enter or Ctrl-click on a `const`). -/
def requestGoalHover (s : State) (i c0 : Nat) (r : SpanRef) (jump : Bool := false)
    (auto : Bool := false) : State :=
  let part : UIGoalPart := r.part
  { s with navReq? := some { id := s.navNextId, kind := .goalHover r.goal part r.line r.col jump,
                             pos := s.infoState.pos, path := s.infoTab.doc.path, auto },
           navNextId := s.navNextId + 1, goalHoverAnchor? := some (i, c0), hover? := none }

/-- The span on which F4 and Enter act: the span of the span cursor, otherwise the first span of the
selected row. -/
def cursorSpan? (s : State) : Option (Nat × Nat × SpanRef) :=
  let st := s.infoState
  match st.selectedSpan? s.infoWidth with
  | some x => some x
  | none => (st.hoverSpans s.infoWidth st.sel)[0]?

/-- F4 or Ctrl-K Ctrl-I with the infoview focused: the hover of `cursorSpan?`. -/
def hoverCmd (s : State) : State × Array Cmd :=
  match s.engineRefusal? "Hover in the goals" with
  | some m => s.say m
  | none =>
  match cursorSpan? s with
  | some (c0, _, r) => (requestGoalHover s s.infoState.sel c0 r, #[])
  | none => s.say "No term on this infoview row (Left/Right select one on a goal row)"
/-- True if a click on `(col, row)` acts: a toggle row, a message row or a goal span that has a
hover. -/
def clickable (s : State) (col row : Nat) : Bool :=
  match rowUnder s col row with
  | some i =>
    let st := s.infoState
    i > 0 && (((st.rowToggles s.infoWidth).getD i none).isSome ||
      ((st.rowTargets s.infoWidth).getD i none).isSome || (spanUnder s col row).isSome)
  | none => false

/-- A left press in the infoview. `none` means that the press is not for the infoview (other panes,
other buttons, the border drag, an open overlay). -/
def press (s : State) (m : Mouse) : Option (State × Array Cmd) :=
  if s.mode != .normal || s.overlay.isSome || m.kind != .press || m.button != .left then none else
  match rowUnder s m.col m.row m.nextRow with
  | none => none
  | some i =>
    let span? := spanUnder s m.col m.row m.nextRow
    let s := { s with focus := .infoview }
    let (st, target) := s.infoState.press i s.infoWidth s.infoBodyRows
    let s := s.setInfo st
    match target with
    | some p => some (s.jumpTo p)
    | none =>
      -- a click on a goal span selects it and shows its hover (Ctrl-click: definition)
      match span? with
      | some (i, c0, _, r) =>
        let st := s.infoState
        let j := (st.hoverSpans s.infoWidth i).findIdx? (·.2.2 == r)
        let s := s.setInfo { st with sel := i, spanSel := j }
        let jump := m.mods.ctrl && r.kind == "const"
        some (requestGoalHover s i c0 r jump, #[])
      | none => some (s, #[])

/-- The keys when the pane has the focus. Enter on a message row jumps to the diagnostic. Left and
Right collapse and expand the toggle of the selected row. `none` means that `paneKey` has the other
keys (Enter on a toggle, movement keys, Esc). -/
def key (s : State) (k : Key) : Option (State × Array Cmd) :=
  if s.focus != .infoview then none else
  match k with
  | .left | .right => some (s.setInfo (s.infoState.update k s.infoWidth s.infoBodyRows), #[])
  | .enter =>
    let st := s.infoState
    -- Enter on a `const` span under the span cursor goes to its definition
    match st.selectedSpan? s.infoWidth with
    | some (c0, _, r) =>
      if r.kind == "const" then some (requestGoalHover s st.sel c0 r (jump := true), #[]) else
      some (requestGoalHover s st.sel c0 r, #[])
    | none =>
    match (st.rowTargets s.infoWidth).getD st.sel none with
    | some p => if st.sel == 0 then none else some (s.jumpTo p)
    | none => none
  | _ => none

/-- The commands of the infoview (see the module doc). The value is `none` for the other commands,
and for the resize keys and F4 when the infoview does not have the focus. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .pinInfoview => some (pin s)
  | .hover => if s.focus == .infoview then some (hoverCmd s) else none
  | .toggleInfoview =>
    let (s', cmds) := s.toggleInfoview
    let s' := s'.modifyDoc fun d => { d with info := { d.info with autoShown := true } }
    some (s'.normalizeFocus, cmds)
  | .sidebarNarrower => if s.focus == .infoview then some (widthBy s (-2)) else none
  | .sidebarWider => if s.focus == .infoview then some (widthBy s 2) else none
  -- from any pane while the infoview is shown
  | .infoviewWider | .infoviewNarrower =>
    if !s.prefs.infoview then some (s.say "The infoview is hidden (F9 shows it)")
    else some (widthBy s (if c == .infoviewWider then 2 else -2))
  | _ => none

end RunInfoview

end Ideil.UI
