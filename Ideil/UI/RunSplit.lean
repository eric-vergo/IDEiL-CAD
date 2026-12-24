/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunCore
import Ideil.UI.RunTree

/-!
# Split editor

Two editor groups side by side. `State.docs` and `active` are always the tabs of the focused group.
The other group waits in `State.other?`, and `State.focusGroup` swaps the two (`State.lean`). Thus
each handler that works on "the tabs" continues to work on the focused group. `activeGroup` tells on
which side the focused group is (0 left, 1 right). `Layout.compute` puts the rectangles of the
focused group in `gutter/text/tabBar/breadcrumbs`, and the rectangles of the other group in
`gutter2/text2/tabBar2/breadcrumbs2`.

* `splitEditor` (`View: Split Editor Right`, Ctrl-\ or Cmd-\): a right group with one blank untitled
  tab, focused. IDEiL refuses it below `Layout.splitMinCols` editor columns. A file opened there
  replaces the blank tab (`State.openDoc`).
* `joinEditors` (Ctrl-K J): the tabs of the other group go after the tabs of the focused group.
* `focusGroup g` (Ctrl-1 and Ctrl-2 in the GUI, Ctrl-K 1 and Ctrl-K 2), and `focusOtherGroup`
  (Ctrl-K O).
* `moveTabToOther i` (`View: Move Tab to Other Group`, the `Move to Other Group` of the tab menu, a
  tab dragged across). The tab becomes the active tab of the other group, and the focus follows it.
  A group left without tabs closes, and the other group is then the only one.
* `openInOtherGroup d`: the "to the side" of Markdown, and the `Open to the Side` of the tab menu.
* `splitMouse` (a hook in `Update.updateCore`): a press in the other group focuses it, and the same
  event is handled again there. The wheel there scrolls it, and does not move the focus, the caret
  or the selection (as in VS Code). The border drags (a double click gives half). A tab pressed and
  released over the other group moves there.

The same file is never open in both groups. An open of the file focuses the group that has it.

This module also has the scroll of the pixel tab strip (`tabStripScrollPx`, `syncTabScroll`,
`revealTabTarget`, `tabDragAutoScroll`), and the reorder of tabs by drag.

## References

* `docs/design/split-view-layout.md`: the design of the split editor.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace State

/-- Scrolls the pixel tab strip by `d` points. It is possible that the active tab leaves the view.
-/
def tabStripScrollPx (s : State) (d : Int) : State :=
  match s.pxGeom with
  | none => s
  | some g =>
    let room := State.pxTabRoom g (layout s).tabBar.w
    let off := s.pxTabScroll room
    { s with tabScrollPx? := some (Int.toNat (max 0 (Int.ofNat off + d)), s.active) }

/-- The stored strip scrolls become the shown scrolls (the active tab revealed from where the strip
was), for both groups. The next reveal starts from them. -/
def syncTabScroll (s : State) : State := Id.run do
  let some g := s.pxGeom | return s
  let l := layout s
  let mut s := s
  if !l.tabBar.isEmpty then
    let want := some (s.pxTabScroll (State.pxTabRoom g l.tabBar.w), s.active)
    if s.tabScrollPx? != want then s := { s with tabScrollPx? := want }
  if let some og := s.other? then
    let s2 := s.inactiveLook
    let l2 := layout s2
    if !l2.tabBar.isEmpty then
      let want := some (s2.pxTabScroll (State.pxTabRoom g l2.tabBar.w), s2.active)
      if og.tabScrollPx? != want then
        s := { s with other? := some { og with tabScrollPx? := want } }
  return s

/-- A script target `@tab:<name>` or `@tab.close:<name>` (`2:` for the other group), whose tab is
not fully in view. IDEiL first scrolls the strip to show it. Then the target is on the screen. -/
def revealTabTarget (s : State) (target : String) : State := Id.run do
  let some g := s.pxGeom | return s
  let some rest := (if target.startsWith "tab.close:" then some (target.drop 10).toString
    else if target.startsWith "tab:" then some (target.drop 4).toString else none) | return s
  let (other, n) := if rest.startsWith "2:" then (true, (rest.drop 2).toString) else (false, rest)
  if other && s.other?.isNone then return s
  let st := if other then s.swapped else s
  let some i := st.docs.findIdx?
    (fun d => d.pxTabName.map (fun c => if c == ' ' then '_' else c) == n) | return s
  let l := layout (if other then s.inactiveLook else s)
  if l.tabBar.isEmpty then return s
  let room := State.pxTabRoom g l.tabBar.w
  let ws := st.pxTabWs
  let off := st.pxTabScroll room
  let x := (ws.extract 0 i).foldl (· + ·) 0
  let w := ws.getD i 0
  let off' := if x < off then x else if x + w > off + room then x + w - min (x + w) room else off
  if off' == off then return s
  let st := { st with tabScrollPx? := some (off', st.active) }
  return if other then st.swapped else st

/-- A dragged tab near the ends of the strip scrolls it by 12 points for each motion event. This
applies inside 24 points of either end of the room. -/
def tabDragAutoScroll (s : State) (m : Mouse) : State := Id.run do
  let some g := s.pxGeom | return s
  let some (x, _) := m.pt | return s
  let l := layout s
  let some p := l.px | return s
  if l.tabBar.isEmpty then return s
  let x0 := p.colX l.tabBar.x
  let room := State.pxTabRoom g l.tabBar.w
  if x < x0 + 24 then return s.tabStripScrollPx (-12)
  if x + 24 ≥ x0 + room && x < x0 + room + 24 then return s.tabStripScrollPx 12
  return s

/-- The hint drawn in a group with only the blank tab. -/
def splitHint (s : State) : String :=
  s!"Open a file in this group ({s.keyOf .quickOpen}) or drag a tab here"

/-- The number of editor columns now (the window without the sidebar and the infoview). -/
def editorWidth (s : State) : Nat :=
  let l := layout s
  s.cols - l.sidebar.w - l.infoview.w

/-- `some message` when the terminal has no room for two groups. With pixel chrome, IDEiL never
refuses a split, as in VS Code. Below the minimums of the groups, the panes go past the window. -/
def splitRefused? (s : State) : Option String :=
  -- the infoview yields to a split (`layout`), so only the sidebar counts
  let w := editorWidth (s.setShowGoals false)
  if s.pxGeom.isSome || w ≥ Layout.splitMinCols then none
  else some s!"Split needs at least {Layout.splitMinCols} editor columns (now {w})"

/-- A blank untitled tab, named as for File ▸ New File (`untitled-N.lean`, over both groups). -/
def blankTab (s : State) : EditorDoc := Id.run do
  let mut k := 1
  let all := s.allDocs
  for _ in [0:all.size + 1] do
    if all.any (·.doc.path.toString == s!"untitled-{k}.lean") then k := k + 1 else break
  -- Lean, like File > New File's untitled tab
  return { doc := { path := s!"untitled-{k}.lean" }, untitled := true, lang := .lean }

/-- `View: Split Editor Right`: a right group with a blank tab, focused. -/
def splitEditor (s : State) : State × Array Cmd :=
  if s.isSplit then
    let (s, c) := s.focusGroup 1
    (s.withMessage "The editor is already split (two groups at most)", c)
  else if let some m := s.splitRefused? then s.say m else
  let s := s.modifyDoc fun d => { d with undo := d.undo.breakGroup }
  let blank := s.blankTab
  ({ s with other? := some { docs := s.docs, active := s.active }, docs := #[blank], active := 0,
            activeGroup := 1, focus := .editor, message := s.splitHint },
   #[.docSwitched])

/-- `View: Join Editors`: the tabs of the other group go after the tabs of the focused group (blank
placeholder tabs are removed). -/
def joinEditors (s : State) : State × Array Cmd :=
  match s.other? with
  | none => s.say "Join Editors: the editor is not split"
  | some g =>
    let mine := s.docs.filter (!·.isBlank)
    let theirs := g.docs.filter (!·.isBlank)
    let cur := s.cur
    let docs := mine ++ theirs
    let docs := if docs.isEmpty then #[cur] else docs
    let active := (docs.findIdx? (·.doc.path == cur.doc.path)).getD 0
    ({ s with docs, active, other? := none, activeGroup := 0, splitDropHover := false,
              focus := .editor },
     #[.docSwitched])

/-- Focuses the other group (a message without a split). -/
def focusOtherGroup (s : State) : State × Array Cmd :=
  if !s.isSplit then s.say s!"No other editor group ({s.keyOf .splitEditor} splits)"
  else s.focusGroup (1 - s.activeGroup)

/-- Focuses the first (`g = 0`) or the second group. -/
def focusGroupCmd (s : State) (g : Nat) : State × Array Cmd :=
  if g == 1 && !s.isSplit then
    s.say s!"No second editor group ({s.keyOf .splitEditor} splits)"
  else s.focusGroup g

/-- `docs` without tab `i`, and the active index after it is gone. -/
private def without (docs : Array EditorDoc) (active i : Nat) : Array EditorDoc × Nat :=
  let rest := docs.extract 0 i ++ docs.extract (i + 1) docs.size
  (rest,
    if i <
    active then active - 1 else if i == active then min i (rest.size - min rest.size 1) else active)

/-- Moves tab `i` of the focused group to the other group (which IDEiL creates if necessary). It
becomes the active tab there, and the focus follows it. A group left without tabs closes. Without a
split, the only tab leaves a blank tab behind. -/
def moveTabToOther (s : State) (i : Nat) : State × Array Cmd :=
  if i ≥ s.docs.size then (s, #[]) else
  let d := s.docs[i]!
  let s := s.modifyDoc fun d => { d with undo := d.undo.breakGroup }
  let msg := s!"Moved {d.tabName} to the other group"
  match s.other? with
  | none =>
    if let some m := s.splitRefused? then s.say m else
    let (rest, act) := without s.docs s.active i
    let rest := if rest.isEmpty then #[s.blankTab] else rest
    ({ s with docs := #[d], active := 0, other? := some { docs := rest, active := act },
              activeGroup := 1,
              focus := .editor, message := msg }, #[.docSwitched])
  | some g =>
    let target := (g.docs.filter (!·.isBlank)).push d
    let (rest, act) := without s.docs s.active i
    if rest.isEmpty then
      ({ s with docs := target, active := target.size - 1, other? := none, activeGroup := 0,
                focus := .editor, message := msg }, #[.docSwitched])
    else
      ({ s with docs := target, active := target.size - 1,
                other? := some { docs := rest, active := act },
                activeGroup := 1 - s.activeGroup, focus := .editor, message := msg },
                  #[.docSwitched])

/-- Shows `d` in the other group (which IDEiL creates if necessary), and focuses it:

* a tab of the focused group with its path moves there;
* a tab that the other group has is focused;
* otherwise `d` is added there. -/
def openInOtherGroup (s : State) (d : EditorDoc) : State × Array Cmd :=
  match s.docs.findIdx? (·.doc.path == d.doc.path) with
  | some i => s.moveTabToOther i
  | none =>
    match s.other? with
    | none =>
      if let some m := s.splitRefused? then s.say m else
      let s := s.modifyDoc fun d => { d with undo := d.undo.breakGroup }
      ({ s with other? := some { docs := s.docs, active := s.active }, docs := #[d], active := 0,
                activeGroup := 1, focus := .editor }, #[.docSwitched])
    | some _ =>
      let (s, c) := s.focusGroup (1 - s.activeGroup)
      match s.docs.findIdx? (·.doc.path == d.doc.path) with
      | some i => ({ s with active := i }, c)
      | none =>
        let docs := (s.docs.filter (!·.isBlank)).push d
        ({ s with docs, active := docs.size - 1 }, c ++ #[.docSwitched])

/-- Opens file `p` in the other group:

* when the focused group has it, it moves there;
* when the other group has it, it is focused;
* otherwise it is loaded there (`Cmd.openFile` into the focused other group, which replaces its
  blank tab). -/
def openFileInOther (s : State) (p : System.FilePath) : State × Array Cmd :=
  match s.docs.findIdx? (fun d => s.absPath d.doc.path == s.absPath p) with
  | some i => s.moveTabToOther i
  | none =>
    if s.isSplit then let (s, c) := s.focusGroup (1 - s.activeGroup); (s, c ++ #[.openFile p]) else
    let (s, c) := s.splitEditor
    if s.isSplit then (s.clearMessage, c ++ #[.openFile p]) else (s, c)

/-! ### Mouse -/

/-- Moves tab `i` to position `j` in the focused group (the active tab follows). -/
def reorderTabRaw (s : State) (i j : Nat) : State :=
  if i == j || i ≥ s.docs.size || j ≥ s.docs.size then s else
  let d := s.docs[i]!
  let rest := s.docs.extract 0 i ++ s.docs.extract (i + 1) s.docs.size
  let docs := rest.extract 0 j ++ #[d] ++ rest.extract j rest.size
  let active := if s.active == i then j
    else if i < s.active && s.active ≤ j then s.active - 1
    else if j ≤ s.active && s.active < i then s.active + 1
    else s.active
  { s with docs, active, tabFirst? := none, message := s!"Moved {d.tabName} to position {j + 1}" }

/-- True if the cell is over the other group. Without a split, this is the right half of the text
area, where a dropped tab splits the editor. -/
def overDropTarget (s : State) (col row : Nat) : Bool :=
  let l := layout s
  if s.isSplit then
    match l.hit col row with
    | some .text2 | some .gutter2 | some .tabBar2 | some .breadcrumbs2 => true
    | _ => false
  else s.docs.size > 1 && l.text.contains col row && col ≥ l.text.x + l.text.w / 2

private def dropMessage (name : String) : String := s!"Move {name} to the other group (release)"

/-- The mouse of the split editor. `again` handles the event one more time. This occurs after a
press in the other group focused it, or with the groups swapped for a wheel over it. `none` means
that the event is not for the split editor. -/
def splitMouse (s : State) (m : Mouse) (again : Option (State → State × Array Cmd)) :
    Option (State × Array Cmd) :=
  if s.mode != .normal || s.overlay.isSome then none else
  let l := layout s
  let other : Bool := match l.hit m.col m.row s.isGui with
    | some .text2 | some .gutter2 | some .tabBar2 | some .breadcrumbs2 => true
    | _ => false
  let refocus := fun (_ : Unit) => again.bind fun again =>
    let (s1, c1) := s.focusGroup (1 - s.activeGroup)
    let (s2, c2) := again s1
    some (s2, c1 ++ c2)
  -- the wheel scrolls the other group where it is, as VS Code: the event is handled on the
  -- swapped state (the other group's rectangles are then the editor's), and the groups swap back
  -- with the focus, the popups and the focused group's caret and selection as they were
  let scrollOther := fun (_ : Unit) => again.bind fun again =>
    let (s2, c) := again { s.swapped with focus := .editor, hover? := none, completion? := none,
                                          completionPending? := none }
    some ({ s2.swapped with focus := s.focus, hover? := s.hover?, completion? := s.completion?,
                            completionPending? := s.completionPending? }, c)
  match m.kind with
  | .press =>
    match l.hit m.col m.row s.isGui with
    | some .splitBorder =>
      if m.button != .left then none
      else if m.clicks ≥ 2 then
        let s := if s.cadLayout.on then { s with cadLayout := s.cadLayout.setWidth 0 }
          else { s with prefs := { s.prefs with splitWidth := 0 } }
        some ({ s with drag := none }.clampScroll, #[.redraw])
      else some ({ s with drag := some .splitBorder }, #[])
    | some .tabBar =>
      if m.button != .left || m.mods.ctrl || m.mods.shift then none else
      match s.tabAt l.tabBar.x m.col with
      | some (i, false) =>
        let (s1, c1) := s.switchTab i; some ({ s1 with drag := some (.tab i) }, c1)
      | _ => none
    | _ => if other then refocus () else none
  | .pinch => none
  -- the horizontal wheel too
  | .wheelUp | .wheelDown | .wheelLeft | .wheelRight => if other then scrollOther () else none
  | .drag =>
    match s.drag with
    | some .splitBorder =>
      let right := s.cols - l.infoview.w
      let ew := s.editorWidth
      let w :=
        max Layout.splitMinGroup (min (right - min right m.col) (ew - min ew Layout.splitMinGroup))
      -- with pixel chrome the border follows the pointer by points (the groups' split view)
      match s.pxGeom, m.pt with
      | some _, some (x, _) => some (s.sashDragTo .splitBorder x, #[])
      | _, _ =>
      if s.cadLayout.on then some (s, #[]) else
      some ({ s with prefs := { s.prefs with splitWidth := w } }.clampScroll, #[])
    | some (.tab i) =>
      let s := s.tabDragAutoScroll m  -- the strip scrolls at its ends
      let over := s.overDropTarget m.col m.row
      let name := (s.docs[i]?.map (·.tabName)).getD ""
      let message := if over then dropMessage name
        else if s.message == dropMessage name then "" else s.message
      some ({ s with splitDropHover := over, message }, #[])
    | _ => none
  | .release =>
    match s.drag with
    | some .splitBorder => some ({ s with drag := none, sash? := none }, #[])
    | some (.tab i) =>
      let name := (s.docs[i]?.map (·.tabName)).getD ""
      let over := s.overDropTarget m.col m.row
      let s := { s with drag := none, splitDropHover := false,
                        message := if s.message == dropMessage name then "" else s.message }
      if over then some (s.moveTabToOther i) else
      -- released over another tab of its own strip: reordered there
      match (if l.tabBar.contains m.col m.row then s.tabAt l.tabBar.x m.col else none) with
      | some (j, _) => if j != i then some (s.reorderTabRaw i j, #[]) else some (s, #[])
      | none => some (s, #[])
    | _ => none

end State

namespace RunSplit

/-- The commands of the split editor. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c, s with
  | .splitEditor, s => some s.splitEditor
  | .joinEditors, s => some s.joinEditors
  | .focusGroup1, s => some (s.focusGroupCmd 0)
  | .focusGroup2, s => some (s.focusGroupCmd 1)
  | .focusOtherGroup, s => some s.focusOtherGroup
  | .moveTabToOther, s => some (s.moveTabToOther s.active)
  | .openToSide, s => some (s.openInOtherGroup s.cur)
  | _, _ => none

end RunSplit

end Ideil.UI
