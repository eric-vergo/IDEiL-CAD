/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.State.Layout

/-!
# The CAD layout on the state

Switching the CAD layout on and off, and the rule that keeps its two columns in order.

* `enterCadLayout` keeps the ordinary window (`CadLayout.Kept`) and hides its side bar, panel and
  infoview.
* `leaveCadLayout` gives the ordinary window back: its panes with their sizes in points, its editor
  groups and their active tabs. Tabs closed since are gone, tabs opened since stay, and the CAD
  views that the layout itself opened are closed. When the user went to another file meanwhile,
  that file is the active tab.
* `cadColumns?` is the order of the layout: the texts are at the left and the CAD views at the
  right. The picture belongs to the text. The focused column leads: another text brings its own
  view, and another view brings its own text.
* `ordinary` is the window that the settings and the session save: the ordinary one, also while the
  CAD layout is on.

Everything here is about tabs and sizes. What opens a view is in `Ideil/UI/RunCadLayout.lean`.
-/

namespace Ideil.UI

open Ideil.Core

/-- The preferences `p` with the panes of `q`: which are shown and their sizes. -/
def LayoutPrefs.withPanes (p q : LayoutPrefs) : LayoutPrefs :=
  { p with
    sidebar := q.sidebar, sidebarWidth := q.sidebarWidth, sidebarPt := q.sidebarPt
    infoview := q.infoview, infoWidth := q.infoWidth, infoPt := q.infoPt
    panelRows := q.panelRows, panelPt := q.panelPt, outlinePt := q.outlinePt
    splitWidth := q.splitWidth, splitPt := q.splitPt, splitProp := q.splitProp }

namespace State

/-- The left and the right editor group, whichever has the focus. The right one is `none` without a
split. -/
def sides (s : State) : EditorGroup × Option EditorGroup :=
  let mine : EditorGroup := { docs := s.docs, active := s.active, tabScrollPx? := s.tabScrollPx? }
  match s.other? with
  | none => (mine, none)
  | some g => if s.activeGroup == 0 then (mine, some g) else (g, some mine)

/-- `s` with the editor groups `left` and `right`, the right one focused if `onRight`. -/
def withSides (s : State) (left : EditorGroup) (right : Option EditorGroup) (onRight : Bool) :
    State :=
  let (mine, other?) := match right with
    | none => (left, none)
    | some r => if onRight then (r, some left) else (left, some r)
  { s with docs := mine.docs, active := mine.active, tabScrollPx? := mine.tabScrollPx?, other?,
           activeGroup := if right.isSome && onRight then 1 else 0 }

/-- The identity of the active tab of `g`. -/
private def activeUid (g : EditorGroup) : Nat := (g.docs[g.active]?.map (·.uid)).getD 0

/-- True while the window talks to a user of the CAD layout who sees no Lean text: its messages and
its status bar are in plain words. The words of the program are in the ordinary window, and in the
layout while *Lean Text* is on. -/
def plainWords (s : State) : Bool := s.cadLayout.on && !s.cadLayout.leanText

/-- The message `t` of the engine as the window shows it: in the CAD layout in words that speak of
the part (`plainWords`). It never says that something is right. -/
def engineMessage (s : State) (t : String) : String :=
  if !s.plainWords then t else
  if t.startsWith "worker restarted (previous elaboration" then
    "The part is computed again from the start: the work for the text before did not end"
  else if t.startsWith "worker restarted at " then
    "The part is computed again from the start: that needed too much memory"
  else if t.startsWith "worker restarted" then "The part is computed again from the start"
  else if t.startsWith "Engine worker stopped and was restarted" then
    "The program that computes the part stopped and starts again: what is shown is from before, \
      until the part is computed again"
  else t

/-- `docs` as a group with the tab `uid` active, else the first. -/
private def groupOn (docs : Array EditorDoc) (uid : Nat) (scroll? : Option (Nat × Nat)) :
    EditorGroup :=
  let active := (docs.findIdx? (·.uid == uid)).getD 0
  { docs, active, tabScrollPx? := scroll?.filter (·.2 == active) }

/-- The text that the view `d` shows, among `docs`. -/
private def textOf? (docs : Array EditorDoc) (d : EditorDoc) : Option EditorDoc :=
  d.kind.cadSrc?.bind fun src => docs.find? fun x => x.kind == .text && x.doc.path == src

/-- The columns of the CAD layout in order: every tab but the CAD views at the left, the CAD views
at the right, and the active tabs of the two about the same document when both are open. Of the
views that were not in the ordinary window, only the one of the text shown stays; while the text
shown is not Lean, the last one does. `none` when the columns are in order already, or the layout
is off. -/
def cadColumns? (s : State) : Option State := Id.run do
  if !s.cadLayout.on then return none
  let s := s.withUids
  let (l, r?) := s.sides
  let r := r?.getD { docs := #[] }
  let kept := s.cadLayout.kept?.getD {}
  let texts := l.docs.filter (!·.kind.isCad) ++ r.docs.filter (!·.kind.isCad)
  let texts := if texts.isEmpty then #[({} : EditorDoc)] else texts
  let views := r.docs.filter (·.kind.isCad) ++ l.docs.filter (·.kind.isCad)
  let cur := s.cur
  -- the focused column leads
  let text := if !cur.kind.isCad then cur.uid else
    ((textOf? texts cur).map (·.uid)).getD (activeUid l)
  let left := groupOn texts text l.tabScrollPx?
  let shown := left.docs.getD left.active default
  let views := views.filter fun v =>
    kept.left.contains v.uid || kept.right.contains v.uid ||
    ((textOf? texts v).isSome && (v.kind.cadSrc? == some shown.doc.path ||
      ((shown.kind != .text || shown.lang != .lean) && v.uid == activeUid r)))
  let onView := cur.kind.isCad && views.any (·.uid == cur.uid)
  let view := if onView then cur.uid else
    ((views.find? fun v => v.kind.cadSrc? == some shown.doc.path && shown.kind == .text).map
      (·.uid)).getD (activeUid r)
  let right := if views.isEmpty then none else some (groupOn views view r.tabScrollPx?)
  let same (a b : EditorGroup) : Bool :=
    a.active == b.active && a.docs.map (·.uid) == b.docs.map (·.uid)
  let sameRight := match right, r? with
    | none, none => true
    | some a, some b => same a b
    | _, _ => false
  if same left l && sameRight && (right.isNone || onView == (s.activeGroup == 1)) then return none
  return some (s.withSides left right onView)

/-- `s` with the CAD layout on. The ordinary window is kept, and the side bar, the panel and the
infoview are hidden. `s` itself when the layout is on already. -/
def enterCadLayout (s : State) : State :=
  if s.cadLayout.on then s else
  let s := s.withUids
  let (l, r?) := s.sides
  let uids (g : EditorGroup) : Array Nat := g.docs.map (·.uid)
  let kept : CadLayout.Kept :=
    { prefs := s.prefs, paneCell := s.paneCell, panelAutoPt := s.panelAutoPt,
      panelShown := s.build.visible, infoAuto := s.infoAuto, focus := s.focus,
      left := uids l, right := (r?.map uids).getD #[], leftActive := activeUid l,
      rightActive := (r?.map activeUid).getD 0, activeGroup := s.activeGroup
      rows := (s.allDocs.filter (·.fold.rowsOn)).map (·.uid) }
  let s := { s with
    cadLayout := { s.cadLayout with
      kept? := some kept, leanText := false, want := false, tree := {} }
    prefs := { s.prefs with sidebar := false, infoview := false, splitWidth := 0, splitPt := 0,
                            splitProp := none }
    build := { s.build with visible := false }
    infoAuto := false, focus := .editor, drag := none, sash? := none, hover? := none
    completion? := none, completionPending? := none, ring := none }
  let s := s.cadColumns?.getD s
  let text := activeUid s.sides.1
  { s with cadLayout := { s.cadLayout with kept? := some { kept with text } } }

/-- `s` with the tabs that were rows in the ordinary window `k` as they are, and the others as plain
text. A caret that did not move since the layout showed the rows goes back to where it was. -/
def keepRows (s : State) (k : CadLayout.Kept) : State :=
  let put (d : EditorDoc) : EditorDoc :=
    if !d.fold.rowsOn || k.rows.contains d.uid then d else
    let d := match k.carets.find? (·.1 == d.uid) with
      | some (_, was, onRow) =>
        if d.buf.cur == onRow then { d with buf := d.buf.setCursor was } else d
      | none => d
    { d with fold := { d.fold with rowsOn := false, parked? := none }.remap }
  { s with docs := s.docs.map put
           other? := s.other?.map fun g => { g with docs := g.docs.map put } }

/-- `s` with the CAD layout off: the ordinary window as `CadLayout.Kept` has it (see the module
docstring). `s` itself when the layout is off. -/
def leaveCadLayout (s : State) : State := Id.run do
  let some k := s.cadLayout.kept? | return s
  let s := s.withUids
  let (l, r?) := s.sides
  let text := activeUid l
  let all := l.docs ++ (r?.map (·.docs)).getD #[]
  let was (d : EditorDoc) : Bool := k.left.contains d.uid || k.right.contains d.uid
  let pick (uids : Array Nat) : Array EditorDoc :=
    uids.filterMap fun u => all.find? (·.uid == u)
  let left := pick k.left ++ all.filter fun d => !was d && !d.kind.isCad
  let right := pick k.right
  let there (u : Nat) : Bool := all.any (·.uid == u)
  -- nothing else was opened and shown meanwhile: the active tabs and the focus as they were
  let asWas := text == k.text && there k.leftActive && (k.right.isEmpty || there k.rightActive)
  let onRight := if asWas then k.activeGroup == 1 else right.any (·.uid == text)
  let leftOn := if !asWas && left.any (·.uid == text) then text else k.leftActive
  let rightOn := if !asWas && right.any (·.uid == text) then text else k.rightActive
  let s := { s with
    cadLayout := { s.cadLayout with kept? := none, leanText := false }
    prefs := s.prefs.withPanes k.prefs, paneCell := k.paneCell, panelAutoPt := k.panelAutoPt
    build := { s.build with visible := k.panelShown }, infoAuto := k.infoAuto
    focus := if asWas then k.focus else .editor
    drag := none, sash? := none, hover? := none, completion? := none, completionPending? := none
    ring := none }
  if left.isEmpty then return s.withSides (groupOn right rightOn none) none false
  let r := if right.isEmpty then none else some (groupOn right rightOn none)
  return s.withSides (groupOn left leftOn none) r onRight

/-- The ordinary window of `s`: what the settings and the session save. -/
def ordinary (s : State) : State := if s.cadLayout.on then s.leaveCadLayout else s

end State

end Ideil.UI
