/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadPart
import Ideil.UI.Layout.Cells

/-!
# The CAD layout: what the state keeps

The CAD layout is an arrangement of the same window: the ribbon under the title bar, the text of the
part at the left, its 3D picture beside it, and the infoview at the right when its button is on. The
other panes are hidden when the layout is switched on.

`CadLayout` is the part of the state for it. `CadLayout.Kept` holds the ordinary window as it was,
so that switching off gives it back. The functions are in `Ideil/UI/State/CadLayout.lean`, and the
commands in `Ideil/UI/RunCadLayout.lean`.
-/

namespace Ideil.UI

/-- The ordinary window as it was when the CAD layout was switched on. Tabs are named by their
identity (`EditorDoc.uid`). -/
structure CadLayout.Kept where
  /-- The preferences. Only the fields of the panes are given back. -/
  prefs : LayoutPrefs := {}
  /-- The cell size of the window that the cells of `prefs` belong to (`State.paneCell`). -/
  paneCell : Nat × Nat := (0, 0)
  /-- The automatic height of the panel (`State.panelAutoPt`). -/
  panelAutoPt : Nat := 0
  /-- True if the panel was shown. -/
  panelShown : Bool := false
  /-- True if the infoview had opened by itself (`State.infoAuto`). -/
  infoAuto : Bool := false
  /-- The pane with the focus. -/
  focus : Focus := .editor
  /-- The tabs of the left group, or of the only one, in their order. -/
  left : Array Nat := #[]
  /-- The tabs of the right group; empty without a split. -/
  right : Array Nat := #[]
  /-- The active tab of the left group. -/
  leftActive : Nat := 0
  /-- The active tab of the right group. -/
  rightActive : Nat := 0
  /-- The focused group: 0 is left, 1 is right. -/
  activeGroup : Nat := 0
  /-- The tab that the CAD layout showed as the text when it was switched on. -/
  text : Nat := 0
  /-- The tabs that were shown as rows. -/
  rows : Array Nat := #[]
  /-- For each tab that the layout showed as rows: its caret before, and the caret on its row. -/
  carets : Array (Nat × Core.Pos × Core.Pos) := #[]
  deriving Repr, BEq, Inhabited

/-- What the rows of the text and the picture have of each other (`State.treeFollow`). It is
compared with what they have now, to find which of the two the user changed. -/
structure CadLayout.Tree where
  /-- What the facts of the rows were made from: the tab, its edit generation in the view, the
  version and the count of answers of the view (`Cad.Parts.stamp`), and the results of the
  commands. -/
  facts? : Option (Nat × Nat × Nat × Nat × UInt64) := none
  /-- The tab and the name of the row that was selected. -/
  row : Nat × String := (0, "")
  /-- The parts that were selected in the picture. -/
  parts : Array Cad.Part := #[]
  /-- The scene that `parts` count in (`Cad.Selection.scene`). -/
  scene : Nat := 0
  /-- True if the parts were selected by their row, not in the picture. -/
  byRow : Bool := false
  /-- True if the text had the focus. -/
  onText : Bool := false
  /-- Why the last command on a feature was refused: the document, its version in the view, the
  whole name of the feature and the sentence. Its row shows it until the text changes. -/
  said? : Option (System.FilePath × Nat × String × String) := none
  deriving Repr, BEq, Inhabited

/-- The CAD layout of a window. -/
structure CadLayout where
  /-- The ordinary window, kept while the CAD layout is on; `none` while it is off. -/
  kept? : Option CadLayout.Kept := none
  /-- The width of the text column in points. -/
  treePt : Nat := 427
  /-- True while the text has more room (the command `cadLeanText`). -/
  leanText : Bool := false
  /-- The width of the text column in points while `leanText` is on; 0 gives it half of the room. -/
  textPt : Nat := 0
  /-- The session of the folder asks for the CAD layout: it goes on as soon as the tabs of the
  session are open in a window with pixel chrome. -/
  want : Bool := false
  /-- The rows and the picture as they were after the last event. -/
  tree : CadLayout.Tree := {}
  deriving Repr, BEq, Inhabited

namespace CadLayout

/-- The width of the text column that a double click on its border gives, in points. -/
def defaultTreePt : Nat := 427

/-- True if the CAD layout is on. -/
def on (c : CadLayout) : Bool := c.kept?.isSome

/-- The width of the text column in force, in points; 0 is half of the room. -/
def widthPt (c : CadLayout) : Nat := if c.leanText then c.textPt else c.treePt

/-- `c` with the width `pt` of the text column in force; 0 gives the default. -/
def setWidth (c : CadLayout) (pt : Nat) : CadLayout :=
  if c.leanText then { c with textPt := pt }
  else { c with treePt := if pt == 0 then defaultTreePt else pt }

end CadLayout

end Ideil.UI
