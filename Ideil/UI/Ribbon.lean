/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RingSets
import Ideil.UI.RunSketch
import Ideil.UI.State.CadLayout

/-!
# The ribbon of the CAD layout, as data

One row of commands, in groups. An entry is a `Command`: its icon and its name are those of the
rings (`RingSets.face`), and its key and its title are those of the palette and the menus. Thus
the ribbon, the rings, the palette, the keys and the menus name the same thing the same way.

* `Group.commands` is the table. A command that comes to the app gets its place by one entry there.
  A group without a command that the palette lists is not drawn.
* `needs?` says what a command needs that is not there now. The ribbon draws such an entry dim, its
  tooltip says the words, and a press says them too.
* `buttons` is the row for a state: the entries with what they need and which of them are on.

The drawing is `Ideil.UI.PxRibbon`.
-/

namespace Ideil.UI.Ribbon

open Ideil.Core

/-- A group of the ribbon. -/
inductive Group where
  /-- The sketch. -/
  | sketch
  /-- New solids. -/
  | solids
  /-- What changes a solid. -/
  | features
  /-- What makes one body of two, and copies. -/
  | bodies
  /-- The camera and the panes. -/
  | view
  /-- The part as a file, and undo. -/
  | file
  deriving Repr, BEq, Inhabited

namespace Group

/-- The groups in their order. -/
def all : Array Group := #[.sketch, .solids, .features, .bodies, .view, .file]

/-- The name of the group: the overflow menu separates by it, and a test names it. -/
def name : Group → String
  | .sketch => "Sketch"
  | .solids => "Solids"
  | .features => "Features"
  | .bodies => "Bodies"
  | .view => "View"
  | .file => "File"

/-- The operations of the group `g` of the table, as commands. -/
def operations (g : Core.Cad.OpGroup) : Array Command :=
  (Core.Cad.Ops.table.filter (·.group == g)).map fun o => .cadOperation o.id

/-- The commands of the group, in their order. The tools of a sketch are not among them: they stand
over the sketch (`Ideil.UI.SketchBar`), with the constraints that fit what is selected. -/
def commands : Group → Array Command
  | .sketch => operations .sketch ++ #[.cadSketchMode]
  | .solids => operations .solids
  | .features =>
    #["hole", "round", "chamfer", "shell", "draft", "split", "setback"].map .cadOperation ++
      operations .surface ++ #[.cadLoftKind]
  | .bodies => operations .combine ++ operations .copies
  | .view => #[.cadFit, .cadIso, .cadFront, .cadTop, .cadRight, .toggleInfoview, .cadLeanText]
  | .file => #[.cadNewPart, .cadExportStep, .cadExportPrint, .undo, .redo]

end Group

/-- The name under the icon of `c` in the band: that of the rings, or a shorter one where that is so
wide that an ordinary window would lose other entries for it. The overflow menu and the tooltip have
the whole name. -/
def label (c : Command) : String :=
  if c == .cadExportPrint then "3D Print"
  else if c == .cadOperation "setback" then "Set Back"
  else (RingSets.face c).2

/-- When the entry of `c` goes into the overflow menu, in a band without room for all: the higher
the number, the earlier. The features whose shapes are approximate go first, then the views, most of
which the picture has in its corner, the ring, which a sketch gives too, and the gear. The group of the file,
with the exports and undo, goes last. -/
def rank (c : Command) : Nat :=
  if (Group.commands .file).contains c then 0
  else if (Group.commands .view).contains c || c == .cadSketchMode ||
      c == .cadOperation "ring" || c == .cadOperation "gear" then 2
  else if c == .cadLoftKind || (Group.operations .surface).contains c then 3 else 1

/-- What the overflow menu always has: the views and the tools of the picture that have no place in
the band. -/
def moreCommands : Array Command :=
  #[.cadBack, .cadLeft, .cadBottom, .cadFitSelection, .cadRefresh]

/-- The picture of the CAD layout: the CAD view in one of the two columns. -/
def picture? (s : State) : Option Cad.Pane :=
  if s.cur.kind.isCad then some s.cur.cad else
  (s.otherCur?.filter (·.kind.isCad)).map (·.cad)

/-- The text of the CAD layout: the text tab in one of the two columns. -/
def text? (s : State) : Option EditorDoc :=
  if s.cur.kind == .text then some s.cur else s.otherCur?.filter (·.kind == .text)

/-- What the command `c` needs that the CAD layout does not have now. -/
def needs? (s : State) (c : Command) : Option String :=
  let lead := (RingSets.face c).2
  let noPart := "a Lean file with a part (New Part makes one)"
  let picture (test : Cad.Pane → Option String) : Option String :=
    match picture? s with
    | none => some s!"{lead} needs {noPart}"
    | some p =>
      if p.restricted.isSome then some s!"{lead}: {RunCad.restrictedText}" else
      (test p).map fun w => s!"{lead} needs {w}"
  match c with
  | .cadFit | .cadIso | .cadFront | .cadTop | .cadRight | .cadBack | .cadLeft | .cadBottom
  | .cadRefresh => picture fun _ => none
  | .cadFitSelection => picture fun p =>
    if p.sel.shown.isEmpty then some "a selected part in the picture" else none
  | .cadSketchMode => picture fun p =>
    if p.solids.any (·.sketch) || p.parts.list?.any (·.features.any (·.kind == .sketch)) then none
    else some "a sketch in the part (Sketch makes one)"
  | .cadLoftKind => picture fun p =>
    if p.loft.any (!·.choices.isEmpty) then none else some "a loft in the picture"
  | .cadExportStep | .cadExportPrint => picture fun p =>
    if p.pick.isNone then some "a solid in the picture: a definition, shown with #cad"
    else if p.picksSketch then some "a solid: the picture shows a sketch" else none
  | .cadOperation id => picture fun p =>
    let several := (Core.Cad.Ops.find? id).any (·.shape matches .joins _)
    if several && (p.parts.list?.map fun f => (f.features.filter (·.shows)).size).getD 2 < 2 then
      some "two solids in the part" else
    if (Core.Cad.Ops.find? id).any (·.shape matches .changes) &&
        p.parts.list?.any (!·.features.any (·.shows)) then some "a solid in the part" else none
  | .cadFeatureEdit | .cadFeatureRename | .cadFeatureSuppress | .cadFeatureDelete
  | .cadFeatureReconnect | .cadInsertAfter | .cadFeatureUp | .cadFeatureDown => picture fun p =>
    if p.parts.list?.any (·.features.isEmpty) then some "a feature in the part" else none
  | .cadFormDrop => if s.form?.isSome then none else some "an open form"
  | .undo => match text? s with
    | none => some s!"{lead} needs {noPart}"
    | some d => if d.undo.past.isEmpty then some "Nothing to undo" else none
  | .redo => match text? s with
    | none => some s!"{lead} needs {noPart}"
    | some d => if d.undo.future.isEmpty then some "Nothing to redo" else none
  | _ => none

/-- True if what the command `c` switches is on. -/
def isOn (s : State) (c : Command) : Bool :=
  match c with
  | .toggleInfoview => s.showGoals
  | .cadLeanText => s.cadLayout.leanText
  | .cadSketchMode => (picture? s).any (·.picksSketch)
  | _ => false

/-- An entry of the ribbon as it is drawn. -/
structure Button where
  /-- The command that a press runs. -/
  command : Command
  /-- True if what it switches is on. -/
  on : Bool := false
  /-- What it needs that is not there now. -/
  needs? : Option String := none
  /-- True if it starts a group: a line comes before it. -/
  first : Bool := false
  deriving Repr, BEq, Inhabited

/-- The entries of the ribbon for `s`, in their order. -/
def buttons (s : State) : Array Button := Id.run do
  let mut out : Array Button := #[]
  for g in Group.all do
    let cs := g.commands.filter (!·.hidden)
    for h : i in [0:cs.size] do
      let c := cs[i]
      out := out.push { command := c, on := isOn s c, needs? := needs? s c, first := i == 0 }
  return out

/-- The entries of `moreCommands`, which the overflow menu has after those that do not fit. -/
def moreButtons (s : State) : Array Button :=
  moreCommands.mapIdx fun i c => { command := c, needs? := needs? s c, first := i == 0 }

/-- The rows of the overflow menu for the entries `bs`. -/
def menuItems (bs : Array Button) : Array MenuItem :=
  bs.mapIdx fun i b =>
    { ContextMenu.cmdItem true b.command (RingSets.face b.command).2 with
      dim := b.needs?.isSome, checked := b.on, groupStart := i > 0 && b.first }

/-- The tooltip of the entry `b`: the title of its command, its key, and what it needs. -/
def tip (b : Button) : String :=
  let key := (ContextMenu.cmdItem true b.command).keys
  b.command.title ++ (if key.isEmpty then "" else s!" ({key})") ++
    ((b.needs?.map ("\n" ++ ·)).getD "")

end Ideil.UI.Ribbon
