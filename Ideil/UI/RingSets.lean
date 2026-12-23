/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.Invisible
import Ideil.UI.Ring
import Ideil.UI.CadPane
import Ideil.UI.CadSketch

/-!
# What the rings hold

The commands of the rings (`Ideil.UI.Ring`): the defaults of the three rings of the user, the lines
of the settings file that replace them, and the ring of the right button, which depends on what is
under the pointer.

A line of the settings file is a list of up to eight names with commas between, clockwise from
north, such as `ring1 = cadTop,cadRight,cadIso`. A name is the one that the `commands` file uses
(`Command.key`): `cadDrawLine`, `cadConstrainParallel`. A place without a name, and one with a name
of no command, is empty; the unknown names are reported (`parse`). A place is empty as well while
its command is not in the palette (`Command.hidden`).

In the default rings, a view lies on the side of the ring that it looks from: top is up, bottom is
down, left and right are on their sides.
-/

namespace Ideil.UI.RingSets

open Ideil.UI.Ring

/-! ## Commands by name -/

/-- The command that the settings file calls `name`. A command that only a panel or a prompt runs is
not one. -/
def command? (name : String) : Option Command := (Command.ofKey? name).filter fun c => !c.hidden

/-- The icon and the short name of a constraint. -/
def constraintFace : Cad.ConstraintKind → String × String
  | .fix => ("lock", "Fix")
  | .coincident => ("constrain-coincident", "Coincident")
  | .distance => ("sketch-dimension", "Distance")
  | .distanceTo => ("sketch-dimension", "Distance to Line")
  | .radius => ("constrain-radius", "Radius")
  | .angle => ("constrain-angle", "Angle")
  | .parallel => ("constrain-parallel", "Parallel")
  | .perpendicular => ("constrain-perpendicular", "Perpendicular")
  | .horizontal => ("constrain-horizontal", "Horizontal")
  | .vertical => ("constrain-vertical", "Vertical")
  | .equalLength => ("constrain-equal", "Equal Length")
  | .equalRadius => ("constrain-equal", "Equal Radius")
  | .onLine => ("constrain-on-line", "On Line")
  | .onCircle => ("constrain-on-circle", "On Circle")
  | .tangent => ("constrain-tangent", "Tangent")
  | .touches => ("constrain-touches", "Touches")

/-- The icon and the short name of `c`. A command without its own has a plain icon and its title
without the category before the colon. -/
def face (c : Command) : String × String :=
  match c with
  | .cadTop => ("view-top", "Top View")
  | .cadBottom => ("view-bottom", "Bottom View")
  | .cadFront => ("view-front", "Front View")
  | .cadBack => ("view-back", "Back View")
  | .cadLeft => ("view-left", "Left View")
  | .cadRight => ("view-right", "Right View")
  | .cadIso => ("view-iso", "Isometric View")
  | .cadFit => ("screen-full", "Fit View")
  | .cadFitSelection => ("target", "Fit Selection")
  | .cadRevealSource => ("go-to-file", "Reveal Source")
  | .cadRevealInView => ("eye", "Reveal in View")
  | .cadSelectNext => ("part-next", "Select Next Part")
  | .cadClearSelection => ("clear-all", "Clear Selection")
  | .cadRefresh => ("refresh", "Refresh View")
  | .cadViewSide => ("split-horizontal", "Open CAD View")
  | .palette => ("search", "All Commands")
  | .cadSketchMode => ("edit", "Sketch Mode")
  | .cadSketchTool .select => ("inspect", "Select")
  | .cadSketchTool (.draw .point) => ("sketch-point", "Point")
  | .cadSketchTool (.draw .line) => ("sketch-line", "Line")
  | .cadSketchTool (.draw .segment) => ("sketch-line", "Segment")
  | .cadSketchTool (.draw .circle) => ("sketch-circle", "Circle")
  | .cadSketchTool (.draw .arc) => ("sketch-arc", "Arc")
  | .cadSketchDimension => ("sketch-dimension", "Dimension")
  | .cadSketchDelete => ("trash", "Delete")
  | .cadConstrain k => constraintFace k
  | .undo => ("discard", "Undo")
  | .redo => ("redo", "Redo")
  | c => ("circle-large", ((c.title.splitOn ": ").getLastD c.title))

/-- The place of a ring with the command `c`. -/
def slotOf (c : Command) : Slot := let (icon, name) := face c; { command := c, icon, name }

/-- A ring of the first eight of `cs`, without those that the palette hides. -/
def ringOf (cs : Array (Option Command)) : Vector (Option Slot) 8 :=
  Vector.ofFn fun i => ((cs[i.val]?.join).filter fun c => !c.hidden).map slotOf

/-! ## The rings of the user -/

/-- The default ring `i`, clockwise from north. -/
def default (i : Fin 3) : Array Command :=
  match i with
  | 0 => #[.cadTop, .cadRight, .cadIso, .cadBack, .cadBottom, .cadFront, .cadFit, .cadLeft]
  | 1 => #[.cadFitSelection, .cadRevealSource, .cadSelectNext, .cadRevealInView,
           .cadClearSelection, .cadRefresh, .cadViewSide, .palette]
  | 2 => #[.cadSketchMode, .cadSketchTool (.draw .segment), .cadSketchTool (.draw .circle),
           .cadSketchTool (.draw .arc), .cadSketchTool (.draw .point), .cadSketchDimension,
           .cadSketchDelete, .cadSketchTool .select]

/-- The name of ring `i`, which its hub shows. -/
def title (i : Fin 3) : String := match i with | 0 => "Views" | 1 => "Selection" | 2 => "Sketch"

/-- The commands that a line of the settings file names, and its names that are of no command. Names
after the eighth are ignored. -/
def parse (line : String) : Array (Option Command) × Array String :=
  let names := ((line.splitOn ",").take 8).toArray.map fun n => n.trimAscii.toString
  (names.map command?, names.filter fun n => !n.isEmpty && (command? n).isNone)

/-- Ring `i` with the lines `rings` of the settings file, and the names in its line that are of no
command. -/
def user (rings : Array (Option String)) (i : Fin 3) : Vector (Option Slot) 8 × Array String :=
  match rings[i.val]?.join with
  | some line => let (cs, bad) := parse line; (ringOf cs, bad)
  | none => (ringOf ((default i).map some), #[])

/-- What the status says of names of no command in the line of ring `i`. A name comes from a file,
so only a short part of each is shown. -/
def badNames (i : Fin 3) (bad : Array String) : String :=
  let names := bad.toList.map fun n =>
    let n := if n.length > 40 then (n.take 40).toString ++ "…" else n
    s!"\"{Ideil.Core.Invisible.visibleName n}\""
  s!"ring{i.val + 1} in the settings has no command {", ".intercalate names}: " ++
    (if bad.size == 1 then "its place is empty" else "their places are empty")

/-! ## The ring of the right button -/

/-- What the right button was pressed on. -/
inductive Under where
  /-- A face of the solid. -/
  | face
  /-- An edge. -/
  | edge
  /-- Nothing. -/
  | nothing
  /-- A sketch, with the kinds of the entities that are selected. -/
  | sketch (kinds : List Cad.EntityKind)
  deriving Repr, Inhabited

/-- True for a line or a segment. -/
private def straight (k : Cad.EntityKind) : Bool := k == .line || k == .segment
/-- True for a circle or an arc. -/
private def round (k : Cad.EntityKind) : Bool := k == .circle || k == .arc

/-- The constraints that fit the selected entities, by their kinds; empty when none does. -/
def fitting (kinds : List Cad.EntityKind) : Array Cad.ConstraintKind :=
  let points := kinds.countP (· == .point)
  let lines := kinds.countP straight
  let segments := kinds.countP (· == .segment)
  let rounds := kinds.countP round
  match points, lines, rounds with
  | 1, 0, 0 => #[.fix]
  | 2, 0, 0 => #[.coincident, .distance, .horizontal, .vertical]
  | 1, 1, 0 => #[.onLine, .distanceTo]
  | 1, 0, 1 => #[.onCircle]
  | 0, 1, 0 => #[.horizontal, .vertical]
  | 0, 2, 0 => #[.parallel, .perpendicular, .angle] ++
    (if segments == 2 then #[.equalLength] else #[])
  | 0, 1, 1 => #[.tangent]
  | 0, 0, 1 => #[.radius]
  | 0, 0, 2 => #[.equalRadius, .touches]
  | _, _, _ => #[]

/-- The ring of the right button for what is under the pointer, with its name. In a sketch the
constraints that fit come first, then what works on every selection; without one that fits, the
tools. -/
def context (u : Under) : String × Vector (Option Slot) 8 :=
  match u with
  | .face | .edge =>
    (if u matches .face then "Face" else "Edge",
      ringOf (#[.cadRevealSource, .cadFitSelection, .cadSelectNext, .cadClearSelection,
        .cadRefresh, .cadIso, .cadFit, .palette].map some))
  | .nothing =>
    ("View", ringOf (#[.cadTop, .cadRight, .cadIso, .palette, .cadRefresh, .cadFront, .cadFit,
      .cadSketchMode].map some))
  | .sketch kinds =>
    let fit := (fitting kinds).map Command.cadConstrain
    if fit.isEmpty then ("Sketch", ringOf ((default 2).map some)) else
    -- the last three places: what works on every selection
    ("Constrain", ringOf ((((fit.extract 0 5).map some) ++ Array.replicate (5 - fit.size) none) ++
      #[some .cadSketchDimension, some .cadSketchDelete, some (.cadSketchTool .select)]))

end Ideil.UI.RingSets
