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

/-- The icon of a kind of loft. -/
def loftIcon : Cad.LoftKind → String
  | .smooth => "loft-smooth"
  | .straight => "loft-straight"
  | .leastTwist => "loft-least-twist"
  | .byDirection => "loft-by-direction"
  | .byHand => "loft-by-hand"
  | .inOrder => "loft-in-order"
  | .starting => "loft-numbered"
  | .lowerFree => "loft-lower-free"
  | .lowerSquare => "loft-lower-square"
  | .upperFree => "loft-upper-free"
  | .upperSquare => "loft-upper-square"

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
  | .cadTurnLeft => ("chevron-left", "Turn Left")
  | .cadTurnRight => ("chevron-right", "Turn Right")
  | .cadZoomIn => ("zoom-in", "Zoom In")
  | .cadZoomOut => ("zoom-out", "Zoom Out")
  | .cadRevealSource => ("go-to-file", "Reveal Source")
  | .cadRevealInView => ("eye", "Reveal in View")
  | .cadSelectNext => ("part-next", "Select Next Part")
  | .cadClearSelection => ("clear-all", "Clear Selection")
  | .cadHideBody => ("eye-closed", "Hide Body")
  | .cadOnlyBody => ("target", "Only This Body")
  | .cadAllBodies => ("eye", "All Bodies")
  | .cadBodies => ("list-unordered", "Bodies")
  | .cadBodyColor => ("symbol-color", "Body Color")
  | .cadRefresh => ("refresh", "Refresh View")
  | .cadStop => ("debug-stop", "Stop Drawing")
  | .cadViewSide => ("split-horizontal", "Open CAD View")
  | .palette => ("search", "All Commands")
  | .cadSketchMode => ("edit", "Sketch Mode")
  | .cadSketchTool .select => ("inspect", "Select")
  | .cadSketchTool (.draw .point) => ("sketch-point", "Point")
  | .cadSketchTool (.draw .line) => ("sketch-line", "Line")
  | .cadSketchTool (.draw .segment) => ("sketch-line", "Segment")
  | .cadSketchTool .run => ("sketch-run", "Run of Segments")
  | .cadSketchTool (.draw .circle) => ("sketch-circle", "Circle")
  | .cadSketchTool (.draw .arc) => ("sketch-arc", "Arc")
  | .cadSketchTool .arc3 => ("sketch-arc-points", "Arc through 3 Points")
  | .cadSketchTool .rectangle => ("sketch-rectangle", "Rectangle")
  | .cadSketchTool .centreRectangle => ("sketch-rectangle-centre", "Centre Rectangle")
  | .cadSketchTool .take => ("sketch-take", "Take Edge")
  | .cadSketchDimension => ("sketch-dimension", "Dimension")
  | .cadSketchMark => ("sketch-construction", "Construction")
  | .cadSketchPlane => ("sketch-plane", "Plane")
  | .cadSketchFinish => ("check", "Finish Sketch")
  | .cadSketchDelete => ("trash", "Delete")
  | .cadConstrain k => constraintFace k
  | .cadLoft k => (loftIcon k, k.word)
  | .cadLoftKind => ("list-unordered", "All Kinds of Loft")
  | .undo => ("discard", "Undo")
  | .redo => ("redo", "Redo")
  | .toggleInfoview => ("pane-infoview", "Infoview")
  | .cadLayout => ("pane-cad-layout", "CAD Layout")
  | .cadLeanText => ("pane-lean-text", "Lean Text")
  | .cadNewPart => ("part-new", "New Part")
  | .cadExportStep => ("part-export", "Export STEP")
  | .cadExportPrint => ("part-print", "Export for Printing")
  | .cadRibbonMore => ("ellipsis", "More")
  | .cadOperation id => match Core.Cad.Ops.find? id with
    | some o => (o.icon, o.title)
    | none => ("circle-large", id)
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
  | 2 => #[.cadSketchMode, .cadSketchTool .run, .cadSketchTool (.draw .circle),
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
  /-- A sketch, with the constraints that fit what is selected (`Cad.SketchData.fitting`). -/
  | sketch (fits : Array Cad.ConstraintKind)
  /-- A loft, with the kinds that it can have. -/
  | loft (data : Cad.LoftData)
  deriving Repr, Inhabited

/-- The place of a ring with the kind `k` of the loft `d`. -/
def loftSlot (d : Cad.LoftData) (k : Cad.LoftKind) : Slot :=
  let c? := d.choice? k
  { slotOf (.cadLoft k) with now := c?.any (·.now), why? := c?.bind (·.why?) }

/-- The ring of a loft: its ends above and below, each with the choice that it does not have, how
the outlines are matched on the right, and the other skin on the left. -/
def loftRing (d : Cad.LoftData) : Vector (Option Slot) 8 :=
  let places := #[loftSlot d (d.other .upperFree .upperSquare), loftSlot d .leastTwist,
    loftSlot d .byDirection, loftSlot d .byHand, loftSlot d (d.other .lowerFree .lowerSquare),
    slotOf .cadRevealSource, loftSlot d (d.other .smooth .straight), slotOf .cadLoftKind]
  Vector.ofFn fun i => places[i.val]?

/-- The ring of the right button for what is under the pointer, with its name. In a sketch the
constraints that fit come first, then what works on every selection; without one that fits, the
tools. No selection fits more than five (a test fixes this). -/
def context (u : Under) : String × Vector (Option Slot) 8 :=
  match u with
  | .face | .edge =>
    (if u matches .face then "Face" else "Edge",
      ringOf (#[.cadRevealSource, .cadFitSelection, .cadSelectNext, .cadClearSelection,
        .cadRefresh, .cadIso, .cadFit, .palette].map some))
  | .loft d => ("Loft", loftRing d)
  | .nothing =>
    ("View", ringOf (#[.cadTop, .cadRight, .cadIso, .palette, .cadRefresh, .cadFront, .cadFit,
      .cadSketchMode].map some))
  | .sketch fits =>
    let fit := fits.map Command.cadConstrain
    if fit.isEmpty then ("Sketch", ringOf ((default 2).map some)) else
    -- the last three places: what works on every selection
    ("Constrain", ringOf ((((fit.extract 0 5).map some) ++ Array.replicate (5 - fit.size) none) ++
      #[some .cadSketchDimension, some .cadSketchDelete, some (.cadSketchTool .select)]))

end Ideil.UI.RingSets
