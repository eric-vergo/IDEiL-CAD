/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.PathFill
import Ideil.Term.Screen

/-!
# The drawn icons of the rings

The commands of a CAD view that have no Codicon get an icon drawn here: the standard views, the
display modes, the tools of a sketch, the solids and features of a part, the panes of the CAD
layout. An icon is path data on a grid of 16 units: areas to fill,
with an opacity each, lines to stroke, and dashed lines.

The back end draws masks of filled paths (`Ideil.Core.PathFill`), so a line becomes its outline
(`strokePath`): each piece of it is a bar with round ends. All bars go round the same way, so where
two overlap the fill does not cancel.

`masks` gives the masks of an icon at a size in device pixels, and `ops` the draw ops for them.
Every mask has a key that names all it depends on, so the store keeps it between frames.
-/

namespace Ideil.UI.RingIcons

open Ideil.Core Ideil.Term

/-- An icon on a grid of 16 units. -/
structure Icon where
  /-- The areas: path data and opacity in percent. -/
  fills : Array (String × Nat) := #[]
  /-- The lines. -/
  lines : String := ""
  /-- The dashed lines. -/
  dashes : String := ""
  deriving Repr, Inhabited

/-- The outline of a cube seen from its corner. -/
private def cube : String := "M8 1.5L14 4.75V11.25L8 14.5L2 11.25V4.75Z"
/-- The three near edges of the cube. -/
private def inner : String := "M2 4.75L8 8L14 4.75M8 8V14.5"
/-- The three far edges of the cube. -/
private def farEdges : String := "M8 8L2 11.25M8 8L14 11.25M8 8V1.5"
private def topFace : String := "M8 1.5L14 4.75L8 8L2 4.75Z"
private def frontFace : String := "M2 4.75L8 8V14.5L2 11.25Z"
private def rightFace : String := "M8 8L14 4.75V11.25L8 14.5Z"
private def bottomFace : String := "M2 11.25L8 8L14 11.25L8 14.5Z"
private def backFace : String := "M8 1.5L14 4.75V11.25L8 8Z"
private def leftFace : String := "M2 4.75L8 1.5V8L2 11.25Z"

/-- A dot of radius 1.5 at the end of a line of a sketch. -/
private def dot (x y : String) : String :=
  s!"M{x} {y}m-1.5 0a1.5 1.5 0 1 0 3 0a1.5 1.5 0 1 0 -3 0Z"

/-- The drawn icons by name. -/
def table : Array (String × Icon) := #[
  -- the standard views: the face that is looked at is filled, a far one with its hidden edges
  ("view-top", { fills := #[(topFace, 85)], lines := cube ++ inner }),
  ("view-front", { fills := #[(frontFace, 85)], lines := cube ++ inner }),
  ("view-right", { fills := #[(rightFace, 85)], lines := cube ++ inner }),
  ("view-bottom", { fills := #[(bottomFace, 50)], lines := cube ++ inner,
                    dashes := "M8 8L2 11.25M8 8L14 11.25" }),
  ("view-back", { fills := #[(backFace, 50)], lines := cube ++ inner,
                  dashes := "M8 8L14 11.25M8 8V1.5" }),
  ("view-left", { fills := #[(leftFace, 50)], lines := cube ++ inner,
                  dashes := "M8 8L2 11.25M8 8V1.5" }),
  ("view-iso", { fills := #[(topFace, 30), (frontFace, 60), (rightFace, 90)],
                 lines := cube ++ inner }),
  -- how a solid is shown
  ("show-shaded", { fills := #[(topFace, 45), (frontFace, 75), (rightFace, 100)] }),
  ("show-edges", { fills := #[(topFace, 30), (frontFace, 50), (rightFace, 70)],
                   lines := cube ++ inner }),
  ("show-wire", { lines := cube ++ inner, dashes := farEdges }),
  ("show-hidden", { lines := cube ++ inner }),
  ("show-section", { fills := #[("M2 8L8 11.25L14 8L8 4.75Z", 75)], lines := cube }),
  ("show-perspective", { lines := "M5 3H11L14.5 13H1.5ZM8 3V13M3.25 8H12.75" }),
  ("show-axes", { lines :=
    "M4 12V2.5M4 12H13.5M4 12L1.5 14.5M2.5 4L4 2.5L5.5 4M12 10.5L13.5 12L12 13.5" }),
  -- the tools of a sketch
  ("sketch-line", { fills := #[(dot "3.5" "12.5" ++ dot "12.5" "3.5", 100)],
                    lines := "M3.5 12.5L12.5 3.5" }),
  ("sketch-run", {
    fills := #[(dot "2.5" "12.5" ++ dot "6" "4" ++ dot "10" "11" ++ dot "13.5" "3.5", 100)],
    lines := "M2.5 12.5L6 4L10 11L13.5 3.5" }),
  ("sketch-arc", { fills := #[(dot "2.5" "12.5" ++ dot "12.5" "2.5", 100)],
                   lines := "M2.5 12.5A10 10 0 0 1 12.5 2.5" }),
  ("sketch-circle", { fills := #[("M7 8a1 1 0 1 0 2 0a1 1 0 1 0 -2 0Z", 100)],
                      lines := "M2.5 8a5.5 5.5 0 1 0 11 0a5.5 5.5 0 1 0 -11 0Z" }),
  ("sketch-rectangle", { lines := "M2.5 4.5H13.5V11.5H2.5Z" }),
  ("sketch-rectangle-centre", {
    fills := #[(dot "8" "8", 100)], lines := "M2.5 3.5H13.5V12.5H2.5Z" }),
  ("sketch-dimension", { lines :=
    "M2 3.5V12.5M14 3.5V12.5M2.5 8H13.5M2.5 8L5 6.5M2.5 8L5 9.5M13.5 8L11 6.5M13.5 8L11 9.5" }),
  ("sketch-point", {
    fills := #[(dot "8" "8", 100)], lines := "M8 2V4.5M8 11.5V14M2 8H4.5M11.5 8H14" }),
  ("sketch-new", { lines :=
    "M4.5 2.5H14.5L11.5 13.5H1.5ZM5.5 10.5C6 7 8 5.5 10.5 5.5" }),
  ("sketch-plane", { fills := #[("M4.5 2.5H14.5L11.5 13.5H1.5Z", 35)], lines :=
    "M4.5 2.5H14.5L11.5 13.5H1.5ZM8 8V1.5M6.5 3L8 1.5L9.5 3" }),
  ("sketch-arc-points", {
    fills := #[(dot "2.5" "12.5" ++ dot "13.5" "12.5" ++ dot "8" "4", 100)],
    lines := "M2.5 12.5A6.2 6.2 0 1 1 13.5 12.5" }),
  ("sketch-construction", { dashes := "M2.5 13.5L13.5 2.5" }),
  ("sketch-take", { fills := #[(dot "4" "13" ++ dot "13" "13", 100)], lines :=
    "M4 13H13M4 13V6L7 3H13V10M8.5 5.5V9.5M6.8 8L8.5 9.7L10.2 8" }),
  -- what is under the pointer
  ("part-area", { lines := "M2.5 2.5H13.5V13.5H2.5ZM2.5 8L8 2.5M2.5 13.5L13.5 2.5M8 13.5L13.5 8" }),
  ("part-next", { fills := #[("M2 3H8V13H2Z", 60)], lines := "M2 3H14V13H2ZM8 3V13" }),
  -- the kinds of a loft: its side with the two outlines, or the outlines seen from above
  ("loft-smooth", { lines :=
    "M5 2.5H11M2.5 13.5H13.5M5 2.5C5 7 2.5 9 2.5 13.5M11 2.5C11 7 13.5 9 13.5 13.5" }),
  ("loft-straight", { lines := "M5 2.5H11L13.5 13.5H2.5Z" }),
  ("loft-least-twist", { fills := #[(dot "5.5" "5.5", 100)], lines :=
    "M2.5 2.5H13.5V13.5H2.5ZM5.5 5.5H10.5V10.5H5.5ZM2.5 2.5L5.5 5.5" }),
  ("loft-by-direction", { lines :=
    "M2.5 2.5H13.5V13.5H2.5ZM8 8L8 2.5M8 8L13.5 8M8 8L8 13.5M8 8L2.5 8" }),
  ("loft-by-hand", { fills := #[(dot "4" "3.5" ++ dot "12" "3.5" ++ dot "4" "12.5" ++
                                 dot "12" "12.5", 100)], lines := "M4 3.5L12 12.5M12 3.5L4 12.5" }),
  ("loft-in-order", { fills := #[(dot "4" "3.5" ++ dot "12" "3.5" ++ dot "4" "12.5" ++
                                  dot "12" "12.5", 100)], lines := "M4 3.5V12.5M12 3.5V12.5" }),
  ("loft-numbered", { fills := #[(dot "4.5" "4.5", 100)],
                      lines := "M4.5 4.5H13V13H4.5ZM2 8V2H8" }),
  ("loft-lower-free", { lines := "M2.5 13.5H13.5M3.5 13.5C4.5 10 6 7 6 2.5M12.5 13.5C11.5 10 10 7 \
                                  10 2.5" }),
  ("loft-lower-square", { lines := "M2.5 13.5H13.5M3.5 13.5V9C3.5 6 6 6 6 2.5M12.5 13.5V9C12.5 6 \
                                    10 6 10 2.5" }),
  ("loft-upper-free", { lines := "M2.5 2.5H13.5M3.5 2.5C4.5 6 6 9 6 13.5M12.5 2.5C11.5 6 10 9 10 \
                                  13.5" }),
  ("loft-upper-square", { lines := "M2.5 2.5H13.5M3.5 2.5V7C3.5 10 6 10 6 13.5M12.5 2.5V7C12.5 10 \
                                    10 10 10 13.5" }),
  -- the constraints of a sketch
  ("constrain-coincident", { fills := #[(dot "8" "8", 100)],
                             lines := "M3.5 8a4.5 4.5 0 1 0 9 0a4.5 4.5 0 1 0 -9 0Z" }),
  ("constrain-horizontal", { fills := #[(dot "2.5" "8" ++ dot "13.5" "8", 100)],
                             lines := "M2.5 8H13.5" }),
  ("constrain-vertical", { fills := #[(dot "8" "2.5" ++ dot "8" "13.5", 100)],
                           lines := "M8 2.5V13.5" }),
  ("constrain-parallel", { lines := "M3 12.5L8 3.5M8 12.5L13 3.5" }),
  ("constrain-perpendicular", { lines := "M2.5 13H13.5M8 13V3" }),
  ("constrain-tangent", { lines := "M2 13H14M4 8.5a4 4 0 1 0 8 0a4 4 0 1 0 -8 0Z" }),
  ("constrain-equal", { lines := "M3 6H13M3 10H13" }),
  ("constrain-radius", { fills := #[(dot "8" "8", 100)],
                         lines := "M2.5 8a5.5 5.5 0 1 0 11 0a5.5 5.5 0 1 0 -11 0ZM8 8L12 4.2" }),
  ("constrain-angle", { lines := "M13.5 13H2.5L11 3.5M9.5 13A7 7 0 0 0 7.2 7.8" }),
  ("constrain-on-line", { fills := #[(dot "8" "8", 100)], lines := "M2.5 13.5L13.5 2.5" }),
  ("constrain-on-circle", { fills := #[(dot "11.9" "4.1", 100)],
                            lines := "M2.5 8a5.5 5.5 0 1 0 11 0a5.5 5.5 0 1 0 -11 0Z" }),
  ("constrain-touches", { lines := "M1.5 8a3.25 3.25 0 1 0 6.5 0a3.25 3.25 0 1 0 -6.5 0Z" ++
                                   "M8 8a3.25 3.25 0 1 0 6.5 0a3.25 3.25 0 1 0 -6.5 0Z" }),
  -- solids
  ("solid-block", {
    fills := #[(topFace, 45)],
    lines := cube ++ inner }),
  ("solid-cylinder", {
    fills := #[("M3 4a5 2 0 1 0 10 0a5 2 0 1 0 -10 0Z", 45)],
    lines := "M3 4a5 2 0 1 0 10 0a5 2 0 1 0 -10 0ZM3 4V12a5 2 0 0 0 10 0V4" }),
  ("solid-cone", {
    lines := "M3 12L8 1.75L13 12M3 12a5 2 0 0 0 10 0",
    dashes := "M3 12a5 2 0 0 1 10 0" }),
  ("solid-ball", {
    lines := "M2 8a6 6 0 1 0 12 0a6 6 0 1 0 -12 0ZM2 8a6 2.2 0 0 0 12 0",
    dashes := "M2 8a6 2.2 0 0 1 12 0" }),
  ("solid-ring", {
    lines := "M1.5 8a6.5 4.75 0 1 0 13 0a6.5 4.75 0 1 0 -13 0Z" ++
      "M4.75 7.25a3.25 1.75 0 0 0 6.5 0M5.75 8.25a2.25 1.25 0 0 1 4.5 0" }),
  ("solid-gear", {
    lines := "M12.5 6.8L14.4 7L14.4 9L12.5 9.2L12.1 10.3L13.3 11.8L11.8 13.3" ++
      "L10.4 12.1L9.2 12.5L9 14.4L7 14.4L6.8 12.5L5.7 12.1L4.2 13.3L2.7 11.8" ++
      "L3.9 10.3L3.5 9.2L1.6 9L1.6 7L3.5 6.8L3.9 5.6L2.7 4.2L4.2 2.7L5.6 3.9" ++
      "L6.8 3.5L7 1.6L9 1.6L9.2 3.5L10.4 3.9L11.8 2.7L13.3 4.2L12.1 5.6Z" ++
      "M6 8a2 2 0 1 0 4 0a2 2 0 1 0 -4 0Z" }),
  -- a sketch made solid
  ("feature-extrude", {
    fills := #[("M2 11.25L8 8.25L14 11.25L8 14.25Z", 45)],
    lines := "M2 11.25L8 8.25L14 11.25L8 14.25ZM8 11V1.75M5.25 4.5L8 1.75L10.75 4.5" }),
  ("feature-revolve", {
    lines := "M4 5.5a6 4 0 1 0 8 0M12.6 7.9L12 5.5L14.4 4.9",
    dashes := "M8 1.5V14.5" }),
  -- features of a solid
  ("feature-split", {
    fills := #[("M1.75 4.5H5.5V13H1.75Z", 45)],
    lines := "M1.75 4.5H5.5V13H1.75ZM10.5 3H14.25V11.5H10.5Z",
    dashes := "M8 1.5V14.5" }),
  ("feature-hole", {
    fills := #[("M5.25 6.5a2.75 1.4 0 1 0 5.5 0a2.75 1.4 0 1 0 -5.5 0Z", 100)],
    lines := "M8 2.75L14.5 6.5L8 10.25L1.5 6.5ZM1.5 6.5V9.75L8 13.5L14.5 9.75V6.5M8 10.25V13.5" }),
  ("feature-round", {
    lines := "M2.5 14V9.5A7 7 0 0 1 9.5 2.5H14",
    dashes := "M2.5 6.5V2.5H6.5" }),
  ("feature-chamfer", {
    lines := "M2.5 14V8.5L8.5 2.5H14",
    dashes := "M2.5 6V2.5H6" }),
  ("feature-shell", {
    fills := #[("M2 3H5V10.75H11V3H14V13.5H2Z", 45)],
    lines := "M2 3H5V10.75H11V3H14V13.5H2Z" }),
  ("feature-draft", {
    lines := "M1.5 13.5H14.5M3 13.5L6 3H12.5V13.5",
    dashes := "M3 11V2.75" }),
  ("feature-setback", {
    fills := #[("M1.75 3.5H7.5V12.5H1.75Z", 45)],
    lines := "M1.75 3.5H7.5V12.5H1.75ZM13 8H9.5M11 6.25L9.25 8L11 9.75",
    dashes := "M14.25 2.5V13.5" }),
  -- two bodies made one
  ("solid-union", {
    fills := #[("M2 2H10V6H14V14H6V10H2Z", 45)],
    lines := "M2 2H10V6H14V14H6V10H2Z" }),
  ("solid-difference", {
    fills := #[("M2 2H10V6H6V10H2Z", 45)],
    lines := "M2 2H10V6H6V10H2Z",
    dashes := "M6 12V14H14V6H12" }),
  ("solid-intersection", {
    fills := #[("M6 6H10V10H6Z", 100)],
    lines := "M2 2H10V10H2ZM6 6H14V14H6Z" }),
  -- copies of a feature or a body
  ("pattern-copies", {
    fills := #[("M2 2H6.5V6.5H2Z", 60)],
    lines := "M2 2H6.5V6.5H2ZM9.5 2H14V6.5H9.5ZM2 9.5H6.5V14H2ZM9.5 9.5H14V14H9.5Z" }),
  ("pattern-mirror", {
    fills := #[("M6 3.5V12.5H1.5Z", 60)],
    lines := "M6 3.5V12.5H1.5ZM10 3.5V12.5H14.5Z",
    dashes := "M8 1.5V14.5" }),
  -- the part as a file, and the panes of the CAD layout
  ("part-new", {
    lines := "M6.5 1.5L11.5 4.25V7.5M8.25 11.4L6.5 12.4L1.5 9.65V4.25L6.5 1.5" ++
      "M1.5 4.25L6.5 7L11.5 4.25M6.5 7V12.4M12 9.5V14.5M9.5 12H14.5" }),
  ("part-export", {
    lines := "M5 6.5H2.5V14H13.5V6.5H11M8 10.5V1.75M5.25 4.5L8 1.75L10.75 4.5" }),
  ("part-print", {
    fills := #[("M5 8.5H11V12.5H5Z", 60)],
    lines := "M2 14H14M2.5 14V2H13.5V14M5 12.5V8.5H11V12.5M8 2V5M6.75 5H9.25L8 6.75Z" }),
  ("pane-infoview", {
    fills := #[("M14.25 2.75V13.25H10V2.75Z", 60)],
    lines := "M1.75 2.75H14.25V13.25H1.75ZM10 2.75V13.25" }),
  ("pane-lean-text", {
    lines := "M2 3H8.5M4.5 6.35H14M4.5 9.7H11.5M2 13H7" }),
  ("pane-cad-layout", {
    fills := #[("M1.75 2.75H14.25V5.75H1.75Z", 60)],
    lines := "M1.75 2.75H14.25V13.25H1.75ZM1.75 5.75H14.25M6.25 5.75V13.25" }),
  -- the marks beside the state of a row: squares for solids, round ones for theorems
  ("mark-built", { fills := #[("M4 4H12V12H4Z", 100)] }),
  ("mark-refused", { lines := "M3 3H13V13H3ZM5.5 5.5L10.5 10.5M10.5 5.5L5.5 10.5" }),
  ("mark-suppressed", { dashes := "M3 3H13V13H3Z" }),
  ("mark-outdated", { lines := "M3 3H13V13H3ZM8 5.5V8.5H10.5" }),
  ("mark-open", { lines := "M12.3 10.5A5 5 0 1 1 12.3 5.5" }),
  ("mark-unchecked", { lines := "M3 8A5 5 0 1 1 13 8A5 5 0 1 1 3 8ZM6 8H10" })]

/-- The drawn icon `name`. -/
def icon? (name : String) : Option Icon := (table.find? (·.1 == name)).map (·.2)

/-! ## Lines as areas -/

/-- The straight pieces of the path data `d`, one run for each subpath; a curve is cut into pieces.
Empty when the data is not well formed. -/
def runs (d : String) : Array (Array (Float × Float)) := Id.run do
  let some cmds := PathFill.parse d | return #[]
  let mut out : Array (Array (Float × Float)) := #[]
  let mut run : Array (Float × Float) := #[]
  for c in cmds do
    let (cx, cy) := run.back?.getD (0, 0)
    match c with
    | .move x y =>
      if run.size > 1 then out := out.push run
      run := #[(x, y)]
    | .line x y => run := run.push (x, y)
    | .close =>
      if let some p := run[0]? then
        out := out.push (run.push p)
        run := #[p]
    | .cubic .. | .quad .. =>
      -- cut at 8 times the size, so that the pieces stay on the curve at every size of an icon
      let segs := PathFill.flatten #[.move cx cy, c] (8, 8, 0, 0)
      let (ex, ey) := match c with
        | .cubic _ _ _ _ x y => (x, y) | .quad _ _ x y => (x, y) | _ => (cx, cy)
      -- `flatten` closes the subpath with a last piece, which is no part of the line
      let n := if ex == cx && ey == cy then segs.size else segs.size - 1
      for (_, _, x, y) in segs.extract 0 n do run := run.push (x / 8, y / 8)
  if run.size > 1 then out := out.push run
  return out

/-- The run cut into dashes `on` long with gaps of `off`. -/
def dashed (on off : Float) (run : Array (Float × Float)) :
    Array (Array (Float × Float)) := Id.run do
  let mut out : Array (Array (Float × Float)) := #[]
  let mut drawn := true
  let mut left := on
  let mut cur : Array (Float × Float) := run.extract 0 1
  for i in [1:run.size] do
    let mut (x, y) := run[i - 1]!
    let (x1, y1) := run[i]!
    -- a piece of a 16 unit grid has at most 16 changes: each covers more than a unit
    for _ in [0:64] do
      let len := ((x1 - x) * (x1 - x) + (y1 - y) * (y1 - y)).sqrt
      if len ≤ left then
        left := left - len
        if drawn then cur := cur.push (x1, y1)
        break
      let t := left / len
      x := x + (x1 - x) * t
      y := y + (y1 - y) * t
      if drawn then out := out.push (cur.push (x, y))
      cur := #[(x, y)]
      drawn := !drawn
      left := if drawn then on else off
  if drawn && cur.size > 1 then out := out.push cur
  return out

/-- Path data that fills the runs drawn as lines `w` wide with round ends and joins. -/
def strokePath (rs : Array (Array (Float × Float))) (w : Float) : String := Id.run do
  let r := w / 2
  let mut out := ""
  for run in rs do
    for i in [1:run.size] do
      let (x0, y0) := run[i - 1]!
      let (x1, y1) := run[i]!
      let len := ((x1 - x0) * (x1 - x0) + (y1 - y0) * (y1 - y0)).sqrt
      if len == 0 then continue
      let nx := (y0 - y1) / len * r
      let ny := (x1 - x0) / len * r
      out := out ++ s!"M{x0 + nx} {y0 + ny}A{r} {r} 0 0 1 {x0 - nx} {y0 - ny}" ++
        s!"L{x1 - nx} {y1 - ny}A{r} {r} 0 0 1 {x1 + nx} {y1 + ny}Z"
  return out

/-- The width of a line in grid units for an icon `size` points large: 1.15 points, and never under
1.1 units. -/
def lineWidth (size : Nat) : Float := max 1.1 (16 / (max 1 size).toFloat * 1.15)

/-- The parts of an icon `size` points large, in drawing order: path data and opacity in percent. -/
def parts (g : Icon) (size : Nat) : Array (String × Nat) :=
  let w := lineWidth size
  g.fills ++
    (if g.lines.isEmpty then #[] else #[(strokePath (runs g.lines) w, 100)]) ++
    (if g.dashes.isEmpty then #[] else
      #[(strokePath ((runs g.dashes).flatMap (dashed 1.6 1.4)) w, 100)])

/-! ## Masks and draw ops -/

/-- The key of the mask of part `i` of the icon `name`, `size` points large at the scale `dpi`. -/
def key (name : String) (size dpi i : Nat) : String := s!"ring.{name}.{size}.{dpi}.{i}"

/-- The side of a mask in device pixels. A line can reach half its width over the grid, which no
icon of the table does (a test holds this), so the mask is as large as the icon. -/
def side (size dpi : Nat) : Nat := max 1 ((size * dpi + 50) / 100)

/-- The masks of the icon `name`, `size` points large at the scale `dpi` (percent); none for a name
that is not in the table. -/
def masks (name : String) (size dpi : Nat) : Array MaskSpec :=
  match icon? name with
  | none => #[]
  | some g =>
    let n := side size dpi
    (parts g size).mapIdx fun i (d, _) =>
      { key := key name size dpi i, data := d, viewBox := "0 0 16 16", aspect := "none",
        w := n, h := n, vx := 0, vy := 0, vw := n.toFloat, vh := n.toFloat, dpi }

/-- The ops that draw the icon `name` with its top-left at `(x, y)` hundredths of a point, in the
colour `c` with the opacity `a` (out of 255). -/
def ops (name : String) (x y : Int) (size dpi : Nat) (c : Color) (a : Nat) : Array ChromeOp :=
  match icon? name with
  | none => #[]
  | some g =>
    let parts := g.fills.map (·.2) ++ (if g.lines.isEmpty then #[] else #[100]) ++
      (if g.dashes.isEmpty then #[] else #[100])
    parts.mapIdx fun i pct =>
      .bitmap (key name size dpi i) x y (size * 100) (size * 100) c (a * pct / 100)

end Ideil.UI.RingIcons
