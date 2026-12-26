/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadPane
import Ideil.UI.SketchDraw
import Ideil.UI.SketchPlane

/-!
# A sketch on the screen: its curves, what is under the pointer, and its words

A sketch lies in a plane of space (`Ideil.UI.Cad.Frame`). The view draws it through its camera, so
it can be seen from any side; the places that a gesture writes come from the line of sight through
the pointer.

## Main definitions

* `Ideil.UI.Cad.SketchData.curve`: the polyline of an entity in window points.
* `Ideil.UI.Cad.SketchData.polygon`, `Ideil.UI.Cad.spansAt`: the regions of its profile, to fill.
* `Ideil.UI.Cad.onPlane?`: the place of the sketch's plane under a place of the view.
* `Ideil.UI.Cad.SketchData.under?`: the entity under the pointer.
* `Ideil.UI.Cad.SketchData.axisUnder?`: the axis of the sketch under the pointer.
* `Ideil.UI.Cad.SketchData.numbers`: the numbers of the constraints in the picture.
* `Ideil.UI.Cad.Pane.sketchText`: the status of a view that shows a sketch.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- The place of the plane `f` that the camera `c` sees at the place `(u, v)` of the view. `none`
when the plane is seen from its edge. -/
def onPlane? (f : Frame) (c : Camera) (u v : Float) : Option (Float × Float) :=
  (f.hit? (c.ray u v)).map (·.1)

/-- The window point of the place `p` of the plane `f`. -/
def screenOf (f : Frame) (c : Camera) (g : Pane.Geom) (p : Float × Float) : Float × Float :=
  let (u, v) := c.project (f.point p)
  g.ofView u v

/-- The points of the entity `i` in the sketch's plane, joined by straight lines on the screen: one
for a point, two for a segment and a line (a line goes `reach` past its points), and enough for a
circle or an arc to look round where a point of the window is `unit` long (`turnSteps`). Empty when
the sketch has no finite numbers for it. -/
def SketchData.curve (d : SketchData) (i : Nat) (reach : Float := 0) (unit : Float := 0) :
    Array (Float × Float) :=
  (do
    let e ← d.entities[i]?
    match e.kind with
    | .point => return #[← d.at? i]
    | .segment => return #[← d.at? (← e.points[0]?), ← d.at? (← e.points[1]?)]
    | .line =>
      let a ← d.at? (← e.points[0]?)
      let b ← d.at? (← e.points[1]?)
      let n := ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2).sqrt
      guard (n > 0)
      let (x, y) := ((b.1 - a.1) / n * reach, (b.2 - a.2) / n * reach)
      return #[(a.1 - x, a.2 - y), (b.1 + x, b.2 + y)]
    | .circle | .arc =>
      let c ← d.at? (← e.points[0]?)
      let r ← d.radius? i
      let full := 6.283185307179586
      let (start, turn) ← if e.kind == .circle then pure (0, full) else do
        let a ← d.at? (← e.points[1]?)
        let b ← d.at? (← e.points[2]?)
        let s := Float.atan2 (a.2 - c.2) (a.1 - c.1)
        let t := Float.atan2 (b.2 - c.2) (b.1 - c.1) - s
        let t := if e.ccw then (if t ≤ 0 then t + full else t)
          else (if t ≥ 0 then t - full else t)
        pure (s, t)
      let n := turnSteps r turn unit
      return (Array.range (n + 1)).map fun k =>
        let a := start + turn * k.toFloat / n.toFloat
        (c.1 + r * a.cos, c.2 + r * a.sin) : Option _).getD #[]

/-- The length of a point of the window in the camera's plane, for a view in `g`. -/
def unitOf (c : Camera) (g : Pane.Geom) : Float :=
  if g.side > 0 then 2 * g.zoom * c.half / g.side else 0

/-- The outline `loop` of `SketchData.outlines` as a polygon in the sketch's plane, where a point of
the window is `unit` long. -/
def SketchData.polygon (d : SketchData) (loop : Array (Nat × Bool)) (unit : Float := 0) :
    Array (Float × Float) :=
  loop.flatMap fun (i, forwards) =>
    let c := d.curve i (unit := unit)
    (if forwards then c else c.reverse).pop

/-- The parts of the horizontal line at the height `y` that are in an odd number of the closed
polygons `ps`, each as its left and its right end. -/
def spansAt (ps : Array (Array (Float × Float))) (y : Float) : Array (Float × Float) := Id.run do
  let mut xs : Array Float := #[]
  for p in ps do
    for k in [0:p.size] do
      let (a, b) := (p[k]!, p[(k + 1) % p.size]!)
      if (a.2 ≤ y) != (b.2 ≤ y) then
        xs := xs.push (a.1 + (y - a.2) / (b.2 - a.2) * (b.1 - a.1))
  xs := xs.qsort (· < ·)
  return (Array.range (xs.size / 2)).map fun k => (xs[2 * k]!, xs[2 * k + 1]!)

/-- The distance from `p` to the segment from `a` to `b`, all in window points. -/
private def distanceTo (p a b : Float × Float) : Float :=
  let (dx, dy) := (b.1 - a.1, b.2 - a.2)
  let n := dx * dx + dy * dy
  let t := if n > 0 then ((p.1 - a.1) * dx + (p.2 - a.2) * dy) / n else 0
  let t := min 1 (max 0 t)
  ((a.1 + t * dx - p.1) ^ 2 + (a.2 + t * dy - p.2) ^ 2).sqrt

/-- How near the pointer must be to a point, in window points. -/
def pointReach : Float := 9

/-- How near the pointer must be to a curve, in window points. -/
def curveReach : Float := 6

/-- The entity of `d` at the window point `at_`: the nearest point within `pointReach`, else the
nearest curve within `curveReach`. -/
def SketchData.under? (d : SketchData) (c : Camera) (g : Pane.Geom) (at_ : Float × Float)
    (pointsOnly : Bool := false) : Option Nat := Id.run do
  let mut best : Option (Nat × Float) := none
  for (e, i) in d.entities.zipIdx do
    if e.kind != .point then continue
    let some p := d.at? i | continue
    let q := screenOf d.frame c g p
    let far := ((q.1 - at_.1) ^ 2 + (q.2 - at_.2) ^ 2).sqrt
    if far ≤ pointReach && best.all (far < ·.2) then best := some (i, far)
  if best.isSome || pointsOnly then return best.map (·.1)
  for (e, i) in d.entities.zipIdx do
    if e.kind == .point then continue
    let line := (d.curve i (c.half * 4) (unitOf c g)).map (screenOf d.frame c g)
    for k in [1:line.size] do
      let far := distanceTo at_ line[k - 1]! line[k]!
      if far ≤ curveReach && best.all (far < ·.2) then best := some (i, far)
  return best.map (·.1)

/-- The two axes of the sketch's plane as they are drawn: each with its name and its two ends in the
window. -/
def SketchData.axes (d : SketchData) (c : Camera) (g : Pane.Geom) :
    Array (String × (Float × Float) × (Float × Float)) :=
  let reach := c.half * 4
  let at_ := screenOf d.frame c g
  #[("X", at_ (-reach, 0), at_ (reach, 0)), ("Y", at_ (0, -reach), at_ (0, reach))]

/-- The axis of the sketch within `curveReach` of the window point `at_`. `none` near the origin,
where both are. -/
def SketchData.axisUnder? (d : SketchData) (c : Camera) (g : Pane.Geom) (at_ : Float × Float) :
    Option String :=
  match (d.axes c g).filter fun (_, a, b) => distanceTo at_ a b ≤ curveReach with
  | #[(name, _)] => some name
  | _ => none

/-- The box in space of the finite points and circles of `d`. `none` when it has nothing but a
point. -/
def SketchData.box? (d : SketchData) : Option Box := Id.run do
  let mut lo := (1e300, 1e300)
  let mut hi := (-1e300, -1e300)
  for i in [0:d.entities.size] do
    if d.entities[i]!.kind == .line then continue
    for (x, y) in d.curve i do
      lo := (min lo.1 x, min lo.2 y)
      hi := (max hi.1 x, max hi.2 y)
  if lo.1 > hi.1 || hi.1 - lo.1 + (hi.2 - lo.2) == 0 then return none
  let ps := #[lo, (hi.1, lo.2), hi, (lo.1, hi.2)].map d.frame.point
  let low := ps.foldl (init := ps[0]!) fun a p => ⟨min a.x p.x, min a.y p.y, min a.z p.z⟩
  let high := ps.foldl (init := ps[0]!) fun a p => ⟨max a.x p.x, max a.y p.y, max a.z p.z⟩
  return some { lo := low, hi := high }

/-- How far a view shows an empty plane to each side of its origin, in the units of the part. -/
def emptyReach : Float := 30

/-- The box of `d`, or of the empty plane round its origin. -/
def SketchData.box (d : SketchData) : Box :=
  d.box?.getD <|
    let s := d.frame.square emptyReach
    let low := s.foldl (init := s[0]!) fun a p => ⟨min a.x p.x, min a.y p.y, min a.z p.z⟩
    let high := s.foldl (init := s[0]!) fun a p => ⟨max a.x p.x, max a.y p.y, max a.z p.z⟩
    { lo := low, hi := high }

/-- The smallest box that holds `a` and `b`. -/
def Box.with (a b : Box) : Box :=
  { lo := ⟨min a.lo.x b.lo.x, min a.lo.y b.lo.y, min a.lo.z b.lo.z⟩
    hi := ⟨max a.hi.x b.hi.x, max a.hi.y b.hi.y, max a.hi.z b.hi.z⟩ }

/-- The box that a view of the sketch `d` shows, with the part behind it, and with the origin when an
axis is to be picked. -/
def Pane.sketchBox (p : Pane) (d : SketchData) : Box :=
  let b := match p.shownScene?, d.box? with
    | some sc, some b => sc.scene.box.with b
    | some sc, none => sc.scene.box
    | none, _ => d.box
  let origin := d.frame.point (0, 0)
  if p.sketch.axes then b.with { lo := origin, hi := origin } else b

/-- How far the squares of the base planes reach in the view. -/
def Pane.planeReach (p : Pane) : Float :=
  Cad.planeReach (p.shownScene?.map (·.scene.box)) p.camera.half

/-- The camera `c` square at the plane of `d`, with the sketch and the part behind it in view under
the row of tools. -/
def Pane.cameraAt (p : Pane) (d : SketchData) : Camera :=
  let c := (p.camera.square d.frame).fit (p.sketchBox d)
  { c with half := c.half * 1.15 }

/-- The box of what the view `p` shows: the scene of a solid, or a sketch. -/
def Pane.viewBox? (p : Pane) : Option Box :=
  if p.picksSketch then p.sketch.data?.map p.sketchBox else p.shownScene?.map (·.scene.box)

/-! ## Words -/

/-- The entity `i` with its state in words: `segment "lower": free`. A long name is cut. -/
def SketchData.said (d : SketchData) (i : Nat) : String :=
  match d.entities[i]? with
  | some e =>
    let name := if e.name.length ≤ 40 then e.name else (e.name.take 39).copy ++ "…"
    s!"{e.kind.word.toLower} \"{name}\": {e.state.word}"
  | none => ""

/-- What is left free, in words. -/
def SketchData.freedomText (d : SketchData) : String :=
  if d.freedom == 0 then "nothing left free" else
  s!"{d.freedom} {if d.freedom == 1 then "degree" else "degrees"} of freedom left"

/-- The state of the whole sketch in words. -/
def SketchData.summary (d : SketchData) : String :=
  let clash := d.constraints.foldl (fun n c => if c.state == .conflict then n + 1 else n) 0
  if clash > 0 then s!"{clash} {if clash == 1 then "constraint" else "constraints"} in conflict"
  else
    let state := if d.refusal.isEmpty then "the sketch is solved" else d.freedomText
    if !d.crossed.isEmpty then s!"{state}; {d.crossed}" else
    let n := d.opens.size
    if n == 0 then state
    else s!"{state}; {n} open {if n == 1 then "chain" else "chains"}"

/-- What a tool waits for, in words. -/
def SketchPane.toolText (p : SketchPane) : String :=
  match p.tool with
  | .select => ""
  | .draw .point => "Draw a point: click its place. "
  | .draw .line => "Draw a line: click two places on it. "
  | .draw .segment =>
    if p.draft.isEmpty then "Draw a segment: click its first point. " else "Click its other point. "
  | .run =>
    if !p.draft.isEmpty then
      "Click the next point; the first point closes the chain, and Enter or Esc ends it. "
    else if p.chain?.isSome then "Click the next point: the chain goes on. Esc starts elsewhere. "
    else "Draw segments: click the first point. "
  | .draw .circle =>
    if p.draft.isEmpty then "Draw a circle: click its centre. " else "Click a place on the circle. "
  | .draw .arc =>
    match p.draft.size with
    | 0 => "Draw an arc: click its centre. "
    | 1 => "Click its start. "
    | _ => "Click its end (counter-clockwise from the start). "
  | .arc3 =>
    match p.draft.size + (if p.draft.isEmpty && p.chain?.isSome then 1 else 0) with
    | 0 => "Draw an arc through three points: click its start. "
    | 1 => "Click the end of the arc. "
    | _ => "Click a place on the arc. "
  | .rectangle =>
    if p.draft.isEmpty then "Draw a rectangle: click a corner. " else "Click the opposite corner. "
  | .centreRectangle =>
    match p.draft.size with
    | 0 => "Draw a rectangle about its centre: click the centre. "
    | 1 => "Click a corner. "
    | _ => "Enter takes the rectangle as it is drawn; the tool again asks for its size. "
  | .take => "Click an edge of the part behind: the sketch takes it as a line to hold on to. "

/-- The status of the view `p` while it shows a sketch: the last gesture's words, the tool, what is
pointed at or selected, and the state of the sketch. `none` when it shows none. -/
def Pane.sketchText? (p : Pane) : Option String := do
  guard p.picksSketch
  let d ← p.sketch.data?
  let k := p.sketch
  -- the pointer mostly rests on what it has just selected
  let other := !k.pointed.all k.picked.contains
  let part := if other then k.pointed else k.picked
  let parts := "; ".intercalate ((part.toList.take 3).map d.said)
  let note := if k.note.isEmpty then "" else s!"{k.note}. "
  let rule? := (k.ruleAt? <|> k.rule?).bind (d.constraints[·]?)
  let parts := match rule? with
    | some c =>
      let does := if k.ruleAt?.isSome && k.ruleAt? != k.rule? then "" else
        if c.dimension?.isSome then
          " selected: Delete takes it away alone, and Dimension changes its number"
        else " selected: Delete takes it away alone"
      s!"Constraint \"{c.text}\"{does}. "
    | none => if parts.isEmpty then "" else s!"{parts}. "
  let fits := if k.picked.isEmpty || other || k.drag?.isSome then #[] else
    d.fitting k.picked
  let fits := if fits.isEmpty then "" else
    s!"Constraints that fit: {", ".intercalate (fits.toList.map (·.word))}. "
  let old := if k.drag?.isSome then "Approximate while a point is dragged. " else ""
  return s!"{old}{note}{k.toolText}{parts}{fits}Sketch: {d.summary}."

/-- The label of a sketch. The picture is approximate also when the solver's numbers are not. -/
def sketchLabel : String :=
  "Approximate: the sketch drawn from floating-point numbers; the source is the sketch itself"

/-- The number of the constraint `c` as a person reads it in the picture: an angle without the sign
that says from which side the source counts it, and with its degree sign. -/
def SketchData.shownNumber? (d : SketchData) (c : SketchConstraint) (lines : Array String) :
    Option String := do
  let t ← c.number? lines
  if !d.isAngle c then return t
  let t := bare t
  return s!"{if t.startsWith "-" then (t.drop 1).copy else t}°"

/-- Where the number of the constraint `c` stands, in the sketch's plane: between the first two
things it is about. -/
def SketchData.numberAt? (d : SketchData) (c : SketchConstraint) : Option (Float × Float) := do
  -- (the number of several lines about a point stands between the point and the first of them)
  let ps := (c.entities.take 2).filterMap fun i =>
    let curve := d.curve i
    if curve.isEmpty then none else
    if (d.entities[i]?).any fun e => e.kind == .circle || e.kind == .arc then curve[curve.size / 3]?
    else
      let n := curve.size.toFloat
      let (x, y) := curve.foldl (fun (x, y) p => (x + p.1, y + p.2)) ((0, 0) : Float × Float)
      some (x / n, y / n)
  guard !ps.isEmpty
  let n := ps.size.toFloat
  let (x, y) := ps.foldl (fun (x, y) p => (x + p.1, y + p.2)) ((0, 0) : Float × Float)
  return (x / n, y / n)

/-- The numbers in the picture: the place of each constraint, its number, and the window point of
the corner of the text, for the camera `c`, the view's square `g` and the lines of the source. -/
def SketchData.numbers (d : SketchData) (c : Camera) (g : Pane.Geom) (lines : Array String) :
    Array (Nat × String × Float × Float) :=
  (Array.range d.constraints.size).filterMap fun k => do
    let r ← d.constraints[k]?
    let t ← d.shownNumber? r lines
    let (x, y) := screenOf d.frame c g (← d.numberAt? r)
    guard (x > g.sx && y > g.sy && x + 60 < g.sx + g.side && y + 18 < g.sy + g.side)
    return (k, t, x + 6, y + 2)

/-- The constraint whose number is at the window point `at_`: the one drawn last where two stand on
each other. The width of the text is taken as 8 points a character. -/
def SketchData.numberUnder? (d : SketchData) (c : Camera) (g : Pane.Geom) (lines : Array String)
    (at_ : Float × Float) : Option Nat :=
  let on (t : String) (x y : Float) : Bool :=
    at_.1 ≥ x - 1 && at_.1 ≤ x + (8 * t.length).toFloat + 1 && at_.2 ≥ y - 1 && at_.2 ≤ y + 17
  ((d.numbers c g lines).findRev? fun (_, t, x, y) => on t x y).map (·.1)

/-- The constraints with a number that are about exactly the entities `picked`, where a segment
stands for its two ends, and those of `Sketch.Build.across` whose number is the length of the
segment picked, or the distance of the two lines picked. -/
def SketchData.numbersOf (d : SketchData) (picked : Array Nat) : Array Nat :=
  let same (es ps : Array Nat) : Bool := es.size == ps.size && es.all ps.contains
  let ends? : Option (Array Nat) := do
    let #[i] := picked | none
    let e ← d.entities[i]?
    guard (e.kind == .segment)
    return e.points
  -- the lines of a number about a point that stand on both ends of the segment picked: the number
  -- is the length of the segment
  let spans (c : SketchConstraint) : Bool :=
    let lines := c.entities.extract 1 c.entities.size
    let onto (p : Nat) : Bool := lines.any fun l =>
      !picked.contains l && (d.entities[l]?).any (·.points.contains p)
    lines.size > 1 && (ends?.any (·.all onto) ||
      (picked.size == 2 && picked.all lines.contains))
  (Array.range d.constraints.size).filter fun k =>
    let c := d.constraints[k]!
    c.dimension?.isSome && (same c.entities picked || ends?.any (same c.entities) || spans c)

/-- The constraint whose number the selection means: the one selected, else the one about exactly
the entities selected. Where the selection has no dimension of its own to make, it is the only one
with a number that is about one of them. -/
def SketchData.numbered? (d : SketchData) (p : SketchPane) : Option Nat :=
  match p.rule? with
  | some k => if (d.constraints[k]?).any (·.dimension?.isSome) then some k else none
  | none =>
    match d.numbersOf p.picked with
    | #[k] => some k
    | #[] =>
      if (d.obvious p.picked).toOption.isSome then none else
      match (Array.range d.constraints.size).filter fun k =>
          let c := d.constraints[k]!
          c.dimension?.isSome && c.entities.any p.picked.contains with
      | #[k] => some k
      | _ => none
    | _ => none

/-- The constraints of the list: all but those that come with an edge taken from the part. -/
def SketchData.listed (d : SketchData) : Array Nat :=
  (Array.range d.constraints.size).filter fun k =>
    let es := d.constraints[k]!.entities
    es.isEmpty || !es.all fun i => (d.entities[i]?).any (·.taken)

/-- The rows of the constraint list: the place of the constraint, its text, and its state. -/
def SketchData.rows (d : SketchData) : Array (Nat × String × SketchState) :=
  d.listed.map fun k =>
    let c := d.constraints[k]!
    (k, c.text ++ (if c.state == .conflict then " (in conflict)"
      else if c.repeats then " (repeats the others)" else ""), c.state)

/-- The height of a row of the constraint list, in window points. -/
def rowHeight : Nat := 18

/-- How far the row of tools (`Ideil.UI.SketchBar`) stands under the picture's top edge. -/
def barTop : Nat := 6

/-- The room at the picture's top edge for the row of tools. -/
def barRoom : Nat := 36

/-- Where the constraint list stands in the picture's rectangle `(x, y, w, h)`, under the row of
tools: its corner, its width and the number of rows that fit. None in a picture too narrow for it.
-/
def rowsAt (r : Nat × Nat × Nat × Nat) (n : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let (x, y, w, h) := r
  if w < 420 || n == 0 then none else
  let fits := min n ((h - min h (barRoom + 16)) / rowHeight)
  if fits == 0 then none else some (x + 8, y + barRoom + 8, 240, fits)

/-- The constraint whose row is at the window point `(px, py)`. The last row says how many more
there are where not all of them fit, and stands for none. -/
def SketchData.rowUnder? (d : SketchData) (r : Nat × Nat × Nat × Nat) (px py : Float) :
    Option Nat := do
  let (x, y, w, n) ← rowsAt r d.listed.size
  guard (px ≥ x.toFloat && px < (x + w).toFloat && py ≥ y.toFloat)
  let k := ((py - y.toFloat) / rowHeight.toFloat).floor.toUInt64.toNat
  guard (k < n && (k + 1 < n || n == d.listed.size))
  d.listed[k]?

end Ideil.UI.Cad
