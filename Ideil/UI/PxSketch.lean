/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.SketchBar
import Ideil.UI.View

/-!
# A sketch in pixels

The entities of the sketch shown (`Cad.SketchPane`), in the plane of the camera: green for what is
fixed, blue for what is free, red for a conflict, the same in every theme and always solid. What is
selected or pointed at has an orange band under it. A number stands at the entities that it is
about, the row of tools (`SketchBar`) stands at the top, and the constraints are listed at the left
edge. While a sketch waits to be read again it is
drawn lighter.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Term

namespace PxSketch

/-- The window points of the curve `c`, cut to the view's square, as lines `thick` points wide.
Their ends are not rounded to whole points: the short pieces of an arc would then make corners. -/
def lines (g : Cad.Pane.Geom) (c : Array (Float × Float)) (color : Color) (thick alpha : Nat) :
    Array ChromeOp := Id.run do
  let hundredths (x : Float) : Int := Cad.roundInt (x * 100)
  let mut out := #[]
  for k in [1:c.size] do
    let ((x0, y0), (x1, y1)) := (c[k - 1]!, c[k]!)
    if let some (a, b, u, v) := Cad.Pane.clip g x0 y0 x1 y1 then
      out := out.push (.seg (hundredths a) (hundredths b) (hundredths u) (hundredths v) color
        (thick * 100) alpha)
  return out

/-- A disc `size` points across at the window point `p`, when it is in the view's square. -/
def disc (g : Cad.Pane.Geom) (p : Float × Float) (size : Nat) (color : Color) (alpha : Nat) :
    Array ChromeOp :=
  let r := size.toFloat / 2
  if p.1 - r < g.sx || p.2 - r < g.sy || p.1 + r > g.sx + g.side || p.2 + r > g.sy + g.side then #[]
  else #[.rect (Cad.roundInt (p.1 - r)).toNat (Cad.roundInt (p.2 - r)).toNat size size color
    (size / 2) alpha]

/-- The height of a line of the fill of a region, in window points. -/
def fillStep : Nat := 2

/-- The places in an odd number of the polygons `ps`, filled, in the view's square, line by line. -/
def fillOf (g : Cad.Pane.Geom) (ps : Array (Array (Float × Float))) (color : Color) (alpha : Nat) :
    Array ChromeOp := Id.run do
  if ps.isEmpty then return #[]
  if ps.any (·.any fun (x, y) => !(x.isFinite && y.isFinite)) then return #[]
  let (left, right) := (g.sx, g.sx + g.side)
  let hundredths (x : Float) : Int := Cad.roundInt (x * 100)
  let mut out := #[]
  for k in [0:(g.side / fillStep.toFloat).floor.toUInt64.toNat] do
    let y := g.sy + (k * fillStep).toFloat
    for (a, b) in Cad.spansAt ps (y + fillStep.toFloat / 2) do
      let (a, b) := (max a left, min b right)
      if b > a then
        out := out.push (.rule (hundredths a) (hundredths y) (hundredths (b - a)).toNat
          (fillStep * 100) color alpha)
  return out

/-- The regions of the profile of `d`, filled, in the view's square: the places in an odd number of
its outlines. -/
def fill (g : Cad.Pane.Geom) (c : Cad.Camera) (d : Cad.SketchData) (color : Color) (alpha : Nat) :
    Array ChromeOp :=
  fillOf g (d.outlines.map fun l =>
    (d.polygon l (Cad.unitOf c g)).map (Cad.screenOf d.frame c g)) color alpha

/-- A curve of construction, cut into dashes. -/
def dashed (c : Array (Float × Float)) : Array (Array (Float × Float)) := Id.run do
  let mut out := #[]
  let mut gone := 0.0
  let mut dash := #[]
  -- a dash of six points and a gap of four, all along the curve
  for k in [1:c.size] do
    let ((x0, y0), (x1, y1)) := (c[k - 1]!, c[k]!)
    let far := ((x1 - x0) ^ 2 + (y1 - y0) ^ 2).sqrt
    if !far.isFinite || far > 20000 then return #[c]
    let mut done := 0.0
    while done < far do
      let inDash := gone < 6
      let step := min (far - done) ((if inDash then 6 else 10) - gone)
      let at_ (t : Float) := (x0 + (x1 - x0) * t / far, y0 + (y1 - y0) * t / far)
      if inDash then
        if dash.isEmpty then dash := #[at_ done]
        dash := dash.push (at_ (done + step))
      else if !dash.isEmpty then
        out := out.push dash
        dash := #[]
      done := done + max step 0.01
      gone := gone + max step 0.01
      if gone ≥ 10 then gone := 0
  return if dash.isEmpty then out else out.push dash

/-- The axes of the sketch's plane through its origin, with the names that they have in the source:
`x` and `y`. The one that a click would give to a form has an orange band under it. -/
def frameOps (s : State) (g : Cad.Pane.Geom) (c : Cad.Camera) (d : Cad.SketchData) :
    Array ChromeOp := Id.run do
  let at_ := Cad.screenOf d.frame c g
  let mut out := #[]
  for (name, a, b) in d.axes c g do
    if s.cur.cad.sketch.axisAt? == some name then
      out := out ++ lines g #[a, b] Cad.Mark.pointed.color 6 160
    out := out ++ lines g #[a, b] s.theme.editor.fg 1 50
  -- a short arrow of each direction near the origin
  let tip := c.half * 0.16
  for (b, name) in #[((tip, 0.0), "x"), ((0.0, tip), "y")] do
    let q := at_ b
    out := out ++ lines g #[at_ (0, 0), q] s.theme.editor.fg 2 130
    if q.1 > g.sx && q.2 > g.sy + 8 && q.1 + 16 < g.sx + g.side && q.2 + 12 < g.sy + g.side then
      out := out.push (.text (Cad.roundInt (q.1 + 4)).toNat (Cad.roundInt (q.2 - 8)).toNat name 12
        s.theme.editor.fg 600 170)
  return out

/-- What the layer draws over the picture of the active tab's CAD view, in window points. -/
def ops (s : State) (l : Layout) : Array ChromeOp := Id.run do
  let p := s.cur.cad
  if !p.picksSketch then return #[]
  let some d := p.sketch.data? | return #[]
  let some g := RunCad.geom? l p | return #[]
  let some r := RunCad.picturePt? l p | return #[]
  let c := p.camera
  let screenOf := Cad.screenOf d.frame c g
  let unit := Cad.unitOf c g
  -- a drag keeps the sketch current; another edit makes it old
  let alpha := if p.outOfDate && p.sketch.drag?.isNone then 90 else 255
  let fg := s.theme.editor.fg
  -- the entities of the constraint selected are pointed at, not selected
  let ruled := ((p.sketch.rule?.bind (d.constraints[·]?)).map (·.entities)).getD #[]
  let marked (i : Nat) : Option Color :=
    if p.sketch.picked.contains i then some Cad.Mark.selected.color else
    if p.sketch.pointed.contains i || ruled.contains i then some Cad.Mark.pointed.color else none
  let curves := (Array.range d.entities.size).map fun i =>
    (d.curve i (c.half * 4) unit).map screenOf
  let mut bands := #[]
  let mut strokes := #[]
  let mut discs := #[]
  for (e, i) in d.entities.zipIdx do
    let curve := curves[i]!
    if e.kind == .point then
      if let some q := curve[0]? then
        if let some m := marked i then bands := bands ++ disc g q 14 m alpha
        discs := discs ++ disc g q 8 e.state.color alpha
    else
      if let some m := marked i then bands := bands ++ lines g curve m 6 (min alpha 160)
      if e.construction then
        for part in dashed curve do strokes := strokes ++ lines g part e.state.color 1 alpha
      else
        strokes := strokes ++ lines g curve e.state.color (if e.kind == .line then 1 else 2) alpha
  -- the numbers
  let source := (p.text.splitOn "\n").toArray
  let mut texts := #[]
  for (k, t, x, y) in d.numbers c g source do
    let (x, y) := ((Cad.roundInt x).toNat, (Cad.roundInt y).toNat)
    let lit? := if p.sketch.rule? == some k then some Cad.Mark.selected.color else
      if p.sketch.ruleAt? == some k then some Cad.Mark.pointed.color else none
    if let some m := lit? then
      texts := texts.push (.rect (x - min x 3) y (8 * t.length + 6) 17 m 3 90)
    texts := texts.push (.text x y (Screen.safeText t) 12 (d.constraints[k]!).state.color 600 alpha)
  -- what a tool is drawing
  let mut draft := #[]
  -- (a chain goes on from its last end)
  let start := if p.sketch.draft.isEmpty && p.sketch.tool.chains then p.sketch.chain?.toArray
    else p.sketch.draft
  let placed := start ++ p.sketch.pointer?.toArray
  if p.sketch.tool != .select then
    if p.sketch.tool == .draw .circle || p.sketch.tool == .draw .arc then
      if let (some a, some b) := (placed[0]?, placed[1]?) then
        let rad := ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2).sqrt
        let n := Cad.turnSteps rad 6.283185307179586 unit
        let round := (Array.range (n + 1)).map fun k =>
          let t := 6.283185307179586 * k.toFloat / n.toFloat
          screenOf (a.1 + rad * t.cos, a.2 + rad * t.sin)
        draft := draft ++ lines g round fg 1 160
    else if p.sketch.tool == .rectangle then
      if let (some a, some b) := (placed[0]?, placed[1]?) then
        draft := draft ++ lines g (#[a, (b.1, a.2), b, (a.1, b.2), a].map screenOf) fg 1 200
    else if p.sketch.tool == .centreRectangle then
      if let (some o, some b) := (placed[0]?, placed[1]?) then
        let a := (2 * o.1 - b.1, 2 * o.2 - b.2)
        draft := draft ++ lines g (#[a, (b.1, a.2), b, (a.1, b.2), a].map screenOf) fg 1 200
    else if p.sketch.tool == .arc3 then
      let arc? := do Cad.arcCurve (← placed[0]?) (← placed[1]?) (← placed[2]?) unit
      draft := draft ++ lines g ((arc?.getD placed).map screenOf) fg 1 200
    else if p.sketch.tool != .take then
      if p.sketch.tool != .draw .point then
        draft := draft ++ lines g (placed.map screenOf) fg 1 200
    for q in start do draft := draft ++ disc g (screenOf q) 8 fg 255
  -- the list of the constraints
  let mut list := #[]
  if let some (x, y, w, n) := Cad.rowsAt (r.x, r.y, r.w, r.h) d.listed.size then
    for ((k, t, state), row) in d.rows.zipIdx do
      if row ≥ n then break
      let y := y + row * Cad.rowHeight
      let more := d.listed.size - n
      let t := if row + 1 == n && more > 0 then s!"… and {more + 1} more" else t
      let t := if t.length ≤ 34 then t else (t.take 33).copy ++ "…"
      let lit := (d.constraints[k]!).entities
      if p.sketch.rule? == some k then
        list := list.push (.rect x y w Cad.rowHeight Cad.Mark.selected.color 3 110)
      else if p.sketch.ruleAt? == some k || (p.sketch.ruleAt?.isNone && !lit.isEmpty &&
          (lit == p.sketch.pointed || lit == p.sketch.picked)) then
        list := list.push (.rect x y w Cad.rowHeight Cad.Mark.pointed.color 3 60)
      list := (list.push (.rect (x + 4) (y + 6) 7 7 state.color 3 alpha)).push
        (.text (x + 16) (y + 2) (Screen.safeText t) 12 fg 400 alpha)
  -- the part behind the sketch is seen through a veil
  let veil := if p.shownScene?.isNone then #[] else
    let whole (x : Float) : Nat := (Cad.roundInt x).toNat
    #[.rect (whole g.sx) (whole g.sy) (whole g.side) (whole g.side) s.theme.editor.bg 0 150]
  let filled := veil ++ frameOps s g c d ++ fill g c d Cad.SketchState.fixed.color (min alpha 40)
  return filled ++ bands ++ strokes ++ discs ++ texts ++ draft ++ list ++
    SketchBar.ops s r d p.sketch

/-- The masks of the icons that `ops` draws. -/
def masks (s : State) (l : Layout) : Array MaskSpec :=
  let p := s.cur.cad
  if !p.picksSketch then #[] else
  match p.sketch.data?, RunCad.picturePt? l p with
  | some d, some r => SketchBar.masks s r d p.sketch
  | _, _ => #[]

/-- The named targets of the sketch in the active tab: `sketch.<key>` for a button of the row of
tools, `sketch.row:<k>` and `sketch.number:<k>` for the row and the number of the constraint `k`,
`sketch.origin` for the origin of the plane, `sketch.at:<name>` for each point with a name,
and `sketch.on:<name>` for a place in the middle of each other entity with one, two points across.
-/
def targets (s : State) (l : Layout) : Array (String × PxRect) := Id.run do
  let p := s.cur.cad
  if !s.cur.kind.isCad || !p.picksSketch then return #[]
  let some d := p.sketch.data? | return #[]
  let some r := RunCad.picturePt? l p | return #[]
  let some g := RunCad.geom? l p | return #[]
  let mut out := (SketchBar.places r (SketchBar.buttons d p.sketch)).map fun (x, y, b) =>
    (s!"sketch.{b.command.key}", (⟨x, y, SketchBar.size, SketchBar.size⟩ : PxRect))
  let named := (Array.range d.entities.size).filterMap fun i => do
    let e := d.entities[i]!
    guard !e.name.isEmpty
    if e.kind == .point then return (s!"sketch.at:{e.name}", ← d.at? i)
    let c := d.curve i (p.camera.half * 4)
    let (a, b) := (← c[(c.size - 1) / 2]?, ← c[c.size / 2]?)
    return (s!"sketch.on:{e.name}", ((a.1 + b.1) / 2, (a.2 + b.2) / 2))
  -- the constraints: their rows in the list and their numbers in the picture, counted from one
  if let some (x, y, w, n) := Cad.rowsAt (r.x, r.y, r.w, r.h) d.listed.size then
    for (k, row) in d.listed.zipIdx do
      if row < n then
        out := out.push (s!"sketch.row:{k + 1}", ⟨x, y + row * Cad.rowHeight, w, Cad.rowHeight⟩)
  for (k, t, x, y) in d.numbers p.camera g (p.text.splitOn "\n").toArray do
    out := out.push (s!"sketch.number:{k + 1}",
      ⟨(Cad.roundInt x).toNat, (Cad.roundInt y).toNat, 8 * t.length, 16⟩)
  for (n, q) in #[("sketch.origin", ((0.0, 0.0) : Float × Float))] ++ named do
    let (x, y) := Cad.screenOf d.frame p.camera g q
    if x > g.sx + 1 && y > g.sy + 1 && x < g.sx + g.side && y < g.sy + g.side then
      out := out.push (n, ⟨(Cad.roundInt x).toNat - 1, (Cad.roundInt y).toNat - 1, 2, 2⟩)
  return out

end PxSketch

end Ideil.UI
