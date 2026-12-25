/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.PxSketch

/-!
# The planes that a form can take, in pixels

While a form that asks for a plane is open, its CAD view shows the three base planes as squares
round the origin, each with its name, and the coordinate axes. The plane under the pointer is
lighter. The plane that the form has shows the two directions that a sketch on it gets, `x` and `y`,
with the distance and the turn of the form: what the arrows show is what the sketch will be.

## References

* `docs/design/sketcher.md`: the statements of a sketch.
-/

namespace Ideil.UI.PxPlanes

open Ideil.Core Ideil.Term

/-- The form that asks for a plane in the view of the active tab. -/
def form? (s : State) : Option Form := do
  let src ← s.cur.kind.cadSrc?
  let f ← s.form?
  guard (f.src == src && f.spec.fields.zipIdx.any fun (d, i) =>
    f.isShown i && (d.kind matches .pick .plane .. | .pick .place ..))
  return f

/-- The frame that the values `vs` of a form give to a sketch in the view `p`: of the first plane
picked, moved and turned. `none` without a plane, and for a face that is not in the picture. -/
def frame? (p : Cad.Pane) (vs : Form.Values) : Option Cad.Frame := do
  let q ← vs.findSome? fun
    | (_, .picks ps) => ps[0]?.filter (·.kind matches .plane | .place)
    | _ => none
  let base ← if q.decl.isEmpty then
      (Cad.BasePlane.all.find? (·.title == q.label)).map (·.frame)
    else do
      let sc ← p.shownScene?
      let names ← q.names[0]?
      sc.scene.faceFrame? (← sc.scene.faces.findIdx? (·.names == names))
  -- (a mirror has a distance only when it asks for one)
  let d := if vs.choice "where" == "on" then 0 else
    (Core.Cad.plainNumber? (vs.text "offset")).getD 0
  return (base.offset d).turned (((vs.choice "turn").toNat?.getD 0 : Nat) : Int)

/-- An arrow of the view `g` from `a` to `b` in space with the name `name` at its end. -/
private def arrow (c : Cad.Camera) (g : Cad.Pane.Geom) (a b : Cad.Vec3) (name : String)
    (color : Color) (thick alpha : Nat) : Array ChromeOp :=
  let at_ (p : Cad.Vec3) : Float × Float := Cad.screenOf { o := p } c g (0, 0)
  let (p, q) := (at_ a, at_ b)
  let (dx, dy) := (q.1 - p.1, q.2 - p.2)
  let far := (dx * dx + dy * dy).sqrt
  -- (an axis along the line of sight is a point)
  if !(far > 6) || !far.isFinite then #[] else
  let (ux, uy) := (dx / far, dy / far)
  let barb (k : Float) : Float × Float := (q.1 - 8 * ux + k * uy, q.2 - 8 * uy - k * ux)
  let out := PxSketch.lines g #[p, q] color thick alpha ++
    PxSketch.lines g #[barb 4, q, barb (-4)] color thick alpha
  let (x, y) := (q.1 + 9 * ux - 4, q.2 + 9 * uy - 8)
  if x < g.sx || y < g.sy || x + 12 > g.sx + g.side || y + 16 > g.sy + g.side then out else
    out.push (.text (Cad.roundInt x).toNat (Cad.roundInt y).toNat name 12 color 600 alpha)

/-- What the planes draw over the picture of the active tab's CAD view, in window points. -/
def ops (s : State) (l : Layout) : Array ChromeOp := Id.run do
  let some f := form? s | return #[]
  let p := s.cur.cad
  let some g := RunCad.geom? l p | return #[]
  let c := p.camera
  let r := p.planeReach
  let fg := s.theme.editor.fg
  let pointed? : Option Cad.BasePlane := do
    if p.sel.pointed.isSome then none
    let (x, y) ← p.sel.pointer?
    let (u, v) := g.toView (.ofNat x) (.ofNat y)
    Cad.planeAt? (c.ray u v) r
  let mut out := #[]
  for b in Cad.BasePlane.all do
    let ps := (b.frame.square r).map fun q => Cad.screenOf { o := q } c g (0, 0)
    if ps.any fun (x, y) => !(x.isFinite && y.isFinite) then continue
    let lit := pointed? == some b
    let color := if lit then Cad.Mark.pointed.color else fg
    out := out ++ PxSketch.fillOf g #[ps] color (if lit then 60 else 16)
    out := out ++ PxSketch.lines g (ps.push ps[0]!) color (if lit then 2 else 1)
      (if lit then 255 else 130)
    -- the name stands in the corner that is left and up in the plane, unless it is seen from its
    -- edge
    if (Cad.V.dot c.dir b.frame.k).abs > 0.05 then
      let (x, y) := Cad.screenOf b.frame c g (-r * 0.86, r * 0.86)
      if x > g.sx + 10 && y > g.sy + 10 && x + 14 < g.sx + g.side && y + 10 < g.sy + g.side then
        out := out.push (.text (Cad.roundInt (x - 9)).toNat (Cad.roundInt (y - 8)).toNat b.title 13
          color 600 230)
  let o : Cad.Vec3 := ⟨0, 0, 0⟩
  let chosen? := frame? p f.values
  if chosen?.isNone then
    for (e, name) in #[((⟨r * 0.4, 0, 0⟩ : Cad.Vec3), "X"), (⟨0, r * 0.4, 0⟩, "Y"),
        (⟨0, 0, r * 0.4⟩, "Z")] do
      out := out ++ arrow c g o e name fg 1 170
  if let some k := chosen? then
    let color := Cad.Mark.selected.color
    let ps := (k.square (r * 0.5)).map fun q => Cad.screenOf { o := q } c g (0, 0)
    if ps.all fun (x, y) => x.isFinite && y.isFinite then
      out := out ++ PxSketch.fillOf g #[ps] color 40 ++
        PxSketch.lines g (ps.push ps[0]!) color 1 200
    out := out ++ arrow c g k.o (k.point (r * 0.5, 0)) "x" color 2 255 ++
      arrow c g k.o (k.point (0, r * 0.5)) "y" color 2 255
  return out

/-- The named targets: `plane.XY`, `plane.XZ` and `plane.YZ`, each a place at which nothing hides
the plane, two points across. -/
def targets (s : State) (l : Layout) : Array (String × PxRect) := Id.run do
  if (form? s).isNone then return #[]
  let p := s.cur.cad
  let some g := RunCad.geom? l p | return #[]
  let r := p.planeReach
  let mut out := #[]
  for b in Cad.BasePlane.all do
    let place? := #[(1.0, 1.0), (1, -1), (-1, 1), (-1, -1)].findSome? fun (a, c) =>
      #[0.9, 0.6].findSome? fun k => do
        let (x, y) := Cad.screenOf b.frame p.camera g (a * k * r, c * k * r)
        guard (x > g.sx + 1 && y > g.sy + 1 && x < g.sx + g.side && y < g.sy + g.side)
        let (u, v) := g.toView x y
        let ray := p.camera.ray u v
        guard (Cad.planeAt? ray r == some b)
        guard ((p.shownScene?.map fun sc => sc.scene.hits p.camera u v 0).all (·.isEmpty))
        return (x, y)
    if let some (x, y) := place? then
      out := out.push (s!"plane.{b.title}",
        (⟨(Cad.roundInt x).toNat - 1, (Cad.roundInt y).toNat - 1, 2, 2⟩ : PxRect))
  return out

end Ideil.UI.PxPlanes
