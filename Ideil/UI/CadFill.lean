/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadPane

/-!
# Marked faces over the picture of the CPU

Without the 3D pass the view shows a picture of the CAD worker, which knows nothing of a selection.
The marked faces are then filled over it: the triangles of the scene are drawn into a grid of depths
over the view's square, and the cells where a marked face is in front become runs
(`Ideil.UI.Cad.Fill`), which the view draws in the colour of the mark.

## Implementation notes

The grid is made on the thread of the GUI, once for each change of the marks, the scene or the
camera. A scene of more than `fillMax` triangles is not filled: its marked faces show by their
edges.

## Main definitions

* `Ideil.UI.Cad.Fill.of`: the runs.
* `Ideil.UI.Cad.Pane.refreshFill`: the runs of a view, made again when something changed.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- The most triangles of a scene whose marked faces are filled. -/
def fillMax : Nat := 200000

/-- The cells of a side of the grid at rest. -/
def fillCells : Nat := 384

/-- The cells of a side while the camera moves. -/
def fillCellsMoving : Nat := 96

/-- The cells of a square grid, `cells` a side over the view of `c`, where a face of `marks` is in
front, as runs. -/
def Fill.of (s : Shape) (scene : Nat) (c : Camera) (marks : Array (Part × Bool)) (cells : Nat) :
    Fill := Id.run do
  let none_ : Fill := { scene, camera := c, marks, cells }
  -- 0: not marked, 1: pointed at, 2: selected
  let mut kind : Array UInt8 := Array.replicate s.faces.size 0
  for (p, strong) in marks do
    if let .face i := p then kind := kind.setIfInBounds i (if strong then 2 else 1)
  if kind.all (· == 0) || cells == 0 then return none_
  let n := Float.ofNat cells
  let g := Pick.Sight.of c 0 0
  let see (p : Vec3) : Vec3 :=
    let q := g.see p
    ⟨(q.x / c.half + 1) * n / 2, (1 - q.y / c.half) * n / 2, q.z⟩
  let mut depth : FloatArray := ⟨Array.replicate (cells * cells) (1 / 0)⟩
  let mut owner : ByteArray := ⟨Array.replicate (cells * cells) 0⟩
  let hair := 1e-6 * V.norm (V.sub s.box.hi s.box.lo)
  let clampCell (x : Float) : Nat := if x ≤ 0 then 0 else min cells x.toUInt64.toNat
  -- the marked faces first, then the others where they are in front of them
  for marked in [true, false] do
    for i in [0:s.faces.size] do
      let k := kind[i]!
      if (k != 0) != marked || !s.faceShown i then continue
      let f := s.faces[i]!
      for t in [f.firstTri:f.firstTri + f.triCount] do
        if 3 * t + 2 ≥ s.tris.size then break
        let (a, b, d) := Pick.corners s t
        let (a, b, d) := (see a, see b, see d)
        let area := (b.x - a.x) * (d.y - a.y) - (b.y - a.y) * (d.x - a.x)
        if !(area.abs > 1e-12) then continue
        -- the cells whose centres can be inside
        let x0 := clampCell ((min a.x (min b.x d.x)) - 0.5).ceil
        let x1 := clampCell ((max a.x (max b.x d.x)) + 0.5).ceil
        let y0 := clampCell ((min a.y (min b.y d.y)) - 0.5).ceil
        let y1 := clampCell ((max a.y (max b.y d.y)) + 0.5).ceil
        for y in [y0:y1] do
          let py := Float.ofNat y + 0.5
          for x in [x0:x1] do
            let px := Float.ofNat x + 0.5
            let wa := ((b.x - px) * (d.y - py) - (b.y - py) * (d.x - px)) / area
            let wb := ((d.x - px) * (a.y - py) - (d.y - py) * (a.x - px)) / area
            let wd := 1 - wa - wb
            if wa < 0 || wb < 0 || wd < 0 then continue
            let z := wa * a.z + wb * b.z + wd * d.z
            let o := y * cells + x
            if marked then
              if z < depth.get! o then
                depth := depth.set! o z
                owner := owner.set! o k
            else if z < depth.get! o - hair then
              owner := owner.set! o 0
  let mut runs := #[]
  for y in [0:cells] do
    let mut start := 0
    let mut last : UInt8 := 0
    for x in [0:cells + 1] do
      let k := if x < cells then owner.get! (y * cells + x) else 0
      if k != last then
        if last != 0 then runs := runs.push (last == 2, y, start, x)
        start := x
        last := k
  return { none_ with runs }

/-- `p` with the marked faces over the picture of the CPU made again when the scene, the camera or
the marks changed; without any while the 3D pass draws the scene. `moving`: the camera moves, so a
coarser grid does. -/
def Pane.refreshFill (p : Pane) (moving : Bool) : Pane :=
  let empty : Pane := if p.sel.fill.scene == 0 then p else
      { p with sel := { p.sel with fill := {} } }
  match p.shownScene? with
  | none => empty
  | some sc =>
    if p.gpuWanted || sc.scene.tris.size > 3 * fillMax then empty else
    let marks := (p.sel.marks.map fun (q, m) => (q, m == .selected)).filter (·.1 matches .face _)
    if marks.isEmpty then empty else
    let camera := { p.camera with half := p.display.2.2 }
    let cells := if moving then fillCellsMoving else fillCells
    let f := p.sel.fill
    if f.scene == sc.id && f.camera == camera && f.marks == marks && f.cells ≥ cells then p else
    { p with sel := { p.sel with fill := .of sc.scene sc.id camera marks cells } }

end Ideil.UI.Cad
