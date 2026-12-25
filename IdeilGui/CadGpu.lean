/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Rt.TestHooks
import IdeilGui.Backend
import IdeilGui.Pass3DMeshes
import IdeilGui.Palette
import Ideil.UI.PxCad

/-!
# The CAD views drawn by the 3D pass

Before each frame, the GUI shell gives the 3D pass the CAD views that it is to draw
(`Ideil.UI.PxCad.gpuViews`: the active CAD view of each editor group whose scene has triangles),
and tells each view what the pass did (`Ideil.UI.State.cadGpuNoted`), so that the frame shows the
pass's target or, when the pass refused the scene, the picture of the CPU with the reason. `step`
does this; `Held` is what it keeps from frame to frame.

* **One mesh a scene, uploaded once.** A view's scene is held on the GPU under the key of the view's
  tab and the scene (`meshKey`), through `IdeilGui.Pass3DMeshes`: the first frame of a scene uploads
  its mesh, made from the scene only then (`meshOf`); each later frame sends one draw, with the
  camera's matrices. A frame whose draw would be the view's last draw again, into a target that
  holds it, sends nothing. A camera change thus costs one draw and asks the CAD worker for nothing.
* **The ground.** The picture of the CAD layout has a grid on the plane under the part
  (`groundOf`): a mesh of lines of its own, held under `groundKey` as long as the scene's. It is a
  second draw into the same target. The part is wholly on one side of the plane, so the draws need
  no common depth: seen from above the grid is drawn first, seen from below the part is, and the
  second draw keeps the colors of the first (`Pass3D.Style.clear` with alpha 0).
* **Marks.** The marked parts of a view (`Ideil.UI.PxCad.GpuView.marks`) become runs of the mesh's
  triangles and segments with a color of their own (`marksOf`), which go with the draw: a change of
  the marks costs one draw and never an upload.
* **Freed when no view shows it.** The mesh of a view's earlier scene is let go when the view takes
  a newer one (an edit, another solid), and every mesh and the 3D target of a view are let go when
  its tab closes. Until the newer scene comes, the older one is drawn, dimmed, and the view says it
  is out of date (`Ideil.UI.Cad.Pane.outOfDate`).
* **The target.** Each view draws into a 3D target of its square's pixels (`targetKey`,
  `Backend.pass3dTarget`), at most `maxSide` pixels a side, made again when the square's size
  changes; the frame shows it as a picture of that key.
* **The caps.** `Pass3DMeshes` holds at most `Pass3D.maxMeshes` meshes and `Pass3D.capBytes` bytes,
  each mesh at most `Pass3D.meshMaxBytes` bytes. A frame draws at most two views (one for each
  editor group), whose meshes fit the caps together, so the views of one frame never evict each
  other's meshes. A scene past the cap of one mesh (`Ideil.UI.Cad.Shape.meshBytes`, counted before
  any mesh is made) is never sent: the view shows the picture of the CPU and says how large the
  scene is (`overCapText`).
* **The fallbacks.** The pass not available (no Metal device, or its shaders did not compile), a
  target that cannot be made, or an upload or a draw that the C side refused: the view shows the
  picture of the CPU, with the reason (`unavailableText`, `targetText`, `refusedText`), and the pass
  is not tried again for that scene.

## Main definitions

* `Held`, `step`, `run`.
* `meshKey`, `targetKey`, `meshOf`, `styleOf`, `spansOf`, `marksOf`.
* `groundOf`, `lightDir`.

## References

* `docs/design/cad-view.md`: the CAD view, "The 3D pass".
* `docs/design/pass3d.md`: the 3D pass.
-/

namespace IdeilGui.CadGpu

open Ideil.UI IdeilGui.Pass3D IdeilGui.Pass3DCamera IdeilGui.Pass3DMeshes

/-- The key of the mesh of the scene `scene` (`Ideil.UI.Cad.SceneData.id`) of the CAD view whose tab
is `uid` (`EditorDoc.uid`): a tab closed and opened again is another tab, so a view never takes
another view's mesh. -/
def meshKey (uid scene : Nat) : String := s!"cad {uid} scene {scene}"

/-- The picture key of the 3D target of the CAD view whose tab is `uid`. -/
def targetKey (uid : Nat) : String := s!"cad 3d view {uid}"

/-- The largest side of a 3D target, in pixels: a view's square on the largest screens, at 64 MiB
for the target and as much for its depth. A larger square shows the target scaled up. -/
def maxSide : Nat := 4096

/-- The color of the faces, shaded by the pass. -/
def faceColor : UInt32 := 0xB4C3D2FF

/-- The color of the edges behind a face: alpha 0, so they are not drawn, as CAD views draw a
shaded solid. -/
def hiddenColor : UInt32 := 0

/-- `c` halfway to `to`, each channel, its alpha kept: the colors of a scene that is out of date. -/
def dim (c to : UInt32) : UInt32 :=
  let ch (w : UInt32) (s : UInt32) : UInt32 := (w >>> s) &&& 0xFF
  let mix (s : UInt32) : UInt32 := ((ch c s + ch to s) / 2) <<< s
  mix 24 ||| mix 16 ||| mix 8 ||| (c &&& 0xFF)

/-- The style of a draw of the view `v` with the palette `pal` at `dpi` percent: the editor's
background as the clear color, `faceColor` for the faces, the editor's text color for the edges,
one point wide, and no hidden edges; the faces and the edges halfway to the background while the
scene is out of date. -/
def styleOf (v : PxCad.GpuView) (pal : Array UInt32) (dpi : Nat) : Style :=
  let clear := ThemePalette.wordIn pal v.clear ThemePalette.defaultBg
  let edge := ThemePalette.wordIn pal v.edge ThemePalette.defaultFg
  let (face, edge) := if v.stale then (dim faceColor clear, dim edge clear) else (faceColor, edge)
  { clear := clear ||| 0xFF, face, edge := edge ||| 0xFF, hidden := hiddenColor,
    width := (Float.ofNat (max dpi 100) / 100).toFloat32.toBits }

/-- The box of `b` in the camera's numbers. -/
def boundsOf (b : Cad.Box) : Bounds := ⟨⟨b.lo.x, b.lo.y, b.lo.z⟩, ⟨b.hi.x, b.hi.y, b.hi.z⟩⟩

/-- The direction in the scene from which the light comes: each of the six directions of a block has
a brightness of its own. -/
def lightDir : Vec3 := ⟨0.2, -0.5, 0.84⟩

/-- The distance between two lines of the grid under a part `size` wide: the least of 1, 2 and 5
times a power of ten that is an eighth of it or more. -/
def groundStep (size : Float) : Float :=
  let least := size / 8
  let ten := (10 : Float) ^ (Float.log10 least).floor
  if least ≤ ten then ten else if least ≤ 2 * ten then 2 * ten
  else if least ≤ 5 * ten then 5 * ten else 10 * ten

/-- The box and the lines of the grid under a part in the box `b`: on the plane of its lowest point,
three steps wider than the part on each side, each line at a multiple of the step. `none` for a box
without a size. -/
def groundOf (b : Bounds) : Option (Bounds × Array FloatArray) := do
  let size := max (b.hi.x - b.lo.x) (b.hi.y - b.lo.y)
  let z := b.lo.z
  guard (size > 0 && size.isFinite && z.isFinite && b.lo.x.isFinite && b.lo.y.isFinite)
  let step := groundStep size
  let first (v : Float) : Float := (v / step).floor - 3
  let last (v : Float) : Float := (v / step).ceil + 3
  let (x0, x1, y0, y1) := (first b.lo.x, last b.hi.x, first b.lo.y, last b.hi.y)
  -- (a step below the last digit of the numbers has no lines)
  guard (x1 - x0 < 64 && y1 - y0 < 64 && x0 + 1 > x0 && y0 + 1 > y0)
  let count (a b : Float) : Nat := (b - a).toUInt64.toNat + 1
  let lines := (Array.range (count x0 x1)).map (fun i =>
      let x := (x0 + i.toFloat) * step
      (⟨#[x, y0 * step, z, x, y1 * step, z]⟩ : FloatArray)) ++
    (Array.range (count y0 y1)).map fun i =>
      let y := (y0 + i.toFloat) * step
      ⟨#[x0 * step, y, z, x1 * step, y, z]⟩
  return (⟨⟨x0 * step, y0 * step, z⟩, ⟨x1 * step, y1 * step, z⟩⟩, lines)

/-- The key of the grid under the scene whose mesh has the key `key`. -/
def groundKey (key : String) : String := key ++ " ground"

/-- The color of the grid: the clear color `clear` with a twelfth of the edges' color `edge`. -/
def groundColor (clear edge : UInt32) : UInt32 :=
  let ch (w s : UInt32) : UInt32 := (w >>> s) &&& 0xFF
  let mix (s : UInt32) : UInt32 := ((11 * ch clear s + ch edge s) / 12) <<< s
  mix 24 ||| mix 16 ||| mix 8 ||| 0xFF

/-- The mesh of the scene `s`, its hidden bodies left out (`Ideil.UI.Cad.Shape.drawn`), recentered
on the center of its box (`Pass3D.Mesh.ofTable`). The work
is linear in the scene; `Pass3DMeshes` makes it once, at the upload. -/
def meshOf (s : Ideil.UI.Cad.Shape) : Mesh :=
  let (tris, edges) := s.drawn
  Mesh.ofTable (Bounds.center (boundsOf s.box)) s.verts tris edges

/-- The runs `runs` of a mesh (first, count, color) as the spans of a draw: in the order of the
mesh, runs of one color that follow each other joined, empty runs left out, and a run that starts
inside the one before it left out. With them, whether there were more than `Pass3D.maxSpans`: only
the first of them are then kept. -/
def spansOf (runs : Array (Nat × Nat × UInt32)) : Array Span × Bool := Id.run do
  let mut out : Array Span := #[]
  let mut stop := 0
  for (first, count, color) in (runs.filter (·.2.1 != 0)).qsort (·.1 < ·.1) do
    if first < stop then continue
    match out.back? with
    | some s =>
      if first == stop && s.color == color then
        out := out.pop.push { s with count := s.count + count.toUInt32 }
      else out := out.push ⟨first.toUInt32, count.toUInt32, color⟩
    | none => out := out.push ⟨first.toUInt32, count.toUInt32, color⟩
    stop := first + count
  return (out.extract 0 maxSpans, out.size > maxSpans)

/-- The least brightness, out of 255, of a face in the color of its body: that of an unmarked face.
-/
def bodyFloor : UInt32 := 0x4D

/-- The runs `marks` with those of `runs`, which are in their order and do not meet, where no run of
`marks` lies: the faces of a body in its color around the marked ones. The work is that of sorting
the marks and linear in both. -/
def between (runs marks : Array (Nat × Nat × UInt32)) : Array (Nat × Nat × UInt32) := Id.run do
  if runs.isEmpty then return marks
  let marks := (marks.filter (·.2.1 != 0)).qsort (·.1 < ·.1)
  let mut out := marks
  let mut m := 0
  for (first, count, color) in runs do
    let stop := first + count
    let mut at_ := first
    for k in [m:marks.size] do
      let (a, n, _) := marks[k]!
      if a ≥ stop then break
      if a > at_ then out := out.push (at_, a - at_, color)
      at_ := max at_ (a + n)
      m := k + 1
    if at_ < stop then out := out.push (at_, stop - at_, color)
  return out

/-- The marked parts of the view `v` and the colors of its bodies as the face spans and the edge
spans of its draw, in the colors of `Ideil.UI.Cad.Mark.color`, a face with the least brightness
`Pass3D.markFloor`, halfway to the background while the scene is out of date as the other faces and
edges are (`styleOf`); and whether some marks are left out (`spansOf`). A part that the scene does
not have is left out. The work is that of sorting the marks. -/
def marksOf (v : PxCad.GpuView) (pal : Array UInt32) : Array Span × Array Span × Bool :=
  let color (m : Cad.Mark) : UInt32 :=
    let c := ThemePalette.wordIn pal m.color ThemePalette.defaultFg ||| 0xFF
    if v.stale then dim c (ThemePalette.wordIn pal v.clear ThemePalette.defaultBg) else c
  let sc := v.scene.scene
  let faces := v.marks.filterMap fun
    | (.face i, m) => (sc.drawnFace? i).map fun (first, count) =>
        (first, count, (color m &&& 0xFFFFFF00) ||| markFloor)
    | _ => none
  let edges := v.marks.filterMap fun
    | (.edge i, m) => (sc.drawnEdge? i).map fun (first, count) => (first, count, color m)
    | _ => none
  let bodyColor (c : UInt32) : UInt32 :=
    let c := (c <<< 8) ||| bodyFloor
    if v.stale then dim c (ThemePalette.wordIn pal v.clear ThemePalette.defaultBg) else c
  let runs := sc.bodies.filterMap fun b =>
    if b.visible then some (b.drawTri, b.triCount, bodyColor b.color) else none
  let (fs, cutF) := spansOf (between runs faces)
  let (es, cutE) := spansOf edges
  (fs, es, cutF || cutE)

/-- The camera of the 3D pass for the view's camera `c` (orthographic; its `half` is half the
side of its square, the target's). -/
def cameraOf (c : Cad.Camera) : Camera :=
  { target := ⟨c.target.x, c.target.y, c.target.z⟩, dir := ⟨c.dir.x, c.dir.y, c.dir.z⟩,
    up := ⟨c.up.x, c.up.y, c.up.z⟩, scale := c.half, light? := some lightDir }

/-- Why the view shows the picture of the CPU when the pass is not available. -/
def unavailableText : String :=
  "the GPU's 3D pass is not available here (no Metal device, or its shaders did not compile)"

/-- Why the view shows the picture of the CPU when its 3D target could not be made. -/
def targetText : String := "the GPU could not make the view's 3D target"

/-- Why the view shows the picture of the CPU when the C side refused the scene. -/
def refusedText : String := "the GPU's 3D pass refused the scene's triangles"

/-- Why the view shows the picture of the CPU for a scene of `bytes` bytes, past the cap of one
mesh `cap`. -/
def overCapText (bytes cap : Nat) : String :=
  s!"the scene's triangles and edges take {(bytes + 1048575) / 1048576} MiB, more than the \
  {cap / 1048576} MiB that the GPU holds for one view"

/-- What the GUI keeps of one CAD view that the pass drew: its tab, the key of its mesh, its last
draw and the number of its draws. -/
structure ViewHeld where
  /-- The view's tab (`EditorDoc.uid`). -/
  uid : Nat
  /-- The key of the mesh of its scene, while it has one. -/
  key : Option String := none
  /-- The draws of its last frame sent, while its target holds them. -/
  last : Array Draw := #[]
  /-- The number of its frames drawn. -/
  draws : Nat := 0
  /-- True when its last draw leaves out some marks: there were more than `Pass3D.maxSpans` runs. -/
  marksCut : Bool := false
deriving Inhabited

/-- What the GUI keeps for the 3D pass of the CAD views from frame to frame. -/
structure Held where
  /-- The meshes that the GPU holds (`Pass3DMeshes`). -/
  meshes : Meshes := {}
  /-- The views that the pass drew, while their tabs are open. -/
  views : Array ViewHeld := #[]
deriving Inhabited

/-- The commands `cmds` carried out by `b`, and `meshes` after the C side's answers. -/
def send (b : Backend) (meshes : Meshes) (cmds : Array Pass3D.Cmd) :
    IO (Meshes × Array Answer) := do
  if cmds.isEmpty then return (meshes, #[])
  let codes ← b.pass3d (Pass3D.encode cmds)
  let ans := answers cmds.size codes
  return (meshes.answer cmds ans, ans)

/-- The meshes of the views of `held` that no view shows let go, with their frees sent, and the 3D
targets of the views whose tabs closed: a view whose tab is no longer among `live` (the tabs of the
open CAD views, with the mesh key of the scene each would draw) loses its mesh and its target; a
view whose scene changed loses the mesh of the older one. -/
def releaseStale (b : Backend) (held : Held) (live : Array (Nat × Option String)) : IO Held := do
  let mut meshes := held.meshes
  let mut views := #[]
  let mut frees : Array Pass3D.Cmd := #[]
  for v in held.views do
    let now := live.find? (·.1 == v.uid)
    if let some k := v.key then
      if now.all (·.2 != some k) then
        for k in [k, groundKey k] do
          let (c, m) := meshes.release k
          frees := frees ++ c
          meshes := m
    match now with
    | none => b.pass3dTargetFree (targetKey v.uid)
    | some (_, none) => b.pass3dTargetFree (targetKey v.uid)
    | some (_, some k) =>
      views := views.push (if some k == v.key then v else { v with key := none, last := #[] })
  let (m, _) ← send b meshes frees
  return { meshes := m, views }

/-- The commands `cmds` of one frame of one target, with only the first draw clearing its colors. -/
def overFirst (cmds : Array Pass3D.Cmd) : Array Pass3D.Cmd := Id.run do
  let mut out := #[]
  let mut first := true
  for c in cmds do
    match c with
    | .draw d =>
      out := out.push (.draw (if first then d else
        { d with style := { d.style with clear := d.style.clear &&& 0xFFFFFF00 } }))
      first := false
    | c => out := out.push c
  return out

/-- One view's frame: its target made or kept, its commands sent, the answers read; the report for
the view and what is kept after it. -/
def drawView (b : Backend) (held : Held) (v : PxCad.GpuView) (pal : Array UInt32) (dpi : Nat) :
    IO (Cad.GpuNote × Held) := do
  let note (why : String) : Cad.GpuNote := { scene := v.scene.id, why }
  let key := meshKey v.uid v.scene.id
  if held.meshes.needsMesh key then
    let cap := held.meshes.store.maxOne
    let bytes := v.scene.scene.meshBytes
    if bytes > cap then return (note (overCapText bytes cap), held)
  let tkey := targetKey v.uid
  let side := min maxSide (v.side * dpi / 100)
  let (tid, fresh) ← b.pass3dTarget tkey side side
  if tid == 0 then return (note targetText, held)
  let vh := (held.views.find? (·.uid == v.uid)).getD { uid := v.uid }
  let cam := cameraOf v.camera
  let b3 := boundsOf v.scene.scene.box
  let style := styleOf v pal dpi
  -- the grid of the ground, but not where its plane is seen from its edge
  let slope := v.camera.dir.z / (Cad.V.norm v.camera.dir)
  let ground? := if v.grid && slope.abs > 0.05 then groundOf b3 else none
  let (faces, edges, marksCut) := marksOf v pal
  let mut meshes := held.meshes
  let mut last := vh.last
  let mut draws := vh.draws
  let mut why := ""
  -- twice at most: a draw refused for a mesh that the C side no longer holds uploads it again
  for again in [false, true] do
    let part (m : Meshes) := m.frame key (fun _ => meshOf v.scene.scene) cam b3 tid side side style
      faces edges
    let ground (m : Meshes) := match ground? with
      | none => (#[], m)
      | some (box, lines) =>
        m.frame (groundKey key) (fun _ => Mesh.ofTable box.center .empty #[] lines) cam box tid
          side side { style with edge := groundColor style.clear style.edge }
    let (cmds, m) := if slope < 0 then
        let (c, m) := ground meshes
        let (c', m) := part m
        (c ++ c', m)
      else
        let (c, m) := part meshes
        let (c', m) := ground m
        (c ++ c', m)
    let cmds := overFirst cmds
    let sent := cmds.filterMap fun | .draw d => some d | _ => none
    if !fresh && !sent.isEmpty && sent.size == cmds.size && last == sent then
      meshes := m
      break
    let (m, ans) ← send b m cmds
    meshes := m
    if let some a := meshes.failure? key then
      why := if a == .unavailable then unavailableText else refusedText
      last := #[]
      break
    let id := meshes.idOf key
    let drawn (d : Draw) : Bool := (cmds.zip ans).any fun
      | (.draw d', .done) => d'.mesh == d.mesh
      | _ => false
    -- a grid that the C side refused may leave the target uncleared: the second time is without it
    if (sent.any fun d => some d.mesh == id && drawn d) && (again || sent.all drawn) then
      last := sent
      draws := draws + 1
      break
    last := #[]
  let vh := { vh with key := some key, last, draws, marksCut }
  let views := (held.views.filter (·.uid != v.uid)).push vh
  let held := { held with meshes, views }
  if !why.isEmpty then return (note why, held)
  if last.isEmpty then return (note refusedText, held)
  return ({ scene := v.scene.id, target := tkey, draws, marksCut }, held)

/-- The 3D pass's part of the frame of `st` in the layout `l`, on the backend `b`: the meshes and
targets that no view shows let go, then each view of `PxCad.gpuViews` drawn and its report noted in
the state (`State.cadGpuNoted`). Nothing is done, and nothing is asked of `b`, while no CAD view
was drawn and none is to be drawn. The work of a frame is constant for each view, except at the
upload of a new scene. -/
def step (b : Backend) (held : Held) (st : State) (l : Layout) : IO (State × Held) := do
  let views := PxCad.gpuViews st l
  if views.isEmpty && held.views.isEmpty then return (st, held)
  let live := st.allDocs.filterMap fun d =>
    if d.kind.isCad && d.uid != 0 then
      let p := st.cadDrawn d.cad
      let key := if p.gpuWanted then p.meshScene?.map (meshKey d.uid ·.id) else none
      some (d.uid, key)
    else none
  let mut held ← releaseStale b held live
  if views.isEmpty then return (st, held)
  let mut st := st
  if !(← b.pass3dReady) || (← Ideil.Rt.TestHooks.get .fault) == some "cad-no-metal" then
    for v in views do
      st := st.cadGpuNoted v.src { scene := v.scene.id, why := unavailableText }
    return (st, held)
  let pal := Palette.ofTheme st.theme
  let dpi := max (← b.dpiScale) 1
  for v in views do
    let (n, h) ← drawView b held v pal dpi
    held := h
    st := st.cadGpuNoted v.src n
  return (st, held)

/-- What the window's GUI shell keeps for the 3D pass from frame to frame. -/
initialize heldRef : IO.Ref Held ← IO.mkRef {}

/-- `step` with what the window's GUI shell keeps (`heldRef`). -/
def run (b : Backend) (st : State) (l : Layout) : IO State := do
  let (st, h) ← step b (← heldRef.get) st l
  heldRef.set h
  return st

end IdeilGui.CadGpu
