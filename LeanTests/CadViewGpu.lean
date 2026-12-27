/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Mesh
import IdeilGui.CadGpu
import IdeilGui.Stub
import LeanTests.CadView
import LeanTests.Support.CadParts
import LeanTests.Pass3D

/-!
# The CAD view drawn by the 3D pass, as a user meets it

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.CadViewGpu.run`). A user
opens `samples/PlateWithHoles.lean` with the cursor on its `#cad` line and runs **CAD: Open CAD View
to the Side**. The stand-in CAD worker of `LeanTests.CadView` answers with a recorded scene that has
triangles: the plate of the sample, cut by the tessellator (`CadView.Cad.Mesh.sceneOf`) for the
requested deviation `plateDeviation`, in `tests/fixtures/cadview/meshes/plate.scene`. The GUI's part
of each frame (`IdeilGui.CadGpu.step`) runs on the stub backend, which logs the bytes of the 3D
pass's commands and answers them from its model of the C side's checks. The checks read the commands
back from the log and the composed frame (`PxFrame.screen`):

* the recorded scene is what the tessellator makes of the sample's plate now, and its mesh's size is
  the one that the view counts before it makes the mesh;
* the first frame uploads once and draws with the camera's matrices; the frame shows the
  3D target on the view's square, no line of the edges over it, and asks the worker for no picture;
* a frame with nothing changed sends nothing; a standard view and Fit each send one draw with the
  camera's new matrices, no upload, and ask the worker for nothing;
* an edit: the old mesh is drawn dimmed and the view says it is out of date, until the new scene
  comes; then the old mesh is freed, the new one uploaded, and the view is current again;
* marks: a face selected and an edge pointed at are the runs of that face and that edge in the two
  oranges, sent with one draw and no upload. An edit clears the marks on the dimmed mesh. The
  renderer also dims marks supplied directly with a stale mesh.
* closing the view frees its mesh and its target;
* the fallbacks: a scene without triangles, the pass not available, and a scene past the cap of one
  mesh each show the picture of the CPU with its edges, and say which one they show and why; no
  mesh is ever sent past the cap;
* the view's label says "approximate" and never "exact" or "proved", even when every face and edge
  of the scene carries the `exact` label.

Run `.lake/build/bin/ideil-gui-test` with `IDEIL_RECORD_CAD_MESHES=1` and
`IDEIL_TEST_UNITS=LeanTests.CadViewGpu.run` to record the scene again before the checks.

## References

* `docs/design/cad-view.md`: the CAD view, "The 3D pass".
-/

namespace LeanTests.CadViewGpu

open Ideil.Core Ideil.Term Ideil.UI
open IdeilGui IdeilGui.Pass3D IdeilGui.Pass3DCamera
open LeanTests.CadView (Worker opened pump settle pane? frame shows edgeLines sampleText)
open LeanTests.Support (Check cmd evs)

/-! ## The recorded scene -/

open LeanTests.Support.CadParts (plate)

/-- The deviation requested of the tessellator for the recorded scene. -/
def plateDeviation : Float := 0.05

/-- The file of the recorded scene. -/
def platePath : System.FilePath := "tests" / "fixtures" / "cadview" / "meshes" / "plate.scene"

/-- The scene that the tessellator makes of the plate now, encoded, or leancad's reason. -/
def plateNow : Except String ByteArray := do
  let b ← (LeanKernel.Brep.make plate).mapError (·.why)
  return CadView.Scene.encode (CadView.Cad.Mesh.sceneOf b plateDeviation)

/-- The scene `b` with every face and edge labelled `exact`. -/
def allExact (b : ByteArray) : Option ByteArray := do
  let s ← (CadView.Scene.decode b).toOption
  return CadView.Scene.encode { s with
    faces := s.faces.map ({ · with label := .exact }),
    edges := s.edges.map ({ · with label := .exact }) }

/-! ## The 3D pass's commands -/

/-- The commands of the `3d` lines of the stub's log from line `n` on, read back from their
bytes. -/
def sentFrom (r : Stub.Rec) (n : Nat) : IO (Array Pass3D.Cmd) := do
  let ls := (← r.log.get).extract n (← r.log.get).size
  return ls.foldl (fun (acc : Array Pass3D.Cmd) (l : String) =>
    if l.startsWith "3d " && !l.startsWith "3d target" then
      acc ++ ((LeanTests.Pass3D.unhex (l.drop 3).toString).bind Pass3D.decode).getD #[]
    else acc) #[]

/-- The draws among `cs`. -/
def draws (cs : Array Pass3D.Cmd) : Array Draw := cs.filterMap fun | .draw d => some d | _ => none

/-- The ids of the uploads among `cs`. -/
def uploads (cs : Array Pass3D.Cmd) : Array UInt32 := LeanTests.Pass3D.uploads cs

/-- The ids of the frees among `cs`. -/
def frees (cs : Array Pass3D.Cmd) : Array UInt32 := LeanTests.Pass3D.frees cs

/-- A stub backend at 200 percent, as the window of `LeanTests.CadView.start`. -/
def newStub : IO Stub.Rec := do
  let r ← Stub.new 80 24
  r.dpiRef.set 200
  return r

/-- The GUI's part of a frame of `s` on the stub `r`: the state after it, what is kept, and the
3D commands it sent. -/
def gpuFrame (r : Stub.Rec) (held : CadGpu.Held) (s : State) :
    IO (State × CadGpu.Held × Array Pass3D.Cmd) := do
  let n := (← r.log.get).size
  -- every open tab has its identity before a frame, as the shell's poll gives it
  let s := s.withUids
  let (s, held) ← CadGpu.step (Stub.backend r) held s (layout s)
  return (s, held, ← sentFrom r n)

/-- The matrices of a draw of the view of `s` with its camera now, at 200 percent. -/
def wantMatrices (s : State) : Option (Vector UInt32 16 × Vector UInt32 9) := do
  let v ← (PxCad.gpuViews s).find? (·.src.toString.endsWith "PlateWithHoles.lean")
  let side := min CadGpu.maxSide (v.side * 2)
  let bx := v.scene.scene.box
  let b3 : Bounds := ⟨⟨bx.lo.x, bx.lo.y, bx.lo.z⟩, ⟨bx.hi.x, bx.hi.y, bx.hi.z⟩⟩
  return (CadGpu.cameraOf v.camera).matrices b3 side side

/-- True when `d` carries the matrices of the camera of `s`. -/
def drawsCamera (s : State) (d : Draw) : Bool := wantMatrices s == some (d.clip, d.normal)

/-- The view's words: its label, its status and the worker's words. -/
def words (s : State) : List String :=
  match pane? s with
  | some p => [RunCad.labelText p, RunCad.statusText p] ++ (RunCad.workerText? p).toList
  | none => []

/-- True if `t` holds `w`. -/
def has (t w : String) : Bool := (t.splitOn w).length > 1

/-- The 3D target's quads in the composed frame of `s`. -/
def targetQuads (s : State) : Array ImageDraw :=
  (frame s).images.filter (·.key.startsWith "cad 3d view ")

/-- The view opened on the sample with the scene `bytes` answered by a new stand-in. -/
def openedWith (bytes : ByteArray) : IO (Worker × Shell) := do
  let w ← Worker.new
  w.scene?.set (some bytes)
  return (w, ← opened w)

/-! ## The checks -/

/-- The recorded scene against the tessellator, and the size of its mesh. -/
def recorded (check : Check) (bytes : ByteArray) : IO Unit := do
  match plateNow with
  | .error e => check "cad view gpu: the sample's plate has a boundary" false e
  | .ok now =>
    check "cad view gpu: the recorded scene is what the tessellator makes of the sample's plate"
      (now == bytes) s!"{now.size} bytes now, {bytes.size} recorded"
  match CadView.Scene.decode bytes with
  | .error e => check "cad view gpu: the recorded scene decodes" false e.text
  | .ok sc =>
    let sh := App.Cad.shapeOf sc
    check "cad view gpu: the recorded scene has triangles and edges, and states its deviation"
      (sh.hasTriangles && !sh.edges.isEmpty && sh.deviation > 0 && sh.deviation ≤ plateDeviation)
      s!"{sh.tris.size / 3} triangles, deviation {sh.deviation}"
    check "cad view gpu: the size the view counts is the size of the mesh it makes"
      (sh.meshBytes == (CadGpu.meshOf sh).byteSize) s!"{sh.meshBytes} {(CadGpu.meshOf sh).byteSize}"

/-- The first frames, the camera, an edit and the close. -/
def drawn (check : Check) (bytes : ByteArray) : IO Unit := do
  let (w, sh) ← openedWith bytes
  let r ← newStub
  let s0 := sh.st.withUids
  let why := match pane? s0 with
    | some p => s!"gui {s0.isGui} cad {s0.cur.kind.isCad} uid {s0.cur.uid} wanted {p.gpuWanted} \
        geom {(RunCad.geom? (layout s0) p).isSome} mode normal {s0.mode == .normal}"
    | none => "no view"
  check "cad view gpu: the view of a scene with triangles is one that the 3D pass draws"
    ((PxCad.gpuViews s0).size == 1) why
  let (s, held, c1) ← gpuFrame r {} sh.st
  let ds := draws c1
  check "cad view gpu: the first frame uploads once and draws with the camera's matrices"
    ((uploads c1).size == 1 && frees c1 == #[] && ds.size == 1 && ds.all (drawsCamera s))
    s!"{c1.size} commands, {(uploads c1).size} uploads, {ds.size} draws"
  let sh := { sh with st := s }
  let scr := frame s
  let p? := pane? s
  check "cad view gpu: the frame shows the 3D target on the view's square, and no picture"
    ((targetQuads s).size == 1 && scr.images.size == 1 && (targetQuads s).all (·.pt) &&
      p?.any (·.picture.isNone)) s!"{reprStr (scr.images.map (·.key))}"
  check "cad view gpu: no line of the edges is drawn over the 3D pass"
    ((edgeLines scr).isEmpty && (edgeLines scr PxCad.staleAlpha).isEmpty &&
      p?.any (·.overlay.lines.isEmpty)) s!"{(edgeLines scr).size}"
  let sh ← pump sh
  check "cad view gpu: the worker is asked for no picture while the 3D pass draws"
    ((← w.pictures.get) == 0 && (pane? sh.st).any (·.next?.isNone)) s!"{← w.pictures.get}"
  check "cad view gpu: the view says that the 3D pass draws it, and that it is approximate"
    (shows scr "Approximate:" && (words s).any (has · "drawn by the GPU's 3D pass")) s!"{words s}"
  -- nothing changed: nothing is sent
  let (s, held, c2) ← gpuFrame r held sh.st
  check "cad view gpu: a frame with nothing changed sends nothing" c2.isEmpty s!"{c2.size}"
  -- a menu and a list over the view: the picture stays below them
  for (what, c) in [("a menu", Command.contextMenu), ("a list", .palette)] do
    let over := settle (Command.run c s).1
    let (over, held', cs) ← gpuFrame r held over
    check s!"cad view gpu: {what} over the view leaves the picture and sends nothing"
      (over.overlay.isSome && cs.isEmpty && (targetQuads over).size == 1 &&
        (frame over).images.size == 1 && held'.views.size == held.views.size)
      s!"{over.overlay.isSome} {cs.size} {(targetQuads over).size}"
  -- a standard view: one draw with the new matrices
  let s := settle (s.cadAct (.view .top)).1
  let (s, held, c3) ← gpuFrame r held s
  check "cad view gpu: a standard view sends one draw with the camera's new matrices, no upload"
    (c3.size == 1 && (draws c3).all (drawsCamera s) && (draws c3).size == 1 &&
      draws c3 != ds) s!"{c3.size}"
  -- the camera moved away from its fit (as an orbit leaves it), then Fit
  let s := s.modifyCad LeanTests.CadView.samplePath fun p =>
    { p with camera := { p.camera with half := p.camera.half * 3 } }
  let (s, held, c4) ← gpuFrame r held s
  let s := settle (s.cadAct .fit).1
  let (s, held, c5) ← gpuFrame r held s
  check "cad view gpu: Fit sends one draw with the camera's matrices, no upload"
    (c4.size == 1 && c5.size == 1 && (draws c5).all (drawsCamera s) && draws c5 == draws c3)
    s!"{c4.size} {c5.size}"
  let sh ← pump { sh with st := s }
  check "cad view gpu: a camera change asks the worker for nothing"
    ((← w.pictures.get) == 0 && (← w.versions.get) == #[1]) s!"{← w.versions.get}"
  -- an edit: the old mesh stays, dimmed and out of date, until the new scene
  let edit (s : State) (t : String) : State :=
    s.swapped.modifyDoc (·.withText (Buffer.ofString t)) |>.swapped
  let edited := edit sh.st ((← sampleText) ++ "\n-- an edit\n")
  let s := settle (evs edited [.tick 1000, .tick 1400]).1
  let (s, held, c6) ← gpuFrame r held s
  let clear := ThemePalette.wordIn (Palette.ofTheme s.theme) s.theme.editor.bg
    ThemePalette.defaultBg
  check "cad view gpu: after an edit the old mesh is drawn dimmed, not uploaded again"
    (c6.size == 1 && (draws c6).all (·.style.face == CadGpu.dim CadGpu.faceColor (clear ||| 0xFF)))
    s!"{c6.size} {(draws c6).map (·.style.face)}"
  check "cad view gpu: after an edit the view says it is out of date, never current"
    ((pane? s).any (·.outOfDate) && shows (frame s) Cad.Pane.beforeText &&
      (targetQuads s).size == 1)
    s!"{words s}"
  let old := uploads c1
  let sh ← pump { sh with st := s }
  let (s, held, c7) ← gpuFrame r held sh.st
  check "cad view gpu: the new scene frees the old mesh, uploads the new one and draws it current"
    (frees c7 == old && (uploads c7).size == 1 && uploads c7 != old && (draws c7).size == 1 &&
      (draws c7).all (·.style.face == CadGpu.faceColor) && (pane? s).any (!·.outOfDate) &&
      !shows (frame s) Cad.Pane.beforeText)
    s!"frees {frees c7} uploads {uploads c7} old {old}"
  let model ← r.gpuRef.get
  check "cad view gpu: the GPU holds one mesh" (model.meshes.size == 1) s!"{model.meshes.size}"
  -- closing the view frees its mesh and its target
  let s := settle (cmd s .closeTab).1
  let (_, held, c8) ← gpuFrame r held s
  let model ← r.gpuRef.get
  check "cad view gpu: closing the view frees its mesh and its 3D target"
    ((frees c8).size == 1 && model.meshes.isEmpty && (← r.targetRef.get).isEmpty &&
      held.views.isEmpty && (pane? s).isNone) s!"{frees c8} {model.meshes.size}"
  App.Cad.closeAll sh

/-- The marked parts of a view: runs of the scene's mesh in the colors of the marks. -/
def marked (check : Check) (bytes : ByteArray) : IO Unit := do
  let (_, sh) ← openedWith bytes
  let r ← newStub
  let (s, held, _) ← gpuFrame r {} sh.st
  let some sc := (pane? s).bind (·.meshScene?) | check "cad view marks: a scene" false ""
  let sel (s : State) (f : Cad.Selection → Cad.Selection) : State :=
    s.modifyCad LeanTests.CadView.samplePath fun p => { p with sel := f p.sel }
  let face := sc.scene.faces[2]!
  let edge := sc.scene.edgeParts[3]!
  let orange : UInt32 := 0xD0500000 ||| markFloor
  let light : UInt32 := 0xDB7428FF
  let fs : Array Span := #[⟨face.firstTri.toUInt32, face.triCount.toUInt32, orange⟩]
  let es : Array Span := #[⟨edge.firstSeg.toUInt32, edge.segCount.toUInt32, light⟩]
  let s := s.cadSelect LeanTests.CadView.samplePath (.face 2) false
  let s := sel s ({ · with pointed := some (.edge 3) })
  let (s, held, c1) ← gpuFrame r held s
  check "cad view marks: a face selected and an edge pointed at cost one draw, no upload"
    (c1.size == 1 && (draws c1).size == 1) s!"{c1.size}"
  check "cad view marks: the draw marks the face's triangles and the edge's segments"
    (face.triCount > 0 && edge.segCount > 0 &&
      (draws c1).all fun d => d.faces == fs && d.edges == es)
    s!"{repr ((draws c1).map fun d => (d.faces, d.edges))}"
  let (s, held, c2) ← gpuFrame r held s
  check "cad view marks: a frame whose marks did not change sends nothing" c2.isEmpty s!"{c2.size}"
  let some marked := PxCad.gpuGroup s (layout s)
    | check "cad view marks: a marked view" false ""
  -- The edit clears both the pick and the hover before the worker takes the new text.
  let edited := s.swapped.modifyDoc (·.withText (Buffer.ofString "-- another text\n")) |>.swapped
  let waiting := (evs edited [.tick 1000]).1
  let cleared (p : Cad.Pane) := p.showsBefore && p.sel.picked.isEmpty &&
    p.sel.shown.isEmpty && p.sel.pointed.isNone && p.sel.marks.isEmpty
  check "cad view marks: the edit clears the selection and hover immediately"
    ((pane? s).any (fun p => p.sel.picked.size == 1 && p.sel.pointed == some (.edge 3)) &&
      (pane? waiting).any (fun p => p.dueAt.isSome && cleared p)) ""
  let old := settle (evs waiting [.tick 1400]).1
  let clear := ThemePalette.wordIn (Palette.ofTheme s.theme) s.theme.editor.bg
    ThemePalette.defaultBg
  let (old, held, stale) ← gpuFrame r held old
  check "cad view marks: the old mesh draws once, dimmed and without marks"
    ((pane? old).any (fun p => cleared p && p.version != sc.version &&
        p.meshScene?.any (·.id == sc.id)) &&
      shows (frame old) Cad.Pane.beforeText && stale.size == 1 && (uploads stale).isEmpty &&
      (draws stale).size == 1 && (draws stale).all fun d =>
        d.style.face == CadGpu.dim CadGpu.faceColor clear && d.faces.isEmpty && d.edges.isEmpty)
    s!"{words old} {repr ((draws stale).map fun d => (d.style.face, d.faces, d.edges))}"
  -- Supply stale marks directly to the renderer, independently of the editor's selection.
  let n := (← r.log.get).size
  let (_, held) ← CadGpu.drawView (Stub.backend r) held { marked with stale := true }
    (Palette.ofTheme s.theme) 200
  let c3 ← sentFrom r n
  check "cad view marks: out of date, the marks are halfway to the background"
    (c3.size == 1 && (draws c3).size == 1 && (uploads c3).isEmpty && (draws c3).all fun d =>
      d.faces.map (·.color) == #[CadGpu.dim orange clear] &&
      d.edges.map (·.color) == #[CadGpu.dim light clear])
    s!"{repr ((draws c3).map fun d => (d.faces, d.edges))}"
  -- two parts next to each other in one color are one run; no marks, no runs
  let a := sc.scene.faces[0]!
  let b := sc.scene.faces[1]!
  let s := sel s ({ · with shown := #[.face 1, .face 0], pointed := none })
  let (s, held, c4) ← gpuFrame r held s
  check "cad view marks: faces next to each other in the mesh are one run"
    ((draws c4).map (·.faces) ==
      #[#[⟨a.firstTri.toUInt32, (a.triCount + b.triCount).toUInt32, orange⟩]])
    s!"{repr ((draws c4).map (·.faces))}"
  let (s, held, c5) ← gpuFrame r held (sel s ({ · with shown := #[.face 9999] }))
  check "cad view marks: a part that the scene does not have is not marked"
    ((draws c5).size == 1 && (draws c5).all fun d => d.faces.isEmpty && d.edges.isEmpty) ""
  check "cad view marks: nothing is said to be left out" (held.views.all (!·.marksCut) &&
    !(words s).any (has · "Not all marked parts")) s!"{words s}"
  -- a scene with more marked faces, none next to another, than a draw takes
  let one := { sc.scene.faces[0]! with firstTri := 0, triCount := 1 }
  let faces := (Array.range (maxSpans + 1)).map fun i => { one with firstTri := 2 * i }
  let tris := (Array.replicate (2 * (maxSpans + 1)) (sc.scene.tris.extract 0 3)).flatten
  let wide := s.modifyCad LeanTests.CadView.samplePath fun p => { p with
    scene := p.scene.map fun d => { d with id := d.id + 1, scene := { d.scene with faces, tris } }
    sel := { p.sel with shown := (Array.range faces.size).map .face } }
  let (wide, _, c6) ← gpuFrame r held wide
  check "cad view marks: with more marks than a draw takes, the view draws and says so"
    ((draws c6).any (·.faces.size == maxSpans) && (targetQuads wide).size == 1 &&
      (words wide).any (has · "Not all marked parts are shown.")) s!"{words wide}"
  let many := (Array.range (maxSpans + 5)).map fun i => (3 * i, 1, orange)
  let (spans, cut) := CadGpu.spansOf many
  check "cad view marks: past the most runs the first are kept, and it is known"
    (spans.size == maxSpans && cut && !(CadGpu.spansOf (many.extract 0 maxSpans)).2 &&
      spansFit spans (3 * (maxSpans + 5))) s!"{spans.size} {cut}"
  App.Cad.closeAll sh

/-- The picture of the CPU with its edges, and the view's words, after the fallback `why`. -/
def fellBack (check : Check) (what : String) (w : Worker) (s : State) (because : String) :
    IO Unit := do
  let scr := frame s
  check s!"cad view gpu: {what}: the picture of the CPU with its edges, no 3D target"
    ((← w.pictures.get) ≥ 1 && (targetQuads s).isEmpty && scr.images.size == 1 &&
      !(edgeLines scr).isEmpty) s!"{← w.pictures.get} pictures, {(edgeLines scr).size} lines"
  check s!"cad view gpu: {what}: the view says why"
    ((words s).any (has · because) && (words s).any (has · "the picture")) s!"{words s}"

/-- The fallbacks: no triangles, the pass not available, past the cap. -/
def fallbacks (check : Check) (bytes : ByteArray) : IO Unit := do
  -- no triangles: the block's edges of `LeanTests.CadView`
  let w ← Worker.new
  let sh ← opened w
  let r ← newStub
  let (s, _, c) ← gpuFrame r {} sh.st
  check "cad view gpu: a scene without triangles sends nothing to the 3D pass"
    (c.isEmpty && (← r.targetRef.get).isEmpty) s!"{c.size}"
  fellBack check "no triangles" w s "the picture and its edges"
  App.Cad.closeAll sh
  -- the pass not available
  let (w, sh) ← openedWith bytes
  let r ← newStub
  r.gpuRef.modify ({ · with ready := false })
  let (s, held, c1) ← gpuFrame r {} sh.st
  let sh ← pump { sh with st := s }
  let (s, _, c) ← gpuFrame r held sh.st
  check "cad view gpu: without the pass nothing is uploaded" (uploads (c1 ++ c)).isEmpty ""
  fellBack check "the pass not available" w s "not available"
  App.Cad.closeAll sh
  -- past the cap of one mesh: never sent, the picture of the CPU and a plain message
  let (w, sh) ← openedWith bytes
  let r ← newStub
  let store : MaskStore.Store :=
    { maxEntries := 8, maxBytes := 1048576, maxOne := 4096, maxKey := 255 }
  let small : CadGpu.Held := { meshes := { store } }
  let (s, held, c1) ← gpuFrame r small sh.st
  let sh ← pump { sh with st := s }
  let (s, _, c2) ← gpuFrame r held sh.st
  check "cad view gpu: a scene past the cap of one mesh is never sent"
    ((uploads (c1 ++ c2)).isEmpty && (draws (c1 ++ c2)).isEmpty) s!"{c1.size} {c2.size}"
  fellBack check "past the cap" w s "that the GPU holds for one view"
  App.Cad.closeAll sh

/-- The label: approximate, even when every face and edge says `exact`. -/
def labels (check : Check) (bytes : ByteArray) : IO Unit := do
  let some exact := allExact bytes | check "cad view gpu: the scene labelled exact" false ""
  let (_, sh) ← openedWith exact
  let r ← newStub
  let (s, _, c) ← gpuFrame r {} sh.st
  let ws := words s
  check "cad view gpu: a scene whose faces and edges say exact is drawn by the 3D pass"
    ((uploads c).size == 1 && (targetQuads s).size == 1) s!"{c.size}"
  check "cad view gpu: its label says approximate, and nothing says exact or proved"
    (shows (frame s) "Approximate:" && !ws.isEmpty &&
      !ws.any fun t => has t "exact" || has t "Exact" || has t "proved" || has t "Proved") s!"{ws}"
  check "cad view gpu: the stated deviation is called derived with one assumed step"
    (ws.any (has · "derived with one assumed step")) s!"{ws}"
  if let some p := pane? s then
    let rows := fun w =>
      let lines := (RunCad.infoLines p w).filter fun l => l.2 == 2
      " ".intercalate (lines.toList.map Prod.fst)
    let claim := "Mesh bound derived with one assumed step (within 2.40958e-2"
    check "cad view gpu: the visible mesh bound never loses its assumption or a digit"
      (has (rows 80) claim && (List.range 128).all fun w =>
        let text := rows w
        !has text "2." || has text claim) (rows 40)
  App.Cad.closeAll sh

/-- A missing face must keep its warning, and a truncated scene must never reach the GPU. -/
def incomplete (check : Check) (bytes : ByteArray) : IO Unit := do
  let .ok sc := CadView.Scene.decode bytes | check "cad view gpu: load the plate" false ""
  let note := "A face of kind cylinder has no triangles."
  let sc := { sc with
    message := note, deviation := 0, faces := sc.faces.modify 0 ({ · with triangles := #[] }) }
  let (w, sh) ← openedWith (CadView.Scene.encode sc)
  let r ← newStub
  let (s, held, c) ← gpuFrame r {} sh.st
  check "cad view gpu: a missing face is reported with the triangles that are drawn"
    ((draws c).size == 1 && shows (frame s) note) s!"{words s}"
  -- A scene with no triangles replaces the one drawn by the GPU.
  w.scene?.set none
  let text := (← sampleText) ++ "\n-- updated plate\n"
  let edited := s.swapped.modifyDoc (·.withText (Buffer.ofString text)) |>.swapped
  let s := settle (evs edited [.tick 1000, .tick 1400]).1
  let sh ← pump { sh with st := s }
  let (s, _, cs) ← gpuFrame r held sh.st
  check "cad view gpu: returning to the CPU releases the mesh and the target"
    (frees cs == uploads c && (← r.targetRef.get).isEmpty && (targetQuads s).isEmpty &&
      (pane? s).any (·.shownPicture?.isSome)) s!"{words s}"
  App.Cad.closeAll sh
  let (_, sh) ← openedWith (bytes.extract 0 (bytes.size - 1))
  let (s, _, c) ← gpuFrame r {} sh.st
  check "cad view gpu: the decoder refuses a truncated scene before upload"
    ((words s).any (has · "scene is refused") && c.isEmpty && (targetQuads s).isEmpty)
    s!"{words s}"
  App.Cad.closeAll sh

-- Hold an actual answer outside the reducer while the session is replaced. The CPU refines
-- a preview. Metal keeps drawing its old mesh while an edit asks for the next scene.
private def pendingAnswer (sh : Shell) (metal : Bool) : IO (Shell × Event) := do
  let mut sh := sh
  if metal then
    let text := (← sampleText) ++ "\n-- edit\n"
    let s := sh.st.swapped.modifyDoc (·.withText (Buffer.ofString text)) |>.swapped
    sh := { sh with st := settle (evs s [.tick 1000, .tick 1400]).1 }
  else
    sh ← pump { sh with st := (cmd sh.st .cadTop).1 } true
  for _ in [0:1000] do
    sh ← App.Cad.sync sh
    if let some job := sh.jobs[0]? then
      let .ok e ← IO.wait job | throw (IO.userError "CAD answer missing")
      sh := { sh with jobs := #[] }
      match e with
      | .app (.cadListed ..) => sh := { sh with st := settle (update sh.st e).1 }
      | .app (.cadSceneRead ..) => if metal then return (sh, e)
      | .app (.cadPictured _ _ _ pic) => if pic.size > Cad.previewSize then return (sh, e)
      | _ => break
    else IO.sleep 2
  throw (IO.userError "Expected a pending CAD answer")

private def blank (s : State) : Bool :=
  let p := s.cur.cad
  let scr := frame s
  p.scene.isNone && p.picture.isNone && p.gpu.isNone && p.overlay.lines.isEmpty &&
    scr.images.isEmpty && (edgeLines scr).isEmpty && (edgeLines scr PxCad.staleAlpha).isEmpty

private def replacement (check : Check) (bytes : ByteArray) (metal busy : Bool) : IO Unit := do
  let name := s!"CAD replacement (Metal {metal}, busy {busy})"
  let w ← Worker.new
  if metal then w.scene?.set (some bytes)
  let sh ← opened w
  let r ← newStub
  let (st, held, sent) ← gpuFrame r {} sh.st
  let sh := { sh with st }
  let (sh, late) ← if busy then do
      let (sh, e) ← pendingAnswer sh metal
      pure (sh, some e)
    else pure (sh, none)
  let before := sh.st.cur.cad
  check (name ++ " starts populated") ((frame sh.st).images.size == 1 &&
    before.asking.isSome == busy && before.gpuShown?.isSome == metal) ""
  -- A refusal during a request also invalidates the drawing, even without a session change.
  if let some n := before.asking then
    if let some ask := before.next? then
      let e := Event.app (.cadFailed before.src before.sid n ask "restricted" true)
      check (name ++ " request refused") (blank (update sh.st e).1) ""
  App.Cad.closeAll sh
  let denied ← Worker.new
  let sh ← App.Cad.sync { sh with cadOpen? := some (LeanTests.CadView.opener denied true) }
  let (s, held, release) ← gpuFrame r held sh.st
  check (name ++ " clears the first replacement frame and releases resources")
    (s.cur.cad.sid != before.sid && blank s && frees release == uploads sent &&
      (draws release).isEmpty && held.views.isEmpty && (← r.gpuRef.get).meshes.isEmpty &&
      (← r.targetRef.get).isEmpty) ""
  let sh ← pump { sh with st := s }
  let sh ← syncImageProbes sh
  if let some pic := before.picture then
    check (name ++ " drops the cached picture") (← ImageStore.find? pic.key).isNone ""
  let s := late.elim sh.st fun e => settle (update sh.st e).1
  let p := s.cur.cad
  check (name ++ " no geometry or navigation after refusal or a late answer")
    (p.restricted.isSome && (← denied.starts.get) == 0 && p.next?.isNone &&
      shows (frame s) "Restricted Mode" && blank s &&
      (cmd s .cadRight).1.cur.cad.camera == p.camera) ""
  App.Cad.closeAll sh
  let sh ← pump { sh with
    st := (cmd s .cadRefresh).1, cadOpen? := some (LeanTests.CadView.opener w) }
  let (s, _, _) ← gpuFrame r held sh.st
  check (name ++ " Refresh recovers under trust") (s.cur.cad.restricted.isNone &&
    s.cur.cad.gpuShown?.isSome == metal && (frame s).images.size == 1) ""
  App.Cad.closeAll sh

-- Close only the refused session through Stop Trusting, with another CAD view in front.
private def trustChange (check : Check) : IO Unit := do
  let denied ← IO.mkRef false
  let first ← Worker.new
  let second ← Worker.new
  let sample := LeanTests.CadView.samplePath
  let other : System.FilePath := "Allowed/Part.lean"
  let openFor : App.CadOpener := fun src v text readAt? => do
    let gate (_ : Option Ideil.Core.TextOrigin) := do
      if src == sample && (← denied.get) then throw (IO.userError "Restricted Mode")
      LeanTests.Support.permit .engine
    let session ← Ideil.Project.CadWorker.Session.openFor src v text readAt? gate
    let w := if src == sample then first else second
    return { session with start := fun _ => w.start }
  let initial := LeanTests.CadView.start (← sampleText)
  let part := { initial.cur with uid := 0, doc := { initial.cur.doc with path := other } }
  let initial := ({ initial with docs := initial.docs.push part } : State).withUids
  let st := settle (cmd initial .cadViewSide).1
  let sh ← pump { st, cadOpen? := some openFor }
  let otherDoc := (cmd sh.st.swapped .nextTab).1
  let sh ← pump { sh with st := settle (cmd otherDoc .cadViewSide).1 }
  let sid := sh.st.cur.cad.sid
  check "cad view: two populated sessions"
    (sh.st.activeCadView? == some other && sh.cadLive.size == 2 &&
      (sh.st.allDocs.filter (·.cad.picture.isSome)).size == 2) ""
  denied.set true
  let closed ← Ideil.Project.CadWorker.stopRefused
  let sh ← pump sh
  let still := sh.st.cur.cad
  check "cad view: Stop Trusting leaves the other view live"
    (closed == 1 && still.sid == sid && still.picture.isSome && still.restricted.isNone &&
      (← second.starts.get) == 1 && (frame sh.st).images.size == 1) ""
  let s := settle (cmd sh.st .nextTab).1
  check "cad view: a hidden view also loses its drawing when trust ends"
    (s.activeCadView? == some sample && s.cur.cad.restricted.isSome && blank s &&
      (← first.starts.get) == 1) ""
  denied.set false
  let sh ← pump { sh with st := (cmd s .cadRefresh).1 }
  check "cad view: Refresh after granting trust starts the replacement worker"
    (sh.st.cur.cad.restricted.isNone && (frame sh.st).images.size == 1 &&
      (← first.starts.get) == 2 && (← second.starts.get) == 1) ""
  App.Cad.closeAll sh

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := LeanTests.CadView.withSceneFolder check do
  if (← IO.getEnv "IDEIL_RECORD_CAD_MESHES") == some "1" then
    match plateNow with
    | .ok b => IO.FS.writeBinFile platePath b
    | .error e => check "cad view gpu: the recorded scene written again" false e
  let bytes ← try IO.FS.readBinFile platePath catch _ => pure .empty
  check "cad view gpu: the recorded scene is read" (bytes.size > 0) platePath.toString
  if bytes.size == 0 then return
  recorded check bytes
  drawn check bytes
  marked check bytes
  trustChange check
  for metal in [false, true] do
    for busy in [false, true] do replacement check bytes metal busy
  fallbacks check bytes
  labels check bytes
  incomplete check bytes

end LeanTests.CadViewGpu
