/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import LeanKernel
import Ideil.UI.App.Cad
import Ideil.UI.EngineBridge.Ops
import Ideil.UI.PxFrame
import LeanTests.CadFit
import LeanTests.Support.Check
import LeanTests.Support.Events
import LeanTests.Support.Fixtures
import LeanTests.Support.Permits
import LeanTests.Support.TempDir

/-!
# The CAD view as a user meets it

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.CadView.run`). A user opens
`samples/PlateWithHoles.lean` in the GUI with the cursor on its `#cad` line and runs **CAD: Open
CAD View to the Side**; the shell's bridge (`Ideil.UI.App.Cad.sync`) talks to a stand-in CAD worker
(`Worker`) through a real session (`Ideil.Project.CadWorker.Session`): the stand-in writes recorded
answers into the session's folder, which the unit holds in a temporary folder and removes at its end
(nothing is written under `HOME`), a picture (a PNG written by leancad's own
writer) and a scene built with `CadView.Scene.encode` (the block of 4 by 2 by 1/2 that bounds the
plate, its twelve edges). The checks read the composed frame (`PxFrame.screen`):

* the picture's quad and one run of lines for each edge at the positions worked out by hand for the
  front, isometric and top views, and the word "approximate" on screen. Top shows the preview
  and replaces it with the refinement. A late answer for another camera is dropped.
* an edit: the view takes the text under its own next version, keeps the picture marked out of
  date, drops an answer for the older version, and shows the new one when it comes;
* a project that changes behind the same text (a module built again, imports that do not count any
  more and count again after a save): the drawing is marked out of date, and the view asks again;
* a tab closed and opened again with another text and the same edit generation (the tab's version
  repeats): the view's version still grows, and the worker lists the new text's solid;
* a switch to another text and back between two ticks of the CAD layout. The new pane gets
  its own worker and displays its picture even when the old worker answers late;
* each refusal: a file that does not match its hash, a name that is not a hash, a picture over the
  session's cap, mismatched frame or visibility marks, a file missing after the re-asks, a PNG whose
  header is not the size asked for (refused before anything decodes it), a folder that trust
  refuses (no worker, no picture);
* labels: a scene whose edges say `exact` still shows only "approximate";
* the view's words without a worker: a solid with no box and no edges, a solid with no range (named
  by its place), a rolled camera, the lines of `#cad` commands, a term on the line after its
  command; a picture over the picture store's bound;
* a `#cad` that failed: the view opened from its line shows no other command's solid and says that
  the command gave none; `]` shows the first solid of the file and `[` the last, and the command
  mended shows its own;
* two views side by side, each with more segments than it draws: the frame fits the op store;
* the built-in engine, through the bridge with a stand-in engine: each text that would reach the
  project's own copy of the CAD view library (an open with an unsaved header, a tab switch, an
  edit, a reload, a re-check) is refused before the engine gets it;
* at the end, closing every session removes the instance folder of the CAD files.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace LeanTests.CadView

open Ideil.Core Ideil.Term Ideil.UI
open Ideil.Project.CadWorker
open Ideil.Engine Ideil.Engine.Protocol
open LeanTests.Support (Check cmd evs)

/-! ## The stand-in worker -/

/-- A fault of the stand-in worker. -/
inductive Fault where
  /-- Every answer as recorded. -/
  | none
  /-- A picture's file whose bytes do not match the hash that the answer names. -/
  | hashMismatch
  /-- A picture's answer that names its file with something other than a hash. -/
  | nonHash
  /-- A picture's file that is never written. -/
  | missing
  /-- A picture's frame of twelve numbers. -/
  | badFrame
  /-- A non-finite coordinate. -/
  | notFinite
  /-- A different roll around the requested axis. -/
  | otherUp
  /-- A frame of another camera. -/
  | otherCamera
  /-- A valid basis with the pixel spacing of another size. -/
  | otherStep
  /-- One mark missing. -/
  | shortMarks
  /-- One extra mark. -/
  | longMarks
  /-- A mark outside the alphabet. -/
  | badMarks
  /-- The hash of another scene. -/
  | otherScene
  /-- Marks from another text. -/
  | otherVersion
  /-- A picture of 256 pixels each way, whatever the size asked. -/
  | wrongSize
  /-- A scene whose edges are labelled exact. -/
  | exactLabels
  deriving BEq, Repr

/-- The stand-in CAD worker: what its engine was given, and its starts. -/
structure Worker where
  /-- Its fault. -/
  fault : Fault
  /-- The newest version and text that its engine was given. -/
  given : IO.Ref (Nat × String)
  /-- Every version given, in order. -/
  versions : IO.Ref (Array Nat)
  /-- How many times it was started. -/
  starts : IO.Ref Nat
  /-- The bytes of the scene it answers, when not the block's (`blockScene`). -/
  scene? : IO.Ref (Option ByteArray)
  /-- How many pictures it was asked for. -/
  pictures : IO.Ref Nat
  /-- Why the imports of its engine do not count, if so (`Session.settingsWarning?`). -/
  refusal? : IO.Ref (Option String)
  /-- True if the project changed since the last look (`Session.changed?`). -/
  changed : IO.Ref Bool

/-- A new stand-in worker with `fault`. -/
def Worker.new (fault : Fault := .none) : IO Worker :=
  return { fault, given := ← IO.mkRef (0, ""), versions := ← IO.mkRef #[],
           starts := ← IO.mkRef 0, scene? := ← IO.mkRef none, pictures := ← IO.mkRef 0,
           refusal? := ← IO.mkRef none, changed := ← IO.mkRef false }

/-- The name in a `#cad` line that stands for a term with an error: its command makes no solid. -/
def misspelt : String := "plat"

/-- The solids that `text` names: one for each line `#cad <name>`, at that line, but for the name
`misspelt`. -/
def solidsOf (text : String) : Array CadSolid :=
  ((text.splitOn "\n").toArray.zipIdx).filterMap fun (l, i) =>
    match (l.splitOn " ").filter (!·.isEmpty) with
    | ["#cad", n] =>
      if n == misspelt then none else
      some { decl := .mkSimple n, range? := some ⟨⟨i, 5⟩, ⟨i, 5 + n.length⟩⟩, result := false }
    | _ => none

/-- The corners of the block from `(0, 0, 0)` to `(4, 2, 1/2)`, corner `i` taking the far side
along the axes of its bits `1`, `2`, `4` (x, y, z). -/
def corner (i : Nat) : Float × Float × Float :=
  (if i &&& 1 == 1 then 4 else 0, if i &&& 2 == 2 then 2 else 0, if i &&& 4 == 4 then 0.5 else 0)

/-- The twelve edges of the block, as pairs of corners. -/
def blockEdges : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  for i in [0:8] do
    for b in [1, 2, 4] do
      if i &&& b == 0 then out := out.push (i, i ||| b)
  return out

/-- The scene of the block: its twelve edges, two points each, labelled `label`. -/
def blockScene (label : CadView.Scene.Label) : CadView.Scene :=
  let edges := blockEdges.zipIdx.map fun ((a, b), k) =>
    let (x0, y0, z0) := corner a
    let (x1, y1, z1) := corner b
    ({ id := k.toUInt32, label, points := ⟨#[x0, y0, z0, x1, y1, z1]⟩ } : CadView.Scene.Edge)
  let s : CadView.Scene :=
    { edges, message := "Edges only, drawn approximately: the faces are not in this scene." }
  { s with box := s.tightBox }

/-- The frame of leancad's picture of the block along `way` with `size` pixels, as
`CadView.Cad.Cast.frame` computes it (the box's middle and half extents along `right` and
`up`). -/
def blockFrame (way : Array UInt64) (size : Nat) : Array Float :=
  let a := way.map Float.ofBits
  let d : Cad.Vec3 := ⟨a[0]!, a[1]!, a[2]!⟩
  let r := Cad.V.unit (Cad.V.cross d ⟨a[3]!, a[4]!, a[5]!⟩)
  let u := Cad.V.cross r d
  let mid : Cad.Vec3 := ⟨2, 1, 0.25⟩
  let reach (v : Cad.Vec3) : Float := 2 * v.x.abs + 1 * v.y.abs + 0.25 * v.z.abs
  let half := max (reach r) (reach u)
  #[r.x, r.y, r.z, u.x, u.y, u.z, d.x, d.y, d.z, Cad.V.dot mid r, Cad.V.dot mid u, half,
    2 * half / size.toFloat]

/-- A PNG of `n` pixels each way as leancad writes its pictures, every pixel opaque. -/
def png (n : Nat) : ByteArray :=
  LeanKernel.Draw.png n n #[(0, 0, 0), (40, 90, 200)] ⟨Array.replicate (n * n) 1⟩

/-- Writes `b` as `<sha>.<ext>` in `dir`, and gives the answer of the stand-in for it. -/
def answerFile (w : Worker) (dir : System.FilePath) (v : Nat) (ext : String) (b : ByteArray)
    (fr : Array Float) (sceneHash : String := "") (marks : String := "") :
    IO (Except String Resp) := do
  let sha := Ideil.Rt.sha256Bytes b
  let fault := if ext == "png" then w.fault else .none
  if fault != .missing && fault != .nonHash then
    IO.FS.writeBinFile (dir / s!"{sha}.{ext}") (if fault == .hashMismatch then b.push 0 else b)
  -- The stale version case writes the same bytes as the missing case. The session must
  -- release the stale file even when its version was refused before the read.
  let sha256 := if fault == .nonHash then "../picture" else sha
  let frame := fr.map Float.toBits
  return .ok (.cadFile { version := v, sha256, bytes := b.size, frame, sceneHash, marks })

/-- The picks that the stand-in gives for the scene `sh`: face `i` is called `plate.f<i>`, and an
edge between two faces that have more than one edge in common can only be picked with the others. -/
def picksIn (sh : Cad.Shape) : Ideil.Core.Cad.PartPicks :=
  let name (i : Nat) : String := s!"\"plate.f{i}\""
  let beside (e : Nat) : Array Nat := (sh.edgeParts.getD e {}).faces.qsort (· < ·)
  let all := Array.range sh.edgeParts.size
  { edges := all.map fun e =>
      let same := all.filter (beside · == beside e)
      let text := s!".edge {" ".intercalate ((beside e).map name).toList}"
      if (beside e).size != 2 then { pick := { why := "it has one face" } }
      else if same.size == 1 then { pick := { text } }
      else { pick := { why := s!"{same.size} edges have these names" }
             group := { text := s!"{text} (count := {same.size})", edges := same } }
    faces := (Array.range sh.faces.size).map fun i =>
      let mine := all.filter fun e => (beside e).contains i
      { pick := { text := s!".face {name i}" }
        around := #[{ text := s!".around {name i} {mine.size}", edges := mine }] } }

/-- The stand-in's engine (it finishes every version at once) and its handle, which answers the
CAD requests from the text it was given. -/
def Worker.start (w : Worker) : IO (Engine × Ideil.Engine.Supervised.Handle) := do
  w.starts.modify (· + 1)
  let eng : Engine := {
    openDoc := fun _ t => w.given.modify fun (v, _) => (v, t)
    update := fun v t => do
      w.given.set (v, t)
      w.versions.modify (·.push v)
    status := do
      return { busy := false, progressLine := none, lastError := none, label := "",
               finished := some (← w.given.get).1 }
    diagnostics := pure #[]
    goalsAt := fun _ => pure none
    waitIdle := fun _ => pure true
    restart := pure ()
    shutdown := pure () }
  let call (req : Req) (_ : Nat) : IO (Except String Resp) := do
    let (gv, text) ← w.given.get
    match req with
    | .cadSolids v => return .ok (.cadSolids v (if v == gv then solidsOf text else #[]))
    | .cadScene v _ dir .. =>
      let label := if w.fault == .exactLabels then .exact else .approximate
      let bytes := (← w.scene?.get).getD (CadView.Scene.encode (blockScene label))
      answerFile w dir v "scene" bytes #[]
    | .cadPicture v _ dir way size hash .. =>
      w.pictures.modify (· + 1)
      let fr := blockFrame way size
      let fr := match w.fault with
        | .badFrame => fr.pop
        | .notFinite => fr.set! 9 (0 / 0)
        | .otherUp => blockFrame (Cad.pictureWay { up := ⟨1, 0, 0⟩ }) size
        | .otherCamera => blockFrame (Cad.pictureWay (({} : Cad.Camera).standard .top)) size
        | .otherStep => fr.set! 12 (fr[12]! / 2)
        | _ => fr
      let n := ((← w.scene?.get).bind fun b => (CadView.Scene.decode b).toOption).map fun sc =>
        sc.edges.foldl (fun a e => a + e.pointCount) 0
      let n := if hash.isEmpty then 0 else n.getD 24
      let marks := match w.fault with
        | .shortMarks => "".pushn '1' (n - 1)
        | .longMarks => "".pushn '1' (n + 1)
        | .badMarks => "".pushn 'x' n
        | _ => "".pushn '1' n
      let hash := if w.fault == .otherScene then "".pushn 'f' 64 else hash
      let v := if w.fault == .otherVersion then v + 1 else v
      answerFile w dir v "png" (png (if w.fault == .wrongSize then 256 else size)) fr hash marks
    -- links that know no piece of source for any face
    | .cadFeatures v => return .ok (.cadFeatures { version := v })
    | .cadPicks v decl =>
      let scene? := (← w.scene?.get).bind fun b => (CadView.Scene.decode b).toOption
      return .ok (.cadPicks v decl ((scene?.map fun sc => picksIn (App.Cad.shapeOf sc "")).getD {}))
    | .cadLinks v decl sceneHash =>
      let scene? := (← w.scene?.get).bind fun b => (CadView.Scene.decode b).toOption
      let n := (scene?.map (·.faces.size)).getD 0
      let faces := Array.replicate n #[]
      return .ok (.cadLinks { version := v, decl, sceneHash, parts := #[], faces,
                              made := Array.replicate n 0 })
    | _ => return .error "the stand-in answers only CAD requests"
  let h : Ideil.Engine.Supervised.Handle := {
    call, signal := pure (), kill := fun _ => pure (), pid? := pure none, ended? := pure none,
    hasEnded := pure false }
  return (eng, h)

/-- The opener of the shell for the stand-in `w`: a real session whose worker is the stand-in,
behind a test's permit, or behind a gate that refuses (`restricted`), with the bounds `cfg`. -/
def opener (w : Worker) (restricted : Bool := false)
    (cfg : Ideil.Project.CadWorker.Config := {}) : App.CadOpener :=
  fun src v text readAt? => do
    let gate (_ : Option Ideil.Core.TextOrigin) : IO (Ideil.Rt.Permit .engine) :=
      if restricted then throw (IO.userError "Restricted Mode: this folder is not trusted")
      else LeanTests.Support.permit .engine
    let s ← Session.openFor src v text readAt? gate cfg
    return { s with
      start := fun _ => w.start, settingsWarning? := w.refusal?.get
      changed? := w.changed.modifyGet (·, false) }

/-! ## The user's side -/

/-- The sample that a user opens. -/
def samplePath : System.FilePath := "samples/PlateWithHoles.lean"

/-- The sample's text (the file of this checkout, or its `#cad` line alone). -/
def sampleText : IO String := do
  try IO.FS.readFile samplePath catch _ => pure "open LeanKernel Solid\n\n#cad plate\n"

/-- The shell's settling after an update (the grid of the window, the frame prepared). -/
def settle (s : State) : State :=
  let s := match s.pxGeom with
    | some g =>
      let (c, r) := PxFrame.gridFor s g
      if c != s.cols || r != s.rows then (update s (.resize c r)).1 else s
    | none => s
  PxDialog.noteMessage s.prepareFrame.syncTabScroll.syncPanePts

/-- The GUI with pixel chrome, 1440 by 900 points, and the sample open with the cursor on its
`#cad` line. -/
def start (text : String) : State :=
  let g : PxGeom := { winW := 1440, winH := 900, cellW := 722, cellH := 1800, dpi := 200 }
  let line := ((Cad.commandLines (text.splitOn "\n").toArray).findIdx? id).getD 0
  let buf := (Buffer.ofString text).setCursor ⟨line, 0⟩
  let d : EditorDoc := ({ doc := { path := samplePath }, buf } : EditorDoc).withLang
  let s := LeanTests.Support.guiDocs #[d] g.cols g.rows
  let s := { s with pxGeom := some g, uiMetrics := { icons := true } }
  let (cols, rows) := PxFrame.gridFor s g
  (settle { s with cols, rows }).withUids

/-- The CAD view of the state, if one is open. -/
def pane? (s : State) : Option Cad.Pane := (s.allDocs.find? (·.kind.isCad)).map (·.cad)

/-- The shell's ticks until the view waits for nothing: the bridge's sync, then each answer through
the reducer. -/
def pump (sh : Shell) (preview := false) : IO Shell := do
  let mut sh := sh
  for _ in [0:3000] do
    sh ← App.Cad.sync sh
    let jobs := sh.jobs
    sh := { sh with jobs := #[] }
    for t in jobs do
      if let .ok e ← IO.wait t then sh := { sh with st := settle (update sh.st e).1 }
    if preview && (pane? sh.st).any (·.shownPicture?.isSome) then break
    let busy ← sh.cadLive.anyM fun l => do
      return (← l.updating.get) || (← l.handed.get) != ((pane? sh.st).map (·.version)).getD 0
    let idle := (pane? sh.st).all fun p => p.asking.isNone && p.next?.isNone
    if jobs.isEmpty && idle && !busy then break
    IO.sleep 2
  return sh

/-- The shell's ticks until the view has looked at its project, before it asks for anything new.
The look comes with a save or a return to the window (`saved`), else with the time. -/
def looked (sh : Shell) (saved := true) : IO Shell := do
  let mut sh := if saved then { sh with st := sh.st.wantInputs } else sh
  unless saved do
    for l in sh.cadLive do l.look.modify ({ · with due := 0 })
  for _ in [0:3000] do
    sh ← App.Cad.sync sh
    let over ← sh.cadLive.allM fun l => do
      let k ← l.look.get
      return !k.running && k.due > 0 && k.wanted == sh.st.inputsWanted && k.stale?.isNone
    if over then break
    IO.sleep 2
  return { sh with st := settle sh.st }

/-- The composed frame of the GUI. -/
def frame (s : State) : Screen := PxFrame.screen s (render s s.cols s.rows)

/-- True if a row of `scr` holds `t`. -/
def shows (scr : Screen) (t : String) : Bool :=
  (List.range scr.rows).any fun r => ((scr.rowText r).splitOn t).length > 1

/-- The lines of the edges in the composed frame: the line ops of the edges' opacity. -/
def edgeLines (scr : Screen) (alpha : Nat := PxCad.lineAlpha) : Array (Nat × Nat × Nat × Nat) :=
  scr.chrome.filterMap fun
    | .line x0 y0 x1 y1 _ 1 a => if a == alpha then some (x0, y0, x1, y1) else none
    | _ => none

/-- The view's square in points as the user's window places it: the largest square centred in the
picture's cells (left, top, side). -/
def square (s : State) : Float × Float × Float :=
  match RunCad.picturePt? (layout s) with
  | some r =>
    let side := Float.ofNat (min r.w r.h)
    (Float.ofNat r.x + (Float.ofNat r.w - side) / 2, Float.ofNat r.y + (Float.ofNat r.h - side) / 2,
      side)
  | none => (0, 0, 0)

/-- `x` rounded to a whole point. -/
def rnd (x : Float) : Nat := (x + 0.5).floor.toUInt64.toNat

/-- True if `a` and `b` differ by at most one point in each number. -/
def near (a b : Nat × Nat × Nat × Nat) : Bool :=
  let d (x y : Nat) : Bool := x ≤ y + 1 && y ≤ x + 1
  d a.1 b.1 && d a.2.1 b.2.1 && d a.2.2.1 b.2.2.1 && d a.2.2.2 b.2.2.2

/-- The golden lines of the block's twelve edges: each corner projected by hand on the picture's
plane (`uv`), then placed by the picture's square of side `qs` at `(qx, qy)` whose centre is
`(fx, fy)` and half side `fh` in that plane. -/
def golden (uv : Float × Float × Float → Float × Float) (fx fy fh : Float) (qx qy qs : Nat) :
    Array (Nat × Nat × Nat × Nat) :=
  blockEdges.map fun (a, b) =>
    let place (p : Float × Float) : Nat × Nat :=
      (rnd (qx.toFloat + (p.1 - (fx - fh)) / (2 * fh) * qs.toFloat),
        rnd (qy.toFloat + ((fy + fh) - p.2) / (2 * fh) * qs.toFloat))
    let (x0, y0) := place (uv (corner a))
    let (x1, y1) := place (uv (corner b))
    (x0, y0, x1, y1)

/-- The view opened on the sample and pumped with the stand-in `w` (and the opener's options). -/
def opened (w : Worker) (restricted : Bool := false)
    (cfg : Ideil.Project.CadWorker.Config := {}) : IO Shell := do
  let s := settle (cmd (start (← sampleText)) .cadViewSide).1
  pump { st := s, cadOpen? := some (opener w restricted cfg) }

/-- Checks the picture and the lines of the view drawn along `what`. -/
def checkDrawn (check : Check) (what : String) (s : State)
    (uv : Float × Float × Float → Float × Float) (fx fy fh : Float) : IO Unit := do
  let scr := frame s
  let (sx, sy, side) := square s
  -- the camera fits the box with a margin of 1.05: the picture's square is the view's square
  -- divided by 1.05, its left and top 1/42 of the side in
  let (qx, qy, qs) := (rnd (sx + side / 42), rnd (sy + side / 42), rnd (side / 1.05))
  let key := ((pane? s).bind (·.picture.map (·.key))).getD ""
  let quads := scr.images.filter (·.key == key)
  check s!"cad view: drawn, the picture's quad on the view's square: {what}"
    (!key.isEmpty && quads.size == 1 && quads.all fun d =>
      d.pt && d.w == d.h && near (d.x, d.y, d.w, d.h) (qx, qy, qs, qs))
    s!"{reprStr (scr.images.map fun d => (d.key, d.x, d.y, d.w, d.h))} want {(qx, qy, qs)}"
  let want := golden uv fx fy fh qx qy qs
  let got := edgeLines scr
  let runs := ((pane? s).map fun p => match RunCad.geom? (layout s) p with
    | some g => p.segments g
    | none => #[]).getD #[]
  check s!"cad view: drawn, one run of lines for each edge at the golden positions: {what}"
    (runs.size == 12 && runs.all (·.size == 1) && got.size == 12 &&
      want.all fun w => got.any (near w))
    s!"got {got} want {want}"
  check s!"cad view: drawn, the view's label Approximate on screen: {what}"
    (shows scr "Approximate:") ""

/-! ## The checks -/

/-- The view of the sample, front and isometric. -/
def drawn (check : Check) : IO Unit := do
  let w ← Worker.new
  let sh ← opened w
  let s := sh.st
  check "cad view: Open CAD View to the Side opens a CAD view tab in the other group"
    (s.isSplit && s.cur.kind.isCad && s.cur.readOnly &&
      s.cur.tabName == "CAD: PlateWithHoles.lean") s.cur.tabName
  check "cad view: the solid of the #cad line is listed and shown"
    ((pane? s).any fun p => p.pick == some `plate && p.solids.size == 1) ""
  check "cad view: the worker started once" ((← w.starts.get) == 1) s!"{← w.starts.get}"
  check "cad view: a CAD view is open (what a 3D input device steers)"
    (s.cadViewOpen && s.activeCadView? == some samplePath) ""
  -- front: right (1, 0, 0), up (0, 0, 1); the picture's centre (2, 1/4), half side 2
  checkDrawn check "front" s (fun (x, _, z) => (x, z)) 2 0.25 2
  -- isometric: right (1, 1, 0)/√2, up (-1, 1, 2)/√6; centre (3/√2, -1/(2√6)), half side 3/√2
  let sh ← pump { sh with st := settle (cmd sh.st .cadIso).1 }
  let (r2, r6) := (Float.sqrt 2, Float.sqrt 6)
  checkDrawn check "isometric" sh.st (fun (x, y, z) => ((x + y) / r2, (-x + y + 2 * z) / r6))
    (3 / r2) (-0.5 / r6) (3 / r2)
  let top := settle (cmd sh.st .cadTop).1
  let some old := sh.st.cur.cad.picture | check "cad view: isometric picture" false ""
  let turned := top.modifyCad samplePath fun p => { p with asking := some 99 }
  let late := (evs turned [.app (.cadPictured samplePath top.cur.cad.sid 99 old)]).1
  check "cad view: an answer from another camera leaves the new request pending"
    (late.cur.cad.shownPicture?.isNone && late.cur.cad.next?.isSome &&
      (frame late).images.isEmpty) ""
  let sh ← pump { sh with st := late } true
  let first := sh.st.cur.cad.shownPicture?
  check "cad view: top shows a preview with its edges"
    (first.any (·.size == Cad.previewSize) && (frame sh.st).images.size == 1 &&
      (edgeLines (frame sh.st)).size == 12) ""
  let slow := { sh.st.cur.cad with picture := first.map (fun (p : Cad.Picture) =>
    { p with elapsedMs := 1201 }) }
  check "cad view: a slow preview gets a smaller refinement"
    (match slow.next? with | some (.picture _ _ _ 160 ..) => true | _ => false) ""
  let sh ← pump sh
  check "cad view: the full picture replaces the preview"
    (sh.st.cur.cad.shownPicture?.any fun p =>
      p.size == Cad.pictureSize && first.any (·.key != p.key) &&
        (frame sh.st).images.any (·.key == p.key)) ""
  checkDrawn check "top" sh.st (fun (x, y, _) => (x, y)) 2 1 2
  -- right and front turn the camera and keep its size; fit frames the box again
  let along (s : State) (x y z : Float) : Bool := (pane? s).any fun p =>
    p.camera.dir.x == x && p.camera.dir.y == y && p.camera.dir.z == z
  let sh ← pump { sh with st := settle (cmd sh.st .cadRight).1 }
  check "cad view: Right View looks along -x, with a picture again"
    (along sh.st (-1) 0 0 && (pane? sh.st).any (·.shownPicture?.isSome)) ""
  let sh ← pump { sh with st := settle (cmd sh.st .cadFront).1 }
  check "cad view: Front View looks along +y and frames the box"
    (along sh.st 0 1 0 &&
      (pane? sh.st).any fun p => (p.camera.half - 2 * Cad.Camera.fitMargin).abs < 1e-9) ""
  -- a camera of another size (as a zoom would leave it), then Fit
  let st := sh.st.modifyDoc fun d =>
    { d with cad := { d.cad with camera := { d.cad.camera with half := 7 } } }
  let sh ← pump { sh with st := settle (cmd st .cadFit).1 }
  check "cad view: Fit View frames the box: half its width across, times the margin"
    ((pane? sh.st).any fun p => (p.camera.half - 2 * Cad.Camera.fitMargin).abs < 1e-9)
    s!"{(pane? sh.st).map (·.camera.half)}"
  App.Cad.closeAll sh

/-- A session survives the check for closed views exactly when an open pane has both
its source and its session number. -/
theorem sessionHasView (views : Array (System.FilePath × Cad.Pane)) (l : App.CadLive) :
    App.Cad.hasView views l = true ↔
      ∃ v ∈ views, v.1 = l.src ∧ v.2.sid = l.session.id := by
  simp only [App.Cad.hasView, Array.any_eq_true', Bool.and_eq_true_iff, beq_iff_eq]

/-- Two tab switches in the CAD layout before the shell takes the next batch of requests. -/
def switchBack (check : Check) : IO Unit := do
  let w ← Worker.new
  let s := start (← sampleText)
  let b := { s.cur with uid := 0, doc := { s.cur.doc with path := "samples/Other.lean" } }
  let s := ({ s with docs := s.docs.push b } : State).withUids
  let sh ← pump { st := settle (cmd s .cadLayout).1, cadOpen? := some (opener w) }
  let some old := sh.cadLive[0]? | check "cad layout: first session" false ""
  check "cad layout: first picture of the sample"
    (old.src == samplePath && (frame sh.st).images.size == 1) ""
  let other := (cmd sh.st .nextTab).1
  let back := (cmd other .prevTab).1
  check "cad layout: away and back opens a new view of the sample"
    ((pane? other).any (·.src == b.doc.path) &&
      (pane? back).any (fun p => p.src == samplePath && p.sid == 0)) ""
  let sh ← App.Cad.sync { sh with st := settle back }
  let some p := pane? sh.st | check "cad layout: reopened view" false ""
  let waiting := p.asking == some 1 && p.next? == some (.list p.version)
  check "cad layout: the old worker closes and a new session asks for the list"
    ((← old.session.closed.get) && waiting && p.sid != old.session.id && sh.cadLive.size == 1 &&
      sh.cadLive.any (fun l => l.src == samplePath && l.session.id == p.sid)) ""
  unless waiting do
    App.Cad.closeAll sh
    return
  let listed (sid : Nat) : State :=
    (update sh.st (.app (.cadListed samplePath sid 1 p.version #[{ decl := `other }]))).1
  let s := listed old.session.id
  check "cad layout: the old list with the same request number leaves the new request pending"
    ((pane? s).any fun q => q.listed.isNone && q.solids.isEmpty && q.asking == some 1) ""
  check "cad layout: the same list from the new session answers the request"
    ((pane? (listed p.sid)).any fun q => q.listed == some p.version &&
      q.solids.map (·.decl) == #[`other] && q.asking.isNone) ""
  let sh ← pump { sh with st := settle s }
  check "cad layout: the new worker draws the sample again"
    ((← w.starts.get) == 2 && (pane? sh.st).any (fun q =>
      q.sid == p.sid && q.pick == some `plate && !q.outOfDate) && (frame sh.st).images.size == 1) ""
  App.Cad.closeAll sh

/-- Edits, the stale answers, and a tab version that repeats. -/
def versions (check : Check) : IO Unit := do
  let w ← Worker.new
  let sh ← opened w
  let some p1 := pane? sh.st | check "cad view: versions: a view" false ""
  let key1 := (p1.picture.map (·.key)).getD ""
  -- the user edits the sample (the left group): the view is out of date at once, and takes the
  -- text 300 ms after the last edit
  let edit (s : State) (t : String) : State :=
    s.swapped.modifyDoc (·.withText (Buffer.ofString t)) |>.swapped
  let text2 := (← sampleText) ++ "\n-- an edit\n"
  let s := settle (evs (edit sh.st ((← sampleText) ++ "\n-- an")) [.tick 1000]).1
  let scr := frame s
  check "cad view: right after an edit, the old picture is marked out of date, its version kept"
    ((pane? s).any (fun p => p.version == 1 && p.outOfDate) && scr.images.any (·.key == key1) &&
      (edgeLines scr PxCad.staleAlpha).size == 12 && shows scr Cad.Pane.beforeText)
    s!"{(pane? s).map fun p => (p.version, p.outOfDate)}"
  let s := settle (evs (edit s text2) [.tick 1200, .tick 1400]).1
  check "cad view: an edit while the view waits moves its time on (300 ms after the last edit)"
    ((pane? s).any fun p => p.version == 1 && p.outOfDate) s!"{(pane? s).map (·.version)}"
  let s := settle (evs s [.tick 1600]).1
  let some p2 := pane? s | check "cad view: versions: a view after the edit" false ""
  let scr := frame s
  check "cad view: an edit gives the view its next version, the picture stays, marked out of date"
    (p2.version == 2 && p2.text == text2 && p2.outOfDate &&
      scr.images.any (·.key == key1) && (edgeLines scr PxCad.staleAlpha).size == 12 &&
      shows scr Cad.Pane.beforeText)
    s!"v{p2.version} stale={p2.outOfDate} quad={scr.images.any (·.key == key1)} \
      dim={(edgeLines scr PxCad.staleAlpha).size} words={shows scr Cad.Pane.beforeText}"
  -- an answer for the older version is not taken as current
  let old : Cad.Picture :=
    { version := 1, decl := `plate, way := Cad.pictureWay {}, size := 512,
      key := "0".pushn '0' 63 ++ ".png", frame := blockFrame (Cad.pictureWay {}) 512 }
  let s' := (evs s [.app (.cadPictured samplePath p2.sid 99 old),
    .app (.cadListed samplePath p2.sid 99 1 #[{ decl := `other }])]).1
  check "cad view: an answer for the older version is dropped"
    ((pane? s').any fun p => p.picture.map (·.key) == some key1 && p.solids.size == 1 &&
      p.solids.all (·.decl == `plate)) ""
  let sh ← pump { sh with st := s }
  check "cad view: the answer for the new version replaces it, current"
    ((pane? sh.st).any fun p => p.picture.any (·.version == 2) && !p.outOfDate) ""
  let some latest := (pane? sh.st).bind (·.picture) | check "cad view: second frame" false ""
  let asking := sh.st.modifyCad samplePath fun p => { p with asking := some 100, picture := none }
  let stale := { latest with version := 1, size := Cad.previewSize }
  let got := (evs asking [.app (.cadPictured samplePath p2.sid 100 stale)]).1
  check "cad view: an older picture with the same scene and request number is dropped"
    ((pane? got).any fun p => p.picture.isNone && p.next?.isSome) ""
  -- the sample's tab closed and opened again with another text: the same edit generation
  let text3 := "open LeanKernel Solid\n\n#cad other\n"
  let s := sh.st.swapped
  let gen := s.cur.editGen
  let fresh : EditorDoc :=
    ({ doc := { path := samplePath }, buf := Buffer.ofString text3, editGen := gen } : EditorDoc)
  let s := { s with docs := s.docs.set! s.active fresh.withLang }
  let s := settle (evs s.swapped.withUids [.tick 3000, .tick 3400]).1
  let sh ← pump { sh with st := s }
  let vs ← w.versions.get
  check "cad view: a tab version that repeats still gives the view its next version"
    ((pane? sh.st).any fun p => p.version == 3 && p.text == text3 &&
      p.solids.map (·.decl) == #[`other]) s!"{(pane? sh.st).map (·.version)}"
  check "cad view: the worker was given each version once, in order"
    (vs == #[1, 2, 3] && (← w.given.get).2 == text3) s!"{vs}"
  -- the document's file renamed (no tab holds the document): the view keeps its last text and
  -- says so; the document's tab back, the mark goes
  let rename (s : State) (p : System.FilePath) : State :=
    s.swapped.modifyDoc (fun d => { d with doc := { d.doc with path := p } }) |>.swapped
  let s := settle (evs (rename sh.st "samples/Renamed.lean") [.tick 5000]).1
  check "cad view: a view whose document no tab holds keeps its last text and says so"
    ((pane? s).any (fun p => p.srcGone && p.version == 3 &&
      (RunCad.statusText p).startsWith RunCad.goneLead) && shows (frame s) "tab is closed")
    s!"{(pane? s).map RunCad.statusText}"
  let s := settle (evs (rename s samplePath) [.tick 5100]).1
  check "cad view: the document's tab back, the view no longer says it is closed"
    ((pane? s).any fun p => !p.srcGone && !(RunCad.statusText p).startsWith RunCad.goneLead)
    s!"{(pane? s).map RunCad.statusText}"
  App.Cad.closeAll sh

/-- The project behind the document changes, and the document does not. -/
def projects (check : Check) : IO Unit := do
  let w ← Worker.new
  let sh ← opened w
  let state (sh : Shell) : IO String := do
    return s!"{(pane? sh.st).map fun p => (p.version, p.outOfDate, RunCad.statusText p)} \
      starts={← w.starts.get} versions={← w.versions.get}"
  let current (sh : Shell) (v : Nat) : Bool :=
    (pane? sh.st).any fun p => p.version == v && !p.outOfDate && p.picture.any (·.version == v)
  let asked ← w.pictures.get
  let sh ← pump (← looked sh)
  let sh ← pump (← looked sh (saved := false))
  check "cad view: with nothing changed in the project, the view asks for nothing again"
    (current sh 1 && (← w.pictures.get) == asked) (← state sh)
  -- a module behind the document was built again
  let mut sh := sh
  for (saved, v) in [(true, 2), (false, 3)] do
    let how := if saved then "after a save" else "without a save"
    w.changed.set true
    let old ← looked sh saved
    let scr := frame old.st
    check s!"cad view: a module was built again, seen {how}: the drawing is marked out of date"
      ((pane? old.st).any (fun p => p.version == v && p.outOfDate &&
          (RunCad.statusText p).startsWith Cad.Pane.beforeText) &&
        (edgeLines scr PxCad.staleAlpha).size == 12 && shows scr Cad.Pane.beforeText) (← state old)
    sh ← pump old
    check s!"cad view: the view asks again about the same text, {how}, and shows the new answer"
      (current sh v && (← w.given.get) == (v, ← sampleText) && (← w.starts.get) == 1)
      (← state sh)
  -- the imports do not count any more
  w.refusal?.set (some s!"{Ideil.Engine.Embedded.cadRefused}: imports not built: Dimensions")
  w.changed.set true
  sh ← pump (← looked sh)
  let scr := frame sh.st
  check "cad view: imports that do not count: the old drawing stays marked, with the reason"
    ((pane? sh.st).any (fun p => p.version == 4 && p.outOfDate &&
        (RunCad.statusText p).startsWith RunCad.staleFailedLead) &&
      (edgeLines scr PxCad.staleAlpha).size == 12 && shows scr "CAD worker: " &&
      ((pane? sh.st).bind RunCad.workerText?).any fun t =>
        (t.splitOn "imports not built: Dimensions").length > 1) (← state sh)
  let starts ← w.starts.get
  sh ← pump (← looked sh (saved := false))
  check "cad view: with nothing changed since the refusal, no worker starts"
    ((← w.starts.get) == starts && (pane? sh.st).any (·.version == 4)) (← state sh)
  sh ← pump (← looked sh)
  check "cad view: after a save the view asks once more, and has the reason again"
    ((← w.starts.get) == starts + 1 && (pane? sh.st).any (fun p => p.version == 5 && p.outOfDate))
    (← state sh)
  w.refusal?.set none
  sh ← pump (← looked sh)
  check "cad view: after a save that makes the imports count, the view is current again"
    (current sh 6) (← state sh)
  App.Cad.closeAll sh

/-- The refusals of the worker's answers, each shown with its words and no picture. -/
def refusals (check : Check) : IO Unit := do
  let cases : Array (String × Fault × Ideil.Project.CadWorker.Config × String) := #[
    ("a file that does not match its hash", .hashMismatch, {}, "does not match its hash"),
    ("a name that is not a hash", .nonHash, {}, "something other than a hash"),
    ("a picture over the cap", .none, { pictureMaxBytes := 1000 }, "too large"),
    ("a frame that frameOk refuses", .badFrame, {}, "no valid frame"),
    ("a non-finite coordinate", .notFinite, {}, "no valid frame"),
    ("another roll", .otherUp, {}, "no valid frame"),
    ("another camera", .otherCamera, {}, "no valid frame"),
    ("another pixel size", .otherStep, {}, "no valid frame"),
    ("a missing mark", .shortMarks, {}, "edge marks"),
    ("an extra mark", .longMarks, {}, "edge marks"),
    ("an invalid mark", .badMarks, {}, "edge marks"),
    ("marks of another scene", .otherScene, {}, "edge marks"),
    ("marks of another version", .otherVersion, {}, staleText),
    ("a file missing after the re-asks", .missing, {}, missingText 4),
    ("another header size", .wrongSize, {}, App.Cad.sizeText 256 256 Cad.previewSize)]
  for (what, f, cfg, words) in cases do
    let w ← Worker.new f
    let before ← ImageStore.keys
    let sh ← opened w (cfg := cfg)
    let scr := frame sh.st
    let after ← ImageStore.keys
    check s!"cad view: refused, no picture, the edges alone and the refusal's words: {what}"
      ((pane? sh.st).any (·.picture.isNone) && scr.images.isEmpty &&
        (edgeLines scr).size == 12 && shows scr "CAD worker: " &&
        ((pane? sh.st).bind RunCad.workerText?).any (fun t => (t.splitOn words).length > 1) &&
        after.all before.contains)
      s!"{reprStr ((pane? sh.st).map (·.failed))}"
    App.Cad.closeAll sh
  -- a picture over the picture store's bound, its header the size asked: the view's own check
  -- refuses it before anything decodes it (a session refuses one of this size too, by its smaller
  -- bound)
  let chunk := ByteArray.mk (Array.replicate 65536 0)
  let mut big := png 512
  while big.size ≤ ImageSource.maxInput do big := big ++ chunk
  let ans : Ideil.Project.CadWorker.Answer :=
    { kind := .picture `plate (Cad.pictureWay {}) 512 "" 0, version := 1, sha256 := "",
      bytes := big,
      frame := blockFrame (Cad.pictureWay {}) 512 }
  check "cad view: a picture over the picture store's bound is refused, in the view's words"
    (match App.Cad.checkPicture ans 512, App.Cad.checkPicture { ans with bytes := png 512 } 512 with
      | .error e, .ok () => e == App.Cad.tooLargeText
      | _, _ => false) ""
  -- Refresh forgets the failures of the version and asks again
  let w ← Worker.new .hashMismatch
  let sh ← opened w
  let s := (cmd sh.st .cadRefresh).1
  check "cad view: Refresh View forgets the failures and asks the worker again"
    ((pane? sh.st).any (·.failed.size > 0) &&
      (pane? s).any fun p => p.failed.isEmpty && (p.next? matches some (.scene ..))) ""
  App.Cad.closeAll sh
  -- a folder that trust refuses: no worker, no picture, and the view says why
  let w ← Worker.new
  let sh ← opened w (restricted := true)
  let scr := frame sh.st
  check "cad view: a restricted folder: no worker, no picture, nothing evaluated"
    ((← w.starts.get) == 0 && scr.images.isEmpty && (edgeLines scr).isEmpty &&
      (pane? sh.st).any (·.restricted.isSome) && shows scr "Restricted Mode") ""
  App.Cad.closeAll sh

/-- The labels: whatever a scene's edges say, the view says approximate. -/
def labels (check : Check) : IO Unit := do
  let w ← Worker.new .exactLabels
  let sh ← opened w
  let scr := frame sh.st
  -- the view's own words: its label, its status and the worker's words
  let words := match pane? sh.st with
    | some p => [RunCad.approxText, RunCad.statusText p] ++ (RunCad.workerText? p).toList
    | none => []
  check "cad view: a scene that labels its edges exact still shows approximate, never exact"
    ((edgeLines scr).size == 12 && shows scr "Approximate" && !words.isEmpty &&
      !words.any fun r => (r.splitOn "exact").length > 1 || (r.splitOn "proved").length > 1)
    s!"{words}"
  -- the label whole on screen, word-wrapped to the view's width
  let lines := match pane? sh.st with
    | some p => RunCad.infoLines p (layout sh.st).text.w
    | none => #[]
  let label := lines.filter (·.2 == 0) |>.map (·.1)
  check "cad view: the view's label is on screen in full, word-wrapped to the view's width"
    (label.size ≥ 2 && " ".intercalate label.toList == RunCad.approxText &&
      label.all (shows scr ·)) s!"{label}"
  App.Cad.closeAll sh

/-- The view's words for the cases that need no worker: a solid with no box and no edges, a solid
that the worker names with no range, a rolled camera, the lines of `#cad` commands, and the solid
of a command whose term starts on a later line. -/
def words (check : Check) : IO Unit := do
  -- a recipe without a box: no picture and a scene with no edges; both of the worker's words
  let p : Cad.Pane :=
    { version := 1, listed := some 1, solids := #[{ decl := `h, line? := some 5 }], pick := some `h,
      scene := some { id := 1, version := 1, decl := `h, scene := { message := "a half-space" } },
      failed := #[(.picture 1 `h (Cad.pictureWay {}) Cad.previewSize "" 0,
         "a solid that tells no box is not drawn")] }
  let p := p.refreshOverlay
  check "cad view: a solid with no edges and no picture says that nothing is drawn"
    ((RunCad.statusText p).endsWith "no picture and no edges." &&
      (RunCad.workerText? p).any fun t => (t.splitOn "tells no box").length > 1 &&
        (t.splitOn "a half-space").length > 1)
    s!"{RunCad.statusText p} / {RunCad.workerText? p}"
  -- a solid that the worker names with no range: its name is the folder's text
  let bad := Lean.Name.mkSimple "exact, proved"
  let q : Cad.Pane :=
    { version := 1, listed := some 1, pick := some bad,
      solids := #[{ decl := `a, line? := some 2 }, { decl := bad }] }
  let long := Lean.Name.mkSimple ("x".pushn 'y' 200)
  check "cad view: a solid with no range is named by its place in the view's own words"
    ((RunCad.statusText q).startsWith "solid 2: " &&
      ((RunCad.statusText q).splitOn "exact").length == 1 &&
      ((RunCad.statusText q).splitOn "proved").length == 1 &&
      (RunCad.solidName { decl := long }).length == RunCad.nameMax)
    s!"{RunCad.statusText q}"
  -- a camera turned about its direction
  let c := ({} : Cad.Camera).standard .front
  let r : Cad.Pane :=
    { version := 1, listed := some 1, solids := #[{ decl := `a }], pick := some `a,
      camera := { c with up := ⟨1, 0, 0⟩ },
      scene := some { id := 1, version := 1, decl := `a, scene := {} } }
  check "cad view: a rolled camera sends its up direction"
    (r.way == (#[0, 1, 0, 1, 0, 0] : Array Float).map Float.toBits && r.next?.isSome)
    (RunCad.statusText r)
  -- the lines of `#cad` commands, and the solid of a command whose term starts on a later line
  check "cad view: a #cad command is a word of the line's code"
    (Cad.lineHasCad "#cad plate" && Cad.lineHasCad "  #cad" && !Cad.lineHasCad "-- see #cad" &&
      !Cad.lineHasCad "#cadence x" && Cad.lineHasCad "#cad(plate)" &&
      Cad.lineHasCad "#cad«my part»" &&
      Cad.lineHasCad "set_option cad.timeout 60000 in #cad plate" &&
      Cad.lineHasCad "/- a -- b -/ #cad plate" && Cad.lineHasCad "#eval \"a--b\" #cad plate" &&
      Cad.lineHasCad "#check 1 <-- 2 #cad plate" && !Cad.lineHasCad "def cad := 1 -- #cad") ""
  let t : Cad.Pane :=
    { text := "open X\n#cad\n  plate\n#cad\n\n  other\n",
      solids := #[{ decl := `plate, line? := some 2 }, { decl := `other, line? := some 5 }] }
  check "cad view: the solid of a command whose term starts on a later line is the command's"
    (RunCad.solidOfLine t 1 == some `plate && RunCad.solidOfLine t 3 == some `other &&
      RunCad.solidOfLine t 0 == none) ""
  -- a comment, a doc comment or a string over several lines that speaks of `#cad` is no command
  check "cad view: the lines of a document that hold a #cad command"
    (Cad.commandLines #["/-- Text", "with `#cad` in it. -/", "/- a -- b -/ #cad plate",
      "#eval \"a--b\" #cad plate", "def s := \"one", "#cad two\"", "#cad rod -- #cad"] ==
      #[false, false, true, true, false, false, true]) ""
  let u : Cad.Pane :=
    { text := "/- about `#cad` -/\n#cad\n  -- see #cad\n  /- the #cad\n of -/ rod\n",
      version := 1, listed := some 1, solids := #[{ decl := `rod, line? := some 4 }] }
  check "cad view: from a comment that speaks of #cad the first solid is shown, not the words"
    ((RunCad.picked { u with pickLine := some 0 }).pick == some `rod &&
      (RunCad.picked { u with pickLine := some 0 }).noneAt.isNone &&
      (RunCad.picked { u with pickLine := some 1 }).pick == some `rod) ""

/-- A user opens the view from the line of a `#cad` whose term has an error, while two other
commands of the file give a solid. -/
def failedCommand (check : Check) : IO Unit := do
  let w ← Worker.new
  let text := s!"open LeanKernel Solid\n#cad {misspelt}\n\n\n#cad rod\n#cad disk\n"
  let says := "The #cad command on line 2 gave no solid."
  let s := settle (cmd (start text) .cadViewSide).1
  let sh ← pump { st := s, cadOpen? := some (opener w) }
  check "cad view: from the line of a #cad that failed, no solid is shown and the view says so"
    ((pane? sh.st).any (fun p => p.pick.isNone && p.solids.map (·.decl) == #[`rod, `disk]) &&
      (frame sh.st).images.isEmpty && (edgeLines (frame sh.st)).isEmpty &&
      shows (frame sh.st) says && !shows (frame sh.st) "[line 5")
    s!"{(pane? sh.st).map fun p => (p.pick, RunCad.statusText p)}"
  -- `]` on the view shows the first solid, `[` the last, and the words go; between them the view is
  -- opened from the same line again
  let mut again := sh
  for (key, name, place) in [(']', `rod, "first"), ('[', `disk, "last")] do
    let shown ← pump { again with st := settle (evs again.st [.key (.char key)]).1 }
    check s!"cad view: from there {key} shows the {place} solid of the file"
      ((pane? shown.st).any (fun p => p.pick == some name && p.shownPicture?.isSome) &&
        !shows (frame shown.st) says) s!"{(pane? shown.st).map RunCad.statusText}"
    again ← pump { shown with st := settle (cmd (settle shown.st.swapped) .cadViewSide).1 }
    check s!"cad view: after {key}, opened from the line of the failed #cad again, it shows none"
      ((pane? again.st).any (·.pick.isNone) && shows (frame again.st) says)
      s!"{(pane? again.st).map RunCad.statusText}"
  -- the term mended: the command's own solid
  let fixed := Buffer.ofString (text.replace s!"#cad {misspelt}\n" "#cad plate\n")
  let s := again.st.swapped.modifyDoc (·.withText fixed) |>.swapped
  let mended ← pump { again with st := settle (evs s [.tick 1000, .tick 1400]).1 }
  check "cad view: the #cad mended, the view shows its solid"
    ((pane? mended.st).any (fun p => p.pick == some `plate && p.shownPicture?.isSome) &&
      !shows (frame mended.st) says) s!"{(pane? mended.st).map RunCad.statusText}"
  App.Cad.closeAll mended

/-- Two views side by side, each with a scene of more segments than a view draws: each draws its
bound and says so, and the frame stays inside the GUI's op store with its chrome. -/
def capped (check : Check) : IO Unit := do
  let text ← sampleText
  let g : PxGeom := { winW := 1440, winH := 900, cellW := 722, cellH := 1800, dpi := 200 }
  let other : System.FilePath := "samples/Other.lean"
  let d (p : System.FilePath) : EditorDoc :=
    ({ doc := { path := p }, buf := Buffer.ofString text } : EditorDoc).withLang
  let s := LeanTests.Support.guiDocs #[d samplePath, d other] g.cols g.rows
  let s := { s with pxGeom := some g, uiMetrics := { icons := true } }
  let (cols, rows) := PxFrame.gridFor s g
  let s := (settle { s with cols, rows }).withUids
  -- the sample's view to the side, then the other file's view in the first group
  let s := settle (cmd s .cadViewSide).1
  let s := s.swapped
  let s := settle (s.switchTab 1).1
  let s := settle (s.openCadView false).1
  let n := Cad.maxSegments + 100
  let edges := (Array.range n).map fun i =>
    let f (k : Nat) : Float := Float.ofNat (i % k) / Float.ofNat k
    FloatArray.mk #[f 97, f 89, f 83, f 79, f 73, f 71]
  let shape : Ideil.UI.Cad.Shape := { box := ⟨⟨0, 0, 0⟩, ⟨1, 1, 1⟩⟩, edges }
  let fill (p : Cad.Pane) : Cad.Pane :=
    let p : Cad.Pane :=
      { p with pick := some `x, solids := #[{ decl := `x }], listed := some p.version,
               scene := some { id := 1, version := p.version, decl := `x, scene := shape },
               camera := p.camera.fit shape.box, fitted := true, wantFeatures := false }
    let p := p.refreshOverlay
    -- no picture comes: the edges alone
    match p.next? with
    | some a => { p with failed := #[(a, "no picture")] }
    | none => p
  let s := settle ((s.modifyCad samplePath fill).modifyCad other fill)
  let scr := frame s
  let views := s.allDocs.filter (·.kind.isCad) |>.map (·.cad)
  check "cad view: two views of more segments than a view draws: each draws its bound, says so, \
      and the frame with its chrome fits the GUI's op store"
    (s.isSplit && views.size == 2 && views.all (·.overlay.cut) &&
      (edgeLines scr).size == 2 * Cad.maxSegments &&
      PxFrame.storeUse scr.chrome ≤ PxFrame.opMax &&
      views.all fun v => ((RunCad.statusText v).splitOn "Only the first").length > 1)
    s!"{views.size} views, {(edgeLines scr).size} lines, {PxFrame.storeUse scr.chrome} entries"

/-- The built-in engine refuses a file whose imports reach the project's own copy of the CAD view
library, and only such a file. -/
def embedded (check : Check) : IO Unit := LeanTests.Support.withTempDir fun dir => do
  IO.FS.writeFile (dir / "lakefile.toml") "name = \"proj\"\n\n[[require]]\nname = \"cadview\"\n"
  IO.FS.createDirAll (dir / "Proj")
  IO.FS.writeFile (dir / "Proj" / "Part.lean") "import Std\nimport CadView.Scene.Basic\n"
  IO.FS.writeFile (dir / "Proj" / "Plain.lean") "import Std\n"
  let ws : Ideil.Project.Workspace :=
    { root := dir, lakefile := dir / "lakefile.toml", name := "proj", toolchain? := none }
  let lib : Ideil.Project.Bundled.Library := { package := "cadview", roots := #["CadView"] }
  let info : Ideil.Project.ProjectInfo :=
    { ws? := some ws, bundled := { refused := #[(lib, .ownCopy)] } }
  let deep ← EngineBridge.embeddedCadRefusal? info "import Proj.Part\n\ndef x := 1\n"
  let direct ← EngineBridge.embeddedCadRefusal? info "import CadView\n"
  let plain ← EngineBridge.embeddedCadRefusal? info "import Proj.Plain\n"
  let offered ← EngineBridge.embeddedCadRefusal? { info with bundled := {} } "import CadView\n"
  check "cad view: the built-in engine refuses a file whose imports reach the project's own CadView"
    (deep.isSome && direct.isSome) s!"{deep} {direct}"
  check "cad view: the built-in engine takes a file of that project that does not import it"
    plain.isNone s!"{plain}"
  check "cad view: the built-in engine takes the app's own CadView (no copy of the project's)"
    offered.isNone s!"{offered}"
  let head := "/- a -/ module\n-- b\npublic import A.B -- c\nimport all C\n/-! d -/\n"
  check "cad view: a header is read up to its first command, comments and all"
    (EngineBridge.cadHeader (head ++ "def x := 1\nimport D\n") == head &&
      EngineBridge.cadHeader "import A" == "import A" &&
      Ideil.Project.BlueprintCache.parseImports (EngineBridge.cadHeader (head ++ "theorem t")) ==
        #["A.B", "C"]) s!"{EngineBridge.cadHeader (head ++ "def x := 1\n")}"
  check "cad view: a module name that could name a file outside a source folder is not followed"
    ((Ideil.Project.Bundled.sourceOf "A..B").isNone &&
      (Ideil.Project.Bundled.sourceOf "«a/b»").isNone &&
      (Ideil.Project.Bundled.sourceOf "A.B").map (·.toString) == some "A/B.lean") ""

/-- A stand-in for the built-in engine that records each text it is given to elaborate in `got`
(and `restart` for a restart). -/
def recordingEngine (got : IO.Ref (Array String)) : Engine :=
  { openDoc := fun _ t => got.modify (·.push t), update := fun _ t => got.modify (·.push t),
    refresh := fun _ t => got.modify (·.push t),
    status := pure { busy := false, progressLine := none, lastError := none, label := "stub" },
    diagnostics := pure #[], goalsAt := fun _ => pure none, waitIdle := fun _ => pure true,
    restart := got.modify (·.push "restart"), shutdown := pure (),
    verify := fun t _ _ => do got.modify (·.push t); pure none }

/-- The message of what `act` throws, or `""`. -/
def thrown (act : IO Unit) : IO String :=
  try act; pure "" catch e => pure (toString e)

/-- The built-in engine checks each text it is given, not only its first file: through the bridge,
a tab switch to a file of the same project that imports the project's own CAD view library, an edit
that adds the import, an open whose unsaved header adds it, and a re-check of a saved text that
has it are each refused before the engine sees the text; a plain edit and a restart still reach it.
-/
def embeddedTexts (check : Check) : IO Unit := LeanTests.Support.withTempDir fun dir => do
  let dir ← IO.FS.realPath dir
  IO.FS.writeFile (dir / "lakefile.toml") "name = \"proj\"\n\n[[require]]\nname = \"cadview\"\n"
  IO.FS.createDirAll (dir / "Proj")
  IO.FS.writeFile (dir / "Proj" / "Part.lean") "import Std\nimport CadView.Scene.Basic\n"
  IO.FS.writeFile (dir / "Proj" / "Plain.lean") "import Std\n"
  IO.FS.writeFile (dir / "Proj" / "Other.lean") "import Proj.Part\n"
  let ws : Ideil.Project.Workspace :=
    { root := dir, lakefile := dir / "lakefile.toml", name := "proj", toolchain? := none }
  let lib : Ideil.Project.Bundled.Library := { package := "cadview", roots := #["CadView"] }
  let info : Ideil.Project.ProjectInfo :=
    { ws? := some ws, bundled := { refused := #[(lib, .ownCopy)] } }
  let got ← IO.mkRef (#[] : Array String)
  let cfg : EngineBridge.Config :=
    { kind := .embedded, spawn? := some fun _ _ => pure (recordingEngine got, info) }
  let old ← Ideil.Project.Trust.override.get
  Ideil.Project.Trust.override.set (some .off)
  try
    let plain := dir / "Proj" / "Plain.lean"
    let br ← EngineBridge.new cfg plain
    EngineBridge.openOp br .embedded plain
      { text := "import Std\n\ndef a := 1\n", readAt? := none } none 0 none
    let opened := (← got.get).size == 1
    -- a tab switch to a file of the same project that reaches the library
    let other := dir / "Proj" / "Other.lean"
    let sw ← thrown <| EngineBridge.switchOp br .embedded other
      { text := "import Proj.Part\n", readAt? := none } 1 none 0 true (← br.sh.engine.get)
    let some eng ← br.sh.engine.get | check "cad view: the built-in engine is made" false ""
    -- an edit below the header goes on; an edit that adds the import does not
    eng.update 2 "import Std\n\ndef a := 2\n"
    let ed ← thrown <| eng.update 3 "import Std\nimport CadView\n\ndef a := 2\n"
    let re ← thrown <| eng.refresh 4 "import CadView.Scene.Basic\n"
    let ve ← thrown <| discard <| eng.verify "import Proj.Other\n" .conLeche 1000
    eng.restart
    let texts ← got.get
    check "cad view: the built-in engine refuses a tab switch to a file that reaches the project's \
        own CadView" (opened && sw.contains "cadview") sw
    check "cad view: the built-in engine refuses an edit, a reload and a re-check whose imports \
        reach the project's own CadView"
      (ed.contains "cadview" && re.contains "cadview" && ve.contains "cadview")
      s!"{ed} {re} {ve}"
    check "cad view: the built-in engine never sees a text that reaches the project's own CadView, \
        and still gets the plain edit and the restart"
      (texts.size == 3 && !texts.any (fun t => (t.splitOn "CadView").length > 1 ||
        (t.splitOn "Proj.").length > 1) && texts.contains "import Std\n\ndef a := 2\n" &&
        texts.back? == some "restart") s!"{texts}"
    -- an open whose unsaved header reaches the library, in a file whose saved header does not
    let got2 ← IO.mkRef (#[] : Array String)
    let br2 ← EngineBridge.new
      { cfg with spawn? := some fun _ _ => pure (recordingEngine got2, info) } plain
    let un ← thrown <| EngineBridge.openOp br2 .embedded plain
      { text := "import Proj.Part\n", readAt? := none } none 0 none
    check "cad view: the built-in engine refuses an unsaved header that reaches the project's own \
        CadView" (un.contains "cadview" && (← got2.get).isEmpty) s!"{un} {← got2.get}"
  finally
    Ideil.Project.Trust.override.set old

/-- Runs `act` with this process's folder of CAD files (`Ideil.Project.CadWorker.hold`) in a
temporary folder rather than in the cache folder of `HOME`, then closes every session, which
removes the instance folder, and checks that nothing is left in the temporary folder. -/
def withSceneFolder (check : Check) (act : IO Unit) : IO Unit :=
  LeanTests.Support.withTempDir fun dir => do
    if (← folderRef.get).isSome then
      check "cad view: no folder of CAD files is held before the unit" false
        "another unit of this process holds one"
      return
    let r := dir / "cad-scenes"
    -- several views that open at the same moment, each in a thread of its own, get one folder
    let asked ← (List.range 16).mapM fun _ =>
      IO.asTask (prio := .dedicated) (folder (pure (some r)))
    let got ← asked.mapM fun t => do IO.ofExcept (← IO.wait t)
    let made ← try Ideil.Rt.IO.listDir r catch _ => pure #[]
    check "cad view: sixteen calls at the same time get one folder of CAD files, and one is made"
      (made.size == 1 && got.all fun g => match g with
        | .ok f => made.any fun n => f.path == r / n
        | .error _ => false) s!"{made}"
    match got.headD (.error "no answer") with
    | .error e => check "cad view: a folder of CAD files in a temporary folder" false e
    | .ok f =>
      let second ← hold (dir / "second")
      let same := (← folderRef.get).any (·.path == f.path)
      check "cad view: while a folder of CAD files is held, a second is refused and none is made"
        ((second matches .error _) && same && !(← (dir / "second").pathExists)) s!"{f.path}"
      try act finally closeAll
      let left ← try Ideil.Rt.IO.listDir r catch _ => pure #[]
      check "cad view: closing every session removes the instance folder of the CAD files"
        left.isEmpty s!"{left}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := withSceneFolder check do
  for layout in [false, true] do
    for (name, ok) in LeanTests.CadFit.casesFor layout do
      check s!"cad view: {name}, layout {layout}" ok ""
  drawn check
  switchBack check
  versions check
  projects check
  refusals check
  labels check
  words check
  failedCommand check
  capped check
  embedded check
  embeddedTexts check

end LeanTests.CadView
