/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Core.CadPicks
import Ideil.Core.CadWrite
import Ideil.Core.CodeWords
import Ideil.Core.SaveCheck
import Ideil.Core.TextOrigin
import Ideil.Lang.Lex
import Ideil.Term.Input
import Ideil.UI.CadBodies
import Ideil.UI.CadColor
import Ideil.UI.CadFeatures
import Ideil.UI.CadLoad
import Ideil.UI.CadLoftKind
import Ideil.UI.CadPick
import Ideil.UI.CadReady
import Ideil.UI.CadSketch
import Ideil.UI.Ndof

/-!
# The state of a CAD view

A CAD view is a read-only tab that shows one solid of a `.lean` document whose `#cad` commands
make solids. Its state (`Ideil.UI.Cad.Pane`) is pure data: the document's text that the view hands
to the CAD worker under a version of its own, the solids of the document, the solid picked, the
camera, and the last list, scene and picture that the worker gave. The shell asks the worker
(`Ideil.UI.App.Cad`); the reducer takes its answers (`Ideil.UI.RunCad`); this module says what the
view needs next (`Pane.next?`) and where each thing is drawn (`Pane.geom`, `Pane.segments`).

* **Versions.** `Pane.version` counts the texts that the view took from its document, one more for
  each; it is never the tab's own version. When the project behind the document changed, the view
  asks again about the same text under its next version (`Pane.again`). An answer counts only for
  the version it names, and an answer for another version is dropped. A picture or a scene of an
  older version stays on screen, marked out of date, until the new one comes.
* **What is asked.** First the list of the document's solids, then the scene of the solid picked
  and then coarse and full pictures along the camera and up directions, on the CPU path.
  The marks of a picture belong only to its scene, identified by its content hash.
* **The edges over it.** The scene's edges are projected once for a scene and a basis
  (`Overlay`): the picture's own `right` and `up` when a picture is shown, so that the lines lie
  on it, else the camera's. Drawing places them by an affine map (`Pane.geom`).
* **The 3D pass.** A scene with triangles is drawn by the GUI's 3D pass on the GPU, the edges with
  it, and no picture is asked for. The GUI shell says what the pass did with the scene shown
  (`GpuNote`, `Pane.gpu`): drawn into a 3D target, or why not, and then the view asks for the
  picture of the CPU and draws the edges over it as above.
* **Labels.** Everything the view shows is approximate. The view keeps no label of a scene: the
  shell gives it a scene's box, triangles, edges, stated deviation and message only (`Shape`).

## Main definitions

* `Ideil.UI.Cad.Pane`: the state of a CAD view; `Pane.next?`: what to ask for next.
* `Ideil.UI.Cad.pictureWay`: the two directions as binary64 words.
* `Ideil.UI.Cad.Overlay`, `Pane.refreshOverlay`: the edges projected.
* `Ideil.UI.Cad.Pane.geom`, `Pane.segments`: the picture's square and the lines, in points.
* `Ideil.UI.Cad.GpuNote`, `Pane.gpuWanted`, `Pane.gpuShown?`: the 3D pass's part.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- True if the line `l` holds a `#cad` or a `#sketch` command: `#cad`, say, is a word of its code
(`Core.codeWords`, outside a `--` comment). It can be at the start of the line, after `… in`
(`set_option cad.timeout 60000 in #cad part`) or have its term glued to it (`#cad(part)`).
`#cadence` is another word. A line without `#` is not split into words. -/
def lineHasCad (l : String) : Bool :=
  l.contains '#' && ["#cad", "#sketch"].any (Core.codeWords l).contains

/-- For each of `lines`, a whole document's or its first lines, whether it holds a `#cad` or a
`#sketch` command: `lineHasCad` of the line without its comments, doc comments and strings, which
can go over several lines (`Lang.Lex.scanLine`). A comment that speaks of `#cad` is no command. -/
def commandLines (lines : Array String) : Array Bool := Id.run do
  let mut out := Array.mkEmpty lines.size
  let mut st := Lang.Lex.State.normal
  for l in lines do
    let (spans, next) := Lang.Lex.scanLine st l
    st := next
    out := out.push <| lineHasCad l && Id.run do
      let mut cs := l.toList.toArray
      for sp in spans do
        if sp.kind matches .comment | .docComment | .string | .char then
          for i in [sp.start:sp.stop] do cs := cs.setIfInBounds i ' '
      return lineHasCad (String.ofList cs.toList)
  return out

/-- Preview side in pixels. -/
def previewSize : Nat := 96

/-- Settled side in pixels. -/
def pictureSize : Nat := 384

/-- The largest number of line segments of the edges that a view draws; the rest are left out and
the view says so. Each segment is one entry of the GUI's op store (`PxFrame.opMax`, 262 144 entries
in a frame): two views side by side at this bound take half of it, so the chrome drawn after them
and the formulas still fit. -/
def maxSegments : Nat := 65536

/-- One solid of the document: the definition of a `#cad` command, and the line of its term. -/
structure Solid where
  /-- The definition that holds the command's term. -/
  decl : Lean.Name
  /-- The line of the term's start (from 0), when the worker's range of it was a range of the
  document. -/
  line? : Option Nat := none
  /-- True for a sketch, the definition of a `#sketch` command. -/
  sketch : Bool := false
  /-- The end of its term, a line and a column from 0, with the line. -/
  stop? : Option (Nat × Nat) := none
  deriving Repr, BEq, Inhabited

/-- A format of the files that an export writes. -/
inductive FileFormat where
  /-- 3MF, for a 3D printer. -/
  | threeMf
  /-- Binary STL, for a 3D printer. -/
  | stl
  /-- STEP, for another CAD program. -/
  | step
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The extension of a file of the format `f`. -/
def FileFormat.extension : FileFormat → String
  | .threeMf => "3mf"
  | .stl => "stl"
  | .step => "step"

/-- The files that the user asks an export for. -/
structure PrintJob where
  /-- The definition of the solid, the loft or the part. -/
  decl : Lean.Name
  /-- The name of the files, without an extension: the title of the whole. -/
  name : String
  /-- The folder that they go into. -/
  folder : System.FilePath
  /-- Their format. -/
  format : FileFormat
  /-- The wanted accuracy of triangles in millimetres, as a binary64 word; none for STEP. -/
  deviation : UInt64 := 0
  /-- The bodies, by name; empty for all of them. -/
  only : Array String := #[]
  /-- The selected names in scene order, including when `only` denotes all. -/
  selected : Array String := #[]
  /-- How many bodies the part has, `0` for a single solid. -/
  bodies : Nat := 0
  /-- One file with all bodies, else one for each. -/
  joined : Bool := true
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A file of an export that is made and not yet written. -/
structure PrintFile where
  /-- Where it goes. -/
  path : System.FilePath
  /-- Its size in bytes. -/
  bytes : Nat
  /-- What the user needs to know first of it, one line for each body. -/
  brief : Array String
  /-- What else was found, in lines for the user. -/
  words : Array String
  /-- What is at the path now. -/
  found : Ideil.Core.Found := .absent
  deriving Repr, BEq, Inhabited

/-- What became of the files of an export (`Ask.print`, `Ask.printSave`). -/
inductive PrintEnd where
  /-- They are made, and nothing is written. -/
  | made (files : Array PrintFile)
  /-- A new worker drew the part before making files. The view checks the entire scene and
  the observed imports before sending the export to it. -/
  | redrawn (worker run : Nat) (hash : String) (names : Array String) (sameImports : Bool)
  /-- They are written. -/
  | saved (paths : Array System.FilePath)
  /-- It stopped for the reason `why`; the files `saved` are written, and no other. -/
  | refused (why : String) (saved : Array System.FilePath := #[])
  deriving Repr, BEq, Inhabited

/-- What an export belongs to, from OK to the written files: one text of the document, one session
of the CAD worker and one request. The files are of no use once one of them is another
(`State.exportStale?`). -/
structure Export where
  /-- The number of the change of the view that asked (`Pane.writings`). -/
  serial : Nat
  /-- The document tab's identity and edit generation of the text. -/
  gen : Option (Nat × Nat)
  /-- The version of the view with that text. -/
  version : Nat
  /-- The session (`Pane.sid`). -/
  sid : Nat
  /-- The text that the view handed to the session. -/
  text : String
  /-- The start number of the worker that drew the scene, within that session. -/
  worker : Nat
  /-- A worker can replace its engine process without changing the worker number. -/
  run : Nat := 0
  /-- The complete scene at the resolution and in the body order used at OK. -/
  sceneHash : String := ""
  /-- The drawing resolution to repeat after a restart. -/
  divisions : Nat := settledDivisions
  /-- Body names in the scene, including hidden bodies. -/
  names : Array String := #[]
  /-- Only one automatic redraw is allowed per request. -/
  retried : Bool := false
  /-- The definition, selection and destination confirmed with OK. -/
  job : PrintJob
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A request of a CAD view to the CAD worker. -/
inductive Ask where
  /-- The solids and sketches of the document at `version`. -/
  | list (version : Nat)
  /-- The scene of `decl`, with the deviation one of `divisions` parts of the recipe box. -/
  | scene (version : Nat) (decl : Lean.Name) (divisions : Nat)
  /-- A picture at `size` pixels with one mark for each point of the named scene, without the
  bodies `hidden`. -/
  | picture (version : Nat) (decl : Lean.Name) (way : Array UInt64) (size : Nat)
      (sceneHash : String) (points : Nat) (hidden : Array String := #[])
  /-- The links of the scene shown. -/
  | links (version : Nat) (decl : Lean.Name) (sceneHash : String)
  /-- The kinds that the loft `decl` can have. -/
  | loft (version : Nat) (decl : Lean.Name)
  /-- The sketch `decl` as it stands in the document. -/
  | sketch (version : Nat) (decl : Lean.Name)
  /-- The numeric answer while a point of the sketch is dragged: `serial` counts the moves, and
  `drag` is the name of the drag (`MoveCount.before`). -/
  | drag (version : Nat) (decl : Lean.Name) (drag serial point : Nat) (x y : UInt64)
  /-- The commands and the features of the document. -/
  | features (version : Nat)
  /-- What leancad gives for the feature `decl`. -/
  | state (version : Nat) (decl : Lean.Name)
  /-- The picks that mean the edges and faces of the solid `decl`. -/
  | picks (version : Nat) (decl : Lean.Name)
  /-- The edits that change the features of the document; `serial` counts the changes asked. -/
  | edit (version serial : Nat) (edit : Ideil.Core.Cad.FeatureEdit)
  /-- The files of the export `job`, made and not yet written. -/
  | print (version : Nat) (job : PrintJob)
  /-- The files of the export that was made last, as the change `serial`, are written: each when
  what is at its path is the one of `found`. -/
  | printSave (version serial : Nat) (found : Array Ideil.Core.Recorded)
  deriving Repr, BEq, Inhabited

/-- Files of an export that the CAD worker makes, or that are being written. -/
structure Exporting where
  /-- What the export belongs to. -/
  of : Export
  /-- The request: `Ask.print` or `Ask.printSave`. -/
  ask : Ask
  /-- The number under which the shell sent it, once it did. -/
  request? : Option Nat := none
  /-- True when it must not begin to write any more: the text changed after the request to write was
  sent. Files whose writing had begun are written to the last one. -/
  stop : Bool := false
  deriving Repr, BEq, Inhabited

/-- The picks of a solid, as the CAD worker gave them. -/
structure PartNames where
  /-- The version of the document. -/
  version : Nat
  /-- The solid. -/
  decl : Lean.Name
  /-- What a click on each of its edges and faces can write. -/
  picks : Ideil.Core.Cad.PartPicks
  deriving Repr, BEq, Inhabited

/-- The version a request is about. -/
def Ask.version : Ask → Nat
  | .list v | .scene v .. | .picture v .. | .links v .. | .loft v _ | .sketch v _
  | .drag v .. | .features v | .state v _ | .picks v _ | .edit v .. | .print v _
  | .printSave v .. => v

/-- What becomes of the edits that the worker computes. -/
inductive EditUse where
  /-- They are written into the document, as one undo step. -/
  | write
  /-- They stay with the view, for a preview; the document does not change. -/
  | keep
  deriving Repr, BEq, Inhabited

/-- A change of the features that was asked and is not made yet. -/
structure Writing where
  /-- Its number among those of the view. -/
  serial : Nat
  /-- What is asked. -/
  edit : Ideil.Core.Cad.FeatureEdit
  /-- The document's tab and edit generation at which it was asked: the only text that it is made
  in. -/
  gen : Nat × Nat
  /-- What becomes of the edits. -/
  use : EditUse := .write
  deriving Repr, BEq, Inhabited

/-- How the last change of the features that was asked ended. -/
structure Written where
  /-- `Writing.serial`. -/
  serial : Nat
  /-- The edits, or why there are none. -/
  result : Except String Ideil.Core.Cad.FeatureEdits
  deriving Inhabited

/-- The layers of a CAD view that take the pointer, in their order. -/
inductive Layer where
  /-- An open ring, or a press that may open one. -/
  | ring
  /-- A sketch tool or a drag of a sketch point. -/
  | sketch
  /-- Turning, moving, zooming. -/
  | camera
  /-- Pointing and selecting. -/
  | select
  deriving Repr, BEq, Inhabited

/-- The plane of a view: the directions to the right and up on the screen. -/
structure Basis where
  /-- To the right on the screen. -/
  right : Vec3 := ⟨1, 0, 0⟩
  /-- Up on the screen. -/
  up : Vec3 := ⟨0, 0, 1⟩
  deriving Repr, Inhabited

instance : BEq Basis where
  beq a b := V.same a.right b.right && V.same a.up b.up

/-- The basis of the camera `c`. -/
def Basis.ofCamera (c : Camera) : Basis := { right := c.right, up := c.up }

/-- A picture of the CAD worker, as the view shows it. -/
structure Picture where
  /-- The version of the document it shows. -/
  version : Nat
  /-- The solid. -/
  decl : Lean.Name
  /-- The direction it was asked along. -/
  way : Array UInt64
  /-- The scene identifier of the request. -/
  sceneHash : String := ""
  /-- One visibility mark per edge point in scene order. -/
  marks : String := ""
  /-- The bodies that are not in it. -/
  hidden : Array String := #[]
  /-- Round trip for this picture, which limits the cost of refinement. -/
  elapsedMs : Nat := 0
  /-- Its pixels each way. -/
  size : Nat
  /-- The key of its bytes in the picture store of the GUI (`Ideil.UI.ImageStore`). -/
  key : String
  /-- Its frame, thirteen numbers (`Ideil.Project.CadWorker.frameOk`): `right`, `up`, `view`, the
  centre `x` and `y` along `right` and `up`, `half` and `step`. -/
  frame : Array Float
  deriving Repr, BEq, Inhabited

namespace Picture

/-- The picture's basis: the first six numbers of its frame. -/
def basis (p : Picture) : Basis :=
  let f := p.frame
  { right := ⟨f[0]!, f[1]!, f[2]!⟩, up := ⟨f[3]!, f[4]!, f[5]!⟩ }

/-- The centre of the picture along its `right` and `up`. -/
def centre (p : Picture) : Float × Float := (p.frame[9]!, p.frame[10]!)

/-- Half the side of the picture's square, in the units of the scene. -/
def half (p : Picture) : Float := p.frame[11]!

end Picture

/-- A scene of the CAD worker, decoded. `id` tells scenes apart (two scenes are equal when their
`id`s are). -/
structure SceneData where
  /-- A number that no other scene of this view has. -/
  id : Nat
  /-- The version of the document it shows. -/
  version : Nat
  /-- The solid. -/
  decl : Lean.Name
  /-- The scene's geometry. -/
  scene : Shape
  /-- The divisions of the longest side of the recipe box that it was asked with. -/
  divisions : Nat := settledDivisions
  /-- The start number of the worker that drew this scene, within the session. -/
  worker : Nat := 0
  /-- The process run of that worker. -/
  run : Nat := 0
  deriving Inhabited

instance : BEq SceneData := ⟨fun a b => a.id == b.id⟩
instance : Repr SceneData :=
  ⟨fun s _ => s!"scene {s.id} v{s.version} {s.decl} ({s.scene.edges.size} edges)"⟩

/-- A scene as a message of the shell carries it (`AppMsg.cadSceneRead`). Two are equal when their
boxes, their counts of edges and their messages are. -/
structure SceneMsg where
  /-- The scene's geometry. -/
  scene : Shape
  /-- See `SceneData.worker`. -/
  worker : Nat := 0
  /-- See `SceneData.run`. -/
  run : Nat := 0
  /-- See `SceneData.divisions`. -/
  divisions : Nat := settledDivisions
  /-- For a preview: what it adds and cuts away (`Diff.of`). -/
  marks : Array (Part × Mark) := #[]
  /-- For a preview: true when it changes nothing. -/
  same : Bool := false
  deriving Inhabited

instance : BEq SceneMsg where
  beq a b := a.scene.edges.size == b.scene.edges.size && a.scene.tris.size == b.scene.tris.size &&
    a.scene.message == b.scene.message && a.scene.box.lo.x == b.scene.box.lo.x &&
    a.scene.box.hi.x == b.scene.box.hi.x

instance : Repr SceneMsg :=
  ⟨fun s _ => s!"<scene of {s.scene.tris.size / 3} triangles, {s.scene.edges.size} edges>"⟩

/-- The edges of a scene projected on a basis: for each edge, its points along `right` and `up`,
two numbers each. -/
structure Overlay where
  /-- The scene projected (`SceneData.id`); `0` for none. -/
  sceneId : Nat := 0
  /-- The basis. -/
  basis : Basis := {}
  /-- The polylines, `u₀ v₀ u₁ v₁ …` each. -/
  lines : Array FloatArray := #[]
  /-- True when the scene had more than `maxSegments` segments and some were left out. -/
  cut : Bool := false
  /-- True for each line that is not drawn, as its body is hidden; empty when all are drawn. -/
  hidden : Array Bool := #[]
  deriving Inhabited

/-- The edges of `s` projected on `b`, at most `maxSegments` segments in all. -/
def Overlay.of (s : SceneData) (b : Basis) : Overlay := Id.run do
  let mut lines : Array FloatArray := #[]
  let mut segs := 0
  let mut cut := false
  let mut hidden : Array Bool := #[]
  for h : i in [0:s.scene.edges.size] do
    let e := s.scene.edges[i]
    let n := e.size / 3
    if n < 2 then continue
    let drawn := s.scene.edgeShown i
    if drawn && segs + (n - 1) > maxSegments then
      cut := true
      break
    if drawn then segs := segs + (n - 1)
    unless s.scene.bodies.isEmpty do hidden := hidden.push !drawn
    let mut uv : FloatArray := .empty
    for i in [0:n] do
      let p : Vec3 := ⟨e.get! (3 * i), e.get! (3 * i + 1), e.get! (3 * i + 2)⟩
      uv := (uv.push (V.dot p b.right)).push (V.dot p b.up)
    lines := lines.push uv
  return { sceneId := s.id, basis := b, lines, cut, hidden }

/-- What the GUI's 3D pass did with a scene of a view (`Pane.gpu`), as the GUI shell reports it
(`State.cadGpuNoted`). -/
structure GpuNote where
  /-- The scene (`SceneData.id`). -/
  scene : Nat
  /-- The picture key of the 3D target that shows the scene, when the pass drew it. -/
  target : String := ""
  /-- Why the pass does not draw the scene, when it does not: the view then shows the picture of
  the CPU. Empty when it draws it. -/
  why : String := ""
  /-- The number of the pass's draws of the view: each new draw makes the frame that shows it. -/
  draws : Nat := 0
  /-- True when the pass drew the scene but not every mark: there were more than it takes. -/
  marksCut : Bool := false
  deriving Repr, BEq, Inhabited

/-! ## The picture's direction -/

/-- `x` rounded to the nearest integer (halves away from zero). -/
def roundInt (x : Float) : Int :=
  if x ≥ 0 then Int.ofNat (x + 0.5).floor.toUInt64.toNat
  else -Int.ofNat (-x + 0.5).floor.toUInt64.toNat

/-- Send both axes without decimal rounding, also for a rolled camera or a pole. -/
def pictureWay (c : Camera) : Array UInt64 :=
  #[c.dir.x, c.dir.y, c.dir.z, c.up.x, c.up.y, c.up.z].map Float.toBits

/-! ## The view -/

/-- A request to look for one tagged face after one edit. It contains no scene or face number.
Only fresh links can turn it into a new selection. -/
structure FaceSource where
  /-- The tab and generation for which the request is valid. -/
  gen : Nat × Nat
  /-- The solid. -/
  decl : Lean.Name
  /-- Its body, if any. -/
  body : String
  /-- The tags of the face. -/
  tags : Array String
  /-- The kind of surface. -/
  surface : String
  /-- The piece of the local definition that made this face. -/
  key : String
  /-- The range of that piece. -/
  span : TextRange
  /-- The complete line that holds that piece. -/
  line : String
  /-- The positions in triangle order. These can veto a changed surface, never select it. -/
  corners : Array (UInt64 × UInt64 × UInt64)
  deriving BEq

/-- The state of a CAD view (see the module docstring). -/
structure Pane where
  /-- The document. -/
  src : System.FilePath := ""
  /-- The view's own version of the document's text: one more for each text it took, and for each
  time that it asks again because the project changed (`again`). -/
  version : Nat := 0
  /-- The text of `version`. -/
  text : String := ""
  /-- The place at which the text was read (`Ideil.Core.Document.readAt`). Workspace trust asks
  about it before the CAD worker gets the text. -/
  readAt : Option Ideil.Core.TextOrigin := none
  /-- The document tab's identity and edit generation (`EditorDoc.uid`, `EditorDoc.editGen`) that
  `text` was taken at: a tab closed and opened again is another tab, whatever its generation. -/
  srcGen : Option (Nat × Nat) := none
  /-- Take the document's text again at this `nowMs` or later (the edits are debounced): set at an
  edit, and moved on at each later edit, so the text is taken once the typing pauses. -/
  dueAt : Option Nat := none
  /-- The document tab's identity and edit generation that `dueAt` was set for: an edit after it
  moves `dueAt` on. -/
  dueGen : Option (Nat × Nat) := none
  /-- True while no tab holds the document (its tab was closed, or its file renamed): the view
  shows the last text it took, and says so. -/
  srcGone : Bool := false
  /-- The line of the `#cad` command the view was opened from: its solid is picked first. -/
  pickLine : Option Nat := none
  /-- The line of the `#cad` command that the view was opened from, when that command gave no solid
  at the last list (its term has an error, say): the view then shows none, and says so. -/
  noneAt : Option Nat := none
  /-- The solids of the document, from the last list. -/
  solids : Array Solid := #[]
  /-- The version of the last list. -/
  listed : Option Nat := none
  /-- The solid shown. -/
  pick : Option Lean.Name := none
  /-- True while the view is the picture of the CAD layout: the ribbon has its buttons, and the rows
  of the text have its solids. -/
  inLayout : Bool := false
  /-- The controller status shown with the label of this tab. -/
  controller : Ndof.Status := .absent
  /-- Wait for this tick in milliseconds before requesting another CPU picture. -/
  pictureAfter : Nat := 0
  /-- Use the chosen framing even when it crops the CPU picture. -/
  manualFrame : Bool := false
  /-- The camera. -/
  camera : Camera := {}
  /-- True once the camera was fitted to a scene's box. -/
  fitted : Bool := false
  /-- The last scene. -/
  scene : Option SceneData := none
  /-- The last picture. -/
  picture : Option Picture := none
  /-- The names of the bodies that the user hides, also of ones that the scene does not have. -/
  hidden : Array String := #[]
  /-- The edges of the shown scene, projected (`refreshOverlay`). -/
  overlay : Overlay := {}
  /-- The requests that failed, with why (in the worker's words or the view's). -/
  failed : Array (Ask × String) := #[]
  /-- Why the document's folder gets nothing evaluated (workspace trust refuses it), when it does
  not. -/
  restricted : Option String := none
  /-- The number of the shell's session of the CAD worker that answers for this view (`0`: none
  yet). Answers of another session are dropped. -/
  sid : Nat := 0
  /-- The number of the request that the shell sent and whose answer has not come, if one. -/
  asking : Option Nat := none
  /-- What the session waits for before the document is elaborated, in words (`loadingText?`). -/
  loading : Option String := none
  /-- Since when the view waits for a scene or for its next body (`State.nowMs`), if it does. -/
  waitFrom? : Option Nat := none
  /-- The seconds since `waitFrom?`, as the view says them. -/
  waitSecs : Nat := 0
  /-- The number of scenes taken (`SceneData.id`). -/
  scenes : Nat := 0
  /-- What the GUI's 3D pass did with a scene of the view, the last it reported. -/
  gpu : Option GpuNote := none
  /-- The clock (`State.nowMs`) when the shell sent the request of `asking`. -/
  askedAt : Nat := 0
  /-- The last whole scenes of the parts that the view showed before the one it shows, the newest
  last, one for each part (`leaving`). -/
  kept : Array SceneData := #[]
  /-- The parts selected and pointed at. -/
  sel : Selection := {}
  /-- An unchanged source to look for once the next generation has its own links. -/
  seek? : Option FaceSource := none
  /-- Which source text made the parts of a scene (`shownLinks?`). -/
  links : Option Links := none
  /-- Ask for the links of the scene shown. -/
  wantLinks : Bool := Ready.links
  /-- What a click on the edges and faces of a solid can write (`shownPicks?`). -/
  picks : Option PartNames := none
  /-- Ask for the picks of the scene shown: a form takes edges or faces. -/
  wantPicks : Bool := false
  /-- The kinds that the loft shown can have, of the text of its version. -/
  loft : Option LoftData := none
  /-- The features of the document, and the one up to which the part is shown. -/
  parts : Parts := {}
  /-- Ask for the features. -/
  wantFeatures : Bool := Ready.features
  /-- The files of an export that are to be made or written. -/
  printing : Option Exporting := none
  /-- The scenes to ask for. -/
  load : Load := {}
  /-- The layer that took a press and gets every event until the release. -/
  owner : Option Layer := none
  /-- The button of the press that `owner` took. -/
  ownerButton : Ideil.Term.MouseButton := .none
  /-- Sketch mode. -/
  sketch : SketchPane := {}
  /-- The numbers of the moves of its points. They go on when another sketch is shown. -/
  moves : MoveCount := {}
  /-- The change of the features that waits for the worker's edits (`State.writeFeature`). -/
  writing? : Option Writing := none
  /-- The end of the last such change. -/
  written? : Option Written := none
  /-- The number of the changes asked so far. -/
  writings : Nat := 0
  /-- The serial of the last export. A feature edit or a preview advances only `writings`. -/
  lastExport : Nat := 0
  deriving Inhabited

namespace Pane

/-- The two camera axes of the request. -/
def way (p : Pane) : Array UInt64 := pictureWay p.camera

/-- Why the request `a` failed, when it did. -/
def failure? (p : Pane) (a : Ask) : Option String := (p.failed.find? (·.1 == a)).map (·.2)

/-- True when what is picked is a sketch: that of a `#sketch` command, or a feature. -/
def picksSketch (p : Pane) : Bool :=
  (p.solids.any fun d => d.sketch && p.pick == some d.decl) ||
    ((p.parts.upTo?.filter (some · == p.pick)).bind p.parts.find?).any (·.kind == .sketch)

/-- The last solid above the sketch picked, which is seen behind it. -/
def behind? (p : Pane) : Option Lean.Name := do
  let f ← p.parts.list?
  let i ← f.features.findIdx? (some ·.decl == p.pick)
  return (← (f.features.extract 0 i).findRev? fun x => x.shows && !x.broken).decl

/-- The solid whose scene is shown: the one picked, or the one behind the sketch picked. -/
def sceneOf? (p : Pane) : Option Lean.Name := if p.picksSketch then p.behind? else p.pick

/-- The scene shown: the last one, when it is of the solid to show. -/
def shownScene? (p : Pane) : Option SceneData := p.scene.filter (some ·.decl == p.sceneOf?)

/-- The scene shown when it has triangles: the one the 3D pass draws, unless it refused it. -/
def meshScene? (p : Pane) : Option SceneData := p.shownScene?.filter (·.scene.hasTriangles)

/-- Why the 3D pass does not draw the scene shown, when the GUI reported that it does not. -/
def gpuRefused? (p : Pane) : Option String := do
  let sc ← p.meshScene?
  let n ← p.gpu
  if n.scene == sc.id && !n.why.isEmpty then some n.why else none

/-- True when the 3D pass is to draw the scene shown: it has triangles, and the GUI did not report
that the pass refused it. No picture is then asked for or shown, and no edge is drawn over one. -/
def gpuWanted (p : Pane) : Bool := p.meshScene?.isSome && p.gpuRefused?.isNone

/-- What the GUI reported of the 3D pass's draw of the scene shown, when it drew it. -/
def gpuShown? (p : Pane) : Option GpuNote := do
  let sc ← p.meshScene?
  let n ← p.gpu
  if n.scene == sc.id && n.why.isEmpty && !n.target.isEmpty then some n else none

/-- The picture shown: the last one, when it is of the solid picked and along the camera's
direction, and the 3D pass is not to draw the scene shown. It may be of an older version
(`outOfDate`). -/
def shownPicture? (p : Pane) : Option Picture := do
  if p.gpuWanted then none
  let pic ← p.picture
  let d ← p.pick
  let sc := p.shownScene?
  guard (pic.decl == d && pic.way == p.way)
  if pic.sceneHash.isEmpty then
    guard sc.isNone
  else
    guard (sc.any fun a => a.version == pic.version && a.scene.sceneHash == pic.sceneHash &&
      a.scene.hiddenNames == pic.hidden)
  return pic

/-- True when what is shown is of an older version than the view's (an older text of the document,
or the project before it changed), or of the view's version while the document was edited since and
the view waits to take its new text (`dueAt`), or while its source tab is closed. -/
def outOfDate (p : Pane) : Bool :=
  if p.srcGone then true else
  -- (the part behind a sketch is of the text above it, which a change of the sketch leaves)
  if p.picksSketch then
    p.dueAt.isSome || p.sketch.leftover || p.sketch.data?.any (·.version != p.version) ||
      (p.sketch.behind? != some p.sketch.above && p.shownScene?.any (·.version != p.version))
  else
  p.dueAt.isSome || (p.shownPicture?.any (·.version != p.version)) ||
    (p.shownScene?.any (·.version != p.version))

/-- True while the view shows the part as it was before a change of the text. That picture can be
turned; no part of it is picked, and nothing that is known of it is said. -/
def showsBefore (p : Pane) : Bool :=
  !p.picksSketch && p.outOfDate && p.shownScene?.isSome

/-- The most parts whose scenes are kept. -/
def maxKept : Nat := 4

/-- `p` with its scene kept for when the view shows that part again. A scene that lacks bodies does
not take the place of a whole one. -/
def leaving (p : Pane) : Pane :=
  match p.shownScene? with
  | none => p
  | some sc =>
    -- (the picture up to a refused step can still be that of the text before, under another name)
    let borrowed := p.parts.stopped?.isSome && sc.version != p.version
    if p.picksSketch || sc.scene.coming > 0 || borrowed then p else
    let kept := (p.kept.filter (·.decl != sc.decl)).push sc
    { p with kept := kept.extract (kept.size - min kept.size maxKept) }

/-- `p` with nothing kept of the part `decl`: the new text gives none. -/
def forget (p : Pane) (decl : Lean.Name) : Pane :=
  { p with kept := p.kept.filter (·.decl != decl) }

/-- The basis the edges are projected on: the shown picture's, else the camera's. -/
def basis (p : Pane) : Basis :=
  match p.shownPicture? with
  | some pic => pic.basis
  | none => .ofCamera p.camera

/-- `p` with its overlay made again when the shown scene or the basis changed (and emptied when no
scene is shown, or when the 3D pass draws the scene with its edges). The work is linear in the
scene's points, once for each change. -/
def refreshOverlay (p : Pane) : Pane :=
  match p.shownScene? with
  | none => if p.overlay.sceneId == 0 then p else { p with overlay := {} }
  | some sc =>
    if p.gpuWanted then (if p.overlay.sceneId == 0 then p else { p with overlay := {} }) else
    let b := p.basis
    if p.overlay.sceneId == sc.id && p.overlay.basis == b then p
    else { p with overlay := .of sc b }

/-- Frame all bodies currently shown, unless the user chose the framing. This also
applies when the stream ends early or a visibility command changes the box. -/
def fitVisible (p : Pane) (scene : Shape) : Pane :=
  if p.manualFrame then p else
  match p.camera.fit? scene.box with
  | some camera => { p with camera, fitted := true }
  | none => p

/-- Start at the first available box and make one correction when all the bodies have
arrived. The camera stays put during intermediate arrivals and after a manual move. -/
def fitScene (p : Pane) (scene : Shape) : Pane :=
  if p.fitted && scene.coming != 0 then p else p.fitVisible scene

/-- `p` with the bodies named in `hidden` hidden, and no others. The scene shown is a new one for
what draws it, and its parts keep their places; a part of a hidden body is no longer selected. The
work is linear in the bodies. -/
def withHidden (p : Pane) (hidden : Array String) : Pane :=
  let p := { p with hidden }
  match p.scene with
  | none => p
  | some sc =>
    let scene := sc.scene.hiding hidden
    let id := p.scenes + 1
    let on (q : Part) : Bool := match q with
      | .face i => scene.faceShown i
      | .edge i => scene.edgeShown i
    let sel := p.sel
    -- (while the selection waits for the links of a new scene, its parts are not known yet)
    let sel := if sel.waits sc.id then sel else
      let kept := (sel.picked.zip sel.shown).filter (on ·.2)
      { sel with picked := kept.map (·.1), shown := kept.map (·.2), scene := id }
    let sel := { sel with pointed := none, fromText := #[], cursor? := none }
    let p := { p with scene := some { sc with id, scene }, scenes := id, sel }
    (if p.picksSketch then p else p.fitVisible scene).refreshOverlay

/-- The links of the scene shown, `none` while the view is out of date or they have not come. -/
def shownLinks? (p : Pane) : Option Links := do
  if p.outOfDate then none
  let sc ← p.shownScene?
  p.links.filter fun l => !l.sceneHash.isEmpty && l.sceneHash == sc.scene.sceneHash

/-- The picks of the edges and faces of the scene shown, `none` while the view is out of date or
they have not come. A list of another length than the scene's belongs to another drawing of it. -/
def shownPicks? (p : Pane) : Option Ideil.Core.Cad.PartPicks := do
  if p.outOfDate then none
  let sc ← p.shownScene?
  let x ← p.picks
  if x.version != sc.version || x.decl != sc.decl then none
  if x.picks.edges.size != sc.scene.edgeParts.size || x.picks.faces.size != sc.scene.faces.size then
    none
  return x.picks

/-- Why a scene failed that the user stopped. -/
def stoppedDrawing : String := "the drawing was stopped"

/-- Why a scene failed that took too long. -/
def lateDrawing : String := "the drawing took too long"

/-- True for a scene that ended before it was whole (`stoppedDrawing`, `lateDrawing`), and not by a
refusal. -/
def isHalt (why : String) : Bool := why == stoppedDrawing || why == lateDrawing

/-- Why the drawing of the solid picked ended before it was whole, when it did (`isHalt`). Nothing
more is computed for the picture until Refresh View or another text. -/
def halted? (p : Pane) : Option String :=
  p.failed.findSome? fun (a, why) => match a with
    | .scene v d _ => if v == p.version && p.pick == some d && isHalt why then some why else none
    | _ => none

/-- The text above the sketch picked, as a hash. -/
def aboveSketch (p : Pane) : UInt64 :=
  let line := ((p.pick.bind p.parts.find?).map (·.span.start.line)).getD 0
  hash (((p.text.splitOn "\n").take line))

/-- `p` with the hash of the text above the sketch picked. -/
def ofAbove (p : Pane) : Pane :=
  if p.picksSketch then { p with sketch := { p.sketch with above := p.aboveSketch } } else p

/-- True when the kinds of a loft are asked for: the document speaks of lofts. -/
def asksLoft (p : Pane) : Bool := (p.text.splitOn "Loft").length > 1

/-- The kinds that the loft shown can have, also when leancad refuses it, in the last text that the
view read. -/
def shownLoft? (p : Pane) : Option LoftData := p.loft.filter (some ·.decl == p.pick)

/-- Why the request for the state of a feature failed that took too long. -/
def lateState : String := "the state took too long"

/-- Why the state of the feature `decl` for the text that the view has read is not asked for any
more: its request took too long, or failed twice. One that failed once is sent again, since the
worker can end for another reason than that request, as when it runs out of memory. -/
def stateFailure? (p : Pane) (decl : Lean.Name) : Option String := do
  let whys := (p.failed.filter (·.1 == .state p.version decl)).map (·.2)
  if whys.contains lateState then lateState else if whys.size < 2 then none else whys.back?

/-- Why there is no state of the feature `decl` for the text that the view has read and none is
asked for: `stateFailure?`, or the drawing ended early (`halted?`). -/
def unmeasured? (p : Pane) (decl : Lean.Name) : Option String :=
  if p.parts.lacksState p.version decl then p.stateFailure? decl <|> p.halted? else none

/-- The next request about the features of the document at the view's version: the list, which costs
no geometry, or with `state` the state of a feature (`Parts.nextState?`). A request for a state that
was lost is sent once more (`stateFailure?`). -/
def nextFeature? (p : Pane) (state : Bool) : Option Ask := do
  if !p.wantFeatures || p.listed != some p.version then none
  if state then
    (p.parts.nextState? p.version fun d => (p.stateFailure? d).isSome).map (Ask.state p.version)
  else
    let a := Ask.features p.version
    if (p.parts.of? p.version).isSome || (p.failure? a).isSome then none else some a

/-- True while the worker is still to say the state of the feature `decl` for the text that the view
has read. -/
def awaitsState (p : Pane) (decl : Lean.Name) : Bool :=
  p.restricted.isNone && p.halted?.isNone && p.wantFeatures && p.listed == some p.version &&
    p.parts.lacksState p.version decl && (p.stateFailure? decl).isNone

/-- What is known of the feature `decl` now: `outOfDate` also while the text was edited since. -/
def featureState (p : Pane) (decl : Lean.Name) : Ideil.Core.Cad.Built :=
  match p.parts.stateOf p.version decl with
  | .notChecked => .notChecked
  | b => if p.srcGone || p.dueAt.isSome then .outOfDate else b

/-- The next request for what the view draws, or `none` when it has what it needs or a request
failed. The order is: a confirmed export, a change of the features of the text that the view has,
the newest move of a dragged sketch point, the list for the view's version, the sketch picked,
the scenes of the solid picked from coarse to settled (`Load.next?`), after the first one the names
of its edges and faces while a form takes them (in the CAD layout always for several bodies), for
which the user waits, and the states of the features that are wanted, the links of the scene,
the kinds that it can have when it is a loft, and then its picture along the camera's direction,
unless the 3D pass is to draw the scene shown (`gpuWanted`). Nothing is asked in a folder that is
not trusted. -/
def nextShown? (p : Pane) : Option Ask := do
  if p.restricted.isSome || p.version == 0 then none
  -- (an export of a session that is gone is asked of no other)
  if let some x := p.printing.filter (·.of.sid == p.sid) then return x.ask
  let open_ (a : Ask) : Bool := (p.failure? a).isNone
  if let some w := p.writing? then
    if !(p.srcGone || p.dueAt.isSome) && p.srcGen == some w.gen then
      return .edit p.version w.serial w.edit
  if let (some point, some data) := (p.sketch.drag?, p.sketch.data?) then
    if p.moves.waits && data.version == p.version then
      let a := Ask.drag p.version data.decl p.moves.before p.moves.given point
        p.sketch.dragAt.1.toBits p.sketch.dragAt.2.toBits
      if open_ a then return a
  if p.srcGone || p.dueAt.isSome then none
  if p.listed != some p.version then
    let a := Ask.list p.version
    if !open_ a then none
    return a
  let d ← p.pick
  -- (a text that waits to be taken is read once, when the view has it)
  let read := p.sketch.data?.any fun s => s.version == p.version && s.decl == d
  if p.picksSketch && !(read && !(p.sketch.leftover && p.dueAt.isNone)) then
    let a := Ask.sketch p.version d
    if open_ a then return a else none
  if p.picksSketch then
    -- the part behind the sketch, again when the text above the sketch is another one
    let e ← p.behind?
    if p.shownScene?.isSome && p.sketch.behind? == some p.sketch.above then none
    let a := Ask.scene p.version e settledDivisions
    if open_ a then return a else none
  -- a drawing that ended early is not begun again by what else the view wants to know
  if p.halted?.isSome then return ← p.nextFeature? false
  let own := p.scene.filter fun s => s.version == p.version && s.decl == d
  -- the rest of the bodies of the scene shown come before a finer one
  if let some s := own.filter (·.scene.coming > 0) then
    let a := Ask.scene p.version d s.divisions
    if open_ a then return a
  let have_ := own.map (·.divisions)
  -- the rows say what the features are before the picture gets finer; the finer picture of several
  -- bodies comes first, because a state that takes too long ends the worker with their boundaries
  let several := own.any (·.scene.bodies.size > 1)
  -- a state can take long and cannot be ended, and a form that grows brings more rows on screen:
  -- the names come before the states, and those of several bodies do not wait for a form
  let names? : Option Ask := do
    if !(p.wantPicks || (several && p.wantFeatures)) || have_.isNone then none
    if p.picks.any fun x => x.version == p.version && x.decl == d then none
    let a := Ask.picks p.version d
    if open_ a then some a else none
  if have_.isSome && !(several && have_.any (· < settledDivisions)) then
    if let some a := p.nextFeature? false <|> names? <|> p.nextFeature? true then return a
  -- after a coarse scene that failed, a finer one is not asked for
  let steps := p.load.steps.takeWhile fun n => open_ (.scene p.version d n)
  if let some n := { p.load with steps }.next? have_ then return .scene p.version d n
  if let some a := p.nextFeature? false then return a
  let sc := p.shownScene?.filter (·.version == p.version)
  let hash := (sc.map (·.scene.sceneHash)).getD ""
  if p.wantLinks && !hash.isEmpty && !(p.links.any (·.sceneHash == hash)) then
    let a := Ask.links p.version d hash
    if open_ a then return a
  if let some a := names? then return a
  if p.asksLoft && !(p.loft.any fun l => l.version == p.version && l.decl == d) then
    let a := Ask.loft p.version d
    if open_ a then return a
  if p.gpuWanted then none
  -- a loft that leancad refuses has no picture either
  if sc.isNone && p.loft.any (fun l => l.version == p.version && l.decl == d) then none
  let points := (sc.map (·.scene.points)).getD 0
  let current := p.shownPicture?.filter (·.version == p.version)
  if current.any (·.size > previewSize) then none
  -- A 4× refinement costs about sixteen previews. Leave margin under the worker deadline.
  let size := match current with
    | none => previewSize
    | some pic => if pic.elapsedMs > 1200 then 160 else pictureSize
  let hidden := (sc.map (·.scene.hiddenNames)).getD #[]
  let a := Ask.picture p.version d p.way size hash points hidden
  if !open_ a then none
  return a

/-- The next request of the view: for what it draws (`nextShown?`), then for the features and the
states of those that are wanted. -/
def next? (p : Pane) : Option Ask :=
  p.nextShown? <|> do
    if p.srcGone || p.dueAt.isSome || p.restricted.isSome || p.version == 0 then none
    p.nextFeature? false <|> if p.halted?.isSome then none else p.nextFeature? true

/-- `p` with the scene that it has of the part it shows now, when it has none in the view
(`leaving`): of the text as it is, or of the one before it, which is out of date. The bodies that
are hidden now are hidden in it. -/
def arriving (p : Pane) : Pane :=
  if p.picksSketch || p.scene.isSome then p else
  match p.kept.find? (some ·.decl == p.pick) with
  | none => p
  | some sc =>
    { p with scene := some sc }.withHidden p.hidden

/-- `p` with the drawing under way ended for `why`. The bodies that are drawn stay, and so does the
part before the change while none is there. -/
def halt (p : Pane) (why : String) : Pane :=
  match p.next? with
  | some a@(.scene ..) =>
    { p with failed := p.failed.push (a, why), waitFrom? := none, waitSecs := 0
             parts := { p.parts with stamp := p.parts.stamp + 1 } }
  | _ => p

/-- Only the dispatched export may acquire a task slot. -/
def sameExport (a b : Ask) : Bool :=
  match a, b with
  | .print v x, .print w y => decide (v = w ∧ x = y)
  | .printSave v i xs, .printSave w j ys => decide (v = w ∧ i = j ∧ xs = ys)
  | _, _ => false

/-- `p` when the shell has sent the request `a` as its request `n`, at `now`. -/
def asked (p : Pane) (n : Nat) (a : Ask) (now : Nat) : Pane :=
  { p with
    asking := some n, askedAt := now
    printing := p.printing.map fun x =>
      if sameExport x.ask a then { x with request? := some n } else x }

/-- Forget the selection and the names of the old part at the first change to its input.
A face number can name a different face in the next scene. -/
def unpicked (p : Pane) : Pane :=
  let sketch := { p.sketch with drag? := none, hold? := none }
  let p := { p with
    sel := {}, seek? := none, links := none, picks := none, loft := none, sketch }
  if p.owner == some .select then { p with owner := none, ownerButton := .none } else p

/-- A closed source or new session also ends the sketch gesture and its selection. -/
def detached (p : Pane) : Pane :=
  let q := p.unpicked
  { q with sketch := { q.sketch with
      behind? := none, picked := #[], pointed := #[], rule? := none, ruleAt? := none,
      settling := false, note := "" } }

/-- `p` asking for everything again about its text, under its next version. What it shows until the
answers come is out of date (`outOfDate`). -/
def again (p : Pane) : Pane :=
  { p.detached with version := p.version + 1, failed := #[] }

/-- The time in milliseconds before the view says that it waits for the imports. -/
def loadingAfterMs : Nat := 2000

/-- What the view says while the session waits `ms` milliseconds for Lake's answer about the imports
(`count?` is `none`) or for the import of `count?` modules (0: not known), which hold modules of
Mathlib or not. It says nothing for the first `loadingAfterMs`. -/
def loadingText? (ms : Nat) (count? : Option Nat) (mathlib : Bool) : Option String :=
  if ms < loadingAfterMs then none else
  let time := s!"{ms / 1000} s"
  match count? with
  | none => some s!"asking Lake about the imports… {time}"
  | some n =>
    let of_ := if n == 0 then "" else s!" ({n} modules)"
    let what := if mathlib then "Mathlib and the other imports" else "the imports"
    some s!"loading {what}{of_}… {time}. The first time this can take minutes."

/-- The seconds after which the view says how long it waits for a scene, and offers to stop. -/
def drawingAfter : Nat := 2

/-- What the view says of the part before the change (`showsBefore`). -/
def beforeText : String := "The part before the change"

/-- What the sign in the picture says while a scene is being made that the user can stop: how many
of its bodies are drawn, or that none is yet. It is `none` for the first seconds of a wait
(`drawingAfter`) and for a scene that is there and only gets finer. -/
def drawingText? (p : Pane) : Option String := do
  let .scene v d _ ← p.next? | none
  match p.scene.filter fun o => o.version == v && o.decl == d with
  | none =>
    if p.waitSecs < drawingAfter then none
    return if p.showsBefore then s!"{beforeText}, computing… {p.waitSecs} s"
      else s!"Working out the part: {p.waitSecs} s"
  | some o =>
    let (n, left) := (o.scene.bodies.size, o.scene.coming)
    if left == 0 then none
    let time := if p.waitSecs < drawingAfter then "" else s!", {p.waitSecs} s since the last"
    return s!"Drawing: {n - left} of {n} bodies{time}"

/-- True while the user can stop a scene that is being made (`drawingText?`). -/
def canStop (p : Pane) : Bool := (drawingText? p).isSome

/-- What the view waits for, in words, or `none`. -/
def waitingText? (p : Pane) : Option String :=
  match p.next? with
  | some (.list _) => some (p.loading.getD "reading the document's solids…")
  | some (.scene ..) =>
    let time := if p.waitSecs < drawingAfter then "" else s!" {p.waitSecs} s"
    match (p.scene.filter (·.version == p.version)).map (·.scene) with
    | some sh => if sh.coming == 0 then some "computing the edges…" else
        some s!"drawing the bodies… {sh.bodies.size - sh.coming} of {sh.bodies.size}{time}"
    | none => some s!"computing the edges…{time}"
  | some (.sketch ..) => some "solving the sketch…"
  | some (.edit ..) =>
    if p.writing?.any (·.use == .keep) then none else some "changing the part…"
  | some (.print _ job) =>
    if job.format == .step then some "making the STEP files and checking them…"
    else some "making the triangles for the printer and checking them…"
  | some (.printSave ..) => some "writing the files…"
  | some (.links ..) | some (.loft ..) | some (.drag ..) | some (.features _)
  | some (.state ..) | some (.picks ..) => none
  | some (.picture _ _ _ size ..) =>
    if size > previewSize then some "preview while computing the full picture…"
    else some "computing the picture…"
  | none => none

/-! ## Where things are drawn -/

/-- The square of the view in the plane of `basis`: its centre along `right` and `up` and half
its side. It is the camera's square around its target, made larger when the shown picture does not
fit in it, except when the user moves the camera. -/
def display (p : Pane) : Float × Float × Float :=
  let b := p.basis
  let cx := V.dot p.camera.target b.right
  let cy := V.dot p.camera.target b.up
  let h := p.camera.half
  if p.manualFrame then (cx, cy, h) else
  match p.shownPicture? with
  | some pic =>
    let (fx, fy) := pic.centre
    let fh := pic.half
    (cx, cy, max h (max ((fx - cx).abs + fh) ((fy - cy).abs + fh)))
  | none => (cx, cy, h)

/-- Where a view draws, in points: the view's square, and the picture's square when a picture is
shown. -/
structure Geom where
  /-- The left edge of the view's square. -/
  sx : Float := 0
  /-- Its top edge. -/
  sy : Float := 0
  /-- Its side. -/
  side : Float := 0
  /-- The picture's square in whole points (left, top, side), when one is shown. -/
  quad? : Option (Int × Int × Nat) := none
  /-- The map from the plane of the basis to points (`(u, v)` to `(x, y)`): `x = ax + bx · u`,
  `y = ay - by · v`, as the picture's square draws it when a picture is shown. -/
  ax : Float := 0
  /-- See `ax`. -/
  bx : Float := 0
  /-- See `ax`. -/
  ay : Float := 0
  /-- See `ax`. -/
  by_ : Float := 0
  /-- Half the side of the view's square in halves of the camera's square (`Camera.half`): larger
  than 1 when the picture of the CPU makes the view's square larger. -/
  zoom : Float := 1
  deriving Inhabited

/-- The place `(u, v)` of the view under the window point `(x, y)`, as `Camera.project` gives it:
`(0, 0)` at the centre, `u` to the right and `v` up. -/
def Geom.toView (g : Geom) (x y : Float) : Float × Float :=
  if g.side > 0 then
    ((2 * (x - g.sx) / g.side - 1) * g.zoom, (1 - 2 * (y - g.sy) / g.side) * g.zoom)
  else (0, 0)

/-- The window point of the place `(u, v)` of the view: `Geom.toView` the other way. -/
def Geom.ofView (g : Geom) (u v : Float) : Float × Float :=
  (g.sx + (u / g.zoom + 1) * g.side / 2, g.sy + (1 - v / g.zoom) * g.side / 2)

/-- The geometry of the view drawn in the rectangle `(x, y, w, h)` of points: the largest square
centred in it is the view's square (`display`). The picture's square is rounded to whole points,
as the GUI places a texture, and the lines over it are placed by that same square, so that they lie
on the picture's pixels. -/
def geom (p : Pane) (x y w h : Nat) : Geom := Id.run do
  let side := Float.ofNat (min w h)
  let sx := Float.ofNat x + (Float.ofNat w - side) / 2
  let sy := Float.ofNat y + (Float.ofNat h - side) / 2
  let (cx, cy, hh) := p.display
  if !(hh > 0) || side ≤ 0 then return { sx, sy, side }
  let k := side / (2 * hh)
  let zoom := if p.camera.half > 0 then hh / p.camera.half else 1
  match p.shownPicture? with
  | some pic =>
    let (fx, fy) := pic.centre
    let fh := pic.half
    let qx := roundInt (sx + (fx - fh - cx + hh) * k)
    let qy := roundInt (sy + (cy + hh - (fy + fh)) * k)
    let qs := roundInt (fh * 2 * k)
    -- Cull the invisible quad and keep the coordinates within the precision of Float32.
    if qs ≤ 0 || qs > 8388608 || !(fh > 0) || qx + qs ≤ roundInt sx ||
        qy + qs ≤ roundInt sy || qx ≥ roundInt (sx + side) || qy ≥ roundInt (sy + side) then
      return { sx, sy, side, zoom, ax := sx + (hh - cx) * k, bx := k, ay := sy + (cy + hh) * k,
               by_ := k }
    let qs := qs.toNat
    -- the texture's square, and the lines placed by it: pixel `i` of the picture is
    -- `[qx + i·qs/size, qx + (i+1)·qs/size]`, its centre at `fx - fh + (i + 1/2)·step`
    let kq := Float.ofNat qs / (2 * fh)
    return { sx, sy, side, zoom, quad? := some (qx, qy, qs),
             ax := Float.ofInt qx - (fx - fh) * kq, bx := kq,
             ay := Float.ofInt qy + (fy + fh) * kq, by_ := kq }
  | none =>
    return { sx, sy, side, zoom, ax := sx + (hh - cx) * k, bx := k, ay := sy + (cy + hh) * k,
               by_ := k }

/-- The segment `(x0, y0)`–`(x1, y1)` cut to the square `g` (Liang–Barsky), or `none` when no
part of it is inside. -/
def clip (g : Geom) (x0 y0 x1 y1 : Float) : Option (Float × Float × Float × Float) := Id.run do
  let (lo, hi) := ((g.sx, g.sy), (g.sx + g.side, g.sy + g.side))
  let dx := x1 - x0
  let dy := y1 - y0
  let mut t0 : Float := 0
  let mut t1 : Float := 1
  for (pp, q) in [(-dx, x0 - lo.1), (dx, hi.1 - x0), (-dy, y0 - lo.2), (dy, hi.2 - y0)] do
    if pp == 0 then
      if q < 0 then return none
    else
      let r := q / pp
      if pp < 0 then
        if r > t1 then return none
        if r > t0 then t0 := r
      else
        if r < t0 then return none
        if r < t1 then t1 := r
  if x0.isNaN || y0.isNaN || x1.isNaN || y1.isNaN then return none
  return some (x0 + t0 * dx, y0 + t0 * dy, x0 + t1 * dx, y0 + t1 * dy)

/-- The edges of the overlay as line segments in whole points, inside the view's square of `g`:
one run of segments for each edge, in the order of the scene. -/
def segments (p : Pane) (g : Geom) : Array (Array (Nat × Nat × Nat × Nat)) := Id.run do
  let marks := (p.shownPicture?.map (·.marks.toUTF8)).getD .empty
  let mut offset := 0
  let mut lines := #[]
  for h : k in [0:p.overlay.lines.size] do
    let uv := p.overlay.lines[k]
    let n := uv.size / 2
    if p.overlay.hidden.getD k false then
      -- the lines keep their places
      lines := lines.push #[]
      offset := offset + n
      continue
    let pt (i : Nat) : Float × Float :=
      (g.ax + g.bx * uv.get! (2 * i), g.ay - g.by_ * uv.get! (2 * i + 1))
    let mut out : Array (Nat × Nat × Nat × Nat) := #[]
    for i in [1:n] do
      if !marks.isEmpty && (marks[offset + i - 1]? != some 49 ||
          marks[offset + i]? != some 49) then continue
      let (x0, y0) := pt (i - 1)
      let (x1, y1) := pt i
      if let some (a, b, c, d) := clip g x0 y0 x1 y1 then
        out := out.push ((roundInt a).toNat, (roundInt b).toNat, (roundInt c).toNat,
          (roundInt d).toNat)
    lines := lines.push out
    offset := offset + n
  return lines

end Pane

end Ideil.UI.Cad
