/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Scene.Color
import CadView.Scene.Merge
import Ideil.UI.App.Files
import Ideil.UI.CadPrint
import Ideil.UI.EngineBridge.Config
import Ideil.Project.CadFeatures

/-!
# The CAD views and their CAD workers

Each open CAD view (`Ideil.UI.RunCad`) has a session of its document's CAD worker
(`Ideil.Project.CadWorker.Session`), which starts the worker on its first request. One time in each
tick, `sync` keeps them in step:

* A view without a session gets one (`openSession`: behind the folder's engine gate,
  `EngineBridge.engineGate`), and the view takes the session's number (`Cad.Pane.sid`); a session
  that was closed (Stop Trusting closes those of a folder that trust now refuses) is replaced.
* A view's new text goes to the session under the view's own version (`Session.update`, in a task
  of its own: it can wait for the worker).
* When the session has the view's version and no request is under way, the view's next request
  (`Cad.Pane.next?`) runs in a task of its own, never on the thread of the GUI; its answer comes
  back as a message (`AppMsg.cadListed`, `cadSceneRead`, `cadPictured`, `cadLinked`, `cadLofted`,
  `cadFeatured`, `cadStated`, `cadPicked`, `cadEdits`, `cadSketched`, `cadDragged`,
  `cadFailed`).
* A view that waits for nothing asks for everything again when its project changed,
  although its document is the same (`outdated`): a module was built again, or what Lake missed can
  be there.
* The session of a view that was closed is closed, which ends its worker.

The worker's answers are not trusted (`answer`): a scene is decoded with its bounds
(`Answer.scene`); a picture is taken only when its PNG header says the size asked, before anything
decodes it, and its size is in the bounds of the picture store (`ImageSource.maxInput`,
`Image.withinBudget`); links and sketches are checked by `Session.links` and `Session.sketch`; an
answer is shown only while it is current (`Session.isCurrent`). The
words of a refusal are the worker's or the session's; the view shows them as such.

## References

* `docs/design/cad-view.md`: the CAD view;
* `docs/design/cad-worker.md`: the CAD worker and its session.
-/

namespace Ideil.UI.App.Cad

open Ideil.Project.CadWorker
open Ideil.Term (Event)

/-- The session of the real CAD worker for `src`, behind the engine gate of the document and of the
place at which its text was read. -/
def openSession : CadOpener := fun src version text readAt? =>
  Session.openFor src version text readAt? (EngineBridge.engineGate src)

/-- A solid or sketch of the worker's list as the view keeps it: its name, the line of its term, and
which of the two it is. -/
def solidOf (c : Ideil.Engine.Protocol.CadSolid) : Cad.Solid :=
  { decl := c.decl, line? := c.range?.map (·.start.line), sketch := c.sketch,
    stop? := c.range?.map fun r => (r.stop.line, r.stop.col) }

/-- The faces of `sc` as the view keeps them, each with its run of the scene's triangles. -/
def facesOf (sc : CadView.Scene) : Array Cad.FacePart := Id.run do
  let mut out := Array.mkEmpty sc.faces.size
  let mut first := 0
  for f in sc.faces do
    let triCount := f.triangles.size / 3
    out := out.push
      { tags := f.tags.map Ideil.Term.Screen.safeText,
        surface := Ideil.Term.Screen.safeText f.surface, firstTri := first, triCount }
    first := first + triCount
  return out

/-- The edges of `sc` as the view keeps them, each with its run of the segments of the 3D pass's
mesh, which joins the points of each edge in their order. -/
def edgesOf (sc : CadView.Scene) : Array Cad.EdgePart := Id.run do
  let mut out := Array.mkEmpty sc.edges.size
  let mut first := 0
  for e in sc.edges do
    let segCount := e.pointCount - 1
    out := out.push
      { faces := e.faces.map (·.toNat), nth := e.nth.toNat, steady := e.steady,
        firstSeg := first, segCount }
    first := first + segCount
  return out

/-- The bodies of `sc` as the view keeps them, each with its runs, and the faces `faces` and the
edges `edges` with the places of their bodies. -/
def bodiesOf (sc : CadView.Scene) (faces : Array Cad.FacePart) (edges : Array Cad.EdgePart) :
    Array Cad.BodyPart × Array Cad.FacePart × Array Cad.EdgePart := Id.run do
  let colors := CadView.Scene.colorsOf sc.bodies
  let mut (faces, edges) := (faces, edges)
  let mut out := Array.mkEmpty sc.bodies.size
  let mut (v, f, e, tri, seg) := (0, 0, 0, 0, 0)
  for h : i in [0:sc.bodies.size] do
    let b := sc.bodies[i]
    let (tri0, seg0) := (tri, seg)
    for k in [f:f + b.faces] do
      faces := faces.modify k ({ · with body := i })
      tri := tri + (faces.getD k {}).triCount
    for k in [e:e + b.edges] do
      edges := edges.modify k ({ · with body := i })
      seg := seg + (edges.getD k {}).segCount
    let mut box? : Option Cad.Box := none
    for k in [v:v + b.vertices] do
      let at_ : Cad.Vec3 := ⟨sc.vertices.get! (6 * k), sc.vertices.get! (6 * k + 1),
        sc.vertices.get! (6 * k + 2)⟩
      box? := some (Cad.Pick.join (box?.getD ⟨at_, at_⟩) ⟨at_, at_⟩)
    out := out.push
      { name := b.name, shown := Cad.shownName (Ideil.Term.Screen.safeText b.name),
        ownColor? := b.color, color := colors.getD i 0, message := RunCad.shownWords b.message
        state := match b.state with
          | .drawn | .kept => .drawn
          | .pending => .coming
          | .failed => if b.faces > 0 then .drawn else .failed
        firstTri := tri0, triCount := tri - tri0, firstSeg := seg0, segCount := seg - seg0,
        drawTri := tri0, drawSeg := seg0, box? }
    (v, f, e) := (v + b.vertices, f + b.faces, e + b.edges)
  return (out, faces, edges)

/-- What the view keeps of the decoded scene `sc`: its box, its vertex table and the triangles of
its faces (one array, in the order of the faces), the points of its edges, its parts and the box
tree that finds them, its stated deviation and its message, and no label (`Cad.Shape`). The work is
done once, in the task that decoded the scene. -/
def shapeOf (sc : CadView.Scene) (sceneHash : String := "") : Ideil.UI.Cad.Shape :=
  let v (p : CadView.Scene.Vec3) : Cad.Vec3 := ⟨p.x, p.y, p.z⟩
  let (bodies, faces, edgeParts) := bodiesOf sc (facesOf sc) (edgesOf sc)
  let shape : Ideil.UI.Cad.Shape := {
    sceneHash, points := sc.edges.foldl (fun n e => n + e.pointCount) 0,
    box := ⟨v sc.box.lo, v sc.box.hi⟩, verts := sc.vertices,
    tris := sc.faces.foldl (fun t f => t ++ f.triangles) #[], deviation := sc.deviation,
    edges := sc.edges.map (·.points), message := sc.message, faces, edgeParts, bodies }
  { shape with index := .of shape }

/-- The answer `sc`, whose bytes have the hash `hash`, as the view keeps it. In a part of several
bodies, those that the answer leaves out come from the last scene `before` of the same part, and the
second result is the scene for the next answer. The hash of such a scene is that of its own bytes:
those that the worker writes for the whole part. It is empty while bodies are still to come.
`hashOf` is the hash of the names of scene files; a test that is interpreted has another. -/
def joined (before : Option CadView.Scene) (sc : CadView.Scene) (hash : String)
    (hashOf : ByteArray → String := Ideil.Rt.sha256Bytes) :
    Except String (Cad.Shape × Option CadView.Scene) := do
  if sc.bodies.isEmpty then return (shapeOf sc hash, none)
  let all ← ((before.getD {}).merge sc).mapError ("the CAD worker's scene is refused: " ++ ·)
  let hash := if all.waiting > 0 then "" else hashOf all.encode
  return (shapeOf all hash, some all)

/-- A range as the view keeps it: line and column of its start and of its end. -/
def rangeOf (r : Ideil.Engine.Range) : (Nat × Nat) × (Nat × Nat) :=
  ((r.start.line, r.start.col), (r.stop.line, r.stop.col))

/-- The checked links `l` as the view keeps them. -/
def linksOf (l : Ideil.Engine.Protocol.CadLinks) : Cad.Links :=
  { sceneHash := l.sceneHash, faces := l.faces, made := l.made,
    parts := l.parts.map fun p =>
      { key := p.key, module? := p.module?, range? := p.range?.map rangeOf, parent? := p.parent? } }

/-- The checked choices `l` for a loft as the view keeps them, their titles visible-safe. -/
def loftOf (l : Ideil.Engine.Protocol.CadLoftData) : Cad.LoftData :=
  { version := l.version, decl := l.decl, call := (l.call.line, l.call.col)
    range := ((l.range.start.line, l.range.start.col), (l.range.stop.line, l.range.stop.col))
    choices := l.choices.map fun c =>
      { id := c.id, title := Ideil.Term.Screen.safeText c.title, now := c.now,
        why? := c.why?.map Ideil.Term.Screen.safeText, newText := c.newText } }

/-- The checked features `f` with the texts that a view shows as names visible-safe. The texts of
arguments and the docstrings stay as they are in the document; whoever draws them makes
them safe. -/
def featuresOf (f : Ideil.Core.Cad.Features) : Ideil.Core.Cad.Features :=
  let safe := Ideil.Term.Screen.safeText
  { f with
    commands := f.commands.map fun c => { c with name := safe c.name }
    features := f.features.map fun x =>
      { x with name := safe x.name, theorems := x.theorems.map fun t =>
          { t with name := safe t.name, decl := safe t.decl } } }

/-- The state `b` with its words visible-safe. -/
def builtOf : Ideil.Core.Cad.Built → Ideil.Core.Cad.Built
  | .refused why op origin? =>
    .refused (Ideil.Term.Screen.safeText why) (Ideil.Term.Screen.safeText op) origin?
  | .notEvaluated why => .notEvaluated (Ideil.Term.Screen.safeText why)
  | .built mark bodies effect =>
    let safe := Ideil.Term.Screen.safeText
    .built mark (bodies.map safe) <| match effect with
      | .overlap pairs seems => .overlap (pairs.map fun (a, b) => (safe a, safe b)) seems
      | e => e
  | .sketched st n why => .sketched st n (Ideil.Term.Screen.safeText why)
  | b => b

/-- The checked picks `x` with their sentences visible-safe. A term goes into the document as it is,
so one with a character that is not shown is no pick. -/
def picksOf (x : Ideil.Core.Cad.PartPicks) : Ideil.Core.Cad.PartPicks :=
  let safe := Ideil.Term.Screen.safeText
  let one (p : Ideil.Core.Cad.PickText) : Ideil.Core.Cad.PickText :=
    if safe p.text != p.text then { why := "its names hold a character that is not shown" }
    else { p with why := safe p.why }
  let group (g : Ideil.Core.Cad.GroupPick) : Ideil.Core.Cad.GroupPick :=
    if safe g.text != g.text then {} else g
  let way (h : Ideil.Core.Cad.Heading) : Ideil.Core.Cad.Heading :=
    { numbers := h.numbers.map safe, level := safe h.level }
  { edges := x.edges.map fun e =>
      { e with pick := one e.pick, group := group e.group, heading := way e.heading }
    faces := x.faces.map fun f =>
      { f with pick := one f.pick, around := f.around.map group, heading := way f.heading } }

/-- The checked sketch `d` as the view keeps it, its texts visible-safe. -/
def sketchOf (d : Ideil.Engine.Protocol.CadSketchData) : Cad.SketchData :=
  { version := d.version, decl := d.decl, freedom := d.freedom, exact := d.exact,
    refusal := Ideil.Term.Screen.safeText d.refusal, insert? := d.insert?,
    values := ⟨d.values.map Float.ofBits⟩, outlines := d.outlines,
    opens := d.opens, crossed := Ideil.Term.Screen.safeText d.crossed,
    keep := d.keep,
    plane? := d.plane?.map rangeOf,
    frame := (Cad.Frame.ofBits? d.frame).getD {}, placed := (Cad.Frame.ofBits? d.frame).isSome,
    entities := d.entities.map fun e =>
      { kind := kindOf e.kind, name := Ideil.Term.Screen.safeText e.name, var := e.var,
        points := e.points, ccw := e.ccw, state := stateOf e.state,
        range? := e.range?.map rangeOf, construction := e.construction,
        marked? := e.marked?.map rangeOf, taken := e.taken },
    constraints := d.constraints.map fun c =>
      { text := Ideil.Term.Screen.safeText c.text, entities := c.entities, state := stateOf c.state,
        repeats := c.repeats, range? := c.range?.map rangeOf,
        dimension? := c.dimension?.map rangeOf },
    places := d.places.map fun p =>
      { point := p.point, range? := p.range?.map rangeOf, x? := p.x?.map rangeOf,
        y? := p.y?.map rangeOf } }
where
  /-- The kind of an entity. -/
  kindOf : Ideil.Engine.Protocol.CadEntityKind → Cad.EntityKind
    | .point => .point
    | .line => .line
    | .segment => .segment
    | .circle => .circle
    | .arc => .arc
  /-- The state of an entity or a constraint. -/
  stateOf : Ideil.Engine.Protocol.CadSketchState → Cad.SketchState
    | .fixed => .fixed
    | .free => .free
    | .conflict => .conflict

/-- Why a picture of `w × h` pixels is refused when `size × size` was asked. -/
def sizeText (w h size : Nat) : String :=
  s!"the CAD worker's picture is {w} by {h} pixels, not the {size} by {size} asked, so it is not \
  shown"

/-- Why a picture larger than the picture store takes is refused. -/
def tooLargeText : String :=
  "the CAD worker's picture is larger than IDEiL shows, so it is not shown"

/-- The checks of a picture's answer `a` for `size` pixels each way, before anything decodes it:
the size that its PNG header gives is the size asked, and the bytes and the pixels are in the
bounds of the picture store. -/
def checkPicture (a : Answer) (size : Nat) : Except String Unit := do
  let (w, h) ← a.pictureSize
  if w != size || h != size then throw (sizeText w h size)
  if a.bytes.size > ImageSource.maxInput || !Image.withinBudget w h then throw tooLargeText

/-- The key of a picture in the picture store: its SHA-256 and `.png`. -/
def pictureKey (a : Answer) : String := a.sha256 ++ ".png"

/-- The export that the shell may dispatch for this view. Check the text again when a request
has waited for another one. A stopped or already issued request cannot be sent. -/
def dispatchPrint? (s : State) (src : System.FilePath) (sid : Nat) :
    Option (Cad.Export × Cad.Ask) :=
  match s.printPane? src with
  | none => none
  | some p =>
    match p.printing with
    | none => none
    | some e =>
      if e.stop || e.request?.isSome || e.of.sid != sid || e.of.serial != p.lastExport ||
          (s.exportStale? src e.of).isSome then none else some (e.of, e.ask)

/-- A refused dispatch must release the queued request, even if the reason is a
superseded serial rather than stale text. -/
def declinePrint (s : State) (src : System.FilePath) (x : Cad.Export) : State :=
  s.exportStopped src x ((s.exportStale? src x).getD "the export is no longer current")

/-- Files awaiting confirmation, in the order of the dialog. -/
abbrev PrintFiles := Array (System.FilePath × ByteArray)

/-- The files that may be offered for writing. A file for the whole part has no list of
bodies in the reply. Separate files must carry exactly the selected names, even for STL. -/
def keepPrint (x : Cad.Export) (v worker : Nat) (paths : Array System.FilePath)
    (files : Array (Ideil.Engine.Protocol.CadPrintFile × ByteArray)) :
    Except String (Cad.Export × PrintFiles) :=
  if v != x.version then .error staleText
  else if worker != x.worker then
    .error "The CAD worker started again. Check the new picture and press OK again."
  else if paths.size != files.size then .error CadPrint.goneText
  else if (if x.job.joined || x.job.selected.isEmpty then files.size != 1
           else files.map (·.1.body) != x.job.selected) then
    .error "The files do not match the chosen bodies. Nothing was written."
  else .ok (x, paths.zip (files.map (·.2)))

/-- The engine process that drew the scene still runs in this worker. -/
private def sameWorker (l : CadLive) (x : Cad.Export) : IO Bool := do
  let some r ← l.session.running.get | return false
  return (← l.session.starts.get) == x.worker && (← r.eng.runs) == x.run && !(← r.handle.hasEnded)

/-- After a worker restart, ask for the entire scene at the original resolution. This is a
fresh read, without any cached body geometry. The reducer decides whether to continue. -/
private def redrawPrint (l : CadLive) (x : Cad.Export) : IO Cad.PrintEnd := do
  if x.retried then
    return .refused "The CAD worker stopped again. Refresh the view and export again."
  let s := l.session
  let a ← match ← s.fetch (.scene x.job.decl x.divisions) with
    | .error why => return .refused why
    | .ok a => pure a
  try
    if a.version != x.version || !(← s.isCurrent a) then return .refused staleText
    let same ← l.sameImports x.worker x.run a.worker a.run a.version
    match a.scene.bind (joined none · a.sha256) with
    | .error why => return .refused why
    | .ok (scene, _) =>
      return .redrawn a.worker a.run scene.sceneHash (scene.bodies.map (·.name)) same
  finally s.release a

/-- Has the session of `live` make the files of `x` and keeps them for `savePrint`. The worker
can have been replaced inside the session while preparing the request. Its new imports may
give a different part even for this version. -/
def makePrint (live : CadLive) (x : Cad.Export) : IO Cad.PrintEnd := do
  let job := x.job
  try
    unless ← Ideil.Rt.IO.isDir job.folder do
      return .refused s!"There is no folder {job.folder}."
    -- The session calls this after it has a ready worker and before it asks for files.
    let replaced ← IO.mkRef false
    let stopped : IO Bool := do
      if ← live.stopped.get then return true
      if ← sameWorker live x then return false
      replaced.set true
      return true
    let made ← match job.format with
      | .step => live.session.steps job.decl job.name job.only job.joined stopped
      | f =>
        live.session.prints job.decl job.name (f == .threeMf) job.deviation job.only job.joined
          stopped
    if (← replaced.get) && !(← live.stopped.get) then return ← redrawPrint live x
    match made with
    | .error e => return .refused (Ideil.Term.Screen.safeText e)
    | .ok (v', files) =>
      unless ← sameWorker live x do return ← redrawPrint live x
      let paths := CadPrint.pathsOf job (files.map (·.1.body))
      let held ← match keepPrint x v' (← live.session.starts.get) paths files with
        | .error why => return .refused why
        | .ok held => pure held
      let mut out := #[]
      for ((f, bytes), path) in files.zip paths do
        let found ← Ideil.Rt.IO.observe path
        if found matches .other _ then
          return .refused s!"{path} is not a file that IDEiL can write."
        let (brief, words) := match f.step? with
          | some c => CadPrint.stepWords job c.places c.left c.fitted
          | none => (f.brief, f.words)
        out := out.push { path, bytes := bytes.size, found
                          brief := brief.map Ideil.Term.Screen.safeText
                          words := words.map Ideil.Term.Screen.safeText : Cad.PrintFile }
      live.prints.set (some ((out.map (·.found)).map Core.Recorded.ofFound, held))
      return .made out
  catch e => return .refused (toString e)

/-- Takes the files once, for the precise export that made them. Other files stay put. -/
def takePrint (x : Cad.Export) (v serial : Nat) (guards : Array Core.Recorded)
    (held : Option (Array Core.Recorded × Cad.Export × PrintFiles)) :
    Option PrintFiles × Option (Array Core.Recorded × Cad.Export × PrintFiles) :=
  match held with
  | some (seen, y, files) =>
    if y = x ∧ v = x.version ∧ serial = x.serial ∧ seen = guards then
      (some files, none) else (none, held)
  | none => (none, none)

/-- The ordered arguments to `writeChecked` after the last observation of the session, its
imports, the text and any stop. No write is issued on a refusal. -/
def printWrites (x : Cad.Export) (files : PrintFiles) (found : Array Ideil.Core.Recorded)
    (sid worker : Nat) (closed stopped : Bool) (warning : Option String) (doc : DocVersion) :
    Except String (Array ((System.FilePath × ByteArray) × Ideil.Core.Recorded)) :=
  if files.size != found.size then .error CadPrint.goneText
  else if closed || sid != x.sid || worker != x.worker then
    .error (CadPrint.droppedText "the CAD worker was started again")
  else if let some why := warning then .error why
  else if stopped || doc.version != x.version || doc.text != x.text then
    .error (CadPrint.droppedText "the text was changed")
  else .ok (files.zip found)

/-- Writes the confirmed files, stopping at the first refusal. A batch that has begun is of
one text even if the user edits it while the files are written. -/
def savePrint (live : CadLive) (x : Cad.Export) (v serial : Nat)
    (found : Array Ideil.Core.Recorded) : IO Cad.PrintEnd := do
  let some files ← live.prints.modifyGet (takePrint x v serial found)
    | return .refused CadPrint.goneText
  let s := live.session
  if ← s.closed.get then
    return .refused (CadPrint.droppedText "the CAD worker was started again")
  let gone := Cad.PrintEnd.refused
    "The CAD worker stopped before the files could be checked. Export again."
  unless ← sameWorker live x do return gone
  let warning ← s.settingsWarning?
  unless ← sameWorker live x do return gone
  let writes ← match printWrites x files found s.id (← s.starts.get) (← s.closed.get)
      (← live.stopped.get) warning (← s.doc.get) with
    | .error why => return .refused why
    | .ok cmds => pure cmds
  let mut saved := #[]
  for ((path, bytes), r) in writes do
    let name := path.fileName.getD path.toString
    match ← (Ideil.Rt.IO.writeChecked path bytes r).toBaseIO with
    | .ok (.written _) => saved := saved.push path
    | .ok (.conflict _) =>
      return .refused s!"{name} changed on the disk after the question. It was left as it is." saved
    | .ok (.refused why) => return .refused s!"{path} {why}" saved
    | .error e => return .refused s!"{name}: {e}" saved
  return .saved saved

/-- The request `a` (number `n`) of the view of `src` to its live session, as the message of its
answer. It runs in a task of its own. For an export, `export?` is the request confirmed with OK.
A failure says the session's or the worker's words. -/
def answer (live : CadLive) (a : Cad.Ask) (n : Nat) (export? : Option Cad.Export := none) :
    IO Event := do
  let serial := (export?.map (·.serial)).getD 0
  let s := live.session
  let src := live.src
  let sid := s.id
  let fail (why : String) : IO Event := do
    let r ← s.refusal
    return .app (.cadFailed src sid n a (r.getD why) r.isSome)
  if let some why ← s.refusal then
    if a matches .print .. | .printSave .. then
      return .app (.cadPrinted src sid n serial (.refused why))
    return .app (.cadFailed src sid n a why true)
  match a with
  | .print v job =>
    let some x := export? | fail CadPrint.goneText
    if x.version != v || x.job != job then fail CadPrint.goneText else
    return .app (.cadPrinted src sid n serial (← makePrint live x))
  | .printSave v request found =>
    let some x := export? | fail CadPrint.goneText
    return .app (.cadPrinted src sid n serial (← savePrint live x v request found))
  | .list v =>
    match ← s.solids with
    | .ok (v', ss) =>
      if v' != v then fail staleText else return .app (.cadListed src sid n v (ss.map solidOf))
    | .error e => fail e
  | .scene v d divisions =>
    let what := s!"{d} {divisions}"
    -- (no new body: the view asks again, unless none came for too long)
    let waits (left? : Option Nat) : IO Event := do
      if (← s.drew v what left?) ≤ s.cfg.bodyWaitMs then return .app (.cadSceneWaits src sid n v d)
      s.endWorker "no further body"
      fail Cad.Pane.lateDrawing
    let fail (why : String) : IO Event := do
      s.drawing.set none
      fail (if why == Ideil.Project.CadWorker.lateText "scene" s.cfg.sceneMs then
        Cad.Pane.lateDrawing else why)
    let begun? := (← s.drawing.get).filter fun o => o.version == v && o.what == what
    let before? := begun?.bind (·.left?)
    discard <| s.drew v what none
    let have_ := match (← live.last.get).filter (·.1 == d) with
      | some (_, sc) => sc.held divisions
      | none => #[]
    match ← s.fetch (.scene d divisions have_ (whole := false)) with
    | .error e => if e == CadView.Scene.workingText then waits none else fail e
    | .ok ans =>
      try
        if ans.version != v || !(← s.isCurrent ans) then fail staleText else
        let before := ((← live.last.get).filter (·.1 == d)).map (·.2)
        match ans.scene.bind (joined before · ans.sha256) with
        | .ok (scene, all?) =>
          live.last.set (all?.map (d, ·))
          let coming := scene.coming
          if coming > 0 && (coming == scene.bodies.size || before?.any (coming ≥ ·)) then
            waits (some coming) else
          if coming == 0 then s.drawing.set none else discard <| s.drew v what (some coming)
          if coming == 0 then live.observeScene ans.worker ans.run v
          return .app (.cadSceneRead src sid n v d
            { scene, divisions, worker := ans.worker, run := ans.run })
        | .error e => fail e
      finally s.release ans
  | .links v d hash =>
    match ← s.links d hash with
    | .error e => fail e
    | .ok l =>
      if l.version != v then fail staleText else
      return .app (.cadLinked src sid n v d (linksOf l))
  | .loft v d =>
    match ← s.loft d with
    | .error e => fail e
    | .ok l => if l.version != v then fail staleText else
      return .app (.cadLofted src sid n (loftOf l))
  | .features v =>
    match ← s.features with
    | .error e => fail e
    | .ok f => if f.version != v then fail staleText else
      return .app (.cadFeatured src sid n (featuresOf f))
  | .state v d =>
    match ← s.state d with
    | .error e =>
      let late := [s.cfg.lateMs, s.cfg.sceneMs].any fun ms =>
        e == Ideil.Project.CadWorker.lateText "state of the feature" ms
      fail (if late then Cad.Pane.lateState else e)
    | .ok (v', b) => if v' != v then fail staleText else
      return .app (.cadStated src sid n v d (builtOf b))
  | .picks v d =>
    match ← s.picks d with
    | .error e => fail e
    | .ok (v', x) => if v' != v then fail staleText else
      return .app (.cadPicked src sid n v d (picksOf x))
  | .edit v serial e =>
    match ← s.edits e with
    | .error e =>
      -- (a worker that ended has refused nothing)
      fail (if (← s.running.get).isNone || e == staleText then RunCad.lostLead ++ e else e)
    | .ok es => if es.version != v then fail staleText else
      return .app (.cadEdits src sid n serial { es with
        title := Ideil.Term.Screen.safeText es.title, note := Ideil.Term.Screen.safeText es.note })
  | .sketch v d =>
    match ← s.sketch d with
    | .error e => fail e
    | .ok sk => if sk.version != v then fail staleText else
      return .app (.cadSketched src sid n (sketchOf sk))
  | .drag v d drag serial point x y =>
    match ← s.drag d drag serial point x y with
    | .error e => fail e
    | .ok (v', values, note) =>
      if v' != v then fail staleText else
      return .app (.cadDragged src sid n v d serial values (Ideil.Term.Screen.safeText note))
  | .picture v d w size sceneHash points hidden =>
    let start ← IO.monoMsNow
    match ← s.fetch (.picture d w size sceneHash points hidden) with
    | .error e => fail e
    | .ok ans =>
      try
        if ans.version != v then fail staleText else
        match checkPicture ans size with
        | .error e => fail e
        | .ok () =>
          -- a picture no longer current takes no place among the view's kept pictures
          if !(← s.isCurrent ans) then fail staleText else
          let key := pictureKey ans
          live.keys.modify fun ks =>
            let ks := (ks.filter (· != key)).push key
            ks.extract (ks.size - min ks.size CadLive.keptKeys) ks.size
          ImageStore.put key 0 ans.bytes
          return .app (.cadPictured src sid n
            { version := v, decl := d, way := w, size, key, frame := ans.frame,
              sceneHash, marks := ans.marks, hidden, elapsedMs := (← IO.monoMsNow) - start })
      finally s.release ans

/-- The time between two looks at whether the answers of a view still hold, in milliseconds. A look
that takes long is made less often: it gets one part in a hundred of the time, and one look in 30 s
at the least. -/
def lookMs : Nat := 2000

/-- True if the answers that the view of `l` has at its version `version` do not hold any more
(`Session.stale?`). A task of its own asks the session, every `lookMs`, and at once after a save or
a return to the window (`wanted`, `State.inputsWanted`). The result comes with a later call. -/
def outdated (l : CadLive) (wanted version : Nat) : IO Bool := do
  let k ← l.look.get
  if k.running then return false
  if k.stale?.isSome then
    l.look.set { k with stale? := none }
    return k.stale? == some version
  let now ← IO.monoMsNow
  let saved := k.wanted != wanted
  unless saved || now ≥ k.due do return false
  l.look.set { k with running := true, wanted }
  discard <| IO.asTask (prio := .dedicated) do
    let stale ← try l.session.stale? saved catch _ => pure false
    let done ← IO.monoMsNow
    let due := done + max lookMs (min 30000 (100 * (done - now)))
    l.look.modify fun k =>
      { k with running := false, due, stale? := if stale then some version else none }
  return false

/-- What the session `s` waits for now before the document is elaborated, in the view's words. -/
def loadingNow (s : Ideil.Project.CadWorker.Session) : IO (Option String) := do
  let some l ← s.loading.get | return none
  let now ← IO.monoMsNow
  return match l with
    | .lookup since => Cad.Pane.loadingText? (now - since) none false
    | .modules since count mathlib => Cad.Pane.loadingText? (now - since) (some count) mathlib

/-- A view can close and reopen at the same path between two ticks. Only the pane that
still holds the session number can take its answers. -/
def hasView (views : Array (System.FilePath × Cad.Pane)) (l : CadLive) : Bool :=
  views.any fun (src, p) => src == l.src && p.sid == l.session.id

/-- Keeps the sessions of the CAD workers in step with the open CAD views (see the module
docstring). The work is linear in the open views and the sessions. -/
def sync (sh : Shell) : IO Shell := do
  let views := sh.st.allDocs.filterMap fun d => d.kind.cadSrc?.map (·, d.cad)
  if views.isEmpty && sh.cadLive.isEmpty then return sh
  let mut sh := sh
  -- the sessions of closed views
  for l in sh.cadLive do
    unless hasView views l do l.session.close
  let mut lives := sh.cadLive.filter (hasView views)
  for (src, p) in views do
    -- the view's session; a closed one (Stop Trusting) is replaced
    let mut live? := lives.find? (·.src == src)
    if let some l := live? then
      if ← l.session.closed.get then
        lives := lives.filter (·.src != src)
        live? := none
    let l ← match live? with
      | some l => pure l
      | none =>
        let session ← (sh.cadOpen?.getD openSession) src p.version p.text p.readAt
        let handed ← IO.mkRef p.version
        let updating ← IO.mkRef false
        let keys ← IO.mkRef #[]
        let look ← IO.mkRef { wanted := sh.st.inputsWanted }
        let last ← IO.mkRef none
        let prints ← IO.mkRef none
        let observed ← IO.mkRef none
        let stopped ← IO.mkRef false
        let l : CadLive :=
          { src, session, handed, updating, keys, look, last, prints, stopped, observed }
        lives := lives.push l
        -- Even an idle replacement must ask for the list behind the new gate. The old
        -- geometry disappears before the task runs, including in a hidden tab.
        let st := sh.st.modifyCad src fun q =>
          let q := if q.sid == 0 then q else q.withoutWorker
          { q with sid := session.id, asking := none }
        -- (an export of the session before ends here)
        sh := { sh with st := st.exportsFollow, needFrame := true }
        pure l
    let p := ((sh.st.allDocs.find? (·.kind == .cad src)).map (·.cad)).getD p
    if p.sid != l.session.id then continue
    if p.restricted.isSome && !(← l.keys.get).isEmpty then l.keys.set #[]
    -- the view's new text, in a task (it can wait for the worker)
    if (← l.handed.get) < p.version && !(← l.updating.get) then
      l.updating.set true
      let (v, text, readAt?) := (p.version, p.text, p.readAt)
      discard <| IO.asTask (prio := .dedicated) do
        try l.session.update v text readAt?
        finally
          l.handed.set v
          l.updating.set false
    -- what a request in flight waits for: its words change once a second
    let loading ← if p.asking.isNone then pure none else loadingNow l.session
    if loading != p.loading then
      sh := { sh with st := sh.st.modifyCad src ({ · with loading }), needFrame := true }
    -- how long the view waits for a scene or for its next body: the words change once a second
    let drawing := p.next? matches some (.scene ..)
    let waitFrom? := if drawing then some (p.waitFrom?.getD sh.st.nowMs) else none
    let waitSecs := (waitFrom?.map fun t => (sh.st.nowMs - t) / 1000).getD 0
    if waitFrom? != p.waitFrom? || waitSecs != p.waitSecs then
      let st := sh.st.modifyCad src ({ · with waitFrom?, waitSecs })
      sh := { sh with st, needFrame := true }
    -- a drawing that the user stopped
    if p.halted?.isSome && (← l.session.drawing.get).isSome then
      l.session.endWorker "the drawing was stopped"
    -- files of an export that nobody waits for any more, also when the view waits for others now
    if p.asking.isSome && l.printAsk == p.asking && p.printing.all (·.request? != p.asking) then
      l.stopped.set true
      l.session.interrupt
    else if p.printing.any (·.stop) then l.stopped.set true
    else if p.printing.isNone then
      if (← l.prints.get).isSome && !(sh.st.dialog?.any fun d =>
          d.buttons.any fun (_, a) => a matches .printSave ..) then l.prints.set none
    if p.asking.isSome then continue
    if (← l.handed.get) != p.version then continue
    if ← l.updating.get then continue
    let some a := p.next? | do
      if p.restricted.isNone then
        if ← outdated l sh.st.inputsWanted p.version then
          sh := { sh with st := sh.st.modifyCad src (·.again), needFrame := true }
      continue
    if a matches .picture .. then
      if sh.st.nowMs < p.pictureAfter then continue
    let n := l.asks + 1
    let prints := a matches .print ..
    let exporting := prints || a matches .printSave ..
    let pending := if exporting then dispatchPrint? sh.st src l.session.id else none
    if exporting then
      if pending.isNone then
        if let some e := p.printing then
          sh := { sh with st := declinePrint sh.st src e.of, needFrame := true }
        continue
      l.stopped.set false
    let a := (pending.map Prod.snd).getD a
    lives := lives.map fun x => if x.src == src then
      { x with asks := n, printAsk := if prints then some n else none } else x
    let st := sh.st.modifyCad src (·.asked n a sh.st.nowMs)
    sh := { sh with st, needFrame := true }
    let t ← IO.asTask (prio := .dedicated) do
      try answer l a n (pending.map Prod.fst)
      catch e =>
        let why := Ideil.Term.Screen.safeText (toString e)
        match pending with
        | some (x, _) => return .app (.cadPrinted src l.session.id n x.serial (.refused why))
        | none => return .app (.cadFailed src l.session.id n a why false)
    sh := { sh with jobs := sh.jobs.push t }
  return { sh with cadLive := lives }

/-- Closes the session of each open CAD view of `sh`, and that of a preview, which ends their
workers. -/
def closeAll (sh : Shell) : IO Unit := do
  if let some l := sh.cadTrial? then l.session.close
  for l in sh.cadLive do l.session.close

end Ideil.UI.App.Cad
