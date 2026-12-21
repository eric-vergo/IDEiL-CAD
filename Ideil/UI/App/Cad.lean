/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.App.Files
import Ideil.UI.EngineBridge.Config
import Ideil.Project.CadScene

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
  back as a message (`AppMsg.cadListed`, `cadSceneRead`, `cadPictured`, `cadFailed`).
* The session of a view that was closed is closed, which ends its worker.

The worker's answers are not trusted (`answer`): a scene is decoded with its bounds
(`Answer.scene`); a picture is taken only when its PNG header says the size asked, before anything
decodes it, and its size is in the bounds of the picture store (`ImageSource.maxInput`,
`Image.withinBudget`); an answer is shown only while it is current (`Session.isCurrent`). The
words of a refusal are the worker's or the session's; the view shows them as such.

## References

* `docs/design/cad-view.md`: the CAD view;
* `docs/design/cad-worker.md`: the CAD worker and its session.
-/

namespace Ideil.UI.App.Cad

open Ideil.Project.CadWorker
open Ideil.Term (Event)

/-- The session of the real CAD worker for `src`, behind the engine gate of its folder. -/
def openSession : CadOpener := fun src version text =>
  Session.openFor src version text (EngineBridge.engineGate src)

/-- A solid of the worker's list as the view keeps it: its name and the line of its term. -/
def solidOf (c : Ideil.Engine.Protocol.CadSolid) : Cad.Solid :=
  { decl := c.decl, line? := c.range?.map (·.start.line) }

/-- What the view keeps of the decoded scene `sc`: its box, its vertex table and the triangles of
its faces (one array, in the order of the faces), the points of its edges, its stated deviation and
its message, and no label (`Cad.Shape`). The work is linear in the scene, once, in the task that
decoded it. -/
def shapeOf (sc : CadView.Scene) (sceneHash : String := "") : Cad.Shape :=
  let v (p : CadView.Scene.Vec3) : Cad.Vec3 := ⟨p.x, p.y, p.z⟩
  { sceneHash, points := sc.edges.foldl (fun n e => n + e.pointCount) 0,
    box := ⟨v sc.box.lo, v sc.box.hi⟩, verts := sc.vertices,
    tris := sc.faces.foldl (fun t f => t ++ f.triangles) #[], deviation := sc.deviation,
    edges := sc.edges.map (·.points), message := sc.message }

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

/-- The request `a` (number `n`) of the view of `src` to its live session, as the message of its
answer. It runs in a task of its own. A failure says the session's or the worker's words; in a
folder that trust refuses it says why and marks the view restricted. -/
def answer (live : CadLive) (a : Cad.Ask) (n : Nat) : IO Event := do
  let s := live.session
  let src := live.src
  let sid := s.id
  let fail (why : String) : IO Event := do
    let r ← s.refusal
    return .app (.cadFailed src sid n a (r.getD why) r.isSome)
  if let some why ← s.refusal then return .app (.cadFailed src sid n a why true)
  match a with
  | .list v =>
    match ← s.solids with
    | .ok (v', ss) =>
      if v' != v then fail staleText else return .app (.cadListed src sid n v (ss.map solidOf))
    | .error e => fail e
  | .scene v d =>
    match ← s.fetch (.scene d sceneDivisions) with
    | .error e => fail e
    | .ok ans =>
      try
        if ans.version != v || !(← s.isCurrent ans) then fail staleText else
        match ans.scene with
        | .ok sc => return .app (.cadSceneRead src sid n v d { scene := shapeOf sc ans.sha256 })
        | .error e => fail e
      finally s.release ans
  | .picture v d w size sceneHash points =>
    let start ← IO.monoMsNow
    match ← s.fetch (.picture d w size sceneHash points) with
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
              sceneHash, marks := ans.marks, elapsedMs := (← IO.monoMsNow) - start })
      finally s.release ans

/-- Keeps the sessions of the CAD workers in step with the open CAD views (see the module
docstring). The work is linear in the open views and the sessions. -/
def sync (sh : Shell) : IO Shell := do
  let views := sh.st.allDocs.filterMap fun d => d.kind.cadSrc?.map (·, d.cad)
  if views.isEmpty && sh.cadLive.isEmpty then return sh
  let mut sh := sh
  -- the sessions of closed views
  for l in sh.cadLive do
    unless views.any (·.1 == l.src) do l.session.close
  let mut lives := sh.cadLive.filter fun l => views.any (·.1 == l.src)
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
        let session ← (sh.cadOpen?.getD openSession) src p.version p.text
        let handed ← IO.mkRef p.version
        let updating ← IO.mkRef false
        let keys ← IO.mkRef #[]
        let l : CadLive := { src, session, handed, updating, keys }
        lives := lives.push l
        -- Even an idle replacement must ask for the list behind the new gate. The old
        -- geometry disappears before the task runs, including in a hidden tab.
        let st := sh.st.modifyCad src fun q =>
          let q := if q.sid == 0 then q else q.withoutWorker
          { q with sid := session.id, asking := none }
        sh := { sh with st, needFrame := true }
        pure l
    let p := ((sh.st.allDocs.find? (·.kind == .cad src)).map (·.cad)).getD p
    if p.sid != l.session.id then continue
    if p.restricted.isSome && !(← l.keys.get).isEmpty then l.keys.set #[]
    -- the view's new text, in a task (it can wait for the worker)
    if (← l.handed.get) < p.version && !(← l.updating.get) then
      l.updating.set true
      let (v, text) := (p.version, p.text)
      discard <| IO.asTask (prio := .dedicated) do
        try l.session.update v text
        finally
          l.handed.set v
          l.updating.set false
    if p.asking.isSome then continue
    if (← l.handed.get) != p.version then continue
    if ← l.updating.get then continue
    let some a := p.next? | continue
    if a matches .picture .. then
      if sh.st.nowMs < p.pictureAfter then continue
    let n := l.asks + 1
    lives := lives.map fun x => if x.src == src then { x with asks := n } else x
    let st := sh.st.modifyCad src fun q => { q with asking := some n }
    sh := { sh with st, needFrame := true }
    let t ← IO.asTask (prio := .dedicated) (answer l a n)
    sh := { sh with jobs := sh.jobs.push t }
  return { sh with cadLive := lives }

/-- Closes the session of each open CAD view of `sh`, which ends their workers. -/
def closeAll (sh : Shell) : IO Unit := do
  for l in sh.cadLive do l.session.close

end Ideil.UI.App.Cad
