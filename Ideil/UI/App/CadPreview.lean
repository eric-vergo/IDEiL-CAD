/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.App.Cad
import Ideil.UI.CadDiff
import Ideil.UI.RunCadPreview

/-!
# The worker of a preview

The shell's side of the preview of an operation (`Ideil.UI.Cad.Trial`): one CAD worker of its own,
beside the workers of the open CAD views. It starts when a form that wants a preview opens, with
the text of the document, so that the imports are read while the user fills in the form. It ends
with the form, after a trial that took too long, and with everything else that ends CAD workers
(`CadWorker.stopRefused`, `CadWorker.closeAll`). There is never more than one. After OK for
a part of several bodies the worker takes the place of the document's (`handOn`).

Its session is that of any CAD view (`Ideil.UI.App.Cad.openSession`): the folder's trust is asked
before the worker starts and before each text, and the worker evaluates a text only as `#cad` would.
Its answers go through the same checks (`Ideil.UI.App.Cad.answer`).

A newer text is handed over at once when the worker is idle. When it still computes for an older one
it gets `Cad.Trial.graceMs` to finish, because a session ends a worker that is busy with an older
text, and a new worker has to read the imports again.

## References

* `docs/design/form.md`: the form and its preview.
* `docs/design/cad-worker.md`: the CAD worker and its session.
-/

namespace Ideil.UI.App.CadPreview

open Ideil.Term (Event)

/-- The answer to the request `a` (number `n`) of the trial. A scene comes with what differs from
the scene `old?` of the document, once all its bodies are there. -/
def answer (live : CadLive) (old? : Option Cad.Shape) (a : Cad.Ask) (n : Nat) : IO Event := do
  match ← Cad.answer live a n with
  | .app (.cadSceneRead src sid n v d msg) =>
    let some old := old? | return .app (.cadSceneRead src sid n v d msg)
    if msg.scene.coming > 0 then return .app (.cadSceneRead src sid n v d msg)
    let r := Cad.Diff.of old msg.scene
    return .app (.cadSceneRead src sid n v d
      { msg with scene := r.shape, marks := r.marks, same := r.same })
  | e => return e

/-- Ends the worker of the trial, when there is one. -/
def close (sh : Shell) : IO Shell := do
  let some l := sh.cadTrial? | return sh
  l.session.close "the preview is over"
  return { sh with cadTrial? := none }

/-- The worker `l` of a preview whose form is closed. When it draws, or has drawn, the bodies of a
part that OK has written, it becomes the worker of the document's view, so that the drawing goes on:
the text of the view begins with the text that the worker has (`Cad.trialText`), and the worker gets
the rest of it. Until the view has that text the worker waits. In every other case it ends. It ends
too when the view's own worker has read that text already, as after OK without a change, so that
nothing is read or drawn twice. The folder's trust is asked for the new text as for any other. -/
def handOn (sh : Shell) (l : CadLive) : IO Shell := do
  let several := (← l.session.drawing.get).isSome || (← l.last.get).isSome
  if !several || (← l.session.closed.get) || (← l.updating.get) then return ← close sh
  let text := (← l.session.doc.get).text
  let tab? := sh.st.allDocs.find? fun d => d.kind == .text && d.doc.path == l.src
  let (some p, some tab) := (sh.st.paneOf? l.src, tab?) | close sh
  if p.restricted.isSome then return ← close sh
  if Cad.trialText ("\n".intercalate tab.buf.lines.toList) != text then return ← close sh
  if p.srcGen != some (tab.uid, tab.editGen) then return sh
  if p.listed == some p.version then return ← close sh
  let version := max p.version (← l.session.doc.get).version + 1
  for old in sh.cadLive do
    if old.src == l.src then old.session.close "the worker of the preview goes on"
  l.updating.set true
  discard <| IO.asTask (prio := .dedicated) do
    try l.session.update version p.text p.readAt (keep := true)
    finally
      l.handed.set version
      l.updating.set false
  let st := sh.st.modifyCad l.src fun p => { p with version, sid := l.session.id, asking := none }
  return { sh with st, cadTrial? := none, needFrame := true
                   cadLive := (sh.cadLive.filter (·.src != l.src)).push l }

/-- Keeps the worker of the preview in step with the trial of the state: opened for it and ended
with it, given its newest text, and asked for what the trial needs next. -/
def sync (sh : Shell) : IO Shell := do
  let some t := sh.st.trial?
    | match sh.cadTrial? with
      | some l => return ← handOn sh l
      | none => return sh
  if t.stopped then return ← close sh
  let mut sh := sh
  -- a session of an older trial, or a closed one (Stop Trusting)
  if let some l := sh.cadTrial? then
    if l.src != t.src || l.session.id != t.sid || (← l.session.closed.get) then sh ← close sh
  let l ← match sh.cadTrial? with
    | some l => pure l
    | none =>
      let session ← (sh.cadOpen?.getD Cad.openSession) t.src t.version t.text t.readAt
      let l : CadLive :=
        { src := t.src, session, handed := ← IO.mkRef t.version, updating := ← IO.mkRef false
          keys := ← IO.mkRef #[], look := ← IO.mkRef {}, observed := ← IO.mkRef none
          last := ← IO.mkRef none, prints := ← IO.mkRef none, stopped := ← IO.mkRef false }
      let trial := { t with sid := session.id, asking := none, ready := false }
      sh := { sh with cadTrial? := some l, st := { sh.st with trial? := some trial } }
      pure l
  let some t := sh.st.trial? | return sh
  if (← l.handed.get) < t.version then
    if ← l.updating.get then return sh
    -- a request about the older text gets a moment to end by itself
    if t.asking.isSome && t.ready && sh.st.nowMs < t.textAt + Cad.Trial.graceMs then return sh
    l.updating.set true
    let (v, text, readAt?) := (t.version, t.text, t.readAt)
    discard <| IO.asTask (prio := .dedicated) do
      try l.session.update v text readAt?
      finally
        l.handed.set v
        l.updating.set false
    return sh
  if t.asking.isSome || (← l.updating.get) then return sh
  let some a := sh.st.trialAsk? | return sh
  let old? := do
    let p ← sh.st.paneOf? t.src
    if p.outOfDate then none
    let old := (← p.meshScene?).scene
    if old.coming > 0 then none
    return old
  let n := l.asks + 1
  sh := { sh with cadTrial? := some { l with asks := n },
                  st := { sh.st with trial? := some { t with asking := some n } } }
  let job ← IO.asTask (prio := .dedicated) (answer l old? a n)
  return { sh with jobs := sh.jobs.push job }

end Ideil.UI.App.CadPreview
