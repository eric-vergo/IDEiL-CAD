/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import IdeilProofs.ExportCurrent
import Ideil.UI.RunDialog

/-!
# Progress of a current export

The form commits a selection. When the preceding task finishes, the shell can issue that
request even if a feature preview has its own serial. A worker that restarts must first
redraw the same complete scene and supply matching observations of its imports.

The results are about the reducer, scheduler and checked-write arguments. They do not
promise a time bound on a background task or that a disk write succeeds.
-/

namespace IdeilProofs.ExportProgress

open Ideil.Core Ideil.UI Ideil.UI.App.Cad Ideil.Project.CadWorker
open IdeilProofs.ExportCurrent

/-- At the next free slot the shell selects the exact export and records the actual request number. -/
def Sends (s : State) (src : System.FilePath) (x : Cad.Export) (a : Cad.Ask) : Prop :=
  ∃ p, s.printPane? src = some p ∧ p.next? = some a ∧
    dispatchPrint? s src x.sid = some (x, a) ∧
    ∀ n now, (p.asked n a now).asking = some n ∧
      (p.asked n a now).printing = some { of := x, ask := a, request? := some n }

/-- Any queued current export can run at the next free slot. Neither the current preview
nor the shared allocator's counter is constrained. -/
def Runnable : Prop :=
  ∀ (s : State) (src : System.FilePath) (p : Cad.Pane) (x : Cad.Export) (a : Cad.Ask),
    Current s src x p → 0 < x.version → p.lastExport = x.serial →
    (a = .print x.version x.job ∨ ∃ gs, a = .printSave x.version x.serial gs) →
    p.printing = some { of := x, ask := a } → Sends s src x a

/-- A restarted worker can resume a request exactly once, preserving every choice.
An unknown or changed scene, a changed body order or missing import evidence blocks it. -/
def Resumes : Prop :=
  ∀ (x : Cad.Export) (worker run : Nat) (hash : String) (names : Array String) (same : Bool),
    x.retry? worker run hash names same =
      if x.retried = false ∧ same = true ∧ hash ≠ "" ∧
          hash = x.sceneHash ∧ names = x.names then
        some { x with worker, run, retried := true }
      else none

/-- Both confirmed actions schedule work. The view at Write may have a new preview or
be in the other editor group. The output uses the body order of the responding worker,
one guard per destination and exactly the bytes that it returned. -/
def Arrives : Prop :=
  ∀ (s t : State) (a : Form.Answer) (original x : Cad.Export) (p : Cad.Pane)
    (reply : Array (Ideil.Engine.Protocol.CadPrintFile × ByteArray))
    (shown : Array Cad.PrintFile) (doc : DocVersion),
    let paths := CadPrint.pathsOf x.job (reply.map (·.1.body))
    let guards := (shown.map (·.found)).map Recorded.ofFound
    let files := paths.zip (reply.map (·.2))
    s.preparePrint a = .ok original → Follows original x → 0 < x.version →
    Current t a.src x p → p.lastExport = x.serial → p.printing = none →
    paths.size = reply.size → shown.size = reply.size →
    (if x.job.joined || x.job.selected.isEmpty then reply.size = 1
     else reply.map (·.1.body) = x.job.selected) →
    doc.version = x.version → doc.text = x.text →
    (∃ u, s.startPrint a = .ok (u, x.serial) ∧
      Sends u a.src original (.print original.version original.job)) ∧
    keepPrint x x.version x.worker paths reply = .ok (x, files) ∧
    ((CadPrint.madeDialog (x.job.format == .step) a.src x shown).buttons[0]?).map Prod.snd =
      some (.printSave a.src x (shown.map (·.found))) ∧
    Sends (t.savePrint a.src x guards).1 a.src x (.printSave x.version x.serial guards) ∧
    takePrint x x.version x.serial guards (some (guards, x, files)) = (some files, none) ∧
    printWrites x files guards x.sid x.worker false false none doc = .ok (files.zip guards)

/-- The actual answer of an issued, current print opens the write question when no other
dialog is in front. A matching successful save releases the busy state. -/
def Delivered : Prop :=
  ∀ (s : State) (src : System.FilePath) (x : Cad.Export) (p : Cad.Pane) (n : Nat)
    (shown : Array Cad.PrintFile) (guards : Array Recorded) (saved : Array System.FilePath),
    Current s src x p → p.asking = some n → s.overlay = none → p.lastExport = x.serial →
    (p.printing = some { of := x, ask := .print x.version x.job, request? := some n } →
      let t := (s.cadPrintedMsg src x.sid n x.serial (.made shown)).1
      t.dialog? = some (CadPrint.madeDialog (x.job.format == .step) src x shown) ∧
      ∃ q, Current t src x q ∧ q.asking = none ∧ q.printing = none ∧ q.lastExport = x.serial) ∧
    (p.printing = some { of := x, ask := .printSave x.version x.serial guards,
                         request? := some n } →
      ∃ q, (s.cadPrintedMsg src x.sid n x.serial (.saved saved)).1.printPane? src = some q ∧
        q.asking = none ∧ q.printing = none)

/-- The matching redraw response really does schedule the new worker, preserving the
serial, names, selection and destination of the original OK. -/
def Redrawn : Prop :=
  ∀ (s : State) (src : System.FilePath) (x : Cad.Export) (p : Cad.Pane) (n worker run : Nat),
    Current s src x p → 0 < x.version → p.lastExport = x.serial → p.asking = some n →
    p.printing = some { of := x, ask := .print x.version x.job, request? := some n } →
    x.retried = false → x.sceneHash.isEmpty = false →
    let t := (s.cadPrintedMsg src x.sid n x.serial
      (.redrawn worker run x.sceneHash x.names true)).1
    (∃ q, t.printPane? src = some q ∧ q.asking = none) ∧
    Sends t src { x with worker, run, retried := true } (.print x.version x.job)

/-- Without any freshness or counter assumptions, a queued save at an idle pane
is either dispatched or removed with a refusal. -/
def Resolves : Prop :=
  ∀ (s : State) (src : System.FilePath) (p : Cad.Pane) (x : Cad.Export)
    (v serial : Nat) (gs : Array Recorded) (request? : Option Nat) (stop : Bool),
    s.printPane? src = some p → p.asking = none → p.restricted = none →
    0 < p.version → p.sid = x.sid →
    p.printing = some { of := x, ask := .printSave v serial gs, request?, stop } →
    p.next? = some (.printSave v serial gs) ∧
      (dispatchPrint? s src p.sid = some (x, .printSave v serial gs) ∨
        (dispatchPrint? s src p.sid = none ∧
          ∃ q, (declinePrint s src x).printPane? src = some q ∧ q.printing = none))

/-- The first button of the offered dialog actually takes a current, answered export
through the dialog reducer to a runnable checked write. -/
def Click : Prop :=
  ∀ (s : State) (src : System.FilePath) (p : Cad.Pane) (x : Cad.Export) (n : Nat)
    (shown : Array Cad.PrintFile) (run : Command → State → State × Array Cmd),
    Current s src x p → p.asking = some n → s.overlay = none → p.lastExport = x.serial →
    0 < x.version →
    p.printing = some { of := x, ask := .print x.version x.job, request? := some n } →
    let t := (s.cadPrintedMsg src x.sid n x.serial (.made shown)).1
    let d := CadPrint.madeDialog (x.job.format == .step) src x shown
    let guards := (shown.map (·.found)).map Recorded.ofFound
    t.dialog? = some d ∧ ∃ a, (d.buttons[0]?).map Prod.snd = some a ∧
      Sends (State.dialogRun run t a).1 src x (.printSave x.version x.serial guards)

end IdeilProofs.ExportProgress
