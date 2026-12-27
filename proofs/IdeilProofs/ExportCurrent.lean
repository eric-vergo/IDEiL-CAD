/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.View
import Ideil.UI.App.Cad
import Ideil.UI.RunCadPrint

/-!
# The part confirmed for export

OK binds the scene, text, selection and worker to a single request. A worker may restart inside
a session and read different imports without the document version changing. Its start number is
therefore checked separately. The final check uses the observations supplied by the shell. It
does not assert that a change on disk has been observed or that a write will succeed.

The selection law compares the actual worker filter on the scene names with the form fields.
Agreement of the worker's evaluation with the scene is a separate obligation.
-/

namespace IdeilProofs.ExportCurrent

open Ideil.Core Ideil.UI Ideil.UI.App.Cad Ideil.Project.CadWorker

/-- The pane still has the confirmed text, session and version, with no pending edit. A view
whose text tab has closed retains its last text. Every open source tab must agree. -/
def Current (s : State) (src : System.FilePath) (x : Cad.Export) (p : Cad.Pane) : Prop :=
  s.printPane? src = some p ∧ p.restricted = none ∧ p.dueAt = none ∧
  p.srcGen = x.gen ∧ p.text = x.text ∧ p.version = x.version ∧ p.sid = x.sid ∧
  ∀ d ∈ s.allDocs, (d.kind == .text) = true → d.doc.path = src →
    some (d.uid, d.editGen) = x.gen

/-- The names selected by the worker, in order, agree with all the ticks, the currently
visible bodies or the whole, according to the mode of the form. -/
def Selection (job : Cad.PrintJob) (names hidden : Array String) (vs : Form.Values) : Prop :=
  job.bodies = names.size ∧
  names.filter (CadView.Cad.View.exportBody job.only) = job.selected ∧
  job.selected =
    (if vs.choice "bodies" = "chosen" then names.filter fun n => vs.flag ("body:" ++ n)
     else if vs.choice "bodies" = "shown" then names.filter (!hidden.contains ·)
     else names)

/-- A successful OK starts the exact job of the current picture and the confirmed form. -/
def Confirmed : Prop :=
  ∀ (s : State) (a : Form.Answer) (u : State) (k : Nat),
    s.startPrint a = .ok (u, k) →
    ∃ x p sc vs, s.preparePrint a = .ok x ∧ Current s a.src x p ∧
      p.scene = some sc ∧ p.pick = some sc.decl ∧ sc.version = p.version ∧
      p.outOfDate = false ∧ a.target? = some sc.decl.toString ∧ a.values? = some vs ∧
      x.worker = sc.worker ∧ x.job.decl = sc.decl ∧ x.serial = p.writings + 1 ∧
      Selection x.job (sc.scene.bodies.map (·.name)) p.hidden vs ∧ k = x.serial ∧
      u = s.modifyCad a.src fun q =>
        { q with writings := k, printing := some { of := x, ask := .print x.version x.job } }

/-- A stale, busy or superseded dialog cannot install a write in either editor group. -/
def Refused : Prop :=
  ∀ (s : State) (src : System.FilePath) (x : Cad.Export) (found : Array Recorded),
    (¬ ∃ p, Current s src x p ∧ p.writings = x.serial ∧ p.printing = none) →
    (s.savePrint src x found).1.allDocs = s.allDocs ∧
      (s.savePrint src x found).2 = #[.redraw]

/-- The shell accepts only files of the right version and worker. Separate files must name
exactly the selected bodies. Paths and bytes stay paired at each index. -/
def Retained : Prop :=
  ∀ (x : Cad.Export) (v worker : Nat) (paths : Array System.FilePath)
    (reply : Array (Ideil.Engine.Protocol.CadPrintFile × ByteArray)) (held),
    keepPrint x v worker paths reply = .ok held →
    v = x.version ∧ worker = x.worker ∧ paths.size = reply.size ∧
    held = (x, paths.zip (reply.map (·.2))) ∧ held.2.size = reply.size ∧
    (if x.job.joined || x.job.selected.isEmpty then reply.size = 1
     else reply.map (·.1.body) = x.job.selected)

/-- A file command, from dispatch to the argument array of checked writes. The retained files
must be those of this exact export. Each replacement guard accompanies the corresponding bytes. -/
def Authorized : Prop :=
  ∀ (s : State) (src : System.FilePath) (x : Cad.Export) (sid worker v serial : Nat)
    (held rest : Option (Cad.Export × PrintFiles)) (files : PrintFiles) (guards : Array Recorded)
    (closed stopped : Bool) (warning : Option String) (doc : DocVersion) (writes),
    dispatchPrint? s src sid = some x →
    takePrint x v serial held = (some files, rest) →
    printWrites x files guards sid worker closed stopped warning doc = .ok writes →
    (∃ p e, Current s src x p ∧ p.writings = x.serial ∧ p.printing = some e ∧
      e.of = x ∧ e.request? = none ∧ e.stop = false) ∧
    held = some (x, files) ∧ rest = none ∧ v = x.version ∧ serial = x.serial ∧
    closed = false ∧ stopped = false ∧ warning = none ∧ sid = x.sid ∧ worker = x.worker ∧
    doc.version = x.version ∧ doc.text = x.text ∧ files.size = guards.size ∧
    writes = files.zip guards ∧ writes.size = files.size

/-- Another request cannot spend these files, and a consumed request cannot spend them again. -/
def Once : Prop :=
  ∀ (x y : Cad.Export) (v serial : Nat) (files : PrintFiles),
    (x ≠ y ∨ v ≠ x.version ∨ serial ≠ x.serial) →
    takePrint x v serial (some (y, files)) = (none, some (y, files)) ∧
      takePrint x v serial none = (none, none)

/-- A mismatch with an already issued export preserves even the slot of its running task. -/
def Late : Prop :=
  ∀ (s : State) (src : System.FilePath) (sid n serial : Nat) (r : Cad.PrintEnd)
    (e : Cad.Exporting) (m : Nat),
    (s.printPane? src).bind (·.printing) = some e → e.request? = some m →
    (e.of.serial ≠ serial ∨ e.of.sid ≠ sid ∨ m ≠ n) →
      s.cadPrintedMsg src sid n serial r = (s, #[.redraw])

/-- While a new export is queued a late reply can release the old task slot. It leaves the
new export, its form and the dialog alone. -/
def Queued : Prop :=
  ∀ (s : State) (src : System.FilePath) (sid n serial : Nat) (r : Cad.PrintEnd)
    (e : Cad.Exporting),
    (s.printPane? src).bind (·.printing) = some e → e.request? = none →
    let t := s.cadPrintedMsg src sid n serial r
    t.1.allDocs.map (·.cad.printing) = s.allDocs.map (·.cad.printing) ∧
      t.1.form? = s.form? ∧ t.1.overlay = s.overlay ∧ t.2 = #[.redraw]

/-- A part with two of its three bodies selected. -/
private def form : Form.Answer :=
  { op := CadPrint.stepOp, src := "/w/a.lean", gen := some (4, 1), target? := some "base"
    values? := some #[("name", .text "part"), ("folder", .text "/w"),
      ("bodies", .choice "chosen"), ("body:core", .flag true), ("body:arm", .flag false),
      ("body:cap", .flag true)] }

/-- The same scene and text under a live session. -/
private def pane : Cad.Pane :=
  { src := form.src, version := 2, sid := 6, text := "part", srcGen := form.gen, pick := some `base
    scene := some { id := 1, version := 2, decl := `base, worker := 7
                    scene := { bodies := #["core", "arm", "cap"].map fun n =>
                      { name := n, shown := n, state := .drawn } } } }

/-- A real editor state with a text tab and the CAD view. -/
private def window (p : Cad.Pane) : State :=
  { docs := #[{ doc := { path := form.src }, uid := 4, editGen := 1
                buf := Buffer.ofString "part" }, { kind := .cad form.src, cad := p }] }

/-- A confirmed request for the two selected bodies. -/
private def ticket : Cad.Export :=
  { sid := 6, serial := 1, version := 2, worker := 7, gen := form.gen, text := "part"
    job := { decl := `base, name := "part", folder := "/w", format := .step
             only := #["core", "cap"], selected := #["core", "cap"], bodies := 3, joined := false } }

set_option maxRecDepth 4000 in
example : ((window pane).startPrint form).toOption.map Prod.snd = some 1 := by
  rfl

set_option maxRecDepth 4000 in
example : ((window pane).preparePrint form).toOption.map (·.job.only) =
    some #["core", "cap"] := by
  rfl

/-- Two distinct paths with different example bytes and two replacement guards. -/
private def files : PrintFiles := #[("/w/core.step", ⟨#[1]⟩), ("/w/cap.step", ⟨#[2]⟩)]

private def guards : Array Recorded := #[.absent, .absent]

example : dispatchPrint? ((window { pane with writings := 1 }).savePrint form.src ticket guards).1
    form.src 6 = some ticket := by
  rfl

example : takePrint ticket 2 1 (some (ticket, files)) = (some files, none) := by
  rfl

example : printWrites ticket files guards 6 7 false false none ⟨2, "part", none⟩ =
    .ok (files.zip guards) := by
  rfl

example : (printWrites ticket files guards 6 8 false false none ⟨2, "part", none⟩).toOption =
    none := by
  rfl

end IdeilProofs.ExportCurrent
