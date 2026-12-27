/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.BodyFilter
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
private def Selection (job : Cad.PrintJob) (names hidden : Array String)
    (vs : Form.Values) : Prop :=
  job.bodies = names.size ∧
  names.filter (CadView.Cad.View.exportBody job.only) = job.selected ∧
  job.selected =
    (if vs.choice "bodies" = "chosen" then names.filter fun n => vs.flag ("body:" ++ n)
     else if vs.choice "bodies" = "shown" then names.filter (!hidden.contains ·)
     else names)

/-- Successful freshness checks imply the independently stated conditions on tabs and pane. -/
private theorem current {s : State} {src : System.FilePath} {x : Cad.Export} {p : Cad.Pane}
    (hp : s.printPane? src = some p) (ok : s.exportStale? src x = none) : Current s src x p := by
  unfold State.exportStale? at ok
  rw [hp] at ok
  simp only at ok
  split at ok
  · contradiction
  next h₁ =>
    split at ok
    · contradiction
    next h₂ =>
      split at ok
      · contradiction
      next h₃ =>
        split at ok
        · contradiction
        next h₄ =>
          simp at h₁ h₂ h₃ h₄
          obtain ⟨⟨⟨hg, hd⟩, ht⟩, ha⟩ := h₂
          refine ⟨hp, h₁, hd, hg, ht, h₃, h₄, ?_⟩
          intro d hdk hkind hpath
          obtain ⟨i, hi, hi'⟩ := Array.mem_iff_getElem.mp hdk
          have hi'' := ha i hi
          rw [hi'] at hi''
          simpa [hkind, hpath] using hi''

/-- A refusal dialog cannot alter the document arrays. -/
private theorem dialog_docs (s : State) (why : String) :
    ((s.withMessage why).openDialog (CadPrint.refusedDialog why #[])).allDocs = s.allDocs := by
  unfold State.openDialog
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- A stale, busy or superseded dialog cannot install a write in either editor group. -/
theorem refused :
  let isCurrent (s : State) (src : System.FilePath) (x : Cad.Export) (p : Cad.Pane) : Prop :=
    s.printPane? src = some p ∧ p.restricted = none ∧ p.dueAt = none ∧
    p.srcGen = x.gen ∧ p.text = x.text ∧ p.version = x.version ∧ p.sid = x.sid ∧
    ∀ d ∈ s.allDocs, (d.kind == .text) = true → d.doc.path = src →
      some (d.uid, d.editGen) = x.gen
  ∀ (s : State) (src : System.FilePath) (x : Cad.Export) (found : Array Recorded),
    (¬ ∃ p, isCurrent s src x p ∧ p.lastExport = x.serial ∧ p.printing = none) →
    (s.savePrint src x found).1.allDocs = s.allDocs ∧
      (s.savePrint src x found).2 = #[.redraw] := by
  intro _ s src x found h
  unfold State.savePrint
  dsimp only
  cases hs : s.exportStale? src x with
  | some why => exact ⟨dialog_docs _ _, rfl⟩
  | none =>
    cases hp : s.printPane? src with
    | none => simp [State.exportStale?, hp] at hs
    | some p =>
      have no : (p.printing.isSome || p.lastExport != x.serial) = true := by
        apply Bool.ne_false_iff.mp
        intro neg
        simp at neg
        exact h ⟨p, current hp hs, neg.2, neg.1⟩
      simp only [Option.any_some, no, ↓reduceIte]
      exact ⟨dialog_docs _ _, trivial⟩

/-- The shell accepts only files of the right version and worker. Separate files must name
exactly the selected bodies. Paths and bytes stay paired at each index. -/
theorem retained :
  ∀ (x : Cad.Export) (v worker : Nat) (paths : Array System.FilePath)
    (reply : Array (Ideil.Engine.Protocol.CadPrintFile × ByteArray)) (held),
    keepPrint x v worker paths reply = .ok held →
    v = x.version ∧ worker = x.worker ∧ paths.size = reply.size ∧
    held = (x, paths.zip (reply.map (·.2))) ∧ held.2.size = reply.size ∧
    (if x.job.joined || x.job.selected.isEmpty then reply.size = 1
     else reply.map (·.1.body) = x.job.selected) := by
  intro x v worker paths reply held h
  unfold keepPrint at h
  split at h
  · contradiction
  next hv =>
    split at h
    · contradiction
    next hw =>
      split at h
      · contradiction
      next hs =>
        simp at hv hw hs
        split
        · next whole =>
            rw [ite_eq_left whole] at h
            split at h
            · contradiction
            next hn =>
              cases h
              exact ⟨hv, hw, hs, rfl, by simp [hs], by simpa using hn⟩
        · next separate =>
            rw [ite_eq_right separate] at h
            split at h
            · contradiction
            next hn =>
              cases h
              exact ⟨hv, hw, hs, rfl, by simp [hs], by simpa using hn⟩

/-- The dispatching pane owns the confirmed request and has no answer pending for it. -/
private theorem dispatch {s : State} {src : System.FilePath} {sid : Nat} {x : Cad.Export}
    {ask : Cad.Ask} (ok : dispatchPrint? s src sid = some (x, ask)) :
    ∃ p e, Current s src x p ∧ p.lastExport = x.serial ∧ p.printing = some e ∧
      e.of = x ∧ e.ask = ask ∧ e.request? = none ∧ e.stop = false := by
  unfold dispatchPrint? at ok
  split at ok
  · contradiction
  next p hp =>
    split at ok
    · contradiction
    next e he =>
      split at ok
      · contradiction
      next h =>
        simp only [Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        simp at h
        obtain ⟨⟨⟨⟨hstop, hreq⟩, _⟩, hserial⟩, hfresh⟩ := h
        exact ⟨p, e, current hp hfresh, hserial.symm, he, rfl, rfl, hreq, hstop⟩

/-- A successful take consumes exactly the named entry and the save command agrees with it. -/
private theorem taken {x : Cad.Export} {v serial : Nat} {guards : Array Recorded}
    {held rest : Option (Array Recorded × Cad.Export × PrintFiles)} {fs : PrintFiles}
    (h : takePrint x v serial guards held = (some fs, rest)) :
    held = some (guards, x, fs) ∧ rest = none ∧ v = x.version ∧ serial = x.serial := by
  unfold takePrint at h
  split at h
  · split at h
    · next hk =>
        simp at h
        rcases hk with ⟨rfl, rfl, rfl, rfl⟩
        simp [h.1, h.2.symm]
    · simp at h
  · simp at h

/-- A file command, from dispatch to the argument array of checked writes. The retained files
must be those of this exact export. Each replacement guard accompanies the corresponding bytes. -/
theorem authorized :
  let isCurrent (s : State) (src : System.FilePath) (x : Cad.Export) (p : Cad.Pane) : Prop :=
    s.printPane? src = some p ∧ p.restricted = none ∧ p.dueAt = none ∧
    p.srcGen = x.gen ∧ p.text = x.text ∧ p.version = x.version ∧ p.sid = x.sid ∧
    ∀ d ∈ s.allDocs, (d.kind == .text) = true → d.doc.path = src →
      some (d.uid, d.editGen) = x.gen
  ∀ (s : State) (src : System.FilePath) (x : Cad.Export) (sid worker v serial : Nat)
    (held rest : Option (Array Recorded × Cad.Export × PrintFiles))
    (files : PrintFiles) (guards : Array Recorded)
    (closed stopped : Bool) (warning : Option String) (doc : DocVersion) (writes),
    dispatchPrint? s src sid = some (x, .printSave v serial guards) →
    takePrint x v serial guards held = (some files, rest) →
    printWrites x files guards sid worker closed stopped warning doc = .ok writes →
    (∃ p e, isCurrent s src x p ∧ p.lastExport = x.serial ∧ p.printing = some e ∧
      e.of = x ∧ e.ask = .printSave v serial guards ∧ e.request? = none ∧ e.stop = false) ∧
    held = some (guards, x, files) ∧ rest = none ∧ v = x.version ∧ serial = x.serial ∧
    closed = false ∧ stopped = false ∧ warning = none ∧ sid = x.sid ∧ worker = x.worker ∧
    doc.version = x.version ∧ doc.text = x.text ∧ files.size = guards.size ∧
    writes = files.zip guards ∧ writes.size = files.size := by
  intro _ s src x sid worker v serial held rest fs rs closed stopped warning doc writes hd ht hw
  obtain ⟨hheld, hrest, hv, hserial⟩ := taken ht
  refine ⟨dispatch hd, hheld, hrest, hv, hserial, ?_⟩
  unfold printWrites at hw
  split at hw
  · contradiction
  next hsize =>
    split at hw
    · contradiction
    next hlive =>
      cases warning with
      | some why => contradiction
      | none =>
        simp at hlive hsize
        simp only at hw
        split at hw
        · contradiction
        next hdoc =>
          simp at hdoc
          cases hw
          exact ⟨hlive.1.1, hdoc.1.1, rfl, hlive.1.2, hlive.2, hdoc.1.2, hdoc.2,
            hsize, rfl, by simp [hsize]⟩

/-- Another request cannot spend these files, and a consumed request cannot spend them again. -/
theorem once :
  ∀ (x y : Cad.Export) (v serial : Nat) (seen guards : Array Recorded) (files : PrintFiles),
    (x ≠ y ∨ v ≠ x.version ∨ serial ≠ x.serial ∨ seen ≠ guards) →
    takePrint x v serial guards (some (seen, y, files)) = (none, some (seen, y, files)) ∧
      takePrint x v serial guards none = (none, none) := by
  intro x y v serial seen gs fs h
  have ne : ¬(y = x ∧ v = x.version ∧ serial = x.serial ∧ seen = gs) := by
    rintro ⟨rfl, rfl, rfl, rfl⟩
    simp at h
  simp [takePrint, ne]

/-- A mismatch with an already issued export preserves even the slot of its running task. -/
theorem late :
  ∀ (s : State) (src : System.FilePath) (sid n serial : Nat) (r : Cad.PrintEnd)
    (e : Cad.Exporting) (m : Nat),
    (s.printPane? src).bind (·.printing) = some e → e.request? = some m →
    (e.of.serial ≠ serial ∨ e.of.sid ≠ sid ∨ m ≠ n) →
      s.cadPrintedMsg src sid n serial r = (s, #[.redraw]) := by
  intro s src sid n serial r e m hw hm wrong
  have h : (e.request?.isSome &&
      (e.of.serial != serial || e.of.sid != sid || e.request? != some n)) = true := by
    simp [hm, or_assoc, wrong]
  simp only [State.cadPrintedMsg, hw, Option.any_some, h, ↓reduceIte, Id.run_pure]

/-- Releasing a task slot in a document array leaves all its exports alone. -/
private theorem map_modify (ds : Array EditorDoc) (i : Nat) (f : Cad.Pane → Cad.Pane)
    (h : ∀ p, (f p).printing = p.printing) :
    ((ds.modify i fun d => { d with cad := f d.cad }).map (·.cad.printing)) =
      ds.map (·.cad.printing) := by
  apply Array.ext
  · simp
  · intro j hj hk
    simp only [Array.getElem_map, Array.getElem_modify]
    split
    · exact h _
    · rfl

/-- While a new export is queued a late reply can release the old task slot. It leaves the
new export, its form and the dialog alone. -/
theorem queued :
  ∀ (s : State) (src : System.FilePath) (sid n serial : Nat) (r : Cad.PrintEnd)
    (e : Cad.Exporting),
    (s.printPane? src).bind (·.printing) = some e → e.request? = none →
    let t := s.cadPrintedMsg src sid n serial r
    t.1.allDocs.map (·.cad.printing) = s.allDocs.map (·.cad.printing) ∧
      t.1.form? = s.form? ∧ t.1.overlay = s.overlay ∧ t.2 = #[.redraw] := by
  intro s src sid n serial r e hw he
  let release (p : Cad.Pane) :=
    if sid != p.sid || p.asking != some n then p else { p with asking := none }
  have preserves : ∀ p, (release p).printing = p.printing := by
    intro p
    unfold release
    split <;> rfl
  have eq : s.cadPrintedMsg src sid n serial r = (s.modifyCad src release, #[.redraw]) := by
    simp only [State.cadPrintedMsg, hw, Option.any_some, he, Option.isSome_none,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.isNone_none, Id.run_pure]
    rfl
  rw [eq]
  dsimp only
  unfold State.modifyCad
  split
  · next i _ =>
      exact ⟨by simp [State.allDocs, map_modify _ i release preserves], rfl, rfl, rfl⟩
  · split
    · next g hg =>
        split
        · next i _ =>
            exact ⟨by simp [State.allDocs, hg, map_modify _ i release preserves], rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩

/-- A nonempty subset of the scene can be recovered by name, even when all names were
selected and the protocol abbreviates that list by the empty array. -/
private theorem selected (ns : Array String) (p : String → Bool)
    (hne : (ns.filter p).isEmpty = false) :
    let sel := ns.filter p
    let only := if sel.size = ns.size then #[] else sel
    ns.filter (CadView.Cad.View.exportBody only) = sel ∧
      (if only.isEmpty then ns else only) = sel := by
  dsimp only
  by_cases hs : (ns.filter p).size = ns.size
  · have hall := Array.filter_eq_self.mpr (Array.filter_size_eq_size.mp hs)
    simp [hall, CadView.Cad.View.exportBody]
  · simp only [hs, ↓reduceIte, hne, Bool.false_eq_true, and_true]
    apply Array.ext'
    rw [Array.toList_filter, Array.toList_filter]
    apply List.filter_congr
    intro n hn
    have hmem : n ∈ ns := by simpa using hn
    apply Bool.eq_iff_iff.mpr
    simp [CadView.Cad.View.exportBody, hne, hmem]

/-- The production choice of names agrees with the two explicit modes and the default. -/
private theorem filter_ok {ns hidden only : Array String} {vs : Form.Values}
    (ok : CadPrint.onlyOf ns hidden vs = .ok only) :
    let sel := if only.isEmpty then ns else only
    ns.filter (CadView.Cad.View.exportBody only) = sel ∧
    sel = (if vs.choice "bodies" = "chosen" then ns.filter fun n => vs.flag ("body:" ++ n)
      else if vs.choice "bodies" = "shown" then ns.filter (!hidden.contains ·) else ns) := by
  unfold CadPrint.onlyOf at ok
  dsimp only at ok ⊢
  simp only [beq_iff_eq] at ok
  split at ok
  · next h =>
      rw [ite_eq_left h]
      split at ok
      · contradiction
      next hn =>
        cases ok
        obtain ⟨h₁, h₂⟩ := selected ns (fun n => vs.flag (CadPrint.bodyId n))
          (Bool.eq_false_iff.mpr hn)
        exact ⟨h₁.trans h₂.symm, h₂⟩
  next h =>
    rw [ite_eq_right h]
    split at ok
    · next hi =>
        rw [ite_eq_left hi]
        split at ok
        · contradiction
        next hn =>
          cases ok
          obtain ⟨h₁, h₂⟩ := selected ns (!hidden.contains ·) (Bool.eq_false_iff.mpr hn)
          exact ⟨h₁.trans h₂.symm, h₂⟩
    next hi =>
      cases ok
      simp [hi, CadView.Cad.View.exportBody]

/-- A successful bind exposes the first result and the continuation for that very result. -/
private theorem bind_ok {α β : Type} {t : Except String α} {f : α → Except String β} {b : β}
    (h : (t >>= f) = .ok b) : ∃ a, t = .ok a ∧ f a = .ok b := by
  cases t with
  | error e => contradiction
  | ok a => exact ⟨a, rfl, h⟩

/-- Passing the final validation returns precisely the constructed value. -/
private theorem check_ok {α : Type} {c : Prop} [Decidable c] {msg : String} {a b : α}
    (h : (if c then (do throw msg; pure a) else pure a) = (Except.ok b : Except String α)) :
    a = b := by
  split at h
  · contradiction
  · exact Except.ok.inj h

/-- Name, accuracy and destination validation leave the definition and selection intact. -/
private theorem job_ok {s : State} {step : Bool} {d : Lean.Name} {ns hidden : Array String}
    {vs : Form.Values} {job : Cad.PrintJob}
    (ok : CadPrint.jobOf s step d ns hidden vs = .ok job) :
    job.decl = d ∧ Selection job ns hidden vs := by
  unfold CadPrint.jobOf at ok
  obtain ⟨only, ho, rest⟩ := bind_ok ok
  obtain ⟨_, _, h⟩ := bind_ok rest
  cases hn : CadPrint.nameProblem? vs with
  | some why => rw [hn] at h; contradiction
  | none =>
    simp only [hn] at h
    have hj := check_ok h
    subst job
    exact ⟨rfl, rfl, filter_ok ho⟩

/-- A successful OK starts one export of the current picture: it has the text, version, scene and
definition of the picture, and its bodies are those that the confirmed form chooses. The form's
other fields (the name of the files, the folder, the format, the accuracy, and whether the bodies
are joined or separate) are not part of the statement. -/
theorem confirmed :
  let isCurrent (s : State) (src : System.FilePath) (x : Cad.Export) (p : Cad.Pane) : Prop :=
    s.printPane? src = some p ∧ p.restricted = none ∧ p.dueAt = none ∧
    p.srcGen = x.gen ∧ p.text = x.text ∧ p.version = x.version ∧ p.sid = x.sid ∧
    ∀ d ∈ s.allDocs, (d.kind == .text) = true → d.doc.path = src →
      some (d.uid, d.editGen) = x.gen
  let selection (job : Cad.PrintJob) (names hidden : Array String) (vs : Form.Values) : Prop :=
    job.bodies = names.size ∧
    names.filter (CadView.Cad.View.exportBody job.only) = job.selected ∧
    job.selected =
      (if vs.choice "bodies" = "chosen" then names.filter fun n => vs.flag ("body:" ++ n)
       else if vs.choice "bodies" = "shown" then names.filter (!hidden.contains ·)
       else names)
  ∀ (s : State) (a : Form.Answer) (u : State) (k : Nat),
    s.startPrint a = .ok (u, k) →
    ∃ x p sc vs, s.preparePrint a = .ok x ∧ isCurrent s a.src x p ∧
      p.scene = some sc ∧ p.pick = some sc.decl ∧ sc.version = p.version ∧
      p.outOfDate = false ∧ a.target? = some sc.decl.toString ∧ a.values? = some vs ∧
      x.worker = sc.worker ∧ x.run = sc.run ∧ x.sceneHash = sc.scene.sceneHash ∧
      x.divisions = sc.divisions ∧ x.names = sc.scene.bodies.map (·.name) ∧
      x.retried = false ∧ x.job.decl = sc.decl ∧ x.serial = p.writings + 1 ∧
      selection x.job (sc.scene.bodies.map (·.name)) p.hidden vs ∧ k = x.serial ∧
      u = s.modifyCad a.src fun q =>
        { q with writings := k, lastExport := k,
                 printing := some { of := x, ask := .print x.version x.job } } := by
  intro _ _ s a u k h
  unfold State.startPrint at h
  obtain ⟨x, hx, hu⟩ := bind_ok h
  have prepared := hx
  unfold State.preparePrint at hx
  cases hvs : a.values? with
  | none => rw [hvs] at hx; contradiction
  | some vs =>
    rw [hvs] at hx
    cases hp : s.printPane? a.src with
    | none => simp [hp, throw, throwThe, MonadExceptOf.throw] at hx
    | some p =>
      simp only [hp] at hx
      split at hx
      · contradiction
      cases hd : p.pick with
      | none => simp [hd, throw, throwThe, MonadExceptOf.throw] at hx
      | some d =>
        simp only [hd] at hx
        split at hx
        · contradiction
        next target =>
          split at hx
          · contradiction
          next fresh =>
            simp at target fresh
            cases hs : State.sceneNow? p d with
            | none => simp [hs, throw, throwThe, MonadExceptOf.throw] at hx
            | some sc =>
              simp only [hs] at hx
              split at hx
              · contradiction
              next =>
                obtain ⟨job, hj, hfinal⟩ := bind_ok hx
                obtain ⟨hdecl, hsel⟩ := job_ok hj
                simp [State.sceneNow?, fresh] at hs
                obtain ⟨hscene, hname, hversion⟩ := hs
                split at hfinal
                · contradiction
                next hnow =>
                  cases hfinal
                  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hu
                  subst hname
                  obtain ⟨hu, hk⟩ := hu
                  subst k
                  have hf := Option.eq_none_iff_forall_ne_some.mpr hnow
                  exact ⟨_, p, sc, vs, prepared, current hp hf, hscene, hd, hversion, fresh,
                    target, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdecl, rfl, hsel, rfl, hu.symm⟩

/-- Revalidation changes the worker identity and retry flag only. -/
theorem follows {a x : Cad.Export}
    (h : x = a ∨ ∃ w r hash names same, a.retry? w r hash names same = some x) :
    x = a ∨ (a.retried = false ∧ a.sceneHash.isEmpty = false ∧
      x = { a with worker := x.worker, run := x.run, retried := true }) := by
  rcases h with rfl | ⟨w, r, hash, names, same, h⟩
  · exact Or.inl rfl
  unfold Cad.Export.retry? at h
  split at h
  · contradiction
  next ready =>
    cases h
    simp at ready
    obtain ⟨⟨⟨⟨h₁, _⟩, h₂⟩, h₃⟩, _⟩ := ready
    exact Or.inr ⟨h₁, by simpa [h₃] using h₂, rfl⟩

/-- From OK through the shell's reply, the dialog and the final checked-write arguments.
The states at OK and dispatch are arbitrary, so intervening edits need no scheduling assumption.
The IO observations are the reply, the presentation of files and destination guards, the cache
entry delivered by the atomic take, and the session readings just before writing. The paths for
writing are computed from the reply. The IO loop presenting them is outside this theorem. -/
theorem whole :
  let isCurrent (s : State) (src : System.FilePath) (x : Cad.Export) (p : Cad.Pane) : Prop :=
    s.printPane? src = some p ∧ p.restricted = none ∧ p.dueAt = none ∧
    p.srcGen = x.gen ∧ p.text = x.text ∧ p.version = x.version ∧ p.sid = x.sid ∧
    ∀ d ∈ s.allDocs, (d.kind == .text) = true → d.doc.path = src →
      some (d.uid, d.editGen) = x.gen
  let afterOK (original x : Cad.Export) : Prop :=
    x = original ∨ ∃ worker run hash names same, original.retry? worker run hash names same = some x
  let selection (job : Cad.PrintJob) (names hidden : Array String) (vs : Form.Values) : Prop :=
    job.bodies = names.size ∧
    names.filter (CadView.Cad.View.exportBody job.only) = job.selected ∧
    job.selected =
      (if vs.choice "bodies" = "chosen" then names.filter fun n => vs.flag ("body:" ++ n)
       else if vs.choice "bodies" = "shown" then names.filter (!hidden.contains ·)
       else names)
  ∀ (s t : State) (a : Form.Answer) (original x y : Cad.Export)
    (rv rw sid worker v serial : Nat)
    (reply : Array (Ideil.Engine.Protocol.CadPrintFile × ByteArray)) (stored)
    (shown : Array Cad.PrintFile) (guards : Array Recorded) (fs : PrintFiles)
    (rest) (closed stopped : Bool) (warning : Option String) (doc : DocVersion) (writes),
    let paths := CadPrint.pathsOf x.job (reply.map (·.1.body))
    s.preparePrint a = .ok original → afterOK original x →
    keepPrint x rv rw paths reply = .ok stored →
    dispatchPrint? t a.src sid = some (y, .printSave v serial guards) →
    takePrint y v serial guards (some ((shown.map (·.found)).map Recorded.ofFound, stored)) =
      (some fs, rest) →
    printWrites y fs guards sid worker closed stopped warning doc = .ok writes →
    (∃ u, s.startPrint a = .ok (u, serial)) ∧
    (∃ p sc vs, isCurrent s a.src original p ∧ p.scene = some sc ∧ sc.worker = original.worker ∧
      a.values? = some vs ∧ selection x.job (sc.scene.bodies.map (·.name)) p.hidden vs) ∧
    (∃ q, isCurrent t a.src x q ∧ q.lastExport = serial) ∧
    y = x ∧ x.job = original.job ∧ x.serial = original.serial ∧
    (worker = original.worker ∨ x.retried = true) ∧ v = x.version ∧ rv = v ∧
    rw = worker ∧ sid = x.sid ∧ serial = x.serial ∧
    closed = false ∧ stopped = false ∧ warning = none ∧ doc.text = x.text ∧ doc.version = v ∧
    ((CadPrint.madeDialog (x.job.format == .step) a.src x shown).buttons[0]?).map Prod.snd =
      some (.printSave a.src x (shown.map (·.found))) ∧
    guards = (shown.map (·.found)).map Recorded.ofFound ∧ rest = none ∧
    writes = (paths.zip (reply.map (·.2))).zip guards ∧ writes.size = reply.size ∧
    (if x.job.joined || x.job.selected.isEmpty then reply.size = 1
     else reply.map (·.1.body) = x.job.selected) := by
  intro _ _ _ s t a original x y rv rw sid worker v serial reply stored shown guards fs rest
    closed stopped warning doc writes paths ok follow keep send take issue
  have linked : x.job = original.job ∧ x.serial = original.serial ∧
      (x.worker = original.worker ∨ x.retried = true) := by
    rcases follows follow with rfl | ⟨_, _, eq⟩
    · exact ⟨rfl, rfl, Or.inl rfl⟩
    · rw [eq]
      exact ⟨rfl, rfl, Or.inr rfl⟩
  obtain ⟨job, serialEq, origin⟩ := linked
  obtain ⟨hrv, hrw, _, saved, size, labels⟩ := retained x rv rw paths reply stored keep
  obtain ⟨⟨q, _, now, count, _⟩, key, spent, hv, hs, hc, ht, hw, hsid, hworker,
      hdv, hdt, _, out, hsize⟩ :=
    authorized t a.src y sid worker v serial _ rest fs guards closed stopped warning doc writes
      send take issue
  obtain ⟨seen, cache⟩ := Prod.mk.inj (Option.some.inj key)
  rw [cache] at saved size
  obtain ⟨rfl, payload⟩ := Prod.mk.inj saved
  have started : ∃ u, s.startPrint a = .ok (u, serial) := by
    unfold State.startPrint
    rw [ok, hs, serialEq]
    exact ⟨_, rfl⟩
  obtain ⟨u, hu⟩ := started
  obtain ⟨z, p, sc, vs, hz, before, scene, _, _, _, _, values, drew, _, _, _, _, _, _, _, sel, _⟩ :=
    confirmed s a u serial hu
  rw [ok] at hz
  cases hz
  exact ⟨⟨u, hu⟩, ⟨p, sc, vs, before, scene, drew.symm, values, job.symm ▸ sel⟩,
    ⟨q, now, count.trans hs.symm⟩, rfl, job, serialEq, hworker.symm ▸ origin, hv, hrv.trans hv.symm,
    hrw.trans hworker.symm,
    hsid, hs, hc, ht, hw, hdt, hdv.trans hv.symm, rfl, seen.symm, spent,
    by rw [out, payload], hsize.trans size, labels⟩

/-- A part with two of its three bodies selected. -/
private def form : Form.Answer :=
  { op := CadPrint.stepOp, src := "/w/a.lean", gen := some (4, 1), target? := some (`base).toString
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
  { docs := #[{ doc := { path := form.src }, cad := {}, uid := 4, editGen := 1
                buf := Buffer.ofString "part" }, { kind := .cad form.src, cad := p }] }

/-- A confirmed request for the two selected bodies. -/
private def ticket : Cad.Export :=
  { sid := 6, serial := 1, version := 2, worker := 7, gen := form.gen, text := "part"
    job := { decl := `base, name := "part", folder := "/w", format := .step
             only := #["core", "cap"], selected := #["core", "cap"],
             bodies := 3, joined := false } }

/-- The sample name has no spaces on either side. -/
private theorem part_trim : "part".trimAscii.toString = "part" := by
  have l : "part".toSlice.startsWith Char.isWhitespace = false := by
    rw [String.Slice.startsWith_bool_eq_head?, String.copy_toSlice]
    decide +kernel
  have r : "part".toSlice.endsWith Char.isWhitespace = false := by
    rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]
    decide +kernel
  change (("part".toSlice.dropWhile Char.isWhitespace).dropEndWhile Char.isWhitespace).copy = _
  rw [String.Slice.dropWhile_eq_self l, String.Slice.dropEndWhile_eq_self r, String.copy_toSlice]

/-- The fields actually supplied to the job constructor. -/
private def values := form.values?.getD #[]

set_option maxRecDepth 4000 in
/-- The form makes a real STEP job for the first and last bodies. -/
private theorem example_job :
    ∃ j, CadPrint.jobOf (window pane) true `base #["core", "arm", "cap"] #[] values = .ok j ∧
      j.only = #["core", "cap"] := by
  have ht : values.text "name" = "part" := by decide +kernel
  have hn : CadPrint.nameProblem? values = none := by
    simp only [CadPrint.nameProblem?, ht, part_trim, String.any, String.contains_bool_eq]
    decide +kernel
  have h : (CadPrint.jobOf (window pane) true `base #["core", "arm", "cap"] #[] values
      ).toOption.map Cad.PrintJob.only = some #["core", "cap"] := by
    simp only [CadPrint.jobOf, hn, ht, part_trim]
    decide +kernel
  cases hj : CadPrint.jobOf (window pane) true `base #["core", "arm", "cap"] #[] values with
  | error e => rw [hj] at h; contradiction
  | ok j =>
    rw [hj] at h
    exact ⟨j, rfl, Option.some.inj h⟩

set_option maxRecDepth 4000 in
example : ((window pane).startPrint form).toOption.map Prod.snd = some 1 := by
  let sc := pane.scene.getD default
  have hp : (window pane).printPane? form.src = some pane := by rfl
  have pick : pane.pick = some `base := rfl
  have target : (form.target? != some (`base).toString) = false := by
    change (some (`base).toString != some (`base).toString) = false
    simp
  have fresh : pane.outOfDate = false := by decide +kernel
  have scene : State.sceneNow? pane `base = some sc := by
    have h : pane.scene = some sc := rfl
    have e : (sc.decl == `base && sc.version == pane.version) = true := by decide +kernel
    simp [State.sceneNow?, fresh, h, Option.filter, e]
  have hv : form.values? = some values := rfl
  have boxes : CadPrint.boxed values = #["core", "arm", "cap"] := by decide +kernel
  have names : sc.scene.bodies.map (·.name) = #["core", "arm", "cap"] := by
    apply Array.ext'
    rw [Array.toList_map]
    change ((#["core", "arm", "cap"].map fun n =>
      { name := n, shown := n, state := .drawn : Cad.BodyPart }).toList.map _) = _
    rw [Array.toList_map]
    rfl
  have matched : CadPrint.sameNames (CadPrint.boxed values) (CadPrint.choosable
      #["core", "arm", "cap"]) = true := by
    rw [boxes]
    have choose : CadPrint.choosable #["core", "arm", "cap"] = #["core", "arm", "cap"] := rfl
    rw [choose, CadPrint.sameNames]
    exact BEq.rfl
  have step : (form.op == CadPrint.stepOp) = true := by decide +kernel
  have hidden : pane.hidden = #[] := rfl
  have idle : pane.printing = none := rfl
  obtain ⟨j, hj, _⟩ := example_job
  have current : (window pane).exportStale? form.src
      { serial := pane.writings + 1, gen := pane.srcGen, version := pane.version, sid := pane.sid
        text := pane.text, worker := sc.worker, run := sc.run, job := j
        sceneHash := sc.scene.sceneHash, divisions := sc.divisions
        names := #["core", "arm", "cap"] } = none := by
    have h : (window pane).exportStale? form.src ticket = none := by decide +kernel
    exact h
  simp only [State.startPrint, State.preparePrint, hp, hv, idle, Option.isSome_none, pick, target,
    fresh, scene, names, matched, step, hidden, hj, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, current]
  rfl

/-- Two distinct paths with different example bytes and two replacement guards. -/
private def files : PrintFiles := #[("/w/core.step", ⟨#[1]⟩), ("/w/cap.step", ⟨#[2]⟩)]

/-- Both destinations were absent when the dialog opened. -/
private def guards : Array Recorded := #[.absent, .absent]

/-- A reply with two files and the worker's ordered body labels. -/
private def reply (last : String) : Array (Ideil.Engine.Protocol.CadPrintFile × ByteArray) :=
  #[({ body := "core", sha256 := "" }, ⟨#[1]⟩), ({ body := last, sha256 := "" }, ⟨#[2]⟩)]

example : (keepPrint ticket 2 7 (files.map Prod.fst) (reply "cap")).toOption =
    some (ticket, files) := by
  decide +kernel

example : (keepPrint ticket 2 7 (files.map Prod.fst) (reply "arm")).toOption = none := by
  decide +kernel

example : (keepPrint ticket 2 7 #["/w/core.step"] (reply "cap")).toOption = none := by
  decide +kernel

example : (dispatchPrint? ((window { pane with writings := 2, lastExport := 1 }).savePrint
    form.src ticket guards).1 form.src 6).bind (fun (x, ask) => match ask with
      | .printSave v serial rs => some (x, v, serial, rs)
      | _ => none) = some (ticket, 2, 1, guards) := by
  decide +kernel

example : takePrint ticket 2 1 guards (some (guards, ticket, files)) = (some files, none) := by
  rfl

example : takePrint ticket 2 1 #[.absent, .file default] (some (guards, ticket, files)) =
    (none, some (guards, ticket, files)) := by
  rfl

example : printWrites ticket files guards 6 7 false false none ⟨2, "part", none⟩ =
    .ok (files.zip guards) := by
  rfl

example : (printWrites ticket files guards 6 8 false false none ⟨2, "part", none⟩).toOption =
    none := by
  rfl

/-- A whole picture, with the unselected middle body also named. -/
private def complete : Cad.Export :=
  { ticket with sceneHash := "shape", names := #["core", "arm", "cap"] }

example : complete.retry? 8 1 "shape" #["core", "arm", "cap"] true =
    some { complete with worker := 8, run := 1, retried := true } := by
  decide +kernel

example : complete.retry? 8 1 "shape" #["core", "cap", "arm"] true = none := by
  decide +kernel

example : complete.retry? 8 1 "shape" complete.names false = none := by
  decide +kernel

example : ticket.retry? 8 1 "" ticket.names true = none := by
  decide +kernel

example : (complete.retry? 8 1 "shape" complete.names true).bind
    (·.retry? 9 1 "shape" complete.names true) = none := by
  decide +kernel

end IdeilProofs.ExportCurrent
