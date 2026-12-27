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

/-- At the next free slot the shell selects the export and records the actual request number. -/
private def Sends (s : State) (src : System.FilePath) (x : Cad.Export) (a : Cad.Ask) : Prop :=
  ∃ p, s.printPane? src = some p ∧ p.next? = some a ∧
    dispatchPrint? s src x.sid = some (x, a) ∧
    ∀ n now, (p.asked n a now).asking = some n ∧
      (p.asked n a now).printing = some { of := x, ask := a, request? := some n }

/-- Changing the CAD payload does not change a tab's identity or text generation. -/
private def tag (d : EditorDoc) := (d.kind, d.doc.path, d.uid, d.editGen)

/-- Updating one tab cannot disturb any identity in that group. -/
private theorem tags (ds : Array EditorDoc) (i : Nat) (f : Cad.Pane → Cad.Pane) :
    (ds.modify i fun d => { d with cad := f d.cad }).map tag = ds.map tag := by
  apply Array.ext
  · simp
  · intro j _ _
    simp only [Array.getElem_map, Array.getElem_modify]
    split <;> rfl

/-- The first matching tab is still the first after updating its CAD pane. -/
private theorem found (ds : Array EditorDoc) (src : System.FilePath) (i : Nat)
    (f : Cad.Pane → Cad.Pane) (hi : ds.findIdx? (·.kind == .cad src) = some i) :
    ∃ d, ds.find? (·.kind == .cad src) = some d ∧
      (ds.modify i fun e => { e with cad := f e.cad }).find? (·.kind == .cad src) =
        some { d with cad := f d.cad } := by
  obtain ⟨lt, here, before⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
  let next := ds.modify i fun e => { e with cad := f e.cad }
  have size : next.size = ds.size := by simp [next]
  have idx : next.findIdx? (·.kind == .cad src) = some i := by
    apply Array.findIdx?_eq_some_iff_getElem.mpr
    refine ⟨by omega, ?_, ?_⟩
    · simpa [next, Array.getElem_modify] using here
    · intro j h
      simpa [next, Array.getElem_modify, Nat.ne_of_lt h, (Nat.ne_of_lt h).symm] using before j h
  refine ⟨ds[i], ?_, ?_⟩
  · rw [Array.find?_eq_bind_findIdx?_getElem?, hi]
    exact Array.getElem?_eq_some_getElem _ _ lt
  · change next.find? _ = _
    rw [Array.find?_eq_bind_findIdx?_getElem?, idx]
    simp [next, Array.getElem?_modify, lt]

/-- The edit acts on the first matching CAD pane in either group. -/
private theorem lookup (s : State) (src : System.FilePath) (f : Cad.Pane → Cad.Pane) :
    (s.modifyCad src f).printPane? src = (s.printPane? src).map f := by
  unfold State.modifyCad
  cases hi : s.docs.findIdx? (·.kind == .cad src) with
  | some i =>
    obtain ⟨d, old, new⟩ := found _ _ _ f hi
    simp [State.printPane?, State.allDocs, old, new]
  | none =>
    have empty : s.docs.find? (·.kind == .cad src) = none := by
      rw [Array.find?_eq_bind_findIdx?_getElem?, hi]
      rfl
    cases hg : s.other? with
    | none => simp [State.printPane?, State.allDocs, hg, empty]
    | some g =>
      cases hj : g.docs.findIdx? (·.kind == .cad src) with
      | none =>
        have no : g.docs.find? (·.kind == .cad src) = none := by
          rw [Array.find?_eq_bind_findIdx?_getElem?, hj]
          rfl
        simp [State.printPane?, State.allDocs, hg, hj, empty, no]
      | some j =>
        obtain ⟨d, old, new⟩ := found _ _ _ f hj
        simp [State.printPane?, State.allDocs, hg, hj, empty, old, new]

/-- A change of CAD task leaves the set of open text tabs alone. -/
private theorem all_tags (s : State) (src : System.FilePath) (f : Cad.Pane → Cad.Pane) :
    (s.modifyCad src f).allDocs.map tag = s.allDocs.map tag := by
  unfold State.modifyCad
  split
  · simp [State.allDocs, tags]
  · split
    · next g hg =>
      split
      · simp [State.allDocs, hg, tags]
      · rfl
    · rfl

/-- The part remains current when only the tasks or the scene's worker are updated. -/
private theorem move {s : State} {src : System.FilePath} {p : Cad.Pane} {x : Cad.Export}
    (h : Current s src x p) (f : Cad.Pane → Cad.Pane)
    (preserves : (f p).restricted = p.restricted ∧ (f p).dueAt = p.dueAt ∧
      (f p).srcGen = p.srcGen ∧ (f p).text = p.text ∧ (f p).version = p.version ∧
      (f p).sid = p.sid) :
    Current (s.modifyCad src f) src x (f p) := by
  obtain ⟨hp, hu, hd, hg, ht, hv, hs, tabs⟩ := h
  obtain ⟨u, d, g, t, v, sid⟩ := preserves
  refine ⟨by rw [lookup, hp]; rfl, u.trans hu, d.trans hd, g.trans hg, t.trans ht,
    v.trans hv, sid.trans hs, ?_⟩
  intro a ha hk hn
  have hm := Array.mem_map_of_mem (f := tag) ha
  rw [all_tags] at hm
  obtain ⟨b, hb, he⟩ := Array.mem_map.mp hm
  simp only [tag, Prod.mk.injEq] at he
  obtain ⟨k, path, id, gen⟩ := he
  rw [← id, ← gen]
  exact tabs b hb (by rw [k]; exact hk) (path.trans hn)

/-- No branch of the stale check fires under the independently stated currentness conditions. -/
private theorem fresh {s : State} {src : System.FilePath} {p : Cad.Pane} {x : Cad.Export}
    (h : Current s src x p) : s.exportStale? src x = none := by
  obtain ⟨hp, hu, hd, hg, ht, hv, hs, tabs⟩ := h
  have ha : (s.allDocs.filter (fun d => d.kind == .text && d.doc.path == src)).all
      (fun d => some (d.uid, d.editGen) == x.gen) = true := by
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro d h
    obtain ⟨hm, h⟩ := Array.mem_filter.mp h
    obtain ⟨k, n⟩ := Bool.and_eq_true_iff.mp h
    exact beq_iff_eq.mpr (tabs d hm k (beq_iff_eq.mp n))
  simp only [State.exportStale?, hp, hu, hd, hg, ht, hv, hs, ha]
  simp

/-- Any queued current export can run at the next free slot. Neither the current preview
nor the shared allocator's counter is constrained. -/
theorem runnable :
  let isCurrent (s : State) (src : System.FilePath) (x : Cad.Export) (p : Cad.Pane) : Prop :=
    s.printPane? src = some p ∧ p.restricted = none ∧ p.dueAt = none ∧
    p.srcGen = x.gen ∧ p.text = x.text ∧ p.version = x.version ∧ p.sid = x.sid ∧
    ∀ d ∈ s.allDocs, (d.kind == .text) = true → d.doc.path = src →
      some (d.uid, d.editGen) = x.gen
  let sends (s : State) (src : System.FilePath) (x : Cad.Export) (a : Cad.Ask) : Prop :=
    ∃ p, s.printPane? src = some p ∧ p.next? = some a ∧
      dispatchPrint? s src x.sid = some (x, a) ∧
      ∀ n now, (p.asked n a now).asking = some n ∧
        (p.asked n a now).printing = some { of := x, ask := a, request? := some n }
  ∀ (s : State) (src : System.FilePath) (p : Cad.Pane) (x : Cad.Export) (a : Cad.Ask),
    isCurrent s src x p → 0 < x.version → p.lastExport = x.serial →
    (a = .print x.version x.job ∨ ∃ gs, a = .printSave x.version x.serial gs) →
    p.printing = some { of := x, ask := a } → sends s src x a := by
  intro _ _ s src p x a h pos count isExport waiting
  have hs := fresh h
  obtain ⟨hp, hu, _, _, _, hv, sid, _⟩ := h
  have ha : Cad.Pane.sameExport a a = true := by
    rcases isExport with rfl | ⟨gs, rfl⟩ <;> simp [Cad.Pane.sameExport]
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · simp [Cad.Pane.next?, Cad.Pane.nextShown?, hu, hv, Nat.ne_of_gt pos, waiting, sid,
      Option.filter]
  · simp [dispatchPrint?, hp, waiting, count, hs]
  · intro n now
    exact ⟨rfl, by simp [Cad.Pane.asked, waiting, ha]⟩

/-- A restarted worker can resume a request exactly once, preserving every choice.
An unknown or changed scene, a changed body order or missing import evidence blocks it. -/
theorem resumes :
  ∀ (x : Cad.Export) (worker run : Nat) (hash : String) (names : Array String) (same : Bool),
    x.retry? worker run hash names same =
      if x.retried = false ∧ same = true ∧ hash ≠ "" ∧
          hash = x.sceneHash ∧ names = x.names then
        some { x with worker, run, retried := true }
      else none := by
  intro x worker run hash names same
  unfold Cad.Export.retry?
  split
  · next h =>
    rw [ite_eq_right]
    rintro ⟨a, b, c, d, e⟩
    subst hash names
    simp [a, b, c] at h
  · next h =>
    rw [ite_eq_left]
    simp at h
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
    exact ⟨a, b, c, d, e⟩

/-- Without any freshness or counter assumptions, a queued save at an idle pane
is either dispatched or removed from the queue. The statement says nothing of a message. -/
theorem resolves :
  ∀ (s : State) (src : System.FilePath) (p : Cad.Pane) (x : Cad.Export)
    (v serial : Nat) (gs : Array Recorded) (request? : Option Nat) (stop : Bool),
    s.printPane? src = some p → p.asking = none → p.restricted = none →
    0 < p.version → p.sid = x.sid →
    p.printing = some { of := x, ask := .printSave v serial gs, request?, stop } →
    p.next? = some (.printSave v serial gs) ∧
      (dispatchPrint? s src p.sid = some (x, .printSave v serial gs) ∨
        (dispatchPrint? s src p.sid = none ∧
          ∃ q, (declinePrint s src x).printPane? src = some q ∧ q.printing = none)) := by
  intro s src p x v serial gs _ _ hp _ hu pos sid wait
  constructor
  · simp [Cad.Pane.next?, Cad.Pane.nextShown?, hu, Nat.ne_of_gt pos, wait, sid, Option.filter]
  have clear : (declinePrint s src x).printPane? src = some { p with printing := none } := by
    let clear := fun q : Cad.Pane =>
      if q.printing.any (fun e => decide (e.of = x)) then { q with printing := none } else q
    have h : (s.modifyCad src clear).printPane? src = some { p with printing := none } := by
      rw [lookup, hp]
      simp [clear, wait]
    unfold declinePrint State.exportStopped
    dsimp only
    split <;> exact h
  simp only [dispatchPrint?, hp, wait]
  split
  · exact Or.inr ⟨rfl, _, clear, rfl⟩
  · exact Or.inl rfl

/-- Starting a write preserves every freshness check at dispatch. -/
private theorem write {s : State} {src : System.FilePath} {p : Cad.Pane} {x : Cad.Export}
    (now : Current s src x p) (pos : 0 < x.version) (count : p.lastExport = x.serial)
    (free : p.printing = none) (guards : Array Recorded) :
    Sends (s.savePrint src x guards).1 src x (.printSave x.version x.serial guards) := by
  have h := move now (fun q => { q with
    printing := some { of := x, ask := .printSave x.version x.serial guards } })
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hr := runnable _ _ _ _ _ h pos count (.inr ⟨guards, rfl⟩) rfl
  simp [State.savePrint, fresh now, now.1, free, count]
  exact hr

/-- Both confirmed actions schedule work. The view at Write may have a new preview or
be in the other editor group. The output uses the body order of the responding worker,
one guard per destination and exactly the bytes that it returned. -/
theorem arrives :
  let isCurrent (s : State) (src : System.FilePath) (x : Cad.Export) (p : Cad.Pane) : Prop :=
    s.printPane? src = some p ∧ p.restricted = none ∧ p.dueAt = none ∧
    p.srcGen = x.gen ∧ p.text = x.text ∧ p.version = x.version ∧ p.sid = x.sid ∧
    ∀ d ∈ s.allDocs, (d.kind == .text) = true → d.doc.path = src →
      some (d.uid, d.editGen) = x.gen
  let afterOK (original x : Cad.Export) : Prop :=
    x = original ∨ ∃ worker run hash names same, original.retry? worker run hash names same = some x
  let sends (s : State) (src : System.FilePath) (x : Cad.Export) (a : Cad.Ask) : Prop :=
    ∃ p, s.printPane? src = some p ∧ p.next? = some a ∧
      dispatchPrint? s src x.sid = some (x, a) ∧
      ∀ n now, (p.asked n a now).asking = some n ∧
        (p.asked n a now).printing = some { of := x, ask := a, request? := some n }
  ∀ (s t : State) (a : Form.Answer) (original x : Cad.Export) (p : Cad.Pane)
    (reply : Array (Ideil.Engine.Protocol.CadPrintFile × ByteArray))
    (shown : Array Cad.PrintFile) (doc : DocVersion),
    let paths := CadPrint.pathsOf x.job (reply.map (·.1.body))
    let guards := (shown.map (·.found)).map Recorded.ofFound
    let files := paths.zip (reply.map (·.2))
    s.preparePrint a = .ok original → afterOK original x → 0 < x.version →
    isCurrent t a.src x p → p.lastExport = x.serial → p.printing = none →
    paths.size = reply.size → shown.size = reply.size →
    (if x.job.joined || x.job.selected.isEmpty then reply.size = 1
     else reply.map (·.1.body) = x.job.selected) →
    doc.version = x.version → doc.text = x.text →
    (∃ u, s.startPrint a = .ok (u, x.serial) ∧
      sends u a.src original (.print original.version original.job)) ∧
    keepPrint x x.version x.worker paths reply = .ok (x, files) ∧
    ((CadPrint.madeDialog (x.job.format == .step) a.src x shown).buttons[0]?).map Prod.snd =
      some (.printSave a.src x (shown.map (·.found))) ∧
    sends (t.savePrint a.src x guards).1 a.src x (.printSave x.version x.serial guards) ∧
    takePrint x x.version x.serial guards (some (guards, x, files)) = (some files, none) ∧
    printWrites x files guards x.sid x.worker false false none doc = .ok (files.zip guards) := by
  intro _ _ _ s t a original x p reply shown doc paths guards files ok follow pos now count free
    len n labels hd ht
  have same : x.serial = original.serial ∧ x.version = original.version := by
    rcases follows follow with rfl | ⟨_, _, eq⟩
    · exact ⟨rfl, rfl⟩
    · rw [eq]
      exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
  · have started : ∃ u, s.startPrint a = .ok (u, x.serial) := by
      unfold State.startPrint
      rw [ok, same.1]
      exact ⟨_, rfl⟩
    obtain ⟨u, hu⟩ := started
    obtain ⟨z, q, _, _, hz, before, _⟩ := confirmed s a u x.serial hu
    rw [ok] at hz
    cases hz
    refine ⟨u, hu, ?_⟩
    unfold State.startPrint at hu
    rw [ok, same.1] at hu
    cases hu
    have h := move before (fun q => { q with
      writings := original.serial, lastExport := original.serial
      printing := some { of := original, ask := .print original.version original.job } })
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact runnable _ _ _ _ _ h (same.2 ▸ pos) rfl (.inl rfl) rfl
  · split at labels
    · next h => simp [keepPrint, len, h, labels, files]
    · next h => simp [keepPrint, len, h, labels, files]
  · exact write now pos count free guards
  · simp [takePrint]
  · have hl : files.size = guards.size := by simp [files, guards, len, n]
    simp [printWrites, hl, hd, ht]

/-- Moving the work of a pane leaves the current dialog in place. -/
private theorem overlay (s : State) (src : System.FilePath) (f : Cad.Pane → Cad.Pane) :
    (s.modifyCad src f).overlay = s.overlay := by
  unfold State.modifyCad
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

/-- The task slot corresponding to the answer is released first. -/
private def slot (s : State) (src : System.FilePath) (sid n : Nat) :=
  s.modifyCad src fun p =>
    if sid != p.sid || p.asking != some n then p else { p with asking := none }

/-- The pane with both the task and the export request released. -/
private def done (s : State) (src : System.FilePath) (sid n : Nat) :=
  (slot s src sid n).modifyCad src ({ · with printing := none })

/-- Neither release changes the text identity. -/
private theorem release {s : State} {src : System.FilePath} {p : Cad.Pane} {x : Cad.Export}
    {n : Nat} (cur : Current s src x p) (busy : p.asking = some n) :
    (slot s src x.sid n).exportStale? src x = none ∧
    Current (done s src x.sid n) src x { p with asking := none, printing := none } := by
  let free := fun q : Cad.Pane =>
    if x.sid != q.sid || q.asking != some n then q else { q with asking := none }
  have rel : free p = { p with asking := none } := by
    obtain ⟨_, _, _, _, _, _, hs, _⟩ := cur
    simp [free, hs, busy]
  have h := move cur free (by rw [rel]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  rw [rel] at h
  exact ⟨fresh h, move h ({ · with printing := none }) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Closing the form clears its trial while preserving the export identity and task slots. -/
private theorem closing {s : State} {src : System.FilePath} {p : Cad.Pane} {x : Cad.Export}
    (cur : Current s src x p) (empty : s.overlay = none) :
    let t := if s.form?.any (fun f => f.src == src && f.writing?.any (·.1 == x.serial))
      then s.closeForm else s
    t.overlay = none ∧ ∃ q, Current t src x q ∧ q.asking = p.asking ∧
      q.printing = p.printing ∧ q.lastExport = p.lastExport := by
  dsimp only
  split
  · next h =>
    unfold State.closeForm
    cases hf : s.form? with
    | none => exact ⟨empty, p, cur, rfl, rfl, rfl⟩
    | some f =>
      rw [hf, Option.any_some] at h
      dsimp only
      rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1]
      have h₀ : Current { s with form? := none } src x p := cur
      have h₁ := move h₀ (fun p => { p with sel := p.sel.cleared })
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have h₂ := move h₁ ({ · with wantPicks := false }) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨by rw [overlay, State.cadUnselect, overlay]; exact empty, _, h₂, rfl, rfl, rfl⟩
  · exact ⟨empty, p, cur, rfl, rfl, rfl⟩

/-- Displaying a question keeps the pane that can act on it. -/
private theorem question {s : State} {src : System.FilePath} {p : Cad.Pane} {x : Cad.Export}
    (cur : Current s src x p) (d : Dialog) (line : String) :
    let t := (s.withMessage line).openDialog d
    t.dialog? = some d ∧ Current t src x p := by
  unfold State.openDialog
  dsimp only
  split
  · exact ⟨rfl, cur⟩
  · split <;> exact ⟨rfl, cur⟩

/-- The actual answer of an issued, current print opens the write question when no other
dialog is in front. A matching successful save releases the busy state. -/
theorem delivered :
  let isCurrent (s : State) (src : System.FilePath) (x : Cad.Export) (p : Cad.Pane) : Prop :=
    s.printPane? src = some p ∧ p.restricted = none ∧ p.dueAt = none ∧
    p.srcGen = x.gen ∧ p.text = x.text ∧ p.version = x.version ∧ p.sid = x.sid ∧
    ∀ d ∈ s.allDocs, (d.kind == .text) = true → d.doc.path = src →
      some (d.uid, d.editGen) = x.gen
  ∀ (s : State) (src : System.FilePath) (x : Cad.Export) (p : Cad.Pane) (n : Nat)
    (shown : Array Cad.PrintFile) (guards : Array Recorded) (saved : Array System.FilePath),
    isCurrent s src x p → p.asking = some n → s.overlay = none → p.lastExport = x.serial →
    (p.printing = some { of := x, ask := .print x.version x.job, request? := some n } →
      let t := (s.cadPrintedMsg src x.sid n x.serial (.made shown)).1
      t.dialog? = some (CadPrint.madeDialog (x.job.format == .step) src x shown) ∧
      ∃ q, isCurrent t src x q ∧ q.asking = none ∧ q.printing = none ∧ q.lastExport = x.serial) ∧
    (p.printing = some { of := x, ask := .printSave x.version x.serial guards,
                         request? := some n } →
      ∃ q, (s.cadPrintedMsg src x.sid n x.serial (.saved saved)).1.printPane? src = some q ∧
        q.asking = none ∧ q.printing = none) := by
  intro _ s src x p n shown guards saved cur busy empty count
  obtain ⟨freshSlot, after⟩ := release cur busy
  unfold slot at freshSlot
  have ready : (done s src x.sid n).overlay = none := by
    rw [done, overlay, slot, overlay, empty]
  constructor
  · intro wait
    let t := done s src x.sid n
    let u := if t.form?.any (fun f => f.src == src && f.writing?.any (·.1 == x.serial))
      then t.closeForm else t
    have view : u.overlay = none ∧ ∃ q, Current u src x q ∧ q.asking = none ∧
        q.printing = none ∧ q.lastExport = p.lastExport := closing after ready
    obtain ⟨front, q, now, free, noPrint, last⟩ := view
    let line := s!"{CadPrint.formTitle (x.job.format == .step)}: nothing is written yet"
    let d := CadPrint.madeDialog (x.job.format == .step) src x shown
    have eq : (s.cadPrintedMsg src x.sid n x.serial (.made shown)).1 =
        (u.withMessage line).openDialog d := by
      unfold done slot at ready
      simp only [State.cadPrintedMsg, cur.1, Option.bind_some, wait, Option.any_some,
        Option.isSome_some, bne_self_eq_false, Bool.or_self, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, Option.isNone_some, freshSlot, Id.run_pure, ready, Option.isSome_none]
      change (if (u.withMessage line).overlay.isSome then u.withMessage line
        else (u.withMessage line).openDialog d) = _
      rw [show (u.withMessage line).overlay = none from front]
      rfl
    dsimp only
    rw [eq]
    obtain ⟨dialog, here⟩ := question now d line
    exact ⟨dialog, q, here, free, noPrint, last.trans count⟩
  · intro wait
    simp only [State.cadPrintedMsg, cur.1, Option.bind_some, wait, Option.any_some,
      Option.isSome_some, bne_self_eq_false, Bool.or_self, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, Option.isNone_some, freshSlot, Id.run_pure]
    exact ⟨_, after.1, rfl, rfl⟩

/-- The matching redraw response really does schedule the new worker, preserving the
serial, names, selection and destination of the original OK. -/
theorem redrawn :
  let isCurrent (s : State) (src : System.FilePath) (x : Cad.Export) (p : Cad.Pane) : Prop :=
    s.printPane? src = some p ∧ p.restricted = none ∧ p.dueAt = none ∧
    p.srcGen = x.gen ∧ p.text = x.text ∧ p.version = x.version ∧ p.sid = x.sid ∧
    ∀ d ∈ s.allDocs, (d.kind == .text) = true → d.doc.path = src →
      some (d.uid, d.editGen) = x.gen
  let sends (s : State) (src : System.FilePath) (x : Cad.Export) (a : Cad.Ask) : Prop :=
    ∃ p, s.printPane? src = some p ∧ p.next? = some a ∧
      dispatchPrint? s src x.sid = some (x, a) ∧
      ∀ n now, (p.asked n a now).asking = some n ∧
        (p.asked n a now).printing = some { of := x, ask := a, request? := some n }
  ∀ (s : State) (src : System.FilePath) (x : Cad.Export) (p : Cad.Pane) (n worker run : Nat),
    isCurrent s src x p → 0 < x.version → p.lastExport = x.serial → p.asking = some n →
    p.printing = some { of := x, ask := .print x.version x.job, request? := some n } →
    x.retried = false → x.sceneHash.isEmpty = false →
    let t := (s.cadPrintedMsg src x.sid n x.serial
      (.redrawn worker run x.sceneHash x.names true)).1
    (∃ q, t.printPane? src = some q ∧ q.asking = none) ∧
    sends t src { x with worker, run, retried := true } (.print x.version x.job) := by
  intro _ _ s src x p n worker run cur pos count busy wait prior full
  obtain ⟨freshSlot, after⟩ := release cur busy
  unfold slot at freshSlot
  let y := { x with worker, run, retried := true }
  have retry : x.retry? worker run x.sceneHash x.names true = some y := by
    simp only [Cad.Export.retry?, prior, full, bne_self_eq_false, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, y]
  let resume := fun q : Cad.Pane =>
    let scene := q.scene.map fun sc =>
      if sc.version == y.version && sc.decl == y.job.decl &&
          sc.scene.sceneHash == x.sceneHash then { sc with worker, run } else sc
    { q with scene, printing := some { of := y, ask := .print y.version y.job } }
  have eq : (s.cadPrintedMsg src x.sid n x.serial
      (.redrawn worker run x.sceneHash x.names true)).1 =
      (done s src x.sid n).modifyCad src resume := by
    simp only [State.cadPrintedMsg, cur.1, Option.bind_some, wait, Option.any_some,
      Option.isSome_some, bne_self_eq_false, Bool.or_self, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, Option.isNone_some, freshSlot, Id.run_pure, retry, Bool.not_false]
    rfl
  dsimp only
  rw [eq]
  have resumed := move after resume ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨⟨_, resumed.1, rfl⟩, runnable _ _ _ y _ resumed pos count (.inl rfl) rfl⟩

/-- The first button of the offered dialog actually takes a current, answered export
through the dialog reducer to a runnable checked write. -/
theorem click :
  let isCurrent (s : State) (src : System.FilePath) (x : Cad.Export) (p : Cad.Pane) : Prop :=
    s.printPane? src = some p ∧ p.restricted = none ∧ p.dueAt = none ∧
    p.srcGen = x.gen ∧ p.text = x.text ∧ p.version = x.version ∧ p.sid = x.sid ∧
    ∀ d ∈ s.allDocs, (d.kind == .text) = true → d.doc.path = src →
      some (d.uid, d.editGen) = x.gen
  let sends (s : State) (src : System.FilePath) (x : Cad.Export) (a : Cad.Ask) : Prop :=
    ∃ p, s.printPane? src = some p ∧ p.next? = some a ∧
      dispatchPrint? s src x.sid = some (x, a) ∧
      ∀ n now, (p.asked n a now).asking = some n ∧
        (p.asked n a now).printing = some { of := x, ask := a, request? := some n }
  ∀ (s : State) (src : System.FilePath) (p : Cad.Pane) (x : Cad.Export) (n : Nat)
    (shown : Array Cad.PrintFile) (run : Command → State → State × Array Cmd),
    isCurrent s src x p → p.asking = some n → s.overlay = none → p.lastExport = x.serial →
    0 < x.version →
    p.printing = some { of := x, ask := .print x.version x.job, request? := some n } →
    let t := (s.cadPrintedMsg src x.sid n x.serial (.made shown)).1
    let d := CadPrint.madeDialog (x.job.format == .step) src x shown
    let guards := (shown.map (·.found)).map Recorded.ofFound
    t.dialog? = some d ∧ ∃ a, (d.buttons[0]?).map Prod.snd = some a ∧
      sends (State.dialogRun run t a).1 src x (.printSave x.version x.serial guards) := by
  intro _ _ s src p x n shown run cur busy front count pos wait t d guards
  obtain ⟨dialog, q, now, _, free, last⟩ :=
    (delivered s src x p n shown #[] #[] cur busy front count).1 wait
  refine ⟨dialog, .printSave src x (shown.map (·.found)), rfl, ?_⟩
  have h : Current t.dialogClose src x q := now
  exact write h pos last free guards

/-- A feature-state failure received while OK or Write waits. Keep the refusal
exactly if the task would still be next without the export. In either case
the current ticket is next at a free slot and passes the dispatch guard. -/
theorem state_refusal :
  let current (s : State) (src : System.FilePath) (x : Cad.Export) (p : Cad.Pane) : Prop :=
    s.printPane? src = some p ∧ p.restricted = none ∧ p.dueAt = none ∧
    p.srcGen = x.gen ∧ p.text = x.text ∧ p.version = x.version ∧ p.sid = x.sid ∧
    ∀ d ∈ s.allDocs, (d.kind == .text) = true → d.doc.path = src →
      some (d.uid, d.editGen) = x.gen
  ∀ (s : State) src p x a n v decl why,
    current s src x p → 0 < x.version → p.lastExport = x.serial →
    (a = Cad.Ask.print x.version x.job ∨ ∃ gs, a = .printSave x.version x.serial gs) →
    p.printing = some { of := x, ask := a } → p.asking = some n →
    let task := Cad.Ask.state v decl
    let wanted := ({ p with asking := none, printing := none } : Cad.Pane).next? == some task
    let t := (s.cadFailedMsg src x.sid n task why false).1
    ∃ q, t.printPane? src = some q ∧ q.asking = none ∧ q.printing = p.printing ∧
      q.failed = (if wanted then p.failed.push (task, why) else p.failed) ∧
      q.next? = some a ∧ dispatchPrint? t src x.sid = some (x, a) ∧
      ∀ k now, (q.asked k a now).asking = some k ∧
        (q.asked k a now).printing = some { of := x, ask := a, request? := some k } := by
  intro _ s src p x a n v decl why cur pos count kind queued busy task wanted t
  have here : Current s src x p := cur
  obtain ⟨_, trust, _, _, _, ver, sid, _⟩ := cur
  let b := { p with asking := none }
  have first : b.next? = some a := by
    simp [b, Cad.Pane.next?, Cad.Pane.nextShown?, trust, ver, Nat.ne_of_gt pos,
      queued, sid, Option.filter]
  have ne : (some a != some task) = true := by
    rcases kind with rfl | ⟨gs, rfl⟩ <;> rfl
  have matching : (x.sid != p.sid || p.asking != some n) = false := by simp [sid, busy]
  have waiting : (b.printing.isSome &&
      ({ b with printing := none } : Cad.Pane).next? == some task) = wanted := by
    have active : b.printing.isSome = true := by simp [b, queued]
    rw [active, Bool.true_and]
  have answer (g : Cad.Pane → Cad.Pane) (q : Cad.Pane) (step : g b = q) :
      ∃ f : Cad.Pane → Cad.Pane, (s.cadAnswer src x.sid n g).1 = s.modifyCad src f ∧
        f p = q := by
    let f := fun r : Cad.Pane =>
      if x.sid != r.sid || r.asking != some n then r else g { r with asking := none }
    refine ⟨f, rfl, ?_⟩
    simp only [f, matching, Bool.false_eq_true, ↓reduceIte]
    exact step
  obtain ⟨f, changed, effect⟩ : ∃ f : Cad.Pane → Cad.Pane, t = s.modifyCad src f ∧
      f p = if wanted then
        { b with
          failed := b.failed.push (task, why), pictureAfter := 0
          parts := { b.parts with stamp := b.parts.stamp + 1 } }
      else b := by
    unfold t State.cadFailedMsg
    apply answer
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [waiting, first, ne]
    cases wanted <;> rfl
  have live : Current t src x (f p) := by
    rw [changed]
    apply move here
    rw [effect]
    cases wanted <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have kept : (f p).asking = none ∧ (f p).printing = p.printing ∧
      (f p).failed = (if wanted then p.failed.push (task, why) else p.failed) ∧
      (f p).lastExport = p.lastExport := by
    rw [effect]
    cases wanted <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨free, same, failed, last⟩ := kept
  obtain ⟨q, after, sel, sent, stamp⟩ :=
    runnable t src (f p) x a live pos (last.trans count) kind (same.trans queued)
  have eq : q = f p := Option.some.inj (after.symm.trans live.1)
  subst q
  exact ⟨_, after, free, same, failed, sel, sent, stamp⟩

end IdeilProofs.ExportProgress
