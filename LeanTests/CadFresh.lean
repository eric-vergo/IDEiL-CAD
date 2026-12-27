/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.App.Cad
import LeanTests.CadTree
import LeanTests.Support.CadModel

/-!
# Selected rows, boundaries and stale answers

The stub suite runs the gestures in the window of `LeanTests.CadTree` and compares the marks
of bodies and solids.
-/

namespace LeanTests.CadFresh

open Lean Ideil Ideil.UI
open LeanTests.LoftMode (T src pane rest command within send answerTo)
open LeanTests.CadTree (clickRow)

/-- Invalidation discards the selection and all names, regardless of the layer under the pointer. -/
theorem unpicked (p : Cad.Pane) :
    p.unpicked.sel = {} ∧ p.unpicked.links = none ∧ p.unpicked.picks = none ∧
    p.unpicked.loft = none ∧ p.unpicked.seek? = none := by
  simp only [Cad.Pane.unpicked]
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- While the picture is stale, a pick has neither a scene to query nor links or names to use. -/
theorem staleView (p : Cad.Pane) (h : p.outOfDate = true) :
    p.facts? = none ∧ p.shownLinks? = none ∧ p.shownPicks? = none := by
  unfold Cad.Pane.facts? Cad.Pane.shownLinks? Cad.Pane.shownPicks?
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

/-- A closed or changing source can propose only a queued request for this session or a
pending move, with its point, name, serial and coordinates. The shell checks a queue again. -/
theorem blockedRequest (p : Cad.Pane) (h : (p.srcGone || p.dueAt.isSome) = true)
    (a : Cad.Ask) (sent : p.next? = some a) :
    (∃ x, p.printing = some x ∧ x.of.sid = p.sid ∧ a = x.ask) ∨
    (∃ point d, p.sketch.drag? = some point ∧ p.sketch.data? = some d ∧
      p.moves.waits = true ∧ d.version = p.version ∧
      a = .drag p.version d.decl p.moves.before p.moves.given point
        p.sketch.dragAt.1.toBits p.sketch.dragAt.2.toBits) := by
  cases stop : p.restricted.isSome || p.version == 0 with
  | true =>
    have empty : p.next? = none := by
      simp only [Cad.Pane.next?, Cad.Pane.nextShown?, stop, h, Bool.true_or, ↓reduceIte]
      rfl
    rw [empty] at sent
    contradiction
  | false =>
    cases ticket : p.printing.filter (·.of.sid == p.sid) with
    | some x =>
      have first : p.next? = some x.ask := by
        simp only [Cad.Pane.next?, Cad.Pane.nextShown?, stop, Bool.false_eq_true, ↓reduceIte,
          ticket]
        rfl
      obtain ⟨he, hs⟩ := Option.filter_eq_some_iff.mp ticket
      exact .inl ⟨x, he, eq_of_beq hs, Option.some.inj (sent.symm.trans first)⟩
    | none =>
      right
      let move (point : Nat) (d : Cad.SketchData) :=
        Cad.Ask.drag p.version d.decl p.moves.before p.moves.given point
          p.sketch.dragAt.1.toBits p.sketch.dragAt.2.toBits
      have onlyMove : p.next? =
          (match p.sketch.drag?, p.sketch.data? with
          | some point, some d =>
            if p.moves.waits && d.version == p.version then
              if (p.failure? (move point d)).isNone then some (move point d) else none
            else none
          | _, _ => none) := by
        cases point : p.sketch.drag? with
        | none =>
          cases writing : p.writing? <;>
            simp only [Cad.Pane.next?, Cad.Pane.nextShown?, stop, ticket, writing, h, point,
              Bool.not_true, Bool.false_and, Bool.true_or, Bool.false_eq_true, ↓reduceIte] <;> rfl
        | some i =>
          cases data : p.sketch.data? with
          | none =>
            cases writing : p.writing? <;>
              simp only [Cad.Pane.next?, Cad.Pane.nextShown?, stop, ticket, writing, h, point, data,
                Bool.not_true, Bool.false_and, Bool.true_or, Bool.false_eq_true, ↓reduceIte] <;> rfl
          | some d =>
            cases ready : p.moves.waits && d.version == p.version <;>
              cases clear : (p.failure? (move i d)).isNone <;>
              unfold move at clear <;> cases writing : p.writing? <;>
              simp only [Cad.Pane.next?, Cad.Pane.nextShown?, stop, ticket, writing, h, point,
                data, move, ready, clear, Bool.not_true, Bool.false_and, Bool.true_or,
                Bool.false_eq_true, ↓reduceIte] <;> rfl
      rw [onlyMove] at sent
      split at sent
      · next point d drag data =>
          split at sent
          · next ready =>
              split at sent
              · obtain ⟨wait, same⟩ := Bool.and_eq_true_iff.mp ready
                exact ⟨point, d, drag, data, wait, eq_of_beq same, Option.some.inj sent.symm⟩
              · contradiction
          · contradiction
      · contradiction

/-- An edited or closed source with no export or pending move has no request. -/
theorem noDispatch (p : Cad.Pane) (h : (p.srcGone || p.dueAt.isSome) = true)
    (noExport : p.printing = none) (noMove : p.sketch.drag? = none ∨ p.moves.waits = false) :
    p.next? = none := by
  cases sent : p.next? with
  | none => rfl
  | some a =>
    rcases blockedRequest p h a sent with ⟨_, ticket, _⟩ | ⟨_, _, point, _, waits, _⟩
    · rw [noExport] at ticket
      contradiction
    · rcases noMove with gone | done_
      · rw [gone] at point
        contradiction
      · rw [done_] at waits
        contradiction

/-- Neither dispatch nor a late answer can make a blocked view's row details current. -/
theorem blockedView (p : Cad.Pane) (h : (p.srcGone || p.dueAt.isSome) = true) :
    p.facts? = none ∧ p.shownLinks? = none ∧ p.shownPicks? = none ∧
      ∀ d, p.featureState d = .notChecked ∨ p.featureState d = .outOfDate := by
  have stale : p.outOfDate = true := by
    cases gone : p.srcGone with
    | true => simp [Cad.Pane.outOfDate, gone]
    | false =>
      simp [gone] at h
      simp [Cad.Pane.outOfDate, gone, h]
  obtain ⟨facts, links, picks⟩ := staleView p stale
  refine ⟨facts, links, picks, fun d => ?_⟩
  unfold Cad.Pane.featureState
  split <;> simp [h]

/-- Giving the worker its task slot does not change any displayed data. -/
theorem askedView (p : Cad.Pane) (n : Nat) (a : Cad.Ask) (now : Nat) :
    let q := p.asked n a now
    q.shownPicture? = p.shownPicture? ∧ q.shownScene? = p.shownScene? ∧
      q.sel = p.sel ∧ q.parts = p.parts ∧ q.sketch = p.sketch := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- An export in the view requests only its own files or a save of those files. -/
def QueueShape (p : Cad.Pane) : Prop :=
  ∀ e, p.printing = some e →
    e.ask = .print e.of.version e.of.job ∨
    ∃ gs, e.ask = .printSave e.of.version e.of.serial gs

/-- A dispatch while the source is closed or being edited. In the export case the shell
permits a launch only after its final check. The conclusion includes every premise of the
progress theorem for a queued export, including agreement of every open source tab. -/
theorem blockedDispatch (s : State) (src : System.FilePath) (p : Cad.Pane) (a : Cad.Ask)
    (pane : s.printPane? src = some p) (queue : QueueShape p)
    (h : (p.srcGone || p.dueAt.isSome) = true)
    (allowed : (a matches .print .. | .printSave ..) = true →
      (App.Cad.dispatchPrint? s src p.sid).isSome = true) (sent : p.next? = some a) :
    (∃ point d, p.sketch.drag? = some point ∧ p.sketch.data? = some d ∧
      p.moves.waits = true ∧ d.version = p.version ∧
      a = .drag p.version d.decl p.moves.before p.moves.given point
        p.sketch.dragAt.1.toBits p.sketch.dragAt.2.toBits) ∨
    ∃ x : Cad.Export, (a = .print x.version x.job ∨ ∃ gs, a = .printSave x.version x.serial gs) ∧
      p.printing = some { of := x, ask := a } ∧ p.lastExport = x.serial ∧
      p.restricted = none ∧ p.dueAt = none ∧ p.srcGen = x.gen ∧ p.text = x.text ∧
      p.version = x.version ∧ p.sid = x.sid ∧ 0 < x.version ∧
      (∀ d ∈ s.allDocs, (d.kind == .text) = true → d.doc.path = src →
        some (d.uid, d.editGen) = x.gen) ∧
      App.Cad.dispatchPrint? s src x.sid = some (x, a) ∧
      ∀ n now, (p.asked n a now).asking = some n ∧
        (p.asked n a now).printing = some { of := x, ask := a, request? := some n } := by
  rcases blockedRequest p h a sent with ⟨e, he, hs, rfl⟩ | move
  · right
    have shape := queue e he
    have ok := allowed (by
      rcases shape with ep | ⟨gs, es⟩
      · rw [ep]
      · rw [es])
    have nonzero : p.version ≠ 0 := by
      intro zero
      have empty : p.next? = none := by
        simp only [Cad.Pane.next?, Cad.Pane.nextShown?, zero, beq_self_eq_true,
          Bool.or_true, ↓reduceIte]
        rfl
      rw [empty] at sent
      contradiction
    simp only [App.Cad.dispatchPrint?, pane, he] at ok
    split at ok
    · contradiction
    next checked =>
      simp at checked
      obtain ⟨⟨⟨⟨stop, request⟩, _⟩, count⟩, fresh⟩ := checked
      have ticket : p.printing = some { of := e.of, ask := e.ask } := by
        rw [he]
        cases e
        dsimp only at stop request ⊢
        rw [request, stop]
      have issued : App.Cad.dispatchPrint? s src e.of.sid = some (e.of, e.ask) := by
        simp [App.Cad.dispatchPrint?, pane, he, stop, request, count, fresh]
      unfold State.exportStale? at fresh
      rw [pane] at fresh
      simp only at fresh
      split at fresh
      · contradiction
      next trust =>
        split at fresh
        · contradiction
        next tabs =>
          split at fresh
          · contradiction
          next ver =>
            simp at trust tabs ver
            obtain ⟨⟨⟨gen, due⟩, text⟩, all⟩ := tabs
            refine ⟨e.of, shape, ticket, count.symm, trust, due, gen, text, ver, hs.symm,
              ver ▸ Nat.pos_of_ne_zero nonzero, ?_, issued, ?_⟩
            · intro d hd kind path
              obtain ⟨i, hi, elem⟩ := Array.mem_iff_getElem.mp hd
              have here := all i hi
              rw [elem] at here
              simpa [kind, path] using here
            · intro n now
              have same : Cad.Pane.sameExport e.ask e.ask = true := by
                rcases shape with ep | ⟨gs, es⟩
                · simp [ep, Cad.Pane.sameExport]
                · simp [es, Cad.Pane.sameExport]
              exact ⟨rfl, by simp [Cad.Pane.asked, ticket, same]⟩
  · exact .inl move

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

/-- The pane with no queue and a queued request with any bookkeeping for a ticket's own
build or save satisfy the queue invariant. -/
theorem queueShape (p : Cad.Pane) (x : Cad.Export) (n : Option Nat) (stop : Bool)
    (gs : Array Ideil.Core.Recorded) :
    QueueShape { p with printing := none } ∧
    QueueShape { p with printing := some {
      of := x, ask := .print x.version x.job, request? := n, stop } } ∧
    QueueShape { p with printing := some {
      of := x, ask := .printSave x.version x.serial gs, request? := n, stop } } := by
  simp [QueueShape]

/-- Assigning a slot and telling a write to stop do not change its job. -/
theorem queueFollows (p : Cad.Pane) (queued : QueueShape p) (n now : Nat) (a : Cad.Ask) :
    QueueShape (p.asked n a now) ∧
    ∀ e, p.printing = some e → QueueShape { p with printing := some { e with stop := true } } := by
  constructor
  · intro y atSlot
    simp only [Cad.Pane.asked] at atSlot
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp atSlot
    split <;> exact queued e he
  · intro e he y hy
    cases Option.some.inj hy
    exact queued e he

/-- Starting an export puts only the confirmed job on the queue. -/
theorem queueStarted (s t : State) (a : Form.Answer) (n : Nat)
    (started : s.startPrint a = .ok (t, n)) :
    ∀ q, t.printPane? a.src = some q → QueueShape q := by
  unfold State.startPrint at started
  cases ok : s.preparePrint a with
  | error why =>
    rw [ok] at started
    cases started
  | ok x =>
    rw [ok] at started
    cases started
    intro q hq
    rw [lookup] at hq
    obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp hq
    simp [QueueShape]

/-- Approving a save queues that ticket or leaves its previous request alone. -/
theorem queueSaved (s : State) (src : System.FilePath) (x : Cad.Export)
    (gs : Array Ideil.Core.Recorded) (queued : ∀ p, s.printPane? src = some p → QueueShape p) :
    ∀ q, (s.savePrint src x gs).1.printPane? src = some q → QueueShape q := by
  have dialog (why : String) :
      ((s.withMessage why).openDialog (CadPrint.refusedDialog why #[])).printPane? src =
        s.printPane? src := by
    unfold State.openDialog
    dsimp only
    split
    · rfl
    · split <;> rfl
  intro q hq
  unfold State.savePrint at hq
  dsimp only at hq
  split at hq
  · rw [dialog] at hq
    exact queued q hq
  · split at hq
    · rw [dialog] at hq
      exact queued q hq
    · change (s.modifyCad src ({ · with
        printing := some { of := x, ask := .printSave x.version x.serial gs } })).printPane?
          src = some q at hq
      rw [lookup] at hq
      obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp hq
      exact (queueShape p x none false gs).2.2

/-- A drag answer may change its own sketch coordinates, never the underlying picture,
selection or recorded solid measurements. -/
theorem draggedView (s : State) (src : System.FilePath) (sid n v : Nat) (d : Lean.Name)
    (k : Nat) (xs : Array UInt64) (note : String) (p : Cad.Pane)
    (pane : s.printPane? src = some p) :
    ∃ q, (s.cadDraggedMsg src sid n v d k xs note).1.printPane? src = some q ∧
      q.shownPicture? = p.shownPicture? ∧ q.shownScene? = p.shownScene? ∧
      q.sel = p.sel ∧ q.parts = p.parts ∧ q.srcGone = p.srcGone ∧ q.dueAt = p.dueAt := by
  simp only [State.cadDraggedMsg, State.cadAnswer, lookup, pane, Option.map_some]
  refine ⟨_, rfl, ?_⟩
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split
    · split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Refusing a drag leaves those solid values alone too. Losing trust is a separate event. -/
theorem refusedView (s : State) (src : System.FilePath) (sid n v : Nat) (d : Lean.Name)
    (start k i : Nat) (u w : UInt64) (why : String) (p : Cad.Pane)
    (pane : s.printPane? src = some p) :
    let a := Cad.Ask.drag v d start k i u w
    ∃ q, (s.cadFailedMsg src sid n a why false).1.printPane? src = some q ∧
      q.shownPicture? = p.shownPicture? ∧ q.shownScene? = p.shownScene? ∧
      q.sel = p.sel ∧ q.parts = p.parts ∧ q.srcGone = p.srcGone ∧ q.dueAt = p.dueAt := by
  simp only [State.cadFailedMsg, State.cadAnswer, lookup, pane, Option.map_some,
    Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  refine ⟨_, rfl, ?_⟩
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What a redraw can change in the stored scene is the worker and run that can answer
questions about it. All geometry, identifiers, view settings and picture bytes are retained. -/
def SameSolid (p q : Cad.Pane) : Prop :=
  let image (x : Cad.Pane) := x.scene.map fun sc => { sc with worker := 0, run := 0 }
  image q = image p ∧ q.picture = p.picture ∧ q.camera = p.camera ∧ q.gpu = p.gpu ∧
    q.pick = p.pick ∧ q.solids = p.solids ∧ q.parts = p.parts ∧ q.sel = p.sel ∧
    q.srcGone = p.srcGone ∧ q.dueAt = p.dueAt

private theorem sameRefl (p : Cad.Pane) : SameSolid p p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sameTrans {p q r : Cad.Pane} (a : SameSolid p q) (b : SameSolid q r) :
    SameSolid p r := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₀⟩ := a
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₀⟩ := b
  exact ⟨b₁.trans a₁, b₂.trans a₂, b₃.trans a₃, b₄.trans a₄, b₅.trans a₅, b₆.trans a₆,
    b₇.trans a₇, b₈.trans a₈, b₉.trans a₉, b₀.trans a₀⟩

private def Kept (p : Cad.Pane) (src : System.FilePath) (s : State) : Prop :=
  ∃ q, s.printPane? src = some q ∧ SameSolid p q ∧ QueueShape q

private theorem stoppedKept {s : State} {p : Cad.Pane} {src : System.FilePath}
    (h : Kept p src s) (x : Cad.Export) (why : String) :
    Kept p src (s.exportStopped src x why) := by
  let f (q : Cad.Pane) :=
    if q.printing.any (fun e => decide (e.of = x)) then { q with printing := none } else q
  have cleared : Kept p src (s.modifyCad src f) := by
    obtain ⟨q, hq, image, shape⟩ := h
    unfold Kept
    rw [lookup, hq]
    refine ⟨f q, rfl, ?_⟩
    unfold f
    split
    · exact ⟨image, by simp [QueueShape]⟩
    · exact ⟨image, shape⟩
  unfold State.exportStopped
  dsimp only
  split <;> exact cleared

private theorem againKept {s : State} {p : Cad.Pane} {src : System.FilePath}
    (clear : p.sel = {}) (h : Kept p src s) :
    Kept p src (s.modifyCad src (·.again)) := by
  obtain ⟨q, hq, image, shape⟩ := h
  unfold Kept
  rw [lookup, hq]
  refine ⟨q.again, rfl, ?_⟩
  simp only [Cad.Pane.again, Cad.Pane.detached, Cad.Pane.unpicked]
  unfold SameSolid at image ⊢
  obtain ⟨a, b, c, d, e, f, g, _, i, j⟩ := image
  split <;> exact ⟨⟨a, b, c, d, e, f, g, clear.symm, i, j⟩, shape⟩

private theorem formKept {s : State} {p : Cad.Pane} {src : System.FilePath}
    (clear : p.sel = {}) (h : Kept p src s) (serial : Nat)
    (owned : s.form?.any (fun f => f.src == src && f.writing?.any (·.1 == serial)) = true) :
    Kept p src s.closeForm := by
  cases form : s.form? with
  | none => simp [form] at owned
  | some f =>
    obtain ⟨q, hq, image, shape⟩ := h
    simp [form] at owned
    have path : f.src = src := owned.1
    unfold State.closeForm
    rw [form]
    change Kept p src (({ s with form? := none }.cadUnselect f.src).modifyCad f.src
      ({ · with wantPicks := false }))
    rw [path]
    unfold Kept State.cadUnselect
    rw [lookup, lookup]
    have hf : ({ s with form? := none } : State).printPane? src = some q := hq
    rw [hf]
    refine ⟨_, rfl, ?_, shape⟩
    obtain ⟨a, b, c, d, e, f', g, sel, i, j⟩ := image
    refine ⟨a, b, c, d, e, f', g, ?_, i, j⟩
    change q.sel.cleared = p.sel
    rw [sel, clear]
    rfl

private theorem retryKept {s : State} {p : Cad.Pane} {src : System.FilePath}
    (h : Kept p src s) (x : Cad.Export) (worker run : Nat) (hash : String) :
    Kept p src (s.modifyCad src fun q =>
      let scene := q.scene.map fun sc =>
        if sc.version == x.version && sc.decl == x.job.decl &&
            sc.scene.sceneHash == hash then { sc with worker, run } else sc
      { q with scene, printing := some { of := x, ask := .print x.version x.job } }) := by
  obtain ⟨q, hq, image, _⟩ := h
  unfold Kept
  rw [lookup, hq]
  refine ⟨_, rfl, sameTrans image ?_, by simp [QueueShape]⟩
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  cases scene : q.scene with
  | none => rfl
  | some sc =>
    simp only [Option.map_some]
    split <;> rfl

private theorem slotKept {s : State} {src : System.FilePath} {p : Cad.Pane}
    (pane : s.printPane? src = some p) (queue : QueueShape p) (sid n : Nat) :
    Kept p src (s.modifyCad src fun q =>
      if sid != q.sid || q.asking != some n then q else { q with asking := none }) := by
  unfold Kept
  rw [lookup, pane]
  refine ⟨_, rfl, ?_⟩
  dsimp only
  split <;> exact ⟨sameRefl p, queue⟩

private theorem doneKept {t : State} {src : System.FilePath} {p : Cad.Pane} (free : Kept p src t) :
    Kept p src (t.modifyCad src ({ · with printing := none })) := by
  obtain ⟨q, hq, image, _⟩ := free
  unfold Kept
  rw [lookup, hq]
  exact ⟨_, rfl, image, by simp [QueueShape]⟩

private theorem showDialog {p : Cad.Pane} {src : System.FilePath}
    (t : State) (d : Dialog) (line : String) (h : Kept p src t) :
    Kept p src (if (t.withMessage line).overlay.isSome then t.withMessage line
      else (t.withMessage line).openDialog d) := by
  split
  · exact h
  · unfold State.openDialog
    dsimp only
    split
    · exact h
    · split <;> exact h

private theorem closeAfterExport {t : State} {src : System.FilePath} {p : Cad.Pane}
    (clear : p.sel = {}) (h : Kept p src t) (serial : Nat) :
    Kept p src (if t.form?.any (fun f => f.src == src && f.writing?.any (·.1 == serial))
      then t.closeForm else t) := by
  split
  · exact formKept clear h serial (by assumption)
  · exact h

private theorem refusedInForm {t : State} {src : System.FilePath} {p : Cad.Pane}
    (h : Kept p src t) (why : String) :
    Kept p src (t.modifyForm ({ · with writing? := none, note := why })) := h

set_option maxHeartbeats 300000 in
/-- An export answer may update the worker after checking a redraw. Neither a redraw, nor
an invalidation, nor closing the form replaces the solid, the cleared selection or its data.
The queue for any retry contains a request for the retry's own job. -/
theorem printedView (s : State) (src : System.FilePath) (sid n serial : Nat) (r : Cad.PrintEnd)
    (p : Cad.Pane) (pane : s.printPane? src = some p) (queue : QueueShape p)
    (clear : p.sel = {}) :
    ∃ q, (s.cadPrintedMsg src sid n serial r).1.printPane? src = some q ∧
      SameSolid p q ∧ QueueShape q := by
  let slot := s.modifyCad src fun q =>
    if sid != q.sid || q.asking != some n then q else { q with asking := none }
  let done := slot.modifyCad src ({ · with printing := none })
  have original : Kept p src s := ⟨p, pane, sameRefl p, queue⟩
  have free : Kept p src slot := slotKept pane queue sid n
  have finished : Kept p src done := doneKept free
  change Kept p src (s.cadPrintedMsg src sid n serial r).1
  cases ticket : p.printing with
  | none =>
    simp only [State.cadPrintedMsg, pane, Option.bind_some, ticket]
    exact free
  | some x =>
    cases late : x.request?.isSome &&
        (x.of.serial != serial || x.of.sid != sid || x.request? != some n) with
    | true =>
      simp only [State.cadPrintedMsg, pane, Option.bind_some, ticket, Option.any_some, late,
        ↓reduceIte]
      exact original
    | false =>
      simp only [State.cadPrintedMsg, pane, Option.bind_some, ticket, Option.any_some, late,
        Bool.false_eq_true, ↓reduceIte]
      cases notSent : x.request?.isNone with
      | true => exact free
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases old : slot.exportStale? src x.of <;>
          rcases queue x ticket with job | ⟨guards, job⟩
        all_goals
          simp only [job, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        -- A stale build stops before it can consume a reply. A save can have written files.
        rotate_left 2
        · exact stoppedKept free x.of _
        all_goals
          unfold done slot at finished
          generalize ((s.modifyCad src fun q =>
            if sid != q.sid || q.asking != some n then q else { q with asking := none }
            ).modifyCad src ({ · with printing := none })) = t at finished ⊢
          cases r with
          | saved => exact finished
          | refused why saved =>
            dsimp only
            split
            · exact refusedInForm finished why
            · exact showDialog t _ _ finished
          | made =>
            dsimp only
            split
            · split
              · exact refusedInForm finished _
              · exact finished
            · apply showDialog
              exact closeAfterExport clear finished serial
          | redrawn =>
            dsimp only
            first
            | (split
               · exact retryKept finished _ _ _ _
               · exact againKept clear (stoppedKept finished _ _))
            | exact againKept clear (stoppedKept finished _ _)

/-- A selected row precedes the other visible rows in the worker’s list. -/
private def priority (env : Environment) : IO Unit := do
  within (draws := true) (links := true) env CadTree.part do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    clickRow "drilled"
    let wanted := (← pane).parts.wanted
    unless wanted[0]? == some `drilled && wanted.contains `base &&
        (wanted.filter (· == `drilled)).size == 1 do
      throw (IO.userError s!"the selected row must come first, once: {wanted}")

/-- Keep a real pick request in flight over an edit, then undo and restart. -/
private def changes (env : Environment) : IO Unit := do
  within (draws := true) (links := true) env CadTree.part do
    let pick : T Unit := do
      modify fun w => { w with st := w.st.cadSelect src (.face 0) false }
      unless (← pane).sel.picked.size == 1 do throw (IO.userError "no initial face")
    let save : T Unit := do
      command .save
      modify fun w => { w with st := w.st.markSaved (w.st.doc.saved w.st.buf) }
      send (.tick (← get).st.nowMs)
      if (← get).st.doc.dirty then throw (IO.userError "save did not settle")
    let dropped (what : String) : T Unit := do
      let p ← pane
      unless p.sel.picked.isEmpty && p.sel.shown.isEmpty && p.shownPicks?.isNone &&
          p.shownLinks?.isNone && p.outOfDate do
        throw (IO.userError s!"{what} kept a pick or a current scene")
    pick
    let p ← pane
    let some decl := p.pick | throw (IO.userError "no part")
    let late ← answerTo (.picks p.version decl)
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    CadTree.widen "6"
    send (.tick (← get).st.nowMs)
    dropped "edit"
    save
    dropped "save while waiting"
    send (.app late)
    dropped "a late answer during the delay"
    unless (← pane).picks.isNone && (← pane).asking.isNone do
      throw (IO.userError "old names retained during the delay")
    rest
    unless (← pane).sel.picked.isEmpty do throw (IO.userError "same-number face after edit")
    pick
    command .undo
    dropped "undo"
    unless (← LoftMode.text) == CadTree.part do throw (IO.userError "undo changed the source")
    save
    dropped "save after undo"
    rest
    unless (← pane).sel.picked.isEmpty do throw (IO.userError "same-number face after undo")
    pick
    let p ← pane
    let late ← answerTo (.scene p.version decl 250)
    command .restartEngine
    dropped "restart"
    send (.app late)
    dropped "late scene after restart"
    rest
    unless !(← pane).outOfDate && (← pane).sel.picked.isEmpty do
      throw (IO.userError "selection after a new answer")
    let fresh ← pane
    let after := (← get).st.modifyCad src fun q => { q with asking := some 500 }
    let refused := (after.cadFailedMsg src fresh.sid 500
      (.drag p.version decl 0 10 0 0 0) "old drag" false).1
    unless (refused.cadPane? src).any (·.sketch.note != "old drag") do
      throw (IO.userError "a late drag refusal survived a restart")
    pick
    let p ← pane
    let late ← answerTo (.picks p.version decl)
    let d := (← get).st.cur
    command .closeTab
    unless (← pane).srcGone do throw (IO.userError "source did not close")
    dropped "close"
    send (.app late)
    dropped "late names after close"
    modify fun w => { w with st := (w.st.openDoc { d with uid := 0 }).withUids }
    send (.tick (← get).st.nowMs)
    dropped "reopen"
    rest
    unless (← pane).version > p.version && !(← pane).outOfDate &&
        (← pane).sel.picked.isEmpty do
      throw (IO.userError "the reopened view did not start fresh")

/-- An old refusal and its explanation disappear as soon as the input changes. -/
private def stale (env : Environment) : IO Unit := do
  within (draws := true) (links := true) env CadTree.part do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    let row : T RowView := do
      let some v := (← CadTree.rows).find? (·.header.name == "big")
        | throw (IO.userError "no feature row")
      return v
    let refusal : T RowHeader := do return (← row).header
    clickRow "base"
    rest
    let p ← pane
    let some sc := p.shownScene? | throw (IO.userError "no scene of the part")
    unless (← CadTree.lit) == some 0 do throw (IO.userError "no initial row selection")
    let late ← answerTo (.links p.version sc.decl sc.scene.sceneHash)
    unless late matches .cadLinked .. do throw (IO.userError "no links to delay")
    let now ← refusal
    unless now.state == "refused" && !now.notes.isEmpty && !(← row).notes.isEmpty do
      throw (IO.userError "missing the refusal before the edit")
    -- The shell may replace a worker or reread a file after the last event of a frame.
    let before ← get
    let i := (← row).idx
    let current := if before.st.cur.kind == .text then before.st else before.st.swapped
    let narrow := current.modifyFold fun f =>
      ({ f with cols := 8, results := #[(i, "volume 8", "approximate")] } : Folding).modifyRow
        i ({ · with isOpen := true })
    unless narrow.cur.fold.tailOf? i == some "volume 8" do
      throw (IO.userError "missing the wrapped result before the edit")
    for changed in [Cad.Pane.again, Cad.Pane.withoutWorker] do
      let reloaded := (narrow.modifyCad src changed).beforeCadFrame
      if (reloaded.cur.fold.tailOf? i).isSome then
        throw (IO.userError "the old result was still wrapped under an open row")
      modify fun w => { w with st := (before.st.modifyCad src changed).beforeCadFrame }
      unless (← row).notes.isEmpty && (← row).why.isEmpty && (← refusal).state != "refused" do
        throw (IO.userError "stale notes before the first frame after worker change")
    set before
    CadTree.widen "6"
    modify fun w => { w with st := w.st.beforeCadFrame }
    unless (← row).notes.isEmpty && (← pane).sel.shown.isEmpty do
      throw (IO.userError "the frame of a reload kept old claims or picks")
    send (.tick (← get).st.nowMs)
    send (.app late)
    unless (← pane).links.isNone && (← pane).sel.shown.isEmpty do
      throw (IO.userError "old links selected a face during the delay")
    let old ← refusal
    unless old.state == "out of date" && old.notes.isEmpty && old.said.isEmpty &&
        old.why.isEmpty && (← row).why.isEmpty && (← row).notes.isEmpty do
      throw (IO.userError "an old row kept its explanation")
    rest
    unless (← pane).shownLinks?.isSome && (← CadTree.lit) == some 0 do
      throw (IO.userError "fresh links did not select the faces of the row")
    unless (← refusal).state == "refused" do throw (IO.userError "missing the new refusal")
    command .restartEngine
    unless (← refusal).notes.isEmpty && (← refusal).state != "refused" do
      throw (IO.userError "the old refusal survived a restart")

open LeanKernel Solid
open CadView.Cad.Feature
open LeanTests.Support (Check)

/-- Edit and select in the window, collecting failures for the stub suite. -/
def failures (env : Environment) : IO (Array String) := do
  let mut out := #[]
  for (name, test) in [("row priority", priority), ("changes", changes), ("old claims", stale)] do
    try
      test env
      LeanTests.Support.tried name true
    catch e =>
      LeanTests.Support.tried name false
      out := out.push s!"{name}\n{e}"
  return out

/-- The gestures and the answers given by the worker's handlers. -/
def gestures (check : Check) : IO Unit :=
  LeanTests.Support.inHeader check "fresh answers" failures

open LeanTests.Support.CadModel

/-- Links arriving after a clear or after a form closes cannot restore the old pick. -/
private def lateLinks (check : Check) (p : Cad.Pane) (i : Nat) : IO Unit := do
  let view : EditorDoc :=
    { kind := .cad src, cad := { p with src, sid := 6, links := none, wantLinks := true } }
  let tab := ({ uid := 7, doc := { path := src } } : EditorDoc).readText p.text
  let s : Ideil.UI.State := { isGui := true, docs := #[view, { tab with editGen := 6 }] }
  let linked (t : Ideil.UI.State) :=
    (t.modifyCad src ({ · with links := p.links })).cadFollow.cur.cad
  let clear (t : Ideil.UI.State) :=
    let q := linked t
    q.seek?.isNone && q.sel.picked.isEmpty && q.sel.shown.isEmpty
  check "without a clear, delayed links restore the right face"
    ((linked s).sel.shown == #[.face i]) ""
  check "Escape and Clear Selection each stop the search before the links arrive"
    ((s.cadSelectKey .esc).any (fun a => clear a.1) &&
      (RunCadSelect.handle .cadClearSelection s).any (fun a => clear a.1)) ""
  let names := (p.scene.map fun sc => sc.scene.bodies.map (·.name)).getD #[]
  let spec := CadPrint.spec true names #[] "/w" "plate"
  let opened := (s.openForm spec src (some "plate")).1
  let some f := opened.form? | return ← check "the export form opens" false ""
  check "the export takes over before any new face is named"
    (opened.cur.cad.seek?.isNone && clear opened.closeForm) ""
  let ready := (opened.formAct f (.answer (f.answer false))).1
  let some (.print v job) := ready.cur.cad.next?
    | return ← check "confirming the export requests the files" false
        ((ready.form?.map (·.note)).getD "")
  let sent := ready.modifyCad src (·.asked 9 (.print v job) 0)
  let made := Cad.PrintEnd.made #[
    { path := "/w/plate.step", bytes := 84, brief := #[], words := #[] }]
  let done := (sent.cadPrintedMsg src 6 9 sent.cur.cad.lastExport made).1
  check "a successful export closes the form without a late pick"
    (done.form?.isNone && done.dialog?.isSome && done.cur.cad.printing.isNone && clear done) ""

/-- The same tag can occur twice. Only one source, identified afresh, can select a wall. -/
private def sources (check : Check) : IO Unit := do
  let m : Model := { holes := #[{ x := 1, name := "bore" }, { x := 3, name := "bore" }] }
  let .ok sh := m.shape | return ← check "the plate has a scene" false ""
  let #[i] := bore sh 1 | return ← check "the first bore has one wall" false ""
  let #[j] := bore sh 3 | return ← check "the second bore has one wall" false ""
  let l := m.links sh
  let sc : Cad.SceneData := { id := 1, version := 1, scene := sh, decl := `plate }
  let p : Cad.Pane :=
    { pick := some `plate, srcGen := some (7, 5), version := 1, text := m.text, scene := some sc,
      links := some l }
  let some facts := p.facts? | return ← check "current facts" false ""
  let p := { p with sel := p.sel.pick facts (.face i) false }
  let gen := (7, 6)
  let some x := p.seekAfter? gen | return ← check "unique source" false ""
  let waiting := { p.unpicked with seek? := some x }
  let wide := { m with length := 6 }
  check "changing the enclosing operation loses the request even if the maker stays"
    ((waiting.afterSourceEdit (m.text.replace "cuts" "join")).seek?.isNone &&
      (waiting.afterSourceEdit wide.text).seek?.isSome) ""
  let q := { waiting with version := 2, srcGen := some gen }
  let sc := { sc with id := 2, version := 2 }
  let old := { l with sceneHash := "old" }
  check "old scene, delayed links, old hash and other tab cannot select"
    (({ q with links := some l }.findSource? x).isNone &&
     ({ q with scene := some sc }.findSource? x).isNone &&
     ({ q with scene := some sc, links := some old }.findSource? x).isNone &&
     ({ q with scene := some sc, links := some l, srcGen := some (8, 6) }.findSource? x).isNone) ""
  let q := { q with scene := some sc, links := some l }
  lateLinks check q i
  check "a second edit or restart loses the request"
    ((q.seekAfter? (7, 7)).isNone && q.again.seek?.isNone) ""
  let moved := { sh with faces := sh.faces.swapIfInBounds i j, sceneHash := "new" }
  let movedLinks := m.links moved
  let reordered := { q with scene := some { sc with scene := moved }, links := some movedLinks }
  let swapped := { l with faces := l.faces.swapIfInBounds i j }
  check "fresh links identify the wall even if the face numbers change"
    (q.findSource? x == some (.face i) &&
     reordered.findSource? x == some (.face j)) ""
  let first := 3 * sh.faces[i]!.firstTri
  let flipped := { sh with tris := sh.tris.swapIfInBounds first (first + 1) }
  let large := { sh with faces := sh.faces.set! i { sh.faces[i]! with triCount := 4097 } }
  check "a changed face, reversed winding or a face above the limit cannot be picked"
    (({ q with links := some swapped }.findSource? x).isNone &&
     ({ q with scene := some { sc with scene := flipped } }.findSource? x).isNone &&
     ({ q with scene := some { sc with scene := large } }.findSource? x).isNone) ""
  let both := { l with faces := l.faces.set! j l.faces[i]! }
  let hidden := { sc with scene := { sh with bodies := #[{ name := "", visible := false }] } }
  let changed := { m with holes := m.holes.extract 1 }
  let renamed := { sh with faces := sh.faces.set! i { sh.faces[i]! with tags := #["other"] } }
  check "a repeated maker, changed line or tags, or hidden body loses the selection"
    (({ q with links := some both }.findSource? x).isNone &&
     ({ q with text := changed.text }.findSource? x).isNone &&
     ({ q with scene := some { sc with scene := renamed } }.findSource? x).isNone &&
     ({ q with scene := some hidden }.findSource? x).isNone) ""

/-- The source tabs of a drag include incarnation as well as identity and generation. -/
private def moving (check : Check) : IO Unit := do
  let d : EditorDoc := { uid := 4, incarnation := 7, editGen := 2, doc := { path := src } }
  let data : Cad.SketchData := {
    version := 1, decl := `sk, entities := #[{ name := "p" }], values := ⟨#[0, 0]⟩, exact := true }
  let drag : Cad.Pane := {
    src, sid := 6, version := 1, dueGen := some (4, 2), dueAt := some 1000,
    moves := { before := 4, given := 5, settled := 4 },
    sketch := { hold? := some { released := true, tabs := #[(4, 7, 2)] },
                drag? := some 0, dragAt := (2, 3), data? := some data } }
  let view : EditorDoc := { kind := .cad src, cad := drag }
  let read (docs : Array EditorDoc) :=
    ({ docs := docs.push view } : Ideil.UI.State).refreshCadViews.printPane? src
  let move := Cad.Ask.drag 1 `sk 4 5 0 (2 : Float).toBits (3 : Float).toBits
  check "the latest move of this drag passes its own edit under the same name"
    ((read #[d]).any fun p => p.next? == some move && p.dueAt.isSome) ""
  let sent : Ideil.UI.State := { docs := #[d, { view with cad := drag.asked 9 move 0 }] }
  let denied := (sent.cadFailedMsg src 6 9 move "restricted" true).1
  check "losing trust ends the gesture without consuming or resetting its move number"
    ((denied.printPane? src).any fun p =>
      p.restricted.isSome && p.moves == drag.moves && p.asking.isNone &&
      p.sketch.drag?.isNone && p.sketch.hold?.isNone && p.next?.isNone) ""
  let values := #[(2 : Float).toBits, (3 : Float).toBits]
  let reply := (sent.cadDraggedMsg src 6 9 1 `sk 5 values "").1
  check "only the active drag replaces its own coordinates during the edit"
    ((reply.printPane? src).any fun p => p.dueAt.isSome && p.moves.settled == 5 &&
      p.sketch.data?.any (fun a => a.values.data == #[2, 3] && !a.exact)) ""
  for ds in [#[{ d with editGen := 3 }], #[{ d with incarnation := 8 }], #[]] do
    check "an outside edit, reopening or closing the source ends this drag"
      ((read ds).any fun p =>
        p.sketch.drag?.isNone && p.sketch.hold?.isNone && p.next?.isNone) ""
  check "a restart ends the drag and clears the old hold"
    (drag.again.sketch.drag?.isNone && drag.again.sketch.hold?.isNone) ""

/-- A closed source still has the confirmed export's text. An edited one has a reason. -/
private def queued (check : Check) : IO Unit := do
  let x : Cad.Export := {
    serial := 2, version := 1, sid := 6, gen := some (4, 2),
    text := "part", worker := 7, job := default }
  let state (p : Cad.Pane) : Ideil.UI.State := { docs := #[{ kind := .cad src, cad := p }] }
  for a in [Cad.Ask.print 1 x.job, .printSave 1 2 #[]] do
    let p : Cad.Pane := {
      src, version := 1, sid := 6, srcGen := x.gen, text := x.text, lastExport := 2,
      printing := some { of := x, ask := a } }
    let closed := (state p).refreshCadViews.exportsFollow
    check "after close, the queued export still uses exactly the confirmed text"
      ((closed.printPane? src).any (fun q => q.srcGone && q.next? == some a) &&
        App.Cad.dispatchPrint? closed src 6 == some (x, a)) ""
    for q in [{ p with dueAt := some 1 }, p.again, { p with sid := 7 }] do
      let s := state q
      let stopped := s.exportsFollow
      check "an edit or restart ends the export with a reason"
        ((App.Cad.dispatchPrint? s src q.sid).isNone &&
          (stopped.printPane? src).any (·.printing.isNone) && !stopped.message.isEmpty)
        stopped.message
    let sent := p.asked 9 a 1
    let s := (state { sent with dueAt := some 1 }).exportsFollow
    if a matches .printSave .. then
      let ended := (s.cadPrintedMsg src 6 9 2 (.saved #["part.step"])).1
      check "a save already started can report exactly which text was written"
        ((s.printPane? src).any (fun q => q.printing.any (·.stop)) &&
          (ended.printPane? src).any (·.printing.isNone) &&
          ended.message == CadPrint.savedText #["part.step"] ++ CadPrint.beforeText)
        ended.message
    else
      check "a build in flight also ends with a reason on edit"
        ((s.printPane? src).any (·.printing.isNone) && !s.message.isEmpty) s.message

/-- A body gives exactly the mark or refusal that the same solid on its own gives. -/
def run (check : Check) : IO Unit := do
  sources check
  let backdrop : Cad.Pane := { sketch := { behind? := some 0 } }
  check "fresh imports invalidate even an unchanged sketch backdrop"
    backdrop.again.sketch.behind?.isNone ""
  moving check
  queued check
  let stopped : Cad.Stopped := { step := "big", last := "base", solid := `plate }
  let p : Cad.Pane := { version := 1, listed := some 1, parts := { stopped? := some stopped },
                        failed := #[(.list 1, "refused")] }
  check "a refusal belongs only to the current text"
    (!(RunCad.stoppedText p).isEmpty && RunCad.failedWords p == ["refused"] &&
     [p.again, { p with dueAt := some 1 }, { p with srcGone := true }].all fun q =>
        (RunCad.stoppedText q).isEmpty && (RunCad.failedWords q).isEmpty) ""
  let box := block (vec 0 0 0) (vec 2 2 2)
  let bad := halfSpace (vec 1 0 0) (.ext 0 1 (-1))
  for clear in [false, true] do
    for s in [box, box.withMark .rounded, box.withMark .approximate, bad] do
      let part := s.bodies "one"
      let mark := (markOf clear (.ok s)).map (·.1)
      let row := (bodiesMarkOf clear (.ok part)).map (·.1)
      let same := match mark, row with
        | .ok a, .ok b => a == b
        | .error a, .error b => a == b
        | _, _ => false
      check "body and solid give the same mark or refusal" same ""
  check "malformed numbers are refused before using a boundary"
    ((CadView.Cad.badNumber? bad).isSome &&
      (bodiesMarkOf true (.ok (bad.bodies "one")) matches .error _)) ""

end LeanTests.CadFresh
