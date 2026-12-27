/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Engine.SketchAnswer
import IdeilProofs.UI.CadSketch

/-!
# When the worker continues a sketch drag

The worker reaches the reuse check in `SketchAnswer.dragAt` after its check for an
overtaken request. A false result asks for a fresh evaluation of the sketch. It does
not discard the request. The move count belongs to one view. In its lists of events
`none` means a pointer move and `some k` records the end of a wait for answer `k`.

The results concern the fields supplied to the worker and the saved drag that it
examines. They assume delivery to this check. They make no claim about scheduling,
solver values, or the success of starting a fresh drag.

## Main statements

* `goesOn_iff` gives all four conditions for continuation.
* `reuse_iff` includes an empty worker slot.
* `after_attempt` covers both ways of saving the attempted move.
* `same_press` identifies the moves that can continue the drag.
* `other_press` excludes reuse in both directions between consecutive drags.
-/

namespace IdeilProofs.UI.SketchWorker

open Ideil.Engine.SketchAnswer Ideil.UI.Cad

/-- The worker can reuse the saved numbers exactly for a later move of the same
drag, in the same version of the same sketch. The move numbers may have gaps. -/
theorem goesOn_iff :
  ∀ (d : Drag) (v : Nat) (decl : Lean.Name) (name serial : Nat),
    d.goesOn v decl name serial = true ↔
      d.version = v ∧ d.decl = decl ∧ d.drag = name ∧ d.serial < serial := by
  intro d v decl name serial
  simp [Drag.goesOn, and_assoc]

/-- The test on the worker's slot succeeds exactly when it contains such a drag.
In particular an empty slot cannot supply the numbers for a new request. -/
theorem reuse_iff :
  ∀ (slot : Option Drag) (v : Nat) (decl : Lean.Name) (name serial : Nat),
    slot.any (·.goesOn v decl name serial) = true ↔
      ∃ d, slot = some d ∧ d.version = v ∧ d.decl = decl ∧ d.drag = name ∧ d.serial < serial := by
  intro slot v decl name serial
  cases slot <;> simp [Option.any, goesOn_iff]

/-- After a move the worker stores its serial with either the new values or the
old ones if the move failed. Neither a duplicate nor an earlier request continues
that saved drag. Every greater serial of that drag passes the check. -/
theorem after_attempt :
  ∀ (d : Drag) (serial k : Nat) (values : Array Float),
    (some { d with serial, values }).any (·.goesOn d.version d.decl d.drag k) = true ↔
      serial < k := by
  intro d serial k values
  simp [Option.any, goesOn_iff]

/-- In one press, the name stays put and the number grows exactly when the
pointer moves. A wait ending can change only the settled number. -/
private theorem progress (m : MoveCount) (es : List (Option Nat)) :
    let last := es.foldl (fun c e => e.elim c.next c.took) m
    m.given ≤ last.given ∧ last.before = m.before ∧ (m.given < last.given ↔ none ∈ es) := by
  induction es generalizing m with
  | nil => simp
  | cons e es ih =>
    cases e with
    | none =>
      obtain ⟨le, eq, _⟩ := ih m.next
      have lt : m.given < (es.foldl (fun c e => e.elim c.next c.took) m.next).given := le
      exact ⟨Nat.le_of_lt lt, eq, iff_of_true lt (List.mem_cons_self)⟩
    | some k => simpa [MoveCount.took] using ih (m.took k)

/-- If the worker holds the current move of this drag, the numbers emitted by the
same view pass the continuation check exactly when there has been another pointer
move. Ending any number of waits alone cannot cause continuation. -/
theorem same_press :
  ∀ (d : Drag) (m : MoveCount) (es : List (Option Nat)),
    d.drag = m.before → d.serial = m.given →
      let next := es.foldl (fun c e => e.elim c.next c.took) m
      d.goesOn d.version d.decl next.before next.given = true ↔ none ∈ es := by
  intro d m es name serial
  obtain ⟨_, kept, later⟩ := progress m es
  simp only [goesOn_iff, name, serial, kept, true_and, later]

/-- Once a drag has a move, no request of the next drag continues it. Conversely
a late request of the old drag cannot continue the newer one. This holds for any
arrival order and serial, even on the same sketch and document version. -/
theorem other_press :
  ∀ (d : Drag) (m : MoveCount) (es fs : List (Option Nat)) (v : Nat)
      (decl : Lean.Name) (k : Nat), none ∈ es →
    let first := es.foldl (fun c e => e.elim c.next c.took) m.begin
    let second := fs.foldl (fun c e => e.elim c.next c.took) first.begin
    (d.drag = first.before → (some d).any (·.goesOn v decl second.before k) = false) ∧
    (d.drag = second.before → (some d).any (·.goesOn v decl first.before k) = false) := by
  intro d m es fs v decl k moved
  let first := es.foldl (fun c e => e.elim c.next c.took) m.begin
  let second := fs.foldl (fun c e => e.elim c.next c.took) first.begin
  have hf : first.before = m.begin.before := (progress m.begin es).2.1
  have hs : second.before = first.begin.before := (progress first.begin fs).2.1
  have lt : first.before < second.before := by
    rw [hf, hs]
    exact IdeilProofs.UI.CadSketch.before_lt m es moved
  constructor
  · intro h
    apply Bool.eq_false_iff.2
    intro yes
    have same := (goesOn_iff d v decl second.before k).mp yes
    exact Nat.ne_of_lt lt (h.symm.trans same.2.2.1)
  · intro h
    apply Bool.eq_false_iff.2
    intro yes
    have same := (goesOn_iff d v decl first.before k).mp yes
    exact Nat.ne_of_lt lt (same.2.2.1.symm.trans h)

/-- After move 2 the worker can go straight to move 5. The earlier move, a
duplicate, a second drag, a changed sketch and a changed version all fail this
check. The same inputs with no saved drag fail it too. -/
example :
    let d : Drag := {
      version := 7
      decl := `circle
      drag := 0
      serial := 2
      values := #[]
      move := fun xs _ _ _ => .ok (xs, "") }
    (some d).any (·.goesOn 7 `circle 0 5) = true ∧
    d.goesOn 7 `circle 0 1 = false ∧ d.goesOn 7 `circle 0 2 = false ∧
    d.goesOn 7 `circle 2 5 = false ∧ d.goesOn 7 `line 0 5 = false ∧
    d.goesOn 8 `circle 0 5 = false ∧
    (none : Option Drag).any (·.goesOn 7 `circle 0 5) = false := by decide

end IdeilProofs.UI.SketchWorker
