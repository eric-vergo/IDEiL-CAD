/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.CadSketch

/-!
# The answers to the moves of a dragged point

These are properties of `Ideil.UI.Cad.MoveCount`, which numbers the moves of the points dragged in a
sketch and decides which answers of the CAD worker the view takes. An answer has the number of the
move that asked for it. In a drag the view takes only answers to moves of that drag, and none twice.
Here `some j` records the end of a wait, including a refusal. A message ignored by the view
leaves no such entry. These results concern eligibility at the counter. They do not guarantee
that a worker sends a message or that it reaches the view.

## Main statements

* `IdeilProofs.UI.CadSketch.takes_of_drag`: an answer taken in a drag is one to a move of that drag.
* `IdeilProofs.UI.CadSketch.not_takes_took`: an answer is not taken twice, and no answer to an
  earlier move is taken after it.
* `IdeilProofs.UI.CadSketch.before_lt`: a drag after one with a move has another name.
* `IdeilProofs.UI.CadSketch.last_move` characterizes the last wait for arbitrary recorded numbers.
* `IdeilProofs.UI.CadSketch.last_unanswered` applies when each answer passed the view's check.
* `IdeilProofs.UI.CadSketch.settled_le_given` bounds the settled count even in an empty drag.
-/

namespace IdeilProofs.UI.CadSketch

open Ideil.UI.Cad

/-- A drag begins when the count is `m`, and `es` is what follows in it in any order: `none` is a
move of the pointer and `some j` the end of the wait for move `j`. If the view then takes the answer
`k`, the number `k` was given after the drag began, and it was given already. Numbers only grow, so
no move of an earlier drag has it. -/
theorem takes_of_drag (m : MoveCount) (es : List (Option Nat)) (k : Nat)
    (h : (es.foldl (fun c e => e.elim c.next c.took) m.begin).takes k = true) :
    m.given < k ∧ k ≤ m.given + es.countP (·.isNone) := by
  have key : ∀ (es : List (Option Nat)) (c : MoveCount), m.given ≤ c.settled →
      (es.foldl (fun c e => e.elim c.next c.took) c).takes k = true →
      m.given < k ∧ k ≤ c.given + es.countP (·.isNone) := by
    intro es
    induction es with
    | nil =>
      intro c hc h
      have h : c.settled < k ∧ k ≤ c.given :=
        (Bool.and_eq_true _ _ ▸ h : _ ∧ _).imp of_decide_eq_true of_decide_eq_true
      simp only [List.countP_nil]
      omega
    | cons e es ih =>
      intro c hc h
      cases e with
      | none =>
        have := ih c.next hc h
        simp only [MoveCount.next] at this
        simp only [List.countP_cons, Option.isNone_none, ite_true]
        omega
      | some j =>
        have := ih (c.took j) (Nat.le_trans hc (Nat.le_max_left _ _)) h
        simpa [MoveCount.took] using this
  exact key es m.begin (Nat.le_refl _) h

/-- Only pointer moves issue numbers. -/
private theorem given_after (es : List (Option Nat)) (c : MoveCount) :
    (es.foldl (fun c e => e.elim c.next c.took) c).given = c.given + es.countP (·.isNone) := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | none =>
      have := ih c.next
      simp only [MoveCount.next] at this
      simp only [List.foldl_cons, Option.elim_none, List.countP_cons, Option.isNone_none,
        ite_true]
      exact this.trans (by omega)
    | some j => simpa [MoveCount.took] using ih (c.took j)

/-- When the drag that began at the count `m` had a move (`none` in `es`), the next drag has a
larger name (`MoveCount.before`), so the worker does not take its moves for those of the earlier
drag. -/
theorem before_lt (m : MoveCount) (es : List (Option Nat)) (h : none ∈ es) :
    m.begin.before < (es.foldl (fun c e => e.elim c.next c.took) m.begin).begin.before := by
  have pos : 0 < es.countP (·.isNone) := List.countP_pos_iff.2 ⟨none, h, rfl⟩
  have := given_after es m.begin
  simp only [MoveCount.begin] at this ⊢
  omega

/-- After the answer to the move `k`, neither that answer nor one to an earlier move `j` is
taken. -/
theorem not_takes_took (m : MoveCount) {j k : Nat} (h : j ≤ k) : (m.took k).takes j = false := by
  have : ¬ max m.settled k < j := by omega
  simp [MoveCount.takes, MoveCount.took, this]

/-- The hypothesis of `takes_of_drag` holds in use: after two moves of a new drag the answer to the
first of them is taken. The answer to the move before the drag is not. -/
example : let c := (({ given := 1 } : MoveCount).begin.next).next
    c.takes 2 = true ∧ c.takes 1 = false := by decide

/-- The final settled number is below a bound exactly when the starting
number and all recorded answers are below it. -/
private theorem settled_lt (es : List (Option Nat)) (c : MoveCount) (k : Nat) :
    (es.foldl (fun c e => e.elim c.next c.took) c).settled < k ↔
      c.settled < k ∧ ∀ j : Nat, some j ∈ es → j < k := by
  induction es generalizing c with
  | nil => simp
  | cons e es ih =>
    cases e with
    | none =>
      rw [List.foldl_cons, Option.elim_none, ih]
      simp [MoveCount.next]
    | some i =>
      rw [List.foldl_cons, Option.elim_some, ih]
      simp only [MoveCount.took, Nat.max_lt, List.mem_cons, Option.some.injEq]
      constructor
      · rintro ⟨⟨hc, hi⟩, rest⟩
        refine ⟨hc, ?_⟩
        rintro j (rfl | hj)
        · exact hi
        · exact rest j hj
      · rintro ⟨hc, all⟩
        exact ⟨⟨hc, all i (.inl rfl)⟩, fun j hj => all j (.inr hj)⟩

/-- The prefix at which an answer is taken supplies its lower and upper bounds. -/
private theorem issued (m : MoveCount) (es : List (Option Nat))
    (checked : ∀ (pre : List (Option Nat)) (j : Nat) (post : List (Option Nat)),
      es = pre ++ some j :: post →
        (pre.foldl (fun c e => e.elim c.next c.took) m.begin).takes j = true) :
    ∀ j : Nat, some j ∈ es → m.given < j ∧ j ≤ m.given + es.countP (·.isNone) := by
  intro j hj
  obtain ⟨pre, post, eq⟩ := List.append_of_mem hj
  have bounds := takes_of_drag m pre j (checked pre j post eq)
  rw [eq, List.countP_append]
  omega

/-- In a drag with a move, the view waits for the last answer exactly when
it can take it. Every number already recorded must be smaller, even if the
list contains numbers never issued. Recording the last answer ends the wait. -/
theorem last_move :
  ∀ (m : MoveCount) (es : List (Option Nat)), none ∈ es →
    let k := m.given + es.countP (·.isNone)
    let c := es.foldl (fun c e => e.elim c.next c.took) m.begin
    c.given = k ∧ (c.takes k = true ↔ ∀ j : Nat, some j ∈ es → j < k) ∧
      c.waits = c.takes k ∧ (c.took k).waits = false := by
  intro m es h k c
  have given : c.given = k := given_after es m.begin
  have pos : 0 < es.countP (·.isNone) := List.countP_pos_iff.2 ⟨none, h, rfl⟩
  have lt : m.given < k := by unfold k; omega
  have pending : c.settled < k ↔ ∀ j : Nat, some j ∈ es → j < k :=
    (settled_lt es m.begin k).trans (and_iff_right lt)
  refine ⟨given, ?_, ?_, ?_⟩
  · simp [MoveCount.takes, given, pending]
  · simp [MoveCount.waits, MoveCount.takes, given]
  · have no : ¬ max c.settled k < c.given := by omega
    simp [MoveCount.waits, MoveCount.took, no]

/-- If each recorded answer passed the view's check when it arrived, its
number was issued during the drag. Only an answer to the last move itself
can then prevent the view from taking that answer. -/
theorem last_unanswered :
  ∀ (m : MoveCount) (es : List (Option Nat)), none ∈ es →
    (∀ (pre : List (Option Nat)) (j : Nat) (post : List (Option Nat)),
      es = pre ++ some j :: post →
        (pre.foldl (fun c e => e.elim c.next c.took) m.begin).takes j = true) →
    let k := m.given + es.countP (·.isNone)
    let c := es.foldl (fun c e => e.elim c.next c.took) m.begin
    (∀ j : Nat, some j ∈ es → m.given < j ∧ j ≤ k) ∧
      (c.takes k = true ↔ some k ∉ es) ∧ c.waits = c.takes k ∧ (c.took k).waits = false := by
  intro m es h checked k c
  obtain ⟨_, pending, waiting, finished⟩ := last_move m es h
  have scope : ∀ j : Nat, some j ∈ es → m.given < j ∧ j ≤ k := issued m es checked
  refine ⟨scope, pending.trans ?_, waiting, finished⟩
  constructor
  · intro earlier seen
    exact Nat.lt_irrefl k (earlier k seen)
  · intro fresh j hj
    have ne : j ≠ k := fun eq => fresh (eq ▸ hj)
    have := (scope j hj).2
    omega

/-- Every checked prefix keeps the settled count at most the number
issued. This includes a drag that has yet to issue its first number. -/
theorem settled_le_given :
  ∀ (m : MoveCount) (es : List (Option Nat)),
    (∀ (pre : List (Option Nat)) (j : Nat) (post : List (Option Nat)),
      es = pre ++ some j :: post →
        (pre.foldl (fun c e => e.elim c.next c.took) m.begin).takes j = true) →
    let c := es.foldl (fun c e => e.elim c.next c.took) m.begin
    c.settled ≤ c.given := by
  intro m es checked c
  have given : c.given = m.given + es.countP (·.isNone) := given_after es m.begin
  apply Nat.le_of_lt_succ
  apply (settled_lt es m.begin _).mpr
  constructor
  · change m.given < c.given.succ
    omega
  · intro j hj
    have := (issued m es checked j hj).2
    omega

/-- An earlier answer is accepted, its duplicate is refused, and the last
answer is still accepted after another earlier answer. -/
example :
    let first := ({ given := 7 } : MoveCount).begin.next
    let third := (first.took 8).next.next
    let c := third.took 9
    first.takes 8 = true ∧ third.takes 8 = false ∧ third.takes 9 = true ∧
      c.takes 10 = true ∧ c.waits = true ∧ (c.took 10).waits = false := by decide

/-- An unchecked future answer can block the last move even when its own
number never appears as an answer. The view refuses this first event. -/
example :
    let start := ({} : MoveCount).begin
    let es : List (Option Nat) := [some 2, none]
    let c := es.foldl (fun c e => e.elim c.next c.took) start
    start.takes 2 = false ∧ c.given = 1 ∧ some 1 ∉ es ∧
      c.takes 1 = false ∧ c.waits = false := by decide

end IdeilProofs.UI.CadSketch
