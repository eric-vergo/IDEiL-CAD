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
def GoesOn : Prop :=
  ∀ (d : Drag) (v : Nat) (decl : Lean.Name) (name serial : Nat),
    d.goesOn v decl name serial = true ↔
      d.version = v ∧ d.decl = decl ∧ d.drag = name ∧ d.serial < serial

/-- The test on the worker's slot succeeds exactly when it contains such a drag.
In particular an empty slot cannot supply the numbers for a new request. -/
def Reuse : Prop :=
  ∀ (slot : Option Drag) (v : Nat) (decl : Lean.Name) (name serial : Nat),
    slot.any (·.goesOn v decl name serial) = true ↔
      ∃ d, slot = some d ∧ d.version = v ∧ d.decl = decl ∧ d.drag = name ∧ d.serial < serial

/-- After a move the worker stores its serial with either the new values or the
old ones if the move failed. Neither a duplicate nor an earlier request continues
that saved drag. Every greater serial of that drag passes the check. -/
def AfterAttempt : Prop :=
  ∀ (d : Drag) (serial k : Nat) (values : Array Float),
    (some { d with serial, values }).any (·.goesOn d.version d.decl d.drag k) = true ↔
      serial < k

/-- If the worker holds the current move of this drag, the numbers emitted by the
same view pass the continuation check exactly when there has been another pointer
move. Ending any number of waits alone cannot cause continuation. -/
def SamePress : Prop :=
  ∀ (d : Drag) (m : MoveCount) (es : List (Option Nat)),
    d.drag = m.before → d.serial = m.given →
      let next := es.foldl (fun c e => e.elim c.next c.took) m
      d.goesOn d.version d.decl next.before next.given = true ↔ none ∈ es

/-- Once a drag has a move, no request of the next drag continues it. Conversely
a late request of the old drag cannot continue the newer one. This holds for any
arrival order and serial, even on the same sketch and document version. -/
def OtherPress : Prop :=
  ∀ (d : Drag) (m : MoveCount) (es fs : List (Option Nat)) (v : Nat)
      (decl : Lean.Name) (k : Nat), none ∈ es →
    let first := es.foldl (fun c e => e.elim c.next c.took) m.begin
    let second := fs.foldl (fun c e => e.elim c.next c.took) first.begin
    (d.drag = first.before → (some d).any (·.goesOn v decl second.before k) = false) ∧
    (d.drag = second.before → (some d).any (·.goesOn v decl first.before k) = false)

end IdeilProofs.UI.SketchWorker
