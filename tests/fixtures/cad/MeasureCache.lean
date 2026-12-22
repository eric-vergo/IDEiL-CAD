/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Command

/-!
# Limits and isolation of the CAD measurement cache

Use ordinary leases only. A miss after eviction or cancellation must start a fresh candidate.
A repeated key while the first job runs must share its computation.
-/

namespace MeasureCache

open Lean CadView.Cad CadView.Cad.Measure LeanKernel

private def key (width : Nat) : MemoKey :=
  { term := mkRawNatLit width, depth := 8, deps := #[] }

private def sample : Candidate :=
  capture 8 false (.ok (Solid.block (vec 0 0 0) (vec 2 3 4)))

private def probe (s : Session) (k : MemoKey) (hit : Bool) : CoreM Unit := do
  let started ← IO.mkRef false
  let t ← candidateTask s k do
    started.set true
    return .pure (.ok sample)
  let some (.ok c) ← awaitFor t 60000 | throwError "candidate error"
  unless (← started.get) != hit && c.recipe == sample.recipe do throwError "unexpected cache hit"

private def pending (s : Session) : CoreM Unit := do
  let done ← IO.Promise.new (α := Except String Candidate)
  let first ← candidateTask s (key 1000) (pure (done.resultD (.error "lost")))
  let next ← candidateTask s (key 1000) (pure (.pure (.error "duplicate start")))
  done.resolve (.ok sample)
  for t in [first, next] do
    let some (.ok _) ← awaitFor t 60000 | throwError "pending result lost"
  probe s (key 1000) true

private def limits (s : Session) : CoreM Unit := do
  for i in [:memoCap] do probe s (key i) false
  probe s (key 0) true
  probe s (key memoCap) false
  probe s (key 0) false
  -- These strings share storage. The accounting must charge all the copies in a key.
  let chunk := "".pushn 'x' (1024 * 1024)
  let large := Array.replicate 12 (Name.anonymous, chunk)
  let big := fun n => { key n with code := large }
  probe s (big 1) false
  probe s (big 2) false
  probe s (big 1) true
  probe s (big 3) false
  probe s (big 1) false
  let tooLarge := { key 4 with code := large ++ large ++ large }
  probe s tooLarge false
  probe s tooLarge false

private def cancel (s : Session) : CoreM Unit := do
  let tk ← IO.CancelToken.new
  let ctx := { (← read) with cancelTk? := some tk }
  let stale ← withReader (fun _ => ctx) <| beginSession fun _ _ => pure ordinary
  let done ← IO.Promise.new (α := Except String Candidate)
  let t ← candidateTask stale (key 2000) (pure (done.resultD (.error "lost")))
  tk.set
  done.resolve (.ok sample)
  let some (.ok _) ← awaitFor t 60000 | throwError "missing ordinary result"
  unless (← stale.status) == .stale do throwError "cancelled lease still valid"
  probe s (key 2000) false

run_cmd Elab.Command.liftCoreM do
  let s ← beginSession fun _ _ => pure ordinary
  pending s
  limits s
  cancel s
  logInfo "CAD cache controls passed"

end MeasureCache
