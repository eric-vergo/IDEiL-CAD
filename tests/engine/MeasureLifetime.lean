/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Command

/-!
# The lifetime of one calculation

The engine harness supplies a private directory with inert pipe controls and the staged
measuring program. Exercise the calculation directly. No host is installed and these
sessions cannot authorize a command or publish a diagnostic.
-/

namespace MeasureLifetime

open Lean LeanKernel Solid CadView.Cad CadView.Cad.Measure

private def sample : Solid := block (vec 0 0 0) (vec 2 3 4)

private def build := ByteArray.mk (Array.replicate 32 17)

private def proposal : CoreM BoundRequest := do
  let req : Request := ⟨build, 8, false, .ok sample, #[]⟩
  let some key := payload? req | throwError "encoding"
  let .ok bound ← (bindRequest (← Budget.start) build 8 false (mkConst ``sample) #[] key).run
    | throwError "binding"
  return bound

/-- One session over the program or control `target` of `root`, which gets `limit` milliseconds. -/
private def trial (root : System.FilePath) (b : BoundRequest) (target : String)
    (limit : Nat := 30000) : CoreM Unit := do
  let cleaned ← IO.mkRef false
  let tk ← IO.CancelToken.new
  let ctx := { (← read) with cancelTk? := some tk }
  let program := root / (if target == "cleanup" then "measure" else target)
  let marker := root / "cancel.pid"
  let cleanup : IO Unit := do
    if target == "cleanup" then tk.set
    cleaned.set true
  let stage := pure (Tool.mk program (root / "scratch"), cleanup)
  let s ← withReader (fun _ => ctx) <| beginSession fun _ _ => do
    return ⟨1, build, some stage, fun publishing f => do
      if target == "cancel" && (← marker.pathExists) then tk.set
      f (if publishing then .stale else .live), none⟩
  let result ← (calculate s b ((← IO.monoMsNow) + limit)).run
  unless ← cleaned.get do throwError "did not clean up {target}"
  unless (← (root / "scratch").readDir).isEmpty do throwError "scratch left after {target}"
  match target, result with
  | "blocked", .error .timeout | "large", .error .reply | "stderr", .error .reply => pure ()
  | "cancel", .error .origin | "cleanup", .error .origin =>
    unless (← s.status) == .stale do throwError "cancelled session still active"
  | "measure", .ok _ =>
    unless (← s.status) == .live do throwError "lost live session"
    let published ← IO.mkRef false
    s.commit (fun access => published.set (access == .live)) true
    if (← published.get) || (← s.status) != .stale then throwError "revived after revocation"
  | _, _ => throwError "unexpected calculation result for {target}"

run_cmd Elab.Command.liftCoreM do
  let some root ← IO.getEnv "IDEIL_TEST_PIPE_DIR" | throwError "run from the engine harness"
  let b ← proposal
  -- The limit shows that a running program is ended only when the program has started, which its
  -- marker tells. On a busy machine that can take longer than the first limit.
  for limit in [2000, 8000, 32000] do
    unless ← (System.FilePath.mk root / "blocked.pid").pathExists do trial root b "blocked" limit
  for name in ["large", "stderr", "cancel", "cleanup", "measure"] do
    trial root b name
  logInfo "CAD lifetime controls passed"

end MeasureLifetime
