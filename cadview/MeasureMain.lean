/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.MeasureData

/-!
# One measurement on a private pipe

The caller holds the input pipe open until this process exits. Loss of the pipe or an additional
byte ends the request. A watchdog also bounds an incomplete read or a blocked write. No cleanup
depends on finalizers. The caller drains both output pipes and checks the result and exit code.

## Main definitions

* `main`: read a single bounded frame, measure it or bound its volume, flush the response and exit.

## Tags

CAD, measurement, pipe
-/

open CadView.Cad.Measure

private def readExactly (input : IO.FS.Stream) (n : Nat) : IO ByteArray := do
  let mut b := ByteArray.emptyWithCapacity n
  for _ in [:n] do
    if b.size == n then break
    let chunk ← input.read (min 65536 (n - b.size)).toUSize
    if chunk.isEmpty then IO.Process.forceExit 41
    b := b ++ chunk
  return b

private def watchdog (ms : Nat) : IO Unit := do
  let _ ← IO.asTask (prio := .dedicated) (do
    IO.sleep (min 600000 ms).toUInt32
    IO.Process.forceExit 42 : IO Unit)

private def monitor (input : IO.FS.Stream) : IO Unit := do
  let _ ← IO.asTask (prio := .dedicated) (do
    try
      let extra ← input.read 1
      IO.Process.forceExit (if extra.isEmpty then 44 else 45)
    catch _ => IO.Process.forceExit 46 : IO Unit)

private def run : IO Unit := do
  watchdog 600000
  let input ← IO.getStdin
  let head ← readExactly input 4
  let some n := bodySize? head | IO.Process.forceExit 43
  let some a := readAttempt? (← readExactly input attemptSize) | IO.Process.forceExit 43
  let left := a.deadline.toNat - (← IO.monoMsNow)
  if left == 0 then IO.Process.forceExit 42
  watchdog left
  let body ← readExactly input (n - attemptSize)
  monitor input
  let answer? ← match boundsRequest? body with
    | some r =>
      -- the bounds found so far are written before the deadline
      let last := a.deadline.toNat - min 1000 (left / 4)
      pure <| boundsReplyFrame? a r (← boundsUntil r.value (do return (← IO.monoMsNow) ≥ last))
    | none => match loftRequest? body with
      | some r => pure (loftReplyFrame? a r (loftBounds r.recipe.loft))
      | none =>
        let some r := request? body | IO.Process.forceExit 43
        pure (replyFrame? a r (measure r))
  let some bytes := answer? | IO.Process.forceExit 47
  if (← IO.monoMsNow) ≥ a.deadline.toNat then IO.Process.forceExit 42
  let output ← IO.getStdout
  output.write bytes
  output.flush
  IO.Process.forceExit 0

/-- Measure the single request on stdin. No program arguments are accepted. -/
def main (args : List String) : IO Unit := do
  if !args.isEmpty then IO.Process.forceExit 40
  try run catch _ => IO.Process.forceExit 46
