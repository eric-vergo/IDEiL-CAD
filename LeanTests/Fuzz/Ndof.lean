/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import IdeilGui.Ndof.Replay
import LeanTests.Fuzz.Harness

/-!
# Fuzz targets for multi-axis input

Generate compact valid layouts and recordings, mutate them and also try arbitrary bytes.
-/

namespace LeanTests.Fuzz.Ndof

open IdeilGui.Ndof
open Ideil.Core.Hex

private def generate (recording : Bool) : Gen ByteArray := do
  if (← Gen.below 5) == 0 then return ← Gen.bytesOver allBytes 600
  let count := 1 + (← Gen.below 6)
  let n := (← Gen.below 32) + 1
  let desc := "05010908a101850115811930293575" ++ hexLower n 2 ++
    "95" ++ hexLower count 2 ++ "8102c0"
  let size := (count * n + 7) / 8
  let mut payload := ""
  for _ in [0:size] do payload := payload ++ hexLower (← Gen.below 256) 2
  let text := s!"# ndof-reports 1\n# descriptor {desc}\n# open-device 0x00000000\n" ++
    s!"r 0.000001 1 {size} {payload}\n"
  let bytes := if recording then text.toUTF8 else (Replay.unhex desc descriptorLimit).getD .empty
  if (← Gen.below 3) == 0 then return bytes
  Gen.mutate bytes

private def descriptor : Target :=
  .pure "ndof-descriptor" "bounded input table with contiguous fields" (generate false) fun b =>
    match parse b with
    | none => none
    | some table =>
      expect (b.size ≤ descriptorLimit && !table.isEmpty &&
        table.foldl (fun n l => n + l.fields.size) 0 ≤ fieldLimit &&
        table.all fun l => Id.run do
          let mut next := 0
          for f in l.fields do
            if f.offset != next || f.width == 0 || f.width > 32 then return false
            next := next + f.width
          return l.id ≤ 255 && l.size == next && next ≤ payloadLimit * 8)
        fun _ => "invalid field positions"

private def replay : Target :=
  .pure "ndof-replay" "accepted recordings round trip" (generate true) fun b =>
    match Replay.read b with
    | none => none
    | some r =>
      let result := (Replay.inputs r).foldl Reader.feed {}
      expect ((Replay.write r).bind Replay.read == some r && result.current.axes.size == 6)
        fun _ => "inconsistent recording"

/-- Check both the accepted and refused paths of the two readers. -/
def targets : List Target :=
  [{ descriptor with reaches := some fun b => (parse b).isSome, minReachPct := 5 },
   { replay with reaches := some fun b => (Replay.read b).isSome, minReachPct := 5 }]

end LeanTests.Fuzz.Ndof
