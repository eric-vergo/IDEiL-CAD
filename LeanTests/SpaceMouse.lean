/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.Config
import IdeilGui.Stub
import LeanTests.Support.Check

/-!
# Multi-axis input without a device

The split fixture has the descriptor of a SpaceMouse Pro. Both files use synthetic reports.
-/

namespace LeanTests.SpaceMouse

open Ideil.UI (UIConfig)
open IdeilGui IdeilGui.Ndof
open LeanTests.Support (Check)

private def fixture (name : String) : System.FilePath := s!"tests/fixtures/ndof/{name}.txt"

private def bytes (s : String) := (Replay.unhex s 8192).getD .empty

private def repeatHex (s : String) (n : Nat) : String := String.join (List.replicate n s)

private def layouts (check : Check) : IO Unit := do
  let good := "05010908a1017508950109308102c0"
  let over := "05010908a101750195ff"
  let many := repeatHex "8102" 4
  check "ndof: a compact layout has a single field" ((parse (bytes good)).isSome) ""
  for (name, hex) in [
      ("long item", "fe0000" ++ good), ("pop", "b4" ++ good), ("push", "a4" ++ good),
      ("stack", repeatHex "a4" 17 ++ repeatHex "b4" 17 ++ good),
      ("collection depth", repeatHex "a101" 17 ++ good ++ repeatHex "c0" 17),
      ("truncated", good ++ "26"), ("unclosed", "a101" ++ good), ("unmatched", "c0" ++ good),
      ("zero width", "7500" ++ good), ("wide", "7521" ++ good), ("count", "960101" ++ good),
      ("zero count", "9500" ++ good), ("huge count", "97ffffffff" ++ good),
      ("reversed", "19022901" ++ good), ("unfinished range", "1901" ++ good),
      ("range", "19002affff" ++ good), ("usages", repeatHex "0901" 257 ++ good),
      ("payload", "a101752095418102c0"), ("fields", over ++ many ++ "95058102c0"),
      ("size", repeatHex "a4b4" 2048 ++ good), ("zero id", "8500" ++ good),
      ("mixed id", "a10175089501810285018102c0")] do
    check s!"ndof: refuse {name}" ((parse (bytes hex)).isNone) ""
  check "ndof: exact field limit" ((parse (bytes (over ++ many ++ "95048102c0"))).isSome) ""
  check "ndof: signed minimum at a byte crossing"
    (bits (word (bytes "ff00c0")) 7 16 true == -32767 &&
      bits (word (bytes "7f00c009")) 7 16 true == -32768) ""
  let desc := bytes "05010908a1018501a405091901290275109502851c8100851d8100b47508950109308102c0"
  let s := ({} : Reader).feed (.device 0 0 "" desc)
  let s := s.feed (.report 0 1 28 (bytes "07000800"))
  let s := s.feed (.report 0 2 29 (bytes "05000000"))
  check "ndof: short and long button numbers" (s.current.buttons == #[7, 8, 5]) ""
  let s := s.feed (.report 0 3 28 (bytes "00000000"))
  let s := s.feed (.report 0 4 1 (bytes "ff"))
  check "ndof: pop restores page and id, one array clears independently"
    (s.current.buttons == #[5] && s.current.axes[0]? == some 255) ""

private def limits (check : Check) : IO Unit := do
  let header := "# ndof-reports 1\n# descriptor 05010908a10185017508950109308102c0\n" ++
    "# open-device 0x00000000\n"
  let row := "r 0.000000 1 1 01\n"
  let lines := header ++ repeatHex row (Replay.lineLimit - 4)
  for (field, expected) in [("product=\"Pad\"", "Pad"), ("product=\"Pad", ""),
      ("product=\"product=\"", "product=")] do
    let result := Replay.read (header ++ "# device " ++ field ++ "\n" ++ row).toUTF8
    check "ndof: only complete quoted names enter the recording"
      (result.any (·.name == expected) && (result.bind Replay.write).bind Replay.read == result)
      field
  let wide := "r 0.000000 1 38 " ++ repeatHex "01" 38 ++ "\n"
  let body := header.replace "9501" "9526" ++ repeatHex wide 11273
  let data := body ++ wide.replace "0." "10000."
  check "ndof: the byte fixture fills the file" (data.utf8ByteSize == Replay.fileLimit) ""
  for (unit, under, full, over) in
      [("lines", lines, lines ++ row, lines ++ row ++ row),
       ("bytes", body ++ wide.replace "0." "1000.", data, body ++ wide.replace "0." "100000.")] do
    for input in [under, full] do
      let result := Replay.read input.toUTF8
      check s!"ndof: accepted recording near the {unit} limit round trips"
        (result.isSome && ((result.bind Replay.write).bind Replay.read == result))
        s!"{input.utf8ByteSize} bytes"
    check s!"ndof: one too many {unit}" (Replay.read over.toUTF8).isNone ""

private def recordings (check : Check) : IO Unit := do
  let header := "# ndof-reports 1\n# descriptor 05010908a10185017508950109308102c0\n" ++
    "# unknown optional\n# open-device 0x00000000\n"
  let line := "r 0.110000 1 1 01\n"
  for tail in ["r 0.010000 1 1 01\n", "r 1.000000 2 1 01\n", "r 1.000000 1 2 0201\n",
      "r 1.000000 1 2 01\n", "r 1.000000 1 1 0x\n", "r 1.00000 1 1 01\n",
      "r 1.000000 1 1 01 status=0x1\n", "# open-device 0xe00002c5\n", line.trimAscii.toString,
      "r 1.000000 1 258 " ++ repeatHex "01" 258 ++ "\n", "# end\n" ++ line,
      "# " ++ repeatHex "x" 8210 ++ "\n", repeatHex "# x\n" Replay.lineLimit] do
    check "ndof: broken recording" ((Replay.read (header ++ line ++ tail).toUTF8).isNone)
      (tail.take 40).toString
  check "ndof: refuse oversized file and invalid UTF-8"
    ((Replay.read (ByteArray.mk (Array.replicate (Replay.fileLimit + 1) 10))).isNone &&
      (Replay.read (header.toUTF8 ++ bytes "2320ff0a")).isNone) ""
  let some r := Replay.read (header ++ line ++ "r 1.000000 1 2 0103 status=0x00000001\n").toUTF8
    | check "ndof: valid recording" false ""; return
  let s := (Replay.inputs r).foldl Reader.feed {}
  check "ndof: an id in the first data byte is data, failed callback ignored"
    (s.current.axes[0]? == some 1 && s.current.micros == some 110000) ""
  check "ndof: write and read back a callback error"
    ((Replay.write r).bind Replay.read == some r) ""
  for (code, st) in [("00000000", Ideil.UI.Ndof.Status.ready), ("e00002c5", .held),
      ("e00002e2", .denied), ("ffffffff", .denied)] do
    let rec? := Replay.read (header.replace "00000000" code).toUTF8
    let controls := ((rec?.map Replay.inputs).getD #[]).foldl Reader.feed {}
    check s!"ndof: open code {code}" (controls.current.status == st) ""

private def sessions (check : Check) : IO Unit := do
  let r ← Stub.new 80 30
  let b := Stub.backend r
  let off := UIConfig.ofLines #["version = 1", "spaceMouse = off", "spaceMouse = invalid"]
  check "ndof: the SpaceMouse switch survives a settings save"
    (off.spaceMouse == some false && off.toLines.contains "spaceMouse = off" &&
      (UIConfig.ofLines off.toLines).spaceMouse == some false &&
      ({} : UIConfig).spaceMouse.isNone) ""
  let (s, _) ← Reader.sync {} b false none
  let (s, _) ← s.sync b true off.spaceMouse
  check "ndof: no view or switch off never starts" ((← Stub.take r).isEmpty) ""
  check "ndof: load split fixture" (← Stub.replayNdof r (fixture "split")) ""
  let (s, data) ← s.sync b true none
  let (s, empty) ← s.sync b true none
  check "ndof: start once and drain" (empty.isEmpty && data.size == 6 &&
    (← Stub.take r) == #["ndof start", "ndof poll", "ndof poll"]) ""
  let held := (data.extract 0 1).foldl Reader.feed s
  check "ndof: exclusive use" (held.current.status == .held &&
    held.current.name == "SpaceMouse Pro" && held.current.status.text.contains "3Dconnexion") ""
  let moved := (data.extract 1 5).foldl Reader.feed held
  check "ndof: split signed axes, padding and vendor report"
    (moved.current.status == .ready && moved.current.axes == #[350, -350, 1, 2, -12, 0] &&
      moved.current.buttons == #[1, 2, 3, 5, 6, 9, 13, 14, 15, 16, 23, 24, 25, 26, 27] &&
      moved.current.micros == some 30000) ""
  check "ndof: release" (((data.extract 5).foldl Reader.feed moved).current.buttons.isEmpty) ""
  let missing := moved.feed (.removed 0)
  check "ndof: unplug" (missing.current == {} && missing.current.status.text.isEmpty) ""
  let (s, _) ← moved.sync b true off.spaceMouse
  check "ndof: disable with view open" (!s.running && s.current == {} &&
    (← Stub.take r) == #["ndof stop"]) ""
  check "ndof: load combined fixture" (← Stub.replayNdof r (fixture "combined")) ""
  let (s, data) ← s.sync b true (UIConfig.ofLines #["version = 1", "spaceMouse = on"]).spaceMouse
  let combined := data.foldl Reader.feed s
  check "ndof: combined report" (combined.current.axes == #[1, -2, 3, -4, 5, -6] &&
    combined.current.buttons == #[2]) ""
  let both := data.foldl Reader.feed (held.feed (.device 1 0xe00002e2 "Other" .empty))
  check "ndof: independent devices" ((both.feed (.removed 0)).current.status == .denied) ""
  let gap := combined.feed (.loss 1 2)
  check "ndof: gap" (gap.current.axes.all (· == 0) && gap.current.buttons.isEmpty &&
    gap.dropped == 1 && gap.truncated == 2) ""
  let (s, _) ← combined.sync b false none
  check "ndof: restart then close the last view" (!s.running &&
    (← Stub.take r) == #["ndof start", "ndof poll", "ndof stop"]) ""

/-- Exercise the raw snapshot, the descriptor, the recordings and the stub controls. -/
def run (check : Check) : IO Unit := do
  layouts check
  recordings check
  limits check
  sessions check
  let mut b := ByteArray.mk (Array.replicate 34880 0)
  b := b.set! 0 2
  b := b.set! 16944 1
  b := b.set! 16952 1
  b := b.set! 16956 63
  let row := 16960 + 63 * 280
  b := (((b.set! row 55).set! (row + 12) 1).set! (row + 16) 1).set! (row + 20) 20
  check "ndof: ring wraps after the last slot" (match unpack b with
    | #[.removed 0, .loss 1 0, .report 0 55 1 data] => data == bytes "14"
    | _ => false) ""
  check "ndof: a cut report invalidates motion" ((unpack (b.set! 16948 1)).size == 2) ""

end LeanTests.SpaceMouse
