/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Core.Hex
import Ideil.Rt.IO
import IdeilGui.Ndof.Reader

/-!
# Recordings of controller reports

Version one is a UTF-8 text file with one device. Keep the bytes as delivered. Both replay
and the live reader use `payload` to distinguish an optional report number from data.
-/

namespace IdeilGui.Ndof.Replay

open Ideil.Core.Hex

/-- Maximum recording size in bytes. -/
def fileLimit := 1024 * 1024

/-- Maximum number of lines including the headers and trailer. -/
def lineLimit := 16384

/-- An input report as delivered. -/
structure Record where
  /-- Microseconds from the start of the recording. -/
  micros : Nat
  /-- Report number. -/
  id : Nat
  /-- Bytes including any leading report number. -/
  bytes : ByteArray
  /-- Callback result. A failed callback supplies no controls. -/
  code : Nat := 0
  deriving BEq

/-- A single device and its reports. -/
structure Recording where
  /-- Product name. -/
  name : String := ""
  /-- Report descriptor. -/
  descriptor : ByteArray
  /-- Device open result. -/
  code : Nat
  /-- Reports in chronological order. -/
  reports : Array Record := #[]
  deriving BEq

/-- Read exactly two lower-case hex digits per byte. -/
def unhex (s : String) (limit : Nat) : Option ByteArray := do
  guard (s.utf8ByteSize ≤ 2 * limit && s.utf8ByteSize % 2 == 0)
  let mut out := ByteArray.empty
  let mut hi := 0
  let mut start := true
  for c in s.toSlice do
    guard (!c.isUpper)
    let v ← hexVal? c
    if start then hi := v else out := out.push (hi * 16 + v).toUInt8
    start := !start
  return out

private def codeOf (s : String) : Option Nat := do
  guard (s.startsWith "0x" && s.utf8ByteSize == 10)
  let bytes ← unhex (s.drop 2).toString 4
  return bytes.foldl (fun x v => 256 * x + v.toNat) 0

private def record (line : String) (last : Nat) (layouts : Array Layout) : Option Record := do
  guard (line.utf8ByteSize ≤ 600)
  let "r" :: time :: number :: len :: hex :: rest := line.splitOn " " | none
  let [sec, frac] := time.splitOn "." | none
  guard (sec.utf8ByteSize ≤ 12 && frac.utf8ByteSize == 6)
  let micros := (← sec.toNat?) * 1000000 + (← frac.toNat?)
  guard (micros ≥ last && number.utf8ByteSize ≤ 3 && len.utf8ByteSize ≤ 3)
  let id ← number.toNat?
  let layout ← layouts.find? (·.id == id)
  let bytes ← unhex hex (payloadLimit + 1)
  guard (len.toNat? == some bytes.size && (payload layout bytes).isSome)
  let code ← match rest with
    | [] => some 0
    | [s] => if s.startsWith "status=" then codeOf (s.drop 7).toString else none
    | _ => none
  return { micros, id, bytes, code }

/-- Validate one recording. Ignore extra header keys. Require one descriptor and open code
before the first report. A trailer can follow the reports. -/
def read (bytes : ByteArray) : Option Recording := do
  guard (bytes.size ≤ fileLimit && bytes[bytes.size - 1]? == some 10)
  guard (bytes.foldl (fun n b => if b == 10 then n + 1 else n) 0 ≤ lineLimit)
  let text ← String.fromUTF8? bytes
  let "# ndof-reports 1" :: lines := (text.dropEnd 1).toString.splitOn "\n" | none
  let mut desc := none
  let mut layouts := #[]
  let mut code := none
  let mut name := ""
  let mut reports : Array Record := #[]
  let mut trailer := false
  for line in lines do
    guard (line.utf8ByteSize ≤ descriptorLimit * 2 + 16)
    if line.startsWith "# " then
      trailer := !reports.isEmpty
      let key := ((line.drop 2).takeWhile (· != ' ')).toString
      let val := (line.drop (key.length + 3)).toString
      match key with
      | "ndof-reports" | "" => failure
      | "descriptor" =>
        guard (!trailer && desc.isNone)
        let b ← unhex val descriptorLimit
        layouts ← parse b
        desc := some b
      | "device" =>
        guard (!trailer)
        let marker := "product=\""
        if let lead :: _ :: _ := val.splitOn marker then
          -- A name can itself end in "product=". Read up to the first closing quote.
          let product := val.drop (lead.length + marker.length)
          if product.contains '"' then name := safeName (product.takeWhile (· != '"')).toString
      | "devices" => guard (val == "1")
      | "open-device" =>
        guard (!trailer && code.isNone)
        code := some (← codeOf val)
      | _ => pure ()
    else
      guard (!trailer && code.isSome)
      let last := (reports.back?.map Record.micros).getD 0
      reports := reports.push (← record line last layouts)
  return { name, descriptor := ← desc, code := ← code, reports }

/-- Read a bounded, regular, non-symlink recording file. -/
def load (path : System.FilePath) : IO (Option Recording) := do
  let .ok bytes ← Ideil.Rt.IO.readControl path fileLimit | return none
  return read bytes

private def hexBytes (b : ByteArray) : String :=
  b.foldl (fun s v => s ++ hexLower v.toNat 2) ""

/-- Write version one with six fractional digits. Refuse a recording outside the reader's
limits, including a name that would not round trip. -/
def write (r : Recording) : Option ByteArray := do
  let headers := if r.name.isEmpty then 3 else 4
  guard (r.descriptor.size ≤ descriptorLimit && r.reports.size + headers ≤ lineLimit)
  guard (r.code < 2^32 && r.name == safeName r.name)
  let device := if r.name.isEmpty then "" else s!"# device product=\"{r.name}\"\n"
  let mut text := "# ndof-reports 1\n" ++ device ++
    s!"# descriptor {hexBytes r.descriptor}\n# open-device 0x{hexLower r.code 8}\n"
  for report in r.reports do
    guard (report.bytes.size ≤ payloadLimit + 1 && report.micros < 10^18 &&
      report.code < 2^32 && report.id ≤ 255)
    let digits := toString (report.micros % 1000000 + 1000000)
    let time := s!"{report.micros / 1000000}.{digits.drop 1}"
    text := text ++ s!"r {time} {report.id} {report.bytes.size} {hexBytes report.bytes}"
    if report.code != 0 then text := text ++ s!" status=0x{hexLower report.code 8}"
    text := text.push '\n'
    guard (text.utf8ByteSize ≤ fileLimit)
  let b := text.toUTF8
  guard (read b == some r)
  return b

/-- Replay the connection and successful reports in slot zero. -/
def inputs (r : Recording) : Array Input :=
  #[.device 0 r.code r.name r.descriptor] ++ r.reports.filterMap fun report =>
    if report.code == 0 then some (.report 0 report.micros report.id report.bytes) else none

end IdeilGui.Ndof.Replay
