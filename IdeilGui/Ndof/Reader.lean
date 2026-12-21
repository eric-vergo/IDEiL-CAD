/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.Ndof
import IdeilGui.Backend
import IdeilGui.Ndof.Descriptor

/-!
# From reports to a controller reading

Keep the device slots separate. Numbered button arrays replace their own sets of buttons.
-/

namespace IdeilGui.Ndof

open Ideil.UI.Ndof

/-- Decode an open result. Exclusive access can end without another call to open. -/
def status (code : Nat) : Status :=
  if code == 0 then .ready else if code == 0xe00002c5 then .held else .denied

/-- Keep only printable ASCII for display and the quoted name in a recording. -/
def safeName (s : String) : String :=
  String.ofList ((s.take 127).toString.toList.filter fun c => ' ' ≤ c && c ≤ '~' && c != '"')

/-- An open attempt and the input state specific to its slot. -/
structure Device where
  /-- Slot in the reader. -/
  slot : Nat
  /-- Parsed input table. -/
  layouts : Array Layout
  /-- The latest readings. -/
  reading : Reading
  /-- Window tick of the latest report for each axis when steering is enabled. -/
  stamps : Array (Option Nat) := Array.replicate 6 none
  /-- Held buttons by report number. -/
  groups : Array (Nat × Array Nat) := #[]

/-- Remove a leading report number only when both the size and the value identify it. -/
def payload (layout : Layout) (bytes : ByteArray) : Option ByteArray :=
  let n := (layout.size + 7) / 8
  if bytes.size == n then some bytes
  else if bytes.size == n + 1 && bytes[0]?.map UInt8.toNat == some layout.id then
    some (bytes.extract 1 (n + 1))
  else none

/-- Decode a valid report, ignoring constants and unknown usages. A signed field uses the
logical minimum. Both absolute and relative axes give the displacement of the cap. -/
def Device.report (d : Device) (micros id : Nat) (bytes : ByteArray)
    (tick : Option Nat := none) : Option Device := do
  guard (d.reading.status == .held || d.reading.status == .ready)
  let layout ← d.layouts.find? (·.id == id)
  let data := word (← payload layout bytes)
  let mut stamps := d.stamps
  let mut axes := d.reading.axes
  let mut held := #[]
  let mut motion := false
  let mut buttons := false
  for f in layout.fields do
    if 0x10030 ≤ f.usage && f.usage ≤ 0x10035 then
      axes := axes.set! (f.usage - 0x10030) (bits data f.offset f.width f.signed)
      stamps := stamps.set! (f.usage - 0x10030) tick
      motion := true
    else if f.usage / 65536 == 9 then
      buttons := true
      let v := bits data f.offset f.width false
      let button := if f.numbers then v.toNat else f.usage % 65536
      if v != 0 && button != 0 then held := held.push button
  let mut groups := d.groups
  let mut pressed := d.reading.buttons
  if buttons then
    groups := (groups.filter (·.1 != id)).push (id, held)
    pressed := (groups.flatMap Prod.snd).toList.eraseDups.toArray
  let time := if motion || buttons then some micros else d.reading.micros
  let reading := { d.reading with status := .ready, axes, buttons := pressed, micros := time }
  return { d with groups, reading, stamps }

/-- State of the session, including loss counters since start. -/
structure Reader where
  /-- Whether start has run without a matching stop. -/
  running : Bool := false
  /-- Current slots. -/
  devices : Array Device := #[]
  /-- Reports dropped from a full ring. -/
  dropped : Nat := 0
  /-- Reports too long for a slot. -/
  truncated : Nat := 0

/-- The first ready device, else the first connection error or an empty reading. -/
def Reader.currentDevice? (s : Reader) : Option Device :=
  (s.devices.find? (·.reading.status == .ready)).orElse fun _ => s.devices[0]?

/-- The selected reading, empty when no device is present. -/
def Reader.current (s : Reader) : Reading :=
  (s.currentDevice?.map Device.reading).getD {}

/-- Apply one change. A gap releases all controls and an unplug forgets the entire slot. -/
def Reader.feedAt (s : Reader) (tick : Option Nat) : Input → Reader
  | .device slot code name bytes =>
    let layouts := parse bytes
    let st := if code == 0 && layouts.isNone then .unsupported else status code
    let reading := { name := safeName name, status := st : Reading }
    let device : Device := { slot, layouts := layouts.getD #[], reading }
    { s with devices := (s.devices.filter (·.slot != slot)).push device }
  | .removed slot => { s with devices := s.devices.filter (·.slot != slot) }
  | .report slot micros id bytes =>
    { s with devices := s.devices.map fun d =>
        if d.slot == slot then (d.report micros id bytes tick).getD d else d }
  | .loss dropped truncated =>
    { s with
      dropped := s.dropped + dropped, truncated := s.truncated + truncated,
      devices := s.devices.map fun d =>
        { d with
          stamps := Array.replicate 6 none, groups := #[],
          reading := { name := d.reading.name, status := d.reading.status } } }

/-- Decode an input without an editor clock. -/
def Reader.feed (s : Reader) : Input → Reader := s.feedAt none

/-- Start, poll or stop as directed by the open tabs and the switch. The caller folds the
returned inputs with `Reader.feed` so that button edges within a frame are available too. -/
def Reader.sync (s : Reader) (b : Backend) (cadViewOpen : Bool) (spaceMouse : Option Bool) :
    IO (Reader × Array Input) := do
  match action s.running cadViewOpen spaceMouse with
  | .idle => return (s, #[])
  | .stop =>
    b.stopNdof
    return ({}, #[])
  | .start =>
    b.startNdof
    return ({ running := true }, ← b.pollNdof)
  | .poll => return (s, ← b.pollNdof)

/-- Decode the fixed-size snapshot from `c/ideil_gui_ndof.c`. Device changes come before the
surviving reports. When an oversize report could hide a release, discard the entire batch of
reports. When the ring overflowed, all surviving reports follow the lost ones. -/
def unpack (b : ByteArray) : Array Input := Id.run do
  let change := 12 + 128 + descriptorLimit
  let base := 4 * change
  let capacity := 64
  let stride := 280
  if b.size != base + 16 + capacity * stride then return #[]
  let get := fun i => word (b.extract i (i + 4))
  let mut result := #[]
  for slot in [0:4] do
    let i := slot * change
    if get i == 2 then result := result.push (.removed slot)
    if get i == 1 then
      let code := get (i + 4)
      let n := get (i + 8)
      let raw := (String.fromUTF8? (b.extract (i + 12) (i + 140))).getD ""
      let name := (raw.takeWhile (· != '\x00')).toString
      let desc := if n ≤ descriptorLimit then b.extract (i + 140) (i + 140 + n) else .empty
      result := result.push (.device slot code name desc)
  let lost := get base
  let cut := get (base + 4)
  let count := get (base + 8)
  let first := get (base + 12)
  if lost + cut > 0 then result := result.push (.loss lost cut)
  if cut > 0 || count > capacity || first ≥ capacity then return result
  for k in [0:count] do
    let i := base + 16 + ((first + k) % capacity) * stride
    let n := get (i + 16)
    if n > 0 && n ≤ payloadLimit + 1 then
      result := result.push (.report (get (i + 8)) (word (b.extract i (i + 8)))
        (get (i + 12)) (b.extract (i + 20) (i + 20 + n)))
  return result

end IdeilGui.Ndof
