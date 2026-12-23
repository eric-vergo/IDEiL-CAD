/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Term.Input

/-!
# Native mouse events as editor events

The native view's queue (`c/ideil_native_pointer.c`, drained in order by `ideil_gui_mouse` of
`c/ideil_gui_ninput.m`) packs each event of the pointer into a record of `recSize` = 10 `UInt32`s,
in the order of the system (`Rec`, `records`):

- word 0: bits 0-2 the type (0 a button edge, 1 a motion or drag, 2 a scroll event, 3 a pinch, 4 a
  joined motion); bits 3-5 the phase (0 none, 1 began, 2 changed, 3 ended, 4 momentum); bit 6 exact
  distances (a trackpad); bit 7 Ctrl; bit 8 Cmd; bits 9-11 the buttons held (left, right, middle);
  bit 12 Shift; bit 13 Alt (Option);
- word 1: the header `hdr` of the short words of the event (below). For a scroll event it is that
  of the vertical axis, 0 when that axis has no size;
- words 2 and 3, `x` and `y`: the pointer in canvas pixels (HiDPI: device pixels, as the cells);
- word 4: the header of the horizontal axis of a scroll event, 0 when that axis has no size;
- words 5 and 6: the time of the event of the system in ms, low and high word, on the clock of
  `IO.monoMsNow`;
- words 7 and 8, `dx` and `dy` of a scroll event: signed, in hundredths of a point (a step of a
  wheel is 10 points). The content moves right and down for positive values;
- word 9: the change of size of a pinch, signed, in millionths.

A joined motion is a place that the pointer passed on its way to the next record's event. Motions
join only when nothing is between them and the buttons and modifiers are the same. At most 64 join
one event, the oldest kept.

The short words are what a record means for the cells (`Rec.words`): three `UInt32`s, `hdr`, `x`
and `y`, one time for each held button of a drag and for each axis of a scroll event.
- `hdr` has these bits:
  - bits 0-2, the kind. The kinds are 0 press, 1 release, 2 drag, 3 wheel up, 4 wheel down, 5
    pointer moved, 6 wheel left and 7 wheel right. Kinds 6 and 7 come from the x-offset of the
    wheel. Kind 5 is delivered as `.drag` with button `.none`, the motion event of the reducer,
    unless a button drag is in the same words.
  - bits 3-4, the button (0 left, 1 right, 2 middle, 3 none);
  - bit 5 Shift, bit 6 Ctrl or Cmd, bit 7 Alt (Option);
  - bits 8-23, the size of a wheel event in hundredths of a step;
  - bit 24 on a kind-5 word: the pointer is outside the window after the window moved
    (`takeLeft`);
  - bit 25 on a horizontal wheel word (`pairBit`): the same OS scroll event as the vertical word
    before it.
- a scroll event has one wheel word or a pair. A pair becomes one event on its larger axis (the
  vertical one on a tie, as the predominant axis of VS Code). The size of the other axis goes in
  `Mouse.cross`. The wheel classifier reads it, but nothing scrolls by it.

Pixels become cells here (`cellW × cellH`), and with pixel chrome also window points
(`decodePt`). Thus the C side stays a plain reader. The module is pure, so the stub tests cover it.
The shell counts double clicks (`App.stampClicks`).
-/

namespace IdeilGui.Mouse

open Ideil.Term

/-- The event kind of a header's bits 0-2 (`none`: unknown). -/
def kindOf : UInt32 → Option MouseKind
  | 0 => some .press | 1 => some .release | 2 => some .drag
  | 3 => some .wheelUp | 4 => some .wheelDown | 5 => some .drag
  | 6 => some .wheelLeft | 7 => some .wheelRight  -- the scroll event's x-offset
  | _ => none

/-- The button of the bits 3-4 of a header (0 left, 1 right, 2 middle). -/
def buttonOf : UInt32 → MouseButton
  | 0 => .left | 1 => .right | 2 => .middle | _ => .none

/-- Bit 25 of a horizontal wheel word: the same OS event as the vertical wheel word before it. -/
def pairBit : UInt32 := 0x2000000

/-- True if word `i` is the horizontal half of a pair (`pairBit` after a vertical wheel word). -/
def pairedAt (words : Array UInt32) (i : Nat) : Bool :=
  let h := words[3 * i]!
  i > 0 && (h &&& 7 == 6 || h &&& 7 == 7) && h &&& pairBit != 0 &&
    (words[3 * (i - 1)]! &&& 7 == 3 || words[3 * (i - 1)]! &&& 7 == 4)

/-- The size that the `hund` of `c/ideil_gui_words.c` packs into bits 8-23 for a scroll offset `v`
(a model read off that C expression). It is `|v|` in hundredths of a step, rounded, at most
65535. It is 0 for NaN (no step). Thus a NaN delta from the system scrolls nothing, and is never
converted to an integer. -/
def wheelHund (v : Float) : UInt32 :=
  if v.isNaN then 0
  else
    let a := v.abs
    if a > 655.35 then 65535 else (a * 100 + 0.5).toUInt32

/-- Decodes a packed array (length a multiple of 3). A partial event at the end is ignored. -/
def decode (cellW cellH : Nat) (words : Array UInt32) : Array Mouse := Id.run do
  let cw := max cellW 1
  let ch := max cellH 1
  let mut out : Array Mouse := #[]
  let n := words.size / 3
  let buttonDrag := (List.range n).any fun i => words[3 * i]! &&& 7 == 2
  for i in [0:n] do
    let hdr := words[3 * i]!
    let x := words[3 * i + 1]!.toNat
    let y := words[3 * i + 2]!.toNat
    if hdr &&& 7 == 5 && buttonDrag then continue
    if let some kind := kindOf (hdr &&& 7) then
      let mods : Mods :=
        { shift := hdr &&& 32 != 0, ctrl := hdr &&& 64 != 0, alt := hdr &&& 128 != 0 }
      let button := if hdr &&& 7 == 5 then .none else buttonOf ((hdr >>> 3) &&& 3)
      -- a wheel event's size (bits 8-23, hundredths of a step)
      let amount :=
        if hdr &&& 7 == 3 || hdr &&& 7 == 4 || hdr &&& 7 == 6 || hdr &&& 7 == 7 then
        ((hdr >>> 8) &&& 0xFFFF).toNat else 0
      let ev : Mouse := { kind, button, col := x / cw, row := y / ch, mods, amount }
      if pairedAt words i then
        -- one OS event over both axes: its larger axis, the other as `cross`
        match out.back? with
        | some v =>
          let one := if amount > v.amount then { ev with cross := v.amount }
            else { v with cross := amount }
          out := out.pop.push one
        | none => out := out.push ev
      else out := out.push ev
  return out

/-- Bit 24 of a motion word (kind 5): the window moved or changed size under a still pointer, which
is now outside its content (`c/ideil_gui_ninput.m`). The word carries no position. -/
def leftBit : UInt32 := 0x1000000

/-- The words without `leftBit` events, and if one came. -/
def takeLeft (words : Array UInt32) : Array UInt32 × Bool := Id.run do
  let mut out : Array UInt32 := #[]
  let mut left := false
  for i in [0:words.size / 3] do
    let hdr := words[3 * i]!
    if hdr &&& 7 == 5 && hdr &&& leftBit != 0 then left := true
    else out := out ++ #[hdr, words[3 * i + 1]!, words[3 * i + 2]!]
  return (out, left)

/-- Motion events (`.drag`, button `.none`) only when the pointer got to a new cell after `last`
(the cell of the last motion delivered), and each motion at a point where `fine` holds
(`State.finePointer`). Returns the kept events and the new `last`. Else pixel moves inside one cell
of text get to the reducer each frame. -/
def dedupMotion (last : Option (Nat × Nat)) (ms : Array Mouse)
    (fine : Nat × Nat → Bool := fun _ => false) : Array Mouse × Option (Nat × Nat) :=
  ms.foldl (init := (#[], last)) fun (out, last) m =>
    if m.kind == .drag && m.button == .none then
      if last == some (m.col, m.row) && !m.pt.any fine then (out, last)
      else (out.push m, some (m.col, m.row))
    else (out.push m, last)

/-- `decode` for a window with pixel chrome. Each event also carries the pointer in window points
(`Mouse.pt`, pixels × 100 / `dpi`). With `band? = some (top, statusRow)`, these rules apply. `top`
is the top edge of the status band in canvas pixels, and `statusRow` is the status row of the
reducer.

* A pointer in the band is on the status row.
* A pointer between the grid and the band (the slack strip) is on the row above it. -/
def decodePt (cellW cellH dpi : Nat) (band? : Option (Nat × Nat)) (words : Array UInt32) :
    Array Mouse :=
  let ms := decode cellW cellH words
  let n := words.size / 3
  -- `decode` drops a motion that comes with a button drag: pair the kept events with their words
  let buttonDrag := (List.range n).any fun i => words[3 * i]! &&& 7 == 2
  let kept := (List.range n).filter fun i =>
    !(words[3 * i]! &&& 7 == 5 && buttonDrag) && (kindOf (words[3 * i]! &&& 7)).isSome &&
      !pairedAt words i
  (ms.zip kept.toArray).map fun (m, i) =>
    let x := words[3 * i + 1]!.toNat
    let y := words[3 * i + 2]!.toNat
    let row := match band? with
      | some (top, sr) => if y ≥ top then sr else if m.row ≥ sr then sr - min sr 1 else m.row
      | none => m.row
    { m with row, pt := some (x * 100 / max dpi 1, y * 100 / max dpi 1) }

/-! ### Records -/

/-- The number of words of a record. -/
def recSize : Nat := 10

/-- What a record is (bits 0-2 of its first word). -/
inductive RecKind where
  /-- A button went down or up. -/
  | edge
  /-- The pointer moved, with or without a button. -/
  | motion
  /-- A scroll event. -/
  | scroll
  /-- A pinch. -/
  | pinch
  /-- A motion joined into the next event. -/
  | joined
deriving Repr, BEq, Inhabited

/-- One record of the native view's queue (the module docstring gives its words). -/
structure Rec where
  /-- What it is. -/
  kind : RecKind
  /-- The phase of a scroll event or pinch: 0 none, 1 began, 2 changed, 3 ended, 4 momentum. -/
  phase : Nat := 0
  /-- True for exact distances (a trackpad). -/
  precise : Bool := false
  /-- The modifiers. As for keys, `Mods.ctrl` is set for Ctrl and for Cmd, and `Mods.cmd` tells
  them apart. -/
  mods : Mods := {}
  /-- The buttons held after the event: bit 0 left, bit 1 right, bit 2 middle. -/
  held : UInt32 := 0
  /-- The header of the short words. -/
  hdr : UInt32 := 0
  /-- Canvas pixels. -/
  x : UInt32
  /-- Canvas pixels. -/
  y : UInt32
  /-- The header of a scroll event's horizontal axis. -/
  hdrH : UInt32 := 0
  /-- The time of the event, in ms on the clock of `IO.monoMsNow`; 0 is not known. -/
  timeMs : Nat := 0
  /-- The horizontal distance of a scroll event, in hundredths of a point. -/
  dx : Int := 0
  /-- The vertical distance of a scroll event, in hundredths of a point. -/
  dy : Int := 0
  /-- A pinch's change of size, in millionths. -/
  magnify : Int := 0
deriving Repr, BEq, Inhabited

/-- The records of packed words. A partial record at the end, and one of an unknown type, are
ignored. -/
def records (words : Array UInt32) : Array Rec :=
  (Array.range (words.size / recSize)).filterMap fun i => do
    let w (j : Nat) : UInt32 := words[recSize * i + j]!
    let kind ← match w 0 &&& 7 with
      | 0 => some RecKind.edge | 1 => some .motion | 2 => some .scroll | 3 => some .pinch
      | 4 => some .joined | _ => none
    return { kind, phase := ((w 0 >>> 3) &&& 7).toNat, precise := w 0 &&& 64 != 0,
             mods := { shift := w 0 &&& 0x1000 != 0, alt := w 0 &&& 0x2000 != 0,
                       ctrl := w 0 &&& 0x180 != 0, cmd := w 0 &&& 0x100 != 0 },
             held := (w 0 >>> 9) &&& 7,
             hdr := w 1, x := w 2, y := w 3, hdrH := w 4,
             timeMs := (w 5).toNat + (w 6).toNat * 2 ^ 32, dx := (w 7).toInt32.toInt,
             dy := (w 8).toInt32.toInt, magnify := (w 9).toInt32.toInt }

/-- The short words of a record. A pinch, a joined motion, and a scroll event of no size have
none. A drag has one group for each button held. -/
def Rec.words (r : Rec) : Array UInt32 :=
  match r.kind with
  | .edge => #[r.hdr, r.x, r.y]
  | .motion =>
    if r.held == 0 then #[r.hdr, r.x, r.y] else
    #[(0 : UInt32), 1, 2].flatMap fun b =>
      if (r.held >>> b) &&& 1 == 0 then #[] else #[r.hdr ||| b <<< 3, r.x, r.y]
  | .scroll =>
    (if r.hdr == 0 then #[] else #[r.hdr, r.x, r.y]) ++
      (if r.hdrH == 0 then #[] else #[r.hdrH, r.x, r.y])
  | .pinch | .joined => #[]

/-- True for the record of a pointer that the window left (`leftBit`). It carries no position. -/
def Rec.isLeft (r : Rec) : Bool := (takeLeft r.words).2

/-- The phase of a record. -/
def Rec.scrollPhase (r : Rec) : ScrollPhase :=
  match r.phase with
  | 1 => .began | 2 => .changed | 3 => .ended | 4 => .momentum | _ => .none

/-- The editor events of one record, with the places `trail` that led to it. The other arguments
are those of `decodePt`. The kind, place, button and wheel size are those of the short words
(`Rec.words`), and the record adds the rest. A pinch is an event of kind `.pinch`. An exact scroll
event of no size (the fingers came down or were lifted) is a wheel event with `Mouse.amount` 0
(`isBare`). -/
def Rec.decode (r : Rec) (cellW cellH dpi : Nat) (band? : Option (Nat × Nat))
    (trail : Array TrailPoint := #[]) : Array Mouse :=
  let words := (takeLeft r.words).1
  let here (kind : MouseKind) : Array Mouse :=
    (decodePt cellW cellH dpi band? #[29, r.x, r.y]).map ({ · with kind })
  let ms := match r.kind with
    | .pinch => here .pinch
    | .scroll => if words.isEmpty && r.precise then here .wheelDown
      else decodePt cellW cellH dpi band? words
    | _ => decodePt cellW cellH dpi band? words
  ms.map fun m =>
    { m with mods := r.mods, timeMs := r.timeMs, trail, precise := r.precise,
             phase := r.scrollPhase, dx := r.dx, dy := r.dy, magnify := r.magnify }

/-- The editor events of the records, in their order. The joined motions before a record are the
`Mouse.trail` of its events. The other arguments are those of `decodePt`. -/
def decodeRecs (cellW cellH dpi : Nat) (band? : Option (Nat × Nat)) (recs : Array Rec) :
    Array Mouse := Id.run do
  let mut out : Array Mouse := #[]
  let mut trail : Array TrailPoint := #[]
  for r in recs do
    if r.kind == .joined then
      if trail.size < Mouse.trailMax then
        trail := trail.push { x := r.x.toNat * 100 / max dpi 1, y := r.y.toNat * 100 / max dpi 1,
                              timeMs := r.timeMs }
    else
      out := out ++ r.decode cellW cellH dpi band? trail
      trail := #[]
  return out

/-- True for a trackpad's scroll event that has a phase and no distance. For a handler that scrolls
by `Mouse.amount`, 0 is a whole step, so such an event goes only to a place that reads the
phase. -/
def isBare (m : Mouse) : Bool :=
  m.precise && m.amount == 0 &&
    (m.kind == .wheelUp || m.kind == .wheelDown || m.kind == .wheelLeft || m.kind == .wheelRight)

/-- The events without the bare scroll events (`isBare`) at a point where `fine` does not hold. -/
def dropBare (ms : Array Mouse) (fine : Nat × Nat → Bool := fun _ => false) : Array Mouse :=
  ms.filter fun m => !isBare m || m.pt.any fine

/-- Joins the timed drags of a script as the native view's queue joins motions: a drag with a time
and a point directly after another one of the same button and modifiers takes its place, and the
earlier place goes to the trail, at most `Mouse.trailMax`, the oldest kept. -/
def joinTimed (ms : Array Mouse) : Array Mouse :=
  ms.foldl (init := #[]) fun out m =>
    match out.back?, m.pt with
    | some p, some _ =>
      if m.kind == .drag && p.kind == .drag && m.timeMs != 0 && p.timeMs != 0 &&
          m.button == p.button && m.mods == p.mods then
        let trail := match p.pt with
          | some (x, y) => if p.trail.size < Mouse.trailMax then
              p.trail.push { x, y, timeMs := p.timeMs } else p.trail
          | none => p.trail
        out.pop.push { m with trail }
      else out.push m
    | _, _ => out.push m

end IdeilGui.Mouse
