/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Term.ColorQuery

/-!
# Input decoding

A pure decoder from terminal input bytes to `InputEvent`s. The IO side gives it chunks. The decoder
keeps an incomplete sequence at the end in `pending`. When a read times out with no new bytes, it
sends that sequence as keys (for example, a bare `Esc`) (`Decoder.timeout`). A bracketed paste stays
open across short silences, until its end marker.

`InputEvent` carries what a terminal can send:

* keys with modifiers (xterm `CSI 1;<m>X` parameters, `CSI Z`, `ESC <char>` for Alt);
* SGR 1006 mouse reports;
* focus reports (DECSET 1004).

The `Event` of the shells (`Ideil.UI.Event`) adds resize, window close, clock tick and async
answers. `Event.ofInput` puts an input event into it. The API for keys only (`decodeOne`,
`decodeAll`, `Decoder.feed`, `decodeString`) stays, through `InputEvent.toKey?`.

The decoder also finds what the terminal sends back to the queries of IDEiL
(`Ideil.Term.ColorQuery`):

* a color answer: an OSC string, `ESC ]` and a digit, of at most `ColorQuery.maxBody` bytes up to
  BEL or ST;
* a device attributes answer (`CSI ? … c`, `CSI > … c`).

These never become events. When the query window is open, the decoder stores a color answer
(`Decoder.accept`). It drops all other answers. An OSC string without a terminator can still become
a color answer. If so, the decoder keeps it across a read timeout and does not send it as keys.
Thus, an answer split across reads never comes in as typed text. With `Decoder.hold` (the attributes
answer did not come yet), the decoder also keeps a bare `ESC ]`.

**String control sequences are never keys.** The decoder consumes each string control sequence
whole, for all first bytes and lengths, up to its terminator. These sequences are OSC `ESC ]`, DCS
`ESC P`, APC `ESC _`, PM `ESC ^` and SOS `ESC X`. The terminator is BEL, ST (`ESC \`), CAN or SUB.
In such a sequence, each other byte belongs to it: controls, `ESC` followed by anything but `\`, and
bytes above `0x7f`.

The decoder discards the bytes of the sequence when they come in (`Decoder.str?` keeps one flag, not
the bytes). Thus, a sequence without an end costs no memory. The sequence stays open across reads
and read timeouts until `stringQuietMs` of silence on stdin. Then the decoder drops it and starts
again. This is the same rule as for a bracketed paste that is not finished.

One ambiguity is left: a read timeout directly after an introducer with nothing after it. `ESC ]`,
`ESC P`, `ESC _`, `ESC ^` and `ESC X` alone are then the Alt chords that they also are. (The decoder
keeps `ESC ]` when an answer did not come yet, as above.)
-/

namespace Ideil.Term

open ColorQuery (Reply)

/-- A decoded key, without its modifiers (see `Mods`). -/
inductive Key where
  /-- A printable character. -/
  | char (c : Char)
  /-- Enter. -/
  | enter
  /-- Tab. -/
  | tab
  /-- Backspace. -/
  | backspace
  /-- Delete (forward delete). -/
  | delete
  /-- Cursor up. -/
  | up
  /-- Cursor down. -/
  | down
  /-- Cursor left. -/
  | left
  /-- Cursor right. -/
  | right
  /-- Home. -/
  | home
  /-- End. -/
  | endKey
  /-- Page up. -/
  | pageUp
  /-- Page down. -/
  | pageDown
  /-- Ctrl+Home (also what a Home with the Ctrl modifier folds into, see
  `InputEvent.toKey?`). -/
  | ctrlHome
  /-- Ctrl+End (also what an End with the Ctrl modifier folds into). -/
  | ctrlEnd
  /-- Insert (`CSI 2~`). -/
  | insert
  /-- Function key `F<n>`. -/
  | fn (n : Nat)
  /-- Ctrl and a lowercase letter (`'a'`..`'z'`), except Tab, Enter and Backspace (0x08), which have
  their own keys. Also `' '` (Ctrl-Space, 0x00), `']'` (0x1d), `'/'` (0x1f), `'\\'` (0x1c) and `'^'`
  (0x1e). -/
  | ctrl (c : Char)
  /-- Escape. -/
  | esc
  /-- A bracketed paste: the pasted text. -/
  | paste (text : String)
  /-- A sequence that decodes to no key. -/
  | unknown
deriving Repr, BEq, Inhabited

/-- The modifier keys held with a key or a mouse event. -/
structure Mods where
  /-- True if Shift was held. -/
  shift : Bool := false
  /-- True if Alt (Option) was held. -/
  alt   : Bool := false
  /-- True if Ctrl was held. -/
  ctrl  : Bool := false
  /-- GUI only: true if the Cmd key was held. `ctrl` is set for both, so the key map does not change
  (the terminal panel passes Cmd chords through). -/
  cmd   : Bool := false
deriving Repr, BEq, Inhabited

/-- The mouse button of a press, release or drag. -/
inductive MouseButton
  /-- The left button. -/
  | left
  /-- The middle button. -/
  | middle
  /-- The right button. -/
  | right
  /-- No button: wheel events. -/
  | none
deriving Repr, BEq, Inhabited

/-- What a mouse event is. -/
inductive MouseKind
  /-- A button went down. -/
  | press
  /-- A button went up. -/
  | release
  /-- The pointer moved with a button held. -/
  | drag
  /-- One wheel step up. -/
  | wheelUp
  /-- One wheel step down. -/
  | wheelDown
  /-- The horizontal wheel, to the left. In the GUI, this is the x-offset of the scroll event. In
  the terminal, it is SGR button 66. -/
  | wheelLeft
  /-- The horizontal wheel, right (terminal: SGR button 67). -/
  | wheelRight
  /-- (GUI) Two fingers of a trackpad moved apart or together (`Mouse.magnify`). -/
  | pinch
deriving Repr, BEq, Inhabited

/-- A place of the pointer on its way to an event. -/
structure TrailPoint where
  /-- Window points from the left. -/
  x : Nat
  /-- Window points from the top. -/
  y : Nat
  /-- The time of the system's event, in milliseconds on the clock of `Mouse.timeMs`. -/
  timeMs : Nat
deriving Repr, BEq, Inhabited

/-- Where a trackpad scroll or pinch stands. -/
inductive ScrollPhase
  /-- A mouse wheel, or not known. -/
  | none
  /-- The fingers began to move. -/
  | began
  /-- They move. -/
  | changed
  /-- They were lifted. -/
  | ended
  /-- The system goes on after they were lifted. -/
  | momentum
deriving Repr, BEq, Inhabited

/-- The most points of a `Mouse.trail`. -/
def Mouse.trailMax : Nat := 64

/-- A mouse event on the cell grid (plus, in the GUI, the pointer in window points). -/
structure Mouse where
  /-- What happened. -/
  kind : MouseKind
  /-- The button of the event. It is `MouseButton.none` for the wheel. -/
  button : MouseButton := .none
  /-- 0-based screen column. -/
  col : Nat
  /-- 0-based screen row. -/
  row : Nat
  /-- The modifier keys held. -/
  mods : Mods := {}
  /-- 1 is single, 2 is double and 3 is triple. The shell fills this in from timestamps, not the
  decoder. -/
  clicks : Nat := 1
  /-- (GUI) The pointer in window points, for the hit tests of the pixel chrome. It is `none` from
  the terminal and from scripted cell events, which keep the cell rules. -/
  pt : Option (Nat × Nat) := none
  /-- (GUI scripts) A named chrome target (`Ideil.UI.PxTargets`). The GUI shell sends the event at
  the center of that target (`pt`, and the cell that it stands for). Empty means no target. -/
  target : String := ""
  /-- (GUI) The size of a wheel event, in hundredths of a wheel step, as the OS gave it. This
  includes the precise deltas of a trackpad, and momentum. 0 means unknown (one step). -/
  amount : Nat := 0
  /-- (GUI) The other axis of a wheel event, in hundredths of a step. The same OS event also moved
  the axis that it does not scroll (only the larger axis scrolls). The wheel classifier reads it. 0
  means none. -/
  cross : Nat := 0
  /-- (GUI) The place of the pointer in its cell, in hundredths of the width of the cell (0 from the
  terminal and from scripted cells). A press in text rounds to the nearest glyph boundary. -/
  frac : Nat := 0
  /-- (GUI) The point is on a row that a list shows in part, under its last whole row. (The list is
  scrolled by part of a row, or its pane is taller than its whole rows.) `row` is the cell of the
  last whole row. The event is for the row this many rows after it (1 or 2, the `nextRow` of the hit
  map). It is 0 from the terminal and from scripted cells. -/
  nextRow : Nat := 0
  /-- (GUI) A wheel event that smooth scrolling posts for an eased notch (`Ideil.UI.RunSmooth`). The
  value is its distance in whole points, taken as it is (no classifier, no Option). The value 0
  means an event of the OS or of a script. -/
  easedPt : Nat := 0
  /-- (GUI) The time of the system's event, in milliseconds on the clock of `Ideil.UI.State.nowMs`.
  0 means not known. -/
  timeMs : Nat := 0
  /-- (GUI) The motions joined into this event, the oldest first, without this event's own place. At
  most `Mouse.trailMax`; the oldest are kept. -/
  trail : Array TrailPoint := #[]
  /-- (GUI) True for a trackpad or a wheel with exact distances. -/
  precise : Bool := false
  /-- (GUI) Where a trackpad scroll or pinch stands. -/
  phase : ScrollPhase := .none
  /-- (GUI) The horizontal part of a scroll with its sign, in hundredths of a point. The content
  moves right for a positive value. -/
  dx : Int := 0
  /-- (GUI) The vertical part of a scroll, as `dx`. The content moves down for a positive value. -/
  dy : Int := 0
  /-- (GUI) A pinch: the change of size in millionths, positive to enlarge. -/
  magnify : Int := 0
deriving Repr, BEq, Inhabited

/-- What the terminal's input decoder produces: a key with its modifiers, a mouse report or a
focus report. The shells' `Event` (`Ideil.UI.Event`) has a constructor of the same name and
arguments for each. -/
inductive InputEvent where
  /-- A key with its modifiers. -/
  | key (k : Key) (mods : Mods := {})
  /-- An SGR 1006 mouse report. -/
  | mouse (m : Mouse)
  /-- The DECSET 1004 focus report, `CSI I` or `CSI O` (never in the GUI). -/
  | focus (gained : Bool)
deriving Repr, BEq, Inhabited

/-- The key-only view of an input event: modifiers are dropped, except that Ctrl+Home/End
fold into the legacy `ctrlHome`/`ctrlEnd` keys. Mouse and focus reports give `none`. -/
def InputEvent.toKey? : InputEvent → Option Key
  | .key .home m => some (if m.ctrl then .ctrlHome else .home)
  | .key .endKey m => some (if m.ctrl then .ctrlEnd else .endKey)
  | .key k _ => some k
  | _ => none

namespace Input

/-- Decodes bytes as UTF-8, and replaces input that is not valid, byte by byte. -/
def utf8Lossy (bs : List UInt8) : String :=
  match String.fromUTF8? (ByteArray.mk bs.toArray) with
  | some s => s
  | none => String.ofList (bs.map fun b => if b < 0x80 then Char.ofNat b.toNat else '�')

/-- The outcome of the decode of one key (legacy API). -/
inductive Step where
  /-- A key was decoded. `rest` is what follows it. -/
  | key (k : Key) (rest : List UInt8)
  /-- The input ends in a sequence. More bytes are necessary. -/
  | incomplete

/-- The outcome of the decode of one event from the front of the input. `skip` consumed bytes that
mean nothing (for example, a mouse report that is not well formed). -/
inductive StepEv where
  /-- An event was decoded. `rest` is what follows it. -/
  | ev (e : InputEvent) (rest : List UInt8)
  /-- Bytes that mean nothing were consumed. `rest` is what follows. -/
  | skip (rest : List UInt8)
  /-- The answer of the terminal to a query was consumed. `rest` is what follows. -/
  | reply (r : Reply) (rest : List UInt8)
  /-- The input ends in a sequence. More bytes are necessary. -/
  | incomplete
  /-- The input ends in a string control sequence. Each byte of it was consumed and discarded. `esc`
  is true when its last byte was an `ESC` (the first half of ST). -/
  | str (esc : Bool)

private def isParam (b : UInt8) : Bool := b ≥ 0x20 && b ≤ 0x3f
private def isFinal (b : UInt8) : Bool := b ≥ 0x40 && b ≤ 0x7e

/-- Split a CSI body into (parameter bytes, final byte, rest). -/
private def splitCsi : List UInt8 → List UInt8 → Option (List UInt8 × UInt8 × List UInt8)
  | acc, b :: rest =>
    if isFinal b then some (acc.reverse, b, rest)
    else if isParam b then splitCsi (b :: acc) rest
    else some (acc.reverse, b, rest)  -- malformed: treat b as final
  | _, [] => none

/-- Finds `ESC [ 2 0 1 ~`. Returns the content and the rest after the marker. -/
private def findPasteEnd : List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | acc, 0x1b :: 0x5b :: 0x32 :: 0x30 :: 0x31 :: 0x7e :: rest => some (acc.reverse, rest)
  | acc, b :: rest => findPasteEnd (b :: acc) rest
  | _, [] => none

/-- xterm modifier parameter `m` (1 + bitmask: 1 shift, 2 alt, 4 ctrl). -/
def modsOfParam (m : Nat) : Mods :=
  let b := m - 1
  { shift := b % 2 == 1, alt := (b / 2) % 2 == 1, ctrl := (b / 4) % 2 == 1 }

/-- SGR 1006 mouse report `CSI < b ; x ; y (M|m)`. -/
def sgrMouse (params : String) (final : Char) : Option Mouse :=
  match (String.ofList (params.toList.drop 1)).splitOn ";" |>.map String.toNat? with
  | [some b, some x, some y] =>
    let mods : Mods := { shift := b &&& 4 != 0, alt := b &&& 8 != 0, ctrl := b &&& 16 != 0 }
    let button : MouseButton := match b &&& 3 with
      | 0 => .left | 1 => .middle | 2 => .right | _ => .none
    let kind : MouseKind :=
      if b &&& 64 != 0 then
        -- buttons 64 / 65 are the vertical wheel, 66 / 67 the horizontal one
        (match b &&& 3 with
          | 0 => .wheelUp | 1 => .wheelDown | 2 => .wheelLeft | _ => .wheelRight)
      else if final == 'm' then .release
      else if b &&& 32 != 0 then .drag
      else .press
    let button := if b &&& 64 != 0 then .none else button
    some { kind, button, col := x - 1, row := y - 1, mods }
  | _ => none

private def csiEvent (params : String) (final : Char) : Option InputEvent :=
  if params.startsWith "<" then
    if final == 'M' || final == 'm' then (sgrMouse params final).map .mouse else none
  else
  let ps := params.splitOn ";"
  let p0 := (ps.headD "").toNat?.getD 1
  let mods := modsOfParam ((ps.getD 1 "").toNat?.getD 1)
  let k (key : Key) := some (InputEvent.key key mods)
  let ks (key : Key) := some (InputEvent.key key { mods with shift := true })
  match final with
  | 'A' => k .up | 'B' => k .down | 'C' => k .right | 'D' => k .left
  | 'H' => k .home | 'F' => k .endKey
  | 'P' => k (.fn 1) | 'Q' => k (.fn 2) | 'R' => k (.fn 3) | 'S' => k (.fn 4)
  | 'Z' => some (.key .tab { mods with shift := true })
  | 'I' => if params.isEmpty then some (.focus true) else none
  | 'O' => if params.isEmpty then some (.focus false) else none
  | '~' =>
    match p0 with
    | 1 | 7 => k .home
    | 2 => k .insert
    | 4 | 8 => k .endKey
    | 3 => k .delete
    | 5 => k .pageUp
    | 6 => k .pageDown
    | 11 => k (.fn 1) | 12 => k (.fn 2) | 13 => k (.fn 3) | 14 => k (.fn 4) | 15 => k (.fn 5)
    | 17 => k (.fn 6) | 18 => k (.fn 7) | 19 => k (.fn 8) | 20 => k (.fn 9) | 21 => k (.fn 10)
    | 23 => k (.fn 11) | 24 => k (.fn 12)
    -- VT220 F13..F20 numbering, which Terminal.app's default profile sends for Shift-F5..F12
    -- (measured: 25 26 28 29 31 32 33 34; its Shift-F1..F4 send nothing)
    | 25 => ks (.fn 5) | 26 => ks (.fn 6) | 28 => ks (.fn 7) | 29 => ks (.fn 8)
    | 31 => ks (.fn 9) | 32 => ks (.fn 10) | 33 => ks (.fn 11) | 34 => ks (.fn 12)
    | _ => some (.key .unknown)
  | _ => some (.key .unknown)

private def ss3Key (b : UInt8) : Key :=
  match Char.ofNat b.toNat with
  | 'A' => .up | 'B' => .down | 'C' => .right | 'D' => .left
  | 'H' => .home | 'F' => .endKey
  | 'P' => .fn 1 | 'Q' => .fn 2 | 'R' => .fn 3 | 'S' => .fn 4
  | 'M' => .enter
  | _ => .unknown

/-- Length of a UTF-8 sequence from its lead byte (1 for invalid leads). -/
private def utf8Len (b : UInt8) : Nat :=
  if b < 0x80 then 1 else if b &&& 0xe0 == 0xc0 then 2
  else if b &&& 0xf0 == 0xe0 then 3 else if b &&& 0xf8 == 0xf0 then 4 else 1

/-- True if `b` ends a string control sequence by itself: BEL, CAN or SUB. -/
def endsString (b : UInt8) : Bool := b == 0x07 || b == 0x18 || b == 0x1a

/-- True if `b` is the second byte of a string control sequence's introducer (after `ESC`): `]`
(OSC), `P` (DCS), `X` (SOS), `^` (PM) or `_` (APC). -/
def isStringIntro (b : UInt8) : Bool :=
  b == 0x5d || b == 0x50 || b == 0x58 || b == 0x5e || b == 0x5f

/-- Skips the body of a string control sequence. `bs` is what follows the bytes that were already
skipped (`esc`: the last of those was an `ESC`). The result is one of these:

* `.inl rest`: the input after its terminator (BEL, CAN, SUB, or ST, `ESC \`, which can be split
  across reads);
* `.inr esc'`: the input ended first (`esc'`: it ends with an `ESC`).

The function keeps nothing. -/
def skipString : Bool → List UInt8 → List UInt8 ⊕ Bool
  | true, 0x5c :: rest => .inl rest
  | _, b :: rest => if endsString b then .inl rest else skipString (b == 0x1b) rest
  | esc, [] => .inr esc

/-- The bytes of an OSC string after `ESC ]`, up to its terminator. The function reads at most
`ColorQuery.maxBody + 1` bytes. The terminator is one of these:

* BEL or ST (`ESC \`);
* the first byte that cannot be in a color answer. That is a control, DEL, a byte above `0x7f`, or
  an `ESC` not followed by `\`. The function skips the rest of the string from there (`skipString`).

The result is `none` when the input ends in the string. If not, the function returns the body, a
flag that is true if the string is terminated, and the rest. -/
private def scanOsc : List UInt8 → List UInt8 → Option (List UInt8 × Bool × List UInt8)
  | acc, 0x07 :: rest => some (acc.reverse, true, rest)
  | acc, 0x1b :: 0x5c :: rest => some (acc.reverse, true, rest)
  | _, [0x1b] => none
  | acc, b :: rest =>
    if b < 0x20 || b ≥ 0x7f || acc.length > ColorQuery.maxBody then
      some (acc.reverse, false, b :: rest)
    else scanOsc (b :: acc) rest
  | _, [] => none

/-- True if a CSI body can still become a device attributes answer. That is, it is empty, or it is
`?` or `>` followed by digits and `;`. -/
private def isAttrsPrefix : List UInt8 → Bool
  | b :: rest => (b == 0x3f || b == 0x3e) && rest.all fun c => (c ≥ 0x30 && c ≤ 0x39) || c == 0x3b
  | [] => true

/-- The rest of a string control sequence whose body (after its introducer) is `body`. The function
drops it up to its terminator (`skipString`), or gives `str` when the input ends in it. -/
private def stringStep (body : List UInt8) : StepEv :=
  match skipString false body with
  | .inl rest => .reply .dropped rest
  | .inr esc => .str esc

/-- Decodes an OSC string, that is, `ESC ]` followed by a digit (`body` starts after the `]`). A
terminated color answer is a `reply`. The function drops all other strings whole, up to their
terminator (`stringStep`).

When the input ends in the string, the result is `incomplete` if the string can still become a color
answer. This is also true with `force`, so the decoder never sends a split answer as keys. If not,
the result is `str`. -/
private def oscStep (body : List UInt8) : StepEv :=
  match scanOsc [] body with
  | some (b, true, rest) => .reply (ColorQuery.reply b) rest
  | some (_, false, rest) => stringStep rest
  | none =>
    if ColorQuery.isPrefix (body.filter (· != 0x1b)) then .incomplete
    else .str (body.getLast? == some 0x1b)

/-- Decodes one event. With `force`, the function never reports `incomplete` (timeout flush). There
are two exceptions. One is an OSC string that is not finished and can still become a color answer.
The other is a bare `ESC ]` with `hold`. A string control sequence gives `str` when the input ends
in it (see the module doc). -/
def decodeOneEv (force : Bool) (bs : List UInt8) (hold : Bool := false) : StepEv :=
  match bs with
  | [] => .incomplete
  | 0x1b :: rest =>
    match rest with
    | [] => if force then .ev (.key .esc) [] else .incomplete
    -- the terminal's answer to an OSC query (a digit after `ESC ]`); a bare `ESC ]` waits for
    -- the next byte, so that an answer split right after it is still recognised
    | [0x5d] => if force && !hold then .ev (.key (.char ']') { alt := true }) [] else .incomplete
    | 0x5d :: b :: body =>
      if b ≥ 0x30 && b ≤ 0x39 then oscStep (b :: body) else stringStep (b :: body)
    | 0x5b :: body =>
      match splitCsi [] body with
      | none =>
        -- with `hold`, an unfinished attributes answer (`?` or `>`, then digits and `;`)
        if force && !(hold && isAttrsPrefix body) then .ev (.key .esc) rest else .incomplete
      | some (ps, fin, after) =>
        let params := utf8Lossy ps
        if params == "200" && fin == 0x7e then
          match findPasteEnd [] after with
          | some (content, after') => .ev (.key (.paste (utf8Lossy content))) after'
          | none => if force then .ev (.key (.paste (utf8Lossy after))) [] else .incomplete
        -- a device attributes answer to IDEiL's query
        else if fin == 0x63 && (params.startsWith "?" || params.startsWith ">") then
          .reply .attrs after
        else match csiEvent params (Char.ofNat fin.toNat) with
          | some e => .ev e after
          | none => .skip after
    | 0x4f :: b :: after => .ev (.key (ss3Key b)) after
    | [0x4f] => if force then .ev (.key .esc) rest else .incomplete
    -- Alt+printable arrives as ESC + char (the pty harness pauses after a bare Esc)
    -- Alt-Backspace and Alt-Enter
    | 0x7f :: after => .ev (.key .backspace { alt := true }) after
    | 0x0d :: after => .ev (.key .enter { alt := true }) after
    | b :: after =>
      let alt := InputEvent.key (.char (Char.ofNat b.toNat)) { alt := true }
      -- the other string control sequences (DCS, SOS, PM, APC); alone at a timeout, the Alt chord
      if isStringIntro b then
        if !after.isEmpty then stringStep after else if force then .ev alt [] else .incomplete
      else if b ≥ 0x20 && b ≤ 0x7e then .ev alt after
      else .ev (.key .esc) rest
  | b :: rest =>
    if b == 0x0d || b == 0x0a then .ev (.key .enter) rest
    else if b == 0x09 then .ev (.key .tab) rest
    -- 0x08 is what many terminals send for Backspace / Ctrl-Backspace; Ctrl-H is not a key of its
    -- own in the terminal
    else if b == 0x7f || b == 0x08 then .ev (.key .backspace) rest
    -- Ctrl-Space, Ctrl-], Ctrl-/ (also Ctrl-- and Ctrl-_)
    else if b == 0x00 then .ev (.key (.ctrl ' ')) rest
    else if b == 0x1d then .ev (.key (.ctrl ']')) rest
    else if b == 0x1f then .ev (.key (.ctrl '/')) rest
    else if b == 0x1c then .ev (.key (.ctrl '\\')) rest
    else if b == 0x1e then .ev (.key (.ctrl '^')) rest
    else if b ≥ 0x01 && b ≤ 0x1a then .ev (.key (.ctrl (Char.ofNat (b.toNat + 0x60)))) rest
    else if b < 0x20 then .ev (.key .unknown) rest
    else
      let n := utf8Len b
      let all := b :: rest
      if all.length < n then
        if force then .ev (.key .unknown) rest else .incomplete
      else
        match String.fromUTF8? (ByteArray.mk (all.take n).toArray) with
        | some s => .ev (.key (.char (s.toList.headD '�'))) (all.drop n)
        | none => .ev (.key .unknown) rest

/-- Decodes as many events as possible. Returns these values:

* the events;
* the answers of the terminal;
* the tail that is not decoded;
* `some esc` when the input ends in a string control sequence (`StepEv.str`). The tail is then
  empty.

`hold` is as for `decodeOneEv`. -/
def decodeAllSt (force : Bool) (bs : List UInt8) (hold : Bool := false) :
    Array InputEvent × Array Reply × List UInt8 × Option Bool := Id.run do
  let mut evs := #[]
  let mut reps := #[]
  let mut cur := bs
  -- every step consumes at least one byte, so `bs.length + 1` steps suffice
  for _ in [0:bs.length + 1] do
    if cur.isEmpty then break
    match decodeOneEv force cur hold with
    | .ev e rest => evs := evs.push e; cur := rest
    | .skip rest => cur := rest
    | .reply r rest => reps := reps.push r; cur := rest
    | .incomplete => break
    | .str esc => return (evs, reps, [], some esc)
  return (evs, reps, cur, none)

/-- Decodes as many events as possible. Returns the events, the answers of the terminal and the tail
that is not decoded (`hold` is as for `decodeOneEv`). The function consumes a string control
sequence without a terminator at the end (`decodeAllSt`). -/
def decodeAllRep (force : Bool) (bs : List UInt8) (hold : Bool := false) :
    Array InputEvent × Array Reply × List UInt8 :=
  let (evs, reps, rest, _) := decodeAllSt force bs hold
  (evs, reps, rest)

/-- Decodes as many events as possible. Returns the events and the tail that is not decoded (the
function consumes the answers of the terminal and does not return them). -/
def decodeAllEv (force : Bool) (bs : List UInt8) : Array InputEvent × List UInt8 :=
  let (evs, _, rest) := decodeAllRep force bs
  (evs, rest)

/-- Decode one key (legacy API): events without a key view are reported as `unknown`. -/
def decodeOne (force : Bool) (bs : List UInt8) : Step :=
  match decodeOneEv force bs with
  | .ev e rest => .key (e.toKey?.getD .unknown) rest
  | .skip rest | .reply _ rest => .key .unknown rest
  | .str _ => .key .unknown []
  | .incomplete => .incomplete

/-- Decodes as many keys as possible. Returns the keys and the tail that is not decoded. -/
def decodeAll (force : Bool) (bs : List UInt8) : Array Key × List UInt8 :=
  let (evs, rest) := decodeAllEv force bs
  (evs.filterMap InputEvent.toKey?, rest)

/-- Decoder state held by the main loop. -/
structure Decoder where
  /-- The undecoded tail: an incomplete trailing sequence, kept until more bytes arrive or a read
  times out. -/
  pending : List UInt8 := []
  /-- In a bracketed paste whose end marker did not come yet, the bytes after `ESC [ 2 0 0 ~` up to
  now. The decoder keeps them as a `ByteArray` and scans only the new chunk for the end. A new
  decode of the whole pending `List` on each chunk makes a 2 MB paste quadratic. -/
  paste? : Option ByteArray := none
  /-- True if the decoder stores color answers (the query window is open). -/
  accept : Bool := false
  /-- True if the attributes answer of the terminal did not come yet. Then the decoder keeps a bare
  `ESC ]` across a read timeout, because it can be the start of a color answer. -/
  hold : Bool := false
  /-- True if a device attributes answer came in. -/
  answered : Bool := false
  /-- The colors that the terminal answered when `accept` was on. -/
  colors : ColorQuery.Store := {}
  /-- With `hold`, the last read timeout sent a bare `ESC` as the Esc key. The next read can start
  with `]` or `[`. Then it can be the rest of an answer that was split directly after its `ESC`. -/
  escFlushed : Bool := false
  /-- True if `pending` starts with an `ESC` that was already sent as the Esc key (`escFlushed`). It
  only completes an answer of the terminal. The decoder drops it if the bytes are something else. -/
  virtEsc : Bool := false
  /-- In a string control sequence whose terminator did not come yet (see the module doc), this is
  `some esc`. `esc` is true when the last byte was an `ESC` (the first half of ST). The decoder does
  not keep the bytes. -/
  str? : Option Bool := none
deriving Inhabited

/-- The decoder after the answers `rs` of the terminal. The decoder stores color answers when
`accept` is on, and records an attributes answer (and ends `hold`). Dropped strings change nothing.
-/
def Decoder.withReplies (d : Decoder) (rs : Array Reply) : Decoder :=
  rs.foldl (init := d) fun d r =>
    match r with
    | .color i w => if d.accept then { d with colors := d.colors.set i w } else d
    | .attrs => { d with answered := true, hold := false }
    | .dropped => d

private def pasteStart : List UInt8 := [0x1b, 0x5b, 0x32, 0x30, 0x30, 0x7e]
private def pasteEndMark : ByteArray := ⟨#[0x1b, 0x5b, 0x32, 0x30, 0x31, 0x7e]⟩

/-- The first index ≥ `from` where `pasteEndMark` starts in `b`. -/
private def findMark (b : ByteArray) (start : Nat) : Option Nat := Id.run do
  let n := pasteEndMark.size
  if b.size < n then return none
  for i in [start:b.size - n + 1] do
    if b[i]! == 0x1b && (List.range n).all (fun j => b[i + j]! == pasteEndMark[j]!) then
      return some i
  return none

/-- True if bytes read directly after a flushed `ESC` can be the rest of an answer of the terminal.
These bytes are `]` and a digit, `[` and `?` or `>`, or a `]` or `[` alone. -/
private def startsAnswer : List UInt8 → Bool
  | 0x5d :: b :: _ => b ≥ 0x30 && b ≤ 0x39
  | 0x5b :: b :: _ => b == 0x3f || b == 0x3e
  | [0x5d] | [0x5b] => true
  | _ => false

/-- Gives a chunk read from stdin to the decoder. An empty chunk means that the read timed out,
which sends a partial sequence (for example, a bare `Esc`). In a string control sequence, an empty
chunk drops the sequence. (`Decoder.timeout` sends an empty chunk only after `stringQuietMs` of
silence.) -/
partial def Decoder.feedEvents (d : Decoder) (chunk : ByteArray) : Decoder × Array InputEvent :=
  match d.str? with
  | some esc =>
    if chunk.isEmpty then ({ d with str? := none }, #[]) else
    match skipString esc chunk.toList with
    | .inr esc' => ({ d with str? := some esc' }, #[])
    | .inl rest =>
      let d := { d with str? := none }
      if rest.isEmpty then (d, #[]) else d.feedEvents (ByteArray.mk rest.toArray)
  | none =>
  match d.paste? with
  | some buf =>
    if chunk.isEmpty then
      -- a timeout flushes the paste received so far
      ({ d with paste? := none, pending := [] }, #[.key (.paste (utf8Lossy buf.toList))])
    else
      let start := buf.size - min buf.size (pasteEndMark.size - 1)
      let buf := buf ++ chunk
      match findMark buf start with
      | none => ({ d with paste? := some buf }, #[])
      | some i =>
        let ev : InputEvent := .key (.paste (utf8Lossy (buf.extract 0 i).toList))
        let rest := buf.extract (i + pasteEndMark.size) buf.size
        let (d', es) := { d with paste? := none, pending := [] }.feedEvents rest
        (d', #[ev] ++ es)
  | none =>
  let force := chunk.isEmpty
  let bs := d.pending ++ chunk.toList
  -- the rest of an answer split right after its `ESC`, which a read timeout flushed as Esc: it
  -- is decoded behind a virtual `ESC` that completes an answer only and is dropped otherwise
  let wasVirt := d.virtEsc
  let virt := wasVirt || (!force && d.escFlushed && d.pending.isEmpty && startsAnswer bs)
  let d := { d with escFlushed := false, virtEsc := false, pending := [] }
  let (d, bs, held) := if !virt then (d, bs, false) else
    let vs := if wasVirt then bs else 0x1b :: bs
    match decodeOneEv force vs (d.hold && vs.length > 2) with
    | .reply .dropped _ => (d, vs.drop 1, false)
    | .reply r rest => (d.withReplies #[r], rest, false)
    | .incomplete => ({ d with pending := vs, virtEsc := true }, [], true)
    | .str esc => ({ d with str? := some esc }, [], true)
    | _ => (d, vs.drop 1, false)
  if held || bs.isEmpty then (d, #[]) else
  let (es, rs, rest, str?) := decodeAllSt force bs d.hold
  if str?.isSome then ({ d.withReplies rs with pending := [], str? }, es) else
  if force then
    -- a bare `ESC` flushed as Esc while an answer is outstanding
    let flushedEsc := d.hold && bs.getLast? == some 0x1b && es.back? == some (.key .esc)
    ({ d.withReplies rs with pending := rest, escFlushed := flushedEsc }, es)
  else
    let d := d.withReplies rs
    -- an unfinished paste: switch to the `ByteArray` accumulator
    if rest.take pasteStart.length == pasteStart then
      ({ d with paste? := some (ByteArray.mk (rest.drop pasteStart.length).toArray) }, es)
    else ({ d with pending := rest }, es)

/-- Key-only `feedEvents`. -/
def Decoder.feed (d : Decoder) (chunk : ByteArray) : Decoder × Array Key :=
  let (d, es) := d.feedEvents chunk
  (d, es.filterMap InputEvent.toKey?)

/-- How long stdin can stay silent in a bracketed paste before the decoder sends the paste up to
that point and leaves the paste (ms). The time is long enough that a writer that pauses in the
middle of a paste still sends one paste. Such a writer is a terminal, or a process that gets too
little processor time. -/
def pasteQuietMs : Nat := 5000

/-- How long (ms) stdin can stay silent in a string control sequence before the decoder drops it and
starts again. This also applies to a color answer that is not finished. This is the same rule and
number as for the paste (`pasteQuietMs`), for the same reason. A terminal or a process that gets too
little processor time can pause in the middle of a long reply. The rest must not come in as typed
keys. A broken sender that never ends a string costs this much silence before typed keys work again.
-/
def stringQuietMs : Nat := pasteQuietMs

/-- True if `pending` holds an OSC string that is not finished and can still become a color answer.
The decoder keeps it across short silences (`oscStep`). -/
private def Decoder.oscPending (d : Decoder) : Bool :=
  match d.pending with
  | 0x1b :: 0x5d :: b :: _ => b ≥ 0x30 && b ≤ 0x39
  | _ => false

/-- A read timeout after `silentMs` of silence on stdin (the tick of the main loop). This is
`feedEvents` with an empty chunk, which sends a pending bare `Esc` or a partial sequence. There are
two exceptions:

* a bracketed paste whose end marker did not come yet stays open until `pasteQuietMs` of silence;
* a string control sequence (or a color answer that is not finished) stays open until
  `stringQuietMs`. After that, the decoder drops it.

If a paste ended at the first timeout, the rest of a paste that paused for a moment came in as typed
keys. That is slow for a large paste, and it is not the pasted text, because typed keys expand
abbreviations and close brackets. -/
def Decoder.timeout (d : Decoder) (silentMs : Nat) : Decoder × Array InputEvent :=
  if d.paste?.isSome && silentMs < pasteQuietMs then (d, #[])
  else if d.str?.isSome && silentMs < stringQuietMs then (d, #[])
  else if d.oscPending && silentMs ≥ stringQuietMs then
    ({ d with pending := [], virtEsc := false }, #[])
  else d.feedEvents .empty

/-- Convenience for tests: decode a string's UTF-8 bytes completely. -/
def decodeString (s : String) : Array Key :=
  (decodeAll true s.toUTF8.toList).1

/-- Same, as events. -/
def decodeStringEv (s : String) : Array InputEvent :=
  (decodeAllEv true s.toUTF8.toList).1

end Input

end Ideil.Term
