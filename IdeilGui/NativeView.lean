/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Mouse
import IdeilGui.NativeKeys

/-!
# The native view

The calls of the native window and view of AppKit (`c/ideil_native_*.m`), the window and input of
the GUI. The view packs its events into the key words of `IdeilGui.Keys` and the mouse words of
`IdeilGui.Mouse`. It stamps the
arrival of each event with the time of the event itself (`NSEvent.timestamp`), on the clock of
`IO.monoNanosNow`. The key map is Lean data (`IdeilGui.NativeKeys`), which the window gets when it
opens.

The test program `ideil-native-test` links these calls; it also posts its test events
(`c/ideil_native_inject.m`, declared in `LeanTests/NativeView.lean`, so no module of the product
holds a test hook). The GUI uses the same window and view from C, behind the calls of
`IdeilGui.Native`. See `docs/design/native-view.md`.

## Main definitions

* `open?`: opens the window with the key map.
* `poll`: dispatches the events in the queue to the view.
* `keyWords`, `pointerWords`, `stamps`: the packed words and the arrival stamps after the last call;
  `mouseWords`, the short words of the pointer records.
* `state`: the size in device pixels, the scale, the focus, a close request and the resizes.
* `decodeImage`: decodes an image file with ImageIO.
-/

namespace IdeilGui.NativeView

/-- Opens the window: `w × h` points of content, the title, `hidden` for the window of the test
program (transparent, off every screen, the app never active), and the key map
(`NativeKeys.encode`). The result is `true` when the window is open. -/
@[extern "ideil_native_open_window"]
opaque openWindow (w h : UInt32) (title : @& String) (hidden : Bool) (keys : @& ByteArray) :
  IO Bool

/-- Opens the window with the key map of `NativeKeys`. -/
def open? (w h : Nat) (title : String) (hidden : Bool) : IO Bool :=
  openWindow w.toUInt32 h.toUInt32 title hidden NativeKeys.encode

/-- The event poll: every event in the queue goes to the window and its view. -/
@[extern "ideil_native_poll"] opaque poll : IO Unit

/-- The key and text words after the last call (`IdeilGui.Keys`), in the order of arrival. -/
@[extern "ideil_native_keys"] opaque keyWords : IO (Array UInt32)

/-- The words of the pointer records after the last call (`IdeilGui.Mouse`), in canvas pixels. -/
@[extern "ideil_native_mouse"] opaque pointerWords : IO (Array UInt32)

/-- The short words of the pointer records after the last call, grouped by kind: the button edges;
a drag of each held button without an edge, at the last place; the scroll events; a motion to the
last place. Each kind keeps its order. -/
def mouseWords : IO (Array UInt32) := do
  let recs := Mouse.records (← pointerWords)
  let edges := recs.filter (·.kind == .edge)
  let moves := recs.filter (·.kind == .motion)
  let mut out := edges.flatMap (·.words)
  if let some m := moves.back? then
    for b in [(0 : UInt32), 1, 2] do
      if (m.held >>> b) &&& 1 != 0 && !edges.any fun e => (e.hdr >>> 3) &&& 3 == b then
        out := out ++ #[m.hdr ||| b <<< 3, m.x, m.y]
  out := out ++ (recs.filter (·.kind == .scroll)).flatMap (·.words)
  if let some m := moves.back? then
    out := out ++ #[(m.hdr &&& 0xE0) ||| 29, m.x, m.y]
  return out

/-- The arrival stamps after the last call: the time of the first event (`0`: none) on the clock
of `IO.monoNanosNow`, the number of events and the number of scroll events. -/
@[extern "ideil_native_stamps"] opaque stamps : IO (Array UInt64)

/-- The uptime clock (`CLOCK_UPTIME_RAW`, the clock of AppKit's event times) read now, on the
clock of the arrival stamps (`IO.monoNanosNow`'s), in ns (`c/ideil_native_clock.c`). Any thread. -/
@[extern "ideil_native_uptime_on_trace"] opaque uptimeOnTrace : IO UInt64

/-- The raw state of the window: 8 values (see `State`). -/
@[extern "ideil_native_window_state"] opaque rawState : IO (Array UInt32)

/-- The state of the window. -/
structure State where
  /-- The width of the view in device pixels. -/
  width : Nat
  /-- The height of the view in device pixels. -/
  height : Nat
  /-- The backing scale in percent (100 or 200). -/
  scalePct : Nat
  /-- True when the window is the key window. -/
  focused : Bool
  /-- True when the user clicked the close button after the last read (the window stays open). -/
  closeAsked : Bool
  /-- True during a live resize. -/
  liveResize : Bool
  /-- The number of size changes of the window. -/
  resizes : Nat
  /-- True when some part of the window is on a screen. -/
  onScreen : Bool
  deriving Repr

/-- The state of the window, as `rawState` gives it. -/
def state : IO State := do
  let a ← rawState
  let v (i : Nat) : Nat := (a[i]?.getD 0).toNat
  return { width := v 0, height := v 1, scalePct := v 2, focused := v 3 != 0,
           closeAsked := v 4 != 0, liveResize := v 5 != 0, resizes := v 6, onScreen := v 7 != 0 }

/-- Sets the title of the window. -/
@[extern "ideil_native_set_title"] opaque setTitle (title : @& String) : IO Unit

/-- Sets the content of the window to `w × h` points (the minimum size holds). -/
@[extern "ideil_native_set_size"] opaque setSize (w h : UInt32) : IO Unit

/-- Closes the window. -/
@[extern "ideil_native_close_window"] opaque close : IO Unit

/-- The id of the keyboard layout in use (`com.apple.keylayout.US`). The text that a key brings,
and which keys are dead keys, come from it. -/
@[extern "ideil_native_layout"] opaque layout : IO String

/-- Decodes the bytes of an image file with ImageIO: `some (width, height, pixels)` with the pixels
in RGBA8 with straight alpha, or `none`. -/
@[extern "ideil_native_decode_image"]
opaque decodeImage (bytes : @& ByteArray) : IO (Option (UInt32 × UInt32 × ByteArray))

end IdeilGui.NativeView
