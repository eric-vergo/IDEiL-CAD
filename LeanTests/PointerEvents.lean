/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Loop
import IdeilGui.Script
import IdeilGui.Stub
import LeanTests.CadView
import LeanTests.PixelChrome

/-!
# The pointer's events from the native records to the reducer

The stub backend plays recorded records of the native view's queue (`Stub.Rec.recsRef`), and
`IdeilGui.readInput` gives the events that the reducer gets. The records themselves come from the
hidden window in `LeanTests/NativeView.lean`.

1. A stroke that fits into one poll: press, five motions and release keep order, places and times.
2. A trackpad scroll with its phases and momentum; Shift with a wheel whose axes the system
   swapped; Ctrl and Cmd apart; a pinch.
3. Over text, one motion a cell, and no event for fingers that are only lifted. Over the picture of
   a CAD view, each motion and the lifted fingers.
4. The old fields: each record gives the kind, button, place, modifiers and size that its short
   words decode to.
5. The script steps `scroll`, `pinch` and `stroke`, and the modifiers of `mouse` steps.
-/

namespace LeanTests.PointerEvents

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open IdeilGui.Mouse (Rec)
open LeanTests.Support (Check)

/-- The mouse events among `evs`. -/
def mice (evs : Array Event) : Array Mouse :=
  evs.filterMap fun | .mouse m => some m | _ => none

/-- The events that reach the reducer from the records `rs`, in one frame of the shell `sh`. -/
def played (r : Stub.Rec) (b : Backend) (sh : Shell) (rs : Array Rec) :
    IO (Shell × Array Mouse) := do
  r.recsRef.set rs
  let (sh, evs) ← readInput b sh
  return (sh, mice evs)

/-- A record at the window point (`x`, `y`) of a display with two pixels a point. -/
def at2 (r : Rec) (x y : Nat) : Rec := { r with x := (2 * x).toUInt32, y := (2 * y).toUInt32 }

/-- A header: kind, button, Shift. -/
def head (kind button : UInt32) (shift : Bool := false) (size : UInt32 := 0) : UInt32 :=
  kind + 8 * button + (if shift then 32 else 0) + 256 * size

/-- The first point of the window, on a grid of 20 points, for which `p` holds. -/
def findPt (p : Nat × Nat → Bool) : Option (Nat × Nat) :=
  (List.range (72 * 45)).findSome? fun i =>
    let q := (20 * (i % 72), 20 * (i / 72))
    if p q then some q else none

/-- Parts 1, 2 and 4: records as events. -/
def decoded (check : Check) : IO Unit := do
  let o : Rec := { kind := .edge, x := 0, y := 0 }
  let shift : Mods := { shift := true }
  -- 1. a stroke of the middle button with Shift, all in one poll
  let j (x y t : Nat) : Rec :=
    at2 { o with kind := .joined, held := 4, mods := shift, timeMs := t } x y
  let stroke : Array Rec :=
    #[at2 { o with hdr := head 0 2 true, held := 4, mods := shift, timeMs := 1000 } 300 200,
      j 310 200 1002, j 320 205 1004, j 330 210 1006, j 340 215 1008,
      at2 { o with kind := .motion, hdr := head 2 0 true, held := 4, mods := shift,
                   timeMs := 1010 } 350 220,
      at2 { o with hdr := head 1 2 true, mods := shift, timeMs := 1011 } 350 220]
  let ms := Mouse.decodeRecs 14 36 200 none stroke
  check "stroke: press, one drag with the places on its way, release, each with its time"
    (ms.map (fun m => (m.kind, m.button, m.mods, m.pt, m.timeMs, m.trail.size)) ==
      #[(.press, .middle, shift, some (300, 200), 1000, 0),
        (.drag, .middle, shift, some (350, 220), 1010, 4),
        (.release, .middle, shift, some (350, 220), 1011, 0)]) s!"{repr ms}"
  check "stroke: the places on the way, the oldest first"
    ((ms[1]?.map (·.trail)) == some #[{ x := 310, y := 200, timeMs := 1002 },
      { x := 320, y := 205, timeMs := 1004 }, { x := 330, y := 210, timeMs := 1006 },
      { x := 340, y := 215, timeMs := 1008 }]) s!"{repr (ms[1]?.map (·.trail))}"
  let both := Mouse.decodeRecs 14 36 200 none
    #[at2 { o with kind := .motion, hdr := head 2 0, held := 5 } 10 10]
  check "drag: one event for each button held" (both.map (·.button) == #[.left, .middle]) ""
  -- 2. scrolls and pinches
  let sc (ph : Nat) (dx dy : Int) (hdr hdrH : UInt32) : Rec :=
    at2 { o with kind := .scroll, phase := ph, precise := true, dx, dy, hdr, hdrH } 100 100
  let ms := Mouse.decodeRecs 14 36 200 none
    #[sc 1 300 (-700) (head 4 3 false 70) (head 6 3 false 30 ||| Mouse.pairBit),
      sc 2 0 (-1200) (head 4 3 false 120) 0, sc 3 0 0 0 0, sc 4 0 (-500) (head 4 3 false 50) 0]
  check "trackpad: phases, momentum, both signed distances; the larger axis scrolls text"
    (ms.map (fun m => (m.kind, m.amount, m.cross, m.precise, m.phase, m.dx, m.dy)) ==
      #[(.wheelDown, 70, 30, true, .began, 300, -700),
        (.wheelDown, 120, 0, true, .changed, 0, -1200),
        (.wheelDown, 0, 0, true, .ended, 0, 0), (.wheelDown, 50, 0, true, .momentum, 0, -500)])
    s!"{repr ms}"
  let ms := Mouse.decodeRecs 14 36 200 none
    #[at2 { o with kind := .scroll, dx := -1000, mods := shift, hdrH := head 7 3 true 100 } 100 100]
  check "wheel: a notch with Shift on the horizontal axis keeps Shift, its sign and no phase"
    (ms.map (fun m => (m.kind, m.amount, m.mods, m.precise, m.phase, m.dx, m.dy)) ==
      #[(.wheelRight, 100, shift, false, .none, -1000, 0)]) s!"{repr ms}"
  let ms := Mouse.decodeRecs 14 36 200 none
    #[at2 { o with kind := .pinch, phase := 2, precise := true, magnify := -12500 } 150 160]
  check "pinch: its place, its signed change, its phase"
    (ms.map (fun m => (m.kind, m.button, m.pt, m.magnify, m.phase, m.amount)) ==
      #[(.pinch, .none, some (150, 160), -12500, .changed, 0)]) s!"{repr ms}"
  -- the words as the C side lays them out
  let w (type held : UInt32) (lo hi dy : UInt32) : Array UInt32 :=
    #[type + 0x40 + 0x100 + 0x200 * held + 0x1000, 5, 6, 7, 8, lo, hi, 1, dy, 0xFFFFFFFF]
  check "words: every field at its place; a short or unknown record is left out"
    (Mouse.records (w 2 3 7 1 0xFFFFFF9C ++ w 7 0 0 0 0 ++ #[0, 0, 0]) ==
      #[{ kind := .scroll, precise := true, held := 3, hdr := 5, x := 6, y := 7, hdrH := 8,
          mods := { shift := true, ctrl := true, cmd := true }, timeMs := 2 ^ 32 + 7, dx := 1,
          dy := -100, magnify := -1 }]) ""
  -- 4. the old fields of an event are those of its short words
  let old (m : Mouse) := (m.kind, m.button, m.col, m.row, m.mods.shift, m.mods.ctrl, m.mods.alt,
    m.pt, m.amount, m.cross)
  check "old fields: a record decodes to what its short words decode to"
    (stroke.all fun r => (r.decode 14 36 200 (some (1690, 46))).map old ==
      (Mouse.decodePt 14 36 200 (some (1690, 46)) r.words).map old) ""

/-- Part 3: what the reducer gets over text and over the picture of a CAD view. -/
def delivered (check : Check) : IO Unit := do
  let (r, b) ← PixelChrome.pxShell 1440 900
  let text := PixelChrome.guiDocs 1440 900 #["/w/a.lean"]
  let o : Rec := { kind := .motion, x := 0, y := 0 }
  let moves (x y : Nat) : Array Rec := (Array.range 4).flatMap fun i =>
    -- a scroll event of no size between two motions keeps them apart
    #[at2 { o with hdr := head 5 3 } (x + i) y,
      at2 { o with kind := .scroll, precise := true, phase := 3 } (x + i) y]
  let at_ (s : State) (pt : Nat × Nat) : IO (Array Mouse) := do
    let some sh ← step b {} { st := s } | check "shell" false ""; return #[]
    return (← played r b sh (moves pt.1 pt.2)).2
  let (tx, ty) := (700, 400)
  check "text: every point is a cell's" (!text.finePointer (tx, ty)) ""
  let ms ← at_ text (tx, ty)
  check "text: motion inside one cell comes once or twice, and lifted fingers scroll nothing"
    (ms.size ≥ 1 && ms.size ≤ 2 && ms.all (·.kind == .drag)) s!"{repr (ms.map (·.kind))}"
  let cad := ((LeanTests.CadView.start "open LeanKernel Solid\n\n#cad plate\n").openCadView true).1
  let some pt := findPt fun q => (List.range 4).all fun i => cad.finePointer (q.1 + i, q.2)
    | check "cad: the picture has a point" false ""; return
  let ms ← at_ cad pt
  check "cad: each motion inside one cell arrives, and the end of each scroll"
    (ms.map (fun m => (m.kind, m.pt)) == (Array.range 4).flatMap fun i =>
      #[(.drag, some (pt.1 + i, pt.2)), (.wheelDown, some (pt.1 + i, pt.2))]) s!"{repr ms}"

/-- Part 5: the script steps. -/
def scripted (check : Check) : IO Unit := do
  let input (line : String) : Array Mouse := match Script.parse line with
    | .ok #[.input evs] => mice evs
    | _ => #[]
  let ms := input "scroll 3 4 5 -12 began +shift"
  check "script: scroll in points with a phase and Shift"
    (ms.map (fun m => (m.kind, m.col, m.row, m.amount, m.cross, m.precise, m.phase, m.dx, m.dy,
      m.mods.shift)) == #[(.wheelDown, 3, 4, 120, 50, true, .began, 500, -1200, true)])
    s!"{repr ms}"
  let ms := input "pinch @tabs -20000"
  check "script: pinch at a target"
    (ms.map (fun m => (m.kind, m.target, m.magnify, m.phase)) ==
      #[(.pinch, "tabs", -20000, .changed)]) s!"{repr ms}"
  let ms := input "mouse drag 3 4 middle +ctrl +cmd"
  check "script: modifiers of a mouse step"
    (ms.map (fun m => (m.kind, m.button, m.mods)) ==
      #[(.drag, .middle, { ctrl := true, cmd := true })]) s!"{repr ms}"
  check "script: bad steps are errors"
    (["scroll 3 4 5", "scroll", "pinch @x", "stroke 3 4 5 6", "stroke @x 1 2 3 up",
      "pinch 3 4 5 6"].all fun l => !(Script.parse l).toBool) ""
  -- a stroke through the wrapper and the loop, on a fake clock
  let (r, b) ← PixelChrome.pxShell 1440 900
  let text := PixelChrome.guiDocs 1440 900 #["/w/a.lean"]
  let some sh ← step b {} { st := text } | check "stroke shell" false ""; return
  let far (r : PxRect) : Bool := r.centre.2 ≥ 100 && r.centre.1 + 100 ≤ 1440
  let some (name, _) := (PxTargets.targets sh.st).find? fun (n, r) => !n.contains ' ' && far r
    | check "stroke target" false ""; return
  let steps ← IO.ofExcept (Script.parse s!"stroke @{name} 80 -40 16 right +ctrl +shift")
  let wb ← Script.wrap (Stub.backend r) steps { now := pure 5000 }
  let (_, evs) ← readInput { wb with pixelChrome := true } sh
  let ms := mice evs
  let held : Mods := { ctrl := true, shift := true }
  check "script: a stroke arrives in one frame as motion, press, drag with its way, release"
    (ms.map (fun m => (m.kind, m.button, m.mods, m.timeMs, m.trail.size)) ==
      #[(.drag, .none, held, 4984, 0), (.press, .right, held, 4984, 0),
        (.drag, .right, held, 5000, 7), (.release, .right, held, 5000, 0)]) s!"{repr ms}"
  let some (x, y) := ms[1]?.bind (·.pt) | check "stroke point" false ""; return
  check "script: the way of the stroke is even, in place and time"
    ((ms[2]?.map (·.trail.map fun t => (t.x, (t.y : Int), t.timeMs))) ==
        some ((Array.range 7).map fun i =>
          (x + 10 * (i + 1), (y : Int) - 5 * (i + 1 : Nat), 4986 + 2 * i)) &&
      ms[3]?.bind (·.pt) == some (x + 80, y - 40)) s!"{repr ms}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  decoded check
  -- the shell starts a CAD worker for the open view; the app ends it as it quits, here the test does
  try delivered check
  finally Ideil.Project.CadWorker.closeAll
  scripted check

end LeanTests.PointerEvents
