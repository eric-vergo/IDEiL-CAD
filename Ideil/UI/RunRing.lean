/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunCad
import Ideil.UI.CadLayer
import Ideil.UI.RingSets
import Ideil.UI.PxRing
import Ideil.UI.RunMenu

/-!
# The rings over a CAD view: the reducer side

The gestures of `Ideil.UI.Ring` on the state of the editor (`State.ring`):

* Ctrl+Shift with the left, middle or right button opens the ring 1, 2 or 3 of the user. The right
  button alone opens the ring for what is under the pointer (`RingSets.context`).
* `ringMouse` takes every event of the pointer from the press to the release. The release runs the
  marked command; a right press released where it was opens the ordinary menu.
* `ringTick` shows the ring when its time has come, and drops it when a dialog, a menu or another
  tab has come.
* `Command.cadRing` opens a ring of the user without a button held, at the pointer: the arrow keys
  mark, Enter runs, Escape closes, and a click on a button runs it.
* `ringKey`: Escape closes every ring. The other keys go to a ring that a command opened, and past
  one that a button holds open.

The places and the look come from the settings (`UIConfig.rings`, `UIConfig.ringLook`). When a line
names a command that does not exist, the status says so as the ring opens.

A ring is not an overlay of the state: an overlay hides the picture of the solid.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace State

/-- The rectangle of the picture of the active CAD view, in window points (left, top, width,
height). -/
def ringView? (s : State) (l : Layout := layout s) : Option (Int × Int × Int × Int) :=
  if !s.cur.kind.isCad then none else
  (RunCad.picturePt? l s.cur.cad).map fun r => (r.x, r.y, r.w, r.h)

/-- The time of the event `m` on the clock of `nowMs`. -/
def ringTime (s : State) (m : Mouse) : Nat := if m.timeMs == 0 then s.nowMs else m.timeMs

/-- What lies under the pointer of the active CAD view, for the ring of the right button. -/
def ringUnder (s : State) : RingSets.Under :=
  let p := s.cur.cad
  match p.sketch.data? with
  | some d => .sketch (d.fitting p.sketch.picked)
  | none =>
    -- a loft that leancad refuses has no scene, so its ring opens anywhere
    let onPart := p.sel.pointed.isSome || !p.sel.picked.isEmpty || p.shownScene?.isNone
    if let (some d, true) := (p.shownLoft?, onPart) then .loft d else
    match p.sel.pointed with
    | some (.face ..) => .face
    | some (.edge ..) => .edge
    | none => .nothing

/-- The gesture of a press at `(x, y)` at the time `t`, and what the status has to say of the
settings. -/
def ringPress (s : State) (which : Ring.Which) (x y : Int) (t : Nat) : Ring.Open × String :=
  match which with
  | .user i =>
    -- over a selection in a sketch, the default third ring is the ring of the right button
    let fits : Bool := match s.ringUnder with
      | .sketch fits => !fits.isEmpty
      | _ => false
    if i == 2 && (s.configSaved.rings[2]?.join).isNone && fits then
      let (title, slots) := RingSets.context s.ringUnder
      ({ which, title, slots, press := (x, y), pressMs := t }, "") else
    let (slots, bad) := RingSets.user s.configSaved.rings i
    ({ which, title := RingSets.title i, slots, press := (x, y), pressMs := t },
      if bad.isEmpty then "" else RingSets.badNames i bad)
  | .context =>
    let (title, slots) := RingSets.context s.ringUnder
    ({ which, title, slots, press := (x, y), pressMs := t }, "")

/-- `s` with the entities under the pointer selected in the sketch shown, unless one of them is
already or a tool is in use: a ring is about what it was pressed on. -/
def ringSelect (s : State) : State :=
  s.modifyDoc fun d =>
    let k := d.cad.sketch
    if k.data?.isNone || k.tool != .select || k.pointed.isEmpty ||
        k.pointed.any k.picked.contains then d else
    { d with cad := { d.cad with sketch := { k with picked := k.pointed, note := "" } } }

/-- The state with the gesture `o`; the status shows the full name of a marked command whose name
is cut in the hub, and why a marked command can do nothing. -/
def withRing (s : State) (o : Ring.Open) : State :=
  let before := s.ring.bind (·.marked?)
  let s := { s with ring := some o }
  if o.centre?.isNone || o.marked? == before then s else
  match o.slot? with
  | some c =>
    let k := s.ringLook
    let said (m : String) : State := (s.withMessage m).noticed s
    if let some why := c.why? then said s!"{c.name}: {why}" else
    if s.uiMetrics.widthPt k.labelSize 600 c.name > k.hubRoom then said c.name else s
  | none => s

/-- Runs the command of the place `c` and closes the ring. The status names the command when it says
nothing itself: after a quick stroke, nothing else tells which one it was. -/
def ringRun (run : Command → State → State × Array Cmd) (s : State) (c : Ring.Slot) :
    State × Array Cmd :=
  let s := { s with ring := none }
  let said (m : String) (s : State) : State := (s.withMessage m).noticed s
  if let some why := c.why? then (said s!"{c.name}: {why}" s, #[]) else
  let (s', cs) := run c.command s
  (if s'.message == s.message && s'.overlay.isNone then said c.name s' else s', cs)

/-- The ring that the press `m` opens. -/
def ringOfPress? (m : Mouse) : Option Ring.Which :=
  if m.mods.cmd || m.mods.alt then none
  else if m.mods.ctrl && m.mods.shift then
    match m.button with
    | .left => some (.user 0) | .middle => some (.user 1) | .right => some (.user 2)
    | .none => none
  else if m.button == .right && !m.mods.ctrl then some .context
  else none

/-- The button that holds the ring open. -/
def ringButton : Ring.Which → MouseButton
  | .user 0 => .left | .user 1 => .middle | .user 2 => .right | .context => .right

/-- The pointer over the picture of a CAD view, or anywhere while a ring is open. `none`: not for a
ring. -/
def ringMouse (run : Command → State → State × Array Cmd) (s : State) (p : Cad.At) (m : Mouse) :
    Option (State × Array Cmd) :=
  let k := s.ringLook
  let (x, y) := (Cad.roundInt p.x, Cad.roundInt p.y)
  let moved (o : Ring.Open) : Ring.Open := o.move k (m.trail.map fun t => (t.x, t.y)) x y
  -- no button is held: the release was not seen
  if m.kind == .drag && m.button == .none && s.ring.any (!·.byKey) then
    some ({ s with ring := none }, #[]) else
  let press (_ : Unit) : Option (State × Array Cmd) :=
    (ringOfPress? m).map fun which =>
      let s := if which matches .context | .user 2 then s.ringSelect else s
      let (o, note) := s.ringPress which x y (s.ringTime m)
      let s := { s with ring := some o, focus := .editor }
      (if note.isEmpty then s else s.withMessage note, #[])
  match s.ring with
  | none => if m.kind == .press then press () else none
  | some o =>
    if o.byKey then
      match m.kind with
      | .press =>
        let o := moved o
        match o.slot? with
        | some c => some (s.ringRun run c)
        | none => some ({ s with ring := none }, #[])
      | .drag => some (s.withRing (moved o), #[])
      | _ => some (s, #[])
    else
      match m.kind with
      -- the same button again: its release was not seen
      | .press => if m.button == ringButton o.which then press () else some (s, #[])
      | .drag => some (s.withRing (moved o), #[])
      | .release =>
        if m.button != ringButton o.which then some (s, #[]) else
        let closed := { s with ring := none }
        match (moved o).release with
        | .run c => some (s.ringRun run c)
        | .menu => some (closed.openContextMenu m.col m.row, #[])
        | .nothing => some (closed, #[])
      | _ => some (s, #[])

/-- The keys while a ring is open. `none`: not for a ring. -/
def ringKey (run : Command → State → State × Array Cmd) (s : State) (k : Key) :
    Option (State × Array Cmd) := do
  let o ← s.ring
  let mark (i : Fin 8) := some (s.withRing (o.arrow i), #[])
  if k == .esc then some ({ s with ring := none }, #[])
  else if !o.byKey then none
  else match k with
    | .up => mark 0
    | .right => mark 2
    | .down => mark 4
    | .left => mark 6
    | .enter => match o.slot? with
      | some c => some (s.ringRun run c)
      | none => some ({ s with ring := none }, #[])
    | _ => some (s, #[])

/-- When time has passed: the ring shows when it is due. It goes away when something else has come
in front of the view, and when no button holds it any more. -/
def ringTick (s : State) : State :=
  match s.ring with
  | none => s
  | some o =>
    let lost := if o.byKey then s.focus != .editor else s.cur.cad.owner != some .ring
    if lost || !s.cadTakesInput then { s with ring := none } else
    match s.ringView? with
    | none => { s with ring := none }
    | some view =>
      if o.centre?.isSome || s.nowMs < o.dueMs s.ringLook then s
      else s.withRing (o.show_ s.ringLook view s.nowMs)

/-- When `ringTick`, or the next frame of a ring that is appearing, is due. -/
def ringWakeAt? (s : State) : Option Nat := do
  let o ← s.ring
  let k := s.ringLook
  if o.centre?.isNone then some (o.dueMs k)
  else if s.nowMs < o.shownMs + k.appearMs then some (min (s.nowMs + 8) (o.shownMs + k.appearMs))
  else none

/-- When the CAD layout or a ring changes the window by itself: `ringWakeAt?`, and the end of the
time of a double click on a row (`State.rowPress?`), which waits while the button is down
(`State.rowDrag?`). -/
def cadWakeAt? (s : State) : Option Nat :=
  match s.ringWakeAt?, s.rowPress?.filter fun _ => s.rowDrag?.isNone with
  | some a, some (_, _, b) => some (min a b)
  | a?, b? => a?.orElse fun _ => b?.map (·.2.2)

/-- Opens ring `i` of the user at the pointer, or in the middle of the view when the pointer is
elsewhere. -/
def openRing (s : State) (i : Fin 3) : State × Array Cmd :=
  match s.ringView? with
  | none => s.say "Not a CAD view"
  | some (vx, vy, vw, vh) =>
    let inside := s.hoverPt.filter fun (x, y) =>
      vx ≤ (x : Int) && (x : Int) < vx + vw && vy ≤ (y : Int) && (y : Int) < vy + vh
    let (x, y) : Int × Int := match inside with
      | some (x, y) => (x, y)
      | none => (vx + vw / 2, vy + vh / 2)
    let (o, note) := s.ringPress (.user i) x y s.nowMs
    let o := { o with byKey := true }.show_ s.ringLook (vx, vy, vw, vh) s.nowMs
    let s := { s with ring := some o, focus := .editor }
    (if note.isEmpty then s else s.withMessage note, #[.redraw])

end State

namespace RunRing

/-- The command that opens a ring. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .cadRing i => some (s.openRing i)
  | _ => none

end RunRing

end Ideil.UI
