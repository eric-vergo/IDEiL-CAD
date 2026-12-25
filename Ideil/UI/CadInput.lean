/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunCadCamera
import Ideil.UI.RunCadSelect
import Ideil.UI.RunForm
import Ideil.UI.RunRing
import Ideil.UI.RunSketch

/-!
# The order of the layers of a CAD view

The layers of a CAD view are asked in one order (`cadLayers`): a ring, a sketch, the camera, the
selection. A press belongs to the first layer that takes it (`Cad.Pane.owner`), and that layer gets
every event until the release of the same button, also outside the picture. A dialog, an overlay and
a mode of the editor keep the pointer from every layer; a layer whose press they interrupt gets no
release. The next press, or a motion with no button held, ends such a hold.

A key goes to the first layer that takes it; an Escape that none takes closes the tab
(`State.cadKey`).

## Main definitions

* `Ideil.UI.Cad.LayerHandler`, `Ideil.UI.cadLayers`: the layers, in their order.
* `Ideil.UI.State.cadOwned`: an event for the layer that holds the pointer.
* `Ideil.UI.State.cadPointer`: an event for the first layer that takes it.
* `Ideil.UI.State.cadLayerKey`: a key for the first layer that takes it.
* `Ideil.UI.State.finePointer`: where each motion of the pointer counts.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Term

/-- What a layer does with the mouse and the keys. `none` means that an event is not for it. -/
structure Cad.LayerHandler where
  /-- The layer. -/
  layer : Cad.Layer
  /-- Its mouse. -/
  mouse : State → Cad.At → Mouse → Option (State × Array Cmd)
  /-- Its keys. -/
  key : State → Key → Option (State × Array Cmd)

/-- The layers of a CAD view, in their order. The ring and the tools of a sketch run
their commands with `run` (`Command.run`). The open form of an operation takes its clicks in the
picture. -/
def cadLayers (run : Command → State → State × Array Cmd) : Array Cad.LayerHandler :=
  #[{ layer := .ring, mouse := State.ringMouse run, key := State.ringKey run },
    { layer := .sketch, mouse := State.formSketch run, key := State.sketchKey },
    { layer := .camera, mouse := State.formCamera, key := State.cadCameraKey },
    { layer := .select, mouse := State.formSelect, key := State.cadSelectKey }]

namespace State

/-- `s` with the pointer held by no layer of its active CAD view. -/
private def cadLetGo (s : State) : State :=
  s.modifyDoc fun d => { d with cad := { d.cad with owner := none, ownerButton := .none } }

/-- The event `m` for the layer that holds the pointer of the active CAD view, and the state for the
other handlers when none holds it. A new press of the same button and a motion with no button held
end a hold whose release never came. -/
def cadOwned (run : Command → State → State × Array Cmd) (s : State) (m : Mouse)
    (layers : Array Cad.LayerHandler := cadLayers run) :
    State × Option (State × Array Cmd) :=
  if !s.cadTakesInput then (s, none) else
  let p := s.cur.cad
  match p.owner.bind fun o => layers.find? (·.layer == o) with
  | none => (s, none)
  | some h =>
    let lost : Bool := match m.kind with
      | .press => m.button == p.ownerButton
      | .drag => m.button == MouseButton.none
      | _ => false
    if lost then (s.cadLetGo, none) else
    let ends : Bool := m.kind == .release && m.button == p.ownerButton
    let l := layout s
    let r? := do
      let (x, y) ← mousePt? l m
      let a ← s.cadAt? l x y
      h.mouse s a m
    let s1 := if ends then s.cadLetGo else s
    match r? with
    | none => (s1, some (s1, #[]))
    | some (s2, c) =>
      let free (q : Cad.Pane) : Cad.Pane := { q with owner := none, ownerButton := .none }
      (s1, some (if ends then s2.modifyCad p.src free else s2, c))

/-- The event `m` over the picture of the active CAD view for the first layer that takes it. A press
that a layer takes is its own until the release. `none`: outside the picture, or no layer takes
it. -/
def cadPointer (run : Command → State → State × Array Cmd) (s : State) (m : Mouse)
    (layers : Array Cad.LayerHandler := cadLayers run) :
    Option (State × Array Cmd) := do
  if !s.cadTakesInput then none
  let l := layout s
  let (x, y) ← mousePt? l m
  if !s.cadOver l x y then none
  let a ← s.cadAt? l x y
  let (h, s', c) ← layers.findSome? fun h => (h.mouse s a m).map (h, ·)
  if m.kind != .press then return (s', c)
  let hold (q : Cad.Pane) : Cad.Pane :=
    { q with owner := some h.layer, ownerButton := m.button }
  return ({ s' with focus := .editor }.modifyCad a.src hold, c)

/-- A pinch, or a trackpad scroll event without a distance, for the CAD view under the pointer in
either editor group; the focus stays. Nothing else takes them. -/
def cadPinch (run : Command → State → State × Array Cmd) (s : State) (m : Mouse) :
    State × Array Cmd :=
  match s.cadPointer run m with
  | some r => r
  | none =>
    if !s.isSplit then (s, #[]) else
    match s.swapped.cadPointer run m with
    | some (s', c) => ({ s'.swapped with focus := s.focus }, c)
    | none => (s, #[])

/-- `s` without the part under the pointer when the motion `m` is outside the picture of the active
CAD view. -/
private def cadLeft (s : State) (m : Mouse) : State :=
  let k := s.cur.cad.sketch
  let lit := s.cur.cad.sel.pointed.isSome || k.barAt.isSome || !k.pointed.isEmpty
  if !s.cur.kind.isCad || !lit then s else
  let l := layout s
  if (mousePt? l m).any fun (x, y) => s.cadOver l x y then s else
  s.modifyDoc fun d => { d with cad := { d.cad with
    sel := { d.cad.sel with pointed := none }
    sketch := { d.cad.sketch with pointed := #[], barAt := none } } }

/-- The motion `m` for the CAD views that do not get it as the active one: a part that the pointer
left is no longer under it, and with no button held the view of the other editor group lights the
part there. The focus stays. -/
def cadPointerLeft (run : Command → State → State × Array Cmd) (s : State) (m : Mouse) : State :=
  if m.kind != .drag then s else
  let s := s.cadLeft m
  if !s.otherCur?.any (·.kind.isCad) then s else
  let t := s.swapped.cadLeft m
  if m.button != .none then t.swapped else
  match t.cadPointer run m with
  | some (t, _) => { t.swapped with focus := s.focus }
  | none => t.swapped

/-- The key `k` for the first layer of the active CAD view that takes it. An open ring takes its
keys whatever pane has the focus. -/
def cadLayerKey (run : Command → State → State × Array Cmd) (s : State) (k : Key)
    (m : Mods) (layers : Array Cad.LayerHandler := cadLayers run) : Option (State × Array Cmd) :=
  -- Escape closes a ring that is held open with Ctrl and Shift
  if !s.cadTakesInput || ((m.ctrl || m.alt) && !(k == .esc && s.ring.isSome)) then none else
  if s.focus != .editor && s.ring.isNone then none else
  layers.findSome? (·.key s k)

/-- True where the shell passes on each motion of the pointer and not one for each cell of text: at
the window point `pt` over the picture of a CAD view of either editor group, while a layer holds the
pointer, and while a ring is open. -/
def finePointer (s : State) (pt : Nat × Nat) : Bool :=
  let over (s : State) : Bool :=
    s.cadTakesInput && (s.cur.cad.owner.isSome || s.cadOver (layout s) pt.1 pt.2)
  s.ring.isSome || over s || (s.isSplit && over s.swapped)

end State

end Ideil.UI
