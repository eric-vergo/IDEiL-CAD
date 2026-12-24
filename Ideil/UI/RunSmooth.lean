/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Run
import Ideil.UI.Panel

/-!
# Smooth scroll in the reducer

With the `smoothScrolling` setting on and pixel chrome (`State.smoothOn`), the reducer eases what VS
Code eases with `editor.smoothScrolling`. This was observed in a copy of VS Code at a fixed revision
(`docs/design/scrolling.md`). The ease takes 125 ms, on the curve of VS Code
(`Ideil.UI.SmoothScroll`).

**A mouse-wheel notch** over a surface that scrolls by points (`easedSurface`). This is the physical
wheel of the classifier. IDEiL never eases the precise deltas of a trackpad.

* Over the focused editor, IDEiL calculates the target of the notch from the target of an ease in
  progress (the future position of VS Code). The view eases from where it is drawn (`EditorRun`).
* Over the other surfaces, IDEiL posts the distance of the notch frame by frame, as wheel events of
  whole points (`Mouse.easedPt`). They go through the surface's own wheel arm (`WheelRun`).
  Thus each surface keeps its clamp and its rows. A notch during an ease adds to what is left of it.

**In the editor, a key or a command that scrolls**. Examples are Page Up, Page Down, a caret moved
off the view, Go to Line and its preview, and a search hit. IDEiL handles the key at the target of
an ease in progress, and the view eases from where it is drawn to the new position.

These are not eased, also not in VS Code:

* a press on the track of the scroll bar;
* a thumb drag;
* a press;
* a resize;
* the terminal.

When the setting goes off, each ease ends at its target.

**An ease belongs to one surface and one document.**

* A press during an ease goes to what is drawn. The tick of the shell only marks the eases that are
  due. They advance after the events of the batch (`easeFrame`, through `State.afterEvents`). Thus a
  press in the batch meets the state with which the shell mapped it.
* When something other than the ease moves the editor (a press that reveals a line, a resize), the
  ease ends where it is.
* The document of the editor can stop to be the shown document (another tab, the other group, a
  closed tab). Then its ease ends at its target on that document. VS Code also finishes the
  animation of each editor on its own scrollable.
* A wheel run ends when its surface closes, or shows another document or tab (`surfaceOwner`). A
  surface closes when the reducer sends its point to no surface or to another surface. Then nothing
  is posted, so a run never scrolls an item on which it did not start. The document of an editor
  group moves by what was left of the run.

When an ease runs, the shell draws each refresh (`Ideil.UI.App.Loop`, `IdeilGui.Loop.present`), and
nothing more after it is over. With the setting off, each event goes directly to the reducer
(`smoothStep`), so nothing changes.

## Main definitions

* `State.smoothOn`, `State.easedSurface`, `State.scrollMark`, `State.surfaceOwner`.
* `State.smoothStep`: the entry of the reducer for an event with the eases;
* `State.easeFrame`: the eases advanced after a batch of events.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term SmoothScroll

namespace State

/-- True if scrolls are eased: the setting is on, and the GUI draws pixel chrome. -/
def smoothOn (s : State) : Bool := s.smoothScroll && s.pxGeom.isSome

/-- True if a wheel notch over surface `sf` is eased. These are the surfaces that scroll by points.
They are the editors, the infoview, the build output, the lists of the panel, the Explorer and
Welcome. Also the pickers, the completion list, the hover, the Library page, the OUTLINE section,
the key reference and the scratchpad. -/
def easedSurface (sf : Wheel.Surface) : Bool :=
  match sf with
  | .editor _ | .infoview | .panelBuild | .panelList | .tree | .welcome | .pick | .completion
  | .hover | .library | .outline | .help | .scratch => true
  | _ => false

/-- The parts of the scroll position of surface `sf`. A posted frame that leaves it unchanged has
come to the end of the surface. -/
def scrollMark (s : State) (sf : Wheel.Surface) : List Nat :=
  let o (x : Option Nat) : List Nat := match x with | some v => [1, v] | none => [0]
  match sf with
  | .editor g =>
    if g == s.activeGroup then [s.cur.topRow, s.scrollSub]
    else (s.otherCur?.map fun d => [d.topRow, d.scrollSub]).getD []
  | .infoview => [s.cur.info.scroll, s.cur.info.subShown]
  | .panelBuild => o s.build.scroll ++ [s.build.scrollSub]
  | .panelList =>
    (match s.panel.listView with | some (_, a, b) => [1, a, b] | none => [0]) ++
      (match s.panel.listPos with | some (a, b) => [a, b] | none => [])
  | .tree => [s.tree.scroll, s.tree.scrollSub]
  | .welcome => (match s.welcomeTop? with | some (a, b) => [1, a, b] | none => [0]) ++
      [s.welcomeSub]
  | .pick => match s.overlay with
    | some (.quickPick q) => [q.scroll, q.scrollSub] | _ => []
  | .completion => (s.completion?.map fun c => [c.scroll, c.scrollSub]).getD []
  | .hover => (s.hover?.map fun h => [h.scrollPt]).getD []
  | .library => (match s.library.top? with | some (a, b) => [1, a, b] | none => [0]) ++
      [s.library.sub]
  | .outline => o s.outlineScroll? ++ [s.outlineSub]
  | .help => [s.helpScroll, s.helpSub]
  | .scratch => [s.scratch.scroll, s.scratch.scrollSub]
  | _ => []

/-- What surface `sf` shows, for an ease over it: the document of an editor group or of the
infoview, or the tab of the panel. The value is `""` for the other surfaces. A run over one of them
ends when the reducer no longer sends its point to it. -/
def surfaceOwner (s : State) (sf : Wheel.Surface) : String :=
  match sf with
  | .editor g | .editorCols g =>
    if g == s.activeGroup then s.doc.path.toString
    else (s.otherCur?.map (·.doc.path.toString)).getD ""
  | .infoview => s.doc.path.toString
  | .panelList => s!"{repr s.panel.tab}"
  | _ => ""

/-- The document of the focused editor, as an ease names it: its group and path. A close of a tab
before it moves its index, not the document. -/
private def edKey (s : State) : Nat × System.FilePath := (s.activeGroup, s.doc.path)

/-- The focused editor at `p` hundredths of a point. -/
private def atPos (s : State) (p : Nat) : State := s.setTopRow (p / s.rowHund) (p % s.rowHund)

/-- The ease of the focused editor, when it belongs to the shown document. -/
private def edRun? (s : State) : Option EditorRun :=
  s.smooth.editor?.filter fun r => (r.group, r.path) == s.edKey

/-- `s` with `f` applied to the tab of `path` in editor group `g` (the focused group's tabs or the
other group's). -/
private def modifyGroupDoc (s : State) (g : Nat) (path : System.FilePath)
    (f : EditorDoc → EditorDoc) : State :=
  let m (ds : Array EditorDoc) := ds.map fun d => if d.doc.path == path then f d else d
  if g == s.activeGroup then { s with docs := m s.docs }
  else { s with other? := s.other?.map fun o => { o with docs := m o.docs } }

/-- The tab of `path` in group `g` at position `p` (hundredths of a point). It stays between its top
and the top of its last line (the deepest position of the editor). This applies when the tab is
still at `from?` (or always, for `none`). An ease whose document is no longer shown ends at its
target, as VS Code finishes the animation of each editor on its own scrollable. -/
private def docAt (s : State) (g : Nat) (path : System.FilePath) (p : Int)
    (from? : Option Nat := none) : State :=
  let rh := s.rowHund
  s.modifyGroupDoc g path fun d =>
    if from?.any (· != d.topRow * rh + d.scrollSub) then d else
    let mx := d.lastTopRow * rh
    let p := min mx (max 0 p).toNat
    d.atTopRow (p / rh) (p % rh)

/-- `s` with the focused editor that eases from `d` (where it is drawn) to `n` from `now`. The ease
in progress `r?` gets the new aim (the `combine` of VS Code), or otherwise a new ease starts. The
editor stays at `d`. -/
private def easeEditor (s : State) (r? : Option EditorRun) (d n : Nat) : State :=
  let now := s.nowMs
  let e := match r? with
    | some r => r.ease.retarget d n now
    | none => { start := d, target := n, t0 := now, view := s.editorRows * s.rowHund }
  let (g, path) := s.edKey
  { s.atPos d with smooth := { s.smooth with editor? := some { ease := e, group := g, path,
                                                                last := d } } }

/-- The wheel event that posts `d` points (+ is down or right) of a run whose notch was `m`. It is
on the axis of the notch, with `Mouse.easedPt` points and no other size. -/
def easedEvent (m : Mouse) (d : Int) : Mouse :=
  let vertical := m.kind == .wheelUp || m.kind == .wheelDown
  let kind := if vertical then (if d > 0 then MouseKind.wheelDown else .wheelUp)
    else if d > 0 then .wheelRight else .wheelLeft
  { m with kind, easedPt := d.natAbs, amount := 0, cross := 0 }

/-- Posts the next `d` points of run `r` through the reducer (`core`). This occurs when its surface
is still there, and shows what it showed at the notch. The value is the state after them. The value
is `none` in these cases, and then nothing is posted:

* the reducer sent the point to no surface or to another one (the surface closed: a popup went away,
  a pane is hidden);
* the surface shows another document or tab (`surfaceOwner`).

Thus a run never scrolls an item on which it did not start. -/
def postRun (core : State → Event → State × Array Cmd) (s : State) (r : WheelRun) (d : Int) :
    Option (State × Array Cmd) :=
  if s.surfaceOwner r.sf != r.owner then none else
  let (s', c) := core { s with wheel := { s.wheel with at? := none } } (.mouse (easedEvent r.m d))
  if s'.wheel.at? == some r.sf then some (s', c) else none

/-- The ease of the focused editor ended, because its document is no longer the shown document
(another tab, the other group, the tab closed). That document goes to the target of the ease, unless
something else moved it after the last frame of the ease. -/
private def endEditorAway (s : State) (r : EditorRun) : State :=
  s.docAt r.group r.path r.ease.target (some r.last)

/-- A wheel run whose editor group now shows another document. That document moves by what is left
of the run, as the run will move it. -/
private def endRunAway (s : State) (r : WheelRun) : State :=
  match r.sf with
  | .editor g =>
    let path : System.FilePath := r.owner
    let rh := s.rowHund
    let pos (ds : Array EditorDoc) : Option Nat :=
      (ds.find? (·.doc.path == path)).map fun d => d.topRow * rh + d.scrollSub
    let p? := if g == s.activeGroup then pos s.docs else s.other?.bind (pos ·.docs)
    match p? with
    | some p => s.docAt g path ((p : Int) + (r.ease.target - r.posted) * 100)
    | none => s
  | _ => s

/-- Each ease ends at its target. The editor goes to the target of its ease (on its document, when
another document is now shown). The points that are left of each wheel run are posted at once where
its surface is still there (`postRun`). -/
def finishEases (core : State → Event → State × Array Cmd) (s : State) : State × Array Cmd :=
  Id.run do
  let mut s := s
  let mut cmds := #[]
  match s.smooth.editor? with
  | some r =>
    s := if (r.group, r.path) == s.edKey then s.atPos r.ease.target.toNat else s.endEditorAway r
  | none => pure ()
  let runs := s.smooth.runs
  s := { s with smooth := {} }
  for r in runs do
    let left := r.ease.target - r.posted
    if left != 0 then
      match s.postRun core r left with
      | some (s', c) => s := s'; cmds := cmds ++ c
      | none => if s.surfaceOwner r.sf != r.owner then s := s.endRunAway r
  return (s, cmds)

/-- The eases advanced to `now`:

* The editor goes to the position of its ease. The ease ends at its target when another document is
  shown, on that document. It ends where it is when something else moved the editor after its last
  frame.
* Each wheel run posts its points that are due by now through its surface. The run ends at its
  target. It also ends at the end of the surface, when a posted frame moved nothing. It also ends
  when its surface closed or shows another document (`postRun`). Then the document of an editor
  group moves by what is left of the run. -/
def advanceEases (core : State → Event → State × Array Cmd) (s : State) (now : Nat) :
    State × Array Cmd := Id.run do
  let mut s := s
  let mut cmds := #[]
  match s.smooth.editor? with
  | some r =>
    if (r.group, r.path) != s.edKey then
      s := { s.endEditorAway r with smooth := { s.smooth with editor? := none } }
    else if s.scrollPos != r.last then
      s := { s with smooth := { s.smooth with editor? := none } }
    else
      let p := (SmoothScroll.step r.ease now).toNat
      s := s.atPos p
      let next : Option EditorRun :=
        if r.ease.over now then none else some { r with last := s.scrollPos }
      s := { s with smooth := { s.smooth with editor? := next } }
  | none => pure ()
  let mut keep := #[]
  for r in s.smooth.runs do
    let p := r.ease.pos now
    let d := p - r.posted
    if d == 0 then
      if !r.ease.over now then keep := keep.push r
      continue
    let before := s.scrollMark r.sf
    match s.postRun core r d with
    | none => if s.surfaceOwner r.sf != r.owner then s := s.endRunAway r
    | some (s', c) =>
      s := s'
      cmds := cmds ++ c
      if !r.ease.over now && s.scrollMark r.sf != before then
        keep := keep.push { r with posted := p }
  s := { s with smooth := { s.smooth with runs := keep } }
  return (s, cmds)

/-- The eases advanced to the clock of the tick that began the batch of the shell
(`SmoothState.due`). This occurs after the events of the batch (`State.afterEvents`, which the
shells call after the batch went through the reducer). Thus the presses of a batch meet the state
that was drawn. The frame drawn after the batch shows the eases at the time of the tick. The value
is `s` itself when nothing is due. -/
def easeFrame (core : State → Event → State × Array Cmd) (s : State) : State × Array Cmd :=
  match s.smooth.due with
  | none => (s, #[])
  | some now => { s with smooth := { s.smooth with due := none } }.advanceEases core now

/-- A wheel notch `m` with the eases:

* Over the focused editor (which scrolls by points), IDEiL calculates the target of the notch from
  the target of the ease in progress. The editor eases there from where it is drawn.
* Over another surface that scrolls by points (`easedSurface`), its distance in whole points becomes
  a wheel run. It is added to what is left of the run in progress of the surface.
* Anything else goes as the reducer has it. -/
def wheelNotch (core : State → Event → State × Array Cmd) (s : State) (m : Mouse) :
    State × Array Cmd :=
  let (s2, c2) := core s (.mouse m)
  match s2.wheel.at? with
  | none => (s2, c2)
  | some sf =>
    if !easedSurface sf then (s2, c2) else
    if sf == .editor s.activeGroup && s.pixelScroll then
      let d := s.scrollPos
      let r? := s.edRun?
      let s1 := match r? with | some r => s.atPos r.ease.target.toNat | none => s
      let t := s1.scrollPos
      let (s3, c3) := core s1 (.mouse m)
      let n := s3.scrollPos
      if n == t then (match r? with | some _ => (s3.atPos d, c3) | none => (s3, c3))
      else (s3.easeEditor r? d n, c3)
    else
      let pts := (s.wheel.distance m).tdiv Wheel.unitsPerPt
      if pts == 0 then (s2, c2) else
      let now := s.nowMs
      let owner := s.surfaceOwner sf
      let old := s.smooth.runs.find? fun r => r.sf == sf && r.owner == owner
      let left := (old.map fun r => r.ease.target - r.posted).getD 0
      let run : WheelRun :=
        { sf, m, ease := { start := 0, target := left + pts, t0 := now }, owner }
      let runs := (s.smooth.runs.filter (·.sf != sf)).push run
      ({ s with wheel := s2.wheel, smooth := { s.smooth with runs } }, #[.redraw])

/-- A key or a command with the ease of the editor. IDEiL handles it with the editor at the target
of the ease in progress (the future position of VS Code). When it scrolls the editor of the same
tab, the editor eases from where it is drawn to the new position. A key that does not scroll lets
the ease continue. -/
def keyEase (core : State → Event → State × Array Cmd) (s : State) (e : Event) :
    State × Array Cmd :=
  let d := s.scrollPos
  let r? := s.edRun?
  let s1 := match r? with | some r => s.atPos r.ease.target.toNat | none => s
  let t := s1.scrollPos
  let (s2, c) := core s1 e
  if s2.edKey != s.edKey || !s2.pixelScroll || s2.pxGeom != s.pxGeom then
    ({ s2 with smooth := { s2.smooth with editor? := none } }, c)
  else
  let n := s2.scrollPos
  if n == t then (match r? with | some _ => (s2.atPos d, c) | none => (s2, c))
  else (s2.easeEditor r? d n, c)

/-- The step of the reducer for event `e` with smooth scroll. `core` is the reducer without the
eases.

* With the setting off (or no pixel chrome), this is `core` itself, after any ease that is left ends
  at its target.
* Otherwise, the tick marks the eases that are due (`easeFrame` advances them after the events of
  the batch).
* A physical wheel notch and the keys and commands of the editor ease (`wheelNotch`, `keyEase`).
* The rest goes to `core`. -/
def smoothStep (core : State → Event → State × Array Cmd) (s : State) (e : Event) :
    State × Array Cmd :=
  if !s.smoothOn then
    if !s.smooth.active then core s e else
    let (s, c) := s.finishEases core
    let (s, c2) := core s e
    (s, c ++ c2)
  else
  match e with
  | .tick now =>
    -- the eases advance after the batch's events (`easeFrame`)
    let (s, c) := core s e
    if !s.smooth.active then (s, c) else ({ s with smooth := { s.smooth with due := some now } }, c)
  | .mouse m =>
    if WheelState.isWheel m && m.easedPt == 0 && (m.amount == 0 || s.wheel.physical) then
      s.wheelNotch core m
    else core s e
  | .key .. | .app (.command _) =>
    let (s', c) := s.keyEase core e
    -- the setting switched off by this command: every ease at its target at once
    if s'.smoothScroll || !s'.smooth.active then (s', c) else
    let (s', c2) := s'.finishEases core
    (s', c ++ c2)
  | _ => core s e

end State

end Ideil.UI
