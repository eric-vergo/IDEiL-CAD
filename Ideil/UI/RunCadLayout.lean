/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.PxRibbon
import Ideil.UI.RunBounds
import Ideil.UI.RunDisk
import Ideil.UI.RunMenu

/-!
# The CAD layout, the reducer side

* `cadLayout` switches the layout on and off (`State.enterCadLayout`, `State.leaveCadLayout`). It
  needs the window: the terminal draws no picture.
* `State.arrangeCad` runs after each event while the layout is on. It keeps the texts at the left
  and the pictures at the right, and opens the CAD view of the Lean text shown. Of the views that
  the layout itself opened, one stays open, because each open view has a process of its own.
* `State.wantedCadLayout` switches the layout on when the session of the folder asks for it.
* `routed` runs a command on the column that it is for, whichever has the focus: the camera, the
  selection and the sketch on the picture, and undo, redo and save on the text. What the ribbon says
  that a command needs (`Ribbon.needs?`) is said here for every way to give the command.
* `newPart` asks for a name and saves a new file with the first lines of a part.
-/

namespace Ideil.UI

open Ideil.Core

namespace State

/-- True if the CAD layout opens the CAD view of `d` by itself: a Lean text with a file name. -/
def wantsCadView (d : EditorDoc) : Bool :=
  d.kind == .text && d.lang == .lean && !d.untitled && !d.isBlank && d.doc.loadError.isNone

/-- Each CAD view of `s` told whether it is the picture of the CAD layout. -/
def tellViews (s : State) : State :=
  let on := s.cadLayout.on
  let wrong (d : EditorDoc) : Bool := d.kind.isCad && d.cad.inLayout != on
  if !s.allDocs.any wrong then s else
  s.allDocs.foldl (init := s) fun s d =>
    match d.kind.cadSrc? with
    | some src => if wrong d then s.modifyCad src ({ · with inLayout := on }) else s
    | none => s

/-- The columns of the CAD layout in order after an event (see the module docstring), with
`.docSwitched` when the tabs changed. `s` itself when the layout is off or in order. The first
picture of a part is seen from a corner. -/
private def arrangeColumns (s : State) : State × Array Cmd :=
  if !s.cadLayout.on then (s, #[]) else
  let s? := s.cadColumns?
  let t := s?.getD s
  let (l, r?) := t.sides
  let text := l.docs.getD l.active default
  if wantsCadView text && !t.allDocs.any (·.kind == .cad text.doc.path) then
    let r := r?.getD { docs := #[] }
    let v := newCadView text
    let v := { v with cad := { v.cad with camera := v.cad.camera.standard .iso } }
    let t := t.withSides l (some { r with docs := r.docs.push v })
      (t.activeGroup == 1)
    ((t.cadColumns?.getD t).clampScroll, #[.docSwitched, .redraw])
  else match s? with
    | some t => (t.clampScroll, #[.docSwitched, .redraw])
    | none => (s, #[])

/-- The CAD layout in order after an event (`arrangeColumns`), and each view told of it. -/
def arrangeCad (s : State) : State × Array Cmd :=
  let (s, c) := s.arrangeColumns
  (s.tellViews, c)

/-- `s` with the CAD layout on, if the session of the folder asks for it and the window can draw it.
-/
def wantedCadLayout (s : State) : State × Array Cmd :=
  if !s.cadLayout.want || s.cadLayout.on || s.pxGeom.isNone then (s, #[]) else
  (s.enterCadLayout, #[.docSwitched, .redraw])

/-- The infoview of the CAD layout is about the text. When it has the keyboard while the picture is
the focused column, the text becomes the focused column. -/
def infoOnText (s : State) : State × Array Cmd :=
  if s.focus != .infoview || !s.infoBeside then (s, #[]) else
  let (s, c) := s.focusGroup 0
  ({ s with focus := .infoview }, c)

end State

namespace RunCadLayout

/-- `View: CAD Layout`. -/
def switch (s : State) : State × Array Cmd :=
  if let some k := s.cadLayout.kept? then
    let s := (s.leaveCadLayout.keepRows k).tellViews
    (s.clampScroll.ensureVisible.withMessage "CAD layout off", #[.docSwitched, .redraw])
  else if s.pxGeom.isNone then
    s.say "The CAD layout needs the window of IDEiL: the terminal shows no 3D picture"
  else
    let (s, c) := s.enterCadLayout.arrangeCad
    (s.withMessage "CAD layout on (View: CAD Layout switches back)", #[.docSwitched, .redraw] ++ c)

/-- `CAD: Lean Text`: the text of the file in place of its rows, with more room, and back. Outside
the CAD layout the text has all the room that it can get, so it only says so. The rows follow in
`State.treeFollow`. -/
def leanText (s : State) : State × Array Cmd :=
  if !s.cadLayout.on then s.say "Lean Text is a button of the CAD layout (View: CAD Layout)" else
  let on := !s.cadLayout.leanText
  let s := { s with cadLayout := { s.cadLayout with leanText := on } }
  let (s, c) := s.focusGroup 0
  (s.clampScroll, c.push .redraw)

/-- The overflow menu of the ribbon, below its button: the entries that do not fit, then those that
only the menu has. -/
def more (s : State) : State × Array Cmd :=
  let l := layout s
  let (shown, rest) := PxRibbon.row s l
  match l.px, shown.back? with
  | some p, some (_, b) =>
    if rest.isEmpty then s.say "Every command of the ribbon is shown" else
    let col := b.x * 100 / max p.geom.cellW 1
    (s.showMenu (Ribbon.menuItems rest) col l.text.y .commandBar, #[])
  | _, _ => s.say "Every command of the ribbon is shown"

/-! ### New Part -/

/-- The text of a new part: the imports that give `#cad` and sketches, the names of the kernel in
scope, and no feature. -/
def partText : String :=
  "import CadView\nimport SketchView\n\n/-!\n# A part\n-/\n\nopen LeanKernel Solid\n"

/-- The title of the question for the name. -/
def partPrompt : String := "New part: its name (a path; Enter makes the file, Esc cancels)"

/-- `Part1.lean`, with the smallest number from 1 that no open tab and no listed file of the folder
uses. -/
def partName (s : State) : String := Id.run do
  let taken (n : String) : Bool :=
    s.allDocs.any (fun d => s.absPath d.doc.path == RunDisk.saveAsPath s n) ||
      (s.scan.getD #[]).contains n
  let mut k := 1
  for _ in [0:10000] do
    if taken s!"Part{k}.lean" then k := k + 1 else break
  return s!"Part{k}.lean"

/-- After the event that brought the list of the files, `old` being the state before it: a name that
was proposed and that a file has gives way to the next free one. A name that the user typed
stays. -/
def nameFollow (s old : State) : State :=
  match s.overlay with
  | some (.quickPick q) =>
    let isPrompt := match q.mode with
      | .input prompt _ => prompt == partPrompt
      | _ => false
    let proposed := partName old
    let free := partName s
    if isPrompt && q.query == proposed && free != proposed then
      (s.openQuickPick q.mode (query := free)).withInputRow "[Create]"
    else s
  | _ => s

/-- `File: New Part…`: asks for the name, then opens a tab with `partText` and saves it there. A
file that is there is replaced only after a question (as Save As). The CAD layout goes on. -/
def newPart (s : State) : State × Array Cmd :=
  match s.pickAccepted? with
  | none =>
    -- (the name is free by the list of the files; an old list, or none, is renewed: `nameFollow`)
    let (s, c) := s.requestScan (force := true)
    ((s.openQuickPick (.input partPrompt fun _ => some .cadNewPart)
      (query := partName s)).withInputRow "[Create]", c)
  | some ans =>
    let s := { s with pickAccepted? := none }
    if ans.trimAscii.isEmpty then s.say "New part cancelled: empty name" else
    let p := RunDisk.saveAsPath s ans
    if s.allDocs.any (fun d => s.absPath d.doc.path == p) then
      s.say s!"{p} is open in another tab" else
    let lines := (partText.splitOn "\n").dropLast.toArray
    let d : EditorDoc :=
      { doc := { path := RunDisk.untitledName s, dirty := true }, untitled := true,
        buf := Buffer.ofLines lines }
    let s := s.openDoc { d with
      buf := d.buf.setCursor ⟨lines.size - 1, (lines.back?.getD "").length⟩ }
    let s := if s.pxGeom.isSome then s.enterCadLayout else s
    (s, #[.docSwitched, .saveAs p .absent, .redraw])

/-! ### The column that a command is for -/

/-- True for a command that acts on the picture. -/
def onPicture (c : Command) : Bool :=
  c.isCadSketch || c.isCadRing || c == .cadRevealSource || c == .cadClearSelection ||
  c == .cadSelectNext || c == .cadFitSelection || c == .cadLoftKind || c matches .cadLoft _ ||
  #[.cadFront, .cadTop, .cadRight, .cadIso, .cadBack, .cadLeft, .cadBottom, .cadFit,
    .cadRefresh, .cadStop, .cadTurnLeft, .cadTurnRight, .cadZoomIn, .cadZoomOut].contains c

/-- True for a command that acts on the text, also while the picture has the focus. -/
def onText (c : Command) : Bool :=
  #[.undo, .redo, .save, .revertFile, .pinInfoview].contains c

/-- What the CAD layout says to a command that would change its two columns. -/
def columnsText (c : Command) : Option String :=
  if #[.splitEditor, .joinEditors, .moveTabToOther, .openToSide].contains c then
    some "The CAD layout keeps the text at the left and the picture at the right \
      (View: CAD Layout switches back)"
  else none

/-- Runs the command `c` with `run`, in the CAD layout on the column that `c` is for. The focused
column stays the focused one, except that sketch mode and its tools go to the picture. -/
def routed (c : Command) (run : State → State × Array Cmd) (s : State) : State × Array Cmd :=
  if !s.cadLayout.on then run s else
  if let some why := columnsText c then s.say why else
  -- the layout has one switch between the rows and the plain text
  if c == .toggleRows then leanText s else
  if let some why := Ribbon.needs? s c then s.say why else
  let otherIs (p : EditorDoc → Bool) : Bool := s.otherCur?.any p
  if onPicture c && !s.cur.kind.isCad && otherIs (·.kind.isCad) then
    if c.isCadSketch then
      let (s, c₁) := s.focusGroup 1
      let (s, c₂) := run s
      (s, c₁ ++ c₂)
    else back s (run s.swapped)
  -- the part is closed, not its picture; the question about unsaved changes is about the text, so
  -- the text has the focus from then on
  else if c == .closeTab && s.infoBeside then
    let (s, c₁) := s.focusGroup 0
    let (s, c₂) := run s
    (s, c₁ ++ c₂)
  else if onText c && s.cur.kind.isCad && otherIs (·.kind == .text) then back s (run s.swapped)
  else run s
where
  /-- The answer `r` of the other column with the focus back where it was in `s`. A command that
  itself moved the focus keeps it. -/
  back (s : State) (r : State × Array Cmd) : State × Array Cmd :=
    if r.1.activeGroup == s.activeGroup || !r.1.isSplit then r else (r.1.swapped, r.2)

/-- The commands of the CAD layout. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .cadLayout => some (switch s)
  | .cadLeanText => some (leanText s)
  | .cadNewPart => some (newPart s)
  | .cadRibbonMore => some (more s)
  | _ => none

end RunCadLayout

end Ideil.UI
