/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.CadLayer
import Ideil.UI.RunCadFeatures
import Ideil.UI.RunNav
import Ideil.UI.SketchBar

/-!
# Sketch mode of a CAD view: the pointer, the keys and the commands

Sketch mode draws, constrains and drags the entities of a `#sketch` command, and writes each change
into the source text (`Cad.SketchPane`), through the editor's own edits, so that undo takes back one
gesture.

* **When.** A gesture is made only when the sketch shown was read from the text that the document's
  tab holds now (`sketchFresh?`). After an edit the view reads the sketch again, and a gesture
  before the answer is refused in words.
* **A drag** changes the numbers in the source while the pointer moves. A move that the CAD worker
  has not begun is replaced by the next one, so moves are skipped and not queued. Each change uses
  the same press (`Cad.SketchHold`), so the whole drag is one undo step, and Esc leaves the
  text of the press. An edit from elsewhere ends the drag and leaves the text as it then is.
* **A constraint** is selected by its row in the list or by its number in the picture, and then
  Delete takes away that constraint alone. A double click on the number changes it, and one on the
  row goes to its statement.
* **An angle** is typed as a person sees it, without a sign (`Cad.SketchData.angleMeant`). One that
  has no exact cosine and sine is refused in the field, and the sketch stays as it was.
* **Esc** gives up the drag, then the points placed, then the tool, then the selection, and then
  does nothing. It does not close the tab.

## Main definitions

* `Ideil.UI.State.sketchLayer`, `Ideil.UI.State.sketchKey`: the layer of a CAD view.
* `Ideil.UI.State.sketchKeep`: the choices that keep the drawing after a dimension.
* `Ideil.UI.State.sketchFollow`: the numbers of an answered move, written into the source.
* `Ideil.UI.RunSketch.handle`: the commands.

## References

* `docs/design/cad-view.md`: the CAD view.
* `docs/design/sketcher.md`: the statements of a sketch.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace RunSketch

/-- How far the pointer moves before a press on a point becomes a drag, in window points. -/
def dragSlop : Float := 3

/-- What a gesture is told while the view reads the sketch of an edited text. -/
def readingText : String := "The text changed, and the sketch is being read again: try once more"

end RunSketch

namespace State

open RunSketch

/-- `f` on each tab of the document `src` in the focused group, made the active one for it. The
commands are those of the tab that is shown. When `f` fails for one tab, nothing changes. -/
private def onTabsHere (s : State) (src : System.FilePath)
    (f : State → Except String (State × Array Cmd)) : Except String (State × Array Cmd) := do
  let active := s.active
  let mut s := s
  let mut cmds := #[]
  for i in [0:s.docs.size] do
    unless holds src s.docs[i]! do continue
    let (s', c) ← f { s with active := i }
    s := { s' with active }
    if i == active then cmds := cmds ++ c
  return (s, cmds)

/-- `onTabsHere` in both editor groups. -/
private def onTabs (s : State) (src : System.FilePath)
    (f : State → Except String (State × Array Cmd)) : Except String (State × Array Cmd) := do
  let (s, c) ← s.onTabsHere src f
  if !s.isSplit then return (s, c)
  let (s', c') ← s.swapped.onTabsHere src f
  return (s'.swapped, c ++ c')

/-- The changes `g` in the active tab, as an undo step of their own. The rows of the tab stay as
they are. -/
def tryGesture (s : State) (g : Cad.Gesture) : Except String (State × Array Cmd) := do
  let s := s.modifyDoc fun d => { d with undo := d.undo.breakGroup }
  let (s, c) ← if s.asRows then s.tryWrite g else s.tryRanges g (some s.buf.cur)
  return (s.modifyDoc fun d => { d with undo := d.undo.breakGroup }, c)

/-- The view of `src`, in either editor group. -/
def paneOf? (s : State) (src : System.FilePath) : Option Cad.Pane :=
  (s.allDocs.find? (·.kind == .cad src)).map (·.cad)

/-- Display a note in the sketch without editing any document. -/
private def noteCad (s : State) (src : System.FilePath) (note : String) : State × Array Cmd :=
  (s.modifyCad src fun p => { p with sketch := { p.sketch with note } }, #[.redraw])

/-- The CAD view's own group first, as in `refreshCadGroup`, even when focus moves. -/
def sketchDocs (s : State) (src : System.FilePath) : Array EditorDoc :=
  if s.docs.any (·.kind == .cad src) then s.allDocs else s.swapped.allDocs

/-- The sketch that the view of `src` shows and the lines that it was read from, when a gesture can
change them now; else why not. -/
def sketchFresh? (s : State) (src : System.FilePath) :
    Except String (Cad.SketchData × Array String) := do
  let some p := s.paneOf? src | throw "There is no CAD view of this document"
  unless p.picksSketch do throw "The view shows no sketch"
  let tabs := (s.sketchDocs src).filter (holds src)
  let some tab := tabs[0]? | throw "The document's tab is closed, so the sketch cannot be changed"
  if tab.readOnly then throw readOnlyMessage
  if p.dueAt.isNone then
    let failed := p.failure? (.list p.version) <|>
      p.pick.bind fun d => p.failure? (.sketch p.version d)
    if let some why := failed then
      throw s!"The sketch of this text cannot be read: {RunCad.shownWords why}"
  let some d := p.sketch.data? | throw readingText
  unless p.dueAt.isNone && d.version == p.version && p.pick == some d.decl &&
      p.sketch.hold?.isNone && !p.sketch.moved &&
      p.srcGen == some (tab.uid, tab.editGen) do throw readingText
  unless tabs.all fun t => sameLines t.buf.lines tab.buf.lines do
    throw "The document is open twice with different texts"
  if let some why := d.locked? then throw why
  return (d, tab.buf.lines)

/-- The view of `src` takes the text of its document at once, when it is another one than the view
has. -/
private def takeTextNow (s : State) (src : System.FilePath) : State :=
  let gen? := ((s.sketchDocs src).find? (holds src)).map fun d => (d.uid, d.editGen)
  s.modifyCad src fun p =>
    if p.srcGen == gen? then p else { p with dueAt := some s.nowMs, dueGen := gen? }

/-- The changes `g` in the document `src`, as one undo step in each of its tabs. The view takes the
new text at once. The error says why no tab changed. -/
def tryWriteSource (s : State) (src : System.FilePath) (g : Cad.Gesture) :
    Except String (State × Array Cmd) := do
  let (s, c) ← s.onTabs src (·.tryGesture g)
  return (s.takeTextNow src, c.push .redraw)

/-- `tryWriteSource`, with the reason in the view when no tab changed. -/
def writeSource (s : State) (src : System.FilePath) (g : Cad.Gesture) : State × Array Cmd :=
  match s.tryWriteSource src g with
  | .ok r => r
  | .error why => s.noteCad src why

/-- The change that `make` computes from the sketch shown and the lines of its text, with the words
that the view then says; or why there is none. -/
private def gesture (s : State) (src : System.FilePath)
    (make : Cad.SketchData → Array String → Except String (Cad.Gesture × String))
    (then_ : Cad.SketchPane → Cad.SketchPane := id) : State × Array Cmd :=
  match (do let (d, lines) ← s.sketchFresh? src; make d lines : Except String _) with
  | .error why => s.noteCad src why
  | .ok (g, note) =>
    match s.tryWriteSource src g with
    | .error why => s.noteCad src why
    | .ok (s, c) =>
    (s.modifyCad src fun p =>
      let q := then_ { p.sketch with note }
      -- (a change that leaves the text as it is has no answer to settle)
      { p with sketch := { q with settling := q.settling && p.dueAt.isSome } }, c)

/-! ## Drags -/

/-- The contents and history of this tab at a press. -/
def _root_.Ideil.UI.EditorDoc.dragBase (d : EditorDoc) : Cad.DragBase :=
  ⟨(d.uid, d.incarnation), d.buf, d.fold.parked?, d.layout.endings, d.undo.breakGroup⟩

/-- The text and histories captured when a drag starts. -/
def dragText (s : State) (src : System.FilePath) : Cad.DragText :=
  { tabs := s.tabsOf src
    bases := (s.allDocs.filter (holds src)).map EditorDoc.dragBase }

/-- What a press on the point `point` at `from_` keeps of the document `src` for a drag. -/
def holdOf (s : State) (src : System.FilePath) (point : Nat) (from_ : Float × Float)
    (data : Cad.SketchData) (lines : Array String) : Cad.SketchHold :=
  { s.dragText src with point, from_, lines, data }

/-- Restore the press directly. The current tab still owns its saved image, pending write and
edit counter. Nothing looks at the top of its undo or redo stack. -/
def _root_.Ideil.UI.EditorDoc.dragBack (d : EditorDoc) (b : Cad.DragBase) : EditorDoc :=
  let e := b.ends
  let x := d.layout
  let physical := x.finalNewline != e.finalNewline || x.crlf != e.crlf || x.separators != e.tags
  if !physical && sameLines d.buf.lines b.buf.lines then { d with undo := b.undo } else
  let t := d.withText b.buf
  let t := match d.savedTab with
    | some file => t.installTab (file.step (.replace b.buf e.finalNewline e.crlf e.tags))
    | none =>
      let (dirty, savedLines) := dirtyAfter d b.buf none e.crlf e.finalNewline
      let preferred : Separator := if x.crlf then .crlf else .lf
      let mixed := physical && x.separators.values.any (· != preferred)
      { t with
        doc := { d.doc with
          crlf := e.crlf, finalNewline := e.finalNewline, dirty := dirty || mixed }
        savedLines := if mixed then none else savedLines
        looseEnds := some e }
  { t with
    undo := b.undo, anchor := none, declFresh := freshAfter d b.buf
    fold := { t.fold with parked? := b.parked? } }

/-- The drag writes one step from the press. The range writer ran with an empty history so that
only its own boundary edits can enter this step. A rounded return restores the press directly. -/
def _root_.Ideil.UI.EditorDoc.dragResult (d : EditorDoc) (b : Cad.DragBase) : EditorDoc :=
  if sameLines b.buf.lines d.buf.lines then d.dragBack b else
  let back := (d.undo.past.head?.map (·.ends)).getD []
  let history := b.undo.record b.buf (LineDiff.of b.buf.lines d.buf.lines) d.buf.cur
  { d with undo := history.pair back }

/-- One tab of a drag. A move is written against the original text, Escape restores it, and
another document stays untouched. The caller checks the generations of all tabs together. -/
def dragTab (s : State) (src : System.FilePath) (h : Cad.DragText) (g : Option Cad.Gesture)
    (d : EditorDoc) : Except String EditorDoc :=
  if !holds src d then .ok d else
  match h.bases.find? (·.key == (d.uid, d.incarnation)) with
  | none => .error elsewhereText
  | some b =>
    let base := d.dragBack b
    match g with
    | none => .ok base
    | some edits =>
      let one := { s with docs := #[{ base with undo := {} }], active := 0 }
      match one.tryGesture edits with
      | .error why => .error why
      | .ok (t, _) => .ok (t.cur.dragResult b)

/-- The edits of a drag in both groups. A replaced tab or another edit ends the drag without
changing either group. Only the current tabs send change notifications. -/
def dragTabs (s : State) (src : System.FilePath) (h : Cad.DragText)
    (g : Option Cad.Gesture) : Except String (State × Array Cmd) :=
  if s.tabsOf src != h.tabs then .error elsewhereText else
  if ¬ (h.bases.toList.map Cad.DragBase.key).Nodup then
    .error "The source tabs cannot be told apart, so the drag ended" else
  let edit := s.dragTab src h g
  match s.docs.mapM edit, ((s.other?.map (·.docs)).getD #[]).mapM edit with
  | .error why, _ | _, .error why => .error why
  | .ok docs, .ok other =>
    let t := { s with docs, other? := s.other?.map fun a => { a with docs := other } }
    let c : Array Cmd := if t.cur.editGen == s.cur.editGen then #[] else #[.docChanged]
    let c := if t.otherCur?.map (·.editGen) == s.otherCur?.map (·.editGen) then c
      else c.push .docChanged
    .ok (t, c)

/-- Ends the drag of the view of `src` and leaves the text as it was at the press. -/
def sketchDragBack (s : State) (src : System.FilePath) : State × Array Cmd :=
  match (s.paneOf? src).bind (·.sketch.hold?) with
  | none => (s, #[])
  | some h =>
    match s.dragTabs src h.toDragText none with
    | .error why => (s.modifyCad src dropped).noteCad src why
    | .ok (s, c) =>
      let back (p : Cad.Pane) : Cad.Pane :=
        let p := dropped p
        let q := { p.sketch with note := "" }
        let same := q.data?.any (·.version == h.data.version)
        { p with sketch := if same then { q with data? := some h.data, moved := false } else q }
      ((s.modifyCad src back).takeTextNow src, c.push .redraw)

/-- An update of the view of `src` after the answer to a constraint that was written in it: where
the constraints leave several positions, the choices that keep the drawing are written too. -/
def sketchKeep (s : State) (src : System.FilePath) : State × Array Cmd := Id.run do
  let some p := s.paneOf? src | return (s, #[])
  let some d := p.sketch.data? | return (s, #[])
  if !p.sketch.settling || d.version != p.version || (s.sketchFresh? src).toOption.isNone then
    return (s, #[])
  let s := s.modifyCad src fun p => { p with sketch := { p.sketch with settling := false } }
  if d.keep.isEmpty then return (s, #[])
  s.gesture src fun d lines => return (← d.keeping lines,
    s!"{d.keep.size} {if d.keep.size == 1 then "statement says" else "statements say"} which of \
      the possible positions is meant: the one drawn")

/-- An update of the view of `src` after an answer about its sketch. When the values return
to the press, keep the source spelling even for an implicit place or a non-decimal literal. -/
def sketchFollow (s : State) (src : System.FilePath) : State × Array Cmd :=
  match s.paneOf? src with
  | none => (s, #[])
  | some p =>
    match p.sketch.hold?, p.sketch.drag?, p.sketch.data? with
    | some h, some point, some d =>
      let refuse (why : String) := (s.modifyCad src dropped).noteCad src why
      if d.decl != h.data.decl || d.values.size != h.data.values.size then
        refuse "The sketch is another one now, so the drag ended" else
      let size := (2 * p.camera.half) / 400
      let edit : Except String (Option Cad.Gesture) :=
        if d.values.data == h.data.values.data then .ok none
        else (h.data.moved h.lines point d.values (Cad.digitsFor size)).map some
      match edit >>= s.dragTabs src h.toDragText with
      | .error why => refuse why
      | .ok (s, c) =>
        let s := if h.released && !p.moves.waits then
            (s.modifyCad src dropped).takeTextNow src
          else
            let tabs := s.tabsOf src
            s.modifyCad src fun p =>
              { p with sketch := { p.sketch with hold? := some { h with tabs } } }
        (s, c.push .redraw)
    | _, _, _ => (s, #[])

/-! ## Drawing -/

/-- The spots of the places `draft`: a place that is exactly that of a point stands for it. -/
private def spots (d : Cad.SketchData) (draft : Array (Float × Float)) : Array Cad.Spot :=
  draft.map fun p =>
    match (Array.range d.entities.size).find? fun i => d.at? i == some p with
    | some i => .old i
    | none => .new p.1 p.2

/-- The digits of a place in the view of `src`. -/
private def digitsOf (s : State) (src : System.FilePath) : Nat :=
  Cad.digitsFor (2 * (((s.paneOf? src).map (·.camera.half)).getD 1) / 400)

/-- The point of the sketch at which the chain drawn last ends, when the tool goes on from there. -/
private def chainStart? (p : Cad.Pane) (d : Cad.SketchData) : Option (Float × Float) := do
  let (x, y) ← p.sketch.chain?
  guard (p.sketch.tool.chains && p.sketch.draft.isEmpty)
  let far (q : Float × Float) : Float := ((q.1 - x) ^ 2 + (q.2 - y) ^ 2).sqrt
  let near := ((Array.range d.entities.size).filterMap d.at?).foldl
    (init := (none : Option (Float × Float))) fun b q => if b.all (far q < far ·) then some q else b
  near.filter (far · ≤ p.camera.half * 0.03)

/-- Writes the entity of the tool on the places `draft`. With `goesOn` the next segment or arc
starts at the last of them. -/
private def finishDraft (s : State) (src : System.FilePath) (kind : Cad.EntityKind)
    (draft : Array (Float × Float)) (closed : Bool) (goesOn : Bool := false) :
    State × Array Cmd :=
  let digits := s.digitsOf src
  let r? := if kind != .circle then none else do
    let (c, p) := (← draft[0]?, ← draft[1]?)
    return ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2).sqrt
  let places := if kind == .circle then draft.extract 0 1 else draft
  let (s, c) := s.gesture src fun d lines => do
    let g ← d.drawing lines kind (spots d places) digits r? closed
    return (g, "")
  let chain? := if goesOn then draft.back? else none
  (s.modifyCad src fun p => { p with sketch := { p.sketch with draft := #[], chain? } }, c)

/-- Keeps the places `draft` of the tool. -/
private def holdDraft (s : State) (src : System.FilePath) (draft : Array (Float × Float)) :
    State × Array Cmd :=
  (s.modifyCad src fun p => { p with sketch := { p.sketch with draft, note := "" } }, #[.redraw])

/-- A click of the tool that draws a `kind`, or a run of segments (`run`), at `place`, on the point
`on?` when there is one. -/
private def drawClick (s : State) (src : System.FilePath) (kind : Cad.EntityKind)
    (run : Bool) (place : Float × Float) (on? : Option Nat) (double : Bool) :
    State × Array Cmd := Id.run do
  let d ← match s.sketchFresh? src with
    | .error why => return s.noteCad src why
    | .ok (d, _) => pure d
  let some p := s.paneOf? src | return (s, #[])
  let place := (on?.bind d.at?).getD place
  let draft := match chainStart? p d with
    | some q => #[q]
    | none => p.sketch.draft
  -- the end of an arc goes onto its circle
  let place := if kind == .arc && draft.size == 2 && on?.isNone then
      let ((cx, cy), (ax, ay)) := (draft[0]!, draft[1]!)
      let r := ((ax - cx) ^ 2 + (ay - cy) ^ 2).sqrt
      let n := ((place.1 - cx) ^ 2 + (place.2 - cy) ^ 2).sqrt
      if n > 0 then (cx + (place.1 - cx) / n * r, cy + (place.2 - cy) / n * r) else place
    else place
  if run then
    if draft.isEmpty then return s.holdDraft src #[place]
    if draft.back? == some place || double then
      return if draft.size < 2 then s.holdDraft src draft else s.finishDraft src kind draft false
    if draft.size > 2 && draft[0]? == some place then return s.finishDraft src kind draft true
    let draft := draft.push place
    -- a point of the sketch ends the run
    return if on?.isSome then s.finishDraft src kind draft false else s.holdDraft src draft
  if draft.contains place then return s.noteCad src "Click another place"
  let draft := draft.push place
  let needs := if kind == .circle then 2 else kind.points
  return if draft.size ≥ needs then s.finishDraft src kind draft false else s.holdDraft src draft

/-- Asks for a number with the prompt `prompt`, `now` written in it. The command `c` runs again with
the answer (`State.pickAccepted?`). -/
private def askNumber (s : State) (prompt now row : String) (c : Command) : State × Array Cmd :=
  ((s.openQuickPick (.input prompt fun _ => some c) (query := now)).withInputRow row, #[])

/-- Writes the rectangle of the tool that begins at the centre, as large as `sizes?` says or as it
is drawn. -/
private def finishCentred (s : State) (src : System.FilePath)
    (sizes? : Option (String × Option String)) : State × Array Cmd :=
  let digits := s.digitsOf src
  let draft := ((s.paneOf? src).map (·.sketch.draft)).getD #[]
  s.gesture src (fun d lines => do
      let (some c, some p) := ((spots d draft)[0]?, draft[1]?)
        | throw "Click the centre and a corner"
      return (← d.centreRectangle lines c p digits sizes?, ""))
    ({ · with draft := #[] })

/-- The tool that draws a rectangle from its centre, once a corner is placed: asks for the size, and
writes the rectangle with the answer. An answer that is no size is asked again. -/
def sketchCentred (s : State) (src : System.FilePath) : State × Array Cmd :=
  let accepted := s.pickAccepted?
  let s := { s with pickAccepted? := none }
  let ask (prompt now : String) : State × Array Cmd :=
    s.askNumber prompt now "[Draw]" (.cadSketchTool .centreRectangle)
  match accepted with
  | some text =>
    match Cad.sizesOf text with
    | .error why => ask why text.trimAscii.toString
    | .ok sizes => s.finishCentred src (some sizes)
  | none =>
    let draft := ((s.paneOf? src).map (·.sketch.draft)).getD #[]
    match draft[0]?, draft[1]? with
    | some c, some p =>
      match Cad.sizesDrawn c p (s.digitsOf src) with
      | .error why => s.noteCad src why
      | .ok (w, h) => ask "Width x height, or one number for equal sides (57)" s!"{w} x {h}"
    | _, _ => s.noteCad src "Click the centre and a corner"

/-- A click of the tool that draws a rectangle from its centre, at `place`, on the point `on?` when
there is one: the centre, then the corner, which can be clicked again until the size is given. -/
private def centreClick (s : State) (src : System.FilePath) (place : Float × Float)
    (on? : Option Nat) : State × Array Cmd :=
  match s.sketchFresh? src with
  | .error why => s.noteCad src why
  | .ok (d, _) =>
    let place := (on?.bind d.at?).getD place
    match (((s.paneOf? src).map (·.sketch.draft)).getD #[])[0]? with
    | none => s.holdDraft src #[place]
    | some c =>
      match Cad.sizesDrawn c place (s.digitsOf src) with
      | .error why => s.noteCad src why
      | .ok _ => (s.holdDraft src #[c, place]).1.sketchCentred src

/-- A click of the tool for a rectangle or for an arc through three points, at `place`, on the point
`on?` when there is one. -/
private def placeClick (s : State) (src : System.FilePath) (place : Float × Float)
    (on? : Option Nat) : State × Array Cmd := Id.run do
  let d ← match s.sketchFresh? src with
    | .error why => return s.noteCad src why
    | .ok (d, _) => pure d
  let some p := s.paneOf? src | return (s, #[])
  let place := (on?.bind d.at?).getD place
  let draft := match chainStart? p d with
    | some q => #[q]
    | none => p.sketch.draft
  if draft.contains place then return s.noteCad src "Click another place"
  let draft := draft.push place
  let arc := p.sketch.tool == .arc3
  if draft.size < (if arc then 3 else 2) then return s.holdDraft src draft
  let digits := s.digitsOf src
  let at_ := spots d draft
  let (s', c) := s.gesture src fun d lines => do
    let g ← if arc then d.arcThrough lines at_[0]! at_[1]! draft[2]! digits
      else d.rectangle lines at_[0]! at_[1]! digits
    return (g, "")
  -- (a place that gives no arc is clicked again, and the ones before it stay)
  if ((s'.paneOf? src).map (·.sketch.note)).any (!·.isEmpty) then
    return (s'.modifyCad src fun p =>
      { p with sketch := { p.sketch with draft := draft.pop } }, c)
  let chain? := if arc then draft[1]? else none
  return (s'.modifyCad src fun p =>
    { p with sketch := { p.sketch with draft := #[], chain? } }, c)

/-- What tells the edge `e` of the part behind the sketch in the source, and whether it is a circle:
the names of its two faces. -/
private def edgePick (sc : Cad.SceneData) (e : Nat) : Except String (String × Bool) := do
  let part := sc.scene.edgeParts.getD e {}
  let #[a, b] := part.faces.map (sc.scene.faces.getD · {})
    | throw "This edge does not lie between two faces, so it has no name"
  let (some x, some y) := (a.names[0]?, b.names[0]?)
    | throw "A face beside this edge has no name, so the source cannot tell the edge"
  let round := a.surface != "plane" || b.surface != "plane"
  let all := sc.scene.edgesBetween part.faces
  let named := s!".edge {x.quote} {y.quote}"
  if all.size ≤ 1 then return (named, round)
  -- several edges between the two faces are counted along the line on which they lie
  let many := s!"There are {all.size} edges between the same two faces, and this one cannot be told"
  if round then throw many
  let (some n, some m) := (sc.scene.faceFrame? (part.faces[0]!), sc.scene.faceFrame? part.faces[1]!)
    | throw many
  let along := Cad.V.cross n.k m.k
  let place (i : Nat) : Float :=
    let ps := sc.scene.edges.getD i .empty
    if ps.size < 3 then 0 else Cad.V.dot ⟨ps.get! 0, ps.get! 1, ps.get! 2⟩ along
  let before := (all.filter fun i => place i < place e).size
  return (s!"{named} (nth := {before + 1}) (count := {all.size})", round)

/-- A click of the tool that takes an edge of the part behind the sketch. -/
def sketchTake (s : State) (a : Cad.At) : State × Array Cmd :=
  let hit? := (s.cadHits a).findSome? fun h => match h.part with
    | .edge e => some e
    | .face _ => none
  match (s.paneOf? a.src).bind (·.shownScene?), hit? with
  | none, _ => s.noteCad a.src "There is no part behind this sketch"
  | _, none => s.noteCad a.src "Click an edge of the part"
  | some sc, some e =>
    match edgePick sc e with
    | .error why => s.noteCad a.src why
    | .ok (pick, round) => s.gesture a.src fun d lines => do
      return (← d.taking lines pick round, "")

/-! ## The layer -/

/-- The first place of a run of segments that is not a point yet, when the pointer is over it. -/
private def onFirst? (p : Cad.Pane) (g : Cad.Pane.Geom) (at_ : Float × Float) :
    Option (Float × Float) := do
  let first ← p.sketch.draft[0]?
  let q := Cad.screenOf ((p.sketch.data?.map (·.frame)).getD {}) p.camera g first
  guard (((q.1 - at_.1) ^ 2 + (q.2 - at_.2) ^ 2).sqrt ≤ Cad.pointReach)
  return first

/-- The button is up. An answered move has already been written. Otherwise mark the drag
for the answer to its last move. Neither path makes an edit. -/
def sketchLetGo (s : State) (src : System.FilePath) : State × Array Cmd :=
  let p := (s.paneOf? src).getD {}
  let q := p.sketch
  match q.hold? with
  | none => (s, #[])
  | some h =>
    if s.tabsOf src != h.tabs then (s.modifyCad src dropped).noteCad src elsewhereText else
    if q.drag?.isNone || !p.moves.waits then
      ((s.modifyCad src dropped).takeTextNow src, #[.redraw])
    else
      (s.modifyCad src fun p =>
        { p with sketch := { p.sketch with hold? := some { h with released := true } } },
       #[.redraw])

/-- A new answer may edit the text once. A refusal or malformed answer can finish a released
drag, but has no numbers to write. An earlier answer cannot replay the current drag's edit. -/
def sketchAnswered (before after : State) (src : System.FilePath) (size? : Option Nat) :
    State × Array Cmd :=
  let p := (after.paneOf? src).getD {}
  if ((before.paneOf? src).getD {}).moves.settled < p.moves.settled then
    if size?.any (fun n => p.sketch.data?.any (·.values.size == n)) then after.sketchFollow src
    else if p.sketch.hold?.any (·.released) then after.sketchLetGo src else (after, #[])
  else (after, #[])

/-- Adds the constraint `k` to the entities selected in the view of `src`. -/
def sketchConstrain (s : State) (src : System.FilePath) (k : Cad.ConstraintKind) :
    State × Array Cmd :=
  let accepted := s.pickAccepted?
  let s := { s with pickAccepted? := none }
  let p := (s.paneOf? src).getD {}
  let digits := Cad.digitsFor (2 * p.camera.half / 400)
  let picked := p.sketch.picked
  let row := "[Constrain]"
  let write (number : String) : State × Array Cmd :=
    if let (.angle, some why) := (k, Cad.angleRefused? number) then
      s.askNumber why number.trimAscii.toString row (.cadConstrain k)
    else
    s.gesture src (fun d lines => return (← d.constraining lines k picked number digits, ""))
      ({ · with settling := true })
  if !k.asks then write "" else
  match accepted with
  | some number => write number
  | none =>
    match s.sketchFresh? src with
    | .error why => s.noteCad src why
    | .ok (d, _) =>
      if (k.order? d.entities picked).isNone then s.noteCad src s!"{k.word}: select {k.needs}" else
      let now := ((d.measure? k picked).bind (Cad.written · digits)).getD ""
      let now := if now.startsWith "(" then ((now.drop 1).dropEnd 1).copy else now
      s.askNumber s!"{k.word}, a number as Lean reads it (5, 1/3, √2 + 1)" now row
        (.cadConstrain k)

/-- Changes the number of the constraint selected in the view, or of the one about the entities
selected. Entities without one get their obvious dimension (`Cad.SketchData.obvious`), and the field
for its number opens. -/
def sketchDimension (s : State) (src : System.FilePath) : State × Array Cmd :=
  let accepted := s.pickAccepted?
  let s := { s with pickAccepted? := none }
  let q := ((s.paneOf? src).getD {}).sketch
  match s.sketchFresh? src with
  | .error why => s.noteCad src why
  | .ok (d, lines) =>
    match d.numbered? q with
    | none =>
      if q.rule?.isSome then s.noteCad src "This constraint has no number" else
      if (d.numbersOf q.picked).size > 1 then
        s.noteCad src "Several numbers are about this. Click the one to change, in the picture or \
          in the list"
      else
      match (do if let some why := d.locked? then throw why else d.obvious q.picked) with
      | .error why => s.noteCad src why
      | .ok (k, is) =>
        (s.modifyCad src fun p => { p with sketch := { p.sketch with picked := is, note := "" } })
          |>.sketchConstrain src k
    | some k =>
      let angle := (d.constraints[k]?).any d.isAngle
      let ask (prompt now : String) : State × Array Cmd :=
        s.askNumber prompt now "[Change]" .cadSketchDimension
      match accepted with
      | some number =>
        if let (true, some why) := (angle, Cad.angleRefused? number) then
          ask why number.trimAscii.toString
        else
        s.gesture src (fun d lines => return (← d.dimensioned lines k number, ""))
          ({ · with settling := true })
      | none =>
        let now := ((d.constraints[k]?).bind (·.number? lines)).getD ""
        let now := if !angle then now else
          let t := Cad.bare now
          if t.startsWith "-" then ((t.drop 1).trimAscii).toString else t
        ask s!"New number of: {(d.constraints[k]!).text}" now

/-- The mouse of sketch mode under the row of tools. `none` means that the event is not for it. -/
private def sketchMouseHere (s : State) (a : Cad.At) (m : Mouse) : Option (State × Array Cmd) := do
  let p := s.cur.cad
  if !p.picksSketch then none
  let d ← p.sketch.data?
  let l := layout s
  let g ← RunCad.geom? l p
  let r ← RunCad.picturePt? l p
  let row? := d.rowUnder? (r.x, r.y, r.w, r.h) a.x a.y
  -- a constraint is under the pointer by its row, or by its number where no point is nearer
  let rule? := row? <|> do
    guard (p.sketch.tool == .select && (d.under? p.camera g (a.x, a.y) (pointsOnly := true)).isNone)
    d.numberUnder? p.camera g (p.text.splitOn "\n").toArray (a.x, a.y)
  let at_ := (a.x, a.y)
  let place? := Cad.onPlane? d.frame p.camera a.u a.v
  let set (s : State) (f : Cad.SketchPane → Cad.SketchPane) : State × Array Cmd :=
    (s.modifyCad a.src fun p => { p with sketch := f p.sketch }, #[.redraw])
  -- the tool that takes edges points at the part behind the sketch
  let onPart := p.sketch.tool == .take && row?.isNone && p.owner != some .sketch
  match m.kind with
  | .press =>
    if m.button != .left then none
    if onPart then return s.sketchTake a
    if let some k := rule? then
      let c ← d.constraints[k]?
      -- a click selects the constraint, and the view keeps the keys
      if m.clicks < 2 then
        return set s fun q => { q with rule? := some k, picked := #[], hold? := none, note := "" }
      -- a second one changes its number, or leads from its row to its statement
      if p.outOfDate then return s.noteCad a.src readingText
      if row?.isNone then return s.sketchDimension a.src
      let ((line, col), _) ← c.range?
      return s.pushNav.jumpToLoc ⟨a.src, ⟨line, col⟩⟩
    let draw (kind : Cad.EntityKind) (run : Bool) : State × Array Cmd :=
      match place? with
      | none => s.noteCad a.src "Turn the view to see the sketch's plane"
      | some place =>
        let first? := if run then onFirst? p g at_ else none
        let on? := if first?.isSome then none else d.under? p.camera g at_ (pointsOnly := true)
        s.drawClick a.src kind run (first?.getD place) on? (m.clicks > 1)
    match p.sketch.tool with
    | .draw kind => return draw kind false
    | .run => return draw .segment true
    | .arc3 | .rectangle =>
      match place? with
      | none => return s.noteCad a.src "Turn the view to see the sketch's plane"
      | some place =>
        return s.placeClick a.src place (d.under? p.camera g at_ (pointsOnly := true))
    | .centreRectangle =>
      match place? with
      | none => return s.noteCad a.src "Turn the view to see the sketch's plane"
      | some place =>
        return s.centreClick a.src place (d.under? p.camera g at_ (pointsOnly := true))
    | .take => return s.sketchTake a
    | .select =>
      let some i := d.under? p.camera g at_
        | return set s fun k => { k with picked := #[], rule? := none, note := "" }
      let more := m.mods.shift || m.mods.cmd
      let picked := if !more then #[i] else
        if p.sketch.picked.contains i then p.sketch.picked.filter (· != i)
        else p.sketch.picked.push i
      let isPoint := (d.entities[i]?).any (·.kind == .point)
      let (hold?, note) := if more || !isPoint then (none, "") else
        match s.sketchFresh? a.src with
        | .ok (data, lines) => (some (s.holdOf a.src i at_ data lines), "")
        | .error why => (none, why)
      return (s.modifyCad a.src fun p =>
        { p with
          moves := p.moves.begin
          sketch := { p.sketch with picked, rule? := none, hold?, drag? := none, note } },
        #[.redraw])
  | .drag =>
    if m.button == .none then
      -- the pointer moves with no button held; a press whose release went elsewhere ends here
      if p.sketch.hold?.any (!·.released) then return s.sketchLetGo a.src
      if onPart then none
      let pointed := match rule? with
        | some k => ((d.constraints[k]?).map (·.entities)).getD #[]
        | none => (d.under? p.camera g at_).toArray
      let drawing := p.sketch.tool != .select
      if pointed == p.sketch.pointed && rule? == p.sketch.ruleAt? && !drawing then return (s, #[])
      return set s fun k =>
        { k with pointed, ruleAt? := rule?, pointer? := if drawing then place? else none }
    if m.button != .left || p.owner != some .sketch then none
    let some h := p.sketch.hold? | return (s, #[])
    if h.released then return (s, #[])
    let far := ((at_.1 - h.from_.1) ^ 2 + (at_.2 - h.from_.2) ^ 2).sqrt
    if p.sketch.drag?.isNone && far < dragSlop then return (s, #[])
    let some place := place? | return (s, #[])
    match h.data.entities[h.point]? with
    | some e =>
      if e.state == .fixed && p.sketch.drag?.isNone then
        return set s fun k =>
          { k with hold? := none, note := s!"The point {e.name} is fixed by the constraints" }
      return (s.modifyCad a.src fun p =>
        { p with
          moves := p.moves.next
          sketch := { p.sketch with drag? := some h.point, dragAt := place } }, #[.redraw])
    | none => return (s, #[])
  | .release =>
    if m.button != .left || p.owner != some .sketch then none
    return s.sketchLetGo a.src
  | _ => none

/-- A new press must not discard a drag still waiting for its last move. -/
def sketchMouse (s : State) (a : Cad.At) (m : Mouse) : Option (State × Array Cmd) :=
  if s.cur.cad.picksSketch && m.kind == .press && m.button == .left &&
      s.cur.cad.sketch.hold?.any (·.released) then
    some (s.noteCad a.src "Waiting for the last move. Press Escape to cancel this drag.")
  else s.sketchMouseHere a m

/-- Deletes what is selected in the view of `src`: the constraint selected and nothing else, or the
entities selected with what depends on them. -/
def sketchDelete (s : State) (src : System.FilePath) : State × Array Cmd :=
  let q := ((s.paneOf? src).getD {}).sketch
  let (picked, cs) := if let some k := q.rule? then (#[], #[k]) else (q.picked, #[])
  s.gesture src (fun d lines => d.deletion lines picked cs) fun k =>
    { k with picked := #[], pointed := #[], rule? := none, ruleAt? := none }

/-- The keys of sketch mode. `none` means that the key is not for it. -/
def sketchKey (s : State) (k : Key) : Option (State × Array Cmd) := do
  let p := s.cur.cad
  let src ← s.cur.kind.cadSrc?
  if !p.picksSketch then none
  let set (f : Cad.SketchPane → Cad.SketchPane) : State × Array Cmd :=
    (s.modifyCad src fun p => { p with sketch := f p.sketch }, #[.redraw])
  let q := p.sketch
  match k with
  | .esc =>
    if q.hold?.isSome then return s.sketchDragBack src
    -- what is drawn of a run stays: it is written, as Enter does
    if q.tool == .run && q.draft.size ≥ 2 then
      return s.finishDraft src .segment q.draft false
    if q.tool == .centreRectangle && q.draft.size == 2 then return s.finishCentred src none
    if !q.draft.isEmpty || q.chain?.isSome then
      return set fun k => { k with draft := #[], chain? := none, note := "" }
    if q.tool != .select then return set fun k => { k with tool := .select, note := "" }
    -- with nothing left to give up, the view stays open
    return set fun k => { k with picked := #[], rule? := none, note := "" }
  | .enter =>
    if q.tool == .centreRectangle && q.draft.size == 2 then return s.finishCentred src none
    if q.tool != .run || q.draft.size < 2 then none
    return s.finishDraft src .segment q.draft false
  | .delete | .backspace =>
    if q.picked.isEmpty && q.rule?.isNone then none
    return s.sketchDelete src
  | _ => none

/-- An update of the view of `src` when it was given a sketch: the first one of the sketch picked is
seen square to its plane, in the middle of the view. -/
def sketchShown (s : State) (src : System.FilePath) : State :=
  s.modifyCad src fun p =>
    match p.sketch.data? with
    | some d =>
      if p.manualFrame || p.fitted || !p.picksSketch then p else
      { p with camera := p.cameraAt d, fitted := true, manualFrame := false }
    | none => p

/-- Shows a sketch of the view, seen square to its plane, or turns to the sketch shown: that of the
first `#sketch` command, or the last sketch among the features. -/
def sketchMode (s : State) (src : System.FilePath) : State × Array Cmd :=
  let s := if s.cur.cad.picksSketch then s else
    match s.cur.cad.solids.findIdx? (·.sketch) with
    | some i => (s.cadPick i).1
    | none =>
      match s.cur.cad.parts.list?.bind (·.features.findRev? fun f => f.kind == .sketch && !f.broken)
        with
      | some f => s.cadShowPart src (some f.decl)
      | none => s
  if !s.cur.cad.picksSketch then
    s.say "This document has no sketch yet (Sketch in the ribbon makes one)" else
  (s.modifyCad src fun p =>
    match p.sketch.data? with
    | some d => { p with camera := p.cameraAt d, fitted := true, manualFrame := false }
    | none => { p with fitted := false }, #[.redraw])

/-- Takes the tool `tool` in the view of `src`. A run of segments and a rectangle from its centre
that are not written yet are written, and a tool that draws chains goes on from the end of the run.
The tool of a rectangle whose size is still open asks for the size. -/
def sketchTool (s : State) (src : System.FilePath) (tool : Cad.SketchTool) :
    State × Array Cmd :=
  let q := ((s.paneOf? src).getD {}).sketch
  let sized := q.tool == .centreRectangle && q.draft.size == 2
  if sized && tool == .centreRectangle then s.sketchCentred src else
  let s := { s with pickAccepted? := none }
  let (s, c) := if q.tool == .run && q.draft.size ≥ 2 && tool != .run then
      s.finishDraft src .segment q.draft false (goesOn := tool.chains)
    else if sized then s.finishCentred src none
    else (s, #[])
  (s.modifyCad src fun p =>
    let q := p.sketch
    let on := tool.chains && q.tool.chains
    let draft := if on then q.draft.extract 0 1 else #[]
    let chain? := if on then q.chain? else none
    { p with sketch := { q with tool, draft, chain?, pointer? := none } }, c.push .redraw)

/-- Marks what is selected in the view of `src` as construction, or as edges again. -/
def sketchMark (s : State) (src : System.FilePath) : State × Array Cmd :=
  let picked := ((s.paneOf? src).map (·.sketch.picked)).getD #[]
  s.gesture src fun d lines => d.marking lines picked

/-- Leaves the sketch of the view of `src`: a run that is not written yet is written, and the view
shows the part again as it was seen before, or from a corner when it was not. -/
def sketchFinish (s : State) (src : System.FilePath) : State × Array Cmd :=
  let q := ((s.paneOf? src).getD {}).sketch
  let (s, c) := if q.tool == .run && q.draft.size ≥ 2 then
      s.finishDraft src .segment q.draft false
    else if q.tool == .centreRectangle && q.draft.size == 2 then s.finishCentred src none
    else (s, #[])
  let s := (s.cadShowPart src none).modifyCad src fun p =>
    -- the sketch of a `#sketch` command gives its place to a solid
    let p := if !p.picksSketch then p else
      { p with pick := (p.solids.find? (!·.sketch)).map (·.decl) }
    if p.manualFrame then p.arriving else
    let p : Cad.Pane := match q.before? with
      | some camera => { p with camera, fitted := true }
      | none =>
        -- (nothing was seen before the sketch: what comes next is seen from a corner)
        if p.picksSketch then { p with fitted := false } else
        { p with camera := p.camera.standard .iso, fitted := false }
    p.arriving
  (s, c.push .redraw)

end State

namespace RunSketch

/-- The commands of sketch mode. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) := do
  match c with
  | .cadSketchMode | .cadSketchTool _ | .cadConstrain _ | .cadSketchDelete
  | .cadSketchDimension | .cadSketchMark | .cadSketchFinish => pure ()
  | _ => none
  let some src := s.cur.kind.cadSrc?
    | return { s with pickAccepted? := none }.say "Sketch commands act on a CAD view"
  if let .cadSketchMode := c then return s.sketchMode src
  if !s.cur.cad.picksSketch then
    return { s with pickAccepted? := none }.say "The CAD view shows no sketch"
  match c with
  | .cadSketchTool tool => return s.sketchTool src tool
  | .cadSketchMark => return s.sketchMark src
  | .cadSketchFinish => return s.sketchFinish src
  | .cadConstrain k => return s.sketchConstrain src k
  | .cadSketchDelete => return s.sketchDelete src
  | .cadSketchDimension => return s.sketchDimension src
  | _ => none

end RunSketch

/-- The mouse of sketch mode: the row of tools, whose commands `run` runs (`Command.run`), then the
sketch. `none` means that the event is not for it. -/
def State.sketchLayer (run : Command → State → State × Array Cmd) (s : State) (a : Cad.At)
    (m : Mouse) : Option (State × Array Cmd) := do
  let p := s.cur.cad
  if !p.picksSketch then none
  let hit? : Option (Nat × SketchBar.Button) := do
    guard (p.sketch.hold?.isNone && (m.kind == .press || m.button == .none))
    let r ← RunCad.picturePt? (layout s) p
    let bs := SketchBar.buttons (← p.sketch.data?) p.sketch
    let i ← SketchBar.under? r bs a.x a.y
    return (i, ← bs[i]?)
  let bar (at_ : Option Nat) : State :=
    if p.sketch.barAt == at_ then s else
    s.modifyCad a.src fun p => { p with sketch := { p.sketch with barAt := at_ } }
  match m.kind, hit? with
  | .press, some (i, b) =>
    if m.button == .left then run b.command (bar i) else (bar i).sketchMouse a m
  | .drag, some (i, _) =>
    -- nothing of the sketch is under the pointer
    return ((bar i).modifyCad a.src fun p =>
      { p with sketch := { p.sketch with pointed := #[], axisAt? := none, pointer? := none } },
      #[.redraw])
  | .drag, none =>
    if p.sketch.barAt.isNone then s.sketchMouse a m else
    return ((bar none).sketchMouse a m).getD (bar none, #[.redraw])
  | _, _ => s.sketchMouse a m

end Ideil.UI
