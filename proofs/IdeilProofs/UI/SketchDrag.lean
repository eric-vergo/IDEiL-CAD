/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.RunSketch
import IdeilProofs.Core.Undo

/-!
# Which undo step belongs to a sketch drag

A press remembers each tab's lines, physical line breaks and history. An answer may return
to that press or write a single change from it. Escape restores it. A release makes no edit.
The comparison below includes both editor groups, in order. It does not model solver arithmetic,
native events, a disk write or the rest of the event loop.
-/

namespace IdeilProofs.UI.SketchDrag

open Ideil.Core Ideil.UI

/-- The text and physical line breaks of a tab, and all its undo and redo steps. -/
abbrev Contents := Array String × Endings × Undo

/-- What a user can still edit or take back in this tab. -/
def contents (d : EditorDoc) : Contents := (d.buf.lines, d.layout.endings, d.undo)

/-- The same observations in both groups, with their dividing point. -/
def view (s : State) := (s.docs.size, s.allDocs.map contents)

/-- The text and physical line breaks of the press, with the complete stacks then. -/
def original (b : Cad.DragBase) : Contents := (b.buf.lines, b.ends, b.undo)

/-- A single step from the press. The old steps survive in order up to the editor's trim.
Undo gives the press buffer and redo restores the displayed lines. -/
def OneStep (b : Cad.DragBase) (d : EditorDoc) : Prop :=
  d.buf.lines ≠ b.buf.lines ∧ d.undo.future = [] ∧
    ∃ st tail u v r, d.undo.past = st :: tail ∧ tail <+: b.undo.past ∧
      d.undo.undo d.buf = some (u, b.buf) ∧ u.redo b.buf = some (v, r) ∧ r.lines = d.buf.lines

/-- Every successful write is either a return or one step from the original press. -/
def Ownership : Prop :=
  ∀ (s : State) src (h : Cad.DragText) g d b t, State.holds src d = true →
    h.bases.find? (·.key == (d.uid, d.incarnation)) = some b →
    s.dragTab src h g d = .ok t →
      contents t = original b ∨ (g ≠ none ∧ OneStep b t)

/-- Escape or an exact return restores even the steps a provisional move trimmed away.
The incoming tab may have arbitrary text, undo and redo. -/
def Restore : Prop :=
  ∀ (s : State) src (h : Cad.DragText) d b, State.holds src d = true →
    h.bases.find? (·.key == (d.uid, d.incarnation)) = some b →
      ∃ t, s.dragTab src h none d = .ok t ∧ contents t = original b

/-- Each tab keeps its place in its own group. The edit is applied to the tab already at that
place, and a tab of another document is unchanged. -/
def BothGroups : Prop :=
  ∀ (s : State) src h g t c, s.dragTabs src h g = .ok (t, c) →
    t.docs.size = s.docs.size ∧ t.allDocs.size = s.allDocs.size ∧
      ∀ (i : Nat) d, s.allDocs[i]? = some d →
        ∃ e, t.allDocs[i]? = some e ∧ s.dragTab src h g d = .ok e ∧
          (State.holds src d = false → e = d)

/-- A changed collection of source tabs or edit generations refuses the entire action. -/
def InterveningEdit : Prop :=
  ∀ (s : State) src (h : Cad.DragText) g, s.tabsOf src ≠ h.tabs →
    s.dragTabs src h g = .error RunSketch.elsewhereText

/-- All tabs are still on the expected generation of a known document incarnation. -/
def Current (s : State) (src : System.FilePath) (h : Cad.DragText) : Prop :=
  s.tabsOf src = h.tabs ∧ (h.bases.toList.map Cad.DragBase.key).Nodup ∧
    ∀ d ∈ s.allDocs, State.holds src d = true →
    (h.bases.find? (·.key == (d.uid, d.incarnation))).isSome

/-- Two source tabs with the same identity cannot use each other's history. -/
def Duplicate : Prop :=
  ∀ (s : State) src (h : Cad.DragText) g, ¬ (h.bases.toList.map Cad.DragBase.key).Nodup →
    (s.dragTabs src h g).toOption = none

/-- A press on distinct tabs is current. While current, a cancellation always succeeds. -/
def Available : Prop :=
  ∀ (s : State) src,
    (((s.dragText src).bases.toList.map Cad.DragBase.key).Nodup →
      Current s src (s.dragText src)) ∧
    ∀ h, Current s src h → ∃ u c, s.dragTabs src h none = .ok (u, c)

/-- A release never spends a step, including when another move is still outstanding. -/
def Release : Prop :=
  ∀ (s : State) src, view (s.sketchLetGo src).1 = view s

/-- A late reply after Escape cannot apply the abandoned gesture to the text. -/
def Cancelled : Prop :=
  ∀ (s : State) src, (s.paneOf? src).bind (·.sketch.hold?) = none →
    s.sketchFollow src = (s, #[])

/-- The tab edits visible after an accepted operation. The view may change its camera, move
count, selection and pending work independently of these observations. -/
def Written (s t : State) (src : System.FilePath) (h : Cad.SketchHold)
    (g : Option Cad.Gesture) : Prop :=
  ∃ u c, s.dragTabs src h.toDragText g = .ok (u, c) ∧ view t = view u

/-- Escape uses the actual hold or preserves every tab if its transaction is no longer valid. -/
def Escape : Prop :=
  ∀ (s : State) src h, (s.paneOf? src).bind (·.sketch.hold?) = some h →
    let t := (s.sketchDragBack src).1
    match s.dragTabs src h.toDragText none with
    | .ok (u, _) => view t = view u
    | .error _ => view t = view s

/-- A move accepted with the numbers of the press restores the tabs without even formatting
the numbers. This includes an answer that arrives after the button went up. -/
def Return : Prop :=
  ∀ (s : State) src p h point d, s.paneOf? src = some p → p.sketch.hold? = some h →
    p.sketch.drag? = some point → p.sketch.data? = some d →
    (d.decl != h.data.decl || d.values.size != h.data.values.size) = false →
    (d.values.data == h.data.values.data) = true →
      let t := (s.sketchFollow src).1
      match s.dragTabs src h.toDragText none with
      | .ok (u, _) => view t = view u
      | .error _ => view t = view s

/-- Every follow-up from the view either preserves the contents of both groups or writes
through the guarded transaction with the hold of this drag. -/
def Follow : Prop :=
  ∀ (s : State) src h, (s.paneOf? src).bind (·.sketch.hold?) = some h →
    let t := (s.sketchFollow src).1
    view t = view s ∨ ∃ g, Written s t src h g

/-- An answer that does not advance the accepted move count cannot write, even when the user
has already started another drag. -/
def OldAnswer : Prop :=
  ∀ (s t : State) src size?, ((t.paneOf? src).getD {}).moves.settled ≤
    ((s.paneOf? src).getD {}).moves.settled → s.sketchAnswered t src size? = (t, #[])

/-- A failed move or an answer with the wrong number of coordinates cannot make a text edit. -/
def NoValues : Prop :=
  ∀ (s t : State) src (size? : Option Nat),
    let p := (t.paneOf? src).getD {}
    size?.any (fun n => p.sketch.data?.any (·.values.size == n)) = false →
      view (s.sketchAnswered t src size?).1 = view t

/-- The next request of a trusted view with a waiting move, a current sketch, no pending
source write and no prior failure on this request is that move. Its serial can be accepted. -/
def Requested : Prop :=
  ∀ (p : Cad.Pane) point d, p.restricted = none → p.version ≠ 0 → p.writing? = none →
    p.sketch.drag? = some point → p.sketch.data? = some d → p.moves.waits = true →
    d.version = p.version →
      let a := Cad.Ask.drag p.version d.decl p.moves.before p.moves.given point
        p.sketch.dragAt.1.toBits p.sketch.dragAt.2.toBits
      p.failure? a = none → p.next? = some a ∧ p.moves.takes p.moves.given = true

/-- A normal point press through both mouse handlers starts its own count, retires all older
moves and takes a new hold of the actual text. A toolbar button or constraint row has priority.
The hypotheses give the displayed picture, the ordinary point hit and a fresh source. -/
def Begins : Prop :=
  ∀ (s : State) (a : Cad.At) (m : Ideil.Term.Mouse) p d r i lines,
    s.paneOf? a.src = some p → s.cur.cad = p → p.picksSketch = true →
    p.sketch.hold? = none → p.sketch.data? = some d → p.sketch.tool = .select →
    m.kind = .press → m.button = .left → m.mods.shift = false → m.mods.cmd = false →
    RunCad.picturePt? (layout s) p = some r →
    SketchBar.under? r (SketchBar.buttons d p.sketch) a.x a.y = none →
    d.rowUnder? (r.x, r.y, r.w, r.h) a.x a.y = none →
    let g := p.geom r.x r.y r.w r.h
    d.under? p.camera g (a.x, a.y) true = some i →
    d.under? p.camera g (a.x, a.y) = some i → (d.entities[i]?).any (·.kind == .point) = true →
    s.sketchFresh? a.src = .ok (d, lines) →
      ∃ t q, s.sketchMouse a m = some (t, #[.redraw]) ∧
        (∀ run, s.sketchLayer run a m = some (t, #[.redraw])) ∧ t.paneOf? a.src = some q ∧
        q.moves = p.moves.begin ∧ q.sketch.drag? = none ∧
        q.sketch.hold? = some (s.holdOf a.src i (a.x, a.y) d lines)

/-- A second press while a released drag is outstanding leaves its hold, its request and its
text alone, and explains the wait. -/
def Busy : Prop :=
  ∀ (s : State) (a : Cad.At) (m : Ideil.Term.Mouse) p,
    s.paneOf? a.src = some p → p = s.cur.cad → p.picksSketch = true →
    p.sketch.hold?.any (·.released) = true → m.kind = .press → m.button = .left →
      ∃ t q, s.sketchMouse a m = some (t, #[.redraw]) ∧ t.paneOf? a.src = some q ∧
        q.sketch.hold? = p.sketch.hold? ∧ q.moves = p.moves ∧ q.asking = p.asking ∧
        q.sketch.note ≠ "" ∧ view t = view s

/-- A newly accepted answer of the right size follows the sketch exactly once.
This includes the case of an answer with the original values. -/
def Routed : Prop :=
  ∀ (before s : State) src p d, s.paneOf? src = some p → p.sketch.data? = some d →
    ((before.paneOf? src).getD {}).moves.settled < p.moves.settled →
      before.sketchAnswered s src (some d.values.size) = s.sketchFollow src

/-- A reply with the running worker and request, current sketch, a move of this drag and the
right number of coordinates advances the count and installs exactly the delivered numbers. -/
def Taken : Prop :=
  ∀ (s : State) src p d point n serial (xs : Array UInt64) note,
    s.paneOf? src = some p → p.asking = some n → p.sketch.data? = some d →
    p.sketch.drag? = some point → d.version = p.version →
    p.moves.takes serial = true → xs.size = d.values.size →
      let u := (s.cadDraggedMsg src p.sid n p.version d.decl serial xs note).1
      ∃ q, u.paneOf? src = some q ∧ p.moves.settled < q.moves.settled ∧
        q.asking = none ∧ q.moves = p.moves.took serial ∧
        q.sketch.hold? = p.sketch.hold? ∧ q.sketch.drag? = some point ∧
        q.sketch.data? = some { d with values := ⟨xs.map Float.ofBits⟩, exact := false } ∧
        q.camera = p.camera ∧ view u = view s

/-- A refusal for the old text, even of the final move of a released drag, frees the request
but keeps the entire pending move for the next reading. The refusal writes nothing. -/
def Retry : Prop :=
  ∀ (s : State) src p n v decl start serial point x y why, s.paneOf? src = some p →
    p.asking = some n → v ≠ p.version →
    let a := Cad.Ask.drag v decl start serial point x y
    let t := (s.cadFailedMsg src p.sid n a why false).1
    t.paneOf? src = some { p with asking := none } ∧
      s.sketchAnswered t src none = (t, #[]) ∧ view t = view s

/-- A late answer through both operations of the reducer. The view either has no drag in
progress, or has one which does not take this serial. -/
def Late : Prop :=
  ∀ (s : State) src sid n v decl serial xs note,
    (∀ p, s.paneOf? src = some p → p.sketch.drag? = none ∨ p.moves.takes serial = false) →
      let t := (s.cadDraggedMsg src sid n v decl serial xs note).1
      view (s.sketchAnswered t src (some xs.size)).1 = view s

/-- The actual press captures the text and both stacks for every source tab. The next press,
including one after a committed drag, takes its own snapshots afresh. -/
def Press : Prop :=
  ∀ (s : State) src d, d ∈ s.allDocs → State.holds src d = true →
    let h := s.dragText src
    d.dragBase ∈ h.bases ∧ d.dragBase.buf = d.buf ∧ d.dragBase.ends = d.layout.endings ∧
      d.dragBase.undo.past = d.undo.past ∧ d.dragBase.undo.future = d.undo.future ∧
      ∀ point at_ data lines, (s.holdOf src point at_ data lines).toDragText = h

/-- A return to the press and a release, in that order. Locate the source tab in either
group by its identity. While the drag is current, the text,
physical endings and both complete stacks at that position are the ones at the press. -/
def ReturnRelease : Prop :=
  ∀ (s : State) src p h point d (i : Nat) tab (start : EditorDoc),
    s.paneOf? src = some p → p.sketch.hold? = some h → p.sketch.drag? = some point →
    p.sketch.data? = some d →
    (d.decl != h.data.decl || d.values.size != h.data.values.size) = false →
    (d.values.data == h.data.values.data) = true →
    s.allDocs[i]? = some tab → State.holds src tab = true →
    h.bases.find? (·.key == (tab.uid, tab.incarnation)) = some start.dragBase →
    Current s src h.toDragText →
      let t := (s.sketchFollow src).1
      (view (t.sketchLetGo src).1).2[i]? =
        some (start.buf.lines, start.layout.endings, start.undo.breakGroup)

/-- With no longer the same source tabs or generations, a reply, Escape and release all
leave every tab's text, line endings and history in place. -/
def Stale : Prop :=
  ∀ (s : State) src h, (s.paneOf? src).bind (·.sketch.hold?) = some h →
    s.tabsOf src ≠ h.tabs →
      view (s.sketchFollow src).1 = view s ∧ view (s.sketchDragBack src).1 = view s ∧
        view (s.sketchLetGo src).1 = view s

/-- The isolated range writer can apply the source ranges in every tab on its own text at the
press. This is independent of the move count, grouping, routing and release logic. -/
def Writable (s : State) (src : System.FilePath) (h : Cad.DragText) (g : Cad.Gesture) : Prop :=
  ∀ d ∈ s.allDocs, State.holds src d = true →
    ∀ b, h.bases.find? (·.key == (d.uid, d.incarnation)) = some b →
      let base := d.dragBack b
      let one := { s with docs := #[{ base with undo := {} }], active := 0 }
      (one.tryGesture g).toOption.isSome

/-- A new answer with changed values arrives in both groups. Given current tabs and valid
source ranges, the text in every source tab is exactly what the range writer produced from
the press. The same is true after the button goes up. -/
def Arrives : Prop :=
  ∀ (before s : State) src p h point d g, s.paneOf? src = some p →
    ((before.paneOf? src).getD {}).moves.settled < p.moves.settled →
    p.sketch.hold? = some h → p.sketch.drag? = some point → p.sketch.data? = some d →
    (d.decl != h.data.decl || d.values.size != h.data.values.size) = false →
    (d.values.data == h.data.values.data) = false →
    h.data.moved h.lines point d.values (Cad.digitsFor (2 * p.camera.half / 400)) = .ok g →
    Current s src h.toDragText → Writable s src h.toDragText g →
    ∀ (i : Nat) tab, s.allDocs[i]? = some tab → State.holds src tab = true →
      let t := (before.sketchAnswered s src (some d.values.size)).1
      ∃ u c, s.dragTabs src h.toDragText (some g) = .ok (u, c) ∧
        view t = view u ∧ view (t.sketchLetGo src).1 = view u ∧
        ∃ b, h.bases.find? (·.key == (tab.uid, tab.incarnation)) = some b ∧
            let base := tab.dragBack b
            let one := { s with docs := #[{ base with undo := {} }], active := 0 }
            ∃ v cs, one.tryGesture g = .ok (v, cs) ∧
              (u.allDocs[i]?).map (·.buf.lines) = some v.buf.lines

/-- Case checks use the editor, a real text range, and the saved-tab protocol. -/
private def src : System.FilePath := "/work/Sketch.lean"

private def before : State :=
  let d := ({ uid := 7, doc := { path := src } } : EditorDoc).readText "place p 1 3\r\n"
  let s : State := { docs := #[d] }
  let s := (s.editRanges #[⟨⟨0, 11⟩, ⟨0, 11⟩, " -- keep"⟩] none).1
  let s := (s.editRanges #[⟨⟨0, 19⟩, ⟨0, 19⟩, " too"⟩] none).1
  s.doUndo.1

private def hold := before.dragText src

private def atX (s : State) (x : String) : Option State :=
  let h := { hold with tabs := s.tabsOf src }
  (s.dragTabs src h (some #[⟨⟨0, 8⟩, ⟨0, 9⟩, x⟩])).toOption.map (·.1)

#guard before.doc.dirty && before.undo.past.length == 1 && before.undo.future.length == 1

#guard (atX before "2").any fun t =>
  t.buf.lines == #["place p 2 3 -- keep"] && t.undo.past.length == 2 &&
    t.doUndo.1.buf.lines == before.buf.lines && t.doUndo.1.doRedo.1.buf.lines == t.buf.lines

#guard (atX before "2").any fun t =>
  t.cur.savedTab.any fun file =>
    match file.freeze with
    | .error _ => false
    | .ok r =>
      let started := file.step (.start r)
      let saved := started.step (.finish r.key r.serial true)
      started.pending.isSome && !saved.byteDirty &&
        saved.file.saved.baseline.text == "place p 2 3 -- keep\r\n"

#guard ((atX before "2").bind (atX · "1")).any fun t =>
  t.buf.lines == before.buf.lines && t.doUndo.1.buf.lines == #["place p 1 3"] &&
    t.doRedo.1.buf.lines == #["place p 1 3 -- keep too"]

#guard (atX before "2").any fun t =>
  let h := t.dragText src
  let moved := t.dragTabs src h (some #[⟨⟨0, 8⟩, ⟨0, 9⟩, "4"⟩])
  moved.toOption.any fun (u, _) =>
    u.doUndo.1.buf.lines == t.buf.lines && u.doUndo.1.doUndo.1.buf.lines == before.buf.lines

#guard (atX before "2").any fun t =>
  let h := { hold with tabs := t.tabsOf src }
  let edited := (t.editRanges #[⟨⟨0, 19⟩, ⟨0, 19⟩, " newly typed"⟩] none).1
  (edited.dragTabs src h none).toOption.isNone &&
    (edited.dragTabs src h (some #[])).toOption.isNone

#guard
  let d := before.cur.withUid 0
  let s := { before with docs := #[d] }
  (s.dragTabs src (s.dragText src) (some #[⟨⟨0, 8⟩, ⟨0, 9⟩, "2"⟩])).toOption.any
    fun (t, _) =>
      t.buf.lines == #["place p 2 3 -- keep"]

#guard
  let d := before.cur.withUid 0
  let s := { before with docs := #[d, { d with undo := {} }] }
  (s.dragTabs src (s.dragText src) none).toOption.isNone &&
    (s.dragTabs src (s.dragText src) (some #[])).toOption.isNone

#guard
  let source := "sketch do\r\n  let p ← point \"P\"\r\n  -- keep\n"
  let changed := "sketch do\r\n  let p ← point \"P\"\r\n  place p 2 3\r\n  -- keep\n"
  let d := ({ uid := 7, doc := { path := src } } : EditorDoc).readText source
  let s : State := { docs := #[d] }
  let g : Cad.Gesture := #[⟨⟨2, 0⟩, ⟨2, 0⟩, "  place p 2 3\n"⟩]
  (s.dragTabs src (s.dragText src) (some g)).toOption.any fun (t, _) =>
    let u := t.doUndo.1
    let v := u.doRedo.1
    t.cur.layout.payload.toOption == some changed && t.doc.dirty &&
      u.cur.layout.payload.toOption == some source && !u.doc.dirty &&
      v.cur.layout.payload.toOption == some changed && v.doc.dirty

/-- A worker's numbers for the one point, with the actual columns of the place above. -/
private def pointData (x : Float) : Cad.SketchData :=
  { version := 1, decl := `sk, entities := #[{ name := "p" }], values := ⟨#[x, 3]⟩
    insert? := some (0, 0, 0)
    places := #[{ point := 0, x? := some ((0, 8), (0, 9)), y? := some ((0, 10), (0, 11)) }] }

/-- The same source is open in both groups. A different document has the focus. -/
private def splitView : State :=
  let other := before.cur.withUid 18
  let nearby : EditorDoc := { uid := 17, doc := { path := "/work/Other.lean" } }
  let s := { before with
    docs := #[nearby, before.cur, State.newCadView before.cur]
    other? := some { docs := #[other], active := 0 } }
  let h := s.holdOf src 0 (0, 0) (pointData 1) before.buf.lines
  s.modifyCad src fun p => { p with moves := ⟨1, 0, 1⟩, sketch := { p.sketch with
    hold? := some h, data? := some (pointData 2), drag? := some 0 } }

private def away := (splitView.sketchFollow src).1

private def returnedPoint :=
  let s := away.modifyCad src fun p => { p with moves := ⟨2, 0, 2⟩, sketch := { p.sketch with
    drag? := some 0, data? := some (pointData 1) } }
  (s.sketchFollow src).1

private def kept (s : State) : Bool :=
  s.cur.uid == 17 && s.buf.lines == splitView.buf.lines &&
    #[s.docs[1]!, s.otherCur?.getD default].all fun d =>
      d.buf.lines == before.buf.lines && d.undo.past.length == 1 && d.undo.future.length == 1 &&
        d.doc.dirty && d.layout.separators.values == #[.crlf]

#guard away.docs[1]!.buf.lines == #["place p 2 3 -- keep"] &&
  away.otherCur?.any (·.buf.lines == away.docs[1]!.buf.lines)
#guard kept (away.sketchDragBack src).1
#guard kept (returnedPoint.sketchLetGo src).1
#guard kept (returnedPoint.sketchDragBack src).1
#guard kept ((away.sketchDragBack src).1.sketchFollow src).1

#guard (atX before "2").any fun t =>
  t.cur.savedTab.any fun file =>
    match file.freeze with
    | .error _ => false
    | .ok r =>
      let saved := (file.step (.start r)).step (.finish r.key r.serial true)
      let s := t.modifyDoc (·.installTab saved)
      let h := { hold with tabs := s.tabsOf src }
      (s.dragTabs src h none).toOption.any fun (u, _) =>
        u.buf.lines == before.buf.lines && u.doc.dirty &&
          u.cur.savedTab.any (·.file.saved.baseline.text == "place p 2 3 -- keep\r\n")

/-- A real unanswered move, including the session and request numbers of the pending call. -/
private def waiting : State :=
  splitView.modifyCad src fun p =>
    { p with sid := 8, asking := some 9, moves := ⟨2, 1, 1⟩
             solids := #[{ decl := `sk, sketch := true }], pick := some `sk
             sketch := { p.sketch with data? := some (pointData 1) } }

#guard
  let t := waiting.modifyCad src fun p =>
    { p with sketch := { p.sketch with hold? := none, drag? := none } }
  let wrong := t.modifyCad src fun p =>
    let data := { pointData 1 with decl := `another }
    { p with sketch := { p.sketch with data? := some data } }
  let after (a : Cad.Ask) :=
    let u := t.modifyCad src fun p => { p with failed := #[(a, "cannot read")] }
    (u.sketchFresh? src).toOption
  (t.sketchFresh? src).toOption.isSome && (wrong.sketchFresh? src).toOption.isNone &&
    (after (.list 0)).isSome && (after (.list 1)).isNone &&
    (after (.sketch 1 `another)).isSome && (after (.sketch 1 `sk)).isNone

/-- The two operations in the reducer for an answer with these coordinates. -/
private def deliver (s : State) (serial : Nat) (xs : Array UInt64) : State :=
  let (t, _) := s.cadDraggedMsg src 8 9 1 `sk serial xs ""
  (s.sketchAnswered t src (some xs.size)).1

private def answered (s : State) : State :=
  deliver s 2 #[(2 : Float).toBits, (3 : Float).toBits]

#guard
  let a := (answered waiting).sketchLetGo src
  let b := answered (waiting.sketchLetGo src).1
  #[a.1, b].all fun s =>
    (s.paneOf? src).any (·.sketch.hold?.isNone) &&
      #[s.docs[1]!, s.otherCur?.getD default].all fun d =>
        d.buf.lines == #["place p 2 3 -- keep"] && d.undo.past.length == 2

#guard kept (deliver waiting 1 #[(4 : Float).toBits, (3 : Float).toBits])

#guard
  let t := deliver (waiting.sketchLetGo src).1 2 #[(4 : Float).toBits]
  kept t && (t.paneOf? src).any (·.sketch.hold?.isNone)


#guard
  let s := (waiting.sketchLetGo src).1.swapped
  let t := answered s
  t.cur.uid == 18 && t.buf.lines == #["place p 2 3 -- keep"] &&
    (t.paneOf? src).any (·.sketch.hold?.isNone)

#guard
  let s := { (waiting.sketchLetGo src).1 with active := 2 }
  let down := s.sketchMouse ⟨src, 0, 0, 0, 0, 1⟩
    { kind := .press, button := .left, col := 0, row := 0 }
  down.any fun (t, _) =>
    t.cur.cad.sketch.hold?.any (·.released) && !t.cur.cad.sketch.note.isEmpty &&
      (answered t).docs[1]!.buf.lines == #["place p 2 3 -- keep"]

#guard
  let s := (waiting.sketchLetGo src).1.swapped
  let t := deliver s 2 #[(1 : Float).toBits, (3 : Float).toBits]
  (t.refreshCadViews.paneOf? src).any fun p => p.dueAt.isNone && p.sketch.hold?.isNone

end IdeilProofs.UI.SketchDrag
