/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import LeanTests.CadTree
import LeanTests.Support.CadModel

/-!
# Selected rows, boundaries and stale answers

The stub suite runs the gestures in the window of `LeanTests.CadTree` and compares the marks
of bodies and solids.
-/

namespace LeanTests.CadFresh

open Lean Ideil Ideil.UI
open LeanTests.LoftMode (T src pane rest command within send answerTo)
open LeanTests.CadTree (clickRow)

/-- Invalidation discards the selection and all names, regardless of the layer under the pointer. -/
theorem unpicked (p : Cad.Pane) :
    p.unpicked.sel = {} ∧ p.unpicked.links = none ∧ p.unpicked.picks = none ∧
    p.unpicked.loft = none ∧ p.unpicked.seek? = none := by
  simp only [Cad.Pane.unpicked]
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- While the picture is stale, a pick has neither a scene to query nor links or names to use. -/
theorem staleView (p : Cad.Pane) (h : p.outOfDate = true) :
    p.facts? = none ∧ p.shownLinks? = none ∧ p.shownPicks? = none := by
  unfold Cad.Pane.facts? Cad.Pane.shownLinks? Cad.Pane.shownPicks?
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

/-- No request for an edited or closed source outside the drag writing its own numbers. -/
theorem noDispatch (p : Cad.Pane) (h : (p.srcGone || p.dueAt.isSome) = true)
    (stopped : p.movingPoint = false) : p.next? = none := by
  simp [Cad.Pane.next?, h, stopped]

/-- A selected row precedes the other visible rows in the worker’s list. -/
private def priority (env : Environment) : IO Unit := do
  within (draws := true) (links := true) env CadTree.part do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    clickRow "drilled"
    let wanted := (← pane).parts.wanted
    unless wanted[0]? == some `drilled && wanted.contains `base &&
        (wanted.filter (· == `drilled)).size == 1 do
      throw (IO.userError s!"the selected row must come first, once: {wanted}")

/-- Keep a real pick request in flight over an edit, then undo and restart. -/
private def changes (env : Environment) : IO Unit := do
  within (draws := true) (links := true) env CadTree.part do
    let pick : T Unit := do
      modify fun w => { w with st := w.st.cadSelect src (.face 0) false }
      unless (← pane).sel.picked.size == 1 do throw (IO.userError "no initial face")
    let save : T Unit := do
      command .save
      modify fun w => { w with st := w.st.markSaved (w.st.doc.saved w.st.buf) }
      send (.tick (← get).st.nowMs)
      if (← get).st.doc.dirty then throw (IO.userError "save did not settle")
    let dropped (what : String) : T Unit := do
      let p ← pane
      unless p.sel.picked.isEmpty && p.sel.shown.isEmpty && p.shownPicks?.isNone &&
          p.shownLinks?.isNone && p.outOfDate do
        throw (IO.userError s!"{what} kept a pick or a current scene")
    pick
    let p ← pane
    let some decl := p.pick | throw (IO.userError "no part")
    let late ← answerTo (.picks p.version decl)
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    CadTree.widen "6"
    send (.tick (← get).st.nowMs)
    dropped "edit"
    save
    dropped "save while waiting"
    send (.app late)
    dropped "a late answer during the delay"
    unless (← pane).picks.isNone && (← pane).asking.isNone do
      throw (IO.userError "old names retained during the delay")
    rest
    unless (← pane).sel.picked.isEmpty do throw (IO.userError "same-number face after edit")
    pick
    command .undo
    dropped "undo"
    unless (← LoftMode.text) == CadTree.part do throw (IO.userError "undo changed the source")
    save
    dropped "save after undo"
    rest
    unless (← pane).sel.picked.isEmpty do throw (IO.userError "same-number face after undo")
    pick
    let p ← pane
    let late ← answerTo (.scene p.version decl 250)
    command .restartEngine
    dropped "restart"
    send (.app late)
    dropped "late scene after restart"
    rest
    unless !(← pane).outOfDate && (← pane).sel.picked.isEmpty do
      throw (IO.userError "selection after a new answer")
    let fresh ← pane
    let after := (← get).st.modifyCad src fun q => { q with asking := some 500 }
    let refused := (after.cadFailedMsg src fresh.sid 500
      (.drag p.version decl 10 0 0 0) "old drag" false).1
    unless (refused.cadPane? src).any (·.sketch.note != "old drag") do
      throw (IO.userError "a late drag refusal survived a restart")
    pick
    let p ← pane
    let late ← answerTo (.picks p.version decl)
    let d := (← get).st.cur
    command .closeTab
    unless (← pane).srcGone do throw (IO.userError "source did not close")
    dropped "close"
    send (.app late)
    dropped "late names after close"
    modify fun w => { w with st := (w.st.openDoc { d with uid := 0 }).withUids }
    send (.tick (← get).st.nowMs)
    dropped "reopen"
    rest
    unless (← pane).version > p.version && !(← pane).outOfDate &&
        (← pane).sel.picked.isEmpty do
      throw (IO.userError "the reopened view did not start fresh")

/-- An old refusal and its explanation disappear as soon as the input changes. -/
private def stale (env : Environment) : IO Unit := do
  within (draws := true) (links := true) env CadTree.part do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    let row : T RowView := do
      let some v := (← CadTree.rows).find? (·.header.name == "big")
        | throw (IO.userError "no feature row")
      return v
    let refusal : T RowHeader := do return (← row).header
    clickRow "base"
    rest
    let p ← pane
    let some sc := p.shownScene? | throw (IO.userError "no scene of the part")
    unless (← CadTree.lit) == some 0 do throw (IO.userError "no initial row selection")
    let late ← answerTo (.links p.version sc.decl sc.scene.sceneHash)
    unless late matches .cadLinked .. do throw (IO.userError "no links to delay")
    let now ← refusal
    unless now.state == "refused" && !now.notes.isEmpty && !(← row).notes.isEmpty do
      throw (IO.userError "missing the refusal before the edit")
    -- The shell may replace a worker or reread a file after the last event of a frame.
    let before ← get
    let i := (← row).idx
    let current := if before.st.cur.kind == .text then before.st else before.st.swapped
    let narrow := current.modifyFold fun f =>
      ({ f with cols := 8, results := #[(i, "volume 8", "approximate")] } : Folding).modifyRow
        i ({ · with isOpen := true })
    unless narrow.cur.fold.tailOf? i == some "volume 8" do
      throw (IO.userError "missing the wrapped result before the edit")
    for changed in [Cad.Pane.again, Cad.Pane.withoutWorker] do
      let reloaded := (narrow.modifyCad src changed).beforeCadFrame
      if (reloaded.cur.fold.tailOf? i).isSome then
        throw (IO.userError "the old result was still wrapped under an open row")
      modify fun w => { w with st := (before.st.modifyCad src changed).beforeCadFrame }
      unless (← row).notes.isEmpty && (← row).why.isEmpty && (← refusal).state != "refused" do
        throw (IO.userError "stale notes before the first frame after worker change")
    set before
    CadTree.widen "6"
    modify fun w => { w with st := w.st.beforeCadFrame }
    unless (← row).notes.isEmpty && (← pane).sel.shown.isEmpty do
      throw (IO.userError "the frame of a reload kept old claims or picks")
    send (.tick (← get).st.nowMs)
    send (.app late)
    unless (← pane).links.isNone && (← pane).sel.shown.isEmpty do
      throw (IO.userError "old links selected a face during the delay")
    let old ← refusal
    unless old.state == "out of date" && old.notes.isEmpty && old.said.isEmpty &&
        old.why.isEmpty && (← row).why.isEmpty && (← row).notes.isEmpty do
      throw (IO.userError "an old row kept its explanation")
    rest
    unless (← pane).shownLinks?.isSome && (← CadTree.lit) == some 0 do
      throw (IO.userError "fresh links did not select the faces of the row")
    unless (← refusal).state == "refused" do throw (IO.userError "missing the new refusal")
    command .restartEngine
    unless (← refusal).notes.isEmpty && (← refusal).state != "refused" do
      throw (IO.userError "the old refusal survived a restart")

open LeanKernel Solid
open CadView.Cad.Feature
open LeanTests.Support (Check)

/-- Edit and select in the window, collecting failures for the stub suite. -/
def failures (env : Environment) : IO (Array String) := do
  let mut out := #[]
  for (name, test) in [("row priority", priority), ("changes", changes), ("old claims", stale)] do
    try
      test env
      LeanTests.Support.tried name true
    catch e =>
      LeanTests.Support.tried name false
      out := out.push s!"{name}\n{e}"
  return out

/-- The gestures and the answers given by the worker's handlers. -/
def gestures (check : Check) : IO Unit :=
  LeanTests.Support.inHeader check "fresh answers" failures

open LeanTests.Support.CadModel

/-- The same tag can occur twice. Only one source, identified afresh, can select a wall. -/
private def sources (check : Check) : IO Unit := do
  let m : Model := { holes := #[{ x := 1, name := "bore" }, { x := 3, name := "bore" }] }
  let .ok sh := m.shape | return ← check "the plate has a scene" false ""
  let #[i] := bore sh 1 | return ← check "the first bore has one wall" false ""
  let #[j] := bore sh 3 | return ← check "the second bore has one wall" false ""
  let l := m.links sh
  let sc : Cad.SceneData := { id := 1, version := 1, scene := sh, decl := `plate }
  let p : Cad.Pane :=
    { pick := some `plate, srcGen := some (7, 5), version := 1, text := m.text, scene := some sc,
      links := some l }
  let some facts := p.facts? | return ← check "current facts" false ""
  let p := { p with sel := p.sel.pick facts (.face i) false }
  let gen := (7, 6)
  let some x := p.seekAfter? gen | return ← check "unique source" false ""
  let waiting := { p.unpicked with seek? := some x }
  let wide := { m with length := 6 }
  check "changing the enclosing operation loses the request even if the maker stays"
    ((waiting.afterSourceEdit (m.text.replace "cuts" "join")).seek?.isNone &&
      (waiting.afterSourceEdit wide.text).seek?.isSome) ""
  let q := { waiting with version := 2, srcGen := some gen }
  let sc := { sc with id := 2, version := 2 }
  let old := { l with sceneHash := "old" }
  check "old scene, delayed links, old hash and other tab cannot select"
    (({ q with links := some l }.findSource? x).isNone &&
     ({ q with scene := some sc }.findSource? x).isNone &&
     ({ q with scene := some sc, links := some old }.findSource? x).isNone &&
     ({ q with scene := some sc, links := some l, srcGen := some (8, 6) }.findSource? x).isNone) ""
  let q := { q with scene := some sc, links := some l }
  check "a second edit or restart loses the request"
    ((q.seekAfter? (7, 7)).isNone && q.again.seek?.isNone) ""
  let moved := { sh with faces := sh.faces.swapIfInBounds i j, sceneHash := "new" }
  let movedLinks := m.links moved
  let reordered := { q with scene := some { sc with scene := moved }, links := some movedLinks }
  let swapped := { l with faces := l.faces.swapIfInBounds i j }
  check "fresh links identify the wall even if the face numbers change"
    (q.findSource? x == some (.face i) &&
     reordered.findSource? x == some (.face j)) ""
  let first := 3 * sh.faces[i]!.firstTri
  let flipped := { sh with tris := sh.tris.swapIfInBounds first (first + 1) }
  let large := { sh with faces := sh.faces.set! i { sh.faces[i]! with triCount := 4097 } }
  check "a changed face, reversed winding or a face above the limit cannot be picked"
    (({ q with links := some swapped }.findSource? x).isNone &&
     ({ q with scene := some { sc with scene := flipped } }.findSource? x).isNone &&
     ({ q with scene := some { sc with scene := large } }.findSource? x).isNone) ""
  let both := { l with faces := l.faces.set! j l.faces[i]! }
  let hidden := { sc with scene := { sh with bodies := #[{ name := "", visible := false }] } }
  let changed := { m with holes := m.holes.extract 1 }
  let renamed := { sh with faces := sh.faces.set! i { sh.faces[i]! with tags := #["other"] } }
  check "a repeated maker, changed line or tags, or hidden body loses the selection"
    (({ q with links := some both }.findSource? x).isNone &&
     ({ q with text := changed.text }.findSource? x).isNone &&
     ({ q with scene := some { sc with scene := renamed } }.findSource? x).isNone &&
     ({ q with scene := some hidden }.findSource? x).isNone) ""

/-- A body gives exactly the mark or refusal that the same solid on its own gives. -/
def run (check : Check) : IO Unit := do
  sources check
  let backdrop : Cad.Pane := { sketch := { behind? := some 0 } }
  check "fresh imports invalidate even an unchanged sketch backdrop"
    backdrop.again.sketch.behind?.isNone ""
  let drag : Cad.Pane := {
    version := 1, dueGen := some (4, 2), dueAt := some 1,
    sketch := { hold? := some { released := true, wrote := true, tabs := #[(4, 2)] },
                drag? := some (0, 1), data? := some { version := 1 } } }
  check "only moves of this drag pass its own edits, and a restart ends it"
    ((drag.next? matches some (.drag ..)) && { drag with dueGen := some (4, 3) }.next?.isNone &&
      { drag with srcGone := true }.next?.isNone && drag.again.sketch.drag?.isNone &&
      drag.again.sketch.hold?.isNone) ""
  let stopped : Cad.Stopped := { step := "big", last := "base", solid := `plate }
  let p : Cad.Pane := { version := 1, listed := some 1, parts := { stopped? := some stopped },
                        failed := #[(.list 1, "refused")] }
  check "a refusal belongs only to the current text"
    (!(RunCad.stoppedText p).isEmpty && RunCad.failedWords p == ["refused"] &&
     [p.again, { p with dueAt := some 1 }, { p with srcGone := true }].all fun q =>
        (RunCad.stoppedText q).isEmpty && (RunCad.failedWords q).isEmpty) ""
  for a in [Cad.Ask.print 1 default, .printSave 1 2 #[]] do
    let p : Cad.Pane := { version := 1, printing := some (2, a) }
    check "an export of current input can be dispatched" (p.next? == some a) ""
    check "an edit, close or restart cannot dispatch the old export"
      ({ p with dueAt := some 1 }.next?.isNone && { p with srcGone := true }.next?.isNone &&
       p.again.next? != some a && { p with version := 2 }.next? != some a) ""
  let box := block (vec 0 0 0) (vec 2 2 2)
  let bad := halfSpace (vec 1 0 0) (.ext 0 1 (-1))
  for clear in [false, true] do
    for s in [box, box.withMark .rounded, box.withMark .approximate, bad] do
      let part := s.bodies "one"
      let mark := (markOf clear (.ok s)).map (·.1)
      let row := (bodiesMarkOf clear (.ok part)).map (·.1)
      let same := match mark, row with
        | .ok a, .ok b => a == b
        | .error a, .error b => a == b
        | _, _ => false
      check "body and solid give the same mark or refusal" same ""
  check "malformed numbers are refused before using a boundary"
    ((CadView.Cad.badNumber? bad).isSome &&
      (bodiesMarkOf true (.ok (bad.bodies "one")) matches .error _)) ""

end LeanTests.CadFresh
