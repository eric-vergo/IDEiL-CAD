/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.ClosedRows
import LeanTests.FeatureForms
import CadView.Cad.Report

/-!
# The words of the CAD layout

Run from `LeanTests/StubUnits.lean` (alone:
`IDEIL_TEST_UNITS=LeanTests.RowWords.stepWords,LeanTests.RowWords.run`). The first part,
`stepWords`, elaborates the text of files (`LeanTests.Support.inHeader`): features are written as a
user's file has them, read by the CAD worker's reading, and each row must say what its step does.
The second part checks in compiled code what a header does with a long volume, that an approximate
number is no warning and gives its reason to the pointer, where the list stands when the layout
opens, which names a form takes, and that the status bar and the messages of the layout speak plain
words.
-/

namespace LeanTests.RowWords

open Lean
open Ideil Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check)
open LeanTests.LoftMode (has)

/-! ## What a step does -/

/-- Steps as a file writes them, and the words of their rows. -/
def steps : List (String × String) := [
  ("(← top).on \"top.inside\" fun s => s.drilledOn (.face \"base.top\") [(0, 0)] \
      (.through 3.4 (head := .counterbore 6.2 12))",
    "hole Ø3.4 through, on top.inside, counterbore Ø6.2 × 12, at 0, 0"),
  ("(← base).drilledOn (.face \"base.top\") [(1, 1), (2, 1)] (.blind 1 (1 / 2))",
    "hole Ø1, 1 / 2 deep, 2 places"),
  ("(← top).on \"top.inside\" fun s => s.filletedOn [.around \"base.top\" 4] 1",
    "round 1, on top.inside, 4 edges"),
  ("(← base).filletedOn [.edge \"base.top\" \"base.left\", .edge \"base.top\" \"base.right\"] 1",
    "round 1, 2 edges"),
  ("(← base).filletedOn [.around \"base.top\" 4, .around \"base.left\" 4] 1",
    "round 1, edges of 2 faces"),
  ("(← base).filletedOn picks 1", "round 1"),
  ("(← top).onEach [\"top.inside\", \"top.outside\"] fun s => s.chamferedOn picks (.two 1 2) \
      [.face \"base.top\"]",
    "chamfer 1 × 2, on 2 bodies"),
  ("(← base).shelledOn [.face \"base.top\"] 1", "shell, wall 1, open at 1 face"),
  ("(← base).draftedOn [.face \"base.left\"] (vec 0 0 1) 0 (.ofDegrees 3)", "draft 3°, 1 face"),
  ("(← top).setback [\"top\"] 0.1", "set back 0.1"),
  ("(← top).setback [\"top\"] 0.1 (only := [\"top.inside\"])", "set back 0.1, top.inside"),
  ("(← top).keep [\"top.inside\"]", "keep top.inside"),
  ("(← top).cutBy (block (vec 0 0 0) (vec 1 2 3)) (only := [\"top.inside\"])",
    "cut: block 1 × 2 × 3, on top.inside"),
  ("(← top).cutBy (← drilled)", "cut: drilled"),
  ("(← top).on \"top.inside\" fun s => return s \\ block (vec 0 0 0) (vec 1 2 3)",
    "changed by code, on top.inside"),
  ("return (← base) \\ block (vec 0 0 0) (vec 1 2 3)", "cut: block 1 × 2 × 3")]

/-- The failures of the words of `steps`. -/
def stepFailures (env : Environment) : IO (Array String) := do
  let known ← FeatureForms.known env
  let mut bad := #[]
  for (code, want) in steps do
    let several := has code "(← top)"
    let text := s!"{FeatureForms.before}def t : Res {if several then "Bodies" else "Solid"} := \
      feature do {code}\n"
    let st ← FeatureForms.process known text
    unless FeatureForms.accepted st do
      bad := bad.push s!"Lean does not accept {code}: {← st.messages.toList.mapM (·.toString)}"
      continue
    let .ok fs ← FeatureForms.featuresOf st | bad := bad.push s!"not read: {code}"; continue
    let some f := fs.features.find? (·.name == "t") | bad := bad.push s!"no t: {code}"; continue
    let says := (RunCadTree.looks f).2
    if says != want then bad := bad.push s!"{code} says: {says}"
    -- the number of its bodies, when the worker has said it
    if want == "set back 0.1" then
      let h := RunCadTree.header toString f (.built .exact #["a", "b", "c", "d"])
      if h.detail != "set back 0.1, 4 bodies" then bad := bad.push s!"four bodies: {h.detail}"
  for (code, _) in steps do LeanTests.Support.tried code (!bad.any (has · code))
  return bad

/-- The words of the rows of steps that a file has. -/
def stepWords (check : Check) : IO Unit :=
  LeanTests.Support.inHeader check "row words, steps" stepFailures

/-! ## Numbers and labels -/

/-- The texts of the header of `v` on a card `w` points wide. -/
def texts (s : State) (v : RowView) (w : Nat) : Array String :=
  (PxRows.headerOps s v w 30).filterMap fun
    | .text _ _ t .. => some t
    | _ => none

/-- The volume of a result, short and whole. -/
def volumes (check : Check) : IO Unit := do
  let short := #[
    ("volume 65280 - 512·π ≈ 63671.504614", "volume about 63671.5"),
    ("volume 8 - 1/16·π ≈ 7.803650", "volume about 7.8"),
    ("volume 1/3 ≈ 0.333333", "volume about 0.33"),
    ("volume 1/300000 ≈ 0.000003", "volume about 0.000003"),
    ("4 bodies, volume about 185192.996 (185193.0 ± 0.01, computed bounds, not confirmed)",
      "4 bodies, volume about 185193"),
    ("volume 1/9 + 1/7 ≈ -0.999", "volume about -1"),
    ("volume 8", "")]
  for (value, want) in short do
    check s!"row words: {value}, short" (RowView.shortValue value == want)
      (RowView.shortValue value)
  let s := LeanTests.CadView.start ""
  let h := RowView.withResult { icon := "eye", name := "#cad part" }
    (some "volume 65280 - 512·π, exact, not proved (≈ 63671.504614)\narea 3")
  let v : RowView := { idx := 0, row := default, from_ := 0, to := 1, cut := 0, goesOn := false,
                       selected := false, header := h, notes := #[], errors := 0, warnings := 0,
                       hasSorry := false }
  let (wide, narrow) := (texts s v 800, texts s v 400)
  check "row words: a header with room has the closed form"
    (wide.contains "volume 65280 - 512·π ≈ 63671.504614") s!"{wide}"
  check "row words: a header without room has the decimal, whole, with its word and its label"
    (narrow.contains "volume about 63671.5" && narrow.contains "exact, not proved") s!"{narrow}"
  check "row words: the pointer has the closed form then"
    ((PxRows.cutWords? s v 400).any (has · "65280 - 512·π ≈ 63671.504614") &&
      (PxRows.cutWords? s v 800).isNone) s!"{PxRows.cutWords? s v 400}"

/-- An approximate number asks for nothing: no yellow, and its reason under the pointer. -/
def approximate (check : Check) (c : State) : IO Unit := do
  let diag (severity : Severity) (message : String) : Diag :=
    { severity, message, start := ⟨17, 5⟩, stop := ⟨17, 10⟩ }
  let reason := "Not exact here, so the values of this solid are approximate: sin 40° is rounded."
  let others := #[(CadView.Cad.boundsWarning? .noBounds 5).getD "",
    (CadView.Cad.boundsWarning? .notCompared 5).getD "",
    "In all 4 bodies: " ++ (CadView.Cad.boundsWarning? (.undecided 1 2) 5).getD ""]
  let row (label : String) (more : Array String) : Option RowView :=
    let ds := #[diag .info s!"volume about 9.7, {label}\narea 3", diag .warning reason] ++
      (others ++ more).map (diag .warning)
    let s := c.modifyDoc fun d => { d with diagnostics := ds }
    (s.rowsShown 60).find? (·.row.key == "#cad three")
  let some a := row "approximate" #[] | check "row words: the row of the result" false ""
  check "row words: an approximate volume has no warning beside it"
    (a.warnings == 0 && a.header.tone == .plain && a.header.state == "approximate")
    s!"{a.warnings} {repr a.header}"
  let tip := (PxRows.cutWords? c a 1000).getD ""
  check "row words: the pointer says why it is approximate" (has tip "sin 40° is rounded") tip
  let long := "Not exact in split1.up, so the values there are approximate: " ++
    "leancad writes no exact curve for the crossing of a cone and a cone; ".pushn 'x' 200
  let some l := row "approximate" #[long] | check "row words: the row of the result" false ""
  check "row words: a long reason stands without its details under the pointer"
    (l.why.contains "Not exact in split1.up, so the values there are approximate. (The details are \
      in the Problems list.)" && !l.why.any (has · "no exact curve")) s!"{l.why}"
  let some b := row "approximate" #["ball and split1.up overlap."]
    | check "row words: the row of the result" false ""
  check "row words: a warning that asks for something stays yellow" (b.warnings == 1)
    s!"{b.warnings}"
  let some e := row "exact, not proved" #[] | check "row words: the row of the result" false ""
  check "row words: beside an exact value the doubts count as before" (e.warnings == 4)
    s!"{e.warnings}"
  -- a part whose bodies have no volume together
  let whole := "4 bodies, 1 in floating point, so the volumes are not added up"
  let ds := #[diag .info s!"{whole}\n  a: volume 1, exact, not proved", diag .warning reason]
  let g := c.modifyDoc fun d => { d with diagnostics := ds }
  let some p := (g.rowsShown 60).find? (·.row.key == "#cad three")
    | check "row words: the row of a part" false ""
  check "row words: a part without one volume says so, without a label and without yellow"
    (p.header.detail.endsWith whole && p.header.short.endsWith "4 bodies" &&
      p.header.state.isEmpty && p.warnings == 0 && p.why.size == 1) s!"{p.warnings} {repr p.header}"
  let f : Ideil.Core.Cad.Feature :=
    { decl := `a, name := "a", kind := .solid, span := ⟨⟨0, 0⟩, ⟨0, 9⟩⟩ }
  let h := RunCadTree.header toString f (.built .approximate #[])
  check "row words: the word of a step is grey and has its reason"
    (h.state == "approximate" && h.tone == .plain && h.why.any (has · "can be rounded"))
    s!"{repr h}"

/-! ## The list at the start, names, and the words of the program -/

/-- The list stands at its first row when the layout opens, also with the caret at the end. -/
def opening (check : Check) : IO Unit := do
  let defs := (List.range 60).map fun i => s!"def part{i} : Nat :=\n  {i}\n"
  let text := "\n".intercalate defs
  let s := PixelHitPath.scene 1200 700 #["/w/a.lean"] (text := text)
  let s := (s.setCursorAt ⟨170, 0⟩).ensureVisible
  let was := s.cur.topRow
  let s := PixelHitPath.run1 s .cadLayout
  let t := if s.cur.kind == .text then s else s.swapped
  let first := (t.rowsShown t.editorRows)[0]?
  check "row words: when the CAD layout opens, the list stands at its first row"
    (was > 0 && t.asRows && t.cur.topRow == 0 && first.any (·.idx == 0))
    s!"{was} {t.asRows} {t.cur.topRow} {first.map (·.header.name)}"

/-- The names that a form takes. -/
def names (check : Check) : IO Unit := do
  for t in ["Gehäuse", "öse", "Über_1", "naïve", "łata", "β", "x₁"] do
    check s!"row words: {t} is a name" (Form.nameProblem? #[] t).isNone
      ((Form.nameProblem? #[] t).getD "")
  check "row words: a name with a blank is refused with the name that would do"
    ((Form.nameProblem? #[] "back wall").any (has · "back_wall")) ""
  for t in ["1a", "a-b", "a.b", "λ", "a×b", "«a»", "_a", "a'"] do
    check s!"row words: {t} is no name" (Form.nameProblem? #[] t).isSome ""
  check "row words: a name that is too long is refused at once"
    ((Form.nameProblem? #[] ("".pushn 'a' 65)).any (has · "64")) ""
  check "row words: the words of a text keep their letters"
    (Form.wordsOf "Höhe / 2 + w" == #["Höhe", "w"]) s!"{Form.wordsOf "Höhe / 2 + w"}"

/-- The status bar and the messages of the CAD layout. -/
def plain (check : Check) (c : State) : IO Unit := do
  let s := { c with engineLabel := "supervised idle [leancad computing] (pid 36652) rss=1906M",
                    engineRun := .ready, checkLabel := "check: con-leche ✓ 10984",
                    checkRun := .accepted, prefs := { c.prefs with statusBar := true } }
  let on := PixelHitPath.run1 s .cadLayout
  let words := ["supervised", "pid", "rss", "con-leche", "leancad"]
  let bar := statusText on
  check "row words: the status bar of the layout has no words of the program"
    (on.plainWords && has bar "| computing" && words.all (!has bar ·)) bar
  check "row words: the pointer has them on that item"
    ((PxTargets.engineTip on).any (has · "supervised idle")) ""
  check "row words: a press on the item is found by its new words"
    ((RunChrome.statusRanges on bar).any fun (h, a, b) =>
      h == .engine && ((bar.drop a).take (b - a)).toString == "| computing") bar
  let no := { on with checkLabel := "check: rejected: f", checkRun := .rejected "f" }
  check "row words: a refused check is always said" (has (statusText no) "check: rejected")
    (statusText no)
  let text := PixelHitPath.run1 on .cadLeanText
  check "row words: beside the Lean text the bar has them"
    (has (statusText text) "supervised idle") (statusText text)
  let old := "worker restarted (previous elaboration did not stop)"
  let said (s : State) (m : String) : String := (s.applyEngineUpdate { message := some m }).message
  check "row words: a worker that starts again is told as the part that is computed again"
    (has (said on old) "The part is computed again" && !has (said on old) "worker" &&
      said s old == old && said on "saved" == "saved") (said on old)
  let mesh := "Mesh bound derived with one assumed step (within 2.4e-2). The step is at the edges \
    of faces. The calculation uses floating point. Every part is labeled approximate."
  check "row words: how far the drawing is from the shape, in plain words"
    (RunCad.plainMesh mesh ==
      "The drawing is within 2.4e-2 of the shape; that is computed, not proved.")
    (RunCad.plainMesh mesh)
  -- a face of a step is told by the name of the step
  let step : Ideil.Core.Cad.Feature :=
    { decl := `split1, name := "split1", kind := .bodies, span := ⟨⟨15, 0⟩, ⟨17, 9⟩⟩ }
  let p : Cad.Pane := { inLayout := true, version := 1
                        parts := { list? := some { version := 1, features := #[step] } } }
  check "row words: a place of the text is the step there, and its line in the ordinary window"
    (p.placeOf 16 == "split1" && p.placeOf 30 == "line 31" &&
      { p with inLayout := false }.placeOf 16 == "line 17") (p.placeOf 16)

/-- The checks in compiled code. -/
def run (check : Check) : IO Unit := do
  let c := PixelHitPath.run1
    (PixelHitPath.scene 1200 900 #["/w/a.lean"] (text := LeanTests.ClosedRows.src)) .toggleRows
  volumes check
  approximate check c
  opening check
  names check
  plain check (PixelHitPath.scene 1600 900 #["/w/a.lean"] (text := LeanTests.ClosedRows.src))

end LeanTests.RowWords
