/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import LeanTests.CadPrint
import LeanTests.ClosedRows
import Ideil.Engine.FeatureJson
import CadView.Cad.Feature
import CadView.Cad.SeveralReport

/-! # Mixed parts in the CAD view and the files sent to a printer -/

namespace LeanTests.CadLabels

open Ideil.UI Ideil.Engine.Protocol
open LeanTests.Support (Check)
open LeanKernel CadView.Cad.Print

/-- A loft with the same square at both ends. -/
def vase : Loft.Built := (Loft.through [.square 4 0, .square 4 3] (skin := .straight)).built

/-- The body and the accuracy statement survive joining and separating the files. -/
def mixedPrint (check : Check) : IO Unit := do
  let block := Solid.block (vec 8 0 0) (vec 9 1 3)
  let part := (block.bodies "block").beside "vase" vase
  let items ← Printable.items part 0.2
  let alone ← Printable.items vase 0.2
  let weak (f : File) := f.words.any fun t => t.contains "is not stated"
  for kind in [Kind.threeMf, .stl] do
    let files (x : Except String (Array Item)) := x.bind (make kind "part" · 0.2 false)
    let single := (files alone).toOption.bind (·[0]?)
    let separate := files items
    let joined := items.bind (make kind "part" · 0.2 true)
    let name := kind.extension
    check s!"{name} keeps the same approximate loft beside a block" (Id.run do
      let some #[a, b] := separate.toOption | return false
      let some v := single | return false
      return a.body == "block" && b.body == "vase" && weak b && weak v &&
        b.triangles == v.triangles && b.triangles > 0) (CadPrint.why separate)
    check s!"{name} holds the triangles of both and states the limit" (Id.run do
      let some #[a, b] := separate.toOption | return false
      let some #[f] := joined.toOption | return false
      if !weak f then return false
      if kind == .stl then
        return f.bytes.size == 84 + 50 * (a.triangles + b.triangles) &&
          CadPrint.number f.bytes 80 4 == a.triangles + b.triangles
      let some xml := (CadPrint.entries f.bytes).bind fun fs =>
          (fs.find? (·.1.endsWith ".model")).bind fun (_, data) => String.fromUTF8? data
        | return false
      return xml.contains "name=\"block\"" && xml.contains "name=\"vase\"" &&
        (xml.splitOn "<triangle ").length == a.triangles + b.triangles + 1) (CadPrint.why joined)

/-- Follow an implicit split from the kernel through the worker's state to the preview and row.
Even a rounded block participates. Asking to split the loft itself still fails. -/
def splitMixed (check : Check) : IO Unit := do
  let block := (Solid.block (vec 8 0 0) (vec 9 1 3)).withMark .rounded
  let part := (block.bodies "block").beside "vase, blue" vase
  let tool := Solid.halfSpace (vec 0 0 1) 1
  let cut := part.bind fun b => b.split tool (name := "cut")
  check "only the block splits" ((cut.toOption.map (·.names)) ==
    some ["block.cut.inside", "block.cut.outside", "vase, blue"]) ""
  check "choosing the loft is refused"
    ((part.bind fun b => b.split tool ["vase, blue"] (name := "cut")).toOption.isNone) ""
  let .ok b := cut | return
  let result := CadView.Cad.Feature.bodyEffect cut
  let .ok effect := (Lean.fromJson? (Lean.toJson result) : Except String Ideil.Core.Cad.Effect)
    | check "a mixed feature state is read" false ""
  let built : Ideil.Core.Cad.Built := .built .approximate b.names.toArray effect
  let f : Ideil.Core.Cad.Feature :=
    { decl := `cut, name := "cut", kind := .bodies, span := default,
      calls := #[{ operation := "split", callee := "LeanKernel.Bodies.split", span := default }] }
  let some split := Ideil.Core.Cad.Ops.find? "split" | check "the split operation" false ""
  let form := Form.start (Form.ofOp split true) "/w/a.lean" (target? := some "cut")
  let line := "Split leaves \"vase, blue\" unchanged."
  check "the preview and the row name the same excluded body"
    (RunCadPreview.judge? {} form == some `cut &&
      RunCadPreview.idleText? {} form (some built) false == some line &&
      (RunCadTree.header toString f built).notes.any (·.contains line)) ""
  check "no old notice while waiting for the new state"
    (!(RunCadTree.header toString f built (awaited := true)).notes.any (·.contains line)) ""
  let chosen := form.withValues #[("only", .picks #[Form.named .body "block"])]
  check "a selected split does not get a notice about the default"
    (RunCadPreview.judge? {} chosen == none &&
      RunCadPreview.idleText? {} chosen (some built) false == none) ""
  let few : Ideil.Core.Cad.Built :=
    .built .approximate #["a"] (.mixed #[1] #[(0, 2)] true)
  check "a short list of names cannot hide an exclusion or a possible overlap"
    ((RunCadTree.skipped? few).any (·.contains "some bodies") &&
      (RunCadTree.overlaps? {} 0 few).any (·.1.contains "seem to overlap")) ""
  let mixed : Ideil.Core.Cad.Built :=
    .built .approximate #["a", "b", "c"] (.mixed #[1] #[(0, 2)] true)
  check "the warning still names two other bodies when the check skips one"
    ((RunCadTree.overlaps? {} 0 mixed).map (·.1) == some "a and c seem to overlap.") ""

/-- The negative piece can be smaller than the volume check's allowance and still be outside. -/
def cavities (check : Check) : IO Unit := do
  let outer := CadPrint.box (0, 0, 0) (4, 4, 4)
  let outside := CadPrint.both outer (CadPrint.box (5, 5, 5) (6, 6, 6) true)
  let result := outside.bind (checked · (.within 0.05) true (.ok 65) 0.05)
  check "a detached inward piece is refused" ((CadPrint.why result).contains "outside")
    (CadPrint.why result)
  for (lo, hi) in ([(0, 1), (3, 4)] : List (Float × Float)) do
    let touching := CadPrint.both outer (CadPrint.box (lo, 1, 1) (hi, 3, 3) true)
    check s!"a cavity touching a face at {lo} to {hi} is refused"
      ((CadPrint.why (touching.bind (·.facts))).contains "touch") ""
  let inward := CadPrint.box (1, 1, 1) (3, 3, 3) true
  let thin := CadPrint.both outer (CadPrint.box (0.00001, 0.00001, 0.00001)
    (3.99999, 3.99999, 3.99999) true)
  let island := (CadPrint.both outer inward).bind fun s =>
    CadPrint.both s (CadPrint.box (1.5, 1.5, 1.5) (2.5, 2.5, 2.5))
  for (what, shape, pieces) in [("thin wall", thin, 1), ("island", island, 2)] do
    let facts := shape.bind (·.facts)
    check s!"{what} has a cavity" (facts.toOption.any fun f =>
      f.pieces == pieces && f.hollows == 1) (CadPrint.why facts)
  let gap := (CadPrint.both outer (CadPrint.box (8, 0, 0) (12, 4, 4))).bind fun s =>
    CadPrint.both s (CadPrint.box (5, 1, 1) (6, 2, 2) true)
  check "a reversed piece in the gap inside the overall box is outside"
    ((CadPrint.why (gap.bind (·.facts))).contains "outside") ""

/-- The rule on the two corners belongs to Block alone. Each mark has its own explanation. -/
def words (check : Check) : IO Unit := do
  let some block := Ideil.Core.Cad.Ops.find? "block" | check "the block operation" false ""
  let some cylinder := Ideil.Core.Cad.Ops.find? "cylinder" | check "the cylinder operation" false ""
  let point : Form.Value := .vector #["0", "0", "0"]
  let form := Form.start (Form.ofOp block) "/w/a.lean" #[("hi", point)]
  let rule := "Set each High corner coordinate above the corresponding Low corner coordinate."
  check "Block explains which coordinate has to be greater"
    (form.problem? == some rule && form.spec.fields.any fun d => d.id == "hi" && d.note == rule)
    (form.problem?.getD "")
  let sheet := PxForm.sheet (CadLayoutUI.window 1500 950) form 1100
  let lines := sheet.bodyLines.filter (·.text.startsWith "Set each High")
  check "the field shows the rule once as an error when the corners coincide"
    (lines.size == 1 && lines[0]?.any (·.tone == .bad)) s!"{repr lines}"
  let axis := Form.start (Form.ofOp cylinder) "/w/a.lean" #[("q", point)]
  let down := axis.withValues #[("q", .vector #["0", "0", "-1"])]
  check "the axis of a cylinder may run downwards"
    (axis.problem? == some "The two have to differ." && down.problem?.isNone)
    (axis.problem?.getD "")
  let f : Ideil.Core.Cad.Feature :=
    { decl := `a, name := "a", kind := .solid, span := default }
  let rounded := RunCadTree.header toString f (.built .rounded #[])
  check "the rounded state explains the model's numbers and points to the volume"
    (rounded.state == "built, rounded" && rounded.why.any (·.contains "rounded numbers") &&
      rounded.why.any (·.contains "#cad") &&
      (RunCadTree.header toString f (.built .rounded #[]) (awaited := true)).why.isEmpty &&
      (RunCadTree.header toString f (.built .exact #[])).why.isEmpty) ""
  let approx := RowView.withResult {} (some "volume about 9.7, approximate")
  let exact := RowView.withResult {} (some "volume 1/3, exact, not proved (≈ 0.333333)")
  let bounded := RowView.withResult {}
    (some "volume 1/3, exact, not proved (≈ 0.333333) (0.33 ± 0.01, computed bounds, not proved)")
  check "a rounded decimal and its interval keep both qualifications"
    (bounded.detail == "volume 1/3 ≈ 0.333333 (0.33 ± 0.01, computed bounds, not proved)" &&
      bounded.state == "exact, not proved") ""
  check "the decimal of an approximate result has no stated error bound"
    (approx.why.contains "No error bound is given for this decimal." && exact.why.isEmpty &&
      exact.detail == "volume 1/3 ≈ 0.333333" && exact.state == "exact, not proved") ""

/-- Carry the worker's answer through JSON to the open Split row. Unresolved solids were
eligible for the split even when too many pairs were left for the quick check. -/
def pendingChecks (check : Check) : IO Unit := do
  let many := (List.range 10).map fun (i : Nat) =>
    let x := Surd.ofRat i
    Body.of s!"m{i}" (.block (vec x 0 0) (vec (x + 15) 1 1))
  let near := [Body.of "p" (.ball (vec 0 0 0) 1),
    Body.of "q" (.ball (vec 1 1 (1414214/1000000)) 1)]
  let f : Ideil.Core.Cad.Feature :=
    { decl := `cut, name := "cut", kind := .bodies, span := default,
      calls := #[{ operation := "split", callee := "LeanKernel.Bodies.split", span := default }] }
  for (xs, limited) in [(many, true), (near, false)] do
    let b : Bodies := ⟨xs ++ [.ofBuilt "vase" vase]⟩
    let result := CadView.Cad.Feature.bodyEffect (.ok b)
    let .ok effect := (Lean.fromJson? (Lean.toJson result) : Except String Ideil.Core.Cad.Effect)
      | check "a partial overlap check is read" false ""
    let built : Ideil.Core.Cad.Built := .built .approximate b.names.toArray effect
    let notes := (RunCadTree.header toString f built).notes
    let names := ", ".intercalate <| xs.map fun x => reprStr x.name
    let lead := if limited then "Too many pairs to check overlap" else "Overlap undecided"
    check s!"{lead} names all affected bodies independently of the loft"
      (notes.contains s!"{lead} for {names}." &&
        notes.contains "Split leaves \"vase\" unchanged. Overlap was not checked for \"vase\"." &&
        (RunCadTree.header toString f built (awaited := true)).notes.isEmpty) (reprStr notes)

  let pair : Ideil.Core.Cad.Built := .built .exact #["A", "b, guaranteed"]
    (.overlap #[("A", "b, guaranteed")])
  let rows := RunCadTree.facts { features := #[f] } (fun _ => pair) 1
  check "a closed warning and an open row distinguish names from the label"
    (rows.any fun row => row.header.state == "built" &&
      row.header.said.contains "A and \"b, guaranteed\" overlap." &&
      row.header.notes.contains "bodies: A, \"b, guaranteed\"") (reprStr rows)

  let repeated : Bodies := ⟨Body.ofBuilt "p" vase :: near⟩
  let collision := CadView.Cad.Feature.bodyEffect (.ok repeated)
  let .ok effect := (Lean.fromJson? (Lean.toJson collision) : Except String Ideil.Core.Cad.Effect)
    | check "a duplicated name is read" false ""
  check "a loft sharing a name with a solid cannot enter the unresolved list"
    (effect == .mixed #[0] #[] false #[1, 2] false) (reprStr effect)

/-- Read the first line as the result row does. Label words in names belong to the detail. -/
def resultRows (check : Check) : IO Unit := do
  let scene := PixelHitPath.run1
    (PixelHitPath.scene 1200 900 #["/w/a.lean"] (text := LeanTests.ClosedRows.src)) .toggleRows
  let displayed (message : String) : Option RowView :=
    let diag : Diag := { severity := .info, message, start := ⟨17, 5⟩, stop := ⟨17, 10⟩ }
    let state := scene.modifyDoc fun d => { d with diagnostics := #[diag] }
    (state.rowsShown 60).find? (·.row.key == "#cad three")
  let row (name : String) : CadView.Cad.BodyRow :=
    { name, value? := some (.exact, .of (Val.ofSurd (.ofRat (1/2)))) }
  for name in ["b, guaranteed", "b, exact, not proved", "b, approximate",
      "b\\\", computed bounds, not proved"] do
    let text := CadView.Cad.bodiesText #[row "A", row name] (.told #[{ one := "A", other := name }])
    check "a quoted body name cannot set a label"
      ((displayed text).any fun v => v.header.state.isEmpty &&
        v.header.detail.contains (CadView.Cad.nameText name)) text
  let rows := #[row "A", row "B", { row "loft" with inFloats := true, value? := none }]
  for (m, sentence) in [(CadView.Cad.Meets.late, "The overlap check did not finish in time for"),
      (.running, "Overlap is being checked for"),
      (.told #[{ one := "A", other := "B", sure := false }], "Overlap remains undecided for")] do
    let text := CadView.Cad.bodiesText rows m
    check sentence (text.contains s!"{sentence} A, B." &&
      text.contains "Overlap was not checked for loft.") text
  let measured := #[row "A", row "B", { row "loft" with inFloats := true }]
  let pending := CadView.Cad.bodiesText measured
    (.told #[{ one := "A", other := "B", sure := false }])
  check "a floating-point value does not hide an undecided pair"
    (pending.contains "Overlap remains undecided for A, B.") pending
  let bounded := RowView.withResult {}
    (some "volume about 9.7, approximate (9.74 ± 0.01, computed bounds, not confirmed)")
  check "an approximate volume with bounds does not deny its own interval"
    (bounded.state == "approximate" && bounded.detail.contains '±' &&
      bounded.why == #["Read the interval with its own label."]) (reprStr bounded.why)

  let text := CadView.Cad.volumeText .approximate (.of (Val.ofSurd (.ofRat (1/3))))
    (.found { lo := 33/100, hi := 34/100, reached := true, cells := 1, about := .recipe } false)
  check "a single solid keeps the interval on the line after its decimal"
    ((displayed text).any fun v =>
      (PxRows.cutWords? scene v 1000).any fun tip =>
        tip.contains "Read the interval with its own label." &&
          !tip.contains "No error bound is given") text

/-- Check the output in the form in which the user receives it. -/
def run (check : Check) : IO Unit := do
  words check
  pendingChecks check
  resultRows check
  cavities check
  splitMixed check
  mixedPrint check

end LeanTests.CadLabels
