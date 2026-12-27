/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Codex (OpenAI)
-/
import LeanTests.CadPrint
import Ideil.Engine.FeatureJson
import CadView.Cad.Feature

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
    let files := fun (x : Except String (Array Item)) => x.bind (fun l => make kind "part" l 0.2 false)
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
  let mixed : Ideil.Core.Cad.Built :=
    .built .approximate #["a", "b", "c"] (.mixed #[1] #[(0, 2)] true)
  check "the warning still names two other bodies when the check skips one"
    ((RunCadTree.overlaps? {} 0 mixed).map (·.1) == some "a and c seem to overlap.") ""

/-- Check the output in the form in which the user receives it. -/
def run (check : Check) : IO Unit := do
  splitMixed check
  mixedPrint check

end LeanTests.CadLabels
