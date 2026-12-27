/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import IdeilProofs.ExportFiles
import IdeilProofs.ExportDecodeBuild

/-!
# Reading the files produced by the printing command

A 3MF file records an ordered list of object names and corresponding build references.
The writer substitutes the title for an empty name and replaces characters disallowed in the XML.
A binary STL file records an ordered list of facets. For each single-body file the worker
also sends the body name in its response metadata.
-/

namespace IdeilProofs.ExportReadBack

open CadView.Cad.Print IdeilProofs.ExportDecode

/-- What can be recovered from the yielded bytes for a particular group of bodies. -/
def Reads (k : Kind) (title : String) (ps : Array (Item × Printed)) (f : File) : Prop :=
  match k with
  | .threeMf =>
    readThreeMf f.bytes = some (ps.toList.map fun p =>
      normalized (if p.1.name.isEmpty then title else p.1.name)) ∧
    ∃ rows before, readDeclarations f.bytes = some rows ∧
      rows = numbered (ps.map fun (i, x) =>
        { name := if i.name.isEmpty then title else i.name, color := i.color, shell := x.shell }) ∧
      modelBytes f.bytes = some (before ++ buildTail (rows.map Prod.fst))
  | .stl =>
    let fs := facets (ps.map (·.2.shell))
    fs.length < 2 ^ 32 → readStl f.bytes = some (fs.map fun face => face.map UInt32.toNat)

/-- Read each file of a successful printing command, with one group for a joined file and
one per body for separate files. The recovered data are in the order of the input items. -/
def ReadBack : Prop :=
  ∀ (k : Kind) (title : String) (items : Array Item) (δ : Float) (joined : Bool)
    (fs : Array File), make k title items δ joined = .ok fs →
    ∃ ps : Array (Item × Printed),
      ps.map Prod.fst = items ∧ ps.size > 0 ∧
      (∀ p ∈ ps, p.1.printed = .ok p.2) ∧
      if joined || ps.size == 1 then
        ∃ f, fs = #[f] ∧ f.body = (if ps.size == 1 then ps[0]!.1.name else "") ∧
          Reads k title ps f
      else
        fs.map File.body = items.map Item.name ∧
        ∀ (n : Nat) (p : Item × Printed), ps[n]? = some p →
          ∃ f, fs[n]? = some f ∧ f.body = p.1.name ∧
            Reads k (if p.1.name.isEmpty then title else p.1.name) #[p] f

/-- The encoder inputs can be recovered to the extent supported by each format. -/
private theorem reads {k : Kind} {title : String} {ps : Array (Item × Printed)} {f : File}
    (h : ExportFiles.Encodes k title ps f) : Reads k title ps f := by
  cases k with
  | stl =>
    change f.bytes = stl _ at h
    rw [Reads, h]
    exact stlLaw _
  | threeMf =>
    obtain ⟨note, wrote⟩ := h
    have names := threeMfLaw title note _ _ wrote
    rw [Array.toList_map, List.map_map] at names
    exact ⟨names, buildLaw title note _ _ wrote⟩

/-- Read back the resulting files in order, accounting for joined and separate output. -/
theorem readBack (k : Kind) (title : String) (items : Array Item) (δ : Float) (joined : Bool)
    (fs : Array File) (ok : make k title items δ joined = .ok fs) :
    ∃ ps : Array (Item × Printed),
      ps.map Prod.fst = items ∧ ps.size > 0 ∧
      (∀ p ∈ ps, p.1.printed = .ok p.2) ∧
      if joined || ps.size == 1 then
        ∃ f, fs = #[f] ∧ f.body = (if ps.size == 1 then ps[0]!.1.name else "") ∧
          Reads k title ps f
      else
        fs.map File.body = items.map Item.name ∧
        ∀ (n : Nat) (p : Item × Printed), ps[n]? = some p →
          ∃ f, fs[n]? = some f ∧ f.body = p.1.name ∧
            Reads k (if p.1.name.isEmpty then title else p.1.name) #[p] f := by
  have encoded : ExportFiles.Files := ExportFiles.files
  obtain ⟨ps, order, positive, each, out⟩ := encoded k title items δ joined fs ok
  refine ⟨ps, order, positive, each, ?_⟩
  split at out
  · next h =>
    rw [ite_eq_left h]
    obtain ⟨f, one, name, bytes⟩ := out
    exact ⟨f, one, name, reads bytes⟩
  · next h =>
    rw [ite_eq_right h]
    refine ⟨out.1, ?_⟩
    intro n p hp
    obtain ⟨f, hf, name, bytes⟩ := out.2 n p hp
    exact ⟨f, hf, name, reads bytes⟩

end IdeilProofs.ExportReadBack
