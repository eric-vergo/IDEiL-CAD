/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import IdeilProofs.ExportFiles
import IdeilProofs.ExportDecode

/-!
# Reading the files produced by the printing command

A 3MF file records an ordered list of object names. The writer substitutes the title for
an empty name and replaces characters disallowed in the XML. A binary STL file records an
ordered list of facets. Only the separate files carry body names in their response metadata.
-/

namespace IdeilProofs.ExportReadBack

open CadView.Cad.Print IdeilProofs.ExportDecode

/-- What can be recovered from the yielded bytes for a particular group of bodies. -/
def Reads (k : Kind) (title : String) (ps : Array (Item × Printed)) (f : File) : Prop :=
  match k with
  | .threeMf =>
    readThreeMf f.bytes = some (ps.toList.map fun p =>
      normalized (if p.1.name.isEmpty then title else p.1.name))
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

end IdeilProofs.ExportReadBack
