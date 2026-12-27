/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Print

/-!
# Body names and shells handed to the printing encoders

A successful export for printing includes every item in order. A separate file keeps the name
of its body in the worker response even for STL. The bytes of a joined STL contain a single
triangle stream, with no names or body delimiters.
-/

namespace IdeilProofs.ExportFiles

open CadView.Cad.Print

/-- The finished file holds the bytes of exactly these shells. A single unnamed solid in a
3MF uses the title. -/
def Encodes (kind : Kind) (title : String) (pairs : Array (Item × Printed)) (f : File) : Prop :=
  match kind with
  | .stl => f.bytes = stl (pairs.map (·.2.shell))
  | .threeMf => ∃ note, threeMf title note (pairs.map fun (i, x) =>
      { name := if i.name.isEmpty then title else i.name, color := i.color, shell := x.shell }) =
        .ok f.bytes

/-- A successful export has one file holding every body, or a corresponding file for each
body. In the latter case the file metadata and bytes correspond at every index. -/
def Files : Prop :=
  ∀ (kind : Kind) (title : String) (items : Array Item) (δ : Float) (joined : Bool)
    (fs : Array File), make kind title items δ joined = .ok fs →
    ∃ pairs : Array (Item × Printed),
      pairs.map Prod.fst = items ∧ pairs.size > 0 ∧
      (∀ p ∈ pairs, p.1.printed = .ok p.2) ∧
      if joined || pairs.size == 1 then
        ∃ f, fs = #[f] ∧ f.body = (if pairs.size == 1 then pairs[0]!.1.name else "") ∧
          Encodes kind title pairs f
      else
        fs.map File.body = items.map Item.name ∧
        ∀ (n : Nat) (p : Item × Printed), pairs[n]? = some p →
          ∃ f, fs[n]? = some f ∧ f.body = p.1.name ∧
            Encodes kind (if p.1.name.isEmpty then title else p.1.name) #[p] f

/-- Two separately named STL files are a possible result even though STL has no name field. -/
example (x y : Printed) (δ : Float) :
    (make .stl "part" #[{ name := "core", printed := .ok x }, { name := "arm", printed := .ok y }]
      δ false).toOption.map (·.map File.body) = some #["core", "arm"] := by
  simp only [make, Array.mapM_eq_mapM_toList, Array.toList_mk, List.mapM_cons,
    List.mapM_nil, Array.isEmpty, Array.size_mk, List.length_cons, List.length_nil,
    Nat.reduceEqDiff, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure,
    Except.bind, Bind.bind, Pure.pure, Except.pure, Functor.map, Except.map]
  rfl

end IdeilProofs.ExportFiles
