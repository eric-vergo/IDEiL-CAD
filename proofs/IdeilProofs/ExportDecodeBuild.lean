/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Codex (OpenAI), GPT-6.3 Astra
-/
import IdeilProofs.ExportDecode

/-!
# Object identifiers and build references in exported 3MF models

Read the identifiers next to the object names. Compare them with the entire build list at the
end of the model, including the closing elements. The check concerns the ordered references
and declarations. It does not compare meshes or materials.

## Main statements

* `IdeilProofs.ExportDecode.buildLaw` relates the declarations to the exact build suffix.
-/

namespace IdeilProofs.ExportDecode

open CadView.Cad.Print

/-- The complete build section of an exported model, with one item for each identifier. -/
def buildTail (ids : List String) : ByteArray :=
  let items := ids.foldr (fun id out => "<item objectid=\"" ++ id ++ "\"/>\n" ++ out) ""
  ("</resources>\n<build>\n" ++ items ++ "</build>\n</model>\n").toUTF8

/-- Every successful archive has one numbered declaration per body. The entire build list
is precisely the references to those decoded identifiers, once each and in the same order. -/
def BuildLaw : Prop :=
  ∀ (title note : String) (l : Array Named) (b : ByteArray),
    threeMf title note l = .ok b →
      ∃ rows before, readDeclarations b = some rows ∧ rows = numbered l ∧
        modelBytes b = some (before ++ buildTail (rows.map Prod.fst))

/-- Appending a line adds a single UTF-8 line feed. -/
private theorem newline (b : ByteArray) : b.push 10 = b ++ "\n".toUTF8 := by
  rw [ByteArray.ext_iff, ← Array.toList_inj, ByteArray.toList_data_append]
  exact Array.toList_push

/-- Read the order of the item lines from the bytes accumulated by the writer's loop. -/
private theorem items (xs : List Nat) (b : ByteArray) :
    (forIn xs b (m := Id) (fun i buf =>
      pure (.yield ((buf ++ s!"<item objectid=\"{i + 1}\"/>".toUTF8).push 10)))) =
      b ++ ((xs.map (fun i => toString (i + 1))).foldr
        (fun id out => "<item objectid=\"" ++ id ++ "\"/>\n" ++ out) "").toUTF8 := by
  induction xs generalizing b with
  | nil => simp; rfl
  | cons i xs ih =>
    rw [List.forIn_cons, pure_bind]
    dsimp only
    rw [ih, newline, List.map_cons, List.foldr_cons]
    simp only [String.toUTF8_eq_toByteArray, String.toByteArray_append, ByteArray.append_assoc]
    rfl

/-- The closing lines and the intervening item loop occupy precisely the declared suffix. -/
private theorem closing (l : Array Named) (b : ByteArray) :
    let buf := (b ++ "</resources>\n<build>".toUTF8).push 10
    let out : ByteArray := forIn (List.range' 0 l.size) buf (m := Id) (fun i acc =>
      pure (.yield ((acc ++ s!"<item objectid=\"{i + 1}\"/>".toUTF8).push 10)))
    ∃ pre : ByteArray, (out ++ "</build>\n</model>".toUTF8).push 10 =
      pre ++ buildTail ((numbered l).map Prod.fst) := by
  dsimp only
  refine ⟨b, ?_⟩
  rw [items, newline, newline]
  simp only [buildTail, numbered, List.map_map, String.toUTF8_eq_toByteArray,
    String.toByteArray_append, ByteArray.append_assoc]
  rfl

/-- The value returned by a pure writer loop passes directly to the next line. -/
private theorem bind_writer {α β : Type} (a : Id α) (f : α → Id β) :
    (a >>= f) = f a := rfl

/-- The identifiers paired with the names read from the objects are precisely the references
in the closing build section of the archived model. -/
theorem buildLaw (title note : String) (l : Array Named) (b : ByteArray)
    (hb : threeMf title note l = .ok b) :
    ∃ rows before, readDeclarations b = some rows ∧ rows = numbered l ∧
      modelBytes b = some (before ++ buildTail (rows.map Prod.fst)) := by
  have suffix : ∃ pre, modelPart title note l = pre ++ buildTail ((numbered l).map Prod.fst) := by
    simp only [modelPart, Id.run, bind_writer, Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    split <;> apply closing l
  obtain ⟨pre, heq⟩ := suffix
  exact ⟨numbered l, pre, declared title note l b hb, rfl,
    (zipLaw title note l b hb).trans (congrArg some heq)⟩

end IdeilProofs.ExportDecode
