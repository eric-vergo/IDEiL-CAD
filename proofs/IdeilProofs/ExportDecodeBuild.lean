/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Codex (OpenAI)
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

end IdeilProofs.ExportDecode
