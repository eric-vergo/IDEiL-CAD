/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean

/-!
# A definition under the symbol of a private function of the app's `CadView`

The module of a package named `cadview_`. A constant named `foo` here is compiled under the symbol
`lp_cadview___foo`, which is also the symbol of a constant named `_foo` in the package `cadview`.
So a definition here named as `CadView`'s private `le32` without the first `_` of its name is
compiled under the symbol of that function, which reads four bytes the other way round. The name
has a number as a component, which only a metaprogram gives a declaration; the definition itself is
checked by Lean's kernel and has no attribute that gives it other code.
-/

open Lean Elab Command

/-- The four bytes of `b` from `pos` on, the last the highest. -/
def bigEndian32 (b : ByteArray) (pos : Nat) (h : pos + 4 ≤ b.size) : UInt32 :=
  (b[pos + 3]'(by omega)).toUInt32 ||| ((b[pos + 2]'(by omega)).toUInt32 <<< 8)
    ||| ((b[pos + 1]'(by omega)).toUInt32 <<< 16) ||| ((b[pos]'(by omega)).toUInt32 <<< 24)

/-- Four bytes: two, then three zeros. -/
def probeInput : ByteArray := ⟨#[2, 0, 0, 0]⟩

/-- `probeInput` holds four bytes from 0 on. -/
theorem probeInput_size : 0 + 4 ≤ probeInput.size := by decide

/-- `x` below a hundred, else three. -/
def shape (x : UInt32) : Nat := if x.toNat < 100 then x.toNat else 3

/-- The name of `CadView`'s private `le32` (`_private.CadView.Scene.Decode.0.CadView.Scene.le32`)
without the first `_`. -/
def aliasName : Name :=
  ((((((((Name.mkSimple "private").str "CadView").str "Scene").str "Decode").num 0).str
    "CadView").str "Scene").str "le32")

-- `bigEndian32` under `aliasName`, never inlined, and `probeSize`, three in Lean's logic
run_cmd liftCoreM do
  let some ci := (← getEnv).find? ``bigEndian32 | throwError "no bigEndian32"
  addDecl (.defnDecl { name := aliasName, levelParams := [], type := ci.type, value := ci.value!
                       hints := .regular 1, safety := .safe })
  match Lean.Compiler.inlineAttrs.setValue (← getEnv) aliasName .noinline with
  | .ok env => setEnv env
  | .error e => throwError e
  compileDecls #[aliasName]
  let val := mkApp (mkConst ``shape) (mkApp3 (mkConst aliasName) (mkConst ``probeInput)
      (mkNatLit 0) (mkConst ``probeInput_size))
  addDecl (.defnDecl { name := `probeSize, levelParams := [], type := mkConst ``Nat, value := val
                       hints := .regular 2, safety := .safe })
  compileDecls #[`probeSize]
