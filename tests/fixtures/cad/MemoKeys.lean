/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# The key of the memo of `#cad`, by data alone

The key of one term (`CadView.Cad.memoKey`) in two states of the environment that give the term
other compiled code or another value: the two keys must differ. No term is evaluated and no command
`#cad` runs; each state is a copy of the environment that is thrown away.

## Tags

CAD, memo, test
-/

open Lean Meta Elab Command LeanKernel CadView.Cad

/-- The height of `tower`. -/
def height : Surd := 3

/-- Another height. -/
def otherHeight : Surd := 4

/-- The term whose key is compared. -/
def tower : Solid := Solid.block (vec 0 0 0) (vec 1 1 height)

/-- The key of `tower` at the depth `depth` in the present environment. -/
def keyOf (depth : Nat := 8) : MetaM MemoKey := do
  otherCodeNames.set {}
  let env ← getEnv
  let e := Lean.mkConst ``tower
  return memoKey env e (← scan env e scanBudget #[] (← csimpForms)) depth

/-- The environment that a change of an attribute gives. -/
def change (e : Except String Environment) : CoreM Unit :=
  match e with
  | .ok env => setEnv env
  | .error why => throwError why

/-- Logs an error unless `a` and `b` are equal keys exactly when `same` is true. -/
def compare (name : String) (a b : MemoKey) (same := false) : MetaM Unit := do
  unless (a == b) == same do
    logError m!"{name}: the keys are {if same then "not " else ""}equal"

/-- `compare` for the key in the state that `x` makes and the key without it. -/
def expect (name : String) (x : MetaM Unit) (depth : Nat := 8) (same := false) : MetaM Unit := do
  let a ← keyOf
  compare name a (← withoutModifyingEnv do x; keyOf depth) same

set_option warn.sorry false in
#eval show MetaM Unit from do
  expect "control: the same state" (pure ()) (same := true)
  expect "another depth" (pure ()) (depth := 7)
  expect "implemented_by on a dependency" do
    change (Compiler.implementedByAttr.setParam (← getEnv) ``height ``otherHeight)
  expect "extern on a dependency" do
    change (externAttr.setParam (← getEnv) ``height
      { entries := [.standard `all "tower_height"] })
  expect "an initialization of a dependency" do
    change (regularInitAttr.setParam (← getEnv) ``height ``otherHeight)
  expect "export on a dependency" do
    change (exportAttr.setParam (← getEnv) ``height `tower_height)
  expect "a lemma of the form of csimp, its attribute not set" do
    let eq ← mkEq (Lean.mkConst ``height) (Lean.mkConst ``otherHeight)
    addDecl <| .thmDecl
      { name := `height_eq, levelParams := [], type := eq, value := ← mkSorry eq true }
  -- fields that need another declaration of the same name, as after an edit of the text
  let a ← keyOf
  let onHeight (f : Dep → Dep) : MemoKey :=
    { a with deps := a.deps.map fun d => if d.name == ``height then f d else d }
  unless a.deps.any (·.name == ``height) do logError "the key does not hold the dependency height"
  compare "another value of a dependency" a <|
    onHeight ({ · with value? := some (Lean.mkConst ``otherHeight) })
  compare "another type of a dependency" a <| onHeight ({ · with type := Lean.mkConst ``Nat })
  compare "another symbol of a dependency" a <|
    onHeight fun d => { d with symbol := d.symbol ++ "x" }
  compare "a dependency less" a { a with deps := a.deps.filter (·.name != ``height) }
  compare "another exported declaration" a
    { a with exportedUnder := #[(``height, ``otherHeight)] }
  if a.code.isEmpty then logError "the key holds no compiled code"
  compare "other compiled code" a { a with code := a.code.map fun (c, s) => (c, s ++ " ") }
  unless (← Core.getMessageLog).hasErrors do logInfo "CAD memo key controls passed"
