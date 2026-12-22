/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# More rules of the scan of `#cad`, and the fields of the memo's key, by data alone

Beside `ScanRules.lean` and `MemoKeys.lean`, the rules that need a term of their own: each entry has
the name of the rule of `CadView.Cad.scan`, or of the field of `CadView.Cad.memoKey` or of one of
its dependencies, and fails when that rule or field is gone. No term is evaluated and no command
`#cad` runs.

## Tags

CAD, exactness, test
-/

open Lean Meta Elab Command LeanKernel CadView.Cad

/-- The height of `tower`. -/
def height : Surd := 3

/-- Another height. -/
def otherHeight : Surd := 4

/-- The term that some entries ask about. -/
def tower : Solid := Solid.block (vec 0 0 0) (vec 1 1 height)

/-- A type with the constructor index that Lean generates. -/
inductive Level where | low | high

/-- A height that a comparison in floating point chooses. -/
def floatHeight : Surd := if (3.5 : Float) < 4.5 then 3 else 4

/-- A height from an angle of leancad's `degrees`. -/
def turnedHeight : Surd := (degrees 7).1

/-- A function that does not end. -/
partial def climb (n : Nat) : Nat := climb (n + 1)

/-- A number that Lean's logic does not know. -/
opaque secret : Nat

/-- A height from a constant of Lean's library whose value rests on an opaque one. -/
def opaqueHeight : Surd := Surd.ofRat (Lean.opaqueId 3)

/-- A part without a surface, with a box given by hand. -/
def boxed : Solid := .prim [] (some ⟨(0, 0, 0), (1, 1, 1)⟩)

/-- A surface given by hand. -/
def bySurface : Solid := .prim [(.egg (vec 0 0 0) (vec 1 0 0) (vec 1 1 0) (vec 0 0 1), false)] none

/-- `tower` and a block of the other height. -/
def twice : Solid := tower ∪ Solid.block (vec 0 0 0) (vec 1 1 otherHeight)

/-- A constructor index in a height. -/
def levelHeight : Surd := Surd.ofRat (Level.low.ctorIdx : Rat)

/-- Reports an entry whose answer does not hold each of `want` (`want` empty: is not empty). -/
def expect (name : String) (want : List String) (x : MetaM String) : MetaM Unit := do
  otherCodeNames.set {}
  let got ← try withoutModifyingEnv x catch e => pure s!"failed: {← e.toMessageData.toString}"
  unless want.all (got.contains ·) && (!want.isEmpty || got.isEmpty) do
    logError m!"{name}: expected {want}, got: {got}"

/-- The environment `e`, when it could be made. -/
def change (e : Except String Environment) : CoreM Unit :=
  match e with | .ok env => setEnv env | .error why => throwError why

/-- What the scan says of the term `e`. -/
def reasonsOf (e : Expr) (budget := scanBudget) : MetaM String := do
  let s ← scan (← getEnv) e budget #[] (← csimpForms)
  let hits := s.hits ++ (← unprovedHits s)
  return "; ".intercalate <| hits.toList.map (fun (w, _) => s!"{w.name} {w.why}") ++
    (if s.complete then [] else ["the scan stopped at its budget"])

/-- What the scan says of the constant `c`. -/
def reasons (c : Name) : MetaM String := reasonsOf (mkConst c)

/-- The key of the term `e` at depth 8. -/
def keyOf (e : Expr) : MetaM MemoKey := do
  otherCodeNames.set {}
  return memoKey (← getEnv) e (← scan (← getEnv) e scanBudget #[] (← csimpForms)) 8

/-- `d` exported under the symbol of `c`. -/
def exportOver (d c : Name) : MetaM Unit := do
  change (exportAttr.setParam (← getEnv) d (.mkSimple (getSymbolStem (← getEnv) c)))

set_option warn.sorry false in
#eval show MetaM Unit from do
  expect "scan-floats" ["floating point"] (reasons ``floatHeight)
  expect "scan-leancad-list" ["LeanKernel.degrees rounds"] (reasons ``turnedHeight)
  expect "scan-library-opaque" ["Lean.opaqueId"] (reasons ``opaqueHeight)
  expect "partial-definition" ["climb is a partial definition"] (reasons ``climb)
  expect "opaque-of-the-file" ["secret "] (reasons ``secret)
  expect "unsafe-rec-twin" ["height is compiled from"] do
    addDecl <| .defnDecl
      { name := Compiler.mkUnsafeRecName ``height, levelParams := [], type := mkConst ``Surd,
        value := mkConst ``otherHeight, hints := .abbrev, safety := .unsafe }
    reasons ``tower
  let some (.defnInfo b) := (← getEnv).find? ``boxed | throwError "boxed"
  let some (.defnInfo f) := (← getEnv).find? ``bySurface | throwError "bySurface"
  expect "box-in-the-term" ["a box by hand"] (reasonsOf b.value)
  expect "surface-in-the-term" ["a surface by hand"] (reasonsOf f.value)
  expect "box-in-a-definition" ["boxed gives a part of the recipe a box by hand"] (reasons ``boxed)
  expect "surface-in-a-definition" ["bySurface gives the recipe a surface by hand"]
    (reasons ``bySurface)
  expect "scan-exported-over" ["height is compiled under the symbol", "otherHeight"] do
    exportOver ``otherHeight ``height; reasons ``tower
  expect "scan-other-leancad" ["is a module of leancad that differs"] do
    let s ← scan (← mkEmptyEnvironment) (mkConst ``tower) scanBudget #[] {}
    return "; ".intercalate (s.hits.toList.map fun (w, _) => s!"{w.name} {w.why}")
  expect "scan-budget" ["the scan stopped at its budget"] (reasonsOf (mkConst ``tower) 1)
  expect "control: the budget" [] (reasons ``tower)
  -- the key of the memo
  let differ (name : String) (a b : MemoKey) : MetaM Unit := do
    if a == b then logError m!"{name}: the keys are equal"
  let op (f : Name) : Expr := mkApp2 (mkConst f) (mkConst ``tower) (mkConst ``tower)
  differ "key-term" (← keyOf (op ``Solid.union)) (← keyOf (op ``Solid.inter))
  let a ← keyOf (mkConst ``twice)
  differ "key-rewrites" a (← withoutModifyingEnv do
    let eq ← mkEq (mkConst ``height) (mkConst ``otherHeight)
    addDecl <| .thmDecl
      { name := `height_eq, levelParams := [], type := eq, value := ← mkSorry eq true }
    keyOf (mkConst ``twice))
  differ "key-exported-under" (← keyOf (mkConst ``tower)) (← withoutModifyingEnv do
    exportOver ``otherHeight ``height; keyOf (mkConst ``tower))
  -- `twice` reaches both heights, so only the field itself tells the two states apart
  differ "dep-implemented-by" a (← withoutModifyingEnv do
    change (Compiler.implementedByAttr.setParam (← getEnv) ``height ``otherHeight)
    keyOf (mkConst ``twice))
  differ "dep-initialization" a (← withoutModifyingEnv do
    change (regularInitAttr.setParam (← getEnv) ``height ``otherHeight)
    keyOf (mkConst ``twice))
  let some h := a.deps.find? (·.name == ``height) | throwError "no dependency height"
  unless h.value?.isSome do logError "dep-value: the key does not hold the value of height"
  unless h.type == mkConst ``Surd do logError "dep-type: the key does not hold the type of height"
  unless h.symbol == getSymbolStem (← getEnv) ``height do
    logError "dep-symbol: the key does not hold the symbol"
  let l ← keyOf (mkConst ``levelHeight)
  unless l.deps.any (fun d => d.name == ``Level.ctorIdx && d.ownIndex) do
    logError "dep-own-index: the key does not say that the index is Lean's own"
  unless (← Core.getMessageLog).hasErrors do logInfo "more CAD controls passed"
