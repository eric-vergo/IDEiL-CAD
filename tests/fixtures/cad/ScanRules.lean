/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# The rules of the scan of `#cad`, by data alone

What the scan says of small terms, one rule at a time. No term is evaluated and no command `#cad`
runs: each declaration or attribute that a rule looks for is put into a copy of the environment,
the functions of the library are asked about it, and the copy is thrown away. The control beside a
rule asks the same without it.

## Tags

CAD, exactness, test
-/

open Lean Meta Elab Command LeanKernel CadView.Cad

/-- The height of `tower`. -/
def height : Surd := 3

/-- Another height, which some entries put in the place of `height`. -/
def otherHeight : Surd := 4

/-- The term that most entries ask about. -/
def tower : Solid := Solid.block (vec 0 0 0) (vec 1 1 height)

/-- A height whose name lies under a part of Lean's toolchain. -/
def Lake.towerHeight : Surd := 3

/-- A type with the constructor index that Lean generates. -/
inductive Level where | low | high

set_option genCtorIdx false in
/-- A type without one; the entries give it an index. -/
inductive Bare where | low | high

/-- Runs `x` in a copy of the environment that is thrown away, with no name remembered from an
earlier scan, and logs an error unless its answer holds every text of `want`, or is empty when
`want` is. -/
def expect (name : String) (want : List String) (x : MetaM String) : MetaM Unit := do
  otherCodeNames.set {}
  let got ← try withoutModifyingEnv x catch e => pure s!"failed: {← e.toMessageData.toString}"
  unless want.all (got.contains ·) && (!want.isEmpty || got.isEmpty) do
    logError m!"{name}: expected {want}, got: {got}"

/-- The environment that a change of an attribute gives. -/
def change (e : Except String Environment) : CoreM Unit :=
  match e with
  | .ok env => setEnv env
  | .error why => throwError why

/-- The reasons that a scan of the constant `c` gives for a weaker label, and the proofs that keep
the term from being evaluated. -/
def reasons (c : Name) : MetaM String := do
  let s ← scan (← getEnv) (mkConst c) scanBudget #[] (← csimpForms)
  let hits := s.hits ++ (← unprovedHits s)
  let proofs ← unprovedProofs s
  return "; ".intercalate <| hits.toList.map (fun (w, _) => s!"{w.name} {w.why}") ++
    proofs.toList.map fun (c, axs, _) => s!"{c} rests on {axs}"

/-- The answer of `ctorIdxKind` in words. -/
def kindWords : CtorIdxKind → String
  | .own => "own"
  | .unverified => "unverified"
  | .other => "other"

/-- Gives `Bare` the index that Lean would generate, with the compiled code `code` of it (`none`:
the code that Lean would give it). -/
def giveIndex (code : Option (Expr → MetaM Expr)) : MetaM Unit := do
  let some g ← generatedCtorIdx? ``Bare | throwError "no index for Bare"
  let impl ← match code with
    | some f => f g.type
    | none => pure g.impl
  let add (name : Name) (value : Expr) (safety : DefinitionSafety) : MetaM Unit :=
    addDecl <| .defnDecl
      { name, levelParams := g.levelParams, type := g.type, value, hints := .abbrev, safety }
  add `Bare.ctorIdx g.value .safe
  add `Bare.ctorIdx._impl impl .unsafe
  change (Compiler.implementedByAttr.setParam (← getEnv) `Bare.ctorIdx `Bare.ctorIdx._impl)

set_option warn.sorry false in
#eval show MetaM Unit from do
  expect "control: a plain term" [] (reasons ``tower)
  -- the constructor index
  expect "the file's own index" ["own"] do return kindWords (← ctorIdxKind ``Level.ctorIdx)
  expect "an index with Lean's own code" ["own"] do
    giveIndex none
    return kindWords (← ctorIdxKind `Bare.ctorIdx)
  expect "an index with other code" ["other"] do
    giveIndex <| some fun type =>
      forallTelescope type fun args _ => mkLambdaFVars args (mkRawNatLit 0)
    return kindWords (← ctorIdxKind `Bare.ctorIdx)
  expect "an index of an imported module" ["unverified"] do
    return kindWords (← ctorIdxKind ``Lean.Json.ctorIdx)
  -- compiled code that is other code
  expect "export" ["height is exported under the symbol tower_height"] do
    change (exportAttr.setParam (← getEnv) ``height `tower_height)
    reasons ``tower
  expect "implemented_by" ["height is run as otherHeight in compiled code"] do
    change (Compiler.implementedByAttr.setParam (← getEnv) ``height ``otherHeight)
    reasons ``tower
  expect "extern" ["height is run as external code in compiled code"] do
    change (externAttr.setParam (← getEnv) ``height
      { entries := [.standard `all "tower_height"] })
    reasons ``tower
  expect "an initialization" ["height is given its compiled value by an initialization"] do
    change (regularInitAttr.setParam (← getEnv) ``height ``otherHeight)
    reasons ``tower
  -- symbols
  expect "exported under the symbol of another constant" ["otherHeight"] do
    let env ← getEnv
    let table := ({} : Std.HashMap String Name).insert (getSymbolStem env ``height) ``otherHeight
    return ((exportedOver env table ``height).map toString).getD ""
  expect "control: exported under its own symbol" [] do
    let env ← getEnv
    let table := ({} : Std.HashMap String Name).insert (getSymbolStem env ``height) ``height
    return ((exportedOver env table ``height).map toString).getD ""
  expect "a name under Lake" ["is compiled under the symbol"] do
    return ((heldUnder? (← getEnv) ``Lake.towerHeight).map (·.why)).getD ""
  expect "control: a name of the file" [] do
    return ((heldUnder? (← getEnv) ``height).map (·.why)).getD ""
  expect "a name seen under other code before" ["height was reached by a #cad command"] do
    otherCodeNames.modify (·.insert ``height)
    reasons ``tower
  -- modules
  expect "an environment without this leancad" ["LeanKernel"] do
    return ((kernelDiffers? (← mkEmptyEnvironment)).map toString).getD ""
  expect "control: this leancad" [] do
    return ((kernelDiffers? (← getEnv)).map toString).getD ""
  expect "a module is trusted by its whole name" ["false true false true"] do
    return s!"{isLeanLibrary `Init.Towers} {isLeanLibrary `Init.Prelude} \
      {isKernel `LeanKernel.Towers} {isKernel `LeanKernel.Surd}"
  -- floating point
  expect "a function on 32-bit and on 64-bit floating-point numbers, and on naturals"
      ["true true false"] do
    let env ← getEnv
    return s!"{floatingPoint env ``Float32.add} {floatingPoint env ``Float.add} \
      {floatingPoint env ``Nat.add}"
  -- names of the compiler's own code
  expect "a declaration under such a name" ["tower._closed_3"] do
    addDecl <| .defnDecl
      { name := `tower._closed_3, levelParams := [], type := mkConst ``Nat,
        value := mkRawNatLit 3, hints := .abbrev, safety := .safe }
    return ", ".intercalate ((← compilerNamedDecls).map toString).toList
  expect "control: no such declaration" [] do
    return ", ".intercalate ((← compilerNamedDecls).map toString).toList
  -- proofs
  expect "an index in range by sorry" ["picked rests on #[sorryAx]"] do
    let list ← mkListLit (mkConst ``Surd) [mkConst ``height, mkConst ``otherHeight]
    let inRange ← mkLt (mkRawNatLit 1) (← mkAppM ``List.length #[list])
    addDecl <| .thmDecl
      { name := `inRange, levelParams := [], type := inRange, value := ← mkSorry inRange true }
    let at_ ← mkAppM ``Fin.mk #[mkRawNatLit 1, mkConst `inRange]
    addDecl <| .defnDecl
      { name := `picked, levelParams := [], type := mkConst ``Surd,
        value := ← mkAppM ``List.get #[list, at_], hints := .abbrev, safety := .safe }
    reasons `picked
  expect "a lemma of the form of csimp by sorry"
      ["height_eq can put otherHeight in the place of height", "height_eq rests on #[sorryAx]"] do
    let eq ← mkEq (mkConst ``height) (mkConst ``otherHeight)
    addDecl <| .thmDecl
      { name := `height_eq, levelParams := [], type := eq, value := ← mkSorry eq true }
    reasons ``tower
  -- the kernel's second check
  expect "a declaration that the kernel does not accept"
      ["Lean's kernel does not accept this term"] do
    let one := mkRawNatLit 1
    let wrong ← mkEq one (mkRawNatLit 2)
    withOptions (debug.skipKernelTC.set · true) do
      addDecl <| .thmDecl
        { name := `wrongProof, levelParams := [], type := wrong, value := ← mkEqRefl one }
    return ", ".intercalate <|
      (← recheck #[`wrongProof] 5000).toList.map (uncheckedText `wrongProof)
  expect "control: the kernel accepts the term" [] do
    return ", ".intercalate <| (← recheck #[``tower] 5000).toList.map (uncheckedText ``tower)
  expect "a reach beyond the budget" ["the term relies on 2 declarations outside leancad"] do
    return ", ".intercalate <| (← recheck #[``tower] 1).toList.map (uncheckedText ``tower)
  -- the names of temporary definitions
  expect "no temporary name is given twice, and a name with a twin is left out" [] do
    let env ← getEnv
    let first ← temporaryName env `_cadAngle
    let second ← temporaryName env `_cadAngle
    let next := freshName.freshIndex env `_cadAngle 1
    let .str _ text := second | return "a name without text"
    let some i := (text.drop "_cadAngle_".length).toString.toNat? | return s!"the name {second}"
    let twinned := (`_cadAngle).appendIndexAfter (i + 1)
    addDecl <| .defnDecl
      { name := Compiler.mkUnsafeRecName twinned, levelParams := [], type := mkConst ``Nat,
        value := mkRawNatLit 0, hints := .abbrev, safety := .unsafe }
    let third ← temporaryName (← getEnv) `_cadAngle
    let wrong := first == second || third == twinned || third == second || next != 1
    return if wrong then s!"{first} {second} {third}, least {next}" else ""
  -- the names in a warning
  expect "the path of a file is left out of a name" [] do
    let t := withoutPaths
      "«instX_external:file:///tmp/a.lean» and «a b» and «instY_external:file:/b»"
    return if t == "instX and «a b» and instY" then "" else t
  otherCodeNames.set {}
  unless (← Core.getMessageLog).hasErrors do logInfo "CAD scan controls passed"
