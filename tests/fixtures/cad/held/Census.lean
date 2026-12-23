/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# The names under whose symbols the app's programs hold code

Reads the symbols that the file named by the environment variable `CAD_HELD_SYMBOLS` lists, one on
each line as `nm` prints them: those of the app's programs that run `#cad` and of the libraries
that they load. A symbol of compiled Lean code names a package (`lp_`) or none (`l_`), and the
code under it runs in the place of a constant of the file that Lean compiles under the same symbol.
The census checks each symbol against the rule of `CadView.Cad.codeUnder?`, so a library that a
program comes to link cannot open that road without a failing test:

* A symbol of a package must begin with the prefix of a package of the app's programs
  (`CadView.Cad.appPackageOf?`), and the rule must weaken every constant under it. The text of the
  symbol decides, as a symbol does not show where the name of its package ends.
* A symbol without a package must read back as a name (`Lean.Name.demangle?`). A name that the
  environment of `import CadView` does not hold is one that a file can declare, also through the
  code that the compiler makes for a declaration (a closed term, a lifted function, a
  specialisation for it), and the rule must weaken it.

The census first reads planted symbols, each of which it must report or pass as said beside it,
then the file's, and checks that it found the names of Lake, of the exporter of declarations and of
the app's own package that the tests of this folder use.
-/

open Lean Elab Command

/-- The symbol of compiled Lean code that `nm` prints as `sym` (with the leading underscore of the
platform), without the prefix of an initialization and the suffix of a boxed form; `none` for a
symbol of other code. -/
def leanStem? (sym : String) : Option String := do
  let mut s := sym
  if s.startsWith "_" then s := (s.drop 1).toString
  if s.startsWith "_init_" then s := (s.drop 6).toString
  if s.endsWith "_00__boxed" then s := (s.dropEnd 10).toString
  else if s.endsWith "___boxed" then s := (s.dropEnd 8).toString
  if s.startsWith "l_" || s.startsWith "lp_" then some s else none

/-- The name made of the components `cs` (each a name of one component). -/
def ofComponents (cs : List Name) : Name :=
  cs.foldl (init := .anonymous) fun acc c =>
    match c with
    | .str _ s => acc.str s
    | .num _ k => acc.num k
    | .anonymous => acc

/-- True if the component `c` begins a part that Lean's compiler adds to the name of a declaration
(`CadView.Cad.compilerParts`) or numbers a specialisation (`spec_N`). -/
def addedPart (c : Name) : Bool :=
  match c with
  | .str _ s => s.startsWith "spec_" || CadView.Cad.compilerParts.any (s.startsWith ·)
  | _ => false

/-- The declaration whose code the components `seg` name: those before the first part that the
compiler adds (`addedPart`), with the macro scopes of `seg` (from `_@` to `_hyg` and its number),
which the compiler keeps at the end of the declaration's name. -/
def declaredOf (seg : List Name) : Name :=
  let (base, scopes) := match seg.findIdx? (· == Name.str .anonymous "_@") with
    | some i =>
      let rest := seg.drop i
      let n := (rest.findIdx? (· == Name.str .anonymous "_hyg")).getD rest.length
      (seg.take i, rest.take (n + 2))
    | none => (seg, [])
  ofComponents (base.takeWhile (!addedPart ·) ++ scopes)

/-- The declarations whose compiled code Lean names `n`: one for each part of a specialisation
`f._at_.d.spec_N` (`f` and `d`, at every level), each without the parts that the compiler adds
(`declaredOf`). -/
def declaredNames (n : Name) : Array Name := Id.run do
  let mut out : Array Name := #[]
  let mut seg : List Name := []
  for c in n.components do
    if c == Name.str .anonymous "_at_" then
      out := out.push (declaredOf seg.reverse)
      seg := []
    else seg := c :: seg
  return out.push (declaredOf seg.reverse)

open CadView.Cad in
/-- What the census finds in the symbols `syms` (as `nm` prints them; other lines are passed
over), against the environment `env`: the names that it read, each with the package of the app's
programs with whose prefix its symbol begins, or none for a symbol without a package; and the faults,
one for each symbol of a package that begins with no prefix of the app's packages or that the rule
leaves exact, each symbol without a package that does not read back as a name, and each name that a
file can declare (one that `env` does not hold, the parts that the compiler adds cut off) under a
symbol without a package that the rule leaves exact. -/
def census (env : Environment) (syms : Array String) :
    Std.HashSet (Option PkgId × Name) × Array String := Id.run do
  let mut seen : Std.HashSet (Option PkgId × Name) := {}
  let mut faults : Array String := #[]
  for sym in syms do
    let some stem := leanStem? sym | continue
    if stem.startsWith "lp_" then
      match appPackageOf? stem with
      | none =>
        faults := faults.push s!"{sym}: a symbol of a package whose prefix is none of those of the \
          app's packages (CadView.Cad.appPackages)"
      | some p =>
        if (codeUnder? stem .anonymous).isNone then
          faults := faults.push s!"{sym}: a symbol of the package {p} that the rule leaves exact"
        if let some n := Name.demangle? (stem.drop (mkPackageSymbolPrefix (some p)).length).toString
        then seen := seen.insert (some p, n)
    else
      let some n := Name.demangle? (stem.drop 2).toString
        | do faults := faults.push s!"{sym}: does not read back as a name"; continue
      for d in declaredNames n do
        if d.isAnonymous || env.contains d || seen.contains (none, d) then continue
        seen := seen.insert (none, d)
        if (codeUnder? d.mangle d).isNone then
          faults := faults.push s!"{d} ({sym}): a name that a file can declare that the rule \
            leaves exact"
  return (seen, faults)

/-- Planted symbols, each with whether the census must report a fault for it: the private `_foo`
of `cadview` and `foo` of a package `cadview_`, which share a symbol; the private `le32` of
CadView, whose symbol a constant of a package `cadview_` can have; a symbol of
a package named `ideil-tools`, whose prefix begins with that of `ideil`; an initialization of
leancad; Lake's `zpad` and its boxed form (passed, as the rule weakens each); packages named
`ideil_extra`, under whose symbols no constant of `ideil` can be, `cadviewx` and `mathlib`, outside
the app's packages; a symbol without a package that does
not read back as a name; and a name that a file can declare and that no rule covers (each a fault). -/
def plantedSymbols : List (String × Bool) :=
  [("_lp_cadview___foo", false),
   ("_lp_cadview___private_CadView_Scene_Decode_0__CadView_Scene_le32", false),
   ("_lp_ideil__extra_Foo_bar", true), ("_lp_ideil_x2dtools_Foo_baz", false),
   ("__init_lp_leancad_LeanKernel_planted", false), ("_l_Lake_zpad", false),
   ("_l_Lake_zpad___boxed", false), ("_lp_cadviewx_Foo_bar", true),
   ("_lp_mathlib_Foo_bar", true), ("_l_Foo_00bar", true), ("_l_Census_planted", true)]

#eval show CommandElabM Unit from do
  let env ← getEnv
  let wrong := plantedSymbols.filter fun (sym, fault) => (census env #[sym]).2.isEmpty == fault
  if wrong.isEmpty then
    logInfo m!"the census reads its {plantedSymbols.length} planted symbols as it must"
  else
    logError m!"the census reads these planted symbols wrongly: {wrong.map (·.1)}"

#eval show CommandElabM Unit from do
  let some path ← IO.getEnv "CAD_HELD_SYMBOLS" | throwError "CAD_HELD_SYMBOLS is not set"
  let syms := (← IO.FS.lines path).map (·.trimAscii.toString)
  let (seen, faults) := census (← getEnv) syms
  for (pkg?, d) in [(none, `Lake.zpad), (none, `LeanExport.M.run),
      (some "ideil", `String.displayWidth)] do
    unless seen.contains (pkg?, d) do
      logError m!"the census did not find {d} in the package {pkg?}: the symbols were not read"
  if faults.isEmpty then
    logInfo m!"{seen.size} names are compiled under symbols of code that these programs hold, and \
      each that a file can declare gives the weaker label"
  else
    logError m!"{faults.size} symbols of code that these programs hold are not covered by the rule: \
      {", ".intercalate (faults.extract 0 20).toList}"
