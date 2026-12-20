/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# The names under whose symbols the app's programs hold code

Reads the symbols that the file named by the environment variable `CAD_HELD_SYMBOLS` lists, one on
each line as `nm` prints them: those of the app's programs that run `#cad` and of the libraries
that they load. Each symbol of compiled Lean code names a package or none and a name
(`Lean.Name.demangle?`). A name that the environment of `import CadView` does not hold is one that
a file can declare, also through the code that the compiler makes for a declaration (a closed term,
a lifted function, a specialisation for it), and the code under its symbol would then run in the
place of the file's. The census reports every such name that `CadView.Cad.codeUnder?` does not
cover, so a library that a program comes to link cannot open that road without a failing test, and
checks that it found the names of Lake, of the exporter of declarations and of the app's own
package that the tests of this folder use. Every package under whose symbols these programs hold
code must be one that the rule lists (`CadView.Cad.appPackages`), as a module of a project that
requires that package is compiled under the same symbols, whatever its names.
-/

open Lean Elab Command

/-- The package and the name of the compiled code under the symbol `sym` as `nm` prints it (with
the leading underscore of the platform), without the prefix of an initialization and the suffix of
a boxed form; `none` for a symbol that is not one of compiled Lean code or does not read back. -/
def heldName? (sym : String) : Option (Option PkgId × Name) := do
  let mut s := sym
  if s.startsWith "_" then s := (s.drop 1).toString
  if s.startsWith "_init_" then s := (s.drop 6).toString
  if s.endsWith "_00__boxed" then s := (s.dropEnd 10).toString
  else if s.endsWith "___boxed" then s := (s.dropEnd 8).toString
  if s.startsWith "l_" then
    return (none, ← Name.demangle? (s.drop 2).toString)
  else if s.startsWith "lp_" then
    let rest := (s.drop 3).toString
    let pkg := (rest.takeWhile (· != '_')).toString
    return (some pkg, ← Name.demangle? (rest.drop (pkg.length + 1)).toString)
  else none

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
#eval show CommandElabM Unit from do
  let some path ← IO.getEnv "CAD_HELD_SYMBOLS" | throwError "CAD_HELD_SYMBOLS is not set"
  let env ← getEnv
  let mut seen : Std.HashSet (Option PkgId × Name) := {}
  let mut uncovered : Array String := #[]
  let mut unread : Nat := 0
  let mut packages : Std.HashSet PkgId := {}
  for line in ← IO.FS.lines path do
    let sym := line.trimAscii.toString
    unless sym.startsWith "_l_" || sym.startsWith "_lp_" || sym.startsWith "__init_l" do continue
    let some (pkg?, n) := heldName? sym
      | do unread := unread + 1; continue
    if let some p := pkg? then packages := packages.insert p
    for d in declaredNames n do
      if d.isAnonymous || env.contains d || seen.contains (pkg?, d) then continue
      seen := seen.insert (pkg?, d)
      if (codeUnder? pkg? d).isNone then
        uncovered := uncovered.push s!"{d} ({sym})"
  for p in packages.toArray.qsort (· < ·) do
    unless appPackages.contains p do
      logError m!"these programs hold code of the package {p}, which CadView.Cad.appPackages does \
        not list: a module of a project that requires that package is compiled under its symbols"
  for (pkg?, d) in [(none, `Lake.zpad), (none, `LeanExport.M.run),
      (some "ideil", `String.displayWidth)] do
    unless seen.contains (pkg?, d) do
      logError m!"the census did not find {d} in the package {pkg?}: the symbols were not read"
  if uncovered.isEmpty then
    logInfo m!"{seen.size} names that a file can declare are compiled under symbols of code that \
      these programs hold, and each gives the weaker label; {unread} symbols do not read back"
  else
    logError m!"{uncovered.size} names that a file can declare are compiled under symbols of code \
      that these programs hold and do not give the weaker label: \
      {", ".intercalate (uncovered.extract 0 20).toList}"
