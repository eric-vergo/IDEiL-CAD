/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Names under whose symbols a process can hold other code

Lean's interpreter looks for the compiled code of a constant by its symbol in the whole process,
whichever module declared the constant, and runs what it finds there in the constant's place. A
process that runs Lean can hold the code of modules that the file does not import: Lake's library,
which Lake gives the worker of a file of a Lake project as a plugin and which the app's engine
library links, holds the code of `Lake` and of `LeanExport`, and the app's programs hold the code
of their own packages. So a constant of the file compiled under such a symbol is approximate, with
the reason: one whose name begins with a first component of a part of Lean's toolchain outside its
library, and one compiled in a package of the app's programs. A name that an earlier `#cad` of
the process saw compiled under such a symbol keeps the weaker label, as the interpreter keeps the
code that it found for a name until the process ends. No process holds code under the names of
this file, so the values are the same everywhere; the tests of `held/` use names whose code the
app's programs and Lake's library hold.
-/

open LeanKernel Solid set_option cad.bounds false

/-- Two more than its argument, in the namespace of Lake. -/
def Lake.twoMore (n : Nat) : Nat := n + 2

/-- Five in Lean's logic. -/
def lakeSize : Rat := Lake.twoMore 3

example : lakeSize = 5 := by decide

#cad block (vec 0 0 0) (vec (Surd.ofRat lakeSize) 1 1)

namespace LeanExport

/-- Three more than its argument, in the namespace of the exporter of declarations. -/
def threeMore (n : Nat) : Nat := n + 3

end LeanExport

/-- Four in Lean's logic. -/
def exporterSize : Rat := LeanExport.threeMore 1

example : exporterSize = 4 := by decide

#cad block (vec 0 0 0) (vec (Surd.ofRat exporterSize) 1 1)

/-- Six, through a definition in the namespace of a part of Lean's toolchain that no process
holds. -/
def LeanChecker.sixSize : Rat := 6

#cad block (vec 0 0 0) (vec (Surd.ofRat LeanChecker.sixSize) 1 1)

/-!
The same names in one process, compiled first in a package that the app's programs do not link
(exact), then in one that they link (approximate, with the package named), then in none: the
interpreter keeps the code that it found under the second symbol for the names, so the third is
approximate too.
-/

open Lean Elab Command in
/-- Elaborate, and forget again, the definition `markOne` and the size `markSize` (three in
Lean's logic), compiled in the package `pkg?`, and a `#cad` of a block of that height. -/
def cadPackaged (pkg? : Option PkgId) : CommandElabM Unit := do
  withoutModifyingEnv do
    modifyEnv (·.setModulePackage pkg?)
    elabCommand (← `(def $(mkIdent `markOne) (n : Nat) : Nat := n + 1))
    elabCommand (← `(def $(mkIdent `markSize) : Rat := $(mkIdent `markOne) 2))
    elabCommand (← `(#cad block (vec 0 0 0) (vec (Surd.ofRat $(mkIdent `markSize)) 1 1)))

open Lean Elab Command in
#eval show CommandElabM Unit from do
  cadPackaged (some "sketch")
  cadPackaged (some "pilean")
  cadPackaged none

/-!
Names that carry the first component of a part of Lean's toolchain only through the module that
declares them, as a file of a project at `Lake/Probe.lean` declares them: a private name, whose
symbol names its module, and a name that a macro makes, whose macro scopes name it.
-/

open Lean Elab Command in
/-- In the module `Lake.Probe`: the private definition `privFour` and the size `privSize` (four in
Lean's logic), then the size `hygSix` (six) with the macro scopes that a macro of the module gives
it; a `#cad` of each. -/
def cadInLakeModule : CommandElabM Unit := do
  withoutModifyingEnv do
    modifyEnv (·.setMainModule `Lake.Probe)
    elabCommand (← `(private def $(mkIdent `privFour) : Nat := 4))
    elabCommand (← `(def $(mkIdent `privSize) : Rat := $(mkIdent `privFour)))
    elabCommand (← `(#cad block (vec 0 0 0) (vec (Surd.ofRat $(mkIdent `privSize)) 1 1)))
    let hyg := addMacroScope `Lake.Probe `hygSix 2
    elabCommand (← `(def $(mkIdent hyg) : Rat := 6))
    elabCommand (← `(#cad block (vec 0 0 0) (vec (Surd.ofRat $(mkIdent hyg)) 1 1)))

#eval cadInLakeModule

/-!
Packages whose symbols can be those of a package of the app's programs, as a symbol does not show
where the name of its package ends: `cadview_` (its `foo` has the symbol of `_foo` in `cadview`)
and `ideil-tools`, approximate with the app's package named; `ideil_extra`, whose symbols begin with
the prefix of `ideil` and then as no name does (`_e`), and `cadviewx`, whose symbols begin otherwise,
exact.
-/

open Lean Elab Command in
/-- Elaborate, and forget again, the definition `one` and the size `size` (two in Lean's logic),
compiled in the package `pkg`, and a `#cad` of a block of that height. -/
def cadInPackage (pkg : PkgId) (one size : Name) : CommandElabM Unit := do
  withoutModifyingEnv do
    modifyEnv (·.setModulePackage (some pkg))
    elabCommand (← `(def $(mkIdent one) (n : Nat) : Nat := n + 1))
    elabCommand (← `(def $(mkIdent size) : Rat := $(mkIdent one) 1))
    elabCommand (← `(#cad block (vec 0 0 0) (vec (Surd.ofRat $(mkIdent size)) 1 1)))

open Lean Elab Command in
#eval show CommandElabM Unit from do
  cadInPackage "cadview_" `trailOne `trailSize
  cadInPackage "ideil_extra" `extraOne `extraSize
  cadInPackage "ideil-tools" `toolsOne `toolsSize
  cadInPackage "cadviewx" `besideOne `besideSize
