/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Declarations exported under a symbol

A declaration with the attribute `export` is compiled under the symbol that the attribute names,
and compiled code runs whatever code the process holds under that symbol: under a symbol of Lean's
own library, that library's function, which need not compute the declaration's value. So every
term that reaches such a declaration of the file is approximate, with the reason: a definition, the
compiled code of a constructor index that the file writes with exactly Lean's content, and the one
that Lean generates with the attribute put on it afterwards. A declaration exported under the
symbol of the code of another constant makes that constant approximate too, whoever declared it,
and so does a name that was exported when an earlier `#cad` of the process reached it.
`decide` proves the values in Lean's logic; the values shown are those that the code computes.
-/

open LeanKernel Solid set_option cad.bounds false

/-- One more than its argument, exported under the symbol of a function of Lean's own library. -/
@[export l_Nat_nextPowerOfTwo] def oneMore (n : Nat) : Nat := n + 1

/-- Six in Lean's logic, eight in the code that the process holds under the symbol. -/
def exportedSize : Rat := oneMore 5

example : exportedSize = 6 := by decide

#cad block (vec 0 0 0) (vec (Surd.ofRat exportedSize) 1 1)

#cad block (vec 0 0 0) (vec (Surd.ofRat (oneMore 5)) 1 1)

/-- Seven, exported under a symbol that no code of the process holds. -/
@[export cad_fixture_seven] def sevenExported : Rat := 7

#cad block (vec 0 0 0) (vec (Surd.ofRat sevenExported) 1 1)

set_option genCtorIdx false in
/-- Four values, whose index and compiled code the file writes with exactly the content that Lean
generates. -/
inductive Four where
  | a
  | b
  | c
  | d

/-- The code that Lean generates for an index of `Four`, exported under the symbol of a function
of Lean's own library and never inlined. -/
@[noinline, export l_Nat_nextPowerOfTwo]
unsafe def Four.ctorIdx._impl : Four → Nat := fun x => getObjTagNat x

/-- The index of `Four`, as Lean generates it. -/
@[implemented_by Four.ctorIdx._impl]
def Four.ctorIdx : Four → Nat :=
  fun x => Four.casesOn (motive := fun _ => Nat) x (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 3)

/-- The last value, or the first for zero. -/
def pickFour (n : Nat) : Four := if n = 0 then .a else .d

/-- Four in Lean's logic, five in the code that the process holds under the symbol. -/
def fourSize : Rat := (pickFour 1).ctorIdx + 1

example : (pickFour 1).ctorIdx = 3 := by decide

#cad block (vec 0 0 0) (vec (Surd.ofRat fourSize) 1 1)

/-- Three values, whose generated index has its compiled code exported afterwards. -/
inductive Trio where
  | a
  | b
  | c

attribute [export cad_fixture_trio_index] Trio.ctorIdx._impl

/-- Three in Lean's logic. -/
def trioSize : Rat := Trio.c.ctorIdx + 1

example : Trio.c.ctorIdx = 2 := by decide

#cad block (vec 0 0 0) (vec (Surd.ofRat trioSize) 1 1)

/-- Nine. -/
def plainNine : Rat := 9

/-- Ninety, exported under the symbol of the code of `plainNine`. -/
@[export l_plainNine] def otherNinety : Rat := 90

#cad block (vec 0 0 0) (vec (Surd.ofRat plainNine) 1 1)

/-!
The same names in one process, as an edit of the file gives: first with the definition exported
under the symbol of a function of Lean's own library, then without the attribute. Lean's
interpreter keeps the code that it found under the symbol for the name until the process ends, so
the second result is the library's too, and approximate.
-/

open Lean Elab Command in
/-- Elaborate, and forget again as an edit of the file does, the definition `oneLess`, exported
under the symbol of a function of Lean's own library when `exported`, the size `lessSize` (four in
Lean's logic) and a `#cad` of a block of that height. -/
def cadExported (exported : Bool) : CommandElabM Unit := do
  withoutModifyingEnv do
    if exported then
      elabCommand (← `(@[export $(mkIdent `l_Nat_nextPowerOfTwo)]
        def $(mkIdent `oneLess) (n : Nat) : Nat := n - 1))
    else
      elabCommand (← `(def $(mkIdent `oneLess) (n : Nat) : Nat := n - 1))
    elabCommand (← `(def $(mkIdent `lessSize) : Rat := $(mkIdent `oneLess) 5))
    elabCommand (← `(#cad block (vec 0 0 0) (vec (Surd.ofRat $(mkIdent `lessSize)) 1 1)))

open Lean Elab Command in
#eval show CommandElabM Unit from do
  cadExported true
  cadExported false
