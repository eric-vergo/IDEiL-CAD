/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Declarations under the names of the code that the compiler makes

Lean's compiler gives the code that it makes for a definition `d` names made from `d` or from
another function (`d._closed_N`, `d._redArg`, `f._at_.d.spec_N`, …), and compiled code is found
by name. So a declaration of the file under such a name can stand where the compiler looks for the
code that it made, for a definition that the term need not name, even for a term made only of
leancad's constructors: a closed term that the term shares with a definition compiled before is
taken from that definition's code. `#cad` evaluates no term while the environment holds such a
declaration, and says which. Before the first one, and after a command that had one and was
dropped again, a term is exact, not proved, with its own values.
-/

open LeanKernel Solid set_option cad.bounds false

#cad block (vec 0 0 0) (vec 1 2 1)

-- a definition, a declaration under the name of its closed term and a `#cad` of the same term,
-- elaborated and dropped again: no result of it is kept, and the same term afterwards has its own
-- values (the declarations are named without hygiene, as a file names them)
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  elabCommand (← `(def $(mkIdent `droppedBlock) : Solid := block (vec 0 0 0) (vec 1 4 1)))
  elabCommand (← `(def $(mkIdent `droppedBlock._closed_3) : Solid := block (vec 0 0 0) (vec 2 2 2)))
  elabCommand (← `(#cad block (vec 0 0 0) (vec 1 4 1)))
  setEnv env

#cad block (vec 0 0 0) (vec 1 4 1)

/-- A block of height three. -/
def tallBlock : Solid := block (vec 0 0 0) (vec 1 1 3)

/-- A declaration under the name of the closed term of `tallBlock` that is the whole block. -/
def tallBlock._closed_3 : Solid := block (vec 0 0 0) (vec 2 2 2)

-- a term made only of leancad's constructors, and the definition
#cad block (vec 0 0 0) (vec 1 1 3)

#cad tallBlock

/-- A third of its first argument. -/
@[noinline] def third (x _y : Nat) : Rat := (x : Rat) / 3

/-- A declaration under the name of the copy of `third` with fewer parameters. -/
def third._redArg (_x : Nat) : Rat := 7

#cad block (vec 0 0 0) (vec (Surd.ofRat (third 1 2)) 1 1)

/-- The sum of the thirds of `0`, …, `n - 1`. -/
@[noinline] def thirds (n : Nat) : Rat :=
  (List.range n).foldl (fun (acc : Rat) (k : Nat) => acc + (k : Rat) / 3) 0

/-- A declaration under the name of a specialisation of `List.foldl` for `thirds`. -/
def List.foldl._at_.thirds.spec_0 (_acc : Rat) (_l : List Nat) : Rat := 7

#cad block (vec 0 0 0) (vec (Surd.ofRat (thirds 3)) 1 1)

/-- A private declaration under the name of a closed term of `zeroSize`, made before it. -/
private def zeroSize._closed_0 : Rat := 7

/-- Zero. -/
def zeroSize : Rat := 0

#cad block (vec 0 0 0) (vec (Surd.ofRat zeroSize._closed_0) 1 1)
