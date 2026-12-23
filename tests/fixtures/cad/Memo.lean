/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# The memo and a slow solid

The first `#cad` computes the sponge in the ball; the second, with no time to wait, shows the same
values at once from the memo. The third asks for a solid that is not in the memo with no time to
wait, and is shown as still being computed; its computation goes on after the command.
-/

open LeanKernel Solid set_option cad.bounds false

/-- The cube of side 3 about the origin. -/
def cube : Solid := block (vec (-3 / 2) (-3 / 2) (-3 / 2)) (vec (3 / 2) (3 / 2) (3 / 2))

/-- The square bars that step `n` of the sponge takes out. -/
def bars (n : Nat) : List Solid :=
  let w : Rat := 3 / (3 ^ n : Nat)
  let starts := (List.range (3 ^ (n - 1))).map fun (i : Nat) => (-3 / 2 + w + 3 * w * i : Rat)
  starts.flatMap fun a => starts.flatMap fun b =>
    let (a, b, c, d) := (Surd.ofRat a, Surd.ofRat b, Surd.ofRat (a + w), Surd.ofRat (b + w))
    [block (vec a b (-2)) (vec c d 2), block (vec a (-2) b) (vec c 2 d),
      block (vec (-2) a b) (vec 2 c d)]

/-- The sponge after `n` steps. -/
def sponge : Nat → Solid
  | 0 => cube
  | n + 1 => cuts (sponge n) (bars (n + 1))

set_option cad.timeout 600000 in
#cad sponge 1 ∩ ball (vec 0 0 0) 2

set_option cad.timeout 0 in
#cad sponge 1 ∩ ball (vec 0 0 0) 2

set_option cad.timeout 0 in
#cad sponge 2

/-!
One `#cad` elaborated four times in this process, each time after another text of a definition or
an opaque constant that it uses, as an edit of the file gives: each time the new value, approximate
for the opaque constant, to which Lean's logic gives no value.
-/

open Lean Elab Command in
/-- Elaborate `#cad block (vec 0 0 0) (vec side 1 1)` after the command `decl`, which defines
`side`, and forget both, as an edit of the file does. -/
def cadAfter (decl : CommandElabM (TSyntax `command)) : CommandElabM Unit := do
  withoutModifyingEnv do
    elabCommand (← decl)
    elabCommand (← `(#cad block (vec 0 0 0) (vec $(mkIdent `side) 1 1)))

open Lean Elab Command in
#eval show CommandElabM Unit from do
  cadAfter `(def $(mkIdent `side) : Surd := 1)
  cadAfter `(def $(mkIdent `side) : Surd := 2)
  cadAfter `(opaque $(mkIdent `side) : Surd := 3)
  cadAfter `(opaque $(mkIdent `side) : Surd := 4)
