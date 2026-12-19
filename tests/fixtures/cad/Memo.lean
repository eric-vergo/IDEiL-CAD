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

open LeanKernel Solid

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
