/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import LeanKernel

/-! # Sample parts shared by the CPU and GPU drawing checks -/

namespace LeanTests.Support.CadParts

open LeanKernel Solid

/-- The plate of `samples/PlateWithHoles.lean`. -/
def plate : Solid :=
  cuts (block (vec 0 0 0) (vec 4 2 (1 / 2)))
    [cylinder (vec 1 1 (-1)) (vec 1 1 1) (1 / 4), cylinder (vec 3 1 (-1)) (vec 3 1 1) (1 / 4)]

/-- The cube of side 3 about the origin, of `samples/Sponge.lean`. -/
def cube : Solid := block (vec (-3 / 2) (-3 / 2) (-3 / 2)) (vec (3 / 2) (3 / 2) (3 / 2))

/-- The square bars that step `n` of the sponge takes out, as `samples/Sponge.lean` has them. -/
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

/-- The part of the sponge after `n` steps inside the ball of radius 2. -/
def spongeInBall (n : Nat) : Solid := sponge n ∩ ball (vec 0 0 0) 2

end LeanTests.Support.CadParts
