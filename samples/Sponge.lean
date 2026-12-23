/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# The Menger sponge in a ball

The example of leancad's README: a cube of side 3 is split into 27 cubes, and the centre cube and
the six that share a face with it are taken out; the same is done again to each cube that is left.
One more Boolean operation keeps the part inside a ball of radius 2. leancad measures each step in
closed form, and `#cad` labels the values "exact, not proved". The second step inside the ball
takes leancad some seconds, so its command waits up to a minute and not the usual 30 seconds.
-/

open LeanKernel Solid

/-- The cube of side 3 about the origin. -/
def cube : Solid := block (vec (-3 / 2) (-3 / 2) (-3 / 2)) (vec (3 / 2) (3 / 2) (3 / 2))

/-- The square bars that step `n` takes out: straight through the cube along each axis, one in the
middle of each of `3ⁿ⁻¹` by `3ⁿ⁻¹` squares. -/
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

/-- The part of the sponge after `n` steps that lies inside the ball of radius 2. -/
def spongeInBall (n : Nat) : Solid := sponge n ∩ ball (vec 0 0 0) 2

#cad sponge 1

#cad spongeInBall 1

set_option cad.timeout 60000 in
#cad spongeInBall 2
