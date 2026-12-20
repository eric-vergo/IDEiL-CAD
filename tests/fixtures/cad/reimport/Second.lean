/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Helper

/-!
# The second document

Opened in the same engine after the first, with `Helper` rebuilt in between: a new import of
modules with the same names. Nothing that the first import kept is served here. The sponge, with no
time to wait, is shown as still being computed: the memo of the first import is not this one's.
The sizes are not evaluated: their code was compiled while a lemma that rests on `sorry` was in
force, on which the compiler relies as on a proof, and the rebuilt module's theorems are read
again, so the error names that lemma. The terms' volumes are 6 and 10; the code would give 3/2 and
5/2.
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

set_option cad.timeout 0 in
#cad sponge 1

#cad block (vec 0 0 0) (vec (Surd.ofRat bentSize) 1 3)

#cad block (vec 0 0 0) (vec (Surd.ofRat (bentSame 2)) 1 5)
