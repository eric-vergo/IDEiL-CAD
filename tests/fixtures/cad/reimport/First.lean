/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Helper

/-!
# The first document

Opened first in an engine that imports each document in its own process (the embedded engine):
the sponge is computed and kept in the memo of this import, and the forms of the imported
theorems are collected for this import. The size is exact: `Helper` is the first version. The
test then puts the rebuilt `Helper` in place, with a command added after these.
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
#cad sponge 1

#cad block (vec 0 0 0) (vec (Surd.ofRat bentSize) 1 7)
