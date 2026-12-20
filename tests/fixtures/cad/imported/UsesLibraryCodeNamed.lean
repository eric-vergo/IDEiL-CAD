/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import LibraryCodeNamed

/-!
# A term that relies on a theorem of a project under a name of the compiled code of Lean's library

The theorem is declared by a module of the project, not by Lean's library, so Lean's kernel checks it
again and does not accept it. Compiled code would truncate 300 to a byte under the false bound and
show a volume of 44, while the value of the term is 300.
-/

open LeanKernel Solid

#cad block (vec 0 0 0)
  (vec (Surd.ofRat ((UInt8.ofNatLT 300 Std.DTreeMap.Raw.maxEntry?._boxed).toNat : Rat)) 1 1)

example : (UInt8.ofNatLT 300 Std.DTreeMap.Raw.maxEntry?._boxed).toNat = 300 := rfl
