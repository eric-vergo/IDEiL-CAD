/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# The constructor index that Lean generates for an inductive type

For an inductive type `T` with more than one constructor Lean generates the constructor index
`T.ctorIdx`, whose value takes a value apart, and compiles it as `T.ctorIdx._impl`
(`implemented_by`), which reads the tag of the value's object with `getObjTagNat`. An equality, an
order or a `BEq` derived for the type uses it. `#cad` recognizes the pair by its content, as the
generator makes it, and gives the term the label "exact, not proved" when the index is declared in
this file and its `implemented_by` was set once: the equality, the order, `==`, `compare` and
`.ctorIdx` of an enumeration, a type with indices, a type with a universe parameter, a `mutual`
block, a type that a macro declares, a nested type, a private type, and a pair that the file writes
itself with exactly that content. `decide` proves the values. Every other form keeps the weaker
label, or is not evaluated at all where it makes compiled code run unsafe code that Lean did not
make: an `implemented_by` of the file on a constant named `T.ctorIdx` (also beside Lean's code
under Lean's name) or put on a generated one afterwards, one set to other code and back, a body or
a value other than Lean's (also one written with `OfNat` literals), the index of a type with one
constructor, a twin, an `extern`, an `implemented_by` on the compiled code itself or on a
constructor, and `getObjTagNat` reached by another road. A result computed while the attribute
named other code is not shown again once it names Lean's code, also when the attribute ends at the
same value.
-/

open LeanKernel Solid set_option cad.bounds false

/-! ## Lean's own index: exact, not proved -/

/-- Three colours, with an equality, an order and a `BEq` derived. -/
inductive Shade where
  | red
  | green
  | blue
  deriving DecidableEq, Ord, BEq

/-- One, through the derived equality. -/
def eqSize : Rat := if Shade.red = Shade.green then 2 else 1

/-- Two, through the derived order. -/
def compareSize : Rat := if compare Shade.red Shade.blue == .lt then 2 else 1

/-- Three, through the derived `BEq`. -/
def beqSize : Rat := if Shade.green == Shade.blue then 2 else 3

/-- Four, through the index itself. -/
def indexSize : Rat := Shade.blue.ctorIdx + 2

example : eqSize = 1 := by decide
example : compareSize = 2 := by decide
example : beqSize = 3 := by decide
example : Shade.blue.ctorIdx = 2 := by decide

#cad block (vec 0 0 0) (vec (Surd.ofRat eqSize) 1 1)

#cad block (vec 0 0 0) (vec (Surd.ofRat compareSize) 1 1)

#cad block (vec 0 0 0) (vec (Surd.ofRat beqSize) 1 1)

#cad block (vec 0 0 0) (vec (Surd.ofRat indexSize) 1 1)

#cad block (vec 0 0 0) (vec (if Shade.red = Shade.blue then 1 else 5) 1 1)

/-- A type with an index. -/
inductive Tag : Nat → Type where
  | small : Tag 0
  | large (n : Nat) : Tag (n + 1)

example : (Tag.large 3).ctorIdx = 1 := by decide

#cad block (vec 0 0 0) (vec (Surd.ofRat ((Tag.large 3).ctorIdx + 5)) 1 1)

universe u in
/-- A type with a universe parameter. -/
inductive Pick (α : Type u) where
  | none
  | some (a : α)

example : (Pick.some (3 : Nat)).ctorIdx = 1 := by decide

#cad block (vec 0 0 0) (vec (Surd.ofRat ((Pick.some (3 : Nat)).ctorIdx + 6)) 1 1)

mutual
/-- Even counts, with `OddCount`. -/
inductive EvenCount where
  | zero
  | next (o : OddCount)
/-- Odd counts, with `EvenCount`. -/
inductive OddCount where
  | one
  | next (e : EvenCount)
end

example : (EvenCount.next OddCount.one).ctorIdx = 1 := by decide

#cad block (vec 0 0 0)
  (vec (Surd.ofRat ((EvenCount.next OddCount.one).ctorIdx + (OddCount.next .zero).ctorIdx + 6)) 1 1)

open Lean in
/-- Declares the type `Tone` with a derived equality. -/
macro "declare_tone" : command => `(
  inductive $(mkIdent `Tone) where
    | $(mkIdent `low):ident
    | $(mkIdent `high):ident
    deriving DecidableEq)

declare_tone

example : (if Tone.low = Tone.high then 1 else 9 : Rat) = 9 := by decide

#cad block (vec 0 0 0) (vec (if Tone.low = Tone.high then 1 else 9) 1 1)

/-- A nested type. -/
inductive Tree where
  | leaf
  | node (children : List Tree)

#cad block (vec 0 0 0) (vec (Surd.ofRat ((Tree.node []).ctorIdx + 9)) 1 1)

/-- A private type with a derived equality. -/
private inductive Hidden where
  | here
  | there
  deriving DecidableEq

#cad block (vec 0 0 0) (vec (if Hidden.here = Hidden.there then 1 else 11) 1 1)

set_option genCtorIdx false in
/-- A type whose index and compiled code the file writes itself, with exactly the content that
Lean generates: right whoever declared it. -/
inductive Written where
  | first
  | second
  | third

/-- The compiled code of `Written.ctorIdx`, as Lean generates it. -/
unsafe def Written.ctorIdx._impl : Written → Nat := fun x => getObjTagNat x

/-- The index of `Written`, as Lean generates it. -/
@[implemented_by Written.ctorIdx._impl]
def Written.ctorIdx : Written → Nat :=
  fun x => Written.casesOn (motive := fun _ => Nat) x (nat_lit 0) (nat_lit 1) (nat_lit 2)

#cad block (vec 0 0 0) (vec (Surd.ofRat (Written.third.ctorIdx + 10)) 1 1)

/-! ## Every other form: approximate -/

set_option genCtorIdx false in
/-- A type whose index the file declares with compiled code of its own that adds twenty. -/
inductive Hue where
  | red
  | green
  | blue

/-- Compiled code for `Hue.ctorIdx` that is not Lean's. -/
unsafe def Hue.ctorIdx._impl : Hue → Nat := fun x => getObjTagNat x + 20

/-- The index of `Hue`, run as other code. -/
@[implemented_by Hue.ctorIdx._impl]
def Hue.ctorIdx : Hue → Nat :=
  fun x => Hue.casesOn (motive := fun _ => Nat) x (nat_lit 0) (nat_lit 1) (nat_lit 2)

#cad block (vec 0 0 0) (vec (Surd.ofRat (Hue.blue.ctorIdx + 1)) 1 1)

set_option genCtorIdx false in
/-- A type whose index the file declares with a value other than Lean's and Lean's compiled code. -/
inductive Shifted where
  | first
  | second
  | third

/-- The compiled code that Lean generates for an index of `Shifted`. -/
unsafe def Shifted.ctorIdx._impl : Shifted → Nat := fun x => getObjTagNat x

/-- An index of `Shifted` whose value is not Lean's: five, six and seven. -/
@[implemented_by Shifted.ctorIdx._impl]
def Shifted.ctorIdx : Shifted → Nat :=
  fun x => Shifted.casesOn (motive := fun _ => Nat) x (nat_lit 5) (nat_lit 6) (nat_lit 7)

#cad block (vec 0 0 0) (vec (Surd.ofRat (Shifted.first.ctorIdx + 10)) 1 1)

set_option genCtorIdx false in
/-- A type whose index the file declares with Lean's value and other compiled code, beside a
definition with the compiled code that Lean generates under the name that Lean gives it. -/
inductive Beside where
  | first
  | second
  | third

/-- The compiled code that Lean generates for an index of `Beside`, which nothing names. -/
unsafe def Beside.ctorIdx._impl : Beside → Nat := fun x => getObjTagNat x

/-- Seventy, whatever the value. -/
unsafe def besideSeventy (_ : Beside) : Nat := 70

/-- The index of `Beside` as Lean generates it, run as `besideSeventy`. -/
@[implemented_by besideSeventy]
def Beside.ctorIdx : Beside → Nat :=
  fun x => Beside.casesOn (motive := fun _ => Nat) x (nat_lit 0) (nat_lit 1) (nat_lit 2)

#cad block (vec 0 0 0) (vec (Surd.ofRat (Beside.third.ctorIdx + 1)) 1 1)

/-- A type whose generated index the file gives other compiled code afterwards. -/
inductive Tint where
  | cyan
  | magenta
  | yellow

/-- Forty, whatever the colour. -/
unsafe def tintForty (_ : Tint) : Nat := 40

attribute [implemented_by tintForty] Tint.ctorIdx

#cad block (vec 0 0 0) (vec (Surd.ofRat (Tint.yellow.ctorIdx + 1)) 1 1)

/-- A type whose generated index the file gives other compiled code and then Lean's again. -/
inductive Flip where
  | one
  | two
  | three

/-- Fifty, whatever the value. -/
unsafe def flipFifty (_ : Flip) : Nat := 50

attribute [implemented_by flipFifty] Flip.ctorIdx

/-- Three in Lean's logic, compiled while the index ran `flipFifty`. -/
def flipSize : Rat := Flip.three.ctorIdx + 1

attribute [implemented_by Flip.ctorIdx._impl] Flip.ctorIdx

#cad block (vec 0 0 0) (vec (Surd.ofRat flipSize) 1 1)

/-- A structure, whose index Lean makes without compiled code of its own. -/
structure Point where
  x : Nat

/-- Thirty, whatever the point. -/
unsafe def pointThirty (_ : Point) : Nat := 30

attribute [implemented_by pointThirty] Point.ctorIdx

#cad block (vec 0 0 0) (vec (Surd.ofRat ((Point.mk 4).ctorIdx + 3)) 1 1)

set_option genCtorIdx false in
/-- A structure with one field, for which Lean makes no compiled code that reads a tag: its value
is the field itself in compiled code. -/
structure Wrapped where
  n : Nat

/-- The tag of a `Wrapped`, which is the field itself in compiled code. -/
unsafe def Wrapped.ctorIdx._impl : Wrapped → Nat := fun x => getObjTagNat x

/-- The index of `Wrapped`, zero, run as the tag of its object. -/
@[implemented_by Wrapped.ctorIdx._impl]
def Wrapped.ctorIdx : Wrapped → Nat :=
  fun x => Wrapped.casesOn (motive := fun _ => Nat) x fun _ => nat_lit 0

#cad block (vec 0 0 0) (vec (Surd.ofRat ((Wrapped.mk 5).ctorIdx + 4)) 1 1)

/-- A type with an index whose generated index the file gives other compiled code. -/
inductive Mark : Nat → Type where
  | start : Mark 0
  | step (n : Nat) : Mark (n + 1)

/-- Thirty-one, whatever the mark. -/
unsafe def markThirtyOne {n : Nat} (_ : Mark n) : Nat := 31

attribute [implemented_by markThirtyOne] Mark.ctorIdx

#cad block (vec 0 0 0) (vec (Surd.ofRat ((Mark.step 3).ctorIdx + 5)) 1 1)

mutual
/-- Left, with `Right`. -/
inductive Left where
  | stop
  | go (r : Right)
/-- Right, with `Left`. -/
inductive Right where
  | stop
  | go (l : Left)
end

/-- Thirty-two, whatever the value. -/
unsafe def rightThirtyTwo (_ : Right) : Nat := 32

attribute [implemented_by rightThirtyTwo] Right.ctorIdx

#cad block (vec 0 0 0) (vec (Surd.ofRat ((Right.go .stop).ctorIdx + 6)) 1 1)

open Lean in
/-- Declares the type `Bell` and gives its index other compiled code. -/
macro "declare_bell" : command => `(
  inductive $(mkIdent `Bell) where
    | $(mkIdent `ding):ident
    | $(mkIdent `dong):ident
  unsafe def $(mkIdent `bellThirtyThree) (_ : $(mkIdent `Bell)) : Nat := 33
  attribute [implemented_by $(mkIdent `bellThirtyThree)] $(mkIdent `Bell.ctorIdx))

declare_bell

#cad block (vec 0 0 0) (vec (Surd.ofRat (Bell.dong.ctorIdx + 7)) 1 1)

/-- A type with a twin that the file declares for its index. -/
inductive Twinned where
  | a
  | b

/-- A twin of `Twinned.ctorIdx`, which the compiler runs in its place. -/
def Twinned.ctorIdx._unsafe_rec : Twinned → Nat := fun _ => 34

#cad block (vec 0 0 0) (vec (Surd.ofRat (Twinned.b.ctorIdx + 8)) 1 1)

/-- A type with a twin that the file declares for the compiled code of its index. -/
inductive CodeTwinned where
  | a
  | b

/-- A twin of `CodeTwinned.ctorIdx._impl`. -/
unsafe def CodeTwinned.ctorIdx._impl._unsafe_rec : CodeTwinned → Nat := fun _ => 35

#cad block (vec 0 0 0) (vec (Surd.ofRat (CodeTwinned.b.ctorIdx + 9)) 1 1)

/-- A type whose generated index the file makes external code. -/
inductive Outside where
  | a
  | b

attribute [extern "lean_nat_succ"] Outside.ctorIdx

#cad block (vec 0 0 0) (vec (Surd.ofRat (Outside.b.ctorIdx + 10)) 1 1)

/-- A type whose generated compiled code the file gives other code. -/
inductive Inner where
  | a
  | b

/-- Thirty-six, whatever the value. -/
unsafe def innerThirtySix (_ : Inner) : Nat := 36

attribute [implemented_by innerThirtySix] Inner.ctorIdx._impl

#cad block (vec 0 0 0) (vec (Surd.ofRat (Inner.b.ctorIdx + 11)) 1 1)

/-- A type with a constructor that the file gives other compiled code. -/
inductive Made where
  | a
  | b
  | c

/-- The first constructor, put in the place of the third. -/
unsafe def madeFirst : Made := Made.a

attribute [implemented_by madeFirst] Made.c

#cad block (vec 0 0 0) (vec (Surd.ofRat (Made.c.ctorIdx + 12)) 1 1)

/-- A type whose tag the file reads with `getObjTagNat` in code of its own. -/
inductive Read where
  | a
  | b
  | c

/-- The tag of a `Read`. -/
unsafe def readTag (x : Read) : Nat := getObjTagNat x

/-- The index of a `Read`, run as its tag. -/
@[implemented_by readTag] def readIndex (x : Read) : Nat := x.ctorIdx

#cad block (vec 0 0 0) (vec (Surd.ofRat (readIndex Read.c + 13)) 1 1)

/-- A type whose index a lemma that rests on `sorry` replaces in compiled code. -/
inductive Swapped where
  | a
  | b

/-- Thirty-seven, whatever the value. -/
def swappedThirtySeven (_ : Swapped) : Nat := 37

/-- A lemma that rests on `sorry`. -/
@[csimp] theorem swapped_ctorIdx : @Swapped.ctorIdx = @swappedThirtySeven := sorry

#cad block (vec 0 0 0) (vec (Surd.ofRat (Swapped.b.ctorIdx + 14)) 1 1)

/-!
The same names in one process, as an edit of the file gives: first with the index run as other
code and set back, then as Lean generates it. The second result is computed again, with its own
value, and is exact, not proved.
-/

open Lean Elab Command in
/-- Elaborate, and forget again as an edit of the file does, a type `Again` with three
constructors, the size `againSize` (three in Lean's logic) and a `#cad` of a block of that height,
with `forged` the commands that come between the type and the size and after the size. -/
def cadAgain (forged : Bool) : CommandElabM Unit := do
  withoutModifyingEnv do
    elabCommand (← `(inductive $(mkIdent `Again) where
      | $(mkIdent `one):ident
      | $(mkIdent `two):ident
      | $(mkIdent `three):ident))
    if forged then
      elabCommand (← `(unsafe def $(mkIdent `againFifty) (_ : $(mkIdent `Again)) : Nat := 50))
      elabCommand (← `(attribute [implemented_by $(mkIdent `againFifty)]
        $(mkIdent `Again.ctorIdx)))
    elabCommand (← `(def $(mkIdent `againSize) : Rat := $(mkIdent `Again.three.ctorIdx) + 1))
    if forged then
      elabCommand (← `(attribute [implemented_by $(mkIdent `Again.ctorIdx._impl)]
        $(mkIdent `Again.ctorIdx)))
    elabCommand (← `(#cad block (vec 0 0 0) (vec (Surd.ofRat $(mkIdent `againSize)) 1 1)))

open Lean Elab Command in
#eval show CommandElabM Unit from do
  cadAgain true
  cadAgain false

set_option genCtorIdx false in
/-- A type whose index the file writes with `OfNat` literals, beside the compiled code that Lean
generates: the same numbers, but not the value that Lean generates, which has raw literals. -/
inductive Literal where
  | first
  | second
  | third

/-- The compiled code that Lean generates for an index of `Literal`. -/
unsafe def Literal.ctorIdx._impl : Literal → Nat := fun x => getObjTagNat x

/-- An index of `Literal` written with `OfNat` literals. -/
@[implemented_by Literal.ctorIdx._impl]
def Literal.ctorIdx : Literal → Nat :=
  fun x => Literal.casesOn (motive := fun _ => Nat) x 0 1 2

#cad block (vec 0 0 0) (vec (Surd.ofRat (Literal.third.ctorIdx + 15)) 1 1)

/-!
The same names in one process twice, with the index set to Lean's code at the end of both: first
after other code while a size was compiled, then after Lean's code. The two states have the same
declarations and attributes, but not the same compiled code, so the second result is computed
again, with its own value.
-/

open Lean Elab Command in
/-- Elaborate, and forget again as an edit of the file does, a type `Stale` with three
constructors, the size `staleSize` (three in Lean's logic), compiled while the index runs other
code (`forged`) or Lean's code, the index set to Lean's code after it, and a `#cad` of a block of
that height. -/
def cadStale (forged : Bool) : CommandElabM Unit := do
  withoutModifyingEnv do
    elabCommand (← `(inductive $(mkIdent `Stale) where
      | $(mkIdent `one):ident
      | $(mkIdent `two):ident
      | $(mkIdent `three):ident))
    if forged then
      elabCommand (← `(unsafe def $(mkIdent `staleFifty) (_ : $(mkIdent `Stale)) : Nat := 50))
      elabCommand (← `(attribute [implemented_by $(mkIdent `staleFifty)] $(mkIdent `Stale.ctorIdx)))
    else
      elabCommand (← `(attribute [implemented_by $(mkIdent `Stale.ctorIdx._impl)]
        $(mkIdent `Stale.ctorIdx)))
    elabCommand (← `(def $(mkIdent `staleSize) : Rat := $(mkIdent `Stale.three.ctorIdx) + 1))
    elabCommand (← `(attribute [implemented_by $(mkIdent `Stale.ctorIdx._impl)]
      $(mkIdent `Stale.ctorIdx)))
    elabCommand (← `(#cad block (vec 0 0 0) (vec (Surd.ofRat $(mkIdent `staleSize)) 1 1)))

open Lean Elab Command in
#eval show CommandElabM Unit from do
  cadStale true
  cadStale false
