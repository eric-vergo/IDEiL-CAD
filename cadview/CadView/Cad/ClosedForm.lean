/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanKernel.Val

/-!
# Closed forms as text

`#cad` shows an exact value of leancad (`LeanKernel.Val`) as a closed form, such as `4 - 1/16·π`.
This module is the one place that writes it. It turns the value into a tree that has the grammar of
the text, and writes the text from that tree alone.

A sum is a row of products, each with its sign, and a product is a row of factors. A sum inside a
product is always inside the brackets of one factor, because a tree has no other place for it. So
the usual rules for reading a formula give the tree back from its text.

* A coefficient without brackets is a rational number, the square root of a natural number, or the
  product of the two. Its minus sign is written as the sign of its term.
* Every other coefficient is in brackets, with its signs inside them, and its term is added.
* No sum that has a term starts with `0`, and no product that has a factor starts with `1`.

`CadView.Cad.ClosedForm.Reading.sum_ofVal` proves that the tree of a value stands for that value.

## Main definitions

* `CadView.Cad.ClosedForm.Sum`, `CadView.Cad.ClosedForm.Product`,
  `CadView.Cad.ClosedForm.Factor`: the trees.
* `CadView.Cad.ClosedForm.ofVal`: the tree of a value.
* `CadView.Cad.closedForm`: the text of a value.
* `CadView.Cad.ClosedForm.Reading`: what the signs of a closed form stand for.

## Main statements

* `CadView.Cad.ClosedForm.Reading.sum_ofVal`: in every reading, the tree of a value and the value
  stand for the same number.

## Tags

CAD, closed form, exact arithmetic, nested radical, pretty printing
-/

universe u

namespace CadView.Cad

open LeanKernel

namespace ClosedForm

/-! ### The trees and their text -/

mutual

/-- A sum as it is written: a row of products, each with its sign. -/
inductive Sum where
  /-- The sum of nothing. -/
  | zero
  /-- The sum `s`, then the product `p`, subtracted when `minus` is true and else added. -/
  | term (s : Sum) (minus : Bool) (p : Product)

/-- A product as it is written: a row of factors. -/
inductive Product where
  /-- The product of nothing. -/
  | one
  /-- The product `p`, then the factor `f`. -/
  | times (p : Product) (f : Factor)

/-- A factor as it is written. -/
inductive Factor where
  /-- The rational number `q`, which is not negative. -/
  | number (q : Rat)
  /-- The square root of the natural number `n`. -/
  | root (n : Nat)
  /-- The square root of a sum. -/
  | rootOf (x : Sum)
  /-- A sum in brackets. -/
  | bracket (x : Sum)
  /-- The power `n` of `π`. -/
  | pi (n : Nat)
  /-- The arc cosine of a sum. -/
  | acos (x : Sum)
  /-- The inverse hyperbolic cosine of a sum. -/
  | acosh (x : Sum)
  /-- The integral of `w √(p cos²θ + q cos θ + r)` over the angles `θ` between 0 and `π` whose
  cosine lies between `lo` and `hi` (`LeanKernel.Swing`). -/
  | integral (w : Scale) (p q r lo hi : Sum)

/-- What multiplies the root in an integral, as it is written (`LeanKernel.Weight`). -/
inductive Scale where
  /-- The number 1. -/
  | one
  /-- `cos θ`. -/
  | cos
  /-- `cos²θ`. -/
  | square
  /-- `1 / (cos θ + k)`. -/
  | over (k : Sum)

end

mutual

/-- The text of a sum. The first product has no sign in front when it is added. -/
def Sum.text : Sum → String
  | .zero => "0"
  | .term .zero minus p => (if minus then "-" else "") ++ p.text
  | .term s minus p => s.text ++ (if minus then " - " else " + ") ++ p.text

/-- The text of a product. -/
def Product.text : Product → String
  | .one => "1"
  | .times .one f => f.text
  | .times p f => p.text ++ "·" ++ f.text

/-- The text of a factor. Each sum in it is in brackets, or ends where a bracket ends. -/
def Factor.text : Factor → String
  | .number q => if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"
  | .root n => s!"√{n}"
  | .rootOf x => s!"√({x.text})"
  | .bracket x => s!"({x.text})"
  | .pi n => if n = 1 then "π" else s!"π^{n}"
  | .acos x => s!"acos({x.text})"
  | .acosh x => s!"acosh({x.text})"
  | .integral w p q r lo hi =>
    s!"∫[cos θ: {lo.text}..{hi.text}] {w.text}√(({p.text})cos²θ + ({q.text})cos θ + {r.text})dθ"

/-- The text of what multiplies the root in an integral, with the dot after it. -/
def Scale.text : Scale → String
  | .one => ""
  | .cos => "cos θ·"
  | .square => "cos²θ·"
  | .over k => s!"1/(cos θ + {k.text})·"

end

/-! ### The tree of a value -/

/-- The product of the rational number `q` and `√n`. A factor of 1 is left out. -/
def Product.ofRoot (n : Nat) (q : Rat) : Product :=
  let p : Product := if q = 1 then .one else .times .one (.number q)
  if n = 1 then p else p.times (.root n)

/-- The sum `s` with the product `p q`, where a minus sign of `q` is the sign of the term. -/
def Sum.signed (s : Sum) (q : Rat) (p : Rat → Product) : Sum :=
  if q < 0 then s.term true (p (-q)) else s.term false (p q)

/-- The sum `s` with the terms of the exact number `x`. Of `a + b√r`, both `b` and `r` are in
brackets. -/
def Sum.addSurd (s : Sum) (x : Surd) : Sum :=
  match x with
  | .flat x => x.terms.foldl (fun s t => s.signed t.2 (.ofRoot t.1)) s
  | .ext a b r =>
    let b : Factor := .bracket (Sum.zero.addSurd b)
    (s.addSurd a).term false ((Product.one.times b).times (.rootOf (Sum.zero.addSurd r)))

/-- The exact number `x` as a sum. -/
def Sum.ofSurd (x : Surd) : Sum := Sum.zero.addSurd x

/-- The factor that the element `x` of `LeanKernel.Mono.arcs` stands for. -/
def Factor.ofArc (x : Surd) : Factor :=
  if Val.wide x then .acosh (.ofSurd x) else .acos (.ofSurd x)

/-- What multiplies the root in an integral of leancad. -/
def Scale.ofWeight : Weight → Scale
  | .one => .one
  | .cos => .cos
  | .square => .square
  | .over k => .over (.ofSurd k)

/-- An integral of leancad as a factor. -/
def Factor.ofSwing (x : Swing) : Factor :=
  .integral (.ofWeight x.weight) (.ofSurd x.p) (.ofSurd x.q) (.ofSurd x.r) (.ofSurd x.lo)
    (.ofSurd x.hi)

/-- The product `p` times the power of `π`, the arcs and the integrals of `m`. -/
def Product.timesMono (p : Product) (m : Mono) : Product :=
  let p := if m.pow = 0 then p else p.times (.pi m.pow)
  let p := m.arcs.foldl (fun p x => p.times (.ofArc x)) p
  m.swings.foldl (fun p x => p.times (.ofSwing x)) p

/-- The sum `s` with one term of a value: a coefficient and what it multiplies. The terms of a plain
number are terms of the sum. -/
def Sum.addTerm (s : Sum) : Mono × Surd → Sum
  | (⟨0, [], []⟩, c) => s.addSurd c
  | (m, .flat ⟨[(n, q)]⟩) => s.signed q fun q => (Product.ofRoot n q).timesMono m
  | (m, c) => s.term false ((Product.one.times (.bracket (.ofSurd c))).timesMono m)

/-- The tree of the value `v`. -/
def ofVal (v : Val) : Sum := v.terms.foldl Sum.addTerm .zero

/-! ### What a tree stands for -/

/-- A reading of closed forms in the commutative ring `R`: what each sign stands for, with the laws
that the trees rely on. The real numbers have one, with their square root, `π`, arc cosine, inverse
hyperbolic cosine and integral. -/
structure Reading (R : Type u) [Lean.Grind.CommRing R] where
  /-- The number that a rational number stands for. -/
  rat : Rat → R
  /-- The square root. -/
  sqrt : R → R
  /-- The number `π`. -/
  pi : R
  /-- The arc cosine. -/
  arccos : R → R
  /-- The inverse hyperbolic cosine. -/
  arcosh : R → R
  /-- The reciprocal. -/
  inv : R → R
  /-- `integral f lo hi` is the integral of `f (cos θ)` over the angles `θ` between 0 and `π` whose
  cosine lies between `lo` and `hi`. -/
  integral : (R → R) → R → R → R
  /-- The rational number 1 stands for 1. -/
  rat_one : rat 1 = 1
  /-- The opposite of a rational number stands for the opposite of what the number stands for. -/
  rat_neg (q : Rat) : rat (-q) = -rat q
  /-- The square root of 1 is 1. -/
  sqrt_one : sqrt 1 = 1

namespace Reading

variable {R : Type u} [Lean.Grind.CommRing R]

mutual

/-- The number that a sum stands for. -/
def sum (I : Reading R) : Sum → R
  | .zero => 0
  | .term s minus p => if minus then I.sum s - I.product p else I.sum s + I.product p

/-- The number that a product stands for. -/
def product (I : Reading R) : Product → R
  | .one => 1
  | .times p f => I.product p * I.factor f

/-- The number that a factor stands for. -/
def factor (I : Reading R) : Factor → R
  | .number q => I.rat q
  | .root n => I.sqrt (I.rat n)
  | .rootOf x => I.sqrt (I.sum x)
  | .bracket x => I.sum x
  | .pi n => I.pi ^ n
  | .acos x => I.arccos (I.sum x)
  | .acosh x => I.arcosh (I.sum x)
  | .integral w p q r lo hi =>
    I.integral (fun s => I.scale w s * I.sqrt (I.sum p * s ^ 2 + I.sum q * s + I.sum r)) (I.sum lo)
      (I.sum hi)

/-- The number that multiplies the root in an integral, where the cosine is `s`. -/
def scale (I : Reading R) : Scale → R → R
  | .one, _ => 1
  | .cos, s => s
  | .square, s => s ^ 2
  | .over k, s => I.inv (s + I.sum k)

end

/-! ### What a value of leancad stands for -/

/-- The number that an exact number of leancad stands for. A sum of roots (`LeanKernel.Flat`)
stands for the sum of `q √n` over its pairs `(n, q)`. -/
def surd (I : Reading R) : Surd → R
  | .flat x => (x.terms.map fun t => I.rat t.2 * I.sqrt (I.rat t.1)).sum
  | .ext a b r => I.surd a + I.surd b * I.sqrt (I.surd r)

/-- The number that the element `x` of `LeanKernel.Mono.arcs` stands for: its arc cosine, or its
inverse hyperbolic cosine where leancad takes that function (`LeanKernel.Val.wide`). -/
def arc (I : Reading R) (x : Surd) : R :=
  if Val.wide x then I.arcosh (I.surd x) else I.arccos (I.surd x)

/-- The number that multiplies the root in an integral of leancad, where the cosine is `s`. -/
def weight (I : Reading R) : Weight → R → R
  | .one, _ => 1
  | .cos, s => s
  | .square, s => s ^ 2
  | .over k, s => I.inv (s + I.surd k)

/-- The number that an integral of leancad stands for. -/
def swing (I : Reading R) (x : Swing) : R :=
  I.integral (fun s => I.weight x.weight s * I.sqrt (I.surd x.p * s ^ 2 + I.surd x.q * s +
    I.surd x.r)) (I.surd x.lo) (I.surd x.hi)

/-- The number that a power of `π` times arcs and integrals stands for. -/
def mono (I : Reading R) (m : Mono) : R :=
  I.pi ^ m.pow * (m.arcs.map I.arc).prod * (m.swings.map I.swing).prod

/-- The number that a value of leancad stands for: each coefficient times what it multiplies, and
the sum of these. -/
def val (I : Reading R) (v : Val) : R := (v.terms.map fun t => I.surd t.2 * I.mono t.1).sum

/-! ### The tree of a value stands for the value -/

variable (I : Reading R)

private theorem product_ofRoot (n : Nat) (q : Rat) :
    I.product (.ofRoot n q) = I.rat q * I.sqrt (I.rat n) := by
  have h : I.rat (1 : Nat) = 1 := I.rat_one
  unfold Product.ofRoot
  split <;> split <;> simp_all [product, factor, I.rat_one, I.sqrt_one] <;> grind

private theorem sum_signed (s : Sum) (q : Rat) {p : Rat → Product} {x : R}
    (h : ∀ q, I.product (p q) = I.rat q * x) :
    I.sum (s.signed q p) = I.sum s + I.rat q * x := by
  unfold Sum.signed
  split
  · simp only [sum, h, I.rat_neg]
    grind
  · simp [sum, h]

private theorem sum_foldl_signed (l : List (Nat × Rat)) (s : Sum) :
    I.sum (l.foldl (fun s t => s.signed t.2 (.ofRoot t.1)) s) =
      I.sum s + (l.map fun t => I.rat t.2 * I.sqrt (I.rat t.1)).sum := by
  induction l generalizing s with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil]; grind
  | cons t l ih =>
    rw [List.foldl_cons, ih, I.sum_signed _ _ (I.product_ofRoot t.1), List.map_cons, List.sum_cons]
    grind

private theorem sum_addSurd (x : Surd) (s : Sum) : I.sum (s.addSurd x) = I.sum s + I.surd x := by
  induction x generalizing s with
  | flat x => rw [Sum.addSurd, I.sum_foldl_signed, surd]
  | ext a b r iha ihb ihr =>
    simp only [Sum.addSurd, sum, product, factor, iha, ihb, ihr, surd]
    grind

private theorem sum_ofSurd (x : Surd) : I.sum (.ofSurd x) = I.surd x := by
  rw [Sum.ofSurd, I.sum_addSurd, sum]
  grind

private theorem factor_ofArc (x : Surd) : I.factor (.ofArc x) = I.arc x := by
  unfold Factor.ofArc arc
  split <;> simp only [factor, I.sum_ofSurd]

private theorem factor_ofSwing (x : Swing) : I.factor (.ofSwing x) = I.swing x := by
  have h : I.scale (.ofWeight x.weight) = I.weight x.weight := by
    funext s
    cases x.weight <;> simp only [Scale.ofWeight, scale, weight, I.sum_ofSurd]
  simp only [Factor.ofSwing, factor, swing, I.sum_ofSurd, h]

private theorem product_foldl_times {α : Type} {f : α → Factor} {g : α → R}
    (h : ∀ x, I.factor (f x) = g x) (l : List α) (p : Product) :
    I.product (l.foldl (fun p x => p.times (f x)) p) = I.product p * (l.map g).prod := by
  induction l generalizing p with
  | nil => simp only [List.foldl_nil, List.map_nil, List.prod_nil]; grind
  | cons x l ih =>
    rw [List.foldl_cons, ih, product, h, List.map_cons, List.prod_cons]
    grind

private theorem product_timesMono (p : Product) (m : Mono) :
    I.product (p.timesMono m) = I.product p * I.mono m := by
  simp only [Product.timesMono, I.product_foldl_times I.factor_ofSwing,
    I.product_foldl_times I.factor_ofArc, mono]
  split
  · next h => rw [h]; grind
  · simp only [product, factor]; grind

private theorem sum_addTerm (s : Sum) (t : Mono × Surd) :
    I.sum (s.addTerm t) = I.sum s + I.surd t.2 * I.mono t.1 := by
  unfold Sum.addTerm
  split
  · simp only [I.sum_addSurd, mono, List.map_nil, List.prod_nil]
    grind
  · next m n q _ =>
    rw [I.sum_signed (x := I.sqrt (I.rat n) * I.mono m)]
    · simp only [surd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      grind
    · intro q
      rw [I.product_timesMono, I.product_ofRoot]
      grind
  · simp only [sum, I.product_timesMono, product, factor, I.sum_ofSurd]
    grind

private theorem sum_foldl_addTerm (l : List (Mono × Surd)) (s : Sum) :
    I.sum (l.foldl Sum.addTerm s) = I.sum s + (l.map fun t => I.surd t.2 * I.mono t.1).sum := by
  induction l generalizing s with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil]; grind
  | cons t l ih =>
    rw [List.foldl_cons, ih, I.sum_addTerm, List.map_cons, List.sum_cons]
    grind

/-- In every reading, the tree from which the closed form of a value is written stands for that
value. -/
theorem sum_ofVal (v : Val) : I.sum (ofVal v) = I.val v := by
  rw [ofVal, I.sum_foldl_addTerm, sum, val]
  grind

end Reading

end ClosedForm

/-- The closed form of the value `v`: the text of its tree (`ClosedForm.ofVal`). -/
def closedForm (v : Val) : String := (ClosedForm.ofVal v).text

end CadView.Cad
