/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Print.File

/-!
# Body names and shells handed to the printing encoders

A successful export for printing includes every item in order. A separate file keeps the name
of its body in the worker response even for STL. The bytes of a joined STL contain a single
triangle stream, with no names or body delimiters.
-/

namespace IdeilProofs.ExportFiles

open CadView.Cad.Print

/-- The finished file holds the bytes of exactly these shells. A single unnamed solid in a
3MF uses the title. -/
def Encodes (kind : Kind) (title : String) (pairs : Array (Item × Printed)) (f : File) : Prop :=
  match kind with
  | .stl => f.bytes = stl (pairs.map (·.2.shell))
  | .threeMf => ∃ note, threeMf title note (pairs.map fun (i, x) =>
      { name := if i.name.isEmpty then title else i.name, color := i.color, shell := x.shell }) =
        .ok f.bytes

/-- A successful export has one file holding every body, or a corresponding file for each
body. In the latter case the file metadata and bytes correspond at every index. -/
def Files : Prop :=
  ∀ (kind : Kind) (title : String) (items : Array Item) (δ : Float) (joined : Bool)
    (fs : Array File), make kind title items δ joined = .ok fs →
    ∃ pairs : Array (Item × Printed),
      pairs.map Prod.fst = items ∧ pairs.size > 0 ∧
      (∀ p ∈ pairs, p.1.printed = .ok p.2) ∧
      if joined || pairs.size == 1 then
        ∃ f, fs = #[f] ∧ f.body = (if pairs.size == 1 then pairs[0]!.1.name else "") ∧
          Encodes kind title pairs f
      else
        fs.map File.body = items.map Item.name ∧
        ∀ (n : Nat) (p : Item × Printed), pairs[n]? = some p →
          ∃ f, fs[n]? = some f ∧ f.body = p.1.name ∧
            Encodes kind (if p.1.name.isEmpty then title else p.1.name) #[p] f

/-- A successful traversal of a list has corresponding inputs and outputs at every index. -/
private theorem traverse_list {α β : Type} {f : α → Except String β} {xs : List α}
    {ys : List β} (h : xs.mapM f = .ok ys) :
    ys.length = xs.length ∧ ∀ (i : Nat) (a : α), xs[i]? = some a →
      ∃ b, ys[i]? = some b ∧ f a = .ok b := by
  induction xs generalizing ys with
  | nil =>
    change Except.ok [] = _ at h
    cases h
    simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hf : f x with
    | error e => rw [hf] at h; contradiction
    | ok b =>
      rw [hf] at h
      cases ht : xs.mapM f with
      | error e => rw [ht] at h; contradiction
      | ok bs =>
        rw [ht] at h
        change Except.ok (b :: bs) = _ at h
        cases h
        obtain ⟨hs, byIndex⟩ := ih ht
        refine ⟨by simp [hs], ?_⟩
        intro i a ha
        cases i with
        | zero =>
          simp at ha
          subst a
          exact ⟨b, rfl, hf⟩
        | succ i => exact byIndex i a ha

/-- A successful array traversal preserves length and relates inputs and outputs in order. -/
private theorem traverse {α β : Type} {f : α → Except String β} {xs : Array α}
    {ys : Array β} (h : xs.mapM f = .ok ys) :
    ys.size = xs.size ∧ ∀ (i : Nat) (a : α), xs[i]? = some a →
      ∃ b, ys[i]? = some b ∧ f a = .ok b := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases ht : xs.toList.mapM f with
  | error e => rw [ht] at h; contradiction
  | ok bs =>
    rw [ht] at h
    change Except.ok bs.toArray = _ at h
    cases h
    simpa using traverse_list ht

/-- A successful file encoder carries its body label and the bytes of its input shells. -/
private theorem file_ok {k : Kind} {title name : String} {ps : Array (Item × Printed)}
    {δ : Float} {f : File} (ok : fileOf k title name ps δ = .ok f) :
    f.body = name ∧ Encodes k title ps f := by
  unfold fileOf at ok
  cases k with
  | stl =>
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at ok
    subst f
    exact ⟨rfl, rfl⟩
  | threeMf =>
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    split at ok
    · contradiction
    next bytes hb =>
      cases ok
      exact ⟨rfl, _, hb⟩

/-- A successful bind exposes its first result and the continuation on that result. -/
private theorem bind_ok {α β : Type} {t : Except String α} {f : α → Except String β} {b : β}
    (h : (t >>= f) = .ok b) : ∃ a, t = .ok a ∧ f a = .ok b := by
  cases t with
  | error e => contradiction
  | ok a => exact ⟨a, rfl, h⟩

/-- Every successful printing export preserves the order and names of separate files,
and the exact inputs of the byte encoders for separate and joined files. -/
theorem files (k : Kind) (title : String) (items : Array Item) (δ : Float) (joined : Bool)
    (fs : Array File) (ok : make k title items δ joined = .ok fs) :
    let encodes (kind : Kind) (label : String) (ps : Array (Item × Printed)) (f : File) : Prop :=
      match kind with
      | .stl => f.bytes = stl (ps.map (·.2.shell))
      | .threeMf => ∃ note, threeMf label note (ps.map fun (i, x) =>
          { name := if i.name.isEmpty then label else i.name, color := i.color,
            shell := x.shell }) =
            .ok f.bytes
    ∃ pairs : Array (Item × Printed),
      pairs.map Prod.fst = items ∧ pairs.size > 0 ∧
      (∀ p ∈ pairs, p.1.printed = .ok p.2) ∧
      if joined || pairs.size == 1 then
        ∃ f, fs = #[f] ∧ f.body = (if pairs.size == 1 then pairs[0]!.1.name else "") ∧
          encodes k title pairs f
      else
        fs.map File.body = items.map Item.name ∧
        ∀ (n : Nat) (p : Item × Printed), pairs[n]? = some p →
          ∃ f, fs[n]? = some f ∧ f.body = p.1.name ∧
            encodes k (if p.1.name.isEmpty then title else p.1.name) #[p] f := by
  intro encodes
  unfold make at ok
  split at ok
  · contradiction
  next nonempty =>
    obtain ⟨ps, hp, rest⟩ := bind_ok ok
    obtain ⟨hs, each⟩ := traverse hp
    have entries : ∀ i, ∀ hi : i < items.size,
        (ps[i]'(hs.symm ▸ hi)).1 = items[i] ∧
          items[i].printed = .ok (ps[i]'(hs.symm ▸ hi)).2 := by
      intro i hi
      have hi' : i < ps.size := by omega
      obtain ⟨q, hq, he⟩ := each i items[i] (Array.getElem?_eq_some_getElem _ _ hi)
      rw [Array.getElem?_eq_some_getElem _ _ hi'] at hq
      have hq := Option.some.inj hq
      rw [hq]
      split at he
      · next x hx =>
          change Except.ok (items[i], x) = _ at he
          cases he
          exact ⟨rfl, hx⟩
      · contradiction
    have first : ps.map Prod.fst = items := by
      apply Array.ext
      · simpa using hs
      · intro i _ hi
        rw [Array.getElem_map]
        exact (entries i hi).1
    refine ⟨ps, first, ?_, ?_, ?_⟩
    · rw [Array.isEmpty_iff_size_eq_zero] at nonempty
      omega
    · intro p hm
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hm
      have hi' : i < items.size := by omega
      rw [(entries i hi').1]
      exact (entries i hi').2
    · split
      · next hjoin =>
          rw [ite_eq_left hjoin] at rest
          obtain ⟨f, hf, out⟩ := bind_ok rest
          obtain ⟨name, bytes⟩ := file_ok hf
          split at out <;> simp only [Pure.pure, Except.pure, Except.ok.injEq] at out <;>
            subst fs <;> exact ⟨_, rfl, name, bytes⟩
      next separate =>
        rw [ite_eq_right separate] at rest
        obtain ⟨sz, one⟩ := traverse rest
        have data : ∀ (n : Nat) (p : Item × Printed), ps[n]? = some p →
            ∃ f, fs[n]? = some f ∧ f.body = p.1.name ∧
              Encodes k (if p.1.name.isEmpty then title else p.1.name) #[p] f := by
          rintro n ⟨i, x⟩ h
          obtain ⟨f, hf, hfile⟩ := one n (i, x) h
          exact ⟨f, hf, file_ok hfile⟩
        refine ⟨?_, data⟩
        rw [← first]
        apply Array.ext
        · simp [sz]
        · intro n hn _
          have hi : n < ps.size := by simpa [sz] using hn
          obtain ⟨f, hf, name, _⟩ := data n ps[n] (Array.getElem?_eq_some_getElem _ _ hi)
          have hi' : n < fs.size := by simpa using hn
          rw [Array.getElem?_eq_some_getElem _ _ hi'] at hf
          simp only [Array.getElem_map, Option.some.inj hf, name]

/-- Two separately named STL files are a possible result even though STL has no name field. -/
example (x y : Printed) (δ : Float) :
    (make .stl "part" #[{ name := "core", printed := .ok x }, { name := "arm", printed := .ok y }]
      δ false).toOption.map (·.map File.body) = some #["core", "arm"] := by
  simp only [make, Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil,
    Except.bind, Bind.bind, Pure.pure, Except.pure, Functor.map, Except.map, fileOf]
  apply congrArg some
  apply Array.ext'
  rw [Array.toList_map]
  rfl

end IdeilProofs.ExportFiles
