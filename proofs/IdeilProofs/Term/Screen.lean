/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.ThemeSpec
import IdeilProofs.Core.Invisible

/-!
# Terminal cells and moved chrome

These are properties of `Ideil.Term.Screen`. The first function is `Ideil.Term.Screen.safeChar`. It
gives the character that a cell of the terminal editor shows for any character of a buffer, a
message or a file name. This character is never a control character (below U+0020, DEL, U+0080 to
U+009F). It is never a bidirectional or invisible format character. Thus no cell can make the
terminal do an action or reorder the text that it shows.

Each character that goes to the terminal passes through `safeChar` (`Screen.putStr`,
`Ansi.renderUpdates`). This is a property of the loops of those functions, and it is not proved
here.

The second function is `ChromeOp.translate`. It moves a chrome op by whole points, for the previews
of the theme designer and the formula embeds. A move by nothing gives back each op that is not
already a `shift` and that is not fully outside the window. Two moves in sequence draw the same as
one move by their sum. But the ops that the two give are not always equal. A move that takes the
fields of an op below 0 puts the op in a `shift`, and a later move can remove that `shift`. Thus
this module does not state this property as an equation.

The last two functions are run for each frame: `Screen.fillDefaults` gives the default colors of a
theme to the cells, and `Screen.rowDiff` finds the cells of a row that changed. Both do less work
where cells repeat. Each is equal to the plain function that treats every cell by itself.

## Main statements

* `IdeilProofs.Term.Screen.safeChar_safe`: the character shown is not a control character and not
  a flagged character.
* `IdeilProofs.Term.Screen.safeChar_blank`: a cell shows a blank only for a blank or a tab.
* `IdeilProofs.Term.Screen.translate_zero`: a move of an op by nothing gives back the op.
* `IdeilProofs.Term.Screen.rowDiff_eq`: the changed runs of a row are those of a comparison of each
  cell.
* `IdeilProofs.Term.Screen.fillDefaults_eq`: the filled screen is the one with each cell filled by
  itself.
-/

namespace IdeilProofs.Term.Screen

open Ideil.Term

/-- For each character, the character that a cell shows for it is not a control character (below
U+0020, DEL, U+0080 to U+009F). It is not one of the bidirectional or invisible characters that
`Ideil.Core.Invisible` flags. -/
theorem safeChar_safe (ch : Char) :
    let c := Screen.safeChar ch
    0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7f ∧ ¬ (0x80 ≤ c.toNat ∧ c.toNat < 0xa0) ∧
      Ideil.Core.Invisible.isFlagged c = false := by
  open Ideil.Core.Invisible in
  intro c
  simp only [c, Screen.safeChar]
  split
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨a, b, d, e, _⟩ := IdeilProofs.Core.Invisible.controlShown_safe ch h
    exact ⟨a, b, d, e⟩
  · split
    · simp [isFlagged, kind?]
    · rename_i h1 h2
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, Bool.and_eq_true, not_and,
        Nat.not_lt] at h1 h2
      unfold markerOf
      split
      · rename_i k hk
        cases k <;> simp [marker, isFlagged, kind?]
      · rename_i hk
        refine ⟨by omega, by omega, by omega, by simp [isFlagged, hk]⟩

/-- A cell shows a blank only for a blank or a tab. Thus no control character, line separator, soft
hyphen or other marked character shows as a plain space. -/
theorem safeChar_blank (ch : Char) (h : Screen.safeChar ch = ' ') : ch = ' ' ∨ ch = '\t' := by
  open Ideil.Core.Invisible in
  simp only [Screen.safeChar] at h
  split at h
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    exact Or.inr ((IdeilProofs.Core.Invisible.controlShown_safe ch hc).2.2.2.2 h)
  · split at h
    · exact absurd h (by decide)
    · unfold markerOf at h
      split at h
      · rename_i k _
        cases k <;> exact absurd h (by decide)
      · exact Or.inl h

/-- An ordinary character is shown as itself. -/
example : Screen.safeChar 'a' = 'a' := by
  decide

/-- A move of a chrome op by (0, 0) points gives back the op itself. This is true for each op that
is not a `shift` and that is not fully outside the window. A move puts a `shift` into the fields of
its op when they can hold it. A move drops an op that is fully outside the window. -/
theorem translate_zero (op : ChromeOp) (ho : op.outside = false)
    (hs : ∀ a b o, op ≠ .shift a b o) : op.translate 0 0 = some op := by
  cases op <;>
    simp_all [ChromeOp.translate, ChromeOp.translateSub, ChromeOp.translateSub.keep,
      ChromeOp.translateSub.place, ChromeOp.floorPt, ChromeOp.ceilPt]
  omega

-- The statement is not vacuous: a rectangle, a clip and a sub-point rule come back unchanged.
example : (ChromeOp.rect 3 4 5 6 .default).translate 0 0 = some (.rect 3 4 5 6 .default) :=
  translate_zero _ (by decide) (by intro _ _ _ h; cases h)
#guard (ChromeOp.clip 1 2 3 4).translate 0 0 == some (.clip 1 2 3 4)
#guard (ChromeOp.rule 150 (-20) 300 40 .default).translate 0 0 ==
  some (.rule 150 (-20) 300 40 .default)

/-! ### The changed runs of a row -/

/-- `Style.same` compares two styles as `==` does. -/
theorem sameStyle_eq (a b : Style) : a.same b = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq]
  obtain ⟨_, _, _, _, _, _⟩ := a
  obtain ⟨_, _, _, _, _, _⟩ := b
  simp [Style.same, Color.same, withPtrEq, and_assoc]

/-- `Cell.same` compares two cells as `==` does. -/
theorem same_eq (a b : Cell) : a.same b = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq]
  obtain ⟨_, ⟨_, _, _, _, _, _⟩, _⟩ := a
  obtain ⟨_, ⟨_, _, _, _, _, _⟩, _⟩ := b
  simp [Cell.same, Style.same, Color.same, withPtrEq, and_assoc, and_comm, and_left_comm]

/-- Each cell compared with the cell at the same place, and nothing else: the runs that
`Screen.rowDiff` must give. -/
def rowDiffPlain (r : Nat) (old new : Array Cell) : Array Update := Id.run do
  let n := new.size
  let mut out : Array Update := #[]
  let mut start : Option Nat := none
  let mut lastChanged := 0
  for c in [0:n] do
    let changed := old.getD c Cell.blank != new.getD c Cell.blank || c ≥ old.size
    if changed then
      match start with
      | none => start := some c
      | some s =>
        if c > lastChanged + 4 then
          out := out.push (.run r s (new.extract s (lastChanged + 1)) false)
          start := some c
      lastChanged := c
  if let some s := start then
    out := out.push (.run r s (new.extract s (lastChanged + 1)) false)
  return out.map fun
    | .run r s cells eol =>
      let s' := if s > 0 && (new.getD s Cell.blank).cont then s - 1 else s
      let e := s + cells.size
      let e' := if e < n && (new.getD e Cell.blank).cont then e + 1 else e
      if s' == s && e' == e then .run r s cells eol else .run r s' (new.extract s' e') eol

/-- One turn of the loop of `rowDiffPlain`, on the runs, the open run and the last changed cell. -/
private def runStep (r : Nat) (old new : Array Cell) (s : Array Update × Option Nat × Nat)
    (c : Nat) : Array Update × Option Nat × Nat :=
  if (old.getD c Cell.blank != new.getD c Cell.blank || decide (c ≥ old.size)) = true then
    match s.2.1 with
    | none => (s.1, some c, c)
    | some a =>
      if c > s.2.2 + 4 then (s.1.push (.run r a (new.extract a (s.2.2 + 1)) false), some c, c)
      else (s.1, s.2.1, c)
  else s

/-- The runs, with the open one put after them. -/
private def runsClosed (r : Nat) (new : Array Cell) (s : Array Update × Option Nat × Nat) :
    Array Update :=
  match s.2.1 with
  | none => s.1
  | some a => s.1.push (.run r a (new.extract a (s.2.2 + 1)) false)

private theorem getD_lt {a : Array Cell} {c : Nat} (h : c < a.size) :
    a.getD c Cell.blank = a[c] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]

/-- `Screen.rowRuns` from cell `c` on is the plain loop from `c` on, when `eq` is what a comparison
of the two cells before `c` gives. -/
private theorem rowRuns_eq (r : Nat) (old new : Array Cell) (k : Nat) :
    ∀ (c : Nat) (eq : Bool) (out : Array Update) (start : Option Nat) (last : Nat),
      new.size - c = k →
      (0 < c → eq = (old.getD (c - 1) Cell.blank == new.getD (c - 1) Cell.blank)) →
      Screen.rowRuns r old new c eq out start last =
        runsClosed r new ((List.range' c k).foldl (runStep r old new) (out, start, last)) := by
  induction k with
  | zero =>
    intro c eq out start last hk _
    rw [Screen.rowRuns.eq_def, dite_eq_right (by omega)]
    cases start <;> rfl
  | succ k ih =>
    intro c eq out start last hk heq
    have hc : c < new.size := by omega
    rw [Screen.rowRuns.eq_def, dite_eq_left hc, List.range'_succ, List.foldl_cons]
    -- the comparison that the loop makes, or takes over from the cells before, is that of cell `c`
    have hcmp : (if h' : 0 < c ∧ c < old.size then
        if new[c].same new[c - 1] && old[c].same old[c - 1] then eq else old[c].same new[c]
        else (old.getD c Cell.blank).same new[c]) =
        (old.getD c Cell.blank == new.getD c Cell.blank) := by
      simp only [same_eq]
      by_cases h' : 0 < c ∧ c < old.size
      · rw [dite_eq_left h']
        have h1 : c - 1 < new.size := by omega
        have h2 : c - 1 < old.size := by omega
        rw [heq h'.1]
        rw [getD_lt hc, getD_lt h1, getD_lt h'.2, getD_lt h2]
        split
        · rename_i h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [h.1, h.2]
        · rfl
      · rw [dite_eq_right h', getD_lt hc]
    simp only [hcmp]
    have hnext : ∀ o s l, Screen.rowRuns r old new (c + 1)
        (old.getD c Cell.blank == new.getD c Cell.blank) o s l =
        runsClosed r new ((List.range' (c + 1) k).foldl (runStep r old new) (o, s, l)) :=
      fun o s l => ih (c + 1) _ o s l (by omega) (fun _ => rfl)
    simp only [hnext]
    by_cases hd : (old.getD c Cell.blank != new.getD c Cell.blank || decide (c ≥ old.size)) = true
    · have hn : ¬ ((old.getD c Cell.blank == new.getD c Cell.blank) && decide (c < old.size)) =
          true := by
        simp only [bne, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hd
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        rcases hd with hd | hd
        · intro h
          rw [hd] at h
          cases h
        · omega
      rw [ite_eq_right hn, runStep, ite_eq_left hd]
      cases start with
      | none => rfl
      | some a => dsimp only; split <;> rfl
    · have hp : ((old.getD c Cell.blank == new.getD c Cell.blank) && decide (c < old.size)) =
          true := by
        simp only [bne, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
          Bool.not_eq_false] at hd
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hd.1, by omega⟩
      rw [ite_eq_left hp, runStep, ite_eq_right hd]

/-- `Screen.rowDiff`, which reads only pointers where cells repeat, gives for any two rows exactly
the runs of the plain comparison of each cell: no changed cell is left out, and no other is
added. -/
theorem rowDiff_eq (r : Nat) (old new : Array Cell) :
    Screen.rowDiff r old new = rowDiffPlain r old new := by
  unfold Screen.rowDiff rowDiffPlain
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Id.run]
  rw [rowRuns_eq r old new new.size 0 true #[] none 0 (by omega) (by omega)]
  have hb : ∀ (l : List Nat) s, forIn (m := Id) l s (fun c s =>
      if (old.getD c Cell.blank != new.getD c Cell.blank || decide (c ≥ old.size)) = true then
        match s.2.1 with
        | none => pure (ForInStep.yield (s.1, some c, c))
        | some a =>
          if c > s.2.2 + 4 then
            pure (ForInStep.yield
              (s.1.push (.run r a (new.extract a (s.2.2 + 1)) false), some c, c))
          else pure (ForInStep.yield (s.1, s.2.1, c))
      else pure (ForInStep.yield (s.1, s.2.1, s.2.2))) = l.foldl (runStep r old new) s := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons c l ih =>
      intro s
      rw [List.forIn_cons, List.foldl_cons, ← ih]
      obtain ⟨o, st, la⟩ := s
      simp only [runStep]
      split
      · cases st with
        | none => rfl
        | some a => dsimp only; split <;> rfl
      · rfl
  rw [show (new.size - 0 + 1 - 1) / 1 = new.size by omega]
  simp only [hb, runsClosed]
  generalize (List.range' 0 new.size).foldl (runStep r old new) (#[], none, 0) = s
  obtain ⟨o, st, la⟩ := s
  cases st <;> rfl

-- Not vacuous: two changed cells far from each other give two runs, and equal rows give none.
#guard (Screen.rowDiff 0 (Array.replicate 9 Cell.blank)
  ((Array.replicate 9 Cell.blank).set! 1 { ch := 'a' } |>.set! 8 { ch := 'b' })).size == 2
#guard (Screen.rowDiff 0 (Array.replicate 9 Cell.blank) (Array.replicate 9 Cell.blank)).isEmpty

/-! ### The default colors -/

/-- Each cell of the screen by itself, with the colors of `base` for those that are the default:
the screen that `Screen.fillDefaults` must give. -/
def fillDefaultsPlain (scr : Screen) (base : Style) : Screen :=
  if base.fg == .default && base.bg == .default then scr else
  { scr with cells := scr.cells.map fun row => row.map fun c =>
      let st := c.style
      if st.fg != .default && st.bg != .default then c else
      { c with style := { st with
          fg := if st.fg == .default then base.fg else st.fg
          bg := if st.bg == .default then base.bg else st.bg } } }

/-- Two cells of equal style get equal styles. -/
private theorem fillDefaults_style (base : Style) {c c' : Cell} (h : c'.style = c.style) :
    { c' with style := (c.fillDefaults base).style } = c'.fillDefaults base := by
  simp only [Cell.fillDefaults, h]
  split
  · rw [← h]
  · rfl

/-- `fillRow` from cell `i` on fills each cell from `i` on, when `o` is what the cell `c` gives. -/
private theorem fillRow_getElem? (base : Style) (k : Nat) :
    ∀ (row : Array Cell) (i : Nat) (c : Cell), row.size - i = k → ∀ j : Nat,
      (Ideil.UI.fillRow base row i c (c.fillDefaults base))[j]? =
        if i ≤ j then row[j]?.map (·.fillDefaults base) else row[j]? := by
  induction k with
  | zero =>
    intro row i c hk j
    rw [Ideil.UI.fillRow.eq_def, dite_eq_right (by omega)]
    split
    · rw [Array.getElem?_eq_none (by omega)]; rfl
    · rfl
  | succ k ih =>
    intro row i c hk j
    have hi : i < row.size := by omega
    -- in each of the three branches cell `i` gets what it gives by itself
    have hstep : Ideil.UI.fillRow base row i c (c.fillDefaults base) =
        Ideil.UI.fillRow base (row.set i (row[i].fillDefaults base)) (i + 1) row[i]
          (row[i].fillDefaults base) := by
      rw [Ideil.UI.fillRow.eq_def, dite_eq_left hi]
      dsimp only
      split
      · rename_i h
        rw [same_eq, beq_iff_eq] at h
        rw [h]
      · split
        · rename_i h
          rw [sameStyle_eq, beq_iff_eq] at h
          rw [fillDefaults_style base h]
        · rfl
    rw [hstep, ih _ (i + 1) row[i] (by rw [Array.size_set]; omega) j, Array.getElem?_set]
    by_cases hj : i = j
    · subst hj
      simp [hi, show ¬ i + 1 ≤ i by omega]
    · by_cases hl : i ≤ j
      · simp [hj, hl, show i + 1 ≤ j by omega]
      · simp [hj, hl, show ¬ i + 1 ≤ j by omega]

/-- `Screen.fillDefaults`, which makes one object for the cells that are equal, gives for any screen
and any base style exactly the screen with each cell filled by itself. -/
theorem fillDefaults_eq (scr : Screen) (base : Style) :
    scr.fillDefaults base = fillDefaultsPlain scr base := by
  unfold Screen.fillDefaults fillDefaultsPlain
  split
  · rfl
  · dsimp only
    congr 1
    apply Array.map_congr_left
    intro row _
    apply Array.ext_getElem?
    intro j
    rw [fillRow_getElem? base (row.size - 0) row 0 Cell.blank rfl j, Array.getElem?_map]
    simp only [Nat.zero_le, ite_true]
    rfl

-- Not vacuous: the blank cell and a red one get the background, and the red one keeps its color.
#guard let s : Screen :=
    { cols := 2, rows := 1, cells := #[#[{}, { ch := 'a', style := { fg := .red } }]] }
  s.fillDefaults { fg := .white, bg := .blue } |>.cells == #[#[
    { style := { fg := .white, bg := .blue } },
    { ch := 'a', style := { fg := .red, bg := .blue } }]]

end IdeilProofs.Term.Screen
