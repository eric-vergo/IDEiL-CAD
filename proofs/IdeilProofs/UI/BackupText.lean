/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.BackupText

/-!
# Reading recovery copies back

These are properties of `Ideil.UI.Backup.decode`, which reads a recovery copy from the disk. A copy
is untrusted input, because a crash can damage it, or a person can edit or plant it. For all its
bytes, a copy that is read back satisfies `Backup.valid`:

* A file copy names an absolute, normalized path without control characters.
* An untitled copy names a single tab name.
* The root is empty or such a path.
* The writer is empty or a name of ASCII letters, digits and `-`.
* The place of its text, if it names one, is `/` or such a path.
* The group is 0 or 1.
* The text is at most `maxTextBytes` bytes.

## Main statements

* `IdeilProofs.UI.BackupText.decode_valid`: each copy that `decode` accepts is `valid`.
-/

namespace IdeilProofs.UI.BackupText

open Ideil.UI

/-- A string decoded from bytes has as many bytes. -/
private theorem size_of_fromUTF8 (b : ByteArray) (s : String) (h : String.fromUTF8? b = some s) :
    s.utf8ByteSize = b.size := by
  unfold String.fromUTF8? at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp at h

/-- The place that a header gives is one that a copy can have. -/
private theorem goodPlace_readPlace (o : Option String) :
    (o.map Backup.readPlace).all Backup.goodPlace = true := by
  cases o with
  | none => rfl
  | some p =>
    simp only [Option.map_some, Option.all_some, Backup.goodPlace, Backup.readPlace]
    split <;> simp_all

/-- The digest that a header gives is one that a copy can have. -/
private theorem isDigest_filter (o : Option String) :
    (o.filter Ideil.Core.TextOrigin.isDigest).all Ideil.Core.TextOrigin.isDigest = true := by
  cases o with
  | none => rfl
  | some d =>
    simp only [Option.filter_some]
    split <;> simp_all

-- (one more check in `decode`, the copy's writer, doubles the cases the `split`s unfold)
set_option maxHeartbeats 800000 in
/-- For all bytes, a copy that `decode` accepts is `valid`. Thus the restore never gets a relative
or unnormalized path, or a path with a control character. It also never gets a third editor group
or a text that is too large. -/
theorem decode_valid (raw : ByteArray) (b : Backup) (h : Backup.decode raw = .ok b) :
    b.valid = true := by
  unfold Backup.decode at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  -- the first branches by hand: `split` simplifies the whole rest of the term at each step
  by_cases hsize : raw.size > Backup.maxHeaderBytes + Backup.maxTextBytes
  · rw [ite_eq_left hsize] at h; cases h
  rw [ite_eq_right hsize] at h
  rcases hend : Backup.headerEnd? raw Backup.maxHeaderBytes with _ | e
  · rw [hend] at h; cases h
  rw [hend] at h
  dsimp only at h
  rcases htext : String.fromUTF8? (raw.extract 0 e) with _ | head
  · rw [htext] at h; cases h
  rw [htext] at h
  dsimp only at h
  repeat' split at h
  all_goals try (simp at h; done)
  all_goals
    simp only [Except.ok.injEq] at h
    subst h
    have hs := size_of_fromUTF8 _ _ ‹String.fromUTF8? (raw.extract (_ + 2) raw.size) = some _›
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at *
    simp_all [Backup.valid, goodPlace_readPlace, isDigest_filter]

/-- A file copy for the evaluated check below. -/
private def sample : Backup :=
  { kind := .file, path := "/Users/me/proj/A.lean", root := "/Users/me/proj", time := 1794593781,
    mtime := some (1794000000, 5), place := some "/Users/me/other/A.lean",
    digest := some ("".pushn 'a' 64),
    group := 1, index := 2, line := 10, col := 4,
    text := "theorem t : True := trivial\n" }

-- The hypothesis can be met: a copy as IDEiL writes it is read back unchanged (evaluated).
#guard match Backup.ofText sample.encode with
  | .ok b => b == sample
  | .error _ => false

end IdeilProofs.UI.BackupText
