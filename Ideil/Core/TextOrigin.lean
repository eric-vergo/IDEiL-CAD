/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# The origin of the text of an editor tab

An edit does not change the origin of a text. Only a new reading of the file, a save, or the restore
of a recovery copy does. Workspace trust asks about the origin before Lean gets the text
(`Ideil.Project.Trust.forText`), because the disk can have another text by then.
-/

namespace Ideil.Core

/-- Where a text of an editor tab comes from: the file that IDEiL read it from, or wrote it to. -/
structure TextOrigin where
  /-- The physical path of the file (`Document.nowhere` when IDEiL cannot tell it). -/
  place : System.FilePath
  /-- The sha256 of the text of the file then, in lower-case hexadecimal digits. The value is `none`
  when nobody can tell it, or when the undo history can hold a text of another origin. Workspace
  trust then takes the text for that of somebody else. -/
  digest : Option String := none
deriving Repr, BEq, DecidableEq, Inhabited

namespace TextOrigin

/-- True if `d` is a sha256 in lower-case hexadecimal digits. It is false for the empty text that a
system without the hash gives. -/
def isDigest (d : String) : Bool :=
  d.length == 64 && d.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- A place alone: the text that it had is not known. -/
instance : Coe System.FilePath TextOrigin := ⟨fun place => { place }⟩

instance : ToString TextOrigin :=
  ⟨fun o => s!"{o.place} ({o.digest.getD "no digest"})"⟩

/-- The origin of a tab that had the origin `old?`, takes a text of the origin `new?`, and keeps
its undo history. Undo and Redo do not change the origin, and can bring back each text of the
history. Thus the digest stays only when both have the same one, and a tab that lost it gets it back
only with a new history. -/
def taken (old? new? : Option TextOrigin) : Option TextOrigin :=
  new?.map fun new =>
    if old?.bind (·.digest) == new.digest then new else { place := new.place }

end TextOrigin

end Ideil.Core
