/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.TrustPolicy

/-!
# The Lean files that the app wrote itself: the record

A Lean file that the user makes in IDEiL holds only what the user put there. Thus workspace trust
does not ask about it (`Ideil.Project.Trust.ownHeld`). This module is the text of the record of
these files, as pure functions. The store on disk is next to the trust file.

Each line has the sha256 of a text that IDEiL wrote, one blank, and the canonical real path of the
file. A line is about exactly that path, never about a folder. While IDEiL writes a file, the old
and the new text both have a line (`add`), and after the write only the new one has (`only`). Thus
the file is known at each moment of a save, and also when IDEiL ends during one.

A path that cannot be read back as itself (`TrustStore.recordable`) is never written. A line that
does not have this form counts as no line.
-/

namespace Ideil.UI

/-- A text that the app wrote to a file. -/
structure OwnFile where
  /-- The canonical real path of the file. -/
  path : String
  /-- The sha256 of the text, in 64 lower-case hexadecimal digits. -/
  digest : String
  deriving Repr, BEq, DecidableEq, Inhabited

namespace OwnFiles

/-- The largest number of lines of the record. The oldest lines go first, and IDEiL asks about their
files. -/
def maxLines : Nat := 1000

/-- True if `d` is a sha256 in lower-case hexadecimal digits. It is false for the empty text that a
system without the hash gives. -/
def isDigest (d : String) : Bool :=
  d.length == 64 && d.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- The record of a line, or `none` when the line does not have the form of one. -/
def entry? (line : String) : Option OwnFile :=
  match line.splitOn " " with
  | digest :: rest@(_ :: _) =>
    let path := " ".intercalate rest
    if isDigest digest && path.startsWith "/" && TrustStore.recordable path &&
      TrustStore.dropSlashes path == path then some { path, digest } else none
  | _ => none

/-- The records of the text of the file. -/
def parse (text : String) : Array OwnFile := ((text.splitOn "\n").filterMap entry?).toArray

/-- The text of the file with the records `rs`, at most the last `maxLines` of them. -/
def render (rs : Array OwnFile) : String :=
  String.join ((rs.extract (rs.size - maxLines) rs.size).toList.map fun r =>
    s!"{r.digest} {r.path}\n")

/-- True if a record says that the app wrote the text with this digest to exactly this path. -/
def holds (rs : Array OwnFile) (path digest : String) : Bool :=
  isDigest digest && rs.contains { path, digest }

/-- The text of the file with the record `r` as the newest one. The text does not change when `r`
cannot be read back as itself. -/
def add (text : String) (r : OwnFile) : String :=
  if entry? s!"{r.digest} {r.path}" != some r then text else
  render (((parse text).filter (· != r)).push r)

/-- The text of the file without the record `r`. -/
def drop (text : String) (r : OwnFile) : String := render ((parse text).filter (· != r))

/-- The text of the file with `r` as the only record of its path. -/
def only (text : String) (r : OwnFile) : String :=
  add (render ((parse text).filter (·.path != r.path))) r

/-- The text of the file without the records of `path` and of all below it. -/
def forget (text path : String) : String :=
  render ((parse text).filter fun r => !TrustStore.coversOne (TrustStore.dropSlashes path) r.path)

end OwnFiles

end Ideil.UI
