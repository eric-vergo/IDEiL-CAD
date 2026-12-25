/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Core.KeyValue
import Ideil.Core.Path
import Ideil.Core.TextOrigin

/-!
# Recovery copy text

A recovery copy (`Ideil.Project.Recovery`) is one unsaved buffer. It has a header that tells what
the buffer was and where it was, a blank line, and then the text of the buffer. The text is
exactly what a save writes. The header is `key = value` lines after a fixed first line:

```
IDEiL recovery copy 1
kind = file
path = /Users/me/proj/A.lean
root = /Users/me/proj
writer = inst-4821-1794593000123456-9f3a1c2e
time = 1794593781
mtime = 1794000000 123456789
place = /Users/me/proj/A.lean
tab = 0 2
cursor = 10 4
bytes = 1234

<1234 bytes of text>
```

* `kind`: one of these values:
  * `file`: a tab of a file, and `path` is its absolute path;
  * `untitled`: a File ▸ New File tab that was never saved, and `path` is its tab name
    (`untitled-2.lean`);
  * `scratch`: the input line of the scratchpad, with no `path`.
* `root`: the workspace root that the buffer was open in (an absolute path, or empty if there was
  no folder). A start, or an Open Folder, restores the copies of its root.
* `writer`: the IDEiL instance that wrote the copy (`Recovery.Instance.name`: its process id, the
  time that process started and a random part), or no line for a copy of no instance. A copy of a
  live instance is never restored or removed by another one.
* `time`: when the copy was written, in seconds since 1970 (the "from when" of the notice).
* `mtime`: the modification time of the file when its tab last loaded or saved it (`none`: there
  was no file). Thus IDEiL sees a file that changed on disk after that time.
* Optional `place`: the physical path at which the text of the tab was read
  (`Ideil.Core.Document.readAt`), or `/` when IDEiL could not tell it. Workspace trust asks about
  this place before an engine gets the restored text. A value that is not a good path reads as `/`,
  which trust refuses (`readPlace`).
* Optional `digest`: the sha256 of the text of the file at `place` when the tab read or saved it
  (`Ideil.Core.TextOrigin.digest`). A copy without it, or with a value that is no sha256, does not
  count as a text that the user made here.
* `tab`: the editor group (0 left, 1 right) and the index of the tab in it.
* `cursor`: line and column.
* Optional `view`: the hidden final newline flag and the CRLF insertion preference (0 or 1).
* `bytes`: the length of the text in bytes.

**Read a copy back.** A copy is untrusted input. A crash of the machine can damage it, or a person
can edit it or put it there by hand. `decode` refuses a copy, with one reason, if one of these is
true:

* it does not start with the first line;
* its header is longer than `maxHeaderBytes`, or is not UTF-8;
* it has an unknown `kind`, or a key two times;
* a number is not a number;
* a path is not absolute and normalized, or holds a control character;
* a root is not empty and is not such a path;
* a writer is not empty and is not `goodWriter`;
* the text has a length different from `bytes`, or is longer than `maxTextBytes`;
* the text is not UTF-8.

`decode` skips unknown keys, so a later IDEiL can add some. Both directions are pure. For each `b`
that `valid` accepts and whose numbers `fits` (at most `maxDigits` digits each),
`decode (encode b) = .ok b`. `encode` of a copy with a longer number gives a text that `decode`
refuses. The fuzz target `recovery-copy` checks both. The shell reads each copy back after it
writes it (`Recovery.writeChecked`). Thus IDEiL never counts a copy as kept if `decode` refuses it.
-/

namespace Ideil.UI

/-- What a recovery copy holds. -/
inductive BackupKind where
  /-- The tab of a file. -/
  | file
  /-- A File ▸ New File tab that was never saved. -/
  | untitled
  /-- The input line of the scratchpad. -/
  | scratch
deriving Repr, BEq, Inhabited

/-- A recovery copy: the text of the buffer and where it was. -/
structure Backup where
  /-- What the copy holds. -/
  kind : BackupKind
  /-- The absolute path of a file, the name of an untitled tab, or `""` for the scratchpad. -/
  path : String := ""
  /-- The workspace root that the buffer was open in (`""`: none). -/
  root : String := ""
  /-- The instance that wrote the copy (`""`: none named). -/
  writer : String := ""
  /-- When the copy was written, in seconds since 1970. -/
  time : Nat := 0
  /-- The modification time of the file when its tab last loaded or saved it (`none`: no file). -/
  mtime : Option (Nat × Nat) := none
  /-- The place at which the text of the tab was read, if recorded (`placeName`). -/
  place : Option String := none
  /-- The digest of the text of the file at `place` then, if recorded (`digestOf`). -/
  digest : Option String := none
  /-- The editor group (0 left, 1 right). -/
  group : Nat := 0
  /-- The index of the tab in its group. -/
  index : Nat := 0
  /-- The line of the cursor (0-based). -/
  line : Nat := 0
  /-- The codepoint column of the cursor (0-based). -/
  col : Nat := 0
  /-- The hidden final newline flag and insertion preference, if recorded. -/
  view : Option (Bool × Bool) := none
  /-- The text, as a save writes it. -/
  text : String := ""
deriving Repr, BEq, Inhabited

namespace Backup

/-- The first line of each copy. -/
def magic : String := "IDEiL recovery copy 1"

/-- The longest header that `decode` reads (bytes, with the blank line). -/
def maxHeaderBytes : Nat := 16384

/-- The longest text that a copy holds (bytes). A larger buffer gets no copy. -/
def maxTextBytes : Nat := 128 * 1024 * 1024

/-- The longest path or root (bytes). -/
def maxPathBytes : Nat := 4096

/-- The longest number in a header (digits). -/
def maxDigits : Nat := 20

/-- The word for `kind` in the header. -/
def kindName : BackupKind → String
  | .file => "file" | .untitled => "untitled" | .scratch => "scratch"

/-- The kind that a header names (the inverse of `kindName`). -/
def kindOf? : String → Option BackupKind
  | "file" => some .file | "untitled" => some .untitled | "scratch" => some .scratch
  | _ => none

/-- True if `c` is a character that a header value must not hold: C0, DEL, C1, the line and
paragraph separators. -/
def badChar (c : Char) : Bool :=
  c.toNat < 0x20 || (0x7f ≤ c.toNat && c.toNat < 0xa0) || c.toNat == 0x2028 || c.toNat == 0x2029

/-- True if `p` is an absolute, normalized path of at most `maxPathBytes` bytes, with no
`badChar`s and no blanks at its ends. -/
def goodAbsPath (p : String) : Bool :=
  p.startsWith "/" && p.trimAscii.toString == p && p.utf8ByteSize ≤ maxPathBytes &&
    !p.any badChar &&
    (Ideil.Core.Path.normPath p).toString == p

/-- True if `p` can be the `place` of a copy: `/`, or a `goodAbsPath`. -/
def goodPlace (p : String) : Bool := p == "/" || goodAbsPath p

/-- The `place` that a header names: `p`, or `/` when `p` is not a `goodAbsPath`. No file has that
path, so workspace trust refuses the text (`Ideil.Core.Document.nowhere`). -/
def readPlace (p : String) : String := if goodAbsPath p then p else "/"

/-- The `place` of a copy for a text that was read at `readAt?`. -/
def placeName (readAt? : Option Ideil.Core.TextOrigin) : Option String :=
  readAt?.map (readPlace ·.place.toString)

/-- The `digest` of a copy for a text of the origin `readAt?`: only a whole sha256. -/
def digestOf (readAt? : Option Ideil.Core.TextOrigin) : Option String :=
  (readAt?.bind (·.digest)).filter Ideil.Core.TextOrigin.isDigest

/-- Why `p` is not a `goodAbsPath`, as a message tells it (`""` when it is one). -/
def pathTrouble (p : String) : String :=
  if !p.startsWith "/" then "its path is not absolute"
  else if p.trimAscii.toString != p then "its path begins or ends with a blank"
  else if p.utf8ByteSize > maxPathBytes then s!"its path is longer than {maxPathBytes} bytes"
  else if p.any badChar then "its path holds a control character"
  else if (Ideil.Core.Path.normPath p).toString != p then "its path is not normalised"
  else ""

/-- The longest writer (bytes). -/
def maxWriterBytes : Nat := 64

/-- True if `o` can be the `writer` of a copy: empty, or at most `maxWriterBytes` ASCII letters,
digits and `-`. -/
def goodWriter (o : String) : Bool :=
  o.utf8ByteSize ≤ maxWriterBytes && o.all fun c => (c.isAlphanum && c.toNat < 128) || c == '-'

/-- True if `n` can be the name of an untitled tab. Such a name is one path component of at most
255 bytes, with no `badChar`s and no blanks at its ends. It is not `.` or `..`. -/
def goodTabName (n : String) : Bool :=
  !n.isEmpty && n.trimAscii.toString == n && n.utf8ByteSize ≤ 255 && !n.any badChar &&
    !n.any (· == '/') && n != "." &&
    n != ".."

/-- True if `b` can be written and read back, that is, if all these conditions are true:

* its path agrees with its kind;
* its root is empty or a good absolute path;
* its writer is `goodWriter`;
* its place, if recorded, is `goodPlace`;
* its digest, if recorded, is a whole sha256 (`Ideil.Core.TextOrigin.isDigest`);
* the group is 0 or 1;
* the text is at most `maxTextBytes` bytes. -/
def valid (b : Backup) : Bool :=
  let pathOk := match b.kind with
    | .file => goodAbsPath b.path
    | .untitled => goodTabName b.path
    | .scratch => b.path.isEmpty
  pathOk && (b.root.isEmpty || goodAbsPath b.root) && goodWriter b.writer &&
    b.place.all goodPlace && b.digest.all Ideil.Core.TextOrigin.isDigest &&
    b.group ≤ 1 && b.text.utf8ByteSize ≤ maxTextBytes

/-- True if each number of `b` (the time, the modification time, the tab and the cursor) has at
most `maxDigits` digits. This is the longest number that `num?` reads in a header. -/
def fits (b : Backup) : Bool :=
  let ok (n : Nat) := n < 10 ^ maxDigits
  ok b.time && ok b.index && ok b.line && ok b.col &&
    (b.mtime.all fun (s, n) => ok s && ok n)

/-- The lines of the header (`magic` first), without the blank line. -/
def headerLines (b : Backup) : Array String :=
  #[magic, s!"kind = {kindName b.kind}"] ++
  (if b.path.isEmpty then #[] else #[s!"path = {b.path}"]) ++
  #[s!"root = {b.root}"] ++ (if b.writer.isEmpty then #[] else #[s!"writer = {b.writer}"]) ++
  #[s!"time = {b.time}",
    s!"mtime = {(b.mtime.map fun (s, n) => s!"{s} {n}").getD "none"}",
    s!"tab = {b.group} {b.index}", s!"cursor = {b.line} {b.col}"] ++
  (match b.place with
   | some p => #[s!"place = {p}"]
   | none => #[]) ++
  (match b.digest with
   | some d => #[s!"digest = {d}"]
   | none => #[]) ++
  (match b.view with
   | some (hidden, crlf) => #[s!"view = {hidden.toNat} {crlf.toNat}"]
   | none => #[])

/-- The header with the `bytes` line for a text of `n` bytes, and the blank line after it. -/
def headerFor (b : Backup) (n : Nat) : String :=
  "\n".intercalate (b.headerLines.push s!"bytes = {n}").toList ++ "\n\n"

/-- The full text of the copy: `headerFor` and the text. -/
def encode (b : Backup) : String := b.headerFor b.text.utf8ByteSize ++ b.text

/-- A header number: at most `maxDigits` ASCII digits. -/
def num? (s : String) : Option Nat :=
  if s.isEmpty || s.length > maxDigits || !s.all Char.isDigit then none else s.toNat?

/-- Two header numbers with one space between them. -/
def pair? (s : String) : Option (Nat × Nat) :=
  match s.splitOn " " with
  | [a, b] => do return (← num? a, ← num? b)
  | _ => none

/-- The index of the first `\n\n` in `b` before `lim`, if any (the end of the header). -/
def headerEnd? (b : ByteArray) (lim : Nat) : Option Nat := Id.run do
  let n := min lim b.size
  for i in [0:n] do
    if i + 1 < b.size && b[i]! == 10 && b[i + 1]! == 10 then return some i
  return none

/-- The values that the keys of the header set, before `decode` reads the text. -/
structure Head where
  /-- `kind`. -/
  kind : Option BackupKind := none
  /-- `path`. -/
  path : Option String := none
  /-- `root`. -/
  root : Option String := none
  /-- `writer`. -/
  writer : Option String := none
  /-- `time`. -/
  time : Option Nat := none
  /-- `mtime` (`some none`: the word `none`). -/
  mtime : Option (Option (Nat × Nat)) := none
  /-- `place`. -/
  place : Option String := none
  /-- `digest`. -/
  digest : Option String := none
  /-- `tab`. -/
  tab : Option (Nat × Nat) := none
  /-- `cursor`. -/
  cursor : Option (Nat × Nat) := none
  /-- `view`. -/
  view : Option (Bool × Bool) := none
  /-- `bytes`. -/
  bytes : Option Nat := none

/-- Reads one header line into `h`. It gives `.error` for a line that is not `key = value`, for a
key that it saw before, or for a bad value. -/
def readLine (h : Head) (l : String) : Except String Head := do
  let some (k, v) := Ideil.Core.KeyValue.splitKV? l | throw s!"a header line without `=`"
  let once {α} (o : Option α) (x? : Option α) (set : α → Head) : Except String Head :=
    if o.isSome then throw s!"`{k}` twice"
    else match x? with
      | some x => pure (set x)
      | none => throw s!"a bad `{k}`"
  match k with
  | "kind" => once h.kind (kindOf? v) fun x => { h with kind := some x }
  | "path" => once h.path (some v) fun x => { h with path := some x }
  | "root" => once h.root (some v) fun x => { h with root := some x }
  | "writer" => once h.writer (some v) fun x => { h with writer := some x }
  | "time" => once h.time (num? v) fun x => { h with time := some x }
  | "mtime" =>
    once h.mtime (if v == "none" then some none else (pair? v).map some)
      fun x => { h with mtime := some x }
  | "place" => once h.place (some v) fun x => { h with place := some x }
  | "digest" => once h.digest (some v) fun x => { h with digest := some x }
  | "tab" => once h.tab (pair? v) fun x => { h with tab := some x }
  | "cursor" => once h.cursor (pair? v) fun x => { h with cursor := some x }
  | "view" =>
    let some (hidden, crlf) := pair? v | throw "a bad `view`"
    unless hidden ≤ 1 && crlf ≤ 1 do throw "a bad `view`"
    once h.view (some (hidden == 1, crlf == 1)) fun x => { h with view := some x }
  | "bytes" => once h.bytes (num? v) fun x => { h with bytes := some x }
  | _ => return h  -- a key of a later IDEiL

/-- The copy in the bytes `raw` (module doc), or why it is refused. -/
def decode (raw : ByteArray) : Except String Backup := do
  if raw.size > maxHeaderBytes + maxTextBytes then throw "larger than a recovery copy can be"
  let some e := headerEnd? raw maxHeaderBytes | throw "no header"
  let some head := String.fromUTF8? (raw.extract 0 e) | throw "a header that is not UTF-8"
  let ls := (head.splitOn "\n").toArray
  if ls[0]? != some magic then throw "not a recovery copy (the first line)"
  let h ← (ls.extract 1 ls.size).foldlM readLine {}
  let some kind := h.kind | throw "no `kind`"
  let some n := h.bytes | throw "no `bytes`"
  let body := raw.extract (e + 2) raw.size
  if body.size != n then throw s!"{body.size} bytes of text, the header says {n}"
  if n > maxTextBytes then throw "a text larger than a recovery copy can be"
  let some text := String.fromUTF8? body | throw "a text that is not UTF-8"
  if h.view.any (·.1) && !(text.endsWith "\n" || text.endsWith "\r") then
    throw "a hidden line end without a final newline"
  let (group, index) := h.tab.getD (0, 0)
  let (line, col) := h.cursor.getD (0, 0)
  let b : Backup := { kind, path := h.path.getD "", root := h.root.getD "",
                      writer := h.writer.getD "", time := h.time.getD 0,
                      mtime := h.mtime.getD none, place := h.place.map readPlace,
                      digest := h.digest.filter Ideil.Core.TextOrigin.isDigest,
                      group, index, line, col, view := h.view, text }
  match kind with
  | .file => unless goodAbsPath b.path do throw "a `path` that is not an absolute path"
  | .untitled => unless goodTabName b.path do throw "a `path` that is not a tab name"
  | .scratch => unless b.path.isEmpty do throw "a `path` for the scratchpad"
  unless b.root.isEmpty || goodAbsPath b.root do throw "a `root` that is not an absolute path"
  unless goodWriter b.writer do throw "a bad `writer`"
  unless group ≤ 1 do throw "a bad `tab`"
  return b

/-- The workspace root that the header of a copy names (`""`: none). It reads it from the first
bytes `raw` of the copy. `raw` holds at least the header and the blank line, and the function
examines at most `maxHeaderBytes` of them. Else it gives why the header is refused, as `decode`
refuses it:

* no blank line in the limit;
* not UTF-8;
* not the first line;
* a bad line.

A start reads only this part of a copy of a different workspace. -/
def headerRoot (raw : ByteArray) : Except String String := do
  let some e := headerEnd? raw maxHeaderBytes | throw "no header"
  let some head := String.fromUTF8? (raw.extract 0 e) | throw "a header that is not UTF-8"
  let ls := (head.splitOn "\n").toArray
  if ls[0]? != some magic then throw "not a recovery copy (the first line)"
  let h ← (ls.extract 1 ls.size).foldlM readLine {}
  return h.root.getD ""

/-- The origin of the text of the copy, for the tab that takes the text
(`Ideil.Core.Document.readAt`): its place, with the digest that the copy has. A copy of an
earlier IDEiL names no place. The file of its path was then read or saved with the modification time
`b.mtime`. When the file has that time now (`mtime?`), the place is that of the file now (`at?`),
without its digest. Else nobody can tell the place, and it is
`/`, which workspace trust refuses. A copy with no place and no modification time is of a text that
no file gave. When its path has a file now (`at?`), the text has the place of that file, without its
digest. -/
def readAt? (b : Backup) (mtime? : Option (Nat × Nat)) (at? : Option Ideil.Core.TextOrigin) :
    Option Ideil.Core.TextOrigin :=
  match b.place with
  | some p => some { place := p, digest := b.digest }
  | none => if b.kind != .file then none
    else if b.mtime.isNone || b.mtime == mtime? then at?.map ({ place := ·.place })
    else some { place := "/" }

/-- `decode` of the bytes of a string. -/
def ofText (t : String) : Except String Backup := decode t.toUTF8

end Backup

/-- A copy to restore (`State.applyBackups`), with what the shell found on disk for it. -/
structure RestoreItem where
  /-- The copy. -/
  backup : Backup
  /-- Where IDEiL keeps the copy. -/
  copy : String
  /-- The file of a file copy as it is on disk now (`none`: gone, or not readable as text). -/
  disk : Option String := none
  /-- The modification time of that file now (`none`: gone). -/
  diskMtime : Option (Nat × Nat) := none
  /-- The place at which `disk` was read (`Ideil.Core.Document.readAt`). -/
  diskAt : Option Ideil.Core.TextOrigin := none
  /-- When the copy was written, as the notice tells it (`14:32`, `12 Nov 14:32`). -/
  stamp : String := ""
  /-- True if the copy is in the temporary folder of the user (a restart of the machine empties
  it). -/
  temp : Bool := false
  /-- True if another computer wrote the copy (`Recovery.foreignCopy`): the restore does not take
  it over, so nothing on this computer removes it. -/
  foreign : Bool := false
deriving Repr, BEq, Inhabited

end Ideil.UI
