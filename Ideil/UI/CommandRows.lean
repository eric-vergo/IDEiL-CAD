/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.LineDiff
import Ideil.UI.OutlineLean

/-!
# The commands of a Lean file as rows

`CommandRows.scan lines` cuts the text of a Lean file into rows, one after the other, without an
engine. Each line is in exactly one row, so nothing of the file is outside the rows:

* a declaration has a row of its own, from its doc comment or its first attribute on. A comment
  directly above it, after a blank line, goes with it;
* a command that starts with `#` (such as `#cad part`) has a row of its own;
* commands that set up the file (`import`, `open`, `namespace`, `end`, `set_option`, a module
  docstring `/-! … -/` and others) that follow one another share one row;
* the lines after a command, up to the next one, belong to it.

The scanner reads a command where `Outline.leanSymbols` reads one: as the first word of a line,
outside comments and strings. Declarations and `#` commands can be indented. The other commands
start at column 0.

`CommandRows.rescan` brings the rows up to an edit. It reads from the row above the edit to the
first row after the edit whose start did not change, not the whole file.
-/

namespace Ideil.UI.CommandRows

open Ideil.Core
open Ideil.UI.Outline.LeanScan

/-- What a row holds. -/
inductive Kind where
  /-- A declaration. -/
  | decl
  /-- A command that starts with `#`. -/
  | hash
  /-- Commands that set up the file, or text before the first command. -/
  | setup
deriving Repr, BEq, DecidableEq, Inhabited

/-- A row as the text gives it: the lines `[first, last]` and what starts them. -/
structure Found where
  /-- The first line. -/
  first : Nat
  /-- The last line, with the blank lines before the next row. -/
  last : Nat
  /-- The line of the word that starts the command, after its comments and attributes. -/
  head : Nat
  /-- What the row holds. -/
  kind : Kind
  /-- The word that starts the command (`def`, `#cad`, `import`). -/
  word : String
  /-- The declared name as written, the rest of the line of a `#` command, or the words of the
  commands of a setup row. It is empty for a declaration without a name. -/
  name : String
  /-- True if the code of the row has the word `sorry`. -/
  hasSorry : Bool := false
  /-- True if the first line starts outside comments and strings, so that a scan can start there. -/
  clean : Bool := true
deriving Repr, BEq, Inhabited

/-- What one line is to the scanner. -/
inductive LineKind where
  /-- A line that starts no command. -/
  | inside
  /-- A blank line. -/
  | blank
  /-- A line that has only a comment, from its start on. -/
  | comment
  /-- A line that starts with a doc comment, an attribute, a modifier or a scope (`open Nat in`),
  and has no command word. -/
  | lead
  /-- A line that starts a command. -/
  | command (kind : Kind) (word name : String)
deriving Repr, BEq, Inhabited

/-- The commands that set up a file, besides those of `Outline.LeanScan.otherCommands`. -/
def setupWords : Array String := #["namespace", "section", "end", "mutual", "register_option",
  "register_simp_attr", "simproc", "dsimproc", "run_meta", "library_note", "unseal",
  "assert_not_exists"]

/-- The rest of `s` from byte `i`, without a comment at its end and without blanks around it. -/
private def restOf (s : String) (i : Nat) : String :=
  let r := extract s i s.utf8ByteSize
  ((r.splitOn "--").headD r).trimAscii.toString

/-- The commands that can stand before another one with `in`. -/
def scopeWords : Array String := #["open", "set_option", "omit", "include", "variable", "attribute",
  "unseal"]

/-- The byte after the word `in` of the scope command in line `s` whose words start at byte `i`
(`open Nat in`), or `none` when the line has none. -/
private def afterIn? (s : String) (i : Nat) : Option Nat := Id.run do
  let n := s.utf8ByteSize
  let mut j := i
  let mut quoted := false
  while j < n do
    let b := byteAt s j
    if quoted then
      quoted := b != 34
      j := j + 1
    else if b == 34 then
      quoted := true
      j := j + 1
    else if b == 45 && byteAt s (j + 1) == 45 then return none
    else if b == 105 && byteAt s (j + 1) == 110 && j > 0 && isWsB (byteAt s (j - 1)) &&
        (j + 2 ≥ n || isWsB (byteAt s (j + 2))) then return some (j + 2)
    else j := j + 1
  return none

/-- What line `s` is when the scanner enters it in `mode`, and the mode at its end. -/
def classify (s : String) (mode : Mode) : LineKind × Mode := Id.run do
  let n := s.utf8ByteSize
  let mut mode := mode
  let mut i := 0
  let mut lead := false
  let mut comment := false
  -- a line that starts in a string continues code; one that starts in a comment continues it
  match mode with
  | .str | .raw _ => return (.inside, (scanRest s n 0 mode 0).1)
  | _ => pure ()
  let from_ := mode != .normal
  while i < n do
    match mode with
    | .block d =>
      let (j, d') := scanBlock s n i d
      mode := if d' == 0 then .normal else .block d'
      i := j
    | .str | .raw _ => return (.inside, (scanRest s n i mode 0).1)
    | .normal =>
      let b := byteAt s i
      let b1 := byteAt s (i + 1)
      if isWsB b then i := i + 1
      else if b == 45 && b1 == 45 then comment := true; i := n
      else if b == 47 && b1 == 45 then
        let b2 := byteAt s (i + 2)
        if b2 == 33 then
          return (.command .setup "/-!" "", (scanRest s n i .normal 0).1)
        if b2 == 45 && byteAt s (i + 3) != 47 then lead := true else comment := true
        mode := .block 1
        i := i + 2
      else if b == 64 && b1 == 91 then
        lead := true
        let mut j := i + 2
        let mut d := 1
        while j < n && d > 0 do
          let c := byteAt s j
          if c == 91 then d := d + 1 else if c == 93 then d := d - 1
          j := j + 1
        i := j
      else
        let done := (scanRest s n i .normal 0).1
        if b == 35 && isAsciiIdFirst b1 then
          let mut j := i + 1
          while j < n && isAsciiIdRest (byteAt s j) do j := j + 1
          return (.command .hash (extract s i j) (restOf s j), done)
        if !isAsciiIdFirst b then return (.inside, done)
        let (w, we) := wordAt s i
        if Ideil.Lang.LeanDecl.modifiers.contains w then
          lead := true
          i := we
        else if Ideil.Lang.LeanDecl.declKeywords.contains w then
          let mut j := skipWs s we
          if w == "class" && (wordAt s j).1 == "inductive" then j := skipWs s (wordAt s j).2
          let name := if w != "example" && idStartAt s j then extract s j (nameEnd s j).1 else ""
          return (.command .decl w name, done)
        else if let some j := (if (i == 0 || lead) && scopeWords.contains w then afterIn? s we
            else none) then
          -- `open Nat in` belongs to the command after it, on this line or on the next
          lead := true
          i := j
        else if (i == 0 || lead) && (setupWords.contains w || otherCommands.contains w) then
          return (.command .setup w "", done)
        else return (.inside, done)
  let kind := if lead then .lead else if comment then .comment
    else if from_ then .inside else .blank
  return (kind, mode)

/-- True if line `s` has the word `sorry` before a line comment. -/
def saysSorry (s : String) : Bool :=
  let parts := s.splitOn "sorry"
  parts.length > 1 && Id.run do
    let mut before := ""
    let mut ps := parts
    for _ in [0:parts.length] do
      match ps with
      | a :: b :: rest =>
        before := before ++ a
        if (before.splitOn "--").length > 1 then return false
        let l := a.toList.getLast?
        let r := b.toList.head?
        let part (c? : Option Char) : Bool := c?.any fun c => c.isAlphanum || c == '_' || c == '.'
        if !part l && !part r then return true
        before := before ++ "sorry"
        ps := b :: rest
      | _ => return false
    return false

/-- The state of a scan between two lines. -/
structure Scan where
  /-- The rows found, the last one still open at its end. -/
  out : Array Found := #[]
  /-- The mode of the lexer. -/
  mode : Mode := .normal
  /-- The first line of a doc comment, an attribute or a comment that the next command takes. -/
  pend : Option Nat := none
  /-- True if the line `pend` starts outside comments (`Found.clean`). -/
  pendClean : Bool := true
  /-- True if `pend` comes from comments only, which a blank line ends. -/
  loose : Bool := false
  /-- True if the last line was blank, or there was none. -/
  afterBlank : Bool := true
deriving Inhabited

/-- The scan after line `l`, whose text is `s`. The end of the last row is not set. -/
def Scan.step (c : Scan) (l : Nat) (s : String) : Scan :=
  let inCode := c.mode == .normal
  let (k, mode) := classify s c.mode
  match k with
  | .blank =>
    { c with mode, afterBlank := true, pend := if c.loose then none else c.pend, loose := false }
  | .comment =>
    { c with mode, afterBlank := false,
             pend := c.pend <|> (if c.afterBlank then some l else none),
             pendClean := if c.pend.isSome then c.pendClean else inCode,
             loose := c.loose || (c.pend.isNone && c.afterBlank) }
  | .lead =>
    { c with mode, afterBlank := false, pend := c.pend <|> some l, loose := false,
             pendClean := if c.pend.isSome then c.pendClean else inCode }
  | .inside =>
    -- the lines of a comment or of an attribute that goes on
    if c.pend.isSome && (!inCode || !c.loose) then { c with mode, afterBlank := false } else
    let sorry_ := inCode && saysSorry s
    { c with mode, afterBlank := false, pend := none, loose := false,
             out := if sorry_ then c.out.modify (c.out.size - 1) ({ · with hasSorry := true })
               else c.out }
  | .command kind word name =>
    let first := c.pend.getD l
    let clean := if c.pend.isSome then c.pendClean else inCode
    let c := { c with mode, afterBlank := false, pend := none, loose := false }
    let hasSorry := saysSorry s
    let new : Found := { first, last := l, head := l, kind, word, name, hasSorry, clean }
    if kind != .setup then { c with out := c.out.push new } else
    let new := { new with name := if word == "/-!" then "" else word, hasSorry := false }
    match c.out.back? with
    | some p =>
      if p.kind != .setup then { c with out := c.out.push new } else
      -- one row for commands that set up the file, named by their words
      let has := new.name.isEmpty || (p.name.splitOn ", ").contains word
      let all := if has then p.name else if p.name.isEmpty then word else s!"{p.name}, {word}"
      { c with out := c.out.set! (c.out.size - 1) { p with name := all } }
    | none => { c with out := c.out.push new }

/-- The rows `rs` with their ends set: each goes to the line before the next, and the last one to
line `last`. The first starts at line `first`. -/
def close (rs : Array Found) (first last : Nat) : Array Found :=
  rs.mapIdx fun i r =>
    { r with first := if i == 0 then first else r.first,
             last := match rs[i + 1]? with | some q => q.first - 1 | none => last }

/-- The rows of the text `lines`. There is at least one, they follow one another, the first starts
at line 0 and the last ends at the last line. -/
def scan (lines : Array String) : Array Found := Id.run do
  let mut c : Scan := {}
  for h : l in [0:lines.size] do c := c.step l lines[l]
  let rows := if c.out.isEmpty then
      #[{ first := 0, last := 0, head := 0, kind := .setup, word := "", name := "" }]
    else c.out
  return close rows 0 (lines.size - 1)

/-- The rows of `lines` from `old`, the rows of the text before an edit that `diff` describes
(`oldSize` lines before it). The result is that of `scan lines`. It also gives how many rows at the
start and at the end are those of `old` (moved by the change of the number of lines). -/
def rescan (old : Array Found) (oldSize : Nat) (lines : Array String) (diff : LineDiff) :
    Array Found × Nat × Nat := Id.run do
  let n := lines.size
  -- the rows before the edit that it cannot change: a comment above a command, and a setup row
  -- next to another one, look one row back
  let mut at_ := 0
  while at_ < old.size && (old[at_]!).first ≤ diff.pre do at_ := at_ + 1
  let mut keep := at_ - min at_ 2
  while keep > 0 && !old[keep]!.clean do keep := keep - 1
  let from_ := if keep == 0 then 0 else (old[keep]!).first
  let mut c : Scan := {}
  -- the first row after the edit that starts where it did
  let mut j := at_
  let tailFrom := n - diff.suf
  for l in [from_:n] do
    let before := c.out.size
    c := c.step l lines[l]!
    if c.out.size > before then
      let r := c.out.back!
      if r.first ≥ tailFrom then
        let was := r.first + oldSize - n
        while j < old.size && (old[j]!).first < was do j := j + 1
        if let some o := old[j]? then
          if before > 0 && o.first == was && o.head + n == r.head + oldSize &&
              o.word == r.word && o.clean == r.clean && r.first ≥ tailFrom &&
              (o.kind != .setup || c.out[before - 1]!.kind != .setup) then
            let tail := (old.extract j old.size).map fun o =>
              { o with first := o.first + n - oldSize, last := o.last + n - oldSize,
                       head := o.head + n - oldSize }
            let mid := close (c.out.extract 0 before) from_ (r.first - 1)
            return (old.extract 0 keep ++ mid ++ tail, keep, tail.size)
  if c.out.isEmpty then return (scan lines, 0, 0)
  return (old.extract 0 keep ++ close c.out from_ (n - 1), keep, 0)

end Ideil.UI.CommandRows
