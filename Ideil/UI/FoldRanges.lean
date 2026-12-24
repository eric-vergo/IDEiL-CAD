/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Lang.Scan
import Ideil.UI.Nav

/-!
# The ranges that a file can fold

A range is a head line and the last line that goes away when it is closed (`FoldRanges.Range`).
They are those of VS Code:

* **indentation**: a line with lines below it that are indented more. The range ends at the last of
  these that is not blank;
* **a block comment** of Lean over more than one line (`/- … -/`, `/-- … -/`, `/-! … -/`);
* **a namespace, section or `mutual` block** of Lean, from the outline of the file (`UISymbol`);
* **a heading of Markdown**, up to the next heading of the same or a higher level.

`ranges` reads the whole text once. It runs when the user folds, not on each frame. `startsAt`
answers for one line whether a range starts there, from that line and the next ones only. The gutter
asks it for the line under the pointer.
-/

namespace Ideil.UI.FoldRanges

open Ideil.Core

/-- A head line and the last line of its range. -/
abbrev Range := Nat × Nat

/-- The width of a tab character for the indentation, as in VS Code by default. -/
def tabWidth : Nat := 4

/-- The columns of blank at the start of `line`, or `none` for a blank line. -/
def indent? (line : String) : Option Nat := Id.run do
  let mut n := 0
  let mut i := 0
  let stop := line.utf8ByteSize
  while h : i < stop do
    match line.getUTF8Byte ⟨i⟩ h with
    | 32 => n := n + 1
    | 9 => n := n + tabWidth - n % tabWidth
    | 13 => pure ()
    | _ => return some n
    i := i + 1
  return none

/-- The level of a Markdown heading (`#` to `######` and a blank), or `none`. -/
def heading? (line : String) : Option Nat :=
  let hs := line.takeWhile (· == '#')
  let n := hs.toString.length
  if 1 ≤ n && n ≤ 6 && (line.length == n || (line.drop n).toString.startsWith " ") then some n
  else none

/-- True if a block comment opens at the start of `line` and does not close on it. -/
def opensComment (line : String) : Bool :=
  let t := line.trimAsciiStart.toString
  t.startsWith "/-" && ((t.drop 2).toString.splitOn "-/").length == 1

/-- The lines read after a line to find the next one that is not blank. -/
def lookahead : Nat := 200

/-- True if a range starts at line `l` of `lines` (see the module docstring). -/
def startsAt (lang : Ideil.Lang.Lang) (lines : Array String) (symbols : Array UISymbol)
    (l : Nat) : Bool := Id.run do
  let some line := lines[l]? | return false
  let some n := indent? line | return false
  if lang == .markdown then
    if (heading? line).isSome then
      return l + 1 < lines.size && ((lines[l + 1]?.bind heading?).isNone)
  if lang == .lean then
    if opensComment line then return l + 1 < lines.size
    if n == 0 && symbols.any fun x => x.kind != "declaration" && x.range.1.line == l &&
        l < x.range.2.line then return true
  for i in [l + 1:min lines.size (l + 1 + lookahead)] do
    if let some m := indent? lines[i]! then return n < m
  return false

/-- The ranges of `lines`, sorted by head. Two ranges are apart, or one is inside the other. At most
one range starts at a line: the longest. -/
def ranges (lang : Ideil.Lang.Lang) (lines : Array String) (symbols : Array UISymbol) :
    Array Range := Id.run do
  let n := lines.size
  -- the last line of the range at each head, 0 for none
  let mut ends : Array Nat := Array.replicate n 0
  -- indentation, from the end up: the open regions as (indentation, the first line of it)
  let mut stack : Array (Nat × Nat) := #[]
  -- `lastIn[i]`: the last line, not blank, of the region that starts at line `i`
  let mut lastIn : Array Nat := Array.replicate n 0
  for k in [0:n] do
    let i := n - 1 - k
    let some d := indent? lines[i]! | continue
    let mut last := i
    while !stack.isEmpty && stack.back!.1 > d do
      last := max last lastIn[stack.back!.2]!
      stack := stack.pop
    if last > i then ends := ends.set! i last
    -- a region of the same indentation goes on below
    if !stack.isEmpty && stack.back!.1 == d then
      lastIn := lastIn.set! i (max last lastIn[stack.back!.2]!)
      stack := stack.pop
    else lastIn := lastIn.set! i last
    stack := stack.push (d, i)
  if lang == .lean then
    let mut l := 0
    while l < n do
      if opensComment lines[l]! then
        let mut depth := 0
        let mut e := l
        for j in [l:n] do
          let parts := lines[j]!.splitOn "-/"
          depth := depth + ((lines[j]!.splitOn "/-").length - 1)
          e := j
          if depth < parts.length then break
          depth := depth - (parts.length - 1)
        if e > l then ends := ends.set! l e
        l := e + 1
      else l := l + 1
    for x in symbols do
      if x.kind != "declaration" && x.range.1.line < x.range.2.line && x.range.2.line < n then
        ends := ends.modify x.range.1.line (max · x.range.2.line)
  if lang == .markdown then
    -- the headings still open, from the end up, are those of a higher or the same level
    let mut heads : Array (Nat × Nat) := #[]
    for h : l in [0:n] do
      if let some v := heading? lines[l] then heads := heads.push (l, v)
    for h : i in [0:heads.size] do
      let (l, v) := heads[i]
      let stop := ((heads.extract (i + 1) heads.size).find? (·.2 ≤ v)).map (·.1) |>.getD n
      let mut e := stop - 1
      while e > l && (indent? lines[e]!).isNone do e := e - 1
      if e > l then ends := ends.set! l e
  -- a range that crosses the end of the one around it is dropped
  let mut out : Array Range := #[]
  let mut open_ : Array Nat := #[]
  for l in [0:n] do
    while !open_.isEmpty && open_.back! < l do open_ := open_.pop
    let e := ends[l]!
    if e > l && (open_.isEmpty || e ≤ open_.back!) then
      out := out.push (l, e)
      open_ := open_.push e
  return out

/-- The ranges of `rs` around line `l` (a head counts), the innermost last. -/
def around (rs : Array Range) (l : Nat) : Array Range := rs.filter fun (h, e) => h ≤ l && l ≤ e

end Ideil.UI.FoldRanges
