/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# The words of a line of Lean code

The words that a test for a command (`#eval`, `#cad`) reads. The text is not parsed: a line is cut
at its `--` comment, and split at the characters that cannot continue a name. Where the text of one
line cannot tell, a word is kept, so that a test errs on the side of finding a command.

## Main definitions

* `Ideil.Core.codeOfLine`: a line without its `--` comment.
* `Ideil.Core.codeWords`: the words of a text outside its `--` comments.
-/

namespace Ideil.Core

/-- The line `l` without its `--` comment. The first `--` of the line starts the comment only when
it begins the line or follows white space (no token begins with `--`, so a `--` glued to the text
before it can be part of a token that the text declares, such as `<--`), no `"` comes before it or
after it (a string of this line, or one that began on an earlier line and closes on this one), no
`«` comes before it and no `»` after it (a name in guillemets), no block comment or doc comment
opens before it or with it (a slash and a dash), and no block comment closes after it (a dash and a
slash): in a token, a string, a name or a block comment, `--` starts no comment. Where it cannot
tell, the whole line is kept, so that a test of its words errs on the side of finding a command. -/
def codeOfLine (l : String) : String :=
  let has (s p : String) : Bool := (s.splitOn p).length > 1
  match l.splitOn "--" with
  | before :: after :: rest =>
    let tail := "--".intercalate (after :: rest)
    if before.toList.getLast?.any (!·.isWhitespace) || before.contains '"' || tail.contains '"' ||
        before.contains '«' || tail.contains '»' || has (before ++ "-") "/-" || has tail "-/" then l
    else before
  | _ => l

/-- True if `c` can continue a name: a letter, a digit, `_`, `'`, `!`, `?`, a subscript or
the `.` between the parts of a name (`Lean.isIdRest`). -/
def continuesName (c : Char) : Bool :=
  Lean.isIdRest c || c == '.'

/-- The code of `text` (each line without its `--` comment, `codeOfLine`), with every character
that cannot continue a name (`continuesName`) but `#` made a space, and a space before each `#`. -/
def codeSpaced (text : String) : String :=
  let code := "\n".intercalate (text.splitOn "\n" |>.map codeOfLine)
  code.foldl (init := "") fun acc c =>
    if c == '#' then acc ++ " #" else acc.push (if continuesName c then c else ' ')

/-- The words of `text` outside its `--` comments (`codeOfLine`): a word ends at every character
that cannot continue a name (`continuesName`), and a `#` always begins one. So
`set_option maxRecDepth 600 in#cad part`, `/- note -/#cad part` and `#cad«part»` each have the
word `#cad`. A word inside a string literal or a block comment is a word too, so a test of the
words for a command errs on the side of finding it. -/
def codeWords (text : String) : List String :=
  (codeSpaced text).splitOn " " |>.filter (!·.isEmpty)

end Ideil.Core
