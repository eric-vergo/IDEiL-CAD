/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Scene.Color
import Ideil.UI.State.Nav

/-!
# The colors of bodies in the text of a document

The colors of the bodies of a part stand after the term of its command:

```
#cad cube where "cube.inside" := "red", "cube.outside" := "blue"
```

`Ideil.UI.Cad.colorEdit` reads that clause at the end of the term and gives the one change that sets
or removes the color of a body. Nothing else of the document changes: the other entries, the line
breaks and the comments stay. A clause in another form than names and colors in quotes is not
changed, and the words say so.

## Main definitions

* `Ideil.UI.Cad.ColorClause.read`: the clause at a place of a text.
* `Ideil.UI.Cad.colorEdit`: the change for one body.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

open Ideil.Core

/-- An entry of a clause: `"name" := "color"`. -/
structure ColorEntry where
  /-- The name. -/
  name : String
  /-- The start of the name in the text. -/
  start : Pos
  /-- The start of the color. -/
  value : Pos
  /-- The end of the color. -/
  stop : Pos
  deriving Repr, BEq, Inhabited

/-- The clause with the colors of a command. -/
structure ColorClause where
  /-- The start of its word `where`. -/
  start : Pos
  /-- Its entries. -/
  entries : Array ColorEntry
  deriving Repr, BEq, Inhabited

namespace ColorClause

/-- Why a clause is not changed. -/
def unreadText : String :=
  "The colors after this #cad command are written in a way that this command does not read: change \
  them in the text"

/-- The most lines that a clause can have. -/
def linesMax : Nat := 4096

/-- The first place at or after `p` that is neither blank nor in a line comment; `none` at the end
of the lines `ls`, the first of which is the line `base`. -/
private def skip (ls : Array (Array Char)) (base : Nat) (p : Pos) : Option Pos := Id.run do
  let mut p := p
  for _ in [0:ls.size + 1] do
    let some l := ls[p.line - base]? | return none
    let mut c := p.col
    while c < l.size && l[c]!.isWhitespace do c := c + 1
    if c < l.size && !(l[c]! == '-' && l[c + 1]? == some '-') then return some ⟨p.line, c⟩
    p := ⟨p.line + 1, 0⟩
  return none

/-- The value of the string literal that starts at the column `c` of the line `l`, and the column
after it; `none` for another text, one over more lines, and an escape that Lean's own printing of a
name does not use. -/
private def string? (l : Array Char) (c : Nat) : Option (String × Nat) := Id.run do
  if l[c]? != some '"' then return none
  let mut i := c + 1
  let mut out := ""
  for _ in [0:l.size] do
    match l[i]? with
    | none => return none
    | some '"' => return some (out, i + 1)
    | some '\\' =>
      match l[i + 1]? with
      | some '"' => out := out.push '"'
      | some '\\' => out := out.push '\\'
      | some 'n' => out := out.push '\n'
      | some 't' => out := out.push '\t'
      | _ => return none
      i := i + 2
    | some ch =>
      out := out.push ch
      i := i + 1
  return none

/-- The clause that starts after the place `p` of `lines`, `none` when there is none there. It
throws when the text there is a clause that it does not read. -/
def read (lines : Array String) (p : Pos) : Except String (Option ColorClause) := do
  let base := p.line
  let ls := (lines.extract base (base + linesMax)).map (·.toList.toArray)
  let text (q : Pos) (t : String) : Bool :=
    let l := ls.getD (q.line - base) #[]
    l.extract q.col (q.col + t.length) == t.toList.toArray
  let some at_ := skip ls base p | return none
  -- (a longer word that starts like this one belongs to the next command)
  let after? := (ls.getD (at_.line - base) #[])[at_.col + 5]?
  let longer := after?.any fun c => c.isAlphanum || "_'!?.".contains c || c.val > 127
  if !text at_ "where" || longer then return none
  let start := at_
  let next (q : Pos) : Except String Pos := match skip ls base q with
    | some r => return r
    | none => throw unreadText
  let str (q : Pos) : Except String (String × Pos) :=
    match string? (ls.getD (q.line - base) #[]) q.col with
    | some (t, c) => return (t, ⟨q.line, c⟩)
    | none => throw unreadText
  let mut q ← next ⟨at_.line, at_.col + 5⟩
  let mut entries := #[]
  for _ in [0:linesMax] do
    let (name, afterName) ← str q
    let sign ← next afterName
    unless text sign ":=" do throw unreadText
    let value ← next ⟨sign.line, sign.col + 2⟩
    let (_, stop) ← str value
    entries := entries.push { name, start := q, value, stop }
    match skip ls base stop with
    | some r => if text r "," then q ← next ⟨r.line, r.col + 1⟩ else return some { start, entries }
    | none => return some { start, entries }
  throw unreadText

end ColorClause

/-- `t` as a string literal of Lean on one line. -/
def quoted (t : String) : String :=
  "\"" ++ t.foldl (fun out c => match c with
    | '"' => out ++ "\\\""
    | '\\' => out ++ "\\\\"
    | '\n' => out ++ "\\n"
    | '\t' => out ++ "\\t"
    | c => out.push c) "" ++ "\""

/-- The text of `lines` from `a` to `b`. -/
private def between (lines : Array String) (a b : Pos) : String :=
  let line (i : Nat) : String :=
    let l := lines.getD i ""
    let l := if i == b.line then (l.take b.col).toString else l
    if i == a.line then (l.drop a.col).toString else l
  "\n".intercalate ((List.range' a.line (b.line + 1 - a.line)).map line)

/-- `lines` with the text from `a` to `b` replaced by `text`. -/
private def replaced (lines : Array String) (a b : Pos) (text : String) : Array String :=
  let all := ((lines.getD a.line "").take a.col).toString ++ text ++
    ((lines.getD b.line "").drop b.col).toString
  lines.extract 0 a.line ++ (all.splitOn "\n").toArray ++ lines.extract (b.line + 1) lines.size

/-- The change of `colorEdit` for one body: the text to replace and the new text; `none` when
nothing changes. -/
private def colorStep (lines : Array String) (stop : Pos) (name : String) (color? : Option String) :
    Except String (Option (Pos × Pos × String)) := do
  let clause? ← ColorClause.read lines stop
  let entries := (clause?.map (·.entries)).getD #[]
  match entries.findIdx? (·.name == name), color? with
  | none, none => return none
  | some i, some color => return some (entries[i]!.value, entries[i]!.stop, quoted color)
  | none, some color =>
    let text := s!"{quoted name} := {quoted color}"
    let (at_, lead, wrapped) : Pos × String × String := match entries.back? with
      | some e => (e.stop, ", ", ",\n    ")
      | none => (stop, " where ", "\n  where ")
    let width := (lines.getD at_.line "").length + lead.length + text.length
    return some (at_, at_, (if width ≤ 100 then lead else wrapped) ++ text)
  | some i, none =>
    let some c := clause? | return none
    let e := entries[i]!
    -- the only entry goes with its word, the first with the comma after it, another with that
    -- before
    if entries.size == 1 then
      let blank := (between lines stop c.start).all (·.isWhitespace)
      return some (if blank then stop else c.start, e.stop, "")
    if i == 0 then return some (e.start, entries[1]!.start, "")
    return some (entries[i - 1]!.stop, e.stop, "")

/-- The one change that gives the bodies `names` the color `color?`, a word or `#` and six digits,
or their default ones (`none`), in the command whose term ends at `stop` of `lines`. It is `none`
when the text says so already. -/
def colorEdit (lines : Array String) (stop : Pos) (names : Array String) (color? : Option String) :
    Except String (Option UITextEdit) := do
  let last (lines : Array String) : Except String Pos := do
    return ((← ColorClause.read lines stop).bind (·.entries.back?)).elim stop (·.stop)
  let mut now := lines
  for name in names do
    if let some (a, b, text) ← colorStep now stop name color? then now := replaced now a b text
  let old ← last lines
  let newText := between now stop (← last now)
  if between lines stop old == newText then return none
  return some { start := stop, stop := old, newText }

end Ideil.UI.Cad
