/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Core.CaseFold
import Ideil.Core.Hex
import Ideil.Core.Ident
/-!
# Regular expressions without backtracking

The find bar and the project search use this engine when the `.*` toggle is on. It is a Thompson NFA
that runs as a Pike VM. It reads each position of the line one time for each live state. Thus, the
time is `O(line length × pattern size)` for each pattern, with no catastrophic cases such as
`(a*)*b`. Matches are leftmost. Among those, they follow the preference order of JavaScript (greedy
or lazy quantifiers, the first alternative first). Thus, the results agree with those of VS Code for
the syntax below. Columns are codepoint indices, as in `Pos`.

## Syntax (the JavaScript subset that users of VS Code type)

Each item gives a form and its meaning:

* `x`: a literal character (any character other than `\ . [ ] ( ) | * + ? { ^ $`)
* `.`: any character
* `[abc]` `[a-z]` `[^…]`: a class, a range, a negated class (`[]` matches nothing, `[^]` all)
* `\d \w \s` / `\D \W \S`: digit, word `[A-Za-z0-9_]`, white space / negations (in classes too)
* `\b \B`: a word boundary (`\w` against non-`\w`) / not one
* `^ $`: the start / end of the line
* `(…)` `(?:…)`: a capturing group (`$1` … in the replacement) / a non-capturing one
* `a|b`: alternation
* `* + ? {m} {m,} {m,n}`: repetition, greedy. Followed by `?`, lazy (`{m,n}` up to 1000)
* `\t \n \r \f \v \0 \xHH \uHHHH \u{H…}`: escapes. `\` before punctuation is that character

The engine does not support these forms, and reports them as errors. They are backreferences `\1`,
lookaround `(?=` `(?!` `(?<=` `(?<!`, named groups, `\p{…}` and other letter escapes. A `{` that
does not start a valid repetition is a literal, as in JavaScript.

A case-insensitive match compares simple case folds (`foldCase`, generated in `CaseFold`). These
include each character that Unicode folds to one other character, in all scripts. There is no `ß` to
`ss`, and no Turkic `İ`.

A whole-word search puts the pattern between two edge tests (`wordEdgeL`, `wordEdgeR`). They use
`isIdentChar`, the one test for Lean identifiers in the code base. A match must not continue an
identifier on either side. This rule does not apply on a side where the match itself starts (or
ends) with a character that is not an identifier character. VS Code does the same.

The search of each line has a step limit (`stepBudget` VM steps). If not, a pattern such as `a*x|a`
on a very long line of `a` characters scans again in quadratic time between its many short matches.
Past the limit, the search stops with the matches found up to that point and tells this (the flag of
`scan` and of `findAll`). Thus, a caller can tell the user that it is possible that some matches are
not shown.
-/

namespace Ideil.Core

/-- The simple case fold (`Ideil.Core.CaseFold.simpleFold`: the one-to-one folding of Unicode, which
does not depend on the locale). A character without a fold is returned unchanged. -/
def foldCase (c : Char) : Char := CaseFold.simpleFold c

/-- True if `c` is a capital as smart case counts it. That is a character that `foldCase` changes
and that is not a lowercase letter. `CaseFold.foldsLowercase` holds the lowercase letters that the
fold changes. Examples are final sigma `ς`, long s `ſ`, the Greek symbol variants `ϐ`, `ϑ`, `ϕ`, …
and the small Cherokee letters. They fold to a different lowercase letter or to a capital.

Thus, a query of lowercase letters is always case-insensitive, as the smart case of ripgrep does
(Find in Files of VS Code). A character without a fold (the mathematical alphabets `𝔸`, `ℝ`, `İ`,
`ı`, `ß`) has no case here. It never makes a query case-sensitive, and it is always matched exactly.
-/
def isCapital (c : Char) : Bool := foldCase c != c && !CaseFold.foldsLowercase c

namespace Regex

/-- Zero-width tests. -/
inductive Assert
  /-- `^`: the start of the line. -/
  | bol
  /-- `$`: the end of the line. -/
  | eol
  /-- `\b`. -/
  | wordB
  /-- `\B`. -/
  | notWordB
  /-- Whole word, the match's start (`wordEdgeL`). -/
  | edgeL
  /-- Whole word, the match's end (`wordEdgeR`). -/
  | edgeR
deriving Repr, BEq, Inhabited

/-- One member of a character class. -/
inductive ClassItem
  /-- The codepoints `lo` to `hi`. -/
  | range (lo hi : Nat)
  /-- `\d` (`neg`: `\D`). -/
  | digit (neg : Bool)
  /-- `\w` (`neg`: `\W`). -/
  | word (neg : Bool)
  /-- `\s` (`neg`: `\S`). -/
  | space (neg : Bool)
deriving Repr, BEq, Inhabited

/-- The parsed pattern. -/
inductive Node
  /-- The empty pattern. It matches without consuming characters. -/
  | empty
  /-- A literal character. -/
  | char (c : Char)
  /-- `.`: any character. -/
  | any
  /-- A character class. `neg` negates it. -/
  | cls (items : Array ClassItem) (neg : Bool)
  /-- A zero-width test. -/
  | assert (a : Assert)
  /-- A group. `some k` captures it as group `k`. -/
  | group (idx : Option Nat) (n : Node)
  /-- Concatenation: the nodes in order. -/
  | cat (ns : Array Node)
  /-- Alternation: the first alternative is preferred. -/
  | alt (ns : Array Node)
  /-- The repetition of `n` between `min` and `max` times (`none`: no limit). If `greedy` is false,
  this is the lazy form. -/
  | rep (n : Node) (min : Nat) (max : Option Nat) (greedy : Bool)
deriving Repr, Inhabited

/-- A VM instruction. -/
inductive Inst
  /-- Consume the character `c`. -/
  | char (c : Char)
  /-- Consume any character. -/
  | any
  /-- Consume a character that is in the class (`neg`: not in it). -/
  | cls (items : Array ClassItem) (neg : Bool)
  /-- Fork: `x` is preferred over `y`. -/
  | split (x y : Nat)
  /-- Jump to instruction `x`. -/
  | jmp (x : Nat)
  /-- Record the position in capture slot `k`. -/
  | save (k : Nat)
  /-- A zero-width test. The thread stops when the test fails. -/
  | assert (a : Assert)
  /-- The match is complete. -/
  | done
deriving Repr, Inhabited

end Regex

/-- A compiled pattern. -/
structure Regex where
  /-- The source text. -/
  src : String
  /-- The compiled instructions. The execution starts at 0. -/
  prog : Array Regex.Inst
  /-- The number of capturing groups. -/
  ngroups : Nat
  /-- True if letters are compared as written (if not, both sides are folded with `foldCase`). -/
  caseSensitive : Bool
  /-- A run of characters that each match contains (folded unless `caseSensitive`). The search skips
  a line without it, and does not run the VM. -/
  lit : Array Char := #[]
deriving Inhabited

namespace Regex

/-- One match. It has its codepoint columns and the text of each group. Index 0 is the whole match,
and `none` means that the group did not take part. -/
structure Match where
  /-- The 0-based codepoint column where the match starts. -/
  start : Nat
  /-- The 0-based codepoint column directly after the match (exclusive). -/
  stop : Nat
  /-- The text of each group. Index 0 is the whole match. -/
  groups : Array (Option String)
deriving Repr, BEq, Inhabited

/-- Largest count in `{m,n}`. -/
def maxRepeat : Nat := 1000

/-- Largest compiled program (instructions). -/
def maxProg : Nat := 50000

/-- The number of VM steps permitted for each line before the search stops on the rest of the line.
-/
def stepBudget : Nat := 2000000

/-! ## Character tests -/

/-- True if `c` matches `\w`. -/
def isWord (c : Char) : Bool := c.isAlphanum || c == '_'

/-- True if `c` matches `\s`: JavaScript's white space. -/
def isSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0B' || c == '\x0C' ||
  c.val == 0xA0 || c.val == 0x1680 || (c.val ≥ 0x2000 && c.val ≤ 0x200A) || c.val == 0x2028 ||
  c.val == 0x2029 || c.val == 0x202F || c.val == 0x205F || c.val == 0x3000 || c.val == 0xFEFF

/-- True if column `i` of `cs` is the left edge of a whole word. That is the start of the line, a
character before it that is not an identifier character, or a match that starts with one. -/
def wordEdgeL (cs : Array Char) (i : Nat) : Bool :=
  i == 0 || !isIdentChar (cs[i - 1]!) || !(cs[i]?.any isIdentChar)

/-- True if column `i` is the right edge of a whole word. That is the end of the line, a
non-identifier character after, or a match that ends with one. -/
def wordEdgeR (cs : Array Char) (i : Nat) : Bool :=
  i ≥ cs.size || !isIdentChar (cs[i]!) || i == 0 || !isIdentChar (cs[i - 1]!)

private def itemHas (it : ClassItem) (c : Char) : Bool :=
  match it with
  | .range lo hi => lo ≤ c.val.toNat && c.val.toNat ≤ hi
  | .digit neg => c.isDigit != neg
  | .word neg => isWord c != neg
  | .space neg => isSpace c != neg

/-- True if the class `items` (negated when `neg`) contains `c`. The test is case-insensitive unless
`cs` is true. -/
def classHas (items : Array ClassItem) (neg : Bool) (cs : Bool) (c : Char) : Bool :=
  let has (x : Char) := items.any (itemHas · x)
  let r := if cs then has c else CaseFold.anyCaseVariant has c
  r != neg

private def holds (a : Assert) (cs : Array Char) (i : Nat) : Bool :=
  let w (j : Nat) := j < cs.size && isWord cs[j]!
  match a with
  | .bol => i == 0
  | .eol => i ≥ cs.size
  | .wordB => (i > 0 && w (i - 1)) != w i
  | .notWordB => (i > 0 && w (i - 1)) == w i
  | .edgeL => wordEdgeL cs i
  | .edgeR => wordEdgeR cs i

/-! ## Parser -/

private structure PState where
  cs : Array Char
  i : Nat := 0
  ngroups : Nat := 0

private abbrev P := StateT PState (Except String)

private def peek? : P (Option Char) := do
  let s ← get
  return s.cs[s.i]?

private def peekAt? (k : Nat) : P (Option Char) := do
  let s ← get
  return s.cs[s.i + k]?

private def bump : P Unit := modify fun s => { s with i := s.i + 1 }

/-- `n` hex digits as a character (after `\x` / `\u`). -/
private def hexDigits (n : Nat) (what : String) : P Char := do
  let mut v := 0
  for _ in [0:n] do
    match (← peek?).bind Hex.hexVal? with
    | some d => v := v * 16 + d; bump
    | none => throw s!"bad {what} escape"
  return Char.ofNat v

/-- `\u{H…}`, after the `{`. -/
private def hexBraced : P Char := do
  let mut v := 0
  let mut n := 0
  repeat
    match ← peek? with
    | some '}' => bump; break
    | some c =>
      match Hex.hexVal? c with
      | some d => v := v * 16 + d; n := n + 1; bump
      | none => throw "bad \\u{} escape"
    | none => throw "bad \\u{} escape"
  if n == 0 || v > 0x10FFFF then throw "bad \\u{} escape"
  return Char.ofNat v

/-- The escapes shared by classes and the rest, after the `\`: a character, or a class item for
`\d \w \s` and their negations. `inClass`: `\b` is a backspace. -/
private def escape (inClass : Bool) : P (Sum Char ClassItem) := do
  let some c ← peek? | throw "trailing \\"
  bump
  match c with
  | 'd' => return .inr (.digit false) | 'D' => return .inr (.digit true)
  | 'w' => return .inr (.word false) | 'W' => return .inr (.word true)
  | 's' => return .inr (.space false) | 'S' => return .inr (.space true)
  | 't' => return .inl '\t' | 'n' => return .inl '\n' | 'r' => return .inl '\r'
  | 'f' => return .inl '\x0C' | 'v' => return .inl '\x0B'
  | 'x' => return .inl (← hexDigits 2 "\\x")
  | 'u' =>
    if (← peek?) == some '{' then bump; return .inl (← hexBraced)
    return .inl (← hexDigits 4 "\\u")
  | '0' =>
    if (← peek?).any Char.isDigit then throw "backreferences are not supported"
    return .inl (Char.ofNat 0)
  | 'b' => if inClass then return .inl (Char.ofNat 8) else throw "internal: \\b"
  | c =>
    if c.isDigit then throw "backreferences are not supported"
    if c.isAlpha then throw s!"unknown escape \\{c}"
    return .inl c

/-- `[…]`, after the `[`. -/
private def parseClass : P Node := do
  let neg ← if (← peek?) == some '^' then (do bump; pure true) else pure false
  let mut items : Array ClassItem := #[]
  let atom : P (Sum Char ClassItem) := do
    let some c ← peek? | throw "missing ]"
    bump
    if c == '\\' then escape true else return .inl c
  repeat
    match ← peek? with
    | none => throw "missing ]"
    | some ']' => bump; break
    | some _ =>
      let a ← atom
      -- a range `a-z` unless the `-` ends the class
      if (← peek?) == some '-' && (← peekAt? 1) != some ']' && (← peekAt? 1).isSome then
        bump
        let b ← atom
        match a, b with
        | .inl lo, .inl hi =>
          if lo > hi then throw s!"bad range {lo}-{hi}"
          items := items.push (.range lo.toNat hi.toNat)
        | _, _ =>
          let one : Sum Char ClassItem → ClassItem
            | .inl c => .range c.toNat c.toNat | .inr it => it
          items := items.push (one a) |>.push (.range '-'.toNat '-'.toNat) |>.push (one b)
      else
        items := items.push (match a with | .inl c => .range c.toNat c.toNat | .inr it => it)
  return .cls items neg

/-- A `{m}`, `{m,}` or `{m,n}` at the cursor: its bounds and length in characters, or `none`
(then the `{` is a literal). -/
private def braces? : P (Option (Nat × Option Nat × Nat)) := do
  let s ← get
  let cs := s.cs
  let mut j := s.i + 1
  let num (j : Nat) : Option Nat × Nat := Id.run do
    let mut j := j
    let mut v : Option Nat := none
    while h : j < cs.size do
      let c := cs[j]
      if !c.isDigit then break
      v := some (min 100000 ((v.getD 0) * 10 + (c.toNat - '0'.toNat)))
      j := j + 1
    return (v, j)
  let (m, j1) := num j
  let some m := m | return none
  j := j1
  if cs[j]? == some '}' then return some (m, some m, j + 1 - s.i)
  if cs[j]? != some ',' then return none
  j := j + 1
  let (n, j2) := num j
  if cs[j2]? != some '}' then return none
  return some (m, n, j2 + 1 - s.i)

/-- A quantifier at the cursor: `(min, max, length)`. -/
private def quant? : P (Option (Nat × Option Nat × Nat)) := do
  match ← peek? with
  | some '*' => return some (0, none, 1)
  | some '+' => return some (1, none, 1)
  | some '?' => return some (0, some 1, 1)
  | some '{' => braces?
  | _ => return none

/-- The quantifier after atom `a`, if any. -/
private def parseQuant (a : Node) : P Node := do
  let some (lo, hi, len) ← quant? | return a
  if let .assert _ := a then throw "nothing to repeat"
  if lo > maxRepeat || hi.any (· > maxRepeat) then throw s!"repeat count over {maxRepeat}"
  if let some h := hi then
    if lo > h then throw s!"bad repeat {lo},{h}"
  for _ in [0:len] do bump
  let greedy ← if (← peek?) == some '?' then (do bump; pure false) else pure true
  if (← quant?).isSome then throw "nothing to repeat"
  return .rep a lo hi greedy

/-- One atom. `inner` parses what a group holds. -/
private def parseAtom (inner : P Node) : P Node := do
  let some c ← peek? | throw "internal: end"
  match c with
  | '(' =>
    bump
    let idx ← if (← peek?) == some '?' then
        bump
        match ← peek? with
        | some ':' => bump; pure none
        | some '=' | some '!' => throw "lookahead is not supported"
        | some '<' => throw "lookbehind and named groups are not supported"
        | _ => throw "bad (? group"
      else
        modify fun s => { s with ngroups := s.ngroups + 1 }
        pure (some (← get).ngroups)
    let n ← inner
    if (← peek?) != some ')' then throw "missing )"
    bump
    return .group idx n
  | '[' => bump; parseClass
  | '.' => bump; return .any
  | '^' => bump; return .assert .bol
  | '$' => bump; return .assert .eol
  | '\\' =>
    if (← peekAt? 1) == some 'b' then bump; bump; return .assert .wordB
    if (← peekAt? 1) == some 'B' then bump; bump; return .assert .notWordB
    bump
    match ← escape false with
    | .inl c => return .char c
    | .inr it => return .cls #[it] false
  | '*' | '+' | '?' => throw "nothing to repeat"
  | '{' =>
    if (← braces?).isSome then throw "nothing to repeat"
    bump; return .char '{'
  | c => bump; return .char c

/-- A sequence of quantified atoms, up to `|`, `)` or the end. `inner` parses what a group
holds. -/
private def parseCat (inner : P Node) : P Node := do
  let mut items : Array Node := #[]
  repeat
    match ← peek? with
    | none | some '|' | some ')' => break
    | _ =>
      let a ← parseAtom inner
      items := items.push (← parseQuant a)
  return if items.size == 1 then items[0]! else if items.isEmpty then .empty else .cat items

/-- `a|b|…`, with the groups in it nested less than `depth` deep. Each group takes a character for
its `(`, so a `depth` over the number of characters is never used up. -/
private def parseAlt : Nat → P Node
  | 0 => throw "internal: depth"
  | depth + 1 => do
    let first ← parseCat (parseAlt depth)
    let mut alts := #[first]
    while (← peek?) == some '|' do
      bump
      alts := alts.push (← parseCat (parseAlt depth))
    return if alts.size == 1 then first else .alt alts

/-! ## Compiler -/

private def emit (cs : Bool) (n : Node) (p : Array Inst) : Except String (Array Inst) := do
  if p.size > maxProg then throw "pattern too large"
  match n with
  | .empty => return p
  | .char c => return p.push (.char (if cs then c else foldCase c))
  | .any => return p.push .any
  | .cls items neg => return p.push (.cls items neg)
  | .assert a => return p.push (.assert a)
  | .group none n => emit cs n p
  | .group (some k) n =>
    let p ← emit cs n (p.push (.save (2 * k)))
    return p.push (.save (2 * k + 1))
  | .cat ns => ns.foldlM (fun p n => emit cs n p) p
  | .alt ns =>
    let mut p := p
    let mut jumps : Array Nat := #[]
    for h : k in [0:ns.size] do
      if k + 1 < ns.size then
        let sp := p.size
        p := p.push (.split 0 0)
        p ← emit cs ns[k] p
        jumps := jumps.push p.size
        p := p.push (.jmp 0)
        p := p.set! sp (.split (sp + 1) p.size)
      else p ← emit cs ns[k] p
    let stop := p.size
    for j in jumps do p := p.set! j (.jmp stop)
    return p
  | .rep n lo hi greedy =>
    let mut p := p
    for _ in [0:lo] do p ← emit cs n p
    let fork (sp body stop : Nat) : Inst := if greedy then .split body stop else .split stop body
    match hi with
    | none =>
      let sp := p.size
      p := p.push (.split 0 0)
      p ← emit cs n p
      p := p.push (.jmp sp)
      p := p.set! sp (fork sp (sp + 1) p.size)
    | some h =>
      for _ in [0:h - lo] do
        let sp := p.size
        p := p.push (.split 0 0)
        p ← emit cs n p
        p := p.set! sp (fork sp (sp + 1) p.size)
        if p.size > maxProg then throw "pattern too large"
    return p

/-- The longest run of literal characters at the top level of `n` (every match contains it). -/
private def requiredLit (cs : Bool) (n : Node) : Array Char := Id.run do
  let items := match n with
    | .cat ns => ns
    | .group _ (.cat ns) => ns
    | n => #[n]
  let mut best : Array Char := #[]
  let mut run : Array Char := #[]
  for it in items do
    match it with
    | .char c => run := run.push (if cs then c else foldCase c)
    | _ =>
      if run.size > best.size then best := run
      run := #[]
  return if run.size > best.size then run else best

/-- True if `pat` occurs in `cs` (folded unless `sens`). -/
private def containsRun (cs pat : Array Char) (sens : Bool) : Bool := Id.run do
  if pat.isEmpty then return true
  if cs.size < pat.size then return false
  let p0 := pat[0]!
  for i in [0:cs.size - pat.size + 1] do
    let f (c : Char) := if sens then c else foldCase c
    if f cs[i]! != p0 then continue
    let mut ok := true
    for j in [1:pat.size] do
      if f cs[i + j]! != pat[j]! then ok := false; break
    if ok then return true
  return false

/-- Compiles `src`. `caseSensitive := false` folds case (`foldCase`). `wholeWord` keeps only the
matches with identifier edges (`wordEdgeL`, `wordEdgeR`). The error is a short message for the count
area of the find bar. -/
def compile (src : String) (caseSensitive : Bool) (wholeWord : Bool := false) :
    Except String Regex := do
  let cs := src.toList.toArray
  let (n, st) ← (parseAlt (cs.size + 1)).run { cs }
  if st.i < st.cs.size then throw "unmatched )"
  let pre : Array Inst := #[.save 0] ++ (if wholeWord then #[.assert .edgeL] else #[])
  let p ← emit caseSensitive n pre
  let p := (if wholeWord then p.push (.assert .edgeR) else p) |>.push (.save 1) |>.push .done
  return { src, prog := p, ngroups := st.ngroups, caseSensitive,
           lit := requiredLit caseSensitive n }

/-- True if `src` names a capital (`isCapital`) outside an escape. This is smart case for patterns,
so `\W` and `É` do not count. -/
def hasUpperLiteral (src : String) : Bool := Id.run do
  let cs := src.toList.toArray
  let mut i := 0
  while h : i < cs.size do
    let c := cs[i]
    if c == '\\' then
      let e := cs[i + 1]?
      i := i + (if e == some 'x' then 4 else if e == some 'u' then 6 else 2)
    else if isCapital c then return true
    else i := i + 1
  return false

/-! ## The VM -/

private structure Thread where
  pc : Nat
  caps : Array Nat

/-- Adds the thread `(pc, caps)` at column `i`, and all that it gets to without a read of a
character, in the order of preference. `seen` marks the instructions that were already added at this
step. -/
private def addThread (prog : Array Inst) (cs : Array Char) (i gen : Nat) (seen : Array Nat)
    (list : Array Thread) (pc : Nat) (caps : Array Nat) : Array Nat × Array Thread := Id.run do
  let mut stack : Array (Nat × Array Nat) := #[(pc, caps)]
  let mut seen := seen
  let mut list := list
  while !stack.isEmpty do
    let (pc, caps) := stack.back!
    stack := stack.pop
    if seen[pc]! == gen then continue
    seen := seen.set! pc gen
    match prog[pc]! with
    | .jmp x => stack := stack.push (x, caps)
    | .split x y => stack := (stack.push (y, caps)).push (x, caps)
    | .save k => stack := stack.push (pc + 1, caps.set! k (i + 1))
    | .assert a => if holds a cs i then stack := stack.push (pc + 1, caps)
    | _ => list := list.push ⟨pc, caps⟩
  return (seen, list)

/-- The leftmost match that starts at or after `start`, and the steps used. The capture slots hold
the column plus 1, and 0 means unset. The function stops early (with no match) when it used `budget`
steps. -/
private def exec (r : Regex) (cs : Array Char) (start budget : Nat) :
    Option (Array Nat) × Nat := Id.run do
  let n := cs.size
  let prog := r.prog
  let caps0 := Array.replicate (2 * (r.ngroups + 1)) 0
  let mut gen := 1
  let (seen0, cl) := addThread prog cs start gen (Array.replicate prog.size 0) #[] 0 caps0
  let mut seen := seen0
  let mut clist := cl
  let mut found : Option (Array Nat) := none
  let mut steps := 0
  let mut i := start
  while true do
    gen := gen + 1
    let mut nlist : Array Thread := #[]
    let c? := cs[i]?
    for t in clist do
      steps := steps + 1
      let ok := match prog[t.pc]!, c? with
        | .char p, some c => (if r.caseSensitive then c else foldCase c) == p
        | .any, some _ => true
        | .cls items neg, some c => classHas items neg r.caseSensitive c
        | _, _ => false
      if ok then
        let (s', nl) := addThread prog cs (i + 1) gen seen nlist (t.pc + 1) t.caps
        seen := s'
        nlist := nl
      else if let .done := prog[t.pc]! then
        found := some t.caps
        break
    if steps > budget then return (none, steps)
    if i ≥ n then break
    i := i + 1
    clist := nlist
    -- no match yet: a new attempt starts here, after every earlier one (leftmost wins)
    if found.isNone then
      steps := steps + 1
      let (s', cl) := addThread prog cs i gen seen clist 0 caps0
      seen := s'
      clist := cl
    else if clist.isEmpty then break
  return (found, steps)

/-- Keep the first `limit` results. With `through`, count subsequent matches in the same VM run. -/
private def collect {α : Type} (r : Regex) (cs : Array Char) (limit budget : Nat)
    (through : Bool) (project : Array Nat → α) : Array α × Nat × Bool := Id.run do
  if !containsRun cs r.lit r.caseSensitive then return (#[], 0, false)
  let mut out : Array α := #[]
  let mut count := 0
  let mut pos := 0
  let mut left := budget
  while pos ≤ cs.size && (through || count < limit) do
    let (m, used) := exec r cs pos left
    if used > left then return (out, count, true)
    left := left - used
    let some caps := m | break
    if count < limit then out := out.push (project caps)
    count := count + 1
    let s := caps[0]! - 1
    let e := caps[1]! - 1
    pos := if e == s then e + 1 else e
  return (out, count, false)

/-- All the matches in `cs` that do not overlap (capture slots), from left to right. After an empty
match, the search moves on by one column. The flag tells that the step limit cut the line short. -/
def scan (r : Regex) (cs : Array Char) (limit : Nat := 100000) (budget : Nat := stepBudget) :
    Array (Array Nat) × Bool :=
  let (ms, _, short) := r.collect cs limit budget false id
  (ms, short)

/-- The first `limit` column pairs, the count including later matches, and whether the step
budget stopped the line early. When it did, the count is a lower bound. -/
def countMatches (r : Regex) (line : String) (limit : Nat) : Array (Nat × Nat) × Nat × Bool :=
  r.collect line.toList.toArray limit stepBudget true fun caps => (caps[0]! - 1, caps[1]! - 1)

/-- The `(start, stop)` columns of each match in `line`, and a flag. The flag is true if the step
limit stopped the search before the end of the line. In that case, it is possible that later matches
are not in the result. -/
def findAll (r : Regex) (line : String) : Array (Nat × Nat) × Bool :=
  let (ms, cut) := r.scan line.toList.toArray
  (ms.map fun caps => (caps[0]! - 1, caps[1]! - 1), cut)

/-- Every match in `line` with its groups' text. -/
def allMatches (r : Regex) (line : String) : Array Match :=
  let cs := line.toList.toArray
  (r.scan cs).1.map fun caps =>
    let grp (k : Nat) : Option String :=
      let a := caps[2 * k]!
      let b := caps[2 * k + 1]!
      if a == 0 || b == 0 || b < a then none
      else some (String.ofList (cs.extract (a - 1) (b - 1)).toList)
    { start := caps[0]! - 1, stop := caps[1]! - 1,
      groups := (Array.range (r.ngroups + 1)).map grp }

/-- The match of `line` that starts at `col` and is `len` long, if there is one. -/
def matchAt? (r : Regex) (line : String) (col len : Nat) : Option Match :=
  (r.allMatches line).find? fun m => m.start == col && m.stop == col + len

/-- The replacement text for match `m`. The forms are these:

* `$1` … `$99`: the group. A group that did not take part is empty. The form uses two digits when
  that group exists.
* `$&` and `$0`: the whole match.
* `$$`: a dollar sign.

Each other `$` is literal. -/
def expand (r : Regex) (m : Match) (repl : String) : String := Id.run do
  let cs := repl.toList.toArray
  let grp (k : Nat) : String := ((m.groups[k]?).join).getD ""
  let digit (j : Nat) : Option Nat :=
    match cs[j]? with
    | some c => if c.isDigit then some (c.toNat - '0'.toNat) else none
    | none => none
  let mut out := ""
  let mut i := 0
  while h : i < cs.size do
    let c := cs[i]
    if c != '$' then out := out.push c; i := i + 1; continue
    match cs[i + 1]? with
    | some '$' => out := out.push '$'; i := i + 2
    | some '&' => out := out ++ grp 0; i := i + 2
    | _ =>
      match digit (i + 1) with
      | some d1 =>
        match digit (i + 2) with
        | some d2 =>
          let two := d1 * 10 + d2
          if 1 ≤ two && two ≤ r.ngroups then out := out ++ grp two; i := i + 3
          else if d1 ≤ r.ngroups then out := out ++ grp d1; i := i + 2
          else out := out.push '$'; i := i + 1
        | none =>
          if d1 ≤ r.ngroups then out := out ++ grp d1; i := i + 2
          else out := out.push '$'; i := i + 1
      | none => out := out.push '$'; i := i + 1
  return out

end Regex

end Ideil.Core
