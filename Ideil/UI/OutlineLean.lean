/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Nav
import Ideil.Lang.Lex
import Ideil.Lang.LeanDecl

/-!
# Syntactic Lean outline

`Outline.leanSymbols lines` is the OUTLINE, breadcrumbs and Ctrl-T list of a Lean file, calculated
without an engine. Each Lean tab shows it at once, read-only tabs and `engine: off` included. A
non-empty answer of the engine replaces it when it arrives (`RunChrome.kick`, `RunNav`).

* `mergeLean` adds to that answer what only the scanner finds.
* `reanchorLean` keeps an answer for an older text usable.

The scanner finds the same items as `handleDocumentSymbol` of the server, so the kinds (and thus the
glyphs) agree with the answer of the engine:

* `namespace A.B` … `end A.B` gives `kind := "namespace"` and the name `A.B`. `section Foo` gives
  the same kind, because Lean reports a named section as a namespace symbol. An anonymous `section`
  gives the name `<section>` and `kind := "section"`. `end` closes as many name components as it
  names (one if it has no name), and closes a `mutual` block.
* Declarations give `kind := "declaration"`. The keywords are `Ideil.Lang.LeanDecl.declKeywords`:
  `def theorem lemma abbrev instance structure class (inductive)` and
  `inductive coinductive opaque axiom example irreducible_def`. They can come after a doc comment,
  `@[…]` attributes and modifiers (`LeanDecl.modifiers`:
  `private protected public noncomputable unsafe partial nonrec meta scoped local`).
* An unnamed instance has the name `instance <signature>`, and an `example` has the name `example`.
  The scanner also lists declarations inside `mutual … end` (the server lists none).
* The nesting depth is the number of open namespaces and sections.

The scanner finds a command only as the first token of a line (after comments, doc comments,
attributes and modifiers). Other commands end the previous declaration: `open`, `variable`,
`#check`, `set_option` and other commands at column 0, and `/-! … -/`. The scanner skips these
items, also across lines:

* comments (nested block comments) and doc comments;
* strings (`"…"`, `s!"…"`, raw `r#"…"#`);
* character literals.

The range of a declaration goes from its doc comment, first attribute or modifier to the end of its
last token before the next command. The range of a namespace goes to the end of its `end`, or to the
end of the file. Columns are codepoints, as in the buffer.

Speed: the scanner makes one pass over the UTF-8 bytes of each line (no `Array Char`, no spans). It
builds strings only for the first word of a line and for names.

## References

* `docs/design/search-and-symbols.md`: the syntactic outline.
-/

namespace Ideil.UI

open Ideil.Core

namespace Outline

namespace LeanScan

/-- The byte at index `i` of the UTF-8 encoding of `s`, or 0 past the end. -/
@[inline] def byteAt (s : String) (i : Nat) : UInt8 :=
  if h : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos then s.getUTF8Byte ⟨i⟩ h else 0

/-- The character at byte `i` and its length in bytes. -/
def charAt (s : String) (i : Nat) : Char × Nat :=
  let b0 := byteAt s i
  let cont (k : Nat) : Nat := ((byteAt s (i + k)) &&& 0x3F).toNat
  if b0 < 0x80 then (Char.ofNat b0.toNat, 1)
  else if b0 &&& 0xE0 == 0xC0 then (Char.ofNat (((b0 &&& 0x1F).toNat <<< 6) ||| cont 1), 2)
  else if b0 &&& 0xF0 == 0xE0 then
    (Char.ofNat (((b0 &&& 0x0F).toNat <<< 12) ||| (cont 1 <<< 6) ||| cont 2), 3)
  else (Char.ofNat (((b0 &&& 0x07).toNat <<< 18) ||| (cont 1 <<< 12) ||| (cont 2 <<< 6) |||
    cont 3), 4)

/-- The codepoint column of byte `b` in `s`. -/
def cpCol (s : String) (b : Nat) : Nat := Id.run do
  let mut n := 0
  for i in [0:min b s.utf8ByteSize] do
    if (byteAt s i) &&& 0xC0 != 0x80 then n := n + 1
  return n

/-- True if byte `b` is a space, a tab or a carriage return. -/
@[inline] def isWsB (b : UInt8) : Bool := b == 32 || b == 9 || b == 13

/-- True if ASCII byte `b` can continue an identifier (letters, digits, `_`, `'`, `!`, `?`). -/
@[inline] def isAsciiIdRest (b : UInt8) : Bool :=
  (b ≥ 97 && b ≤ 122) || (b ≥ 65 && b ≤ 90) || (b ≥ 48 && b ≤ 57) || b == 95 || b == 39 ||
  b == 33 || b == 63

/-- True if ASCII byte `b` can start an identifier (letters, `_`). -/
@[inline] def isAsciiIdFirst (b : UInt8) : Bool :=
  (b ≥ 97 && b ≤ 122) || (b ≥ 65 && b ≤ 90) || b == 95

/-- True if an identifier (component) starts at byte `i`. -/
def idStartAt (s : String) (i : Nat) : Bool :=
  let b := byteAt s i
  if b < 0x80 then isAsciiIdFirst b
  else let (c, _) := charAt s i; c == '«' || Ideil.Lang.Lex.isIdFirst c

/-- The end of one name component at `i` (`«…»` or `isIdFirst isIdRest*`). -/
def compEnd (s : String) (i : Nat) : Nat := Id.run do
  let n := s.utf8ByteSize
  let (c, l) := charAt s i
  if c == '«' then
    let mut j := i + l
    while j < n do
      let (d, k) := charAt s j
      j := j + k
      if d == '»' then return j
    return n
  let mut j := i + l
  while j < n do
    let b := byteAt s j
    if b < 0x80 then
      if isAsciiIdRest b then j := j + 1 else return j
    else
      let (d, k) := charAt s j
      if Ideil.Lang.Lex.isIdRest d then j := j + k else return j
  return j

/-- The end of a dotted name at `i`, and its number of components. -/
def nameEnd (s : String) (i : Nat) : Nat × Nat := Id.run do
  let mut e := compEnd s i
  let mut k := 1
  while byteAt s e == 46 && idStartAt s (e + 1) do
    e := compEnd s (e + 1)
    k := k + 1
  return (e, k)

/-- The first byte index at or after `i` that is not whitespace (`isWsB`). -/
def skipWs (s : String) (i : Nat) : Nat := Id.run do
  let mut j := i
  while j < s.utf8ByteSize && isWsB (byteAt s j) do j := j + 1
  return j

/-- The bytes `[a, b)` of `s` as a string (`a`, `b` at character boundaries). -/
def extract (s : String) (a b : Nat) : String := String.Pos.Raw.extract s ⟨a⟩ ⟨b⟩

/-- The ASCII word at `i` (letters, digits, `_`), at most 24 bytes. If there is no such word, the
value is `""`. -/
def wordAt (s : String) (i : Nat) : String × Nat := Id.run do
  if !isAsciiIdFirst (byteAt s i) then return ("", i)
  let mut j := i + 1
  while j < s.utf8ByteSize && isAsciiIdRest (byteAt s j) do j := j + 1
  -- a non-ASCII identifier character continues the word: not a keyword
  if byteAt s j ≥ 0x80 || j - i > 24 then return ("", compEnd s i)
  return (extract s i j, j)

/-- Commands that end the previous declaration. This is so only at column 0, because inside a proof
`open … in` and `set_option … in` are tactics. -/
def otherCommands : Array String := #["open", "export", "universe", "variable", "import",
  "prelude", "set_option", "attribute", "macro", "macro_rules", "syntax", "notation", "infix",
  "infixl", "infixr", "prefix", "postfix", "elab", "elab_rules", "declare_syntax_cat",
  "initialize", "builtin_initialize", "include", "omit", "add_decl_doc", "run_cmd", "alias"]

/-- The lexer mode that the scanner carries across lines. -/
inductive Mode where
  /-- Code. -/
  | normal
  /-- Inside `depth` nested block comments. -/
  | block (depth : Nat)
  /-- Inside a string literal. -/
  | str
  /-- Inside a raw string literal opened with `hashes` `#` characters. -/
  | raw (hashes : Nat)
deriving BEq, Inhabited

/-- An open namespace or section (`idx` is its symbol), or a `mutual` block (`idx = none`). It also
has the number of name components that `end` must close. -/
structure Entry where
  /-- The index of the symbol of the namespace or section, or `none` for `mutual`. -/
  idx : Option Nat
  /-- The name components that `end` must close. -/
  comps : Nat
deriving Inhabited

/-- A raw-string opener `r"` or `r#…#"` at `i`: its number of hashes. -/
def rawOpen? (s : String) (i : Nat) : Option Nat := Id.run do
  if byteAt s i != 114 then return none
  let mut j := i + 1
  while byteAt s j == 35 do j := j + 1
  if byteAt s j == 34 then return some (j - i - 1) else return none

/-- Skips plain code from `i` (identifiers, numbers, symbols, blanks). It stops at the next byte
that can change the lexer mode. That byte is `"`, a comment opener, a `'` outside an identifier, or
a raw-string opener. Non-ASCII bytes count as identifier characters. -/
def skipPlain (s : String) (n i : Nat) (inId : Bool) : Nat :=
  if i ≥ n then n else
  let b := byteAt s i
  if b ≥ 0x80 then skipPlain s n (i + 1) true
  else if isAsciiIdRest b then
    if !inId && (b == 39 || (b == 114 && (rawOpen? s i).isSome)) then i
    else skipPlain s n (i + 1) true
  else if b == 34 || ((b == 45 || b == 47) && byteAt s (i + 1) == 45) then i
  else skipPlain s n (i + 1) false
termination_by n - i

/-- Block comment text from `i` at nesting depth `d`: the end, and the depth that is left (0 means
closed). -/
def scanBlock (s : String) (n i d : Nat) : Nat × Nat :=
  if i ≥ n || d == 0 then (min i n, d) else
  let b := byteAt s i
  if b == 47 && byteAt s (i + 1) == 45 then scanBlock s n (i + 2) (d + 1)
  else if b == 45 && byteAt s (i + 1) == 47 then scanBlock s n (i + 2) (d - 1)
  else scanBlock s n (i + 1) d
termination_by n - i
decreasing_by
  all_goals
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at *
    omega

/-- String text from `i`: the end, and `true` if the scanner found the closing `"`. -/
def scanStr (s : String) (n i : Nat) : Nat × Bool :=
  if i ≥ n then (n, false) else
  let b := byteAt s i
  if b == 92 then scanStr s n (i + 2)
  else if b == 34 then (i + 1, true)
  else scanStr s n (i + 1)
termination_by n - i

/-- Raw string text from `i`: the end, and `true` if `"` and `h` hashes closed it. -/
def scanRaw (s : String) (n i h : Nat) : Nat × Bool :=
  if i ≥ n then (n, false) else
  if byteAt s i == 34 then
    let k := Id.run do
      let mut k := 0
      while k < h && byteAt s (i + 1 + k) == 35 do k := k + 1
      return k
    if k == h then (i + 1 + h, true) else scanRaw s n (i + 1) h
  else scanRaw s n (i + 1) h
termination_by n - i

/-- The first byte index from `j` on that holds a `'`, or `stop` if there is none before it (`j` if
it is not before `stop`). -/
def quoteFrom (s : String) (j stop : Nat) : Nat :=
  if j < stop && byteAt s j != 39 then quoteFrom s (j + 1) stop else j
termination_by stop - j
decreasing_by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  omega

/-- The rest of a line from `i` in mode `m`. The value is the mode at its end, and the end of its
last code token (`0` if there is none). This is one tail-recursive pass, which allocates no state
for each byte. -/
def scanRest (s : String) (n i : Nat) (m : Mode) (sig : Nat) : Mode × Nat :=
  if i ≥ n then (m, sig) else
  match m with
  | .block d =>
    match _to : scanBlock s n i d with
    | (j, d') => scanRest s n j (if d' == 0 then .normal else .block d') sig
  | .str =>
    match _to : scanStr s n i with
    | (j, closed) => scanRest s n j (if closed then .normal else .str) j
  | .raw h =>
    match _to : scanRaw s n i h with
    | (j, closed) => scanRest s n j (if closed then .normal else .raw h) j
  | .normal =>
    let b := byteAt s i
    let b1 := byteAt s (i + 1)
    if isWsB b then scanRest s n (i + 1) .normal sig
    else if b == 45 && b1 == 45 then (m, sig)
    else if b == 47 && b1 == 45 then scanRest s n (i + 2) (.block 1) sig
    else if b == 34 then scanRest s n (i + 1) .str (i + 1)
    else if b == 39 then
      -- a character literal (`'a'`, `'\n'`, `'"'`); else a lone `'`
      let j := if b1 == 92 then quoteFrom s (i + 3) (min n (i + 14)) + 1
        else
          let k := (charAt s (i + 1)).2
          if byteAt s (i + 1 + k) == 39 then i + 2 + k else i + 1
      scanRest s n j .normal (min j n)
    else match rawOpen? s i with
      | some h => scanRest s n (i + 2 + h) (.raw h) (i + 2 + h)
      | none =>
        let j := skipPlain s n i false
        let j := if j == i then i + 1 else j
        scanRest s n j .normal j
termination_by (n - i, match m with | .block _ => 1 | _ => 0)
decreasing_by
  -- each scanner goes on past `i`; a comment that is closed already changes the mode alone
  · have scanned : ∀ i d, min i n ≤ (scanBlock s n i d).1 ∧
        (i < n → d ≠ 0 → i < (scanBlock s n i d).1) ∧ (d = 0 → (scanBlock s n i d).2 = 0) := by
      intro i d
      induction i, d using scanBlock.induct s n <;> rw [scanBlock] <;> grind
    have := scanned i d
    rw [_to] at this
    by_cases hd : d = 0
    · have hj : i ≤ j := by have := this.1; dsimp only at this; omega
      have hd' : d' = 0 := this.2.2 hd
      subst hd'
      rcases Nat.lt_or_eq_of_le hj with hj | hj
      · exact .left _ _ (by omega)
      · subst hj
        exact .right _ (by decide)
    · have hj : i < j := this.2.1 (by omega) hd
      exact .left _ _ (by omega)
  · have scanned : ∀ i, min i n ≤ (scanStr s n i).1 ∧ (i < n → i < (scanStr s n i).1) := by
      intro i
      induction i using scanStr.induct s n <;> rw [scanStr] <;> grind
    have hj := (scanned i).2 (by omega)
    rw [_to] at hj
    exact .left _ _ (by dsimp only at hj; omega)
  · have scanned : ∀ i, min i n ≤ (scanRaw s n i h).1 ∧
        (i < n → i < (scanRaw s n i h).1) := by
      intro i
      induction i using scanRaw.induct s n h <;> rw [scanRaw] <;> grind
    have hj := (scanned i).2 (by omega)
    rw [_to] at hj
    exact .left _ _ (by dsimp only at hj; omega)
  · exact .left _ _ (by omega)
  · exact .left _ _ (by omega)
  · exact .left _ _ (by omega)
  · have found : ∀ j stop, j ≤ quoteFrom s j stop := by
      intro j stop
      induction j using quoteFrom.induct s stop <;> rw [quoteFrom] <;> grind
    have := found (i + 3) (min n (i + 14))
    refine .left _ _ ?_
    split
    · omega
    · split <;> omega
  · exact .left _ _ (by omega)
  · have skipped : ∀ i inId, min i n ≤ skipPlain s n i inId := by
      intro i inId
      induction i, inId using skipPlain.induct s n <;> rw [skipPlain] <;> grind
    have := skipped i false
    refine .left _ _ ?_
    split
    · omega
    · next ne =>
      have : skipPlain s n i false ≠ i := fun e => ne (by simp [e])
      omega

/-- `b` moved back over the blanks at the end. -/
def trimBack (s : String) (b : Nat) : Nat := Id.run do
  let mut j := b
  while j > 0 && isWsB (byteAt s (j - 1)) do j := j - 1
  return j

end LeanScan

open LeanScan in
/-- The syntactic outline of Lean `lines` (see the module doc). -/
def leanSymbols (lines : Array String) : Array UISymbol := Id.run do
  let pos (l b : Nat) : Pos := ⟨l, cpCol (lines.getD l "") b⟩
  let mut mode := Mode.normal
  let mut out : Array UISymbol := #[]
  let mut stack : Array Entry := #[]
  let mut depth := 0                               -- open namespaces / sections
  let mut openDecl : Option Nat := none            -- the declaration whose end is not known yet
  let mut lastSig : Option (Nat × Nat) := none     -- (line, byte) after the last code token
  let mut prefixStart : Option (Nat × Nat) := none -- doc comment / attribute / modifier start
  for l in [0:lines.size] do
    let s := lines[l]!
    let n := s.utf8ByteSize
    let mut i := 0
    let mut atStart := true      -- no code token on this line yet (prefixes do not count)
    let mut lineSig : Option Nat := none
    while i < n do
      match mode with
      | .block d =>
        let (j, d') := scanBlock s n i d
        mode := if d' == 0 then .normal else .block d'
        i := j
      | .str =>
        let (j, closed) := scanStr s n i
        mode := if closed then .normal else .str
        lineSig := some j
        i := j
      | .raw h =>
        let (j, closed) := scanRaw s n i h
        mode := if closed then .normal else .raw h
        lineSig := some j
        i := j
      | .normal =>
        let b := byteAt s i
        let b1 := byteAt s (i+1)
        if !atStart then
          -- past the command token: the rest of the line in one pass
          let (m', sig) := scanRest s n i .normal 0
          mode := m'
          if sig > 0 then lineSig := some sig
          i := n
        else if isWsB b then i := i + 1
        else if b == 45 && b1 == 45 then i := n                   -- `--`
        else if b == 47 && b1 == 45 then                          -- `/-`
          let b2 := byteAt s (i+2)
          let doc := b2 == 45 && byteAt s (i+3) != 47
          if atStart && doc then
            if prefixStart.isNone then prefixStart := some (l, i)
          else if atStart && b2 == 33 then                        -- `/-!`: a command
            if let some k := openDecl then
              if let some (ll, lb) := lastSig then
                out := out.modify k fun x => { x with range := (x.range.1, pos ll lb) }
              openDecl := none
            prefixStart := none
          mode := .block 1; i := i + 2
        else if atStart && b == 64 && b1 == 91 then               -- `@[…]` prefix
          if prefixStart.isNone then prefixStart := some (l, i)
          let mut j := i + 2
          let mut d := 1
          while j < n && d > 0 do
            let c := byteAt s j
            if c == 91 then d := d + 1 else if c == 93 then d := d - 1
            j := j + 1
          i := j
        else if atStart && b == 35 && isAsciiIdFirst b1 then      -- `#check …`: a command
          if let some k := openDecl then
            if let some (ll, lb) := lastSig then
              out := out.modify k fun x => { x with range := (x.range.1, pos ll lb) }
            openDecl := none
          atStart := false
          prefixStart := none
          let mut j := i + 1
          while j < n && isAsciiIdRest (byteAt s j) do j := j + 1
          i := j
          lineSig := some j
        else if atStart && isAsciiIdFirst b && !(b == 114 && (b1 == 34 || b1 == 35)) then
          let (w, we) := wordAt s i
          if Ideil.Lang.LeanDecl.modifiers.contains w then
            if prefixStart.isNone then prefixStart := some (l, i)
            i := we
          else
            atStart := false
            let isOther := (i == 0 && otherCommands.contains w) ||
              (w == "deriving" && (wordAt s (skipWs s we)).1 == "instance")
            let isCmd := Ideil.Lang.LeanDecl.declKeywords.contains w || w == "namespace" ||
              w == "section" || w == "end" || w == "mutual" || isOther
            if isCmd then
              -- the previous declaration ends at the last code token before this command
              if let some k := openDecl then
                if let some (ll, lb) := lastSig then
                  out := out.modify k fun x => { x with range := (x.range.1, pos ll lb) }
                openDecl := none
            let start := prefixStart.getD (l, i)
            prefixStart := none
            if Ideil.Lang.LeanDecl.declKeywords.contains w then
              let mut j := skipWs s we
              if w == "class" && (wordAt s j).1 == "inductive" then j := skipWs s (wordAt s j).2
              if w == "instance" && byteAt s j == 40 &&
                  (wordAt s (skipWs s (j + 1))).1 == "priority" then
                let mut d := 0
                let mut k := j
                while k < n do
                  let c := byteAt s k
                  if c == 40 then d := d + 1
                  else if c == 41 then
                    d := d - 1
                    if d == 0 then k := k + 1; break
                  k := k + 1
                j := skipWs s k
              let named := w != "example" && idStartAt s j
              let sym? : Option (String × Nat × Nat) :=
                if w == "example" then some ("example", i, we)
                else if named then
                  let e := (nameEnd s j).1
                  some (extract s j e, j, e)
                else if w == "instance" then
                  -- `instance <signature>` up to `:=` / `where` (the server prints the signature)
                  -- (with the whitespace before `:=` / `where`, as the server's reprint)
                  let rest := extract s j n
                  let a := (rest.splitOn ":=").headD rest
                  let w := (a.splitOn " where").headD a
                  let raw := if w.length < a.length then w ++ " " else a
                  let sig := if w.length < a.length || a.length < rest.length then raw
                    else raw.trimAsciiEnd.toString
                  let cut := raw.trimAsciiEnd.toString
                  some (if cut.isEmpty then "instance" else "instance " ++ sig, j,
                    j + cut.utf8ByteSize)
                else none
              if let some (name, a, e) := sym? then
                let p := pos (start.1) (start.2)
                out := out.push { name, kind := "declaration", selection := (pos l a, pos l e),
                                  depth, range := (p, p) }
                openDecl := some (out.size - 1)
            else if w == "namespace" || w == "section" then
              let j := skipWs s we
              let p := pos start.1 start.2
              if idStartAt s j then
                let (e, k) := nameEnd s j
                out := out.push { name := extract s j e, kind := "namespace",
                                  selection := (pos l j, pos l e), depth, range := (p, p) }
                stack := stack.push { idx := some (out.size - 1), comps := k }
                depth := depth + 1
              else if w == "section" then
                out := out.push { name := "<section>", kind := "section",
                                  selection := (pos l i, pos l we), depth, range := (p, p) }
                stack := stack.push { idx := some (out.size - 1), comps := 1 }
                depth := depth + 1
            else if w == "mutual" then
              stack := stack.push { idx := none, comps := 1 }
            else if w == "end" then
              let j := skipWs s we
              let (e, k) := if idStartAt s j then nameEnd s j else (we, 1)
              let endP := pos l e
              let mut k := k
              let mut go := true
              while go && stack.size > 0 do
                let top := stack.back!
                match top.idx with
                | none =>                                      -- `end` of `mutual`
                  stack := stack.pop; go := false
                | some x =>
                  if top.comps > k then                        -- `end B` of `namespace A.B`
                    stack := stack.set! (stack.size - 1) { top with comps := top.comps - k }
                    go := false
                  else
                    out := out.modify x fun y => { y with range := (y.range.1, endP) }
                    stack := stack.pop
                    depth := depth - 1
                    k := k - top.comps
                    if k == 0 then go := false
            i := we
            lineSig := some we
        else
          -- a code token first: a continuation line
          atStart := false
          prefixStart := none
    if let some e := lineSig then lastSig := some (l, trimBack s e)
  -- end of file: the open declaration ends at its last token, open namespaces at the end
  if let some k := openDecl then
    if let some (ll, lb) := lastSig then
      out := out.modify k fun x => { x with range := (x.range.1, pos ll lb) }
  let last := lines.size - min lines.size 1
  let eof : Pos := ⟨last, (lines.getD last "").length⟩
  for en in stack do
    if let some x := en.idx then out := out.modify x fun y => { y with range := (y.range.1, eof) }
  return out

/-! ### Merge with the outline of the engine -/

/-- The outline `eng` of the engine, and the declarations that only the scanner found in `syn`
(`leanSymbols` of the current text). The Lean server lists nothing inside `mutual … end`, and does
not list the `lemma` of Mathlib. Without this merge, those rows will go away when the answer
arrives.

A declaration of the scanner counts as listed when a declaration of the engine has its name line
(`selection` start line). It also counts when the engine has its name and start line. With
`byLine := false`, the answer is for an older text, so it is possible that lines moved. Then the
declaration counts as listed when a declaration of the engine has its name.

The added rows go in source order. This is a merge of two lists sorted by position: the preorder of
the engine and the rows of the scanner. Each added row gets a depth one more than the innermost
namespace or section of the engine that contains it (0 outside all).

The merge never adds namespaces and sections of the scanner. The server lists all of them, and an
added copy would duplicate the case of `end B` after `namespace A.B`. -/
def mergeLean (eng syn : Array UISymbol) (byLine : Bool := true) : Array UISymbol := Id.run do
  let decls := eng.filter (·.kind == "declaration")
  let listed (x : UISymbol) : Bool := decls.any fun e =>
    if byLine then
      e.selection.1.line == x.selection.1.line ||
        (e.name == x.name && e.range.1.line == x.range.1.line)
    else e.name == x.name
  let extra := syn.filter fun x => x.kind == "declaration" && !listed x
  if extra.isEmpty then return eng
  let depthOf (x : UISymbol) : Nat := eng.foldl (init := 0) fun d e =>
    if e.kind != "declaration" && e.range.1 ≤ x.selection.1 && x.selection.1 < e.range.2 then
      max d (e.depth + 1) else d
  let mut out : Array UISymbol := Array.mkEmpty (eng.size + extra.size)
  let mut j := 0
  for e in eng do
    while h : j < extra.size do
      let x := extra[j]
      if x.range.1 < e.range.1 then
        out := out.push { x with depth := depthOf x }
        j := j + 1
      else break
    out := out.push e
  for x in extra.extract j extra.size do
    out := out.push { x with depth := depthOf x }
  return out

/-- Rows `eng` of the engine that answer an older text, compared with the current `lines` and its
scan `syn`:

* A row whose name is still at its `selection` start stays.
* Otherwise, the row takes the position of the scanner row with the same name and kind.
* Otherwise, the row is removed, because the declaration was deleted or undone.

Then the declarations of the scanner itself are merged in. -/
def reanchorLean (eng syn : Array UISymbol) (lines : Array String) : Array UISymbol :=
  let short (n : String) : String :=
    let n := ((n.splitOn ".").getLast?.getD n)
    ((n.dropWhile (· == '«')).toString.takeWhile (· != '»')).toString
  let stands (e : UISymbol) : Bool :=
    let t := String.ofList ((lines.getD e.selection.1.line "").toList.drop e.selection.1.col)
    let k := short e.name
    !k.isEmpty && (t.startsWith k || t.startsWith ("«" ++ k))
  let kept := eng.filterMap fun e =>
    if stands e then some e
    else (syn.find? fun x => x.kind == e.kind && short x.name == short e.name).map fun x =>
      { e with selection := x.selection, range := x.range }
  mergeLean kept syn

end Outline

end Ideil.UI
