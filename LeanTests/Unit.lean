/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.Update
import LeanTests.Support.Check
import LeanTests.Support.TempDir
import LeanTests.Support.Timing
import LeanTests.Support.Units
import LeanTests.Support.Permits
import Ideil.Project.Config
import Ideil.Project.Session
import Ideil.UI.View
import Ideil.Term.Ansi
import Ideil.Project.Build
import Ideil.Project.Setup
import Ideil.Lang.Lex
import Ideil.Edit.Abbrev
import Ideil.Project.Tree
import Ideil.Term.Vt
import Ideil.Term.Encode
import Ideil.Rt.Pty
import LeanTests.SpawnHygiene
import Ideil.Project.ThemeFile
import Ideil.Project.ScratchFile
import Ideil.Project.BlueprintCache
import Ideil.Project.Search
import Ideil.Project.Git
import Ideil.UI.Panel
import LeanTests.ProgramArgs
import LeanTests.Support.Args
import LeanTests.Support.Said

/-!
# Unit tests

The `ideil-test` executable: unit tests of the pure editor, UI, terminal and project modules,
grouped in sections by subject (abbreviations, selection and clipboard, commands, editing, highlight
cache, find and navigation, infoview, file tree, engine navigation, terminal, themes, git, diff,
chrome, layout). Each section is a `def` taking the result counter; `main` runs them in order and
prints the totals. Every line of `main` is a test unit (`LeanTests/Support/Units.lean`); the checks
that bound a measured time are in timing units (`lexTiming`, `abbrevTiming`, `pasteTiming`,
`VtT.timing`, `HighlightTests.timing`), which `scripts/qa.sh` runs in its `unit-timing` stage
under the machine-wide timing lock, apart from the `unit` stage. The embedded-engine helpers that
need `Lean.*` are in `LeanTests/Engine.lean`. Run it with `lake exe ideil-test --all`.
-/

open Ideil.Core Ideil.Term Ideil.UI

private def feed (s : State) (ks : List Key) : State × Array Cmd :=
  ks.foldl (fun (s, cs) k => let (s', c) := updateKey s k; (s', cs ++ c)) (s, #[])

private def typeStr (s : State) (t : String) : State := (feed s (t.toList.map Key.char)).1

open LeanTests.Support (Result count countPair failIndented disableHomeFiles withTempDir
  withRtTempDir notComparableNote)

/-- One check; a failure prints `FAIL: <name>`. -/
def check (r : IO.Ref Result) (name : String) (ok : Bool) : IO Unit :=
  count r name ok fun _ => s!"FAIL: {name}"

/-- The check callback of the counter `r` for a timing unit's bounds
(`LeanTests.Support.boundCheck`): a failure prints `FAIL: <name>` and the detail on the next line.
-/
def boundsOf (r : IO.Ref Result) : LeanTests.Support.Check :=
  fun name ok detail => count r name ok fun _ => failIndented name detail

/-! The Lean lexer (`Ideil.Lang.Lex`). -/

open Ideil.Lang in
private def lexSpans (line : String) (st : Lex.State := .normal) : Array Lex.Span :=
  (Lex.scanLine st line).1

open Ideil.Lang in
private def lexKinds (line : String) (st : Lex.State := .normal) : List Lex.Kind :=
  (lexSpans line st).toList.map (·.kind)

open Ideil.Lang in
/-- Lex a whole buffer, threading the state; returns the span count and the final state. -/
@[noinline] def lexAll (lines : Array String) : IO (Nat × Lex.State) := do
  let mut st := Lex.State.normal
  let mut n := 0
  for l in lines do
    let (sp, st') := Lex.scanLine st l
    n := n + sp.size
    st := st'
  return (n, st)

open Ideil.Lang Lex in
/-- The checks of the Lean lexer: line scanning, token kinds and nested comment state. -/
def lexTests (r : IO.Ref Result) : IO Unit := do
  -- nested block comment across three lines
  let (s1, e1) := scanLine .normal "/- a /- b"
  let (s2, e2) := scanLine e1 "-/ c"
  let (s3, e3) := scanLine e2 "-/ def"
  check r "lex: nested block comments keep their depth across lines"
      (e1 == .blockComment 2 false && e2 == .blockComment 1 false &&
    e3 == .normal && s1 == #[⟨0, 9, .comment⟩] && s2 == #[⟨0, 4, .comment⟩] &&
    s3 == #[⟨0, 2, .comment⟩, ⟨3, 6, .keyword⟩] && (scanLine .normal "/- a /- b -/ c -/ x").2 ==
      .normal)
  check r "lex: doc comments are told from block comments"
      (lexKinds "/-- doc -/ def" == [.docComment, .keyword] &&
    lexKinds "/-! mod -/" == [.docComment] && (scanLine .normal "/-- open").2 == .blockComment
      1 true &&
    lexKinds "/- plain -/" == [.comment])
  -- strings: escapes, a literal newline, `\` continuation
  let (q1, qe1) := scanLine .normal "x := \"a\\\"b\\\\ \\n"
  let (q2, qe2) := scanLine qe1 "c\" ++ y"
  check r "lex: a string continues over a line break"
      (qe1 == .string false 0 && q1.back? == some ⟨5, 15, .string⟩ &&
    qe2 == .normal && q2.toList.map (·.kind) == [.string, .symbol, .symbol, .ident] &&
    q2[0]! == ⟨0, 2, .string⟩ && (scanLine .normal "\"abc\\").2 == .string false 0 &&
    lexKinds "\"-- not a comment\" -- but this is" == [.string, .comment])
  check r "lex: interpolated strings split into string and interp parts"
      (lexKinds "s!\"a{f x}b\"" ==
      [.string, .interp, .ident, .ident, .interp, .string] &&
    (lexSpans "s!\"a{f x}b\"")[0]! == ⟨0, 4, .string⟩ &&
    lexKinds "s!\"{{x}} {g {a := 1}}\"" == [.string, .interp, .ident, .symbol, .ident, .symbol,
      .symbol, .number, .symbol, .interp, .string] &&
    (scanLine .normal "m!\"a {f").2 == .string true 1 &&
    lexKinds "x}\"" (.string true 1) == [.ident, .interp, .string])
  check r "lex: raw strings with hash delimiters"
    (lexSpans "r#\"a \"q\" b\"# x" == #[⟨0, 12, .string⟩, ⟨13, 14, .ident⟩] &&
    (scanLine .normal "r#\"open").2 == .rawString 1 && lexKinds "r\"\\\"" == [.string])
  check r "lex prime vs char" (lexSpans "h' 'a' x'' '\\n'" ==
    #[⟨0, 2, .ident⟩, ⟨3, 6, .char⟩, ⟨7, 10, .ident⟩, ⟨11, 15, .char⟩])
  check r "lex: number literals are spanned whole" (lexSpans "0x1F 1.5e3 x1 2" ==
    #[⟨0, 4, .number⟩, ⟨5, 10, .number⟩, ⟨11, 13, .ident⟩, ⟨14, 15, .number⟩])
  check r "lex guillemets and dotted" (lexSpans "«a b»" == #[⟨0, 5, .ident⟩] &&
    lexSpans "Nat.«a b».succ" == #[⟨0, 3, .ident⟩, ⟨4, 9, .ident⟩, ⟨10, 14, .ident⟩] &&
    lexKinds "α₁ := β" == [.ident, .symbol, .symbol, .ident])
  check r "lex: a #command is one hash-command span"
      (lexSpans "#eval 1" == #[⟨0, 5, .hashCommand⟩, ⟨6, 7, .number⟩] &&
    (lexSpans "  #check x")[0]! == ⟨2, 8, .hashCommand⟩ &&
    lexKinds "#[1]" == [.symbol, .symbol, .number, .symbol] &&
    !(lexKinds "def a := #eval").contains .hashCommand)
  let (a1, ae1) := scanLine .normal "@[simp,"
  let (a2, ae2) := scanLine ae1 "  norm_cast] theorem"
  check r "lex attribute two lines" (ae1 == .attribute 1 && a1 == #[⟨0, 7, .attribute⟩] &&
    ae2 == .normal && a2 == #[⟨2, 12, .attribute⟩, ⟨13, 20, .keyword⟩] &&
    lexKinds "@[simp, norm_cast] lemma" == [.attribute, .keyword])
  check r "lex keyword and sorry" (lexKinds "theorem t : True := by sorry" ==
    [.keyword, .ident, .symbol, .ident, .symbol, .symbol, .keyword, .sorry] &&
    lexKinds "admit stop fun λ ∀ ∃ Type" == [.sorry, .sorry, .keyword, .keyword, .keyword, .keyword,
      .keyword] && lexKinds "theorem.x" == [.ident, .ident])
  -- the cache: edit line 5 of a 20-line buffer
  let buf : Array String := (Array.range 20).map fun i =>
    if i == 2 then "/- comment" else if i == 4 then "-/ def x := 1" else
      s!"def l{i} := \"s\" -- {i}"
  let c0 := LexCache.build buf
  let edited := buf.set! 5 "def l5 := \"edited\""
  let (c1, n1) := c0.rescanN edited 5
  let opened := buf.set! 5 "/- open"
  let (c2, n2) := c0.rescanN opened 5
  let closed := opened.set! 9 "-/"
  let (c3, n3) := c2.rescanN closed 9
  let inner := buf.set! 3 "-/ x := 1 /- reopened"
  let (c4, n4) := c0.rescanN inner 3
  check r "lex cache: an edit rescans only the lines it changes"
      (c0.starts.size == 21 && c0.starts[3]! == .blockComment 1 false &&
    n1 == 1 && c1 == LexCache.build edited && n2 == 15 && c2 == LexCache.build opened &&
    n3 == 11 && c3 == LexCache.build closed && n4 == 1 && c4 == LexCache.build inner)
  -- splices: insert two lines after line 3, delete them again
  let ins := (buf.extract 0 4) ++ #["\"multi", "line\""] ++ buf.extract 4 20
  let (ci, ni) := (c0.insertLines 3 2).rescanN ins 3 5
  let (cd, nd) := (ci.deleteLines 4 2).rescanN buf 4
  check r "lex cache: inserting and deleting lines splices the cache"
      (ci == LexCache.build ins && cd == c0 && ni ≤ 4 && nd ≤ 2)
  -- the fixture ends in `normal`
  match ← (IO.FS.readFile "tests/fixtures/lex_sample.lean").toBaseIO with
  | .ok txt =>
    let lines := (txt.splitOn "\n").toArray
    let c := LexCache.build lines
    check r "lex fixture ends normal" (c.starts.back? == some .normal &&
      c.starts[1]! == .blockComment 1 true && c.starts.size == lines.size + 1)
  | .error _ => check r "lex fixture readable" false
  -- overlay
  let sp := lexSpans "foo -- bar"
  check r "lex: an overlay replaces the spans it covers"
    (overlay sp #[⟨0, 3, .variable⟩] == #[⟨0, 3, .variable⟩, ⟨4, 10, .comment⟩] &&
    overlay sp #[⟨7, 3, .function⟩] == sp &&
    overlay (lexSpans "a.b c") #[⟨2, 1, .property⟩, ⟨3, 2, .function⟩] ==
      #[⟨0, 1, .ident⟩, ⟨2, 3, .property⟩, ⟨3, 4, .function⟩, ⟨4, 5, .function⟩] &&
    overlay sp #[⟨0, 3, .other⟩] == sp)

open Ideil.Lang in
/-- The lexer's time on 10k mixed lines (a timing unit: the `unit-timing` stage runs it under the
timing lock). -/
def lexTiming (r : IO.Ref Result) : IO Unit := do
  let t ← LeanTests.Support.runtimeBit   -- keeps the buffer a runtime value
  let tmpl : Array String := #[
    "theorem foo_bar (h h' : Nat) : h + h' = h' + h := by simp [Nat.add_comm] -- done",
    "/- a block comment that /- nests -/ and",
    "   continues -/ def «x y» := s!\"value {Nat.succ 1} and {{esc}}\" ++ \"str\\n\"",
    "@[simp, norm_cast] lemma t₁ : (0x1F : Nat) = 31 ∧ 1.5e3 = 1500.0 := ⟨rfl, sorry⟩",
    "#eval ['a', '\\n'].length + r#\"raw \"q\"\"#.length",
    "  have : ∀ x : Nat, x = x := fun x => rfl"]
  let big := (Array.range (10000 + t)).map fun i => tmpl[i % tmpl.size]!
  -- CPU time, so a loaded machine does not fail it
  let ((spans, endSt), ms, wall) ← LeanTests.Support.timed (lexAll big)
  LeanTests.Support.say
    note!"lex: 10k lines ({spans} spans) in {ms.msText} ms CPU ({wall.msText} ms wall)"
  LeanTests.Support.boundCheck (boundsOf r) "lex 10k lines < 200 ms" ms (.ofMs 200)
    (strict := true)
  check r "lex 10k lines: the lexer ends in the normal state with over 100,000 spans"
    (endSt == .normal && spans > 100000)

/-! ### Unicode abbreviations (`Ideil.Edit.Abbrev`), pure, on a bare `Buffer`. -/

namespace AbbrevT
open Ideil.Edit.Abbrev

/-- The plain editor action for a key (what `normalKey` would do to the buffer). -/
def plain (b : Buffer) : Key → Buffer
  | .char c => b.insertChar c
  | .enter => b.insertNewline
  | .tab => b.insertInline "  "
  | .backspace => b.backspace
  | _ => b

/-- A miniature of the key pre-dispatch: drives `step` and applies each `Outcome`. -/
def run (ks : List Key) (b : Buffer := {}) : Buffer × Option Pending :=
  ks.foldl (fun (b, p?) k =>
    match p? with
    | none => if startsPending k then (plain b k, some (Pending.begin b.cur)) else (plain b k, none)
    | some p =>
      match step p (textOf b p) k with
      | .keep p' => (plain b k, some p')
      | .replace t off k? =>
        let b := applyReplace b p t off
        (match k? with | some k' => plain b k' | none => b, none)
      | .cancel k' => (plain b k', none)) (b, none)

private def keys (t : String) : List Key := t.toList.map Key.char
private def txt (ks : List Key) : String := (run ks).1.toString

end AbbrevT

open Ideil.Edit.Abbrev Ideil.Lang.Abbrev in
open AbbrevT in
/-- The checks of the Unicode abbreviations. -/
def abbrevTests (r : IO.Ref Result) : IO Unit := do
  let p0 : Pending := Pending.begin ⟨0, 0⟩
  check r "abbrev \\a keeps pending" (step p0 "" (.char 'a') == .keep { p0 with len := 2 } &&
    (run (keys "\\a")).2 == some { p0 with len := 2 })
  -- "alpha" is not a prefix of any other key, so it is replaced as soon as the `a` is typed
  check r "abbrev: typing \\alpha replaces it eagerly"
      (step { p0 with len := 5 } "alph" (.char 'a') == .replace "α"
    none none &&
    txt (keys "\\alpha") == "α" && (run (keys "\\alpha")).1.cur == ⟨0, 1⟩ &&
    (run (keys "\\alpha")).2 == none)
  check r "abbrev: a space after \\to replaces it with the arrow"
      (step { p0 with len := 3 } "to" (.char ' ') == .replace "→" none
    (some (.char ' ')) &&
    txt (keys "\\to ") == "→ " && txt (keys "\\to" ++ [.enter]) == "→\n")
  -- "<", "lam", "N" are complete keys with longer keys after them ("<-", "lambda", "Nat"): they
  -- stay pending and are finalised by space/Tab/Enter or a char that extends no key
  check r "abbrev \\< → ⟨" ((run (keys "\\<")).2.isSome && txt (keys "\\<" ++ [.tab]) == "⟨" &&
    txt (keys "\\< ") == "⟨ " && txt (keys "\\<x") == "⟨x")
  check r "abbrev \\lam → λ" (txt (keys "\\lam ") == "λ " && txt (keys "\\lam" ++ [.tab]) == "λ" &&
    txt (keys "\\lambda") == "λ")
  check r "abbrev \\N → ℕ" (txt (keys "\\N ") == "ℕ " && txt (keys "\\N" ++ [.tab]) == "ℕ")
  check r "abbrev \\\\ → \\" (step p0 "" (.char '\\') == .replace "\\" none none &&
    txt (keys "\\\\") == "\\" &&
    (run (keys "\\\\")).2 == none)
  check r "abbrev: a space after an unknown key cancels it"
      (step { p0 with len := 4 } "foo" (.char ' ') ==
    .cancel (.char ' ') &&
    txt (keys "\\foo ") == "\\foo " && (run (keys "\\foo")).2 == none)
  let (bb, pb) := run (keys "\\a" ++ [.backspace, .char 'b'])
  check r "abbrev backspace then b" (bb.toString == "\\b" && pb == some { p0 with len := 2 } &&
    (run (keys "\\" ++ [.backspace])).1.toString == "" &&
      (run (keys "\\" ++ [.backspace])).2 == none)
  check r "abbrev: Tab finalises a complete abbreviation"
      (step { p0 with len := 3 } "to" .tab == .replace "→" none none &&
    txt (keys "\\to" ++ [.tab]) == "→")
  check r "abbrev tab non-match cancels" (step { p0 with len := 4 } "foo" .tab == .cancel .tab &&
    step p0 "" .tab == .cancel .tab)
  check r "abbrev esc / movement / paste cancel"
    (step { p0 with len := 2 } "a" .esc == .cancel .unknown &&
    step { p0 with len := 2 } "a" .left == .cancel .left &&
    step { p0 with len := 2 } "a" (.paste "x") == .cancel (.paste "x"))
  let sorted := (List.range (table.size - 1)).all fun i => table[i]!.1 < table[i + 1]!.1
  check r "abbrev table sorted, unique" (sorted && table.size > 1500)
  check r "abbrev: a missing key finds no replacement"
      (lookup "zzznotakey" == none && lookup "" == none &&
    !hasLongerKey "foo" && hasLongerKey "lam" && !hasLongerKey "alpha")
  let (bc, pc) := run (keys "x\\<>")
  check r "abbrev: the $CURSOR marker places the cursor inside the replacement"
      (lookup "<>" == some ("⟨⟩", some 1) && bc.toString == "x⟨⟩" &&
    bc.cur == ⟨0, 2⟩ && pc == none)
  let (bv, pv) := run (keys "ab\\to")
  check r "abbrev: a pending abbreviation stays valid in its buffer"
      (pv.any fun p => p.valid bv && textOf bv p == "to" &&
    p.start == ⟨0, 2⟩)

open Ideil.Edit.Abbrev Ideil.Lang.Abbrev in
/-- The abbreviation table's time on 10k lookups, a fifth of them misses (a timing unit). -/
def abbrevTiming (r : IO.Ref Result) : IO Unit := do
  let n := table.size
  let t ← LeanTests.Support.runtimeBit
  let ks := (Array.range (10000 + t)).map fun i =>
    let j := (i * 7919 + 13) % n
    if i % 5 == 0 then table[j]!.1 ++ "#" else table[j]!.1
  let (hits, ms, wall) ← LeanTests.Support.timedPure fun _ =>
    ks.foldl (fun acc k => if (lookup k).isSome then acc + 1 else acc) 0
  LeanTests.Support.say
    note!"abbrev: 10k lookups ({hits} hits) in {ms.msText} ms CPU ({wall.msText} ms wall)"
  LeanTests.Support.boundCheck (boundsOf r) "abbrev 10k lookups < 50 ms" ms (.ofMs 50)
    (strict := true)
  check r "abbrev 10k lookups: at least 8,000 hits" (hits ≥ 8000)
/-! ### Selection, clipboard, undo grouping, tabs, per-path engine updates. -/

private def ev (s : State) (es : List Event) : State × Array Cmd :=
  es.foldl (fun (s, cs) e => let (s', c) := update s e; (s', cs ++ c)) (s, #[])

private def shiftKey (k : Key) : Event := .key k { shift := true }

private def docOf (path text : String) : EditorDoc :=
  { buf := Buffer.ofString text, doc := { path := path } }

/-- The checks of selection, clipboard, undo grouping, tabs and per-path engine updates. -/
def multiDocTests (r : IO.Ref Result) : IO Unit := do
  let s0 : State := State.ofDoc { buf := Buffer.ofString "hello world" }
  -- Shift-Right x3 then typing replaces the three characters
  let (s1, _) := ev s0 [shiftKey .right, shiftKey .right, shiftKey .right]
  check r "selection: shift-right selects the next characters"
      (s1.selection? == some (⟨0, 0⟩, ⟨0, 3⟩) && s1.buf.cur == ⟨0, 3⟩)
  let (s2, _) := ev s1 [.key (.char 'X')]
  check r "selection: typing replaces the selected text"
      (s2.buf.lines == #["Xlo world"] && s2.anchor.isNone)
  check r "replace is one undo step" ((feed s2 [.ctrl 'z']).1.buf.lines == #["hello world"])
  let (s3, _) := ev s1 [.key .backspace]
  check r "selection: backspace deletes the selected text" (s3.buf.lines == #["lo world"])
  check r "selection: Esc and arrow keys clear the selection"
      ((ev s1 [.key .esc]).1.selection?.isNone &&
    (ev s1 [.key .left]).1.selection?.isNone)
  check r "selection: shift-end and shift-home select to the line ends"
      ((ev s0 [shiftKey .endKey]).1.selection? ==
    some (⟨0, 0⟩, ⟨0, 11⟩) &&
    (ev s0 [.key .endKey, shiftKey .home]).1.selection? == some (⟨0, 0⟩, ⟨0, 11⟩))
  -- Ctrl-A, Ctrl-X empties the buffer and emits setClipboard; Ctrl-V asks for a paste
  let (sx, cx) := feed s0 [.ctrl 'a', .ctrl 'x']
  check r "selection: Ctrl-A then Ctrl-X cuts the whole text"
      (sx.buf.lines == #[""] && cx.contains (.setClipboard "hello world") &&
    sx.clipboard == "hello world" && cx.contains .docChanged)
  let (_, cv) := feed sx [.ctrl 'v']
  check r "clipboard: Ctrl-V requests a paste from the host" (cv == #[.requestPaste])
  check r "clipboard: Ctrl-C copies the selection and keeps the text"
      ((feed s1 [.ctrl 'c']).2 == #[.setClipboard "hel"] &&
    (feed s1 [.ctrl 'c']).1.buf.lines == #["hello world"] && (feed s0 [.ctrl 'c']).2.isEmpty)
  check r "clipboard: a paste replaces the selected text"
      ((feed s1 [.paste "J"]).1.buf.lines == #["Jlo world"])
  let sm : State := State.ofDoc { buf := Buffer.ofString "ab\ncd\nef" }
  let smSel := (ev (sm.setBuf (sm.buf.setCursor ⟨0, 1⟩)) [shiftKey .down, shiftKey .down]).1
  check r "selection: a multi-line selection reads and cuts as one text"
      (smSel.buf.textRange ⟨0, 1⟩ smSel.buf.cur == "b\ncd\ne" &&
    (feed smSel [.ctrl 'x']).1.buf.lines == #["af"])
  -- word motions on `foo_bar  (baz)`
  let bw := Buffer.ofString "foo_bar  (baz)"
  let rights := (List.range 5).foldl (fun (acc : List Nat × Buffer) _ =>
    let b := acc.2.wordRight; (acc.1 ++ [b.cur.col], b)) ([], bw)
  check r "motion: word-right stops at each word boundary" (rights.1 == [7, 10, 13, 14, 14])
  let lefts := (List.range 5).foldl (fun (acc : List Nat × Buffer) _ =>
    let b := acc.2.wordLeft; (acc.1 ++ [b.cur.col], b)) ([], bw.moveEnd)
  check r "motion: word-left stops at each word boundary" (lefts.1 == [13, 10, 9, 0, 0])
  let sw : State := State.ofDoc { buf := bw }
  check r "motion: Ctrl-Right moves a word and Ctrl-Shift-Right selects it"
      ((ev sw [.key .right { ctrl := true }]).1.buf.cur ==
    ⟨0, 7⟩ &&
    (ev sw [.key .right { ctrl := true, shift := true }]).1.selection? == some (⟨0, 0⟩, ⟨0, 7⟩))
  check r "motion: the word under the cursor is found"
      (bw.wordAt ⟨0, 2⟩ == (0, 7) && bw.wordAt ⟨0, 11⟩ == (10, 13))
  -- undo grouping: typing `abc` is one step; a movement or a 1 s gap starts a new one
  let (g1, _) := feed s0 [.ctrlEnd]
  let g1 := typeStr g1 "abc"
  check r "typing is one undo step" ((feed g1 [.ctrl 'z']).1.buf.lines == #["hello world"])
  let g2 := typeStr (feed g1 [.left]).1 "d"
  check r "movement breaks the group" ((feed g2 [.ctrl 'z']).1.buf.lines == #["hello worldabc"])
  let (g3, _) := ev s0 [.key .ctrlEnd, .tick 1000, .key (.char 'a'), .tick 1500, .key (.char 'b'),
    .tick 2600, .key (.char 'c')]
  let u1 := (feed g3 [.ctrl 'z']).1
  check r "gap > 1 s splits groups" (g3.buf.lines == #["hello worldabc"] &&
    u1.buf.lines == #["hello worldab"] && (feed u1 [.ctrl 'z']).1.buf.lines == #["hello world"])
  let gd := (feed (typeStr s0 "") [.endKey, .backspace, .backspace, .backspace]).1
  check r "undo: a run of deletions is one undo step"
      (gd.buf.lines == #["hello wo"] && (feed gd [.ctrl 'z']).1.buf.lines ==
    #["hello world"])
  check r "typing then deleting are two steps"
    ((feed (typeStr (feed s0 [.endKey]).1 "xy") [.backspace, .ctrl 'z']).1.buf.lines ==
    #["hello worldxy"])
  -- tabs
  let t0 := State.ofDoc (docOf "a.lean" "aaa")
  let t1 := t0.openDoc (docOf "b.lean" "bbb")
  check r "tabs: opening a document makes it the active tab"
      (t1.docs.size == 2 && t1.active == 1 && t1.buf.lines == #["bbb"] &&
    t1.docCount == 2 && (layout t1).tabBar.h == 1)
  check r "openDoc same path focuses" ((t1.openDoc (docOf "a.lean" "zzz")).docs.size == 2 &&
    (t1.openDoc (docOf "a.lean" "zzz")).active == 0)
  let (t2, c2) := t1.nextTab
  check r "tabs: the next tab wraps around to the first"
      (t2.active == 0 && c2 == #[.docSwitched] && t1.prevTab.1.active == 0)
  let (t3, c3) := ev t1 [.key .pageUp { ctrl := true }]
  check r "tabs: Ctrl-PageUp switches to the previous tab"
      (t3.active == 0 && c3.contains .docSwitched &&
    c3.contains (.setTitle "IDEiL - a.lean"))
  check r "tabs: Alt-2 switches to the second tab"
      ((ev t3 [.key (.char '2') { alt := true }]).1.active == 1 &&
    (ev t3 [.key (.char '2') { alt := true }]).1.buf.lines == #["bbb"])
  let td := (ev t1 [.key (.char 'x')]).1
  check r "tabs: an unsaved document marks the window title with a star"
      ((ev t1 [.key (.char 'x')]).2.contains (.setTitle "IDEiL - b.lean*"))
  let (tc1, cc1) := feed td [.ctrl 'w']
  check r "tabs: closing an unsaved tab asks before closing"
      (tc1.docs.size == 2 && tc1.mode == .confirmClose 1 && cc1.isEmpty &&
    tc1.message ==
      "Unsaved changes in b.lean. Enter saves, Tab and Enter discard, Esc cancels")
  check r "tabs: Esc cancels the close of an unsaved tab" ((feed tc1 [.esc]).1.mode == .normal &&
    (feed tc1 [.esc]).1.docs.size == 2)
  check r "tabs: a second Ctrl-W does not close the unsaved tab"
    ((feed tc1 [.ctrl 'w', .ctrl 'w']).1.docs.size == 2)
  let (tc2, cc2) := feed tc1 [.tab, .enter]
  check r "tabs: Discard closes the unsaved tab"
      (tc2.docs.size == 1 && tc2.active == 0 && tc2.buf.lines ==
    #["aaa"] &&
    cc2 == #[.docSwitched] && tc2.mode == .normal)
  let (tc3, _) := feed tc2 [.ctrl 'w']
  check r "closing the last tab leaves untitled"
    (tc3.docs.size == 1 && tc3.doc.path == "untitled.lean" &&
    tc3.buf.lines == #[""])
  check r "status shows tab index" (((statusText t1).splitOn "[2/2]").length == 2 &&
    ((statusText t0).splitOn "[").length == 1)
  let rt := render td 80 24
  check r "tabs: the tab bar and line numbers are drawn" ((rt.rowText 0).startsWith " a.lean  \
      b.lean* " && (rt.get 0 9).style ==
    Theme.dark.tabActive &&
    (rt.rowText 1).startsWith "   1  xbbb")
  check r "quit asks if any tab dirty" ((feed (td.switchTab 0).1 [.ctrl 'q']).1.mode ==
    .confirmQuit)
  -- late engine answers for another document are dropped
  let tu := t1.applyEngineUpdate { path := some "a.lean", diagnostics := some #[
    { start := ⟨0, 0⟩, stop := ⟨0, 1⟩, severity := .error, message := "x" }],
                                   engineLabel := some "e" }
  check r "engine updates: an update for a stale document is dropped"
      (tu.diagnostics.isEmpty && tu.engineLabel == "e" &&
    tu.docs[0]!.diagnostics.isEmpty)
  let ub : EngineUpdate := { path := some "b.lean", goalsText := some #["g"] }
  check r "update for the active doc applies" ((t1.applyEngineUpdate ub).goalsText == #["g"])
  -- read-only tabs refuse edits
  let tr := t0.openDoc { docOf "Init.lean" "x" with readOnly := true }
  check r "read-only: typing is refused and the document stays clean"
      ((feed tr [.char 'y']).1.buf.lines == #["x"] &&
    (feed tr [.char 'y']).1.message == State.readOnlyMessage && !(feed tr [.char 'y']).1.dirty)
  -- build entries in another tab switch to it; in an unopened file emit openFile
  let ent : BuildEntry := { label := "a.lean:1:2", line := 1, col := 2, isError := true,
                            inOpenFile := false, outLine := 0, file := "a.lean" }
  let tb := t1.applyEngineUpdate { build := some { lines := #["x"], entries := #[ent] } }
  let (tb1, cb1) := feed tb [.ctrl 'e']
  check r "build entry switches tab" (tb1.active == 0 && tb1.buf.cur == ⟨0, 2⟩ && cb1.contains
    .docSwitched)
  let tb2 := t1.applyEngineUpdate
    { build := some { lines := #["x"], entries := #[{ ent with file := "/abs/c.lean" }] } }
  check r "build entry opens file"
    ((feed tb2 [.ctrl 'e']).2 == #[.openFile "/abs/c.lean" false (some ⟨0, 2⟩)])
  -- mouse: press + drag selects, double click selects the word, triple the line
  let sMo : State := State.ofDoc { buf := Buffer.ofString "foo bar\nbaz" }
  let (m1, _) := ev sMo [.mouse { kind := .press, button := .left, col := 6, row := 0 },
    .mouse { kind := .drag, button := .left, col := 9, row := 0 }]
  check r "mouse: a drag across text selects it"
      (m1.selection? == some (⟨0, 0⟩, ⟨0, 3⟩) && m1.drag == some .select)
  check r "mouse: releasing the button ends the drag"
    ((ev m1 [.mouse { kind := .release, button := .left, col := 9, row := 0 }]).1.drag.isNone)
  let (m2, _) :=
    ev sMo [.mouse { kind := .press, button := .left, col := 11, row := 0, clicks := 2 }]
  check r "double click selects word" (m2.selection? == some (⟨0, 4⟩, ⟨0, 7⟩))
  let (m3, _) :=
    ev sMo [.mouse { kind := .press, button := .left, col := 7, row := 0, clicks := 3 }]
  check r "triple click selects line" (m3.selection? == some (⟨0, 0⟩, ⟨1, 0⟩))
  let rs := render m1 80 24
  check r "selection: the selected cells are painted with the selection colour"
      ((rs.get 0 6).style.bg == Theme.dark.selection.bg &&
    (rs.get 0 9).style.bg == .default)

/-! ### Commands, key map, quick pick. -/

/-- Every event the key map could bind: the keys with every modifier combination. -/
def allKeyEvents : Array Event := Id.run do
  let mut ks : Array Key := #[.enter, .tab, .backspace, .delete, .up, .down, .left, .right, .home,
    .endKey, .pageUp, .pageDown, .esc]
  for n in [1:13] do ks := ks.push (.fn n)
  for c in "abcdefghijklmnopqrstuvwxyz /]".toList do ks := ks.push (.ctrl c)
  for c in "abcdefghijklmnopqrstuvwxyz0123456789=-".toList do ks := ks.push (.char c)
  let mut out := #[]
  for k in ks do
    for b in [0:8] do
      out :=
        out.push (Event.key k { shift := b % 2 == 1, alt := (b / 2) % 2 == 1, ctrl := b / 4 == 1 })
  return out

/-- The checks of the commands, the key map and the quick pick. -/
def p1Tests (r : IO.Ref Result) : IO Unit := do
  check r "every command has a title" (Command.all.all fun c => !c.title.isEmpty)
  check r "Command.all has no duplicates"
    (Command.all.all fun c => (Command.all.filter (· == c)).size == 1)
  -- no two commands share a TUI key in the same focus
  let foci : List Focus := [.editor, .sidebar, .infoview, .panel]
  let tui := KeyMap.table.filter (!·.gui)
  let clash := foci.any fun f => tui.any fun a => tui.any fun b =>
    a.scope.allows f && b.scope.allows f && a.cmd != b.cmd &&
      a.matches b.key b.mods && b.matches a.key a.mods
  check r "no TUI key collision per focus" (!clash)
  -- the table round-trips through lookup, and lookup is a function of the table
  -- a row of the macOS GUI only (`Binding.mac`) is looked up in that shell, the others in the
  -- terminal's
  -- (a macOS row with Ctrl is typed as the app receives Cmd: Ctrl and Cmd set)
  let typed (b : Binding) : Mods :=
    let withCtrl := b.mods.ctrl || (match b.key with | .ctrl _ => true | _ => false)
    if b.mac == some true && !b.control && withCtrl then { b.mods with ctrl := true, cmd := true }
    else b.mods
  check r "keymap: every binding is found again by its key" (KeyMap.table.all fun b =>
    foci.all fun f =>
      !b.scope.allows f || KeyMap.lookup f (.key b.key (typed b)) (b.mac == some true) == some
      b.cmd)
  let looked := (allKeyEvents.filterMap fun e => (KeyMap.lookup .editor e).map (e, ·)).size
  check r "lookup covers the table" (looked ≥ tui.size)
  check r "keymap: the keys of go-to-line, infoview and sidebar toggles"
      (KeyMap.lookup .editor (.key (.ctrl 'g')) == some .gotoLine &&
    KeyMap.lookup .editor (.key (.fn 9)) == some .toggleInfoview &&
    KeyMap.lookup .editor (.key (.ctrl 'b')) == some .toggleSidebar &&
    KeyMap.lookup .editor (.key (.fn 7)) == some .build &&
    KeyMap.lookup .editor (.key (.fn 1)) == some .palette &&
    KeyMap.lookup .editor (.key (.ctrl 'e')) == some .nextDiag &&
    KeyMap.lookup .editor (.key (.ctrl 'p') { ctrl := true, shift := true }) == some .palette)
  check r "editing keys only in the editor" (KeyMap.lookup .panel (.key (.ctrl 'd')) == none &&
    KeyMap.lookup .panel (.key (.ctrl 's')) == some .save)
  check r "keymap: the keys listed for a command, terminal and GUI"
      (KeyMap.keysFor .redo == #["Ctrl-Y", "Ctrl-Shift-Z (GUI)"] &&
    KeyMap.tuiKeysFor .nextDiag == #["F8", "Ctrl-E"])
  check r "keymap: the generated key reference lists a command's keys"
      (KeyMap.helpLines.any fun l => l.startsWith "F9 " &&
    (l.splitOn "Toggle Infoview").length == 2)
  -- unimplemented commands say so
  let s0 : State := {}
  check r "commands: an unimplemented command says it is not available"
      (Command.notAvailable .zoomIn |>.startsWith "Not available yet")
  -- fuzzy
  check r "fuzzy: a subsequence of the title matches" (Fuzzy.score "gtl" "Go to Line…" |>.isSome)
  check r "fuzzy: a non-subsequence does not match" (Fuzzy.score "xyz" "Go to Line…" |>.isNone)
  -- palette filter ranks `Go to Line…` first for `go to`
  let (sp, _) := feed s0 [.fn 1]
  let (sp, _) := feed sp ("go to".toList.map Key.char)
  let qp : Option QuickPickState := match sp.overlay
    with | some (.quickPick q) => some q | _ => none
  check r "palette: the filter ranks Go to Line first for the query go to"
     ((qp.bind (·.selected?)).map (·.label) == some "Go to Line…")
  -- Enter runs it: the go-to-line box opens
  let (sl, _) := feed sp [.enter]
  let isLine (s : State) : Bool := match s.overlay
    with | some (.quickPick q) => q.effMode == .line | _ => false
  check r "palette runs a command" (isLine sl)
  -- go to line: preview while typing, Enter keeps it, Esc restores the origin
  let big : State := State.ofDoc { buf := Buffer.ofLines ((Array.range 100).map toString) }
  let big := (feed big [.down, .down]).1
  let (g1, _) := feed big [.ctrl 'g', .char '4', .char '2']
  check r "go to line previews" (g1.buf.cur.line == 41 && isLine g1)
  check r "go to line enter" ((feed g1 [.enter]).1.buf.cur.line == 41 &&
    (feed g1 [.enter]).1.overlay.isNone)
  check r "Esc restores the preview origin" ((feed g1 [.esc]).1.buf.cur.line == 2 &&
    (feed g1 [.esc]).1.overlay.isNone)
  -- quick open `:42` jumps
  let (q1, _) := feed big [.ctrl 'p', .char ':', .char '4', .char '2', .enter]
  check r "quick pick: typing :42 jumps to line 42" (q1.buf.cur == ⟨41, 0⟩ && q1.overlay.isNone)
  let (q2, _) := feed big [.ctrl 'p', .char '>', .char 'r', .char 'e', .char 'd', .char 'r']
  check r "> switches to commands" (match q2.overlay with
    | some (.quickPick q) =>
      q.effMode == .commands && (q.selected?.map (·.label)) == some "Redraw Screen"
    | _ => false)
  let (q3, _) := feed big [.ctrl 't']
  check r "outline asks for symbols" (match q3.overlay with
    | some (.quickPick q) => q.effMode == .symbols && q.emptyText == "Loading symbols…" &&
        (q3.navReq?.map (·.kind)) == some .symbols | _ => false)
  -- the palette is drawn with its title row
  let rp := render sp 80 24
  let rpt := "\n".intercalate ((List.range 24).map rp.rowText)
  check r "palette: the commands palette is drawn with its title and query"
      ((rpt.splitOn QuickPick.commandsTitle).length == 2 &&
    (rpt.splitOn "> go to").length == 2)
  -- Ctrl-K chord
  let (c1, _) := feed s0 [.ctrl 'k']
  check r "chord: Ctrl-K leaves a chord pending" (c1.chord? == some (.ctrl 'k'))
  let (c2, _) := feed c1 [.ctrl 'p']
  check r "chord: Ctrl-K Ctrl-P runs the pin command"
      (c2.chord?.isNone && c2.message.startsWith "Infoview pinned at Ln 1, Col 1")
  check r "chord: an unbound second key reports it and edits nothing"
      ((feed c1 [.char 'x']).1.message == "Ctrl-K x is not bound" &&
    (feed c1 [.char 'x']).1.buf.lines == s0.buf.lines)
  -- Ctrl-H (0x08) is Backspace
  let (sbs, _) := feed (typeStr s0 "ab") (Input.decodeString "\x08").toList
  check r "keys: byte 0x08 deletes like Backspace" (sbs.buf.lines == #["a"])
  -- word motions and Alt-Backspace
  let sw := typeStr s0 "foo bar"
  check r "alt-backspace deletes a word"
    ((update sw (.key .backspace { alt := true })).1.buf.lines == #["foo "])
  check r "esc b moves a word" ((update sw (.key (.char 'b') { alt := true })).1.buf.cur == ⟨0, 4⟩)
/-! ### Editing operations and the abbreviation wiring, through `update`. -/

namespace P2bT

private def st (lines : Array String) (cur : Pos := ⟨0, 0⟩) : State :=
  State.ofDoc { buf := (Buffer.ofLines lines).setCursor cur }

private def keysOf (t : String) : List Key := t.toList.map Key.char

private def ln (s : State) : Array String := s.buf.lines

end P2bT

open P2bT in
open Ideil.Edit in
/-- The checks of the editing operations and the abbreviation wiring. -/
def p2bTests (r : IO.Ref Result) : IO Unit := do
  -- Indent
  check r "indent: lines that open a block are recognised"
      (Indent.opensBlock "theorem t : p := by" && Indent.opensBlock
    "  foo :=" &&
    Indent.opensBlock "fun α' =>" && Indent.opensBlock "  · " && Indent.opensBlock
      "structure S where" &&
    Indent.opensBlock "  ⟨" && Indent.opensBlock "if h₁ then" && Indent.opensBlock "do  ")
  check r "indent: lines that do not open a block are recognised"
      (!Indent.opensBlock "standby" && !Indent.opensBlock
    "def x := 1" &&
    !Indent.opensBlock "theorem t : 1 = 1 := rfl" && !Indent.opensBlock "" && !Indent.opensBlock
      "  exact h₁" &&
    !Indent.opensBlock "undo" && !Indent.opensBlock "x.do")
  let (e1, _) := feed (st #["theorem t : p := by"] ⟨0, 19⟩) [.enter]
  check r "enter after by indents 2" (ln e1 == #["theorem t : p := by", "  "] &&
    e1.buf.cur == ⟨1, 2⟩)
  let (e2, _) := feed (st #["  exact h₁"] ⟨0, 10⟩) [.enter]
  check r "indent: Enter keeps the indent of the line above"
      (ln e2 == #["  exact h₁", "  "] && e2.buf.cur == ⟨1, 2⟩)
  let (e3, _) := feed (st #["def x := 1"] ⟨0, 10⟩) [.enter]
  check r "enter no opener indent 0" (ln e3 == #["def x := 1", ""] && e3.buf.cur == ⟨1, 0⟩)
  let (e4, _) := feed (st #["  foo := α'"] ⟨0, 9⟩) [.enter]
  check r "enter re-indents the right part"
    (ln e4 == #["  foo := ", "    α'"] && e4.buf.cur == ⟨1, 4⟩)
  let (e5, _) := feed (st #["  h₁"] ⟨0, 0⟩) [.enter]
  check r "enter in leading whitespace" (ln e5 == #["", "  h₁"] && e5.buf.cur == ⟨1, 2⟩)
  let (b1, _) := feed (st #["    h₁"] ⟨0, 4⟩) [.backspace]
  let (b2, _) := feed (st #["   α'"] ⟨0, 3⟩) [.backspace]
  let (b3, _) := feed (st #["  ab"] ⟨0, 4⟩) [.backspace]
  check r "backspace to previous stop" (ln b1 == #["  h₁"] && b1.buf.cur == ⟨0, 2⟩ && ln b2 ==
    #["  α'"] &&
    b2.buf.cur == ⟨0, 2⟩ && ln b3 == #["  a"])
  let (t1, _) := feed (st #[" x"] ⟨0, 1⟩) [.tab]
  let (t2, _) := feed (st #["ab"] ⟨0, 2⟩) [.tab]
  let (t3, _) := feed (st #[""]) [.tab]
  check r "tab to next stop" (ln t1 == #["  x"] && t1.buf.cur == ⟨0, 2⟩ && ln t2 == #["ab  "] &&
    ln t3 == #["  "])
  -- Comment
  let (c1, _) := feed (st #["  h₁ : α'"] ⟨0, 4⟩) [.ctrl '/']
  check r "comment: Ctrl-/ comments the cursor line"
      (ln c1 == #["  -- h₁ : α'"] && c1.buf.cur == ⟨0, 7⟩)
  let (c2, _) := feed c1 [.ctrl '/']
  check r "comment: Ctrl-/ uncomments the cursor line"
      (ln c2 == #["  h₁ : α'"] && c2.buf.cur == ⟨0, 4⟩)
  let blk := (st #["def f :=", "  α'", "", "  h₁", "x"] ⟨3, 4⟩).setAnchor (some ⟨0, 0⟩)
  let (c3, _) := feed blk [.ctrl '/']
  check r "comment selection at min indent"
    (ln c3 == #["-- def f :=", "--   α'", "", "--   h₁", "x"] &&
    c3.selection? == some (⟨0, 3⟩, ⟨3, 7⟩))
  let (c4, _) := feed c3 [.ctrl '/']
  check r "comment: Ctrl-/ uncomments a commented selection"
      (ln c4 == #["def f :=", "  α'", "", "  h₁", "x"])
  let (c5, _) := feed ((st #["-- a", "b", "c"] ⟨2, 0⟩).setAnchor (some ⟨0, 0⟩)) [.ctrl '/']
  check r "mixed comments get commented, end at col 0 excluded" (ln c5 == #["-- -- a", "-- b", "c"])
  let (c6, _) := feed c5 [.ctrl 'z']
  check r "comment is one undo step" (ln c6 == #["-- a", "b", "c"])
  -- Words
  let sw := st #["have h₁ : α' := x"] ⟨0, 12⟩
  check r "delete word left unicode" ((update sw (.key .backspace { alt := true })).1.buf.lines ==
    #["have h₁ :  := x"])
  check r "delete word right unicode"
    ((update (st #["have h₁ : α' := x"] ⟨0, 5⟩) (.key (.char 'd') { alt := true })).1.buf.lines ==
    #["have  : α' := x"])
  check r "word left over α'" ((update sw (.key .left { ctrl := true })).1.buf.cur == ⟨0, 10⟩)
  -- LineOps
  let (d1, _) := feed (st #["a", "h₁", "c"] ⟨1, 1⟩) [.ctrl 'd']
  check r "lines: duplicate line copies the cursor line below"
      (ln d1 == #["a", "h₁", "h₁", "c"] && d1.buf.cur == ⟨2, 1⟩)
  let s3 := st #["a", "h₁", "c"] ⟨1, 1⟩
  let (m1, _) := ev s3 [.key .down { alt := true }]
  let (m2, _) := ev s3 [.key .up { alt := true }]
  check r "lines: Alt-Down and Alt-Up move the cursor line"
      (ln m1 == #["a", "c", "h₁"] && m1.buf.cur == ⟨2, 1⟩ &&
    ln m2 == #["h₁", "a", "c"] && m2.buf.cur == ⟨0, 1⟩)
  let (m3, _) := ev s3 [.key .up { alt := true }, .key .up { alt := true }]
  check r "move first line up is a no-op" (ln m3 == #["h₁", "a", "c"])
  let sb := (st #["a", "h₁", "c"] ⟨1, 1⟩).setAnchor (some ⟨0, 0⟩)
  let (m4, _) := ev sb [.key .down { ctrl := true, shift := true }]
  check r "move selected block down" (ln m4 == #["c", "a", "h₁"] && m4.buf.cur == ⟨2, 1⟩ &&
    m4.anchor == some ⟨1, 0⟩)
  check r "move block is one undo step" (ln (feed m4 [.ctrl 'z']).1 == #["a", "h₁", "c"])
  let hm := st #["  α'"] ⟨0, 4⟩
  let (h1, _) := feed hm [.home]
  let (h2, _) := feed h1 [.home]
  let (h3, _) := feed h2 [.home]
  check r "motion: Home toggles between the first non-blank column and column 0"
      (h1.buf.cur.col == 2 && h2.buf.cur.col == 0 && h3.buf.cur.col == 2)
  -- Abbreviations through `update`
  let s0 := st #[""]
  let a1 := typeStr s0 "\\alpha"
  check r "abbrev wired: \\alpha → α" (ln a1 == #["α"] && a1.cur.abbrev?.isNone &&
    a1.pendingAbbrev?.isNone &&
    a1.buf.cur == ⟨0, 1⟩)
  check r "abbrev wired: \\to space" (ln (typeStr s0 "\\to ") == #["→ "])
  check r "abbrev wired: \\< Tab" (ln (feed (typeStr s0 "\\<") [.tab]).1 == #["⟨"])
  check r "abbrev wired: \\to Enter" (ln (feed (typeStr s0 "\\to") [.enter]).1 == #["→", ""])
  check r "abbrev wired: Ctrl-Z restores \\alpha" (ln (feed a1 [.ctrl 'z']).1 == #["\\alpha"] &&
    (feed a1 [.ctrl 'z']).1.cur.abbrev?.isNone)
  let pa := (feed s0 [.paste "\\alpha "]).1
  check r "abbrev wired: paste stays literal" (ln pa == #["\\alpha "] && pa.cur.abbrev?.isNone)
  let pd := typeStr (st #["x"] ⟨0, 1⟩) "\\al"
  check r "abbrev wired: underline range" (pd.pendingAbbrev? == some (⟨0, 1⟩, 3))
  let pe := (feed pd [.esc]).1
  check r "abbrev wired: Esc cancels" (ln pe == #["x\\al"] && pe.pendingAbbrev?.isNone &&
    ln (typeStr pe "pha") == #["x\\alpha"])
  let pl := (feed pd [.left]).1
  check r "abbrev wired: movement cancels" (pl.pendingAbbrev?.isNone && pl.buf.cur == ⟨0, 3⟩)
  let pm :=
    (update pd (.mouse { kind := .press, button := .left, col := State.textLeft, row := 0 })).1
  check r "abbrev wired: mouse cancels" (pm.pendingAbbrev?.isNone && ln (typeStr pm "pha") ==
    #["phax\\al"])
  let pw := (ev pd [.key .left { ctrl := true }]).1
  check r "abbrev wired: command movement drops pending" (pw.pendingAbbrev?.isNone &&
    ln (typeStr (pw.setBuf (pw.buf.setCursor ⟨0, 4⟩)) "pha") == #["x\\alpha"])
  let off := (Command.toggleAbbrev.run s0).1
  check r "abbrev: with abbreviations off the backslash text stays literal"
      (!off.abbrevEnabled && ln (typeStr off "\\alpha") ==
    #["\\alpha"] &&
    (Command.toggleAbbrev.run off).1.abbrevEnabled && Command.toggleAbbrev.title ==
      "Toggle Unicode Abbreviations")
  check r "abbrev wired: a literal \\foo before \\alpha is kept"
      (ln (typeStr s0 "\\foo\\alpha") == #["\\fooα"])
  check r "abbrev wired: backspace shrinks"
    (ln (typeStr (feed (typeStr s0 "\\alph") [.backspace]).1 "ha") == #["α"] &&
    (feed (typeStr s0 "\\alph") [.backspace]).1.pendingAbbrev? == some (⟨0, 0⟩, 4))

/-! ### Highlight cache, layered `drawEditorRow`, brackets, semantic overlay, frame timing. -/

namespace HighlightTests
open Ideil.Lang

private def checkH (r : IO.Ref (Nat × Nat)) (name : String) (ok : Bool) (detail : String := "") :
  IO Unit :=
  countPair r name ok fun _ => failIndented name detail

private def stOf (lines : Array String) (cur : Pos := ⟨0, 0⟩) (cols : Nat := 80)
  (rows : Nat := 24) :
  State :=
  (State.ofDoc { buf := (Buffer.ofLines lines).setCursor cur } cols rows).ensureVisible

/-- `prepareFrame` then `render`. -/
def frame (s : State) : Screen := render s.prepareFrame s.cols s.rows

private def cellAt (scr : Screen) (row col : Nat) : Cell := scr.get row (State.textLeft + col)

/-- The cache after `ensure` everywhere agrees with a fresh `LexCache.build`. -/
def cacheExact (s : State) : Bool :=
  let s := s.modifyDoc fun d => { d with hl := d.hl.ensure d.buf.lines d.buf.lineCount }
  s.cur.hl.lex.starts == (Ideil.Lang.Scan.Cache.build .lean s.buf.lines).starts && s.cur.hl.valid ==
    s.buf.lineCount

private def typeStr (s : State) (t : String) : State :=
  t.toList.foldl (fun s c => (updateKey s (.char c)).1) s

/-- The checks of the highlight cache and the layered row drawing (the frame timing is `timing`). -/
def run (res : IO.Ref (Nat × Nat)) : IO Unit := do
  let r := res
  let kw := (Theme.dark.token .keyword)
  -- 1. cache: invalidation, splice and convergence
  let base := (Array.range 1000).map fun i => s!"def x{i} : Nat := {i} -- c"
  let s0 := (stOf base).prepareFrame
  checkH r "hl first frame lexes the visible prefix" (s0.cur.hl.valid ≥ s0.editorRows &&
    s0.cur.hl.valid < 1000) s!"{s0.cur.hl.valid}"
  -- edit on line 5: only that line is re-lexed (converges at the next line)
  let full := (stOf base ⟨5, 3⟩).modifyDoc fun d => { d with hl := d.hl.ensure d.buf.lines 1000 }
  let s1 := (typeStr full "y").prepareFrame
  checkH r "hl edit converges after one line" (s1.cur.hl.lastLexed == 1 && s1.cur.hl.valid == 1000)
    s!"{s1.cur.hl.lastLexed}"
  -- with only the visible prefix lexed, the edit re-lexes up to the old frontier, no further
  let s1b := (typeStr ((stOf base ⟨5, 3⟩).prepareFrame) "y").prepareFrame
  checkH r "hl edit re-lexes to the visible frontier" (s1b.cur.hl.lastLexed < 30 && cacheExact s1b)
  -- open a block comment on line 2: later lines become comment; close it again
  let s2 := (typeStr ((stOf base ⟨2, 0⟩).prepareFrame) "/-").prepareFrame
  checkH r "hl open comment propagates" (s2.cur.hl.startOfLean 10 == .blockComment 1 false &&
    cacheExact s2)
  let s3 := (updateKey (updateKey s2 .backspace).1 .backspace).1.prepareFrame
  checkH r "hl comment removed resyncs" (s3.cur.hl.startOfLean 10 == .normal && cacheExact s3)
  -- line splits / joins splice the cache; undo (not via `State.edit`) is caught by `ensure`
  let s4 :=
    (feed' ((stOf base ⟨3, 4⟩).prepareFrame) [.enter, .enter, .char '"', .enter]).prepareFrame
  checkH r "hl insert lines splice" (s4.buf.lineCount == 1003 && cacheExact s4 &&
    s4.cur.hl.startOfLean 6 == .string false 0)
  let s5 := (feed' s4 [.ctrl 'z', .ctrl 'z', .ctrl 'z', .ctrl 'z']).prepareFrame
  checkH r "highlight: undo resynchronises the cached line states"
      (s5.buf.lineCount == 1000 && cacheExact s5 && s5.cur.hl.startOfLean 6 ==
    .normal)
  let s6 :=
    (feed' ((stOf base ⟨3, 0⟩).prepareFrame) [.char '/', .char '-', .down, .down, .down,
    .down]).prepareFrame
  let s6 := (feed' s6 [.home, .backspace, .backspace]).prepareFrame
  checkH r "hl join lines inside comment" (cacheExact s6) s!"{s6.buf.lineCount}"
  -- 2. colours (Theme.dark): keyword, comment, string, number
  let sc := stOf #["theorem t : True := trivial -- note", "def s := \"str\" ++ toString 42", ""]
    ⟨2, 0⟩
  let scr := frame sc
  checkH r "highlight: the theorem keyword is drawn in the keyword colour"
    ((cellAt scr 0 0).style.fg == kw.fg && (cellAt scr 0 0).style.bold &&
    (cellAt scr 0 6).style.fg == kw.fg && (cellAt scr 0 8).style.fg == .default)
  checkH r "highlight: a comment is drawn in the comment colour and italic"
      ((cellAt scr 0 30).style.fg == (Theme.dark.token .comment).fg &&
    (cellAt scr 0 30).style.italic)
  checkH r "highlight: string literals are drawn in the string colour"
      ((cellAt scr 1 9).style.fg == (Theme.dark.token .string).fg &&
    (cellAt scr 1 13).style.fg == (Theme.dark.token .string).fg && (cellAt scr 1 15).style.fg ==
      .default)
  checkH r "highlight: a number is drawn in the number colour"
      ((cellAt scr 1 27).style.fg == (Theme.dark.token .number).fg)
  checkH r "no frame data: plain" ((cellAt (render sc 80 24) 0 0).style == {})
  -- a stale frame (edit after prepareFrame) draws plain, not shifted colours
  let stale := typeStr sc.prepareFrame "x"
  checkH r "stale frame data ignored" ((cellAt (render stale 80 24) 0 0).style.fg == .default)
  -- 16 colours: hand-picked
  let scr16 := frame { sc with theme := Theme.dark16 }
  checkH r "highlight: the 16-colour palette colours keyword, comment and string"
      ((cellAt scr16 0 0).style.fg == .std 4 &&
    (cellAt scr16 0 30).style.fg == .std 2 && (cellAt scr16 1 10).style.fg == .std 3)
  -- 3. current line bg
  let th : Theme := { currentLineBg := .rgb 0x28 0x28 0x28 }
  let scl := frame { stOf #["def a := 1", "def b := 2"] ⟨1, 0⟩ with theme := th }
  checkH r "highlight: the current line gets its own background"
      ((cellAt scl 1 0).style.bg == .rgb 0x28 0x28 0x28 &&
    (cellAt scl 1 0).style.fg == kw.fg && (cellAt scl 0 0).style.bg == .default &&
    (cellAt scl 1 40).style.bg == .rgb 0x28 0x28 0x28)
  -- 4. bracket pair: cursor just after `)`, and on `(`; brackets in strings/comments skipped
  let sb := frame (stOf #["f (a (b) \")\" c) -- )"] ⟨0, 15⟩)
  let isB (c : Cell) := c.style.bold && c.style.bg == Theme.dark.bracketMatchBg
  checkH r "highlight: a matching bracket pair is bold on a background"
      (isB (cellAt sb 0 2) && isB (cellAt sb 0 14) &&
    !isB (cellAt sb 0 5) &&
    !isB (cellAt sb 0 10))
  let sb2 := frame (stOf #["f (a (b) c)"] ⟨0, 5⟩)
  checkH r "highlight: the bracket under the cursor is matched"
      (isB (cellAt sb2 0 5) && isB (cellAt sb2 0 7) &&
    !isB (cellAt sb2 0 2))
  let sb3 := frame (stOf #["theorem x : ⟨a,", "  b⟩ := ⟨⟩"] ⟨1, 4⟩)
  checkH r "highlight: bracket matching reaches across lines"
      (isB (cellAt sb3 0 12) && isB (cellAt sb3 1 3))
  let sb4 := frame (stOf #["(a"] ⟨0, 0⟩)
  checkH r "highlight: an unmatched bracket is not marked" (!isB (cellAt sb4 0 0))
  checkH r "brackets matchAt skips comments"
    ((Ideil.Edit.Brackets.matchAt #["(/- ) -/ )"] (fun _ => .normal) ⟨0, 0⟩) ==
    some (⟨0, 0⟩, ⟨0, 9⟩))
  -- 5. trailing whitespace: bg, not on the cursor line
  let st := frame (stOf #["a  ", "b  "] ⟨1, 0⟩)
  checkH r "highlight: trailing whitespace gets a background"
      ((cellAt st 0 1).style.bg == Theme.dark.trailingWsBg &&
    (cellAt st 0 0).style.bg == .default && (cellAt st 1 1).style.bg == .default)
  -- 6. diagnostics keep the std red fg over a keyword; info keeps the token colour
  let sd := (stOf #["theorem t := 1", "def x := 1"] ⟨1, 0⟩).setDiagnostics
    #[{ start := ⟨0, 0⟩, stop := ⟨0, 7⟩, severity := .error, message := "e" },
      { start := ⟨1, 0⟩, stop := ⟨1, 3⟩, severity := .info, message := "i" },
      { start := ⟨1, 4⟩, stop := ⟨1, 5⟩, severity := .info, message := "i" }]
  let sdr := frame sd
  checkH r "diag fg still std red" ((cellAt sdr 0 0).style.fg == Color.red &&
    (cellAt sdr 0 0).style.underline &&
    (cellAt sdr 0 8).style.fg == .default)
  checkH r "info keeps token fg"
    ((cellAt sdr 1 0).style.fg == kw.fg && (cellAt sdr 1 0).style.underline &&
    (cellAt sdr 1 4).style.fg == Color.blue)
  -- 7. semantic overlay only while the line text matches
  let sem (text : String) : SemLines :=
    { toks := #[#[⟨4, 1, .variable⟩]], text := #[text] }
  let ss := stOf #["foo x y"]
  let varFg := (Theme.dark.token .variable).fg
  let ok := frame (ss.modifyDoc fun d => { d with semTokens := some (sem "foo x y") })
  let bad := frame (ss.modifyDoc fun d => { d with semTokens := some (sem "foo x z") })
  checkH r "semantic overlay when text matches" ((cellAt ok 0 4).style.fg == varFg &&
    (cellAt ok 0 6).style.fg == .default)
  checkH r "semantic overlay dropped on changed line" ((cellAt bad 0 4).style.fg == .default)
  -- line shift: one line inserted above, the token still applies to its moved line
  let shifted := frame ((stOf #["", "foo x y"] ⟨0, 0⟩).modifyDoc fun d =>
    { d with semTokens := some (sem "foo x y") })
  checkH r "semantic overlay line shift" ((cellAt shifted 1 4).style.fg == varFg)
  -- the overlay never recolours a comment
  let sco := frame ((stOf #["-- x"]).modifyDoc fun d =>
    { d with semTokens := some { toks := #[#[⟨3, 1, .function⟩]], text := #["-- x"] } })
  checkH r "semantic overlay skips comments"
    ((cellAt sco 0 3).style.fg == (Theme.dark.token .comment).fg)
  -- applyEngineUpdate: only for the active document's path
  let up := ss.applyEngineUpdate { path := some "other.lean", semTokens := some (sem "foo x y") }
  let up2 := ss.applyEngineUpdate { path := some ss.doc.path, semTokens := some (sem "foo x y") }
  checkH r "semTokens for another path dropped"
    (up.cur.semTokens.isNone && up2.cur.semTokens.isSome)
where
  feed' (s : State) (ks : List Key) : State := ks.foldl (fun s k => (updateKey s k).1) s

/-- The frame timing on 50k lines, cursor at the end: the first frame and the frame after a
keystroke (a timing unit: the `unit-timing` stage runs it under the timing lock, where a failure
above the core-count load is reported not comparable). Its checks go through `count`, which holds
them back while the unit runs there. -/
def timing (res : IO.Ref Result) : IO Unit := do
  let checkH (name : String) (ok : Bool) (detail : String) : IO Unit :=
    count res name ok fun _ => failIndented name detail
  let t ← LeanTests.Support.runtimeBit   -- keeps the buffer a runtime value
  let tmpl : Array String := #[
    "theorem foo_bar (h h' : Nat) : h + h' = h' + h := by",
    "  simp [Nat.add_comm] -- done",
    "/-- A doc comment for the next definition. -/",
    "def value (n : Nat) : String := s!\"value {n} and {{esc}}\" ++ \"str\\n\"",
    "@[simp] lemma t₁ : (0x1F : Nat) = 31 := rfl",
    "",
    "example : ∀ x : Nat, x = x := fun x => rfl",
    "  have h : 1 + 1 = 2 := by decide"]
  let big := (Array.range (50000 + t)).map fun i => tmpl[i % tmpl.size]!
  let sBig := stOf big ⟨big.size - 1, 0⟩
  -- the bounds are on this process's CPU time (`LeanTests.Support.timed`; the wall time when `ps`
  -- cannot be run), so other processes loading the machine do not fail them (wall 155 ms, CPU
  -- 140 ms with 40 busy loops on an Apple M2 Ultra; alone both 118–126 ms)
  -- the first frame twice, the shorter counting (a burst of load on the shared caches): a slow
  -- frame is slow in both
  let first (s0 : State) : IO (State × Screen) := IO.lazyPure fun _ =>
    let s1 := s0.prepareFrame
    (s1, render s1 80 24)
  let ((sBig, scrBig), f1a, w1a) ← LeanTests.Support.timed (first sBig)
  let (_, f1b, w1b) ← LeanTests.Support.timed (first sBig)
  let f1 := LeanTests.Support.Span.least #[f1a, f1b]
  let w1 := LeanTests.Support.Span.least #[w1a, w1b]
  -- a keystroke at the end: incremental
  let sBig2 := typeStr sBig "x"
  let ((sBig2, scrBig2), f2, w2) ← LeanTests.Support.timed (first sBig2)
  let again := note!" (the two tries {f1a.msText} and {f1b.msText} ms CPU)"
  LeanTests.Support.say
    note!"highlight: 50k lines, cursor at end: first frame {f1.msText} ms CPU ({w1.msText} ms \
    wall){again}, lexed {sBig.cur.hl.lastLexed}, frame after a keystroke {f2.msText} ms CPU \
    ({w2.msText} ms wall)"
  -- the first frame lexes at most the frame's budget past the exact states (`FarLex.budget`, 1,000
  -- lines; the rest in a task) and the 24 rows it shows: 0–20 ms CPU (`cpuMs` counts in steps of
  -- 10 ms) where lexing all 50k lines took 118–126 ms on an Apple M2 Ultra, so 50 ms guards the
  -- budget with room for the load
  let budget := ({} : Ideil.UI.FarLex).budget
  checkH "50k first frame lexes within the frame's budget"
    (sBig.cur.hl.lastLexed ≤ budget + 24 && (scrBig.get 0 0).ch != '\x00')
    s!"lexed {sBig.cur.hl.lastLexed} (budget {budget})"
  LeanTests.Support.boundCheck checkH "50k first frame < 50 ms" f1 (.ofMs 50)
    note!"CPU time; {w1.msText} ms wall{again}" (strict := true)
  checkH "50k keystroke frame lexes at most two lines"
    (sBig2.cur.hl.lastLexed ≤ 2 && (scrBig2.get 0 0).ch != '\x00')
    s!"lexed {sBig2.cur.hl.lastLexed}"
  LeanTests.Support.boundCheck checkH "50k keystroke frame < 100 ms" f2 (.ofMs 100)
    note!"CPU time; {w2.msText} ms wall" (strict := true)

end HighlightTests

/-! ### Find bar, panel tabs, diagnostics navigation, navigation stack. -/

private def kev (s : State) (es : List (Key × Mods)) : State × Array Cmd :=
  es.foldl (fun (s, cs) (k, m) => let (s', c) := s.keyEvent k m; (s', cs ++ c)) (s, #[])

private def findOf (s : State) : FindState := s.find?.getD {}

/-- The checks of the find bar, panel tabs, diagnostics navigation and the navigation stack. -/
def p4Tests (r : IO.Ref Result) : IO Unit := do
  -- search: literal, smart case, non-overlapping, cap
  let ls := #["foo Foo FOO", "xfoofoo", "nothing"]
  check r "find smart case insensitive" ((Find.search ls "foo").1.size == 5)
  check r "find smart case sensitive" ((Find.search ls "Foo").1 == #[(⟨0, 4⟩, ⟨0, 7⟩)])
  check r "find: matches do not overlap" ((Find.search #["aaaa"] "aa").1.size == 2)
  check r "find: the number of matches is capped"
    ((Find.search #["aaaa"] "a" 3) ==
    (#[(⟨0, 0⟩, ⟨0, 1⟩), (⟨0, 1⟩, ⟨0, 2⟩), (⟨0, 2⟩, ⟨0, 3⟩)], true))
  check r "find: columns count characters in Unicode text"
    ((Find.search #["α β α"] "α").1 == #[(⟨0, 0⟩, ⟨0, 1⟩), (⟨0, 4⟩, ⟨0, 5⟩)])
  let capped : FindState :=
    { query := "a", hits := #[(⟨0, 0⟩, ⟨0, 1⟩)], capped := true, current := some 0 }
  check r "find: the count text for capped and empty results" (capped.countText == "1/10000+" &&
    ({ query := "zz" } : FindState).countText == "No results")
  -- Ctrl-F, typing searches from the cursor; Enter / Down next, Up prev, wrap-around
  let s0 : State := State.ofDoc { buf := (Buffer.ofString "ab x\nab ab\nzz ab").setCursor ⟨1, 1⟩ }
  let (f1, _) := feed s0 [.ctrl 'f', .char 'a', .char 'b']
  check r "find opens and searches" ((findOf f1).hits.size == 4 && (findOf f1).current == some 2 &&
    -- the count is on the bar only
    f1.buf.cur == ⟨1, 3⟩ && f1.message == "" && (findOf f1).countText == "3/4")
  check r "find bar shrinks the editor" (f1.editorRows == 21 && (layout f1).find == ⟨0, 21, 80, 1⟩)
  let (f2, _) := feed f1 [.enter]
  let (f3, _) := feed f2 [.enter]
  -- find wraps around
  check r "find: next match wraps to the first" (f2.buf.cur == ⟨2, 3⟩ && f3.buf.cur == ⟨0, 0⟩ &&
    (findOf f3).countText == "1/4")
  let (f4, _) := feed f3 [.up]
  check r "find: previous match wraps to the last"
      (f4.buf.cur == ⟨2, 3⟩ && (findOf f4).countText == "4/4")
  check r "find F3 / Shift-F3" ((kev f3 [(.fn 3, {})]).1.buf.cur == ⟨1, 0⟩ &&
    (kev f3 [(.fn 3, { shift := true })]).1.buf.cur == ⟨2, 3⟩)
  check r "find esc keeps the place after Enter" ((feed f3 [.esc]).1.buf.cur == ⟨0, 0⟩ &&
    (feed f3 [.esc]).1.find?.isNone && (feed f3 [.esc]).1.findLast == "ab")
  check r "find esc restores origin without Enter" ((feed f1 [.esc]).1.buf.cur == ⟨1, 1⟩)
  check r "find: the match and current-match hooks report the hits"
      (f1.findMatches?.map (·.size) == some 4 && f1.findCurrent? ==
    some (⟨1, 3⟩, ⟨1, 5⟩))
  let rf1 := render f1.prepareFrame 80 24
  check r "find: the find bar is drawn with its count"
      ((rf1.rowText 21).startsWith " Find:    ab" &&
    ((rf1.rowText 21).splitOn "3/4").length == 2 && rf1.cursor == some (21, 12))
  -- matches follow edits made with the bar unfocused
  let ed := f1.setFind { findOf f1 with focused := false }
  let (ed1, _) := feed ed [.char 'a', .char 'b']
  check r "find: the hits follow edits of the text" ((findOf ed1).hits.size == 5)
  check r "esc closes an unfocused bar first" ((feed ed1 [.esc]).1.find?.isNone)
  -- replace: second Ctrl-F shows the replace row; Enter replaces one and advances
  let (r1, _) := feed f1 [.ctrl 'f', .char 'Z']
  check r "find: Ctrl-H opens the replace row"
      ((findOf r1).showReplace && (findOf r1).field == .replace &&
    (findOf r1).replacement == "Z" && r1.editorRows == 20)
  let (r2, _) := feed r1 [.enter]
  check r "find: replace one changes the current match"
      (r2.buf.lines == #["ab x", "ab Z", "zz ab"] && (findOf r2).hits.size == 3 &&
    r2.buf.cur == ⟨2, 3⟩)
  -- Alt-Enter replaces all, one undo step
  let (ra, _) := kev r1 [(.enter, { alt := true })]
  check r "find: replace all changes every match"
      (ra.buf.lines == #["Z x", "Z Z", "zz Z"] && (findOf ra).hits.isEmpty &&
    ra.message.startsWith "Replaced 4 occurrences")
  let (ru, _) := feed ra [.esc, .ctrl 'z']
  check r "replace all is one undo step" (ru.buf.lines == s0.buf.lines)
  -- diagnostics navigation by position, wrapping; equal starts in order
  let dg (l c : Nat) (m : String) : Diag :=
    { start := ⟨l, c⟩, stop := ⟨l, c + 1⟩, severity := .error, message := m }
  let sd := (State.ofDoc { buf := Buffer.ofString "aaaaaa\nbbbbbb\ncccccc" }).setDiagnostics
    #[dg 2 0 "third", dg 0 5 "first", dg 1 1 "second"]
  let (d1, _) := feed sd [.fn 8]
  let (d2, _) := feed d1 [.fn 8]
  let (d3, _) := feed d2 [.fn 8]
  let (d4, _) := feed d3 [.fn 8]
  check r "diagnostics: F8 visits the diagnostics in order"
      (d1.buf.cur == ⟨0, 5⟩ && d2.buf.cur == ⟨1, 1⟩ && d3.buf.cur == ⟨2, 0⟩ &&
    d4.buf.cur == ⟨0, 5⟩ && d2.message == "error 2/3: second")
  let (p1, _) := kev d1 [(.fn 8, { shift := true })]
  let (p2, _) := kev p1 [(.fn 8, { shift := true })]
  check r "diagnostics: Shift-F8 visits them in reverse order"
      (p1.buf.cur == ⟨2, 0⟩ && p2.buf.cur == ⟨1, 1⟩ && p1.message ==
    "error 3/3: third")
  check r "diagnostics: Ctrl-E acts as F8" ((feed sd [.ctrl 'e']).1.buf.cur == ⟨0, 5⟩)
  let sdup := sd.setDiagnostics #[dg 0 1 "a", dg 0 1 "b"]
  let (u1, _) := feed sdup [.fn 8]
  let (u2, _) := feed u1 [.fn 8]
  check r "diagnostics: F8 visits diagnostics that start together"
      (u1.message == "error 1/2: a" && u2.message == "error 2/2: b")
  -- Problems: F10 shows the tab; the open docs' diagnostics and build entries of other files
  let ent : BuildEntry := { label := "Other.lean:3:4", line := 3, col := 4, isError := true,
                            inOpenFile := false, outLine := 0, file := "/abs/Other.lean" }
  let sp := sd.applyEngineUpdate
    { build := some { lines := #["error: Other.lean:3:4: bad thing"], entries := #[ent] } }
  let (pp, _) := feed sp [.fn 10]
  check r "problems: F10 shows the Problems tab with every document's entries"
      (pp.build.visible && pp.panel.tab == .problems &&
    pp.problems.size == 4 &&
    -- place first, 1-based
    (pp.problems[3]!).message == "bad thing" && (pp.problems[3]!).row ==
      "Other.lean:3:5 error: bad thing")
  let rp := render pp 80 24
  check r "problems header and rows"
    ((rp.rowText 14).startsWith "  Build [Problems (4)] References" &&
    (rp.rowText 15).startsWith " untitled.lean:1:6 error: first")
  check r "problems: a second F10 hides the panel" (!(feed pp [.fn 10]).1.build.visible)
  let (pj, pjc) := feed pp [.fn 6, .down, .down, .down, .enter]
  check r "problems jump to another file emits openFile"
    (pjc == #[.openFile "/abs/Other.lean" false (some ⟨2, 4⟩)] &&
    pj.focus == .editor && pj.nav.back.size == 1)
  let (pk, _) := feed pp [.fn 6, .down, .enter]
  check r "problems jump in file" (pk.buf.cur == ⟨1, 1⟩ && pk.focus == .editor)
  let (pt, _) := feed pp [.fn 6, .right]
  check r "panel: the tabs switch between problems and references"
    (pt.panel.tab == .references && ((render pt 80 24).rowText 15).startsWith " No references")
  let clickTab := (update pp (.mouse { kind := .press, button := .left, col := 3, row := 14 })).1
  check r "click on a tab" (clickTab.panel.tab == .build)
  let clickRow :=
    (update pp (.mouse { kind := .press, button := .left, col := 3, row := 16, clicks := 2 })).1
  check r "double click on a row jumps" (clickRow.buf.cur == ⟨1, 1⟩)
  let refs := pp.panel.setReferences #[(("a.lean" : System.FilePath), ⟨0, 1⟩, "x")]
  check r "panel: setting references selects the references tab"
      (refs.tab == .references && refs.refs.size == 1)
  -- navigation stack: go to line pushes; Alt-Left / Ctrl-O back, Alt-Right forward
  let sn : State := State.ofDoc { buf := Buffer.ofLines ((Array.range 30).map toString) }
  let (n1, _) := feed sn [.ctrl 'g', .char '2', .char '0', .enter]
  let (n2, _) := kev n1 [(.left, { alt := true })]
  let (n3, _) := kev n2 [(.right, { alt := true })]
  check r "nav back / forward" (n1.buf.cur.line == 19 && n2.buf.cur == ⟨0, 0⟩ &&
    n3.buf.cur.line == 19 &&
    (feed n1 [.ctrl 'o']).1.buf.cur == ⟨0, 0⟩)
  check r "navigation: back with an empty history says so"
      ((feed sn [.ctrl 'o']).1.message == "No earlier location")
  let big := (List.range 150).foldl (fun (n : NavStack) i => n.push ⟨"a", ⟨i, 0⟩⟩) {}
  check r "navigation: the history keeps at most 100 locations"
      (big.back.size == 100 && big.back[0]!.pos.line == 50)

/-! ### The infoview. -/

namespace InfoviewTests
open Infoview

private def twoGoals : UIGoals := { goals := #[
  { userName? := some "left", type := "p", hyps := #[
      { names := #["p", "q"], type := "Prop" },
      { names := #["inst"], type := "Decidable p", isInstance := true },
      { names := #["hp"], type := "p", isInserted := true },
      { names := #["h"], type := "a very long hypothesis type that wraps around" }] },
  { type := "q", hyps := #[{ names := #["hq"], type := "q", isRemoved := true }] }] }

private def diag1 : Diag :=
  { start := ⟨11, 0⟩, stop := ⟨11, 10⟩, severity := .error, message := "unsolved goals\ncase left" }

private def st0 : InfoviewState := ({} : InfoviewState).apply twoGoals ⟨11, 4⟩ #[diag1]

private def golden : Array String := #[
  " Infoview  Ln 12, Col 5",
  " ▾ Tactic state (2 goals)",
  "   ▾ case left",
  "     p q : Prop",
  "     inst : Decidable p",
  "   + hp : p",
  "     h : a very long hypothesis type",
  "    that wraps around",
  "     ⊢ p",
  "   ▾ goal 2",
  "   - hq : q",
  "     ⊢ q",
  " ▾ Messages (1)",
  "   error: unsolved goals",
  "     case left",
  " ▸ All messages (1)"]

private def strs (st : InfoviewState) (w : Nat := 40) : Array String := rowStrings
  (st.render Theme.dark w)

/-- The checks of the infoview. -/
def run (r : IO.Ref Result) : IO Unit := do
  let rows := st0.render Theme.dark 40
  check r "infoview: the rows match the recorded rows" (rowStrings rows == golden)
  if rowStrings rows != golden then IO.eprintln s!"{rowStrings rows}"
  check r "infoview rows are width cells" (rows.all (·.size == 40))
  let tg := st0.rowToggles 40
  check r "rowToggles agrees with render" (tg.size == rows.size &&
    tg[1]! == some (.section .tacticState) && tg[2]! == some (.goal 0) && tg[9]! ==
      some (.goal 1) &&
    tg[12]! == some (.section .messages) && tg[15]! == some (.section .allMessages) &&
    tg[3]! == none && tg[0]! == none)
  -- styles: instance dimmed, `+` green, target bold cyan
  check r "infoview: the rows carry their styles"
      (rows[4]![5]!.style == Theme.dark.dim && rows[5]![3]!.style.fg ==
    Color.green &&
    rows[8]![5]!.ch == '⊢' && rows[8]![5]!.style.bold && rows[8]![5]!.style.fg == Color.cyan &&
    rows[10]![3]!.ch == '-')
  -- toggles
  let c := st0.toggle (.goal 0)
  check r "toggle collapses a goal" ((strs c).size == golden.size - 5 && (strs c)[2]! ==
    "   ▸ case left" &&
    (strs c)[3]! == "     ⊢ p" && (strs (c.toggle (.goal 0))) == golden)
  let a := st0.toggle (.section .allMessages)
  check r "infoview: all messages expand to their lines" ((strs a).back? == some "   L12:C1 \
      error: unsolved goals")
  let t := st0.toggle (.section .tacticState)
  check r "infoview: collapsing a section hides its rows" ((strs t)[1]! == " ▸ Tactic state (2 \
      goals)" && (strs t).size == 6 &&
    (t.rowToggles 40).size == (strs t).size)
  -- Enter toggles the row under `sel`; Down moves it
  let e := (st0.update .down 40 10).update .enter 40 10
  check r "Enter toggles the selected goal" (e.sel == 2 && e.isCollapsed (.goal 0))
  check r "Enter on a section" ((st0.update .enter 40 10).isCollapsed (.section .tacticState))
  -- scroll bounds: body of 5 rows
  let down := (List.range 40).foldl (fun s _ => s.update .down 40 5) st0
  check r "infoview: scrolling down stops at the last row"
      (down.sel == golden.size - 1 && down.scroll == st0.maxScroll 40 5 &&
    st0.maxScroll 40 5 == golden.size - 1 - 5 && down.sel < down.scroll + 1 + 5)
  let up := (List.range 40).foldl (fun s _ => s.update .up 40 5) down
  check r "infoview: scrolling up stops at the first row" (up.sel == 1 && up.scroll == 0)
  check r "infoview: End and Home move to the last and first rows"
      ((st0.update .endKey 40 5).sel == golden.size - 1 &&
    ((st0.update .endKey 40 5).update .home 40 5).scroll == 0)
  -- stale and pin markers in the title
  check r "infoview: a stale infoview says it is updating" ((strs { st0 with stale := true })[0]! ==
    " Infoview  Ln 12, Col 5  (updating…)")
  check r "infoview: a pinned infoview says so in its title"
    ((strs (st0.togglePin ⟨11, 4⟩))[0]! == " Infoview  Ln 12, Col 5  [pinned]" &&
    ((st0.togglePin ⟨1, 1⟩).togglePin ⟨2, 2⟩).pinned.isNone)
  check r "infoview: new goals clear the stale mark"
    (({ st0 with stale := true }.apply twoGoals ⟨0, 0⟩ #[]).stale == false)
  -- no goals, nothing at cursor, term goal, plain pseudo-goal
  check r "infoview: an empty state shows No goals"
    (strs ({} : InfoviewState) == #[" Infoview  Ln 1, Col 1", " ▾ Tactic state", "   No goals"])
  check r "infoview: a goals note is shown instead of goals"
    ((strs ({ goals := { note? := some "No goals at cursor" } } : InfoviewState))[2]! ==
    "   No goals at cursor")
  check r "infoview: a term goal shows the expected type"
    ((strs ({ goals := { isTermGoal := true, goals := #[{ type := "Nat" }] } } : InfoviewState)) ==
    #[" Infoview  Ln 1, Col 1", " ▾ Expected type", "   ▾ goal 1", "     ⊢ Nat"])
  check r "infoview: a plain pseudo-goal shows its text"
    ((strs ({ goals := { goals := #[{ type := "hq : q\n⊢ q", goalPrefix := "" }] } } :
    InfoviewState)) ==
    #[" Infoview  Ln 1, Col 1", " ▾ Tactic state (1 goal)", "     hq : q", "     ⊢ q"])
  check r "infoview: goals convert to plain lines"
      (twoGoals.toLines.contains "⊢ p" && ({} : UIGoals).toLines == #["No goals"])
  check r "infoview: wrapLine wraps long lines with an indent"
      (wrapLine 10 "aaaa bbbb cccc" == #["aaaa bbbb", "    cccc"])
  -- State: goals update, pin freezes pos, auto-show, Ctrl-K Ctrl-P, pane keys, width
  let s0 : State := State.ofDoc
    { buf := Buffer.ofLines #["theorem t : True := by", "  trivial", ""] } 100 30
  let sA := s0.applyEngineUpdate { goals := some (twoGoals, ⟨1, 2⟩) }
  check r "infoview: the infoview shows itself once when goals arrive"
      (sA.showGoals && sA.cur.info.autoShown &&
    sA.cur.goalsText.contains "⊢ p")
  let sH := (feed sA [.fn 9]).1
  check r "auto-show does not come back" (!sH.showGoals &&
    !(sH.applyEngineUpdate { goals := some (twoGoals, ⟨1, 2⟩) }).showGoals)
  check r "no auto-show when narrow or empty" (!(({ s0 with cols := 50 } : State).applyEngineUpdate
      { goals := some (twoGoals, ⟨1, 2⟩) }).showGoals &&
    !(s0.applyEngineUpdate { goals := some ({}, ⟨0, 0⟩) }).showGoals &&
    !(s0.applyEngineUpdate
      { path := some "other.lean", goals := some (twoGoals, ⟨1, 2⟩) }).showGoals)
  let sP := (feed (sA.setBuf (sA.buf.setCursor ⟨1, 2⟩)) [.ctrl 'k', .ctrl 'p']).1
  let sP2 := (feed sP [.up, .endKey]).1
  check r "infoview: pinning freezes the position shown"
      (sP.cur.info.pinned == some ⟨1, 2⟩ && sP2.buf.cur == ⟨0, 22⟩ &&
    sP2.cur.info.pos == ⟨1, 2⟩ && sP2.infoState.pinned == some ⟨1, 2⟩ &&
    (((render sP2 100 30).rowText 0).splitOn "│ Infoview  Ln 2, Col 3  [pinned]").length == 2)
  let sU := (feed sP2 [.ctrl 'k', .ctrl 'p']).1
  check r "infoview: unpinning releases the position"
      (sU.cur.info.pinned.isNone && sU.message == "Infoview unpinned")
  let sS := sA.applyEngineUpdate { infoStale := some true }
  check r "stale from the engine" (sS.cur.info.stale &&
    !(sS.applyEngineUpdate { goals := some (twoGoals, ⟨1, 2⟩) }).cur.info.stale)
  let sF := (feed sA [.fn 6, .down, .enter]).1
  check r "F6 Down Enter collapses a goal" (sF.focus == .infoview && sF.cur.info.isCollapsed
    (.goal 0) &&
    (((render sF 100 30).rowText 2).splitOn "▸ case left").length == 2)
  let sF2 := (feed sF [.esc]).1
  check r "Esc returns from the infoview" (sF2.focus == .editor && sF2.cur.info.isCollapsed
    (.goal 0))
  let sN := (update (feed sA [.fn 6]).1 (.key .left { ctrl := true, shift := true })).1
  let sWd := (update (feed sA [.fn 6]).1 (.key .right { ctrl := true, shift := true })).1
  check r "infoview width when focused" (sN.prefs.infoWidth == 38 && sWd.prefs.infoWidth == 42 &&
    (update sA (.key .left { ctrl := true, shift := true })).1.prefs.infoWidth == 40)
  check r "messages at the cursor line"
    ((sA.setDiagnostics
    #[{ diag1 with start := ⟨0, 0⟩, stop := ⟨0, 3⟩ }]).infoState.messagesAt.size == 1 &&
    (sA.setDiagnostics #[diag1]).infoState.messagesAt.isEmpty)

end InfoviewTests

/-! ### Infoview mouse interactions (press on toggles and message rows, Left/Right). -/

namespace InfoviewMouseTests
open Infoview InfoviewTests

/-- The checks of the infoview's mouse interactions. -/
def run (r : IO.Ref Result) : IO Unit := do
  let s0 : State := State.ofDoc
    { buf := Buffer.ofLines #["theorem t : True := by", "  trivial", "  simp", ""] } 100 30
  let sA := s0.applyEngineUpdate { goals := some (twoGoals, ⟨1, 2⟩) }
  let rc := (layout sA).infoview
  let press (s : State) (row : Nat) : State × Array Cmd :=
    update s (.mouse { kind := .press, button := .left, col := rc.x + 3, row })
  let rowOf (s : State) (t : Toggle) : Nat :=
    ((s.infoState.rowToggles s.infoWidth).findIdx? (· == some t)).getD 0
  -- press on `▾ Tactic state` collapses it, a second press expands it
  let (p1, c1) := press sA (rc.y + 1)
  check r "press on Tactic state collapses" (p1.focus == .infoview && p1.cur.info.sel == 1 &&
    p1.cur.info.isCollapsed (.section .tacticState) && c1.isEmpty &&
    (((render p1 100 30).rowText (rc.y + 1)).splitOn "▸ Tactic state").length == 2)
  let (p2, _) := press p1 (rc.y + 1)
  check r "infoview: a second press on a collapsed section expands it"
      (!p2.cur.info.isCollapsed (.section .tacticState) &&
    (((render p2 100 30).rowText (rc.y + 1)).splitOn "▾ Tactic state").length == 2)
  -- a goal header row collapses that goal
  let (pg, _) := press sA (rc.y + 2)
  check r "press on case left" (pg.cur.info.isCollapsed (.goal 0) && pg.cur.info.sel == 2)
  -- a hypothesis row only selects; the title row only focuses
  let (ph, _) := press sA (rc.y + 3)
  check r "press on a hypothesis only selects" (ph.focus == .infoview && ph.cur.info.sel == 3 &&
    ph.cur.info.collapsed == sA.cur.info.collapsed && ph.buf.cur == sA.buf.cur)
  let (pt, _) := press sA rc.y
  check r "press on the title only focuses" (pt.focus == .infoview &&
    pt.cur.info.collapsed == sA.cur.info.collapsed && pt.cur.info.sel == sA.cur.info.sel)
  -- All messages: press expands it, a press on a message row jumps to the diagnostic start
  let d : Diag :=
    { start := ⟨2, 2⟩, stop := ⟨2, 6⟩, severity := .error, message := "simp made no progress" }
  let sM := sA.setDiagnostics #[d]
  let am := rowOf sM (.section .allMessages)
  let (m1, _) := press sM (rc.y + am)
  check r "press expands All messages"
    (am > 0 && !m1.cur.info.isCollapsed (.section .allMessages) &&
    (m1.infoState.rowTargets m1.infoWidth)[am + 1]? == some (some ⟨2, 2⟩))
  let (m2, _) := press m1 (rc.y + am + 1)
  check r "press on an All messages row jumps" (m2.buf.cur == ⟨2, 2⟩ && m2.nav.back.size ==
    m1.nav.back.size + 1 &&
    m2.focus == .editor && m2.showGoals && !m2.cur.info.isCollapsed (.section .allMessages))
  check r "Go Back after the jump" (m2.navBack.1.buf.cur == m1.buf.cur)
  -- Messages (cursor line): its rows jump too; Enter on a message row jumps
  let sC := (sM.setCursorAt ⟨2, 0⟩)
  let ms := rowOf sC (.section .messages)
  let (c2, _) := press sC (rc.y + ms + 1)
  check r "press on a Messages row jumps" (ms > 0 && c2.buf.cur == ⟨2, 2⟩)
  let e1 := m1.setInfo { m1.infoState with sel := am + 1 }  -- the press left the focus in the pane
  let (e2, _) := feed e1 [.enter]
  check r "Enter on an All messages row jumps" (e2.buf.cur == ⟨2, 2⟩ && e2.focus == .editor &&
    e2.nav.back.size == e1.nav.back.size + 1)
  -- Left / Right on the selected row (F6, Down: `case left`)
  let (k0, _) := feed sA [.fn 6, .down]
  let (k1, _) := feed k0 [.left]
  let (k2, _) := feed k1 [.left]
  let (k3, _) := feed k2 [.right]
  let (k4, _) := feed k3 [.right]
  check r "Left collapses, Right expands"
    (k0.cur.info.sel == 2 && k1.cur.info.isCollapsed (.goal 0) &&
    k2.cur.info.isCollapsed (.goal 0) && !k3.cur.info.isCollapsed (.goal 0) &&
      !k4.cur.info.isCollapsed (.goal 0) &&
    k4.focus == .infoview && k4.buf.cur == sA.buf.cur)
  let (k5, _) := feed k0 [.down, .left, .right]
  check r "Left/Right on a hypothesis do nothing" (k5.cur.info.sel == 3 &&
    k5.cur.info.collapsed == sA.cur.info.collapsed)
  -- collapsed `case left` survives goals of the same count, is reset when the count changes
  let cl := st0.toggle (.goal 0)
  let oneGoal : UIGoals := { goals := #[{ userName? := some "left", type := "p" }] }
  check r "collapsed goal survives same count"
    ((cl.apply twoGoals ⟨1, 0⟩ #[]).isCollapsed (.goal 0))
  check r "collapsed goal reset on new count"
    (!(cl.apply oneGoal ⟨1, 0⟩ #[]).isCollapsed (.goal 0) &&
    (cl.apply oneGoal ⟨1, 0⟩ #[]).isCollapsed (.section .allMessages))
  let sG := (feed sA [.fn 6, .down, .left]).1
  check r "collapsed goal survives a goals update"
    ((sG.applyEngineUpdate { goals := some (twoGoals, ⟨1, 2⟩) }).cur.info.isCollapsed (.goal 0) &&
    !(sG.applyEngineUpdate { goals := some (oneGoal, ⟨1, 2⟩) }).cur.info.isCollapsed (.goal 0))
  -- the wheel scrolls and leaves `sel`
  let plain60 : UIGoal :=
    { type := "\n".intercalate ((List.range 60).map toString), goalPrefix := "" }
  let sW := (feed (sA.applyEngineUpdate { goals := some ({ goals := #[plain60] }, ⟨1, 2⟩) })
    [.fn 6, .down, .down]).1
  let (sW1, _) := update sW (.mouse { kind := .wheelDown, col := rc.x + 3, row := rc.y + 5 })
  check r "infoview: the mouse wheel scrolls without moving the selection"
      (sW.cur.info.sel == 3 && sW1.cur.info.sel == 3 &&
    sW1.cur.info.scroll == 3)
  -- `sel` / `scroll` clamped when rows disappear: collapse the only section, goals → "No goals"
  let cs := { st0 with sel := 1, scroll := 6 }.update .enter 40 5
  check r "infoview: collapsing clamps the scroll offset"
      (cs.isCollapsed (.section .tacticState) && cs.scroll == 0 &&
    cs.sel == 1)
  let (sE, _) := feed sW [.endKey]
  let sN := sE.applyEngineUpdate { goals := some ({}, ⟨1, 2⟩) }
  let n := (sN.infoState.rowToggles sN.infoWidth).size
  check r "No goals clamps sel and scroll" (sE.cur.info.sel > 10 && sN.cur.info.sel < n &&
    sN.cur.info.scroll == 0 && (strs sN.infoState sN.infoWidth).contains "   No goals")
  let (pN, _) := press sN (rc.y + 2)
  check r "press on No goals only selects" (pN.cur.info.sel == 2 && pN.cur.info.collapsed ==
    sN.cur.info.collapsed)

end InfoviewMouseTests
/-! ### File tree, quick open files mode. -/

private def treeLabels (t : FileTree) : List String := t.rows.toList.map fun r =>
  s!"{r.depth}:{r.node.name}"

/-- The checks of the file tree and quick open's files mode. -/
def p6Tests (r : IO.Ref Result) : IO Unit := do
  -- sort and filter: dirs first, case-insensitive, ignored names dropped
  let es := #[("b.lean", false), (".git", true), ("Zed", true), ("A.lean", false), (".lake", true),
    ("node_modules", true), (".DS_Store", false), ("alpha", true), ("c.txt", false)]
  check r "tree sort and filter" (FileTree.sortEntries es ==
    #[("alpha", true), ("Zed", true), ("A.lean", false), ("b.lean", false), ("c.txt", false)])
  check r "tree: paths are normalised and made absolute" (Path.normPath "/a/./b/../c/" == "/a/c" &&
    Path.absOf "x/y.lean" "/w" == "/w/x/y.lean" && Path.absOf "/z/q" "/w" == "/z/q" &&
    Path.relToOr "/w/x/y" "/w" == "x/y" && Path.relToOr "/v/y" "/w" == "/v/y")
  -- flatten: the root is row 0; unlisted dirs show collapsed
  let t0 := FileTree.ofRoot "/w" "/w"
  let (t1, ls1) := t0.request "/w"
  check r "tree: a directory is requested only once"
      (ls1 == #[("/w" : System.FilePath)] && (t1.request "/w").2.isEmpty)
  let (t2, _) := t1.setChildren "/w" es
  check r "tree: the expanded tree flattens to labelled rows"
    (treeLabels t2 == ["0:w", "1:alpha", "1:Zed", "1:A.lean", "1:b.lean", "1:c.txt"] &&
    t2.pending.isEmpty)
  -- toggle a dir: asks for its listing, then shows the children
  let (t3, ls3) := t2.toggle 1
  let (t4, _) := t3.setChildren "/w/alpha" #[("x.lean", false), ("deep", true)]
  check r "tree: toggling a directory lists it and shows its children"
      (ls3 == #[("/w/alpha" : System.FilePath)] && treeLabels t4 ==
    ["0:w", "1:alpha", "2:deep", "2:x.lean", "1:Zed", "1:A.lean", "1:b.lean", "1:c.txt"])
  check r "tree: the parent row of a row is found"
      (t4.parentOf 3 == some 1 && t4.parentOf 1 == some 0 && t4.parentOf
    0 == none &&
    t4.parentOf 4 == some 0)
  check r "tree: collapsing a directory hides its children"
    (treeLabels (t4.toggle 1).1 == ["0:w", "1:alpha", "1:Zed", "1:A.lean", "1:b.lean", "1:c.txt"])
  -- F5 relist keeps expansion of surviving children
  let (t5, _) := t4.setChildren "/w" (es.push ("new.lean", false))
  check r "tree relist keeps expansion" ((t5.rows.map (·.node.name)).contains "x.lean" &&
    (t5.rows.map (·.node.name)).contains "new.lean" &&
    FileTree.expandedDirs t5.rootNode #[] == #[("/w" : System.FilePath), "/w/alpha"])
  -- reveal: lists missing ancestors, then selects the row
  let (r1, rl1) := t2.expandPath "/w/Zed/q/file.lean" 10
  let (r2, rl2) := r1.setChildren "/w/Zed" #[("q", true)]
  let (r3, rl3) := r2.setChildren "/w/Zed/q" #[("file.lean", false), ("a.lean", false)]
  check r "tree: revealing a path expands the directories above it"
      (rl1 == #[("/w/Zed" : System.FilePath)] && rl2 ==
    #[("/w/Zed/q" : System.FilePath)] && rl3.isEmpty &&
    (r3.rows[r3.sel]?.map (·.path)) == some "/w/Zed/q/file.lean" && r3.revealing.isNone)
  check r "tree: a letter jumps to the next entry starting with it"
      ((t2.nextStartingWith 'b') == some 4 &&
    ({ t2 with sel := 4 }.nextStartingWith 'a') == some 1)
  -- width clamp and the 100-column rule
  let p : LayoutPrefs := { sidebar := true, sidebarWidth := 80 }
  check r "sidebar: the width is clamped to its limits" (Layout.sidebarWidthFor p 120 == 60 &&
    Layout.sidebarWidthFor { p with sidebarWidth := 4 } 120 == 16 &&
    Layout.sidebarWidthFor { p with sidebarWidth := 28 } 140 == 28 &&
    (Layout.compute p 120 40 1 {}).sidebar.w == 60 && (Layout.compute p 80 24 1 {}).sidebar.w == 0)
  -- state level: `.app` messages, keys, Enter opens through `Cmd.openFile`
  let s0 : State := { (State.ofDoc { doc := { path := "/w/b.lean" } } 120 40) with
    tree := FileTree.ofRoot "/w" "/w", prefs := { sidebar := true } }
  let (s1, c1) := update s0 (.tick 1)
  check r "sidebar kick lists root"
    (c1 == #[.io (.listDir "/w")] && (update s1 (.tick 2)).2.isEmpty)
  let (s2, _) := update s1 (.app (.dirLoaded "/w" es))
  check r "dirLoaded applied, reveal selects active" (s2.tree.rows.size == 6 &&
    (s2.tree.rows[s2.tree.sel]?.map (·.node.name)) == some "b.lean")
  let (s3, _) := update s2 (.key (.fn 6))
  let (s4, c4) := update s3 (.key .down)
  let (s5, c5) := update s4 (.key .enter)
  check r "F6 focus, Down, Enter opens" (s3.focus == .sidebar && c4.isEmpty && s5.focus ==
    .sidebar &&
    c5 == #[.openFile "/w/c.txt"])
  let (s6, _) := update s4 (.key .up)
  let (s7, c7) := update s6 (.key .enter)
  check r "Enter on the open file focuses its tab"
    (c7.isEmpty && s7.focus == .editor && s7.docs.size == 1)
  let (_, c8) := update { s3 with tree := { s3.tree with sel := 1 } } (.key .enter)
  check r "Enter on a dir lists it" (c8 == #[.io (.listDir "/w/alpha")])
  let (s9, _) := update s3 (.key .esc)
  check r "Esc leaves the tree" (s9.focus == .editor)
  let (sF5, cF5) := update s3 (.key (.fn 5))
  check r "sidebar: F5 lists the tree again"
      (cF5.contains (.io (.listDir "/w")) && sF5.message == "Sidebar refreshed")
  -- the tree at 80 columns: hidden, nothing listed
  let sNarrow := { s0 with cols := 80, rows := 24 }
  check r "hidden at 80 columns"
    ((layout sNarrow).sidebar.w == 0 && (update sNarrow (.tick 1)).2.isEmpty &&
    (update { sNarrow with prefs := {} } (.key (.ctrl 'b'))).1.message ==
      "Sidebar needs at least 100 columns (now 80)")
  -- mouse: a click on a row selects it and opens the file
  let lS := layout s2
  let (sm, cm) := update s2
    (.mouse { kind := .press, button := .left, col := 3, row := lS.sidebar.y + 5 })
  check r "click on a row opens" (cm == #[.openFile "/w/c.txt"] && sm.tree.sel == 5)
  -- drawing: glyphs, border, dirty mark
  let s2d := s2.modifyDoc fun d => { d with doc := { d.doc with dirty := true } }
  let scr := render s2d 120 40
  check r "tree: the tree is drawn with its markers"
      ((scr.rowText 0).startsWith " ▾ w" && (scr.rowText 1).startsWith
    "   ▸ alpha" &&
    (scr.rowText 4).startsWith "     b.lean ●" && (scr.get 0 27).ch == '│')
  -- box-drawing borders in the terminal, no decorations there
  let sI := (feed (State.ofDoc { buf := Buffer.ofString "def a := 1" } 100 30) [.fn 9]).1
  let scrI := render sI 100 30
  check r "infoview: the border column is drawn between editor and infoview"
      ((layout { sI with cols := 100, rows := 30 }).infoview.x == 60 &&
    (scrI.get 0 60).ch == '│' && (scrI.get 7 60).ch == '│' && scrI.decos.isEmpty)
  let sPn := { s2d with build := { s2d.build with visible := true } }
  let lPn := layout { sPn with cols := 120, rows := 40 }
  let scrPn := render sPn 120 40
  check r "┴ where the panel header meets the sidebar border" (!lPn.panel.isEmpty &&
    lPn.panel.x == 28 && (scrPn.get lPn.panel.y 27).ch == '┴' &&
      (scrPn.get (lPn.panel.y - 1) 27).ch == '│')
  -- quick open: scan answer, fuzzy filter, Enter opens
  let (q1, qc1) := update s0 (.key (.ctrl 'p'))
  check r "quick open: opening it scans the workspace"
      (qc1.contains (.io (.scanWorkspace "/w")) && q1.scanPending)
  let (q2, _) := update q1 (.app (.treeScanned #["b.lean", "src/Deep/Thing.lean", "x.txt"]))
  let q3 := typeStr q2 "thing"
  let (q4, qc4) := update q3 (.key .enter)
  check r "quick open fuzzy + Enter" (q2.scan.isSome && !q2.scanPending &&
    qc4 == #[.openFile "/w/src/Deep/Thing.lean"] && q4.overlay.isNone)
  let (q5, qc5) := update q2 (.key (.fn 5))
  check r "quick open F5 rescans" (qc5 == #[.io (.scanWorkspace "/w")] && q5.scanPending)
  let qr := { s0 with recent := #["/w/old.lean"] }
  let (qr1, _) := update qr (.key (.ctrl 'p'))
  check r "quick open recent first" (match qr1.overlay with
    | some (.quickPick q) => (q.items.map (·.label)) == #["old.lean"]
    | _ => false)
  check r "recent files: pushing moves a file to the front"
      (Ideil.Project.Tree.pushRecent #[("/a" : System.FilePath), "/b"] "/b" ==
    #[("/b" : System.FilePath), "/a"] &&
    (Ideil.Project.Tree.pushRecent ((Array.range 25).map fun i => (s!"/{i}" : System.FilePath))
      "/x").size == 20)

/-! ### Engine-backed navigation (requests, answers, popups). -/

/-- Deliver an engine update for the active document, then the tick that handles it. -/
def answer (s : State) (u : EngineUpdate) : State × Array Cmd :=
  (s.applyEngineUpdate u).updateCore (.tick (s.nowMs + 100))

/-- The checks of engine-backed navigation (requests, answers, popups). -/
def p7Tests (r : IO.Ref Result) : IO Unit := do
  -- completion: client-side filter and accept
  let items : Array UICompletionItem :=
    #[{ label := "sub" }, { label := "succ", detail? := some "Nat → Nat" },
    { label := "succ_le" }, { label := "add" }, { label := "pred_succ" }]
  check r "completion filter: prefix matches first" (Completion.filter items "suc" == #[1, 2, 4])
  check r "completion filter: empty prefix keeps all"
    (Completion.filter items "" == #[0, 1, 2, 3, 4])
  let b := (Buffer.ofLines #["#check Nat.suc"]).setCursor ⟨0, 14⟩
  check r "prefix start after the dot" (Completion.prefixStartAt b b.cur == ⟨0, 11⟩)
  let c? := CompletionState.make items ⟨0, 11⟩ b
  check r "completion accept replaces the prefix" ((c?.bind (·.accept b)).map (·.lines) ==
    some #["#check Nat.succ"])
  check r "completion: accepting inserts the insertText of the item"
    (((CompletionState.make #[{ label := "succ", insertText? := some "succ n" }] ⟨0, 11⟩ b).bind
      (·.accept b)).map (·.lines)
      == some #["#check Nat.succ n"])
  -- the reducer: `.` after an identifier asks (auto), the answer opens the popup, typing filters,
  -- Tab accepts
  let s0 := State.ofDoc { buf := (Buffer.ofLines #["#check Nat"]).setCursor ⟨0, 10⟩ } 80 24
  let (s1, _) := feed s0 [.char '.']
  check r "auto completion after `.`" (match s1.navReq?, s1.completionPending? with
    | some q, some (i, st) => q.kind == .completion && q.auto && i == q.id && st == ⟨0, 11⟩
    | _, _ => false)
  let id1 := s1.navReqId
  let (s2, _) := feed s1 [.char 's']
  check r "a waiting request follows the typing"
    (s2.navReqId == id1 + 1 && (s2.navReq?.map (·.pos)) == some ⟨0, 12⟩)
  let (s3, _) := answer s2 { completions := some (s2.navReqId, items) }
  check r "answer opens the popup" ((s3.completion?.map (·.filtered.size)) == some 4)
  let (s4, _) := feed s3 [.char 'u', .char 'c']
  check r "typing filters the popup" ((s4.completion?.map (·.filtered)) == some #[1, 2, 4])
  let (s5, _) := feed s4 [.down]
  check r "completion: Down selects the next item"
      ((s5.completion?.bind (·.selected?)).map (·.label) == some "succ_le")
  let (s6, c6) := feed s4 [.tab]
  check r "completion: Tab accepts the selected item"
      (s6.buf.lines == #["#check Nat.succ"] && s6.completion?.isNone &&
    c6.contains .docChanged)
  let (s7, _) := feed s4 [.esc]
  check r "Esc closes the popup" (s7.completion?.isNone && s7.buf.lines == s4.buf.lines)
  let (s8, _) := feed s4 [.backspace, .backspace]
  check r "Backspace keeps the popup while the prefix is not empty" (s8.completion?.isSome)
  let (s9, _) := feed s8 [.backspace]
  check r "Backspace to an empty prefix closes it" (s9.completion?.isNone)
  check r "stale completion id dropped"
    ((answer s2 { completions := some (id1, items) }).1.completion?.isNone)
  -- no auto completion inside a comment or a string
  let sc := State.ofDoc { buf := (Buffer.ofLines #["-- Nat"]).setCursor ⟨0, 6⟩ } 80 24
  check r "no auto completion in a comment" ((feed sc [.char '.']).1.navReq?.isNone)
  let ss := State.ofDoc { buf := (Buffer.ofLines #["#eval \"ab"]).setCursor ⟨0, 9⟩ } 80 24
  check r "no auto completion in a string" ((feed ss [.char 'c']).1.navReq?.isNone)
  check r "second identifier char triggers"
    (((feed (State.ofDoc {} 80 24) [.char ' ', .char 'a', .char 'b']).1.navReq?.map (·.kind)) ==
      some .completion)
  -- completion popup drawn below the cursor (at the word start), detail on the right
  let rc := render s3 80 24
  check r "completion: the popup is drawn with item and detail"
      (((rc.rowText 1).drop (State.textLeft + 11)).startsWith " sub" &&
    ((rc.rowText 2).splitOn "Nat → Nat").length == 2)
  -- go to definition: in-file jump with a nav push, back / forward
  let sd := State.ofDoc { buf := (Buffer.ofLines #["def a := 1", "def b := a"]).setCursor ⟨1, 9⟩,
                          doc := { path := "x.lean" } } 80 24
  let (d1, _) := feed sd [.fn 12]
  check r "F12 asks for the definition" ((d1.navReq?.map (·.kind)) == some .definition)
  let (d2, c2) := answer d1
    { definitions := some (d1.navReqId, #[{ path := "x.lean", selection := (⟨0, 4⟩, ⟨0, 5⟩) }]) }
  check r "definition jumps in the file" (d2.buf.cur == ⟨0, 4⟩ && d2.nav.back.size == 1 &&
    c2.contains .redraw)
  let (d3, _) := d2.keyEvent .left { alt := true }
  check r "navigation: Alt-Left goes back to the earlier location"
      (d3.buf.cur == ⟨1, 9⟩ && d3.nav.fwd.size == 1)
  let (d4, _) := d3.keyEvent .right { alt := true }
  check r "navigation: Alt-Right goes forward again" (d4.buf.cur == ⟨0, 4⟩)
  let (_, c5) := answer d1 { definitions := some (d1.navReqId,
    #[{ path := "/tc/Init/Prelude.lean", selection := (⟨1370, 4⟩, ⟨1370, 8⟩), readOnly := true }]) }
  check r "another file opens read-only at the name"
    (c5.contains (.openFile "/tc/Init/Prelude.lean" true (some ⟨1370, 4⟩)))
  let (d6, _) := answer d1
    { definitions := some (d1.navReqId, #[{ path := "", selection := default,
                                            module? := some "Init.Prelude" }]) }
  check r "navigation: a definition whose source is not found is reported"
    (d6.message == "Definition is in module Init.Prelude (source not found)")
  let (d7, _) := answer d1
    { definitions := some (d1.navReqId, #[{ path := "x.lean", selection := (⟨0, 4⟩, ⟨0, 5⟩) },
    { path := "y.lean", selection := (⟨2, 0⟩, ⟨2, 1⟩) }]) }
  check r "several targets: a list" (match d7.overlay with
    | some (.quickPick q) => q.filtered.size == 2 | _ => false)
  let (d8, _) := answer d1
    { definitions := some (d1.navReqId + 5, #[{ path := "x.lean",
                                                selection := (⟨0, 4⟩, ⟨0, 5⟩) }]) }
  check r "stale definition answer dropped" (d8.buf.cur == ⟨1, 9⟩)
  -- nav stack unit
  let n := (NavStack.push {} ⟨"a", ⟨1, 0⟩⟩).push ⟨"a", ⟨2, 0⟩⟩
  check r "navigation: the back stack pops the most recent location"
      (match n.goBack ⟨"a", ⟨3, 0⟩⟩ with
    | some (l, n') =>
      l.pos == ⟨2, 0⟩ && (n'.goForward ⟨"a", ⟨2, 0⟩⟩).map (·.1.pos) == some ⟨3, 0⟩
    | none => false)
  -- hover: placement below / above, box closes on a key
  let t : Rect := ⟨6, 0, 70, 20⟩
  check r "hover: the popup is placed below the cursor" (Hover.place t 10 3 30 5 == ⟨10, 4, 30, 5⟩)
  check r "hover above when no room below" (Hover.place t 10 18 30 5 == ⟨10, 13, 30, 5⟩)
  check r "hover kept inside the text area" (Hover.place t 70 3 30 5 == ⟨46, 4, 30, 5⟩)
  let (lines, sig) := Hover.layoutLines
    { signature := "double (n : Nat) : Nat", doc := "Doubles a number." }
  check r "hover: signature and doc lines are split"
      (lines == #["double (n : Nat) : Nat", "Doubles a number."] && sig == 1)
  -- Markdown paragraphs
  let (lines2, _) := Hover.layoutLines
    { signature := "x", doc := "\n\n".intercalate ((List.range 20).map toString) }
  check r "hover at most 8 rows" (lines2.size == 8 && lines2[7]!.endsWith "…")
  let (h1, _) := feed sd [.fn 4]
  let (h2, _) := answer h1
    { hover := some (h1.navReqId, some { signature := "a : Nat", doc := "" }) }
  check r "hover: the hover text of the cursor is shown"
      ((h2.hover?.map (·.lines)) == some #["a : Nat"])
  check r "hover drawn below the cursor row"
    ((((render h2 80 24).rowText 2).splitOn "a : Nat").length == 2)
  check r "a movement closes the hover" ((feed h2 [.left]).1.hover?.isNone)
  check r "Esc closes the hover" ((feed h2 [.esc]).1.hover?.isNone && (feed h2 [.esc]).1.buf.cur ==
    h2.buf.cur)
  -- references: the panel's References tab
  let (f1, _) := sd.keyEvent (.fn 12) { shift := true }
  let (f2, _) := answer f1
    { references := some (f1.navReqId, #[(⟨0, 4⟩, ⟨0, 5⟩), (⟨1, 9⟩, ⟨1, 10⟩)]) }
  check r "references fill the panel" (f2.panel.tab == .references && f2.panel.refs.size == 2 &&
    f2.build.visible)
  -- rename: input box pre-filled, Enter asks, edits applied as one undo step
  let sr := State.ofDoc
    { buf := (Buffer.ofLines #["def a := 1", "def b := a + a"]).setCursor ⟨0, 4⟩,
                          doc := { path := "x.lean" } } 80 24
  let (r1, _) := feed sr [.fn 2]
  check r "F2 opens the rename box pre-filled" (match r1.overlay with
    | some (.quickPick q) => q.query == "a" | _ => false)
  let (r2, _) := feed r1 [.backspace, .char 'z', .enter]
  check r "rename: the request carries the new name"
      ((r2.navReq?.map (·.kind)) == some (.rename "z") && r2.overlay.isNone)
  let edits : Array UITextEdit := #[{ start := ⟨1, 13⟩, stop := ⟨1, 14⟩, newText := "z" },
    { start := ⟨1, 9⟩, stop := ⟨1, 10⟩, newText := "z" },
      { start := ⟨0, 4⟩, stop := ⟨0, 5⟩, newText := "z" }]
  let (r3, _) := answer r2 { renameEdits := some (r2.navReqId, some edits) }
  check r "rename: the edits are applied in this file only"
      (r3.buf.lines == #["def z := 1", "def b := z + z"] && r3.message ==
    "Renamed 3 occurrences in this file only")
  let (r4, _) := feed r3 [.ctrl 'z']
  check r "rename undone in one step" (r4.buf.lines == sr.buf.lines)
  let (r5, _) := answer r2 { renameEdits := some (r2.navReqId, none) }
  check r "rename of an imported name" (r5.message == "Cannot rename: defined in another file" &&
    r5.buf.lines == sr.buf.lines)
  -- an engine that cannot rename answers empty with its reason: the reason stays
  let why :=
    "Rename is not available on Lean v4.3.0: its server does not answer textDocument/rename"
  let (r6, _) := answer r2 { message := some why, renameEdits := some (r2.navReqId, some #[]) }
  check r "rename refused by the server: its reason, not \"Nothing to rename\""
    (r6.message == why && r6.buf.lines == sr.buf.lines)
  -- outline: symbols fill the `@` list, indented by depth; Enter jumps with a nav push
  let (o1, _) := feed sr [.ctrl 't']
  let (o2, _) := answer o1 { symbols := some (o1.navReqId, #[
    { name := "Foo", kind := "namespace", selection := (⟨0, 0⟩, ⟨0, 3⟩), depth := 0 },
    { name := "bar", kind := "declaration", selection := (⟨1, 4⟩, ⟨1, 5⟩), depth := 1 }]) }
  -- `def a` (line 0) is in the text but not in this made-up answer, so it is merged in
  -- after the engine's rows (their ranges are empty: no enclosing namespace, depth 0)
  check r "outline lists symbols indented" (match o2.overlay with
    | some (.quickPick q) => (q.items.map (·.label)) == #["Foo", "  bar", "a"] | _ => false)
  let (o3, _) := feed o2 [.char 'b', .enter]
  check r "outline: choosing an entry jumps to its line"
      (o3.buf.cur == ⟨1, 4⟩ && o3.nav.back.size == 1 && o3.overlay.isNone)
  -- Ctrl-click asks for the definition of what is under the mouse
  let sm := State.ofDoc { buf := Buffer.ofLines #["def a := 1", "def b := a"] } 80 24
  let (m1, _) := sm.updateCore
    (.mouse { kind := .press, button := .left, col := State.textLeft + 9, row := 1,
                                         mods := { ctrl := true } })
  check r "Ctrl-click asks for the definition" (m1.buf.cur == ⟨1, 9⟩ && (m1.navReq?.map (·.kind)) ==
    some .definition)
  -- GUI mouse rest: motion, then 600 ms of ticks, asks for the hover under the mouse
  let (g1, _) := { sm with nowMs := 1000 }.updateCore
    (.mouse { kind := .drag, button := .none, col := State.textLeft + 9, row := 1 })
  let (g2, _) := g1.updateCore (.tick 1300)
  let (g3, _) := g2.updateCore (.tick 1700)
  check r "mouse rest asks for the hover" (g2.navReq?.isNone && match g3.navReq? with
    | some q => q.kind == .hover && q.auto && q.pos == ⟨1, 9⟩ | none => false)

/-- The checks of UI details: ellipsis, tab counter, palette per shell, gutter
width and more. -/
def f1bTests (r : IO.Ref Result) : IO Unit := do
  check r "text: ellipsize cuts a string to its width with an ellipsis"
      (ellipsize "abcdef" 4 == "abc…" && ellipsize "abc" 3 == "abc" &&
    ellipsize "漢字漢字" 5 == "漢字…")
  -- a binary gets no tab; the tree and the scan skip binaries and recovery copies
  let s0 := State.ofDoc { buf := Buffer.ofLines #["abc"] } 80 24
  let sb := s0.openDoc { doc := { path := "docs/pic.jpg", displayName := "docs/pic.jpg",
                                  loadError := some "not valid UTF-8 text" } }
  check r "binary opens no tab"
    (sb.docs.size == 1 && sb.message.startsWith "Not opened: pic.jpg")
  check r "tree: recovery copies and build outputs are hidden files"
      (FileTree.hiddenFile "ok.lean.ideil-recover" && FileTree.hiddenFile
    "A.olean" &&
    FileTree.hiddenFile "IDEiL.ICNS" && FileTree.hiddenFile "x.ilean" && !FileTree.hiddenFile
      "A.lean" &&
    !FileTree.hiddenFile "README.md")
  -- images are shown (image tabs); the app icon stays hidden
  check r "tree: sorting entries drops the hidden files"
    (FileTree.sortEntries #[("a.icns", false), ("b.lean", false),
    ("img.png", true)] == #[("img.png", true), ("b.lean", false)])
  -- five tabs, one with a 40-character name, at 60 columns: the active (last) tab shows
  let long := "a_rather_long_file_name_for_tab_overflow.lean"
  let mk (n : String) : EditorDoc := { doc := { path := n, displayName := n } }
  let st : State :=
    { docs := #[mk "Untitled.lean", mk long, mk "IdeilGui.lean", mk "Keys.lean", mk "d.lean"],
                      active := 4, cols := 60, rows := 24 }
  check r "labels at most 24 cells" (st.docs.all fun d => listWidth d.tabLabel.toList ≤ 24)
  let rt := render st 60 24
  let row0 := rt.rowText 0
  check r "active tab visible, left marker" ((row0.splitOn " d.lean ").length == 2 &&
    row0.startsWith "‹")
  let dx := ((st.tabBarItems 60).2.2.find? (·.1 == 4)).map (·.2.1)
  check r "click hits the scrolled tab"
    (dx.any fun x => (st.tabAt 0 (x + 1)).map (·.1) == some 4)
  let st0 := { st with active := 0 }
  check r "text: a long line ends in a right marker"
      (((render st0 60 24).rowText 0).trimAsciiEnd.toString.endsWith "›")
  -- clip markers
  let sl := State.ofDoc { buf := Buffer.ofLines #[String.ofList (List.replicate 100 'a'), "short"] }
    80 24
  let rl := render sl 80 24
  check r "» on a clipped line" ((rl.get 0 79).ch == '»' && (rl.get 1 79).ch == ' ')
  let rl2 := render (sl.setScroll 0 10) 80 24
  check r "text: a horizontally scrolled line starts with a left marker"
      ((rl2.get 0 State.textLeft).ch == '«')
  -- relative names; a long row ends in …
  let sp : State :=
    { State.ofDoc { doc := { path := "/w/src/A.lean", displayName := "/w/src/A.lean" } } 80 24 with
                      tree := FileTree.ofRoot "/w" "/w" }
  check r "label relative to the root" (sp.problemLabel "/w/src/A.lean" == "src/A.lean" &&
    sp.problemLabel "/elsewhere/B.lean" == "B.lean")
  let longMsg :=
    "type mismatch, this is a very long message that cannot fit on one row of the panel\nsecond \
    line"
  let dg : Diag := { start := ⟨0, 4⟩, stop := ⟨0, 5⟩, severity := .error, message := longMsg }
  let sp := sp.setDiagnostics #[dg]
  let (sp, _) := feed sp [.fn 10]
  let rpp := render sp 80 24
  let prow := rpp.rowText 15
  check r "problems: a row shows the path and message, cut with an ellipsis"
      (prow.startsWith " src/A.lean:1:5 error: type mismatch" &&
    prow.trimAsciiEnd.toString.endsWith "…" && !((prow.splitOn "second").length > 1))
  -- the tab counter goes before the check label
  let s5 : State := { docs := #[mk "/private/tmp/scratch-01/q/ok.lean", mk "b.lean", mk "c.lean"],
                      cols := 80,
                      engineLabel := "embedded idle",
                      checkLabel := "check: con-leche ✓" }
  -- (the label keeps its tick only for a document the engine finished and the re-check accepted)
  let s5 := LeanTests.Support.saidActive s5 fun d _ =>
    { engine := some (.ready, d.editGen), check := some (.accepted, d.editGen) }
  check r "status: no tick in the check label for a tab with no acknowledged file"
    (((statusText s5).splitOn "con-leche ✓").length == 1)
  let s5 := s5.modifyDoc fun d => d.readText d.buf.toString
  let s5 := LeanTests.Support.saidActive s5 fun d _ =>
    { engine := some (.ready, d.editGen), check := some (.accepted, d.editGen) }
  let t5 := statusText s5
  check r "status: the check label fits the width"
    (t5.length ≤ 80 && (t5.splitOn "check: con-leche ✓").length == 2)
  check r "counter kept when it fits"
    (((statusText { s5 with cols := 120 }).splitOn "[1/3]").length == 2)
  -- a pre-filled input is selected; typing replaces it, Left keeps it
  let sr := s0.openQuickPick (.input "Rename to" fun _ => none) (query := "double")
  let qOf (s : State) : String := match s.overlay with | some (.quickPick q) => q.query | _ => "?"
  check r "quick pick: typing replaces the preset text"
      (qOf (feed sr [.char 't', .char 'w']).1 == "tw")
  check r "quick pick: Left moves the caret and keeps the text"
      (qOf (feed sr [.left, .char 'x']).1 == "doublex")
  check r "quick pick: Backspace clears a preset text" (qOf (feed sr [.backspace]).1 == "")
  -- back to the saved text is clean
  let (d1, _) := feed s0 [.char 'x']
  let (d2, _) := feed d1 [.backspace]
  let (d3, _) := feed d1 [.ctrl 'z']
  let (d4, _) := feed d3 [.ctrl 'y']
  check r "edit back to saved is clean" (d1.dirty && !d2.dirty && !d2.anyDirty)
  check r "undo to saved is clean, redo dirty" (!d3.dirty && d4.dirty)
  -- jumps centre, movement does not
  let big := State.ofDoc { buf := Buffer.ofLines ((Array.range 200).map toString) } 80 24
  let (j1, _) := feed big [.ctrl 'g', .char '1', .char '5', .char '0', .enter]
  check r "go to line: Ctrl-G centres the target line" (j1.buf.cur.line == 149 && j1.scrollLine ==
    149 - j1.editorRows / 2)
  let (j2, _) := feed big ((List.replicate 22 Key.down))
  check r "Down scrolls one line" (j2.scrollLine == 1)
  let (j3, _) := feed big [.ctrl 'g', .char '2', .char '0', .char '0', .enter]
  check r "centring clamps at the end" (j3.scrollLine == 200 - j3.editorRows)
  check r "auto infoview needs 60 editor columns" (!Layout.infoAutoFits {} 80 &&
    Layout.infoAutoFits {} 100 && Layout.infoFits {} 80)
  -- palette per shell
  let titles (gui : Bool) := (QuickPick.commandItems gui).map (·.label)
  check r "TUI palette hides zoom" (!(titles false).contains "View: Zoom In" &&
    (titles true).contains "View: Zoom In")
  check r "keymap: the GUI key names of the build command"
      (if System.Platform.isOSX then (KeyMap.guiKeysFor .build).contains
    "Cmd-Shift-B" &&
    (KeyMap.guiKeysFor .save) == #["Cmd-S"] else (KeyMap.guiKeysFor .build).contains "Ctrl-Shift-B")
  check r "isGui reaches the palette"
    (match ({ s0 with isGui := true }.openQuickPick .commands).overlay with
    | some (.quickPick q) => q.gui && q.items.any (·.label == "View: Zoom In") | _ => false)
  let (o1, _) := feed s0 [.ctrl 't']
  check r "outline says Loading until the answer" (match o1.overlay with
    | some (.quickPick q) => q.emptyText == "Loading symbols…" | _ => false)
  check r "references: lines and columns are shown from one"
    (({ path := "a/nav.lean", pos := ⟨1, 4⟩, text := "x" } : RefEntry).row == "nav.lean:2:5 x")
  -- long tree names end in …
  let (tr, _) := (FileTree.ofRoot "/r" "/r").setChildren "/r"
    #[("a_rather_long_file_name_for_tab_overflow.lean", false)]
  let scrT := FileTree.draw (Screen.blank 20 5) tr Theme.dark ⟨0, 0, 20, 5⟩ #[] none false
  check r "tree: a long name is cut with an ellipsis" (scrT.rowText 1 == "     a_rather_long…│")
  -- one count; the replace key is a parameter
  let ff : FindState := { query := "ab" }
  let (scrF, _) :=
    CellFind.cells (Screen.blank 80 1) (VM.Find.ofFind ff "Cmd-H") ⟨0, 0, 80, 1⟩ Theme.dark
  check r "find: the GUI shows Cmd-H as the replace key"
      (((scrF.rowText 0).splitOn "Cmd-H replace").length == 2)
  -- gutter width by line count, 6 columns under 1000 lines
  check r "layout: the gutter widens with the line count"
      (Layout.gutterColsFor 999 == 6 && Layout.gutterColsFor 1000 == 7 &&
    Layout.gutterColsFor 0 == 6 && (layout big).text.x == State.textLeft)
  let g4 := (State.ofDoc { buf := Buffer.ofLines ((Array.range 1500).map toString) } 80
    24).setScroll 1334 0
  let rg := render g4 80 24
  check r "4-digit number keeps a blank" ((rg.rowText 0).startsWith " 1335  1334")
  -- restore from recovery copy
  let (rr, rc) := s0.restoreRecovery "untitled.lean" (some "new text\nline 2\n")
  check r "recovery: restoring puts the saved text back and marks it dirty"
      (rr.buf.lines == #["new text", "line 2"] && rr.dirty && rc.contains
    .docChanged &&
    rr.message.startsWith "Restored")
  check r "recovery: restoring without a copy says there is none"
      ((s0.restoreRecovery "untitled.lean" none).1.message.startsWith
    "No recovery copy")
  check r "recovery command emits the job"
    (((Command.restoreRecovery.run s0).2).contains (.io (.readRecovery "untitled.lean")))

/-! ### Kernel merge, `UIDeclStatuses.atLine`, decl status / progress line / audit updates. -/
private def e1bDecl (name : String) (startLine stopLine : Nat) (constants : Array String := #[name])
    (status : UIDeclState := .ok) : UIDeclStatus :=
  { name, kind := "theorem", constants, start := ⟨startLine, 0⟩, stop := ⟨stopLine, 5⟩,
    sel := ⟨startLine, 8⟩, status }

/-- The checks of the kernel merge, the declaration statuses and the audit updates. -/
def e1bTests (r : IO.Ref Result) : IO Unit := do
  -- mergeKernel on synthetic data: `a` (line 0), mutual `m1`/`m2` (command at 2, members 3, 4),
  -- `bad` (6-7), `ex` (an example without constants, 9)
  let ds : UIDeclStatuses := {
    decls := #[e1bDecl "a" 0 0, e1bDecl "m1" 3 3, e1bDecl "m2" 4 4, e1bDecl "bad" 6 7,
               e1bDecl "ex" 9 9 #[]],
    text := #["a", "", "mutual", "m1", "m2", "end", "bad", "bad'", "", "ex"], complete := true }
  let ks (f : KernelFacts) := (ds.mergeKernel f).decls.map (·.kernel)
  check r "mergeKernel: nothing ran is notRun"
    (ks {} == #[.notRun, .notRun, .notRun, .notRun, .notRun])
  check r "mergeKernel: running is pending" (ks { running := true } ==
    #[.pending, .pending, .pending, .pending, .pending])
  check r "mergeKernel: accepted verdict verifies declarations with constants only"
    (ks { accepted := true } == #[.verified, .verified, .verified, .verified, .notRun])
  check r "mergeKernel: a rejected verdict fails the named declaration, others notRun"
    (ks { failing? := some "bad" } == #[.notRun, .notRun, .notRun, .failed, .notRun])
  check r "mergeKernel: failed beats a pending run and an accepted verdict"
    (ks { running := true, accepted := true, failing? := some "bad" } ==
      #[.verified, .verified, .verified, .failed, .pending])
  -- atLine: same line, shifted by an insertion above, edited line
  let at0 := ds.atLine 10 0 "a"
  check r "declarations: atLine finds the declaration at an unchanged line"
      ((at0.map (·.name)) == some "a")
  check r "atLine: no declaration starts here" (ds.atLine 10 1 "").isNone
  check r "atLine: line shifted by two inserted lines" (((ds.atLine 12 8 "bad").map (·.name)) ==
    some "bad")
  check r "atLine: line shifted by a deleted line" (((ds.atLine 9 5 "bad").map (·.name)) ==
    some "bad")
  check r "atLine: edited line has no status" (ds.atLine 10 6 "bad!").isNone
  check r "StaleLines.index? is shared with SemLines" (StaleLines.index? ds.text 12 8 "bad" ==
    some 6 &&
    ({ toks := #[#[], #[], #[], #[], #[], #[], #[⟨0, 3, .function⟩]],
       text := ds.text.extract 0 7 } : SemLines).forLine 9 8 "bad" ==
      #[⟨0, 3, .function⟩])
  -- applyEngineUpdate: declStatus, progressLine, audit land in the active document only
  let s0 := State.ofDoc (docOf "a.lean" "a\n") 80 24
  let s1 := s0.applyEngineUpdate
    { path := some "a.lean", declStatus := some ds, progressLine := some (some 41) }
  check r "engine updates: the declaration status is stored" (s1.cur.declStatus == some ds)
  check r "engine updates: the progress line is stored" (s1.cur.progressLine == some 41)
  let s2 := s1.applyEngineUpdate { path := some "a.lean", progressLine := some none }
  check r "update: progressLine cleared, declStatus kept"
    (s2.cur.progressLine.isNone && s2.cur.declStatus == some ds)
  let s3 := s1.applyEngineUpdate
    { path := some "other.lean", progressLine := some none, declStatus := some {} }
  check r "update: other document's declStatus/progressLine dropped"
    (s3.cur.progressLine == some 41 && s3.cur.declStatus == some ds)
  let au : UIAuditDecl :=
    { name := "viaHoled", kind := "theorem", line := 2, typeText := "2 + 2 = 4 ∧ 1 = 1",
                            hasSorry := true, axioms := #["sorryAx"] }
  let s4 := s2.applyEngineUpdate { path := some "a.lean", audit := some (7, #[au]) }
  check r "update: audit answer lands in the state" (s4.cur.audit == some (7, #[au]))
  check r "update: audit kept by later updates"
    ((s4.applyEngineUpdate { path := some "a.lean", progressLine := some (some 1) }).cur.audit ==
    some (7, #[au]))

/-! ### The elaboration progress bar in the gutter and the error lens. -/

/-- The checks of the elaboration progress bar and the error lens. -/
def u4Tests (r : IO.Ref Result) : IO Unit := do
  let lines := #["theorem foo : 1 = 1 := by", "  skip", "def x := 1", "def y := 2", "def z := 3"]
  let base := State.ofDoc (docOf "a.lean" ("\n".intercalate lines.toList ++ "\n")) 80 24
  let dE : Diag := { start := ⟨1, 2⟩, stop := ⟨1, 6⟩, severity := .error,
                     message := "unsolved goals\n⊢ 1 = 1" }
  let dW : Diag := { start := ⟨1, 0⟩, stop := ⟨1, 1⟩, severity := .warning, message := "unused" }
  let s0 := base.setDiagnostics #[dW, dE]
  let l0 := layout s0
  let mk := l0.gutter.x + l0.gutter.w - 1
  let tx := l0.text.x
  let fr (s : State) := render s 80 24
  -- progress: `▎` from the progress line down, the `E` row keeps `E`, `none` clears
  let s1 := s0.applyEngineUpdate { path := some "a.lean", progressLine := some (some 3) }
  let f1 := fr s1
  check r "progress marker on rows ≥ 3" ((f1.get 3 mk).ch == '▎' && (f1.get 4 mk).ch == '▎' &&
    (f1.get 2 mk).ch == ' ' && (f1.get 0 mk).ch == ' ' && (f1.get 3 mk).style == s1.theme.progress)
  let f1b := fr (s0.applyEngineUpdate { path := some "a.lean", progressLine := some (some 1) })
  check r "diagnostic marker beats progress"
    ((f1b.get 1 mk).ch == 'E' && (f1b.get 2 mk).ch == '▎' &&
    (f1b.get 0 mk).ch == ' ')
  let f1c := fr (s1.applyEngineUpdate { path := some "a.lean", progressLine := some none })
  check r "progress: an empty progress clears the markers"
      ((f1c.get 3 mk).ch == ' ' && (f1c.get 4 mk).ch == ' ')
  check r "progress leaves the leading gutter cell" ((f1.get 3 (mk - 1)).ch == ' ')
  check r "theme: the progress colours of the dark themes"
      (Theme.dark.progress.fg == .rgb 0xE0 0x90 0x30 &&
    Theme.dark16.progress.fg == .std 3 && (Theme.ofSpec .light {}).progress.fg != .default)
  -- lens: the most severe diagnostic's first line, at x + 2, italic in the severity colour
  let f2 := fr s0
  let row1 := f2.rowText 1
  let lx := tx + "  skip".length + 2
  check r "lens shows the first line of the most severe diagnostic"
    ((row1.splitOn "unsolved goals").length == 2 &&
    (row1.splitOn "⊢").length == 1 && (row1.splitOn "unused").length == 1)
  check r "lens at x + 2, italic, severity fg"
    ((f2.get 1 lx).ch == 'u' && (f2.get 1 (lx - 1)).ch == ' ' &&
    (f2.get 1 lx).style.italic && (f2.get 1 lx).style.fg == (s0.theme.lens .error).fg &&
    !(f2.get 1 lx).style.underline)
  check r "lens only on the diagnostic's start line"
    ((f2.rowText 0).trimAscii.toString.endsWith "by")
  let f3 := fr { s0 with errorLens := false }
  check r "lens absent when off" (((f3.rowText 1).splitOn "unsolved").length == 1)
  -- ellipsized to the cells before the right edge, absent under 6 cells and on `»` rows
  let w := l0.text.w
  let longMsg : Diag := { start := ⟨0, 0⟩, stop := ⟨0, 1⟩, severity := .warning,
                          message := String.ofList (List.replicate 60 'm') }
  let sE := (State.ofDoc (docOf "b.lean" (String.ofList (List.replicate (w - 20) 'a') ++ "\n")) 80
    24).setDiagnostics #[longMsg]
  let fE := fr sE
  let rowE := fE.rowText 0
  check r "error lens: a long message is cut with an ellipsis"
    ((rowE.splitOn "…").length == 2 && (fE.get 0 (tx + w - 1)).ch == '…' &&
    (fE.get 0 (tx + w - 2)).ch == 'm' && (fE.get 0 (tx + w - 18)).ch == 'm' &&
      (fE.get 0 (tx + w - 19)).ch == ' ')
  let sN := (State.ofDoc (docOf "c.lean" (String.ofList (List.replicate (w - 7) 'a') ++ "\n")) 80
    24).setDiagnostics #[longMsg]
  check r "lens absent under 6 cells" ((((fr sN).rowText 0).splitOn "m").length == 1)
  let sK := (State.ofDoc (docOf "d.lean" (String.ofList (List.replicate (w + 10) 'a') ++ "\n")) 80
    24).setDiagnostics #[longMsg]
  let fK := fr sK
  check r "lens absent on » rows"
    ((fK.get 0 (tx + w - 1)).ch == '»' && ((fK.rowText 0).splitOn "m").length == 1)
  -- never over the selection: the selected line break stays, the lens starts after it
  let sSel := s0.selectAll
  let fSel := fr sSel
  check r "lens after the selected line break"
    ((fSel.get 1 (lx - 2)).style.bg == s0.theme.selection.bg &&
    (fSel.get 1 lx).ch == 'u')
  -- a click on the lens puts the cursor at the line end (the lens is not text)
  let (sC, _) := update s0 (.mouse { kind := .press, button := .left, col := lx + 3, row := 1 })
  check r "click on the lens places the cursor at the line end" (sC.buf.cur == ⟨1, 6⟩)
  -- toggle command
  let (sT, cT) := Command.run .toggleErrorLens s0
  check r "toggle flips the lens and redraws" (!sT.errorLens && cT == #[.redraw] &&
    (((fr sT).rowText 1).splitOn "unsolved").length == 1)
  check r "error lens: the toggle command turns it back on"
      ((Command.run .toggleErrorLens sT).1.errorLens)
  check r "toggle in the palette" (Command.all.contains .toggleErrorLens &&
    Command.toggleErrorLens.title == "View: Toggle Error Lens")
  -- status label
  check r "status shows ⟳ L42"
    (((statusText { s0 with engineLabel := "supervised ⟳ L42" }).splitOn
    "supervised ⟳ L42").length == 2)

/-! ### The VT emulator (`Ideil.Term.Vt`): fixtures in every chunking, semantics, throughput. -/

namespace VtT
open Ideil.Term.Vt

private def vfeed (vt : VtScreen) (s : String) : VtScreen := vt.feed s.toUTF8

/-- The text of a row of cells, trailing blanks dropped. -/
private def rowStr (row : Array Cell) : String :=
  (String.ofList (row.toList.filter (!·.cont) |>.map (·.ch))).trimAsciiEnd.toString

private def chunked (vt : VtScreen) (b : ByteArray) (n : Nat) : VtScreen := Id.run do
  let mut vt := vt
  for k in [0:(b.size + n - 1) / n] do vt := vt.feed (b.extract (k * n) (k * n + n))
  return vt

private def texts (vt : VtScreen) : Array String := (Array.range vt.rows).map vt.rowText

private def cellAt (vt : VtScreen) (r c : Nat) : Cell := (vt.grid.getD r #[]).getD c {}

private def same (a b : VtScreen) : Bool :=
  a.render 0 == b.render 0 && a.cur == b.cur && a.title == b.title &&
    a.pendingReplies == b.pendingReplies && a.scrollback == b.scrollback && a.modes == b.modes

/-- The VT emulator checks over the fixtures in `tests/fixtures/vt`. -/
def fixtureTests (r : IO.Ref Result) : IO Unit := do
  let dir : System.FilePath := "tests/fixtures/vt"
  let entries ← dir.readDir
  let names := (entries.filterMap fun e =>
    if e.path.extension == some "bin" then e.path.fileStem else none).qsort (· < ·)
  check r "vt: the fixture files are present" (names.size ≥ 15)
  for n in names do
    let bin ← IO.FS.readBinFile (dir / s!"{n}.bin")
    let txtP := dir / s!"{n}.txt"
    let mut cols := 80
    let mut rows := 24
    let mut expect : Option (Array String) := none
    if ← txtP.pathExists then
      let ls := (← IO.FS.readFile txtP).splitOn "\n"
      match (ls.headD "").splitOn " " with
      | [c, rr] => cols := c.toNat!; rows := rr.toNat!
      | _ => pure ()
      expect := some ((ls.drop 1).take rows).toArray
    let base := VtScreen.new cols rows
    let whole := base.feed bin
    let mut line := s!"vt fixture {n}:"
    for k in [1, 7, 64, 4096] do
      let ok := same (chunked base bin k) whole
      check r s!"vt {n}: feeding in chunks of {k} bytes equals feeding at once" ok
      line := line ++ s!" {k}:{if ok then "ok" else "FAIL"}"
    if let some ex := expect then
      let ok := texts whole == ex
      check r s!"vt {n}: the screen rows match the fixture" ok
      line := line ++ s!" rows:{if ok then "ok" else "FAIL"}"
      if !ok then IO.eprintln s!"  got {repr (texts whole)}\n  want {repr ex}"
    let repP := dir / s!"{n}.reply"
    if ← repP.pathExists then
      let want ← IO.FS.readBinFile repP
      let ok := (whole.takeReplies).2 == want
      check r s!"vt {n}: the replies match the fixture" ok
      line := line ++ s!" reply:{if ok then "ok" else "FAIL"}"
    IO.println line

/-- The VT emulator's semantic checks. -/
def semanticTests (r : IO.Ref Result) : IO Unit := do
  let v0 := VtScreen.new 10 3
  -- deferred wrap: the last column sets wrapPending; CR and CUP clear it; a printable wraps
  let a := vfeed v0 "0123456789"
  check r "vt: writing in the last column sets wrap pending"
      (a.cur.wrapPending && a.cur.col == 9 && a.cur.row == 0)
  check r "vt wrapPending cleared by CR"
    (!(vfeed a "\r").cur.wrapPending && (vfeed a "\r").cur.col == 0)
  let b := vfeed a "\x1b[2;2Hx"
  check r "vt wrapPending cleared by CUP" (b.rowText 1 == " x" && b.cur.row == 1)
  check r "vt deferred wrap prints on next row" ((vfeed a "X").rowText 1 == "X")
  check r "vt DECAWM off overwrites last column" ((vfeed v0 "\x1b[?7l0123456789XY").rowText 0 ==
    "012345678Y")
  -- BCE
  let e := vfeed v0 "ab\x1b[44m\x1b[2J"
  check r "vt: erase in display fills with the current background"
      (e.grid.all fun row => row.all fun c => c.ch == ' ' && c.style.bg == .std 4)
  let e2 := vfeed v0 "abcdef\x1b[1;3H\x1b[41m\x1b[K"
  check r "vt: erase in line fills with the current background"
      (e2.rowText 0 == "ab" && (cellAt e2 0 5).style.bg == .std 1 &&
    (cellAt e2 0 1).style.bg == .default)
  -- 1049
  let m := vfeed v0 "hello\x1b[?1049h"
  check r "vt: mode 1049 enters a cleared alternate screen"
      (m.modes.altScreen && m.rowText 0 == "" && m.mainSaved.isSome)
  let m2 := vfeed m "junk\x1b[?1049l"
  check r "vt 1049 restore main grid" (!m2.modes.altScreen && m2.rowText 0 == "hello" &&
    m2.cur.col == 5 && m2.cur.row == 0)
  let m3 := vfeed v0 "ab\x1b[?47hxy\x1b[?47l"
  check r "vt 47 keeps cursor" (m3.rowText 0 == "ab" && m3.cur.col == 4)
  let m4 := vfeed v0 "ab\x1b[?1048h\x1b[3;3H\x1b[?1048lc"
  check r "vt 1048 save/restore cursor" (m4.rowText 0 == "abc")
  -- scrollback
  let big := Id.run do
    let mut s := ""
    for i in [0:5000] do s := s ++ s!"line {i}\r\n"
    return s
  let sb := vfeed (VtScreen.new 80 24) big
  -- every one of the 5000 lines past the screen was a step at which the bound must hold
  let mut most := 0
  let mut step := VtScreen.new 80 24
  for i in [0:5000] do
    step := vfeed step s!"line {i}\r\n"
    most := max most (max step.scrollback.size step.maxScroll)
  check r "vt: the scrollback never holds more than its 2000 rows, at any step"
    (most == 2000 && sb.scrollback.size == 2000 && sb.maxScroll == 2000)
  check r "vt: the scrollback keeps the newest 2000 rows, oldest first"
    (rowStr (sb.sbRow 0) == "line 2977" && rowStr (sb.sbRow 1999) == "line 4976" &&
      sb.sbRows.size == 2000 && rowStr (sb.sbRows[0]!) == "line 2977")
  check r "vt render off shows scrollback" ((sb.render 1).size == 24 &&
    (sb.render 1)[0]! == sb.sbRow 1999 && rowStr ((sb.render 2000)[0]!) == "line 2977" &&
    (sb.render 0)[0]! == sb.grid[0]! &&
    (sb.render 100000).size == 24)
  -- a taller screen takes the newest rows back from a ring that has wrapped round
  let tall := sb.resize 80 30
  check r "vt: a taller screen takes the newest rows back from a full scrollback, in order"
    (tall.rowText 0 == "line 4971" && tall.rowText 5 == "line 4976" &&
      tall.maxScroll == 1994 && rowStr (tall.sbRow 1993) == "line 4970" &&
      rowStr (tall.sbRow 0) == "line 2977")
  let alt := vfeed (VtScreen.new 10 3) "\x1b[?1049h1\r\n2\r\n3\r\n4\r\n5"
  check r "vt alt screen no scrollback" (alt.scrollback.size == 0 && alt.rowText 2 == "5")
  let reg := vfeed (VtScreen.new 10 4) "\x1b[1;3r1\r\n2\r\n3\r\n4\r\n5"
  check r "vt partial region no scrollback" (reg.scrollback.size == 0 && reg.rowText 2 == "5" &&
    reg.rowText 0 == "3")
  -- RIS keeps scrollback and title
  let ris := vfeed (VtScreen.new 10 3) "1\r\n2\r\n3\r\n4\x1b]0;T\x07\x1b[31m\x1b[?25l\x1bc"
  check r "vt RIS keeps scrollback and title" (ris.scrollback.size == 1 && ris.title == "T" &&
    ris.rowText 0 == "" && ris.cur == {} && ris.modes == {})
  -- caps
  let sat := vfeed (VtScreen.new 10 5) "\x1b[99999999;5Hx"
  check r "vt params saturate and clamp" (sat.cur.row == 4 && sat.rowText 4 == "    x")
  let many := vfeed v0 ("\x1b[" ++ String.join (List.replicate 30 "1;"))
  check r "vt param cap 16" (many.parser.params.size == 16)
  let p17 := vfeed v0 "\x1b[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;31mx"
  check r "vt 17th param dropped" ((cellAt p17 0 0).style.fg == .default &&
    (cellAt p17 0 0).style.bold)
  let oscBig := vfeed v0 ("\x1b]0;" ++ String.ofList (List.replicate 5000 'a') ++ "\x07z")
  check r "vt: an over-long OSC string is capped"
      (oscBig.title.length == 4094 && oscBig.rowText 0 == "z")
  let inter := vfeed v0 "\x1b[1 ! \"mx"
  check r "vt: too many escape intermediates are ignored"
      (inter.rowText 0 == "x" && (cellAt inter 0 0).style == {})
  -- DECALN
  let al := vfeed v0 "\x1b#8"
  check r "vt DECALN fills E" (al.grid.all fun row => row.all fun c => c.ch == 'E')
  -- SGR
  let sg := (VtScreen.new 10 2).feed (← IO.FS.readBinFile "tests/fixtures/vt/sgr_colon_hand.bin")
  check r "vt SGR colon forms" ((cellAt sg 0 0).style.fg == .rgb 255 0 0 &&
    (cellAt sg 0 1).style.fg == .idx 208 && (cellAt sg 0 2).style.underline &&
    (cellAt sg 0 3).style.bg == .rgb 1 2 3 && (cellAt sg 0 4).style == {})
  let s2 :=
    vfeed v0 "\x1b[38;5;196;48;2;10;20;30;1mX\x1b[0;100;91;7mY\x1b[39;49;22;27;4mZ\x1b[24;3m!"
  check r "vt SGR semicolon forms"
    ((cellAt s2 0 0).style == { fg := .idx 196, bg := .rgb 10 20 30, bold := true } &&
    (cellAt s2 0 1).style == { fg := .bright 1, bg := .idx 8, reverse := true } &&
    (cellAt s2 0 2).style == { underline := true } && (cellAt s2 0 3).style == { italic := true })
  -- wide chars
  let w := vfeed v0 "中x"
  check r "vt wide char + cont" ((cellAt w 0 0).ch == '中' && (cellAt w 0 1).cont &&
    (cellAt w 0 2).ch == 'x')
  let w2 := vfeed v0 "中\x1b[1;2Hy"
  check r "vt overwrite cont half" ((cellAt w2 0 0).ch == ' ' && (cellAt w2 0 1).ch == 'y' &&
    !(cellAt w2 0 1).cont)
  -- UTF-8
  let u := v0.feed (ByteArray.mk #[0xff, 0x41, 0xc3, 0x42, 0xe2, 0x82])
  let u := u.feed (ByteArray.mk #[0xac, 0xed, 0xa0, 0x80])
  check r "vt UTF-8 invalid and split" (u.rowText 0 == "�A�B€�")
  -- C0 inside CSI, CAN, DCS, graphics
  check r "vt C0 inside CSI" ((vfeed v0 "ab\x1b[1\rCx").rowText 0 == "ax")
  let can := vfeed v0 "\x1b[31\x18m"
  check r "vt: CAN aborts an escape sequence" (can.rowText 0 == "m" && (cellAt can 0 0).style == {})
  check r "vt: DCS and APC strings are consumed without output"
      ((vfeed v0 "\x1bPq#0;1\x1b\\o\x1b_x\x07y\x1b\\k").rowText 0 == "ok")
  check r "vt: the DEC line-drawing set draws box characters"
      ((vfeed v0 "\x1b(0lqkx\x1b(Bq").rowText 0 == "┌─┐│q")
  -- modes
  let tm := vfeed v0 "\x1b[?1h\x1b[?2004h\x1b[?1000h\x1b[?1006h\x1b[4 q"
  check r "vt: the terminal modes are reported to the host"
      (tm.termModes == { appCursor := true, bracketedPaste := true } &&
    tm.modes.mouse == 1000 && tm.modes.mouseSgr && tm.modes.cursorShape == 4)
  check r "vt: the cursor position is none when the cursor is hidden"
      ((vfeed v0 "ab").cursorPos? 0 == some (0, 2) &&
    (vfeed v0 "\x1b[?25l").cursorPos? 0 == none && (vfeed v0 "ab").cursorPos? 1 == none)
  -- tabs, origin, region
  check r "vt HT and CBT" ((vfeed (VtScreen.new 20 2) "\tx\x1b[2Zy").rowText 0 == "y       x")
  let org := vfeed (VtScreen.new 10 5) "\x1b[2;4r\x1b[?6h\x1b[1;1Hx\x1b[9;1Hy"
  check r "vt: origin mode places rows inside the scroll region"
      (org.rowText 1 == "x" && org.rowText 3 == "y")
  check r "vt CUU stops at region top"
    ((vfeed (VtScreen.new 10 5) "\x1b[2;4r\x1b[3;1H\x1b[9Ax").rowText 1 == "x")
  check r "vt: REP repeats the last printed character" ((vfeed v0 "a\x1b[3b").rowText 0 == "aaaa")
  check r "vt: LNM makes a line feed return to column 0"
      ((vfeed v0 "\x1b[20hab\ncd").rowText 1 == "cd")
  -- replies
  let (dsr, rep) := (vfeed v0 "\x1b[5n").takeReplies
  check r "vt: the pending replies are taken once"
      (rep == "\x1b[0n".toUTF8 && dsr.pendingReplies.size == 0)
  -- resize
  let rs := (vfeed (VtScreen.new 10 5) "abcdefgh\x1b[2;4r\x1b[5;5H").resize 5 3
  -- the cursor was on row 4 of 5, so the 2 top rows went to scrollback
  check r "vt resize keeps the cursor row (top rows to scrollback)"
    (rs.rowText 0 == "" && rs.rows == 3 &&
    rs.cols == 5 && rs.scrollback.size == 2 && ((rs.render 2).getD 0 #[]).size == 5 &&
    rs.cur.row == 2 && rs.cur.col == 4 && rs.scrollTop == 0 && rs.scrollBottom == 2 &&
    rs.tabStops.size == 5 && rs.grid.all (·.size == 5))
  -- regression: 8 lines and a prompt in 10 rows, shrink to 4: the last lines stay, the rest is
  -- scrollback; grow back to 10: they return from scrollback in order
  let eight := vfeed (VtScreen.new 20 10)
    "line1\r\nline2\r\nline3\r\nline4\r\nline5\r\nline6\r\nline7\r\nline8\r\n$ "
  let sh := eight.resize 20 4
  check r "vt shrink keeps the last lines and the prompt"
    (sh.rowText 0 == "line6" && sh.rowText 2 == "line8" && sh.rowText 3 == "$" && sh.cur.row == 3 &&
     sh.scrollback.size == 5)
  let gr := sh.resize 20 10
  check r "vt grow pulls rows back from scrollback"
    (gr.rowText 0 == "line1" && gr.rowText 7 == "line8" && gr.rowText 8 == "$" && gr.cur.row == 8 &&
     gr.scrollback.size == 0)
  let few := (vfeed (VtScreen.new 10 5) "ab").resize 10 2
  check r "vt shrink with the cursor on top drops blank bottom rows"
    (few.rowText 0 == "ab" && few.scrollback.size == 0)
  let alt := (vfeed (VtScreen.new 10 5) "\x1b[?1049hfull\x1b[5;1H").resize 10 2
  check r "vt alt screen stays anchored top-left"
    (alt.rowText 0 == "full" && alt.scrollback.size == 0)
  let rw := (vfeed (VtScreen.new 10 2) "abcd中").resize 5 2
  check r "vt resize cuts wide glyph" (rw.rowText 0 == "abcd" && !(cellAt rw 0 4).cont)
  let ra := ((vfeed (VtScreen.new 10 3) "main\x1b[?1049h").resize 20 4).feed "\x1b[?1049l".toUTF8
  check r "vt resize on alt keeps main" (ra.rowText 0 == "main" && ra.grid.size == 4 && ra.grid.all
    (·.size == 20))

private def throughput (r : IO.Ref Result) : IO Unit := do
  let t ← LeanTests.Support.runtimeBit   -- keeps the input a runtime value
  let mut b : ByteArray := .empty
  let mut i := t
  while b.size < 1000000 do
    for j in [0:6] do
      b := b ++ s!"\x1b[3{(i + j) % 8}m word{j} \x1b[0m".toUTF8
    b := b ++ "\r\n".toUTF8
    i := i + 1
  let (n, ms, wall) ← LeanTests.Support.timedPure fun _ =>
    ((VtScreen.new 80 24).feed b).scrollback.size
  LeanTests.Support.say note!"vt: {b.size} bytes fed in {ms.msText} ms CPU ({wall.msText} ms wall)"
  LeanTests.Support.boundCheck (boundsOf r) "vt 1 MB < 500 ms" ms (.ofMs 500) (strict := true)
  check r "vt 1 MB: 2,000 rows of scrollback" (n == 2000)

/-- The VT emulator checks (its throughput is `timing`). -/
def run (r : IO.Ref Result) : IO Unit := do
  fixtureTests r
  semanticTests r

/-- The VT emulator's throughput (a timing unit: the `unit-timing` stage runs it under the timing
lock): `seq` output and SGR-heavy text. -/
def timing (r : IO.Ref Result) : IO Unit := do
  -- emulator throughput: `seq 1 300000` (about 2 MB) in 64 KB chunks under 1 s
  let seqOut := Id.run do
    let mut b := ByteArray.empty
    for i in [1:300001] do b := b ++ (toString i ++ "\r\n").toUTF8
    return b
  let feedAll (_ : Unit) : VtScreen := Id.run do
    let mut vtp := VtScreen.new 120 12
    let mut off := 0
    while off < seqOut.size do
      vtp := (vtp.feed (seqOut.extract off (off + 65536))).takeReplies.1
      off := off + 65536
    return vtp
  let (vtp, dt, wall) ← LeanTests.Support.timedPure feedAll
  LeanTests.Support.say
    note!"vt throughput: {seqOut.size} bytes in {dt.msText} ms CPU ({wall.msText} ms wall)"
  LeanTests.Support.boundCheck (boundsOf r) "vt feeds 2 MB of seq output under 1 s" dt (.ofMs 1000)
    (strict := true)
  check r "vt feeds 2 MB of seq output: its last number on the last row"
    (vtp.rowText 10 == "300000")
  throughput r

end VtT
/-! ### Context menus (`Ideil/UI/ContextMenu.lean`, `Ideil/UI/RunMenu.lean`). -/
namespace ContextMenuTests

private def titles (items : Array MenuItem) : List String := items.toList.map (·.title)

private def menu? (s : State) : Option ContextMenu :=
  match s.overlay with | some (.contextMenu m) => some m | _ => none

private def rpress (s : State) (col row : Nat) : State × Array Cmd :=
  update s (.mouse { kind := .press, button := .right, col, row })

/-- The context menu checks. -/
def run (r : IO.Ref Result) : IO Unit := do
  -- items per context
  check r "text items: selection, identifier, writable"
    (titles (ContextMenu.forText true true false true) ==
    ["Cut", "Copy", "Paste", "Go to Definition", "Show Hover", "Find All References",
      "Rename Symbol",
     "Open Documentation", "Toggle Line Comment", "Select All"])  -- Open Documentation
  check r "text items: no selection, no identifier, writable"
    (titles (ContextMenu.forText false false false true) ==
    ["Paste", "Toggle Line Comment", "Select All"])
  check r "text items: read-only with a selection and an identifier"
    (titles (ContextMenu.forText true true false false) ==
      ["Copy", "Go to Definition", "Show Hover", "Find All References", "Open Documentation",
        "Select All"])
  check r "text items: keys from the key map (TUI)"
    (((ContextMenu.forText true true false true).find? (·.title == "Copy")).map (·.keys) ==
      some "Ctrl-C" &&
     ((ContextMenu.forText true true false true).find? (·.title == "Go to Definition")).map
       (·.keys) == some "F12")
  check r "context menu: the tree entry items in order"
      (titles (ContextMenu.forTree "/w/a.lean" false) ==
    ["Open", "New File…", "New Folder…", "Rename…", "Delete…", "Reveal in Sidebar", "Copy Path",
      "Refresh"] &&
    (ContextMenu.forTree "/w/a.lean" false)[6]!.action == .copyPath "/w/a.lean" &&
    (ContextMenu.forTree "/w/a.lean" false)[1]!.action == .treeNew "/w" false)
  check r "context menu: the tab items in order" (titles (ContextMenu.forTab 2 false) ==
    ["Close", "Close Others", "Save", "Open to the Side", "Move to Other Group",
      "Revert", "Diff with HEAD", "Compare With…", "Close to the Right", "Close Saved", "Close All"]
        &&
    (ContextMenu.forTab 2 false)[1]!.action == .closeOthers 2 &&
      (ContextMenu.forTab 0 true)[0]!.keys == "Ctrl-W")
  check r "panel and infoview items" (titles (ContextMenu.forPanel (some 3)) ==
    ["Jump", "Hide Panel"] &&
    titles (ContextMenu.forPanel none) == ["Hide Panel"] && (ContextMenu.forInfoview).size == 2)
  check r "context menu: Shift-F10 is bound to the menu command"
      (KeyMap.lookup .editor (.key (.fn 10) { shift := true }) ==
    some .contextMenu &&
    KeyMap.lookup .editor (.key (.fn 10) {}) == some .problems)
  -- a right press on an identifier moves the cursor there and offers the navigation commands
  let s0 := State.ofDoc { buf := Buffer.ofLines #["def foo := 1", "-- foo bar", "foo"] } 100 30
  let x0 := (layout s0).text.x
  let (o1, c1) := rpress s0 (x0 + 2) 2
  let m1 := menu? o1
  check r "right press outside the selection moves the cursor"
    (o1.buf.cur == ⟨2, 2⟩ && o1.anchor.isNone &&
    c1.isEmpty && o1.drag.isNone)
  check r "context menu: the identifier items in order" ((m1.map (titles ·.items)) == some
    ["Paste", "Go to Definition", "Show Hover", "Find All References", "Rename Symbol",
      "Open Documentation",
     "Toggle Line Comment", "Select All"] && (m1.map (·.«from»)) == some .text &&
       (m1.map (·.rect.y)) == some 3)
  -- in a comment: no identifier commands
  let (oc, _) := rpress s0 (x0 + 4) 1
  check r "no identifier commands in a comment" ((menu? oc).map (titles ·.items) ==
    some ["Paste", "Toggle Line Comment", "Select All"] && oc.buf.cur == ⟨1, 4⟩)
  -- Esc closes; another key closes and still acts
  let (e1, _) := updateKey o1 .esc
  check r "Esc closes the menu" (e1.overlay.isNone && e1.buf.lines == s0.buf.lines)
  let (k1, kc) := updateKey o1 (.char 'x')
  check r "another key closes the menu and acts" (k1.overlay.isNone && k1.buf.getLine 2 ==
    "foxo" &&
    kc.contains .docChanged)
  let (d1, _) := updateKey o1 .down
  check r "Down moves the selection" ((menu? d1).map (·.sel) == some 1)
  -- a right press inside the selection keeps it (anchor and cursor)
  let sSel := (s0.setBuf (s0.buf.setCursor ⟨0, 7⟩)).setAnchor (some ⟨0, 4⟩)
  let (i1, _) := rpress sSel (x0 + 5) 0
  check r "right press inside the selection keeps the anchor"
    (i1.anchor == some ⟨0, 4⟩ && i1.buf.cur == ⟨0, 7⟩ &&
    ((menu? i1).map fun m => (titles m.items).take 2) == some ["Cut", "Copy"])
  -- Enter on Copy: the selection goes to the clipboard
  let (i2, _) := updateKey i1 .down
  let (i3, ic) := updateKey i2 .enter
  check r "Enter on Copy copies" (i3.overlay.isNone && i3.clipboard == "foo" && ic.contains
    (.setClipboard "foo"))
  -- outside the selection: the cursor moves, the selection goes
  let (i4, _) := rpress sSel (x0 + 1) 2
  check r "right press outside the selection clears it"
    (i4.anchor.isNone && i4.buf.cur == ⟨2, 1⟩)
  -- a left press on a row runs it; a press outside closes the menu and acts as usual
  let some m1' := m1 | check r "menu opened" false; return
  let selAllRow := m1'.rect.y + 7  -- one more row
  let (l1, _) := update o1
    (.mouse { kind := .press, button := .left, col := m1'.rect.x + 1, row := selAllRow })
  check r "left press on a row runs it (Select All)"
    (l1.overlay.isNone && l1.anchor == some ⟨0, 0⟩)
  let (l2, _) := update o1 (.mouse { kind := .press, button := .left, col := x0 + 1, row := 0 })
  check r "press outside closes and places the cursor"
    (l2.overlay.isNone && l2.buf.cur == ⟨0, 1⟩)
  let (l3, _) := update o1
    (.mouse { kind := .drag, button := .none, col := m1'.rect.x + 1, row := m1'.rect.y + 2 })
  check r "motion over the menu moves the selection" ((menu? l3).map (·.sel) == some 2)
  let (l4, _) := update o1 (.mouse { kind := .release, button := .right, col := x0 + 2, row := 2 })
  check r "the release of the opening press keeps the menu" ((menu? l4).isSome)
  -- Shift-F10 opens at the cursor cell
  let (f1, _) := update (s0.setBuf (s0.buf.setCursor ⟨2, 1⟩)) (.key (.fn 10) { shift := true })
  check r "Shift-F10 opens at the cursor" ((menu? f1).map (·.rect.y) == some 3 &&
    (menu? f1).map (·.rect.x) == some (x0 + 1))
  -- read-only: no Cut / Paste / Rename / comment; no engine, so no identifier items
  let sRo := State.ofDoc { buf := Buffer.ofLines #["foo"], readOnly := true } 100 30
  let (ro, _) := rpress sRo (x0 + 1) 0
  check r "context menu: a read-only text offers only Select All"
    ((menu? ro).map (titles ·.items) == some ["Select All"])
  -- keywords and (semantic) tactics are not symbols
  let sKw := State.ofDoc { buf := Buffer.ofLines #["def foo := by", "  constructor"] } 100 30
  let (kw, _) := rpress sKw (x0 + 1) 0
  check r "context menu: no symbol items on a keyword"
    ((menu? kw).map (fun m => (titles m.items).contains "Go to Definition") == some false)
  let (kw2, _) := rpress sKw (x0 + 5) 0
  check r "context menu: symbol items on an identifier"
    ((menu? kw2).map (fun m => (titles m.items).contains "Go to Definition") == some true)
  let semTac : SemLines := { toks := #[#[], #[{ col := 2, len := 11, kind := .keyword }]],
                             text := #["def foo := by", "  constructor"], complete := true }
  let sTac := sKw.modifyDoc fun d => { d with semTokens := some semTac }
  let (tac, _) := rpress sTac (x0 + 4) 1
  check r "context menu: no symbol items on a semantic tactic keyword"
    ((menu? tac).map (fun m => (titles m.items).contains "Go to Definition") == some false)
  -- no Save on a read-only tab
  check r "tab menu: no Save on a read-only tab"
    ((ContextMenu.forTab 0 true false false).map (·.title) ==
      #["Close", "Close Others", "Open to the Side", "Move to Other Group", "Diff with HEAD",
      "Compare With…", "Close to the Right", "Close Saved", "Close All"] &&
     (ContextMenu.forTab 0 true).size == 11)
  -- tabs: Close Others leaves one tab
  let dA : EditorDoc := { buf := Buffer.ofLines #["a"], doc := { path := "/w/a.lean" } }
  let dB : EditorDoc := { buf := Buffer.ofLines #["b"], doc := { path := "/w/b.lean" } }
  let dC : EditorDoc := { buf := Buffer.ofLines #["c"], doc := { path := "/w/c.lean" } }
  let sT : State := { docs := #[dA, dB, dC], cols := 100, rows := 30 }
  let (t1, _) := rpress sT 18 0
  check r "right press on a tab"
    ((menu? t1).map (titles ·.items) == some ["Close", "Close Others", "Save", "Open to the Side",
    "Move to Other Group",
      "Copy Path", "Reveal in Sidebar", "Revert", "Diff with HEAD", "Compare With…",
        "Close to the Right", "Close Saved", "Close All"] &&
    (menu? t1).map (·.«from») == some .tabBar)
  let (t2, _) := updateKey t1 .down
  let (t3, tc) := updateKey t2 .enter
  check r "Close Others leaves one tab" (t3.docs.size == 1 && t3.doc.path == "/w/c.lean" &&
    t3.active == 0 &&
    tc.contains .docSwitched)
  let dBd : EditorDoc := { dB with doc := { dB.doc with dirty := true } }
  let (t4, _) := Command.closeOtherTabs.run { sT with docs := #[dA, dBd, dC] }
  check r "Close Other Tabs keeps a dirty tab"
    (t4.docs.size == 2 && t4.doc.path == "/w/a.lean" &&
    (t4.message.splitOn "unsaved").length == 2)
  -- Copy Path puts the path on the clipboard
  let (p1, pc) := Command.copyPath.run { sT with active := 1 }
  check r "context menu: Copy Path puts the path on the clipboard"
      (p1.clipboard == "/w/b.lean" && pc.contains (.setClipboard "/w/b.lean"))
  -- the menu draws in the popup style with the keys on the right
  let row3 := (render o1 100 30).rowText 3
  check r "menu drawn below the clicked row" ((row3.splitOn " Paste").length == 2 &&
    (row3.splitOn "Ctrl-V").length == 2)
  -- the palette lists the new commands
  check r "context menu: its commands are listed in the palette"
      (Command.all.contains .contextMenu && Command.all.contains
    .closeOtherTabs &&
    Command.all.contains .copyPath)

end ContextMenuTests

/-! ### The terminal key encoder (`Ideil.Term.Encode`), checked by round trips through the
decoder. -/
namespace EncodeT
open Ideil.Term

private def dec (b : ByteArray) : Array InputEvent := Input.decodeStringEv (String.fromUTF8! b)

/-- `Encode.key k m` decodes back to exactly `.key k m`. -/
def rt (k : Key) (m : Mods) (modes : TermModes := {}) : Bool :=
  dec (Encode.key k m modes) == #[.key k m]

private def allMods : List Mods :=
  [{}, { shift := true }, { alt := true }, { ctrl := true }, { shift := true, alt := true },
   { shift := true, ctrl := true }, { alt := true, ctrl := true },
   { shift := true, alt := true, ctrl := true }]

/-- The terminal key encoder checks. -/
def run (r : IO.Ref Result) : IO Unit := do
  -- keys with a CSI form carry every modifier
  let csiKeys : List Key := [.up, .down, .left, .right, .home, .endKey, .delete, .insert, .pageUp,
    .pageDown] ++ (List.range 12).map (fun i => Key.fn (i + 1))
  let bad := csiKeys.flatMap fun k => allMods.filterMap fun m => if rt k m then none else
    some (k, m)
  check r s!"encode CSI keys x mods round trip {repr (bad.take 3)}" bad.isEmpty
  -- characters (plain; Alt as an ESC prefix for ASCII)
  check r "encode: characters round trip through the terminal encoding"
      (['a', 'Z', '1', '~', 'é', '∀', '𝔽'].all (fun c => rt (.char c) {}) &&
    ['a', 'Z', '1', '~'].all (fun c => rt (.char c) { alt := true }))
  -- control keys; the decoder never sets `ctrl` on `.ctrl c` (lossy: compare without it)
  -- (Ctrl-H/I/J/M are Backspace/Tab/Enter in the decoder)
  let ctrls := "abcdefgklnopqrstuvwxyz".toList ++ [' ', '\\', ']', '^', '/']
  check r "encode: control keys round trip" (ctrls.all fun c => rt (.ctrl c) {} &&
    dec (Encode.key (.ctrl c) { ctrl := true }) == #[.key (.ctrl c) {}])
  check r "encode: control keys give their control bytes" (Encode.key (.ctrl '[') {} == ⟨#[0x1b]⟩ &&
    Encode.key (.ctrl '_') {} == ⟨#[0x1f]⟩ && Encode.key (.char 'c') { ctrl := true } == ⟨#[3]⟩ &&
    Encode.key (.ctrl 'a') { alt := true } == ⟨#[0x1b, 1]⟩)
  check r "encode enter tab backspace esc" (rt .enter {} && rt .enter { alt := true } &&
    rt .tab {} &&
    rt .tab { shift := true } && rt .backspace {} && rt .backspace { alt := true } && rt .esc {} &&
    Encode.key .tab { shift := true } == "\x1b[Z".toUTF8)
  -- lossy: Ctrl-Backspace is 0x08 (decodes as plain Backspace); Ctrl+Home/End as `.home {ctrl}`
  check r "encode: Ctrl-Backspace is byte 8" (Encode.key .backspace { ctrl := true } == ⟨#[8]⟩ &&
    dec (Encode.key .backspace { ctrl := true }) == #[.key .backspace {}])
  check r "encode: Ctrl-Home and Ctrl-End use modified sequences"
      (Encode.key .ctrlHome {} == "\x1b[1;5H".toUTF8 &&
    ((dec (Encode.key .ctrlHome {})).map InputEvent.toKey?) == #[some .ctrlHome] &&
    ((dec (Encode.key .ctrlEnd {})).map InputEvent.toKey?) == #[some .ctrlEnd])
  check r "encode: function keys use their sequences" (Encode.key (.fn 1) {} == "\x1bOP".toUTF8 &&
    Encode.key (.fn 4) { shift := true } == "\x1b[1;2S".toUTF8 &&
    Encode.key (.fn 5) {} == "\x1b[15~".toUTF8 && Encode.key (.fn 12) { ctrl := true } ==
      "\x1b[24;5~".toUTF8 &&
    Encode.key (.fn 13) {} == .empty && Encode.key (.fn 0) {} == .empty)
  check r "encode: the modifier parameter values"
    (Encode.modParam {} == 1 && Encode.modParam { shift := true, ctrl := true } == 6 &&
    Encode.modParam { shift := true, alt := true, ctrl := true, cmd := true } == 8)
  -- DECCKM: unmodified cursor keys are SS3 (decoded by `ss3Key`); modified ones stay CSI
  let ac : TermModes := { appCursor := true }
  check r "encode: application cursor mode uses SS3 sequences"
      ([Key.up, .down, .left, .right, .home, .endKey].all (rt · {} ac) &&
    Encode.key .up {} ac == "\x1bOA".toUTF8 && Encode.key .up { shift := true } ac ==
      "\x1b[1;2A".toUTF8 &&
    Encode.key .up {} == "\x1b[A".toUTF8)
  -- paste: bracketed round trips through the decoder's end-marker search; plain `\n` → `\r`
  let bp : TermModes := { bracketedPaste := true }
  check r "encode: bracketed paste wraps the text; an end marker in it arrives as text, ESC as ␛"
      (rt (.paste "a\nb ∀") {} bp && rt (.paste "") {} bp &&
    dec (Encode.paste "x\x1b[201~y" bp) == #[.key (.paste "x␛[201~y")])
  check r "encode: a plain paste turns newlines into carriage returns"
      (Encode.paste "a\nb\r\nc" {} == "a\rb\rc".toUTF8 &&
    Encode.key (.paste "q\n") {} == "q\r".toUTF8)
  check r "encode: unknown keys encode to nothing"
      (Encode.key .unknown {} == .empty && Encode.key (.ctrl '!') {} == .empty)
  check r "decode insert, ctrl-\\ ctrl-^" (dec "\x1b[2~\x1c\x1e".toUTF8 ==
    #[.key .insert, .key (.ctrl '\\'), .key (.ctrl '^')])

end EncodeT

/-! ### `Ideil.Rt.Pty` against real programs. Every spawned child is closed (and reaped). -/
namespace PtyT
open Ideil.Rt Ideil.Rt.IO

/-- Read until `done acc`, EOF, or `ms` elapse; returns the text and whether EOF was seen. -/
partial def collect (p : Pty) (ms : Nat) (done : String → Bool := fun _ => false) :
    IO (String × Bool) := do
  let deadline := (← monoMs) + ms
  let rec go (acc : ByteArray) : IO (String × Bool) := do
    let s := decodeLossy acc
    if done s then return (s, false)
    if (← monoMs) ≥ deadline then return (s, false)
    p.flush
    discard <| poll #[(p.master, .input)] 20
    match ← p.readAvailable with
    | none => return (s, true)
    | some b => go (acc ++ b)
  go .empty

private partial def waitExit (p : Pty) (ms : Nat) : IO (Option UInt32) := do
  let deadline := (← monoMs) + ms
  let rec go : IO (Option UInt32) := do
    if let some s ← p.tryWait then return some s
    if (← monoMs) ≥ deadline then return none
    IO.sleep 5; go
  go

private def withPty (prog : String) (args : Array String) (cols rows : Nat) (k : Pty → IO Unit) : IO
  Unit := do
  -- HISTFILE empty, so the interactive `/bin/sh -i` below writes no ~/.bash_history
  let p ← Pty.spawnUngated prog args
    (((← environ).filter (·.1 != "HISTFILE")).push ("HISTFILE", "")) ""
    cols rows
  try k p finally discard <| p.close 100

/-- The checks of `Ideil.Rt.Pty` against real programs. -/
def run (r : IO.Ref Result) : IO Unit := do
  check r "pty: resolveProgram finds programs on the path"
      ((← Pty.resolveProgram "sh") == some "/bin/sh" &&
    (← Pty.resolveProgram "/bin/cat") == some "/bin/cat" &&
    (← Pty.resolveProgram "no-such-program-ideil") == none)
  -- /bin/echo: output with the tty's ONLCR, then EOF, then exit 0
  withPty "/bin/echo" #["hi"] 80 24 fun p => do
    let (out, eof) ← collect p 3000
    let st ← waitExit p 2000
    IO.println s!"pty echo: {repr out} eof={eof} exit={st}"
    check r "pty: a child printing hi exits with status 0" (out == "hi\r\n" && eof && st == some 0)
  -- the child keeps only 0, 1, 2: three files the test opens (no close-on-exec)
  -- must not be open in the shell
  let fs ← (List.range 3).mapM fun _ => Ideil.Rt.IO.Fd.openRead "/dev/null"
  let script :=
    "for f in 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20; do [ -e /dev/fd/$f ] && printf \
    'leak%s ' $f; done; echo end"
  withPty "/bin/sh" #["-c", script] 80 24 fun p => do
    let (out, _) ← collect p 3000
    IO.println s!"pty child fds (test fds {fs.map (·.fd)}): {repr out}"
    check r "pty child inherits only 0-2"
      ((out.splitOn "leak").length == 1 && (out.splitOn "end").length == 2)
  for f in fs do Ideil.Rt.IO.Fd.close f
  -- window size, echo through the line discipline, close reaps
  let p ← Pty.spawnUngated "/bin/sh" #["-c", "stty size; cat"] (← environ) "" 80 25
  try
    let (out, _) ← collect p 3000 (·.contains '\n')
    p.write "abc\n".toUTF8
    let (out2, _) ← collect p 3000 fun s => (s.splitOn "abc").length ≥ 3
    IO.println s!"pty stty: {repr out} then {repr out2}"
    check r "pty stty size 25 80" (out == "25 80\r\n")
    check r "pty: written bytes are echoed by the child" ((out2.splitOn "abc\r\n").length ≥ 3)
    let p' ← p.resize 100 30
    check r "pty: resizing reports the new size" (p'.cols == 100 && p'.rows == 30)
  finally
    let code ← p.close 100
    let st ← p.tryWait
    IO.println s!"pty close: {code}"
    check r "pty: closing reaps the child and returns its status" (st == some code)
  -- `busy` while an interactive shell runs a command, not while it waits
  withPty "/bin/sh" #["-i"] 80 24 fun p => do
    discard <| collect p 1500 (·.contains '$')
    let idle ← p.busy
    p.write "sleep 3\n".toUTF8
    let deadline := (← monoMs) + 2000
    let mut running := false
    while !running && (← monoMs) < deadline do
      discard <| p.readAvailable
      running ← p.busy
      IO.sleep 20
    IO.println s!"pty busy: idle={idle} running={running}"
    check r "pty busy: shell idle → false, sleep → true" (!idle && running)
  -- poll with no fds waits the timeout (its floor: a busy machine only makes it longer)
  let (rdy, waited) ← LeanTests.Support.timeOf (poll #[] 10)
  check r "poll #[] 10 ms: nothing ready" rdy.isEmpty
  LeanTests.Support.floorCheck (boundsOf r) "poll #[] 10 ms: waits its timeout" waited
    (.ofMs 10)
  -- a 200 KB write never blocks; the queue drains as `cat` reads
  withPty "/bin/cat" #[] 80 24 fun p => do
    let line := String.ofList (List.replicate 99 'x') ++ "\n"
    let big := (String.join (List.replicate 2000 line)).toUTF8
    let (_, wrote) ← LeanTests.Support.timeOf (p.write big)
    let t1 ← monoMs
    let q0 ← p.pending
    let deadline := t1 + 20000
    let mut got := 0
    let mut lastData := t1
    repeat
      p.flush
      match ← p.readAvailable with
      | some b => if b.size > 0 then got := got + b.size; lastData ← monoMs
      | none => break
      let now ← monoMs
      -- done once the queue is empty and the echo/output has gone quiet
      if (← p.pending) == 0 && now ≥ lastData + 300 then break
      if now ≥ deadline then break
      discard <| poll #[(p.master, .input)] 5
    let q1 ← p.pending
    LeanTests.Support.say
      note!"pty 200 KB write: returned in {wrote.msText} ms with {q0} pending; drained to {q1}, \
      read {got} bytes in {(← monoMs) - t1} ms"
    check r "pty big write: queued and drained" (q0 > 0 && q1 == 0 && got > big.size)
    LeanTests.Support.loadBoundTime (boundsOf r) "pty big write does not block (returns within 1 s)"
      wrote (.ofMs 1000) (strict := true)

end PtyT

/-! ### Theme slots, specs, presets, the text format, the theme file, live apply.
`ThemeTests.run` returns (passed, failed). -/

namespace ThemeTests

private def kinds : List Ideil.Lang.Lex.Kind :=
  [.text, .comment, .docComment, .string, .interp, .char, .number, .keyword, .hashCommand,
   .attribute, .sorry, .ident, .symbol, .variable, .property, .function]

private def sevs : List Severity := [.error, .warning, .info]

/-- Every field of two themes, the function-valued ones at every `Lex.Kind` / `Severity`;
the names of the fields that differ. -/
def themeDiff (a b : Theme) : List String :=
  let st : List (String × Style × Style) := [
    ("editor", a.editor, b.editor), ("gutter", a.gutter, b.gutter),
    ("gutterCurrent", a.gutterCurrent, b.gutterCurrent), ("selection", a.selection, b.selection),
    ("tabBar", a.tabBar, b.tabBar), ("tabActive", a.tabActive, b.tabActive),
    ("border", a.border, b.border), ("header", a.header, b.header), ("dim", a.dim, b.dim),
    ("status", a.status, b.status), ("confirm", a.confirm, b.confirm), ("popup", a.popup, b.popup),
    ("popupSel", a.popupSel, b.popupSel), ("promptBorder", a.promptBorder, b.promptBorder),
    ("panelHeader", a.panelHeader, b.panelHeader), ("panelSel", a.panelSel, b.panelSel),
    ("panelError", a.panelError, b.panelError), ("helpBorder", a.helpBorder, b.helpBorder)] ++
    kinds.map (fun k => (s!"token {repr k}", a.token k, b.token k)) ++
    sevs.map (fun v => (s!"diag {repr v}", a.diag v, b.diag v)) ++
    [("progress", a.progress, b.progress)] ++
    [("success", a.success, b.success), ("infoStale", a.infoStale, b.infoStale)] ++
    [("gitAdded", a.gitAdded, b.gitAdded), ("gitModified", a.gitModified, b.gitModified),
     ("gitDeleted", a.gitDeleted, b.gitDeleted)] ++
    sevs.map (fun v => (s!"lens {repr v}", a.lens v, b.lens v))
  let co : List (String × Color × Color) := [
    ("currentLineBg", a.currentLineBg, b.currentLineBg),
      ("trailingWsBg", a.trailingWsBg, b.trailingWsBg),
    ("bracketMatchBg", a.bracketMatchBg, b.bracketMatchBg),
      ("findMatchBg", a.findMatchBg, b.findMatchBg),
    ("findCurrentBg", a.findCurrentBg, b.findCurrentBg), ("abbrevFg", a.abbrevFg, b.abbrevFg),
    ("borderLine", a.borderLine, b.borderLine), ("tabActiveBg", a.tabActiveBg, b.tabActiveBg),
    ("tabInactiveBg", a.tabInactiveBg, b.tabInactiveBg),
      ("tabUnderline", a.tabUnderline, b.tabUnderline),
    ("panelEdge", a.panelEdge, b.panelEdge), ("findEdge", a.findEdge, b.findEdge),
    ("sidebarBg", a.sidebarBg, b.sidebarBg)] ++
    sevs.map (fun v => (s!"messageFg {repr v}", a.messageFg v, b.messageFg v))
  (st.filter (fun (_, x, y) => x != y)).map (·.1) ++ (co.filter (fun (_, x, y) => x != y)).map
    (·.1) ++
    (if a.radiusPx != b.radiusPx then ["radiusPx"] else [])

private def stOf (lines : Array String) (cols : Nat := 80) (rows : Nat := 24) : State :=
  (State.ofDoc { buf := Buffer.ofLines lines } cols rows).ensureVisible

private def frame (s : State) : Screen := render s.prepareFrame s.cols s.rows

/-- The theme checks; returns (passed, failed). -/
def run : IO (Nat × Nat) := do
  let r ← IO.mkRef ((0, 0) : Nat × Nat)
  let check (name : String) (ok : Bool) (detail : String := "") : IO Unit :=
    countPair r name ok fun _ => failIndented name detail
  -- slots: keys unique and parseable
  let keys := ThemeSlot.all.map (·.key)
  check "theme: the slot list has all 190 slots"
      (ThemeSlot.all.size == 190) s!"{ThemeSlot.all.size}"
  check "theme slot keys unique" (keys.toList.eraseDups.length == keys.size)
  check "theme slot ofKey? inverts key" (ThemeSlot.all.all fun sl => ThemeSlot.ofKey? sl.key ==
    some sl)
  check "theme: slots have their documented keys" (ThemeSlot.tokKeyword.key == "token.keyword" &&
    ThemeSlot.selection.key == "editor.selection" && ThemeSlot.accent.key == "chrome.accent" &&
    ThemeSlot.status.key == "chrome.status" && ThemeSlot.tokKeyword.group == "Tokens")
  -- presets: complete, round trip through the text format
  let presets := #[ThemeSpec.darkPlus, .darkPlusGui, .dark16, .light]
  for (p, pi) in presets.zipIdx do
    check s!"theme: the preset {p.name} (number {pi + 1}) is complete"
        (p.isComplete && p.complete == p)
    check s!"theme: the preset {p.name} (number {pi + 1}) round trips through its lines"
        (ThemeSpec.ofLines p.toLines == p)
      s!"{(ThemeSpec.ofLines p.toLines).styles.size}"
  check "theme: complete fills missing slots from Dark+"
      (({ name := "x" } : ThemeSpec).complete.isComplete &&
    (({ name := "x" } : ThemeSpec).complete.get .tokKeyword) == ThemeSpec.darkPlus.get .tokKeyword)
  -- ofSpec of the presets = today's themes, field for field
  let d1 := themeDiff (Theme.ofSpec .darkPlus {}) Theme.dark
  check "ofSpec darkPlus == Theme.dark" d1.isEmpty s!"{d1}"
  let d2 := themeDiff (Theme.ofSpec .darkPlusGui {}) Theme.gui
  check "ofSpec darkPlusGui == Theme.gui" d2.isEmpty s!"{d2}"
  let d3 := themeDiff (Theme.ofSpec .dark16 {}) Theme.dark16
  check "ofSpec dark16 == Theme.dark16" d3.isEmpty s!"{d3}"
  check "gui = darkPlus + overlay" (ThemeSpec.darkPlus.overlay ThemeSpec.guiOverlay ==
    ThemeSpec.darkPlusGui &&
    ThemeSpec.guiOverlay.size == 8) s!"{ThemeSpec.guiOverlay.size}"
  check "state default theme is darkPlus"
    (themeDiff ({} : State).theme (Theme.ofSpec ({} : State).themeSpec {})).isEmpty
  -- the text format
  let dp := ThemeSpec.darkPlus
  check "theme: the keyword style prints as text"
      (ThemeSpec.styleStr (dp.get .tokKeyword) == "#569CD6 bold")
  check "theme: the selection style prints as text"
      (ThemeSpec.styleStr (dp.get .selection) == "fg:default bg:#264F78")
  check "theme: the status style prints as text"
      (ThemeSpec.styleStr (dp.get .status) == "reverse" &&
    ThemeSpec.styleStr (dp.get .editor) == "default")
  check "theme text header lines" (dp.toLines[0]! == "name = Dark+" && dp.toLines[1]! ==
    "radius = 6" &&
    dp.toLines.contains "token.keyword = #569CD6 bold")
  check "theme: colour names parse to colours"
      (ThemeSpec.parseColor? "idx:236" == some (.idx 236) &&
    ThemeSpec.parseColor? "std:3" == some (.std 3) && ThemeSpec.parseColor? "bright:0" ==
      some (.bright 0) &&
    ThemeSpec.parseColor? "default" == some .default && ThemeSpec.parseColor? "#abcdef" ==
      some (.rgb 0xAB 0xCD 0xEF) &&
    ThemeSpec.parseColor? "#abcde" == none && ThemeSpec.parseColor? "red" == none)
  let parsed := ThemeSpec.ofLines #["# a comment", "", "foo.bar = #FF0000",
    "token.keyword = #FF0000 italic",
    "garbage line", "radius = 3", "name = Mine", "editor.selection = bg:idx:24 fg:std:7 wobbly"]
  check "ofLines ignores unknown keys, fills missing slots"
    (parsed.isComplete && parsed.name == "Mine" &&
    parsed.radiusPx == 3 && parsed.get .tokKeyword == { fg := .rgb 255 0 0, italic := true } &&
    parsed.get .selection == { fg := .std 7, bg := .idx 24 } &&
    parsed.get .tokComment == dp.get .tokComment && parsed.get .status == dp.get .status)
  -- light preset colours
  let lt := Theme.ofSpec .light {}
  check "theme: the light preset has its colours"
      ((lt.token .keyword).fg == .rgb 0 0 255 && lt.editor.bg ==
    .rgb 255 255 255 &&
    lt.editor.fg == .rgb 0 0 0 && (lt.token .string).fg == .rgb 0xA3 0x15 0x15 &&
    (lt.token .comment).fg == .rgb 0 0x80 0 && lt.status.bg == .rgb 0 0x7A 0xCC &&
    lt.selection.bg == .rgb 0xAD 0xD6 0xFF && lt.sidebarBg == .rgb 0xF3 0xF3 0xF3)
  -- quantised for small terminals
  let l16 := Theme.ofSpec .light Ansi.Caps.c16
  let l256 := Theme.ofSpec .light Ansi.Caps.c256
  check "theme: ofSpec quantises colours for 16-colour terminals"
      ((l16.token .keyword).fg == Ansi.quantize .c16 (.rgb 0 0 255) &&
    (match (l16.token .keyword).fg with | .std _ | .bright _ => true | _ => false) &&
    (match (l256.token .keyword).fg with | .idx _ => true | _ => false))
  -- IDEIL_THEME=light: the start state renders `theorem` in #0000FF
  let (start, custom) ← Ideil.Project.ThemeFile.choose (some "light") none
  check "theme: IDEIL_THEME=light starts with the light theme"
      (start == some .light && custom.isNone)
  let (startOff, customOff) ← Ideil.Project.ThemeFile.choose (some "off") (some "/nonexistent-home")
  check "theme: IDEIL_THEME=off keeps the built-in theme" (startOff.isNone && customOff.isNone)
  let sample := #["theorem t : True := trivial -- note", ""]
  let sl := { stOf sample with themeStart? := start }.initTheme {}
  let scr := frame sl
  let c0 := scr.get 0 State.textLeft
  check "light renders keyword #0000FF" (c0.ch == 't' && c0.style.fg == .rgb 0 0 255 &&
    c0.style.bold)
    s!"{repr c0}"
  check "light fills default cells" ((scr.get 0 (scr.cols - 1)).style.bg != .default &&
    (scr.get 0 (State.textLeft + 8)).style.fg == .rgb 0 0 0)
  let sd := (stOf sample).initTheme {}
  let scrD := frame sd
  check "dark leaves default cells" ((scrD.get 0 (State.textLeft + 8)).style == {} &&
    (scrD.get 0 State.textLeft).style.fg == .rgb 0xFF 0x7B 0x72)  -- Dark 2026's keyword
  check "16-colour start is dark16" (((stOf sample).initTheme Ansi.Caps.c16).themeSpec == .dark16 &&
    ({ stOf sample with isGui := true }.initTheme {}).themeSpec == .dark2026 &&
    ((stOf sample).initTheme {}).themeSpec == .dark2026Term &&
    ((stOf sample).initTheme Ansi.Caps.c256).themeSpec == .darkPlus)
  -- the theme file: write, read back
  withRtTempDir fun dir => do
    let f := dir / "theme.conf"
    Ideil.Rt.IO.writeFile f (ThemeSpec.light.set .tokKeyword { fg := .rgb 1 2 3 }).toText
    let (st2, cu2) ← Ideil.Project.ThemeFile.choose (some f.toString) none
    check "theme file path read" (st2 == cu2 && (st2.map (·.get .tokKeyword)) ==
      some { fg := .rgb 1 2 3 } &&
      (st2.map (·.name)) == some "Light+")
  -- live apply: commands set the theme of every tab and repaint everything
  let s0 := stOf sample
  let (s1, c1) := Command.run .themeLight s0
  check "themeLight applies + full repaint" (s1.themeSpec == .light && c1 == #[.redraw] &&
    (s1.theme.token .keyword).fg == .rgb 0 0 255)
  let (s2, c2) := Command.run .resetThemeDark s1
  check "theme: the reset-to-dark command restores the dark theme"
      (s2.themeSpec == .dark2026Term && c2 == #[.redraw] &&
    (themeDiff s2.theme (Theme.ofSpec .dark2026Term {})).isEmpty)
  let (s2p, _) := Command.run .themeDarkPlus s1
  check "theme: the Dark+ command switches to Dark+"
      (s2p.themeSpec == .darkPlus && (themeDiff s2p.theme Theme.dark).isEmpty)
  let (s3, _) := Command.run .colorTheme s0
  check "theme: the Color Theme command opens a pick list" (match s3.overlay with
    | some (.quickPick q) => q.items.size == 9 && q.title.startsWith "Color Theme" &&
        q.items[0]!.label == "Dark 2026" && q.items[2]!.label == "Dark+" &&
        q.items[2]!.detail == "current"  -- `stOf` keeps State's darkPlus
    | _ => false)
  let (s4, _) := Command.run .colorTheme { s0 with themeCustom? := some .light }
  check "color theme pick custom" (match s4.overlay with
    | some (.quickPick q) => q.items.size == 10 && q.items[8]!.label == "Custom (theme.conf)" &&
        q.items[9]!.label == "Edit theme…" | _ => false)
  -- Enter on "Light+" in the pick
  -- from Dark+ (current, 3rd) to Light+ (5th)
  let (s5, c5) := feedKeys s3 [.down, .down, .enter]
  check "theme: picking Light+ applies it"
      (s5.themeSpec == .light && c5.contains .redraw && s5.overlay.isNone)
  let (s6, c6) := Command.run .saveTheme s1
  check "theme: the save command requests a save job" (c6 == #[.io (.saveTheme .light)])
  let (s7, _) := update s6 (.app (.themeSaved true))
  check "theme: a saved answer records the custom theme"
      (s7.themeCustom? == some .light && s7.message.startsWith "Theme saved")
  -- the command reads the file again; its answer without a file says so
  check "theme: the custom command without a file says so"
      ((Command.run .themeCustom s0).2 == #[.io .readThemeFile] &&
    (update s0 (.app (.themeRead none "/x/theme.conf"))).1.message.startsWith "No theme.conf")
  check "theme commands in palette"
    ([Command.colorTheme, .saveTheme, .resetThemeDark, .themeLight].all
    fun c => Command.all.contains c && !c.guiOnly)
  r.get
where
  feedKeys (s : State) (ks : List Key) : State × Array Cmd :=
    ks.foldl (fun (s, cs) k => let (s', c) := updateKey s k; (s', cs ++ c)) (s, #[])

end ThemeTests
/-! ### The theme editor tab and the colour picker. -/
namespace ThemeEdT

private def ev (s : State) (e : Event) : State × Array Cmd := update s e
private def keys (s : State) (ks : List Key) : State × Array Cmd :=
  ks.foldl (fun (s, cs) k => let (s', c) := updateKey s k; (s', cs ++ c)) (s, #[])
private def typeStr (s : State) (t : String) : State × Array Cmd := keys s (t.toList.map Key.char)
private def frame (s : State) : Screen := render s.prepareFrame s.cols s.rows

/-- The cell where `word` starts in row `r` (from column `from`). -/
def cellOf? (scr : Screen) (r : Nat) (word : String) (from_ : Nat := 0) : Option Cell := Id.run do
  let row := (scr.cells.getD r #[]).map (·.ch)
  let w := word.toList
  for c in [from_:row.size] do
    if (row.extract c (c + w.length)).toList == w then return some (scr.get r c)
  return none

private def opened : State :=
  let s :=
    ({ docs := #[{ buf := Buffer.ofLines #["theorem t : True := trivial", ""] }], cols := 120,
       rows := 40 } : State).initTheme {}
  -- the recipe as its job answers it a moment after the designer opens
  let s := (Command.run .openThemeEditor s).1
  -- the recipe, as its job answers a moment after the designer opens
  (update s (.app (.themeRecipe (ThemePreview.specHash s.themeSpec) s.themeSpec.designRecipe
    #[]))).1

/-- The theme designer and colour picker checks. -/
def run (r : IO.Ref Result) : IO Unit := do
  let s := opened
  check r "theme editor: the command opens a read-only editor tab"
      (s.cur.kind == .themeEditor && s.cur.readOnly &&
    s.docs.size == 2 &&
    s.cur.tabName == "Color Theme" && s.cur.buf.lineCount == ThemeSlot.all.size)
  check r "every slot is on its page" (ThemeSlot.all.size == 190 &&
    ThemeSlot.all.all (fun k => (ThemeEditor.rows k.tab).contains (.slot k)) &&
    s.cur.buf.lines == ThemeSlot.all.map (·.key))
  -- the Editor page shows its slots; v shows the preview (120 columns with the side bar: narrow)
  let (sv, _) := keys s [.char '2', .char 'v']
  let (sv, _) := ev sv (.focus true)
  let scr := frame sv
  let page2 := frame (keys s [.char '2']).1
  check r "page shows the toolbar, and v the preview's scene"
    ((cellOf? scr 1 "[Save]").isSome &&
      ((List.range page2.rows).any fun i => (cellOf? page2 i "editor.text").isSome) &&
      ((List.range scr.rows).any fun i => (cellOf? scr i "theorem").isSome))
  -- open twice: switches to the same tab
  let (s2, _) := Command.run .openThemeEditor { s with active := 0 }
  check r "theme editor: opening again switches to the open tab"
      (s2.docs.size == 2 && s2.active == 1)
  -- the Syntax page, token.keyword, Enter (card), Enter (picker), ff0000, Enter
  let (s, _) := keys s [.char '3']
  check r "page 3 selects token.keyword" (s.selectedSlot == .tokKeyword)
  let (s, _) := keys s [.enter]
  check r "Enter opens the card" (s.cur.themeEd.cardOpen && s.cur.themeEd.picker.isNone)
  let (s, _) := keys s [.enter]
  check r "Enter on the card opens the fg picker"
    (s.cur.themeEd.picker.any fun p => p.slot == .tokKeyword && p.field == .fg)
  let (s, c) := typeStr s "ff0000"
  check r "6 hex digits apply live" ((s.themeSpec.get .tokKeyword).fg == .rgb 255 0 0 &&
    c.contains .redraw &&
    s.cur.themeEd.picker.isSome && (s.theme.token .keyword).fg == .rgb 255 0 0)
  let (s, _) := keys s [.enter]
  check r "Enter closes the picker"
    (s.cur.themeEd.picker.isNone && (s.themeSpec.get .tokKeyword).fg == .rgb 255 0 0 &&
    (s.themeSpec.get .tokKeyword).bold == (ThemeSpec.dark2026Term.get .tokKeyword).bold)
  check r "the keyword's followers follow it (the recipe's rules)"
    ((s.themeSpec.get .tokHashCommand).fg == .rgb 255 0 0)
  let (sv, _) := keys s [.char 'v']
  let (sv, _) := ev sv (.focus true)
  let scr := frame sv
  check r "the preview's theorem is red" ((List.range scr.rows).any fun i =>
    (cellOf? scr i "theorem").any fun c => c.style.fg == .rgb 255 0 0)
  -- Esc restores
  let (s3, _) := keys s [.enter]
  let (s3, _) := typeStr s3 "00ff00"
  let mid := (s3.themeSpec.get .tokKeyword).fg
  let (s3, _) := keys s3 [.esc]
  check r "theme editor: Esc in the picker restores the colour"
      (mid == .rgb 0 255 0 && (s3.themeSpec.get .tokKeyword).fg ==
    .rgb 255 0 0 &&
    s3.cur.themeEd.picker.isNone && s3.cur.kind == .themeEditor)
  -- picker keys: Tab to R, Right +1, Shift-Right +16
  let (s4, _) := keys s [.enter]
  let (s4, _) := keys s4 [.tab, .tab]  -- grid → r → g
  let (s4, _) := ev s4 (.key .right {})
  let (s4, _) := ev s4 (.key .right { shift := true })
  check r "G +1 then +16" ((s4.themeSpec.get .tokKeyword).fg == .rgb 255 17 0)
  -- d, i, u; b switches to the background
  let (s5, _) := keys s [.char 'd']
  check r "theme editor: d sets the default colour" ((s5.themeSpec.get .tokKeyword).fg == .default)
  let (s5, _) := keys s [.char 'i', .char 'u']
  check r "i / u toggle" ((s5.themeSpec.get .tokKeyword).italic &&
    (s5.themeSpec.get .tokKeyword).underline)
  let (s5, _) := keys s [.char 'b']
  check r "b selects the background" (s5.cur.themeEd.sel == .slot .tokKeyword .bg)
  let (s5, _) := keys s5 [.enter]
  check r "Enter on the background's card opens the bg picker"
    (s5.cur.themeEd.picker.any (·.field == .bg))
  -- z undoes, Z redoes
  let (sz, _) := keys s [.char 'z']
  let (sZ, _) := keys sz [.char 'Z']
  check r "z undoes the colour, Z redoes it"
    ((sz.themeSpec.get .tokKeyword).fg == (ThemeSpec.dark2026Term.get .tokKeyword).fg &&
      (sZ.themeSpec.get .tokKeyword).fg == .rgb 255 0 0)
  -- Save, Reset
  let (_, c) := keys s [.ctrl 's']
  let r? := s.cur.themeEd.recipe?
  check r "Ctrl-S saves, with the recipe"
    (r?.isSome && c == #[.io (.saveThemeHome s.themeSpec r?)])
  let (_, c) := Command.run .saveTheme s
  check r "saveTheme on the tab saves, with the recipe"
    (c == #[.io (.saveThemeHome s.themeSpec r?)])
  let (s6, c) := Command.run .resetTheme s
  check r "theme editor: Reset restores the Dark+ preset"
      (s6.themeSpec == s.darkPreset && c.contains .redraw)
  -- Esc closes the card, then the tab
  let (s7, _) := keys s [.esc]
  check r "Esc closes the card" (s7.docs.size == 2 && !s7.cur.themeEd.cardOpen)
  let (s7, _) := keys s7 [.esc]
  check r "Esc closes the tab" (s7.docs.size == 1 && s7.cur.kind == .text &&
    (s7.theme.token .keyword).fg == .rgb 255 0 0)
  -- mouse: a press on hue cell 8 (120°) of the open picker
  let (s8, _) := keys s [.enter]
  match ThemeEditor.pickerRect s8 (layout s8) with
  | some rc =>
    let (s9, _) :=
      ev s8 (.mouse { kind := .press, button := .left, col := rc.x + 1 + 8, row := rc.y + 1 })
    let hue := (s9.cur.themeEd.picker.map fun p => (ColorPicker.hslNat p.hsl).1).getD 999
    check r s!"press on hue cell sets h ({hue})"
      (hue == 120 && (s9.themeSpec.get .tokKeyword).fg == .rgb 0 255 0 &&
      s9.cur.themeEd.dragging)
    -- drag on the grid's bottom row (black) after a press there
    let (s10, _) :=
      ev s9 (.mouse { kind := .press, button := .left, col := rc.x + 1, row := rc.y + 3 })
    let (s10, _) :=
      ev s10 (.mouse { kind := .drag, button := .left, col := rc.x + 1, row := rc.y + 40 })
    check r "drag past the grid pins black" ((s10.themeSpec.get .tokKeyword).fg == .rgb 0 0 0)
    let (s11, _) :=
      ev s10 (.mouse { kind := .release, button := .left, col := rc.x + 1, row := rc.y + 40 })
    check r "release ends the drag" (!s11.cur.themeEd.dragging)
    check r "pointing hand over the grid" (ThemeEditor.clickable s10 (rc.x + 3) (rc.y + 5))
  | none => check r "picker rect" false
  -- picker arithmetic
  check r "colour picker: #FF0000 is hsl(0,100,50)"
      (ColorPicker.hslNat (ColorPicker.rgbToHsl (255, 0, 0)) ==
    (0, 100, 50) &&
    ColorPicker.hslToRgb (0, 100, 50) == (255, 0, 0))
  check r "colour picker: grey values convert both ways"
      (ColorPicker.hslNat (ColorPicker.rgbToHsl (128, 128, 128)) == (0, 0, 50) &&
    ColorPicker.hslToRgb (0, 0, 0) == (0, 0, 0) && ColorPicker.hslToRgb (200, 0, 100) ==
      (255, 255, 255) &&
    ColorPicker.hslToRgb (0, 0, 50) == (128, 128, 128))
  let near (a b : Nat) : Bool := a ≤ b + 1 && b ≤ a + 1
  let rt := Ideil.Term.Ansi.ansi16.all fun c =>
    let (r1, g1, b1) := ColorPicker.hslToRgb (ColorPicker.rgbToHsl c)
    let (r0, g0, b0) := c
    near r0 r1 && near g0 g1 && near b0 b1
  check r "colour picker: the 16-colour palette round trips" rt
  check r "colour picker: hex text prints and parses"
      (ColorPicker.hexOf (86, 156, 214) == "#569CD6" && ColorPicker.parseHex
    "#569cd6" == some (86, 156, 214) &&
    ColorPicker.parseHex "569CD" == none && ColorPicker.parseHex "zz9CD6" == none)
  -- the sample is the fixture
  let fx ← (try some <$> Ideil.Rt.IO.readFile "tests/fixtures/theme_sample.lean" catch _ =>
    pure none)
  check r "theme editor: the sample text is the fixture file text"
    (fx.all (· == ThemeEditor.sampleText))
  check r "theme editor: its commands are in the palette"
    ([Command.openThemeEditor, .resetTheme].all Command.all.contains)

end ThemeEdT
/-! ### The terminal panel (reducer and drawing; the shell side runs in the pty scenarios). -/
namespace TermT

private def rtrim (t : String) : String := String.ofList
  (t.toList.reverse.dropWhile (· == ' ')).reverse
private def row (scr : Screen) (r : Nat) : String := rtrim (scr.rowText r)
private def ev (s : State) (e : Event) : State × Array Cmd := update s e
private def evs (s : State) (es : List Event) : State × Array Cmd :=
  es.foldl (fun (s, cs) e => let (s', c) := update s e; (s', cs ++ c)) (s, #[])
private def out (t : String) : Event := .app (.ptyOutput 1 ⟨t.toUTF8⟩)
private def input (t : String) : Cmd := .io (.ptyInput 1 ⟨t.toUTF8⟩)
private def inputs (cs : Array Cmd) : Array Cmd := cs.filter
  fun | .io (.ptyInput ..) => true | _ => false
private def resizes (cs : Array Cmd) : Array Cmd := cs.filter
  fun | .io (.ptyResize ..) => true | _ => false
private def spawns (cs : Array Cmd) : Array Cmd := cs.filter
  fun | .io (.spawnShell ..) => true | _ => false
private def toggle : Event := .key (.char '`') { alt := true }

/-- The terminal panel checks. -/
def run (r : IO.Ref Result) : IO Unit := do
  let s0 : State := State.ofDoc { buf := Buffer.ofString "def a := 1" } 80 24
  -- Alt-`: the Terminal tab, focused, a shell of the body size (80x24: panel rows 14..21)
  let (s, c) := ev s0 toggle
  check r "toggle shows the terminal tab, focused"
    (s.panel.tab == .terminal && s.build.visible &&
    s.focus == .panel && s.termVisible && s.termCaptures)
  check r "terminal: toggling the panel spawns a shell of 80x7" (match spawns c with
    | #[.io (.spawnShell 1 _ 80 7)] => true | _ => false)
  check r "Ctrl-` (GUI) toggles too"
    (KeyMap.lookup .editor (.key (.char '`') { ctrl := true }) == some .toggleTerminal)
  let (s, c) := ev s (.app (.ptySpawned 1 true ""))
  check r "terminal: a spawned shell is alive" (s.term.alive && !s.term.spawnRequested && c.isEmpty)
  -- output renders in the panel body, the cursor after the prompt
  let (s, _) := ev s (out "hi\r\n$ ")
  let scr := render s 80 24
  check r s!"output on panel rows 15/16: {row scr 14}|{row scr 15}|{row scr 16}"
    (row scr 15 == "hi" && row scr 16 == "$" && (row scr 14).contains "[Terminal]")
  check r s!"cursor in the body {scr.cursor}" (scr.cursor == some (16, 2))
  -- keys become bytes
  check r "x -> ptyInput x" ((ev s (.key (.char 'x') {})).2 == #[input "x"])
  check r "x does not edit the buffer" ((ev s (.key (.char 'x') {})).1.buf.lines ==
    #["def a := 1"])
  check r "Shift-Tab -> CSI Z" (inputs (ev s (.key .tab { shift := true })).2 ==
    #[input "\x1b[Z"])
  let (sE, cE) := ev s (.key .esc {})
  check r "Esc -> 0x1b, the panel stays" (inputs cE == #[input "\x1b"] && sE.termCaptures)
  check r "terminal: Enter sends a carriage return"
      (inputs (ev s (.key .enter {})).2 == #[input "\r"])
  check r "Up -> CSI A" (inputs (ev s (.key .up {})).2 == #[input "\x1b[A"])
  check r "F6 leaves to the editor" ((ev s (.key (.fn 6) {})).1.focus == .editor)
  check r "terminal: Ctrl-Q quits the application" ((ev s (.key (.ctrl 'q') {})).2.contains .quit)
  check r "terminal: Ctrl-C sends byte 0x03" (inputs (ev s (.key (.ctrl 'c') { ctrl := true })).2 ==
    #[input "\x03"])
  check r "Ctrl-C (TUI byte) -> 0x03" (inputs (ev s (.key (.ctrl 'c') {})).2 == #[input "\x03"])
  let (_, cC) := ev s (.key (.ctrl 'c') { ctrl := true, cmd := true })
  check r "Cmd-C is the IDE's copy" (inputs cC).isEmpty
  check r "Cmd-V asks for the clipboard"
    ((ev s (.key (.ctrl 'v') { ctrl := true, cmd := true })).2.contains .requestPaste)
  check r "a paste goes to the shell" (inputs (ev s (.key (.paste "ls -l") {})).2 ==
    #[input "ls -l"])
  check r "a paste of a line and a blank line goes to the shell without the line end"
    (inputs (ev s (.key (.paste "ls\n") {})).2 == #[input "ls"])
  -- header drag: the panel grows, the pty follows
  let (sD, cD) := evs s [.mouse { kind := .press, button := .left, col := 70, row := 14 },
    .mouse { kind := .drag, button := .left, col := 70, row := 10 },
    .mouse { kind := .release, button := .left, col := 70, row := 10 }]
  let bD := Terminal.bodyRect (layout sD)
  check r s!"header drag -> ptyResize {bD.h} {repr cD}"
    (bD.h > 7 && resizes cD == #[.io (.ptyResize 1 80 bD.h)] &&
    sD.term.vt.rows == bD.h)
  -- window resize
  let (sR, cR) := ev s (.resize 100 30)
  let bR := Terminal.bodyRect (layout sR)
  check r s!"resize -> ptyResize {repr cR}" (resizes cR == #[.io (.ptyResize 1 100 bR.h)] &&
    bR.w == 100)
  check r "no resize when unchanged" (resizes (ev s (.key (.char 'y') {})).2).isEmpty
  -- hidden: Alt-` while captured hides; no jobs, not even on resize
  let (sH, cH) := ev s toggle
  check r "toggle again hides, focus back to the editor"
    (!sH.build.visible && sH.focus == .editor && cH.isEmpty)
  check r "hidden: resize emits no jobs"
    ((ev sH (.resize 100 30)).2.all fun | .io _ => false | _ => true)
  let (sH2, cH2) := ev sH toggle
  check r "shown again: no second shell" (sH2.termCaptures && (spawns cH2).isEmpty)
  -- the shell ends: exit line, Enter starts a new one
  let (sX, _) := ev s (.app (.ptyExited 1 0))
  let scrX := render sX 80 24
  check r s!"exit line {row scrX 16}|{row scrX 17}"
    ((List.range 7).any fun i => row scrX (15 + i) == Terminal.exitLine 0)
  check r "exited: keys do nothing" ((ev sX (.key (.char 'x') {})).2.isEmpty)
  check r "terminal: Enter after exit respawns the shell"
      (match spawns (ev sX (.key .enter {})).2 with
    | #[.io (.spawnShell 1 _ 80 7)] => true | _ => false)
  -- wheel: scrollback by 3 rows, the [-N] marker; typing returns to the bottom
  let lines := String.join ((List.range 40).map fun i => s!"{i + 1}\r\n")
  let (sW, _) := ev s (out lines)
  let (sW1, _) := ev sW (.mouse { kind := .wheelUp, col := 10, row := 17 })
  let scrW := render sW1 80 24
  check r s!"wheel scrolls back 3 {sW1.term.scroll} {row scrW 14}"
    (sW1.term.scroll == 3 && (row scrW 14).endsWith "[-3]")
  check r "terminal: a scrolled back view draws no cursor" (scrW.cursor.isNone)
  check r "terminal: wheel down returns to the live view"
    ((ev sW1 (.mouse { kind := .wheelDown, col := 10, row := 17 })).1.term.scroll == 0)
  check r "a key returns to the bottom" ((ev sW1 (.key (.char 'x') {})).1.term.scroll == 0)
  check r "wheel outside the body leaves the terminal"
    ((ev sW (.mouse { kind := .wheelUp, col := 10, row := 3 })).1.term.scroll == 0)
  -- alternate screen: the wheel sends Up x3
  let (sA, _) := ev s (out "\x1b[?1049h")
  check r "alt screen wheel -> 3x Up"
    (inputs (ev sA (.mouse { kind := .wheelUp, col := 10, row := 17 })).2 ==
    #[input "\x1b[A\x1b[A\x1b[A"])
  -- DSR 6: the reply goes back to the shell
  let (_, cQ) := ev s (out "\x1b[6n")
  check r s!"DSR -> ptyInput reply {repr cQ}" (inputs cQ == #[input "\x1b[2;3R"])
  -- DECTCEM off hides the cursor
  check r "DECTCEM off: no cursor" ((render (ev s (out "\x1b[?25l")).1 80 24).cursor.isNone)
  -- a click on the body focuses the terminal
  let sF := (ev s (.key (.fn 6) {})).1
  check r "click on the body focuses it"
    ((ev sF (.mouse { kind := .press, button := .left, col := 5, row := 17 })).1.focus == .panel)
  -- toggling from the editor focuses (does not hide)
  check r "toggle from the editor focuses" ((ev sF toggle).1.termCaptures)
  -- kill
  check r "terminal: the kill command requests killing the shell"
      ((Command.run .killTerminal s).2 == #[.io (.ptyKill 1)])
  check r "context menu has Kill Shell"
    (((ev s (.mouse { kind := .press, button := .right, col := 5, row := 17 })).1.overlay.map
    fun | .contextMenu m => m.items.any (·.title == "Kill Shell") | _ => false) == some true)
  -- spawn failure
  let (sF2, _) := ev { s with term := { s.term with alive := false, spawnRequested := true } }
    (.app (.ptySpawned 1 false "nope: not found"))
  check r "spawn failure message, no respawn loop"
    (sF2.message.startsWith "Cannot start the shell" &&
    (spawns (ev sF2 (.tick 5)).2).isEmpty)
  -- a small window: message, no spawn
  let (sS, cS) := ev (State.ofDoc { buf := Buffer.ofString "x" } 80 10) toggle
  check r "< 12 rows: message" (sS.message.startsWith "The panel needs at least 12 rows" &&
    (spawns cS).isEmpty)
  -- Left/Right inside the terminal go to the shell, not to the panel tabs
  check r "Left -> CSI D, tab kept" (let (s', c') := ev s (.key .left {}); s'.panel.tab ==
    .terminal && inputs c' == #[input "\x1b[D"])

end TermT

/-! ### Coloured goal spans, span cursor, goal hover -/

namespace GoalHoverTests
open Infoview InfoviewTests

private def natSpan : UISpan := { start := 0, stop := 3, kind := "const", name? := some "Nat" }

/-- `n m : Nat`, `h : n = m`, `⊢ n = m` with spans of goal text. -/
def spanGoals : UIGoals := { goals := #[
  { type := "n = m", typeSpans := #[#[{ start := 0, stop := 1, kind := "local" },
      { start := 2, stop := 3, kind := "other" }, { start := 4, stop := 5, kind := "local" }]],
    hyps := #[
      { names := #["n", "m"], type := "Nat", typeSpans := #[#[natSpan]] },
      { names := #["h"], type := "n = m",
        typeSpans := #[#[{ start := 0, stop := 1, kind := "local" },
          { start := 2, stop := 3, kind := "other" }, { start := 4, stop := 5,
                                                        kind := "local" }]] }] }] }

/-- Cells of row `i` as (char, style) without continuation cells. -/
def rowCells (rows : Array (Array Cell)) (i : Nat) : Array Cell :=
  (rows.getD i #[]).filter (!·.cont)

/-- Column of the first occurrence of `w` in row `i`. -/
def colOf (rows : Array (Array Cell)) (i : Nat) (w : String) : Option Nat :=
  let cs := (rowCells rows i).map (·.ch)
  let n := w.length
  (List.range cs.size).find? fun c => (cs.extract c (c + n)).toList == w.toList

private def chk (r : IO.Ref Result) (name : String) (ok : Bool) (detail : String := "") : IO
  Unit := do
  check r name ok
  if !ok && !detail.isEmpty then IO.eprintln s!"  {detail}"

/-- The checks of coloured goal spans, the span cursor and goal hover. -/
def run (r : IO.Ref Result) : IO Unit := do
  let th := Theme.dark
  let fnFg := (th.token .function).fg
  let varFg := (th.token .variable).fg
  let st : InfoviewState := ({} : InfoviewState).apply spanGoals ⟨1, 3⟩ #[]
  let rows := st.render th 40
  -- rows: 0 title, 1 Tactic state, 2 goal 1, 3 `n m : Nat`, 4 `h : n = m`, 5 `⊢ n = m`
  chk r "rows unchanged by spans" (rowStrings rows == rowStrings (({} : InfoviewState).apply
    { goals := spanGoals.goals.map fun g =>
        { g with typeSpans := #[], hyps := g.hyps.map ({ · with typeSpans := #[] }) } }
    ⟨1, 3⟩ #[] |>.render th 40)) s!"{rowStrings rows}"
  match colOf rows 3 "Nat" with
  | some c =>
    chk r "const span in the function colour" ((rowCells rows 3)[c]!.style.fg == fnFg &&
      (rowCells rows 3)[c + 2]!.style.fg == fnFg)
    chk r "hypothesis names keep the default colour"
      ((rowCells rows 3)[5]!.style.fg == Color.default)
  | none => chk r "Nat on row 3" false s!"{rowStrings rows}"
  match colOf rows 5 "= m" with
  | some c =>
    chk r "other span keeps the target style" ((rowCells rows 5)[c]!.style == targetStyle)
    chk r "local span in the variable colour, bold kept"
      ((rowCells rows 5)[c + 2]!.style.fg == varFg &&
      (rowCells rows 5)[c + 2]!.style.bold)
  | none => chk r "target on row 5" false s!"{rowStrings rows}"
  -- a wrapped target keeps each span on its own characters (continuation rows under `⊢ `)
  let long := "aaaa bbbb cccc dddd eeee ffff gggg Nat.succ hhhh"
  let k := (long.splitOn "Nat.succ")[0]!.length
  let wsp : UISpan := { start := k, stop := k + 8, kind := "const", name? := some "Nat.succ" }
  let wg : UIGoals := { goals := #[{ type := long, typeSpans := #[#[wsp]] }] }
  let wst : InfoviewState := ({} : InfoviewState).apply wg ⟨0, 0⟩ #[]
  let wrows := wst.render th 24
  let plain := (({} : InfoviewState).apply { goals := #[{ type := long }] } ⟨0, 0⟩ #[]).render th 24
  chk r "wrapped target: same rows as without spans" (rowStrings wrows == rowStrings plain)
    s!"{rowStrings wrows}"
  let hit := (List.range wrows.size).findSome? fun i => (colOf wrows i "Nat.succ").map (i, ·)
  match hit with
  | some (i, c) =>
    chk r "wrapped target: the span's cells are coloured, its neighbours not"
      (i > 2 && (List.range 8).all (fun j => (rowCells wrows i)[c + j]!.style.fg == fnFg) &&
        (rowCells wrows i)[c - 2]!.style.fg != fnFg)
    chk r "wrapped target: rowSpans on the continuation row"
      (((wst.rowSpans 24).getD i #[]).any fun (a, b, ref) => a == c && b == c + 8 && ref.part ==
        .target &&
        ref.col == k && ref.kind == "const")
  | none => chk r "wrapped target has Nat.succ on one row" false s!"{rowStrings wrows}"
  -- span cursor: Right on the hypothesis row selects `Nat`, Left clears; Left on a header folds
  let sf := { st with focused := true, sel := 3 }
  let sR := sf.update .right 40 20
  chk r "Right on a hypothesis row puts the span cursor on Nat" (sR.spanSel == some 0 &&
    !sR.isCollapsed (.goal 0) && ((sR.selectedSpan? 40).map (·.2.2.part)) == some (.hyp 0))
  let rR := sR.render th 40
  let c := (colOf rR 3 "Nat").getD 0
  let hlOk := (rowCells rR 3)[c]!.style.underline && !(rowCells rR 3)[c]!.style.reverse &&
    ((rowCells rR 3)[1]!.style.reverse || (rowCells rR 3)[1]!.style.bg == th.selection.bg)
  chk r "the selected span is highlighted (underlined, not reversed)" (c > 0 && hlOk)
  chk r "Right again stays on the last span" ((sR.update .right 40 20).spanSel == some 0)
  chk r "Left clears the span cursor" ((sR.update .left 40 20).spanSel == none)
  let s4 := ({ sf with sel := 4 } : InfoviewState).update .right 40 20 |>.update .right 40 20
  chk r "two spans on `h : n = m` (other is not hoverable)" (s4.spanSel == some 1 &&
    ((s4.selectedSpan? 40).map (·.2.2.col)) == some 4)
  chk r "Down clears the span cursor" ((sR.update .down 40 20).spanSel == none)
  let sH := ({ sf with sel := 2 } : InfoviewState).update .left 40 20
  chk r "Left on a goal header still folds it" (sH.isCollapsed (.goal 0) && sH.spanSel == none)
  -- Goals accomplished ✓
  let acc := (({} : InfoviewState).apply { accomplished := true } ⟨0, 0⟩ #[]).render th 40
  chk r "infoview: the goals accomplished row is shown with the success colour"
      ((rowStrings acc)[2]? == some "   Goals accomplished ✓" &&
    (rowCells acc 2)[3]!.style == th.success) s!"{rowStrings acc}"
  chk r "no goals without accomplished"
    ((rowStrings ((({} : InfoviewState).apply {} ⟨0, 0⟩ #[]).render th 40))[2]? ==
    some "   No goals")
  -- State level: F4 in the focused pane asks for the goal hover, the answer shows a box hanging
  -- from the row; Enter on the const span asks with `jump`, the answer opens the definition
  let s0 : State := State.ofDoc
    { buf := Buffer.ofLines #["theorem t (n m : Nat) (h : n = m) : n = m := by", "  exact h", ""] }
    100 30
  let sA := (s0.applyEngineUpdate { goals := some (spanGoals, ⟨1, 2⟩) }).setShowGoals true
  let sF := { sA.setInfo { sA.infoState with sel := 3 } with focus := .infoview }
  let (sK, _) := update sF (.key .right {})
  chk r "Right in the focused pane moves the span cursor" (sK.cur.info.spanSel == some 0)
  let (sQ, _) := update sK (.key (.fn 4) {})
  match sQ.navReq? with
  | some { kind := .goalHover 0 (.hyp 0) 0 0 false, pos, .. } =>
    chk r "F4 asks for the goal hover at the goals' position"
      (pos == ⟨1, 2⟩ && sQ.goalHoverAnchor? == some (3, 11))
      s!"{repr sQ.goalHoverAnchor?}"
  | other => chk r "F4 sends NavKind.goalHover" false s!"{repr other}"
  let loc : UILocation :=
    { path := "/toolchain/src/lean/Init/Prelude.lean", selection := (⟨1356, 10⟩, ⟨1356, 13⟩),
                            module? := some "Init.Prelude", readOnly := true }
  let hv : UIGoalTermHover :=
    { kind := "const", name? := some "Nat", typeText := "Type", doc? := some "The naturals.",
                                defOf? := some loc }
  let (sB, _) := sQ.handleAnswer (.goalHover sQ.navReqId (some hv))
  match sB.hover? with
  | some h =>
    chk r "the hover box hangs from the infoview row" (h.infoAt? == some (3, 11) &&
      h.lines[0]? == some "Nat : Type" && h.lines.any
        (·.startsWith "(const) defined in Prelude.lean:1357"))
      s!"{repr h}"
    let l := layout sB
    let rc := hoverRect sB l h
    chk r "the box is below the row, inside the window"
      (!rc.isEmpty && rc.y == l.infoview.y + 4 &&
      rc.x + rc.w ≤ l.infoview.x + l.infoview.w) s!"{repr rc}"
  | none => chk r "answer opens the hover box" false
  let (sE, _) := update sK (.key .enter {})
  match sE.navReq? with
  | some { kind := .goalHover _ _ _ _ true, .. } =>
    let (sJ, cJ) := sE.handleAnswer (.goalHover sE.navReqId (some hv))
    chk r "Enter on a const span jumps to its definition"
      (cJ.any (· matches .openFile _ true _) &&
      sJ.focus == .editor && sJ.nav.back.size > sE.nav.back.size) s!"{repr cJ}"
  | other => chk r "Enter on a const span asks with jump" false s!"{repr other}"
  -- a click on a goal span selects it and asks for its hover
  let rc := (layout sA).infoview
  let mc := rc.x + 1 + 11
  let (sC, _) := update sA (.mouse { kind := .press, button := .left, col := mc, row := rc.y + 3 })
  chk r "a click on a span selects it and asks for its hover" (sC.focus == .infoview &&
    sC.cur.info.sel == 3 && sC.cur.info.spanSel == some 0 &&
    (sC.navReq?.any fun q => q.kind matches .goalHover 0 (.hyp 0) 0 0 false))
  chk r "a span is clickable (GUI pointer)" (RunInfoview.clickable sA mc (rc.y + 3) &&
    !RunInfoview.clickable sA (rc.x + 2) (rc.y + 3))

end GoalHoverTests

/-! ### Find / replace in files. -/
namespace SearchT

private def evs (s : State) (es : List Event) : State × Array Cmd :=
  es.foldl (fun (s, cs) e => let (s', c) := update s e; (s', cs ++ c)) (s, #[])
private def k (c : Char) : Event := .key (.char c) {}
private def enter : Event := .key .enter {}
private def searchJobs (cs : Array Cmd) : Array Cmd := cs.filter
  fun | .io (.searchFiles ..) => true | _ => false
private def replaceJobs (cs : Array Cmd) : Array Cmd := cs.filter
  fun | .io (.replaceInFiles ..) => true | _ => false
private def doc (p : String) (t : String) : EditorDoc :=
  { buf := Buffer.ofString t, doc := { path := p, existed := true } }

/-- The find / replace in files checks. -/
def run (r : IO.Ref Result) : IO Unit := do
  -- smart case (the find bar's rule)
  let lines := #["Foo foo FOO", "  fooBar"]
  check r "inLines lower = any case" ((Search.inLines "/r/a" lines "foo").1.size == 4)
  check r "inLines upper = exact" ((Search.inLines "/r/a" lines "Foo").1.map (·.pos) ==
    #[⟨0, 0⟩])
  check r "hit text is the line, len the query" ((Search.inLines "/r/a" lines "bar").1 ==
    #[{ path := "/r/a", pos := ⟨1, 5⟩, len := 3, text := "  fooBar" }])
  -- cap
  let (hs, cut) := Search.inLines "/r/a" #["x x x x x"] "x" 3
  check r "cap 3 of 5 -> truncated" (hs.size == 3 && cut)
  check r "exactly the cap is not truncated" (!(Search.inLines "/r/a" #["x x x"] "x" 3).2)
  -- merge: the open buffer's hits replace its file's disk hits
  let disk := (Search.inLines "/r/a.lean" #["needle", "needle"] "needle").1 ++
    (Search.inLines "/r/b.lean" #["a needle"] "needle").1
  let (m, mc) := Search.merge disk #[("/r/a.lean", #["no", "x needle"])] "needle"
  check r s!"merge prefers buffers {repr m}" (!mc && m.size == 2 && m[0]!.path == "/r/a.lean" &&
    m[0]!.pos == ⟨1, 2⟩ &&
    m[0]!.text == "x needle" && m[1]!.path == "/r/b.lean")
  check r "search: merging results respects the cap" ((Search.merge disk #[] "needle" 2).2)
  check r "search: the panel label shows the count and a plus when cut"
      (Search.label { hits := #[default, default], truncated := true } ==
    "Search (2+)" &&
    Search.label { hits := #[default] } == "Search (1)" && Search.label { running := some 1 } ==
      "Search")
  check r "search: a result row shows path, position and text"
    ((Search.row "/r" { path := "/r/d/a.lean", pos := ⟨2, 4⟩, len := 3, text := "    foo bar" }) ==
    ("d/a.lean:3:5  foo bar", 14, 17))
  -- keys
  check r "keymap: Alt-Shift-F is find in files"
      (KeyMap.lookup .editor (.key (.char 'F') { alt := true }) ==
    some .findInFiles)
  check r "keymap: Ctrl-Shift-F is find in files in the GUI"
    (KeyMap.lookup .editor (.key (.ctrl 'f') { ctrl := true, shift := true }) == some .findInFiles)
  check r "keymap: Ctrl-Shift-H is replace in files in the GUI"
    (KeyMap.lookup .editor (.key (.ctrl 'h') { ctrl := true, shift := true }) ==
    some .replaceInFiles)
  check r "keymap: Ctrl-F stays find in the file"
      (KeyMap.lookup .editor (.key (.ctrl 'f') {}) == some .find)
  check r "keymap: the chord Ctrl-K Ctrl-F is find in files"
      (KeyMap.lookupChord .editor (.key (.ctrl 'f') {}) ==
    some .findInFiles)
  -- the flow: two open docs in /r (b active), a disk file c
  let s0 : State :=
    { docs := #[doc "/r/a.lean" "x one\nx", doc "/r/b.lean" "two x"], active := 1, cols := 100,
      rows := 30, tree := { root := "/r", cwd := "/r" } }
  let (s, c) := evs s0 [.key (.char 'F') { alt := true }]
  check r "Alt-Shift-F opens the query box" (match s.overlay with
    | some (.quickPick q) => q.title == State.findInFilesPrompt | _ => false)
  let (s, c1) := evs s [k 'x', enter]
  check r s!"Enter emits the search job, Search tab {repr c} {repr c1}"
    (searchJobs c1 == #[.io (.searchFiles 1 "/r" "x")] &&
    s.panel.tab == .search && s.build.visible && s.search.running == some 1 && s.focus == .panel)
  let scr := render s 100 30
  check r "search: the panel says Searching while the job runs"
      ((List.range 30).any fun i => (scr.rowText i).contains
    "Searching…")
  -- a second search: the first answer is stale
  let (s, c2) := evs s [.key (.char 'F') { alt := true }, enter]
  check r "second search id 2" (searchJobs c2 == #[.io (.searchFiles 2 "/r" "x")])
  let diskHits := (Search.inLines "/r/a.lean" #["x on disk"] "x").1 ++
    (Search.inLines "/r/c.lean" #["x c", "c x"] "x").1
  let (sStale, _) := evs s [.app (.searchDone 1 diskHits { count := diskHits.size })]
  check r "search: stale id dropped" (sStale.search.hits.isEmpty && sStale.search.running == some 2)
  let openHits := s.search.buffers.flatMap fun b =>
    (Search.inLines b.tab.path b.lines "x").1.map fun h => { h with tabs := #[b.tab] }
  let hits := openHits ++ diskHits.filter (·.path == ("/r/c.lean" : System.FilePath))
  let (s, _) := evs s [.app (.searchDone 2 hits { count := hits.size })]
  check r s!"merged: a from its buffer (2), b (1), c from disk (2) {repr s.search.hits}"
    (s.search.hits.size == 5 && s.search.running.isNone &&
    (s.search.hits.filter fun h => h.path == ("/r/a.lean" : System.FilePath)).size == 2)
  let scr := render s 100 30
  check r "tab label and a row"
    ((List.range 30).any (fun i => (scr.rowText i).contains "[Search (5)]") &&
    (List.range 30).any fun i => (scr.rowText i).contains "a.lean:1:1  x one")
  -- Down, Enter: jump to a.lean:2 (its tab), with a nav push
  let (sJ, _) := evs s [.key .down {}, enter]
  check r s!"Enter jumps to a.lean:2:1 {sJ.active} {repr sJ.buf.cur}"
    (sJ.active == 0 && sJ.buf.cur == ⟨1, 0⟩ && sJ.focus == .editor &&
    sJ.nav.back.size == 1)
  -- a row of a file that is not open: the shell opens it
  let (_, cO) := evs s [.key .down {}, .key .down {}, .key .down {}, enter]
  check r s!"Enter on c.lean opens it {repr cO}"
    (cO.contains (.openFile "/r/c.lean" false (some ⟨0, 0⟩)))
  -- replace: prompt, confirm text, then edits (open docs) + a job (c.lean)
  -- the query step first (pre-filled)
  let (s, _) := evs s [.key (.ctrl 'h') { ctrl := true, shift := true }, enter, k 'y', enter]
  check r s!"replace in files: the confirm dialog opens ({s.message})"
      (match s.overlay with  -- a dialog
    | some (.prompt d) =>
      d.body == #["Replace \"x\" → \"y\": 5 matches in 3 files?"] &&
        d.buttons.map (·.1) == #["Replace 5", "Cancel"]
    | _ => false)
  let undo0 := s.docs.map (·.undo.past.length)
  let (s, cR) := evs s [enter]
  check r s!"buffers replaced {repr (s.docs.map (·.buf.lines))}"
    (s.docs[0]!.buf.lines == #["y one", "y"] && s.docs[1]!.buf.lines == #["two y"] && s.active == 1)
  check r "one undo step per doc" (s.docs.map (·.undo.past.length) == undo0.map (· + 1))
  check r s!"the disk job gets c.lean only {repr cR}" (match replaceJobs cR with
    | #[.io (.replaceInFiles 3 _ es "y" _)] => es.size == 2 && es.all (·.path == "/r/c.lean")
    | _ => false)
  let (sD, cD) := evs s [.app (.replacedOnDisk 9 1 2 #[])]
  check r "stale replace answer dropped" (cD.isEmpty && sD.search.pendingReplace.isSome)
  let (s, cD) := evs s [.app (.replacedOnDisk 3 1 2 #[])]
  check r s!"message and a new search {s.message}"
    (s.message == "Replaced 5 matches in 3 files" && (searchJobs cD).size == 1)
  -- Ctrl-Z reverts the active doc only; then the other one
  let (s, _) := evs s [.key (.ctrl 'z') {}]
  check r "Ctrl-Z reverts b only" (s.docs[1]!.buf.lines == #["two x"] && s.docs[0]!.buf.lines ==
    #["y one", "y"])
  let (s, _) := evs s [.key (.char '1') { alt := true }, .key (.ctrl 'z') {}]
  check r s!"Ctrl-Z in a reverts a {repr s.docs[0]!.buf.lines}"
    (s.docs[0]!.buf.lines == #["x one", "x"])
  -- the context menu of a Search row: Jump, Hide Panel
  check r "context menu: the panel menu offers Jump and Hide Panel"
      ((ContextMenu.forPanel (some 0)).map (·.title) == #["Jump", "Hide Panel"])
  -- disk: CRLF and the final newline survive; skip rules
  let tmp := (← IO.getEnv "TMPDIR").getD "/tmp"
  let tag ← LeanTests.Support.uniqueTag
  let root : System.FilePath := (tmp : System.FilePath) / s!"ideil-unit-{tag}"
  try
    Ideil.Rt.IO.mkdirAll (root / ".lake")
    Ideil.Rt.IO.mkdirAll (root / "src")
    Ideil.Rt.IO.writeFile (root / "crlf.lean") "a needle\r\nneedle b\r\n"
    Ideil.Rt.IO.writeFile (root / "src" / "nonl.lean") "needle"
    Ideil.Rt.IO.writeFile (root / ".lake" / "x.lean") "needle"
    Ideil.Rt.IO.writeFile (root / "x.olean") "needle"
    Ideil.Rt.IO.writeBytes (root / "bin.dat") (ByteArray.mk #[110, 101, 101, 100, 108, 101, 0, 1])
    Ideil.Rt.IO.writeBytes (root / "bad.txt") (ByteArray.mk #[110, 101, 101, 100, 108, 101, 0xff])
    Ideil.Rt.IO.writeFile (root / "big.txt") ("needle " ++ String.ofList (List.replicate 200 'z'))
    let (hits, cut) ← Ideil.Project.Search.searchFiles root "needle" (maxBytes := 100)
    check r s!"skip .lake / hidden / binary / invalid / big {repr hits}"
      (!cut && hits.size == 3 &&
      hits.all fun h => h.path == root / "crlf.lean" || h.path == root / "src/nonl.lean")
    let (h2, cut2) ← Ideil.Project.Search.searchFiles root "needle" (cap := 2)
    check r "search: searching files stops at the result cap" (h2.size == 2 && cut2)
    let (_, stopped) ← Ideil.Project.Search.searchFiles root "needle" (live := pure false)
    check r "a dead search stops" (!stopped)
    let (nf, nh) ← Ideil.Project.Search.replaceOnDisk root hits "pin"
    check r s!"replaceOnDisk counts {nf} {nh}" (nf == 2 && nh == 3)
    let crlf ← Ideil.Rt.IO.readFile (root / "crlf.lean")
    let nonl ← Ideil.Rt.IO.readFile (root / "src" / "nonl.lean")
    check r s!"CRLF and final newline kept {repr crlf} {repr nonl}"
      (crlf == "a pin\r\npin b\r\n" && nonl == "pin")
    -- a hit whose line changed since the search is skipped
    let (nf2, _) ← Ideil.Project.Search.replaceOnDisk root hits "pin"
    check r "search: files with changed lines are skipped" (nf2 == 0)
  finally
    try Ideil.Rt.IO.removeAll root catch _ => pure ()

end SearchT

/-! ### Git marks (parsers, gutter, tree suffix, status bar, the reducer's jobs). -/
namespace GitT

private def statusJobs (cs : Array Cmd) : Array Cmd := cs.filter
  fun | .io (.gitStatus ..) => true | _ => false
private def diffJobs (cs : Array Cmd) : Array Cmd := cs.filter
  fun | .io (.gitDiff ..) => true | _ => false

/-- The git mark checks. -/
def run (r : IO.Ref Result) : IO Unit := do
  -- parseStatus: branch header, modified, renamed (`-z` double entry), untracked dir, conflict
  let out :=
    "## main...origin/main [ahead 1]\x00 M a.lean\x00R  new.lean\x00old.lean\x00?? u.lean\x00?? \
    dir/\x00UU c.lean\x00A  n.lean\x00 D gone.lean\x00!! ign\x00"
  let (b, es) := Git.parseStatus out
  check r s!"parseStatus branch {repr b}" (b == some "main")
  check r s!"parseStatus entries {repr es}"
    (es == #[("a.lean", .modified), ("new.lean", .renamed),
    ("u.lean", .untracked), ("dir", .untracked), ("c.lean", .conflict), ("n.lean", .added),
      ("gone.lean", .deleted)])
  check r "git: a status without upstream gives the branch name"
      ((Git.parseStatus "## master\x00").1 == some "master")
  check r "parseStatus detached -> none"
    ((Git.parseStatus "## HEAD (no branch)\x00 M a\x00").1 == none)
  check r "parseStatus no commits yet"
    ((Git.parseStatus "## No commits yet on main\x00?? a\x00") ==
    (some "main", #[("a", .untracked)]))
  check r "git: an empty status has no branch and no entries" (Git.parseStatus "" == (none, #[]))
  check r "git: the status marks have their glyphs"
      ([GitMark.modified, .added, .untracked, .deleted, .renamed, .conflict].map
    (·.glyph) == ['M', 'A', '?', 'D', 'R', '!'])
  -- parseHunks
  let diff :=
    "diff --git a/a b/a\nindex 1..2 100644\n--- a/a\n+++ b/a\n@@ -2 +2 @@ x\n-b\n+B\n@@ -4,1 +3,0 \
    @@\n-d\n@@ -9,0 +9,2 @@ y\n+n\n+m\n"
  let hs := Git.parseHunks diff
  check r s!"parseHunks {repr hs}" (hs == #[{ newStart := 2, newCount := 1, oldCount := 1 },
    { newStart := 3, newCount := 0, oldCount := 1 },
      { newStart := 9, newCount := 2, oldCount := 0 }])
  check r "git: an empty diff has no hunks" (Git.parseHunks "" == #[])
  -- gutterMark (0-based lines)
  check r "git: a changed line gets the modified mark"
      (Git.gutterMark hs 1 == some .modified && Git.gutterMark hs
    0 == none)
  check r "gutterMark deleted on the line below the gap"
    (Git.gutterMark hs 3 == some .deleted && Git.gutterMark hs 2 == none)
  check r "git: added lines get the added mark"
      (Git.gutterMark hs 8 == some .added && Git.gutterMark hs 9 ==
    some .added &&
    Git.gutterMark hs 10 == none)
  check r "gutterMark deletion at the end -> last line"
    (Git.gutterMark #[{ newStart := 5, newCount := 0, oldCount := 2 }] 4 (lines := 5) ==
    some .deleted)
  check r "git: paths are made relative to the root"
      (Path.relTo? "/r/a/b.lean" "/r" == some "a/b.lean" && Path.relTo? "/rx/a"
    "/r" == none)
  check r "git: the directories of changed files are listed"
      (Git.dirsOf "/r" #["/r/a/b/c.lean", "/r/d.lean"] ==
    #[("/r/a" : System.FilePath), "/r/a/b"])
  -- a folder takes its most important child's mark: conflict, deleted, modified, added, untracked
  let dm := Git.dirMarksOf "/r" #[("/r/a/b.lean", .modified), ("/r/a/c.lean", .conflict),
    ("/r/x/y.lean", .untracked), ("/r/x/z.lean", .added), ("/r/m/n.lean", .modified),
    ("/r/m/o.lean", .deleted), ("/r/a/q/r.lean", .added)]
  let markAt (d : String) : Option GitMark := (dm.find? (·.1 == ⟨d⟩)).map (·.2)
  check r "dirMarksOf: each folder its most important child's mark (VS Code's precedence)"
    (markAt "/r/a" == some .conflict && markAt "/r/x" == some .added &&
      markAt "/r/m" == some .deleted && markAt "/r/a/q" == some .added && dm.size == 4)
  let gs : GitState := { dirs := #["/r/a", "/r/b"], dirMarks := #[("/r/a", .added)] }
  check r "dirFg?: the child's colour, else the modified colour, none without changes"
    (gs.dirFg? Theme.dark "/r/a" == some (GitMark.added.treeFg Theme.dark) &&
      gs.dirFg? Theme.dark "/r/b" == some (GitMark.dirFg Theme.dark) &&
      gs.dirFg? Theme.dark "/r/c" == none)
  -- status bar: ` | ⑂ main` only when everything fits (dropped first)
  let sb : State :=
    { (State.ofDoc { doc := { path := "a.lean" } } 80 24) with git := { branch := "main" } }
  check r s!"status shows the branch at 80 cols: {statusText sb}"
    (((statusText sb).splitOn "| check: - | ⑂ main").length == 2)
  let sl : State :=
    { sb with docs := #[{ doc := { path := "/some/very/long/directory/name/for/the/file.lean" } }] }
  check r s!"status drops the branch first: {statusText sl}"
    (((statusText sl).splitOn "⑂").length == 1 &&
    (statusText sl).endsWith "check: -")
  check r "no branch, no mark" (((statusText { sb with git := {} }).splitOn "⑂").length == 1)
  -- tree suffix: ` M` in the mark's style before `●`; a directory with marks below gets ` •`
  let (tr, _) := (FileTree.ofRoot "/r" "/r").setChildren "/r"
    #[("a.lean", false), ("b.lean", false), ("d", true)]
  let gitOf := fun (p : System.FilePath) => if p == "/r/a.lean" then
    some ('M', Theme.dark.gitModified) else none
  let scrT := FileTree.draw (Screen.blank 20 5) tr Theme.dark ⟨0, 0, 20, 5⟩ #["/r/a.lean"] none
    false '│' gitOf (fun p => if p == "/r/d" then some Theme.dark.dim.fg else none)
  check r
    s!"tree \
    suffix {scrT.rowText 2}|{scrT.rowText 3}|{repr (scrT.get 2 12).style}|{repr (scrT.get 1 8)}"
    ((scrT.rowText 2).startsWith "     a.lean M ●  " &&
    (scrT.get 2 12).style.fg == Theme.dark.gitModified.fg && (scrT.get 2 14).style.fg !=
      Theme.dark.gitModified.fg &&
    (scrT.rowText 3).startsWith "     b.lean  " && ((scrT.rowText 3).splitOn "M").length == 1 &&
      (scrT.rowText 1).startsWith "   ▸ d •" &&
    (scrT.get 1 7).style == Theme.dark.dim)
  -- gutter priority: diagnostic > progress > git
  let lines := #["l0", "l1", "l2", "l3", "l4"]
  let dE : Diag := { start := ⟨0, 0⟩, stop := ⟨0, 1⟩, severity := .error, message := "bad" }
  let gd : EditorDoc := { docOf "a.lean" ("\n".intercalate lines.toList ++ "\n") with
    gitHunks := some #[{ newStart := 1, newCount := 3,
                         oldCount := 3 }, { newStart := 4, newCount := 0, oldCount := 1 }] }
  let s0 := (State.ofDoc gd 80 24).setDiagnostics #[dE]
  let s0 := s0.applyEngineUpdate { path := some "a.lean", progressLine := some (some 1) }
  let l0 := layout s0
  let mk := l0.gutter.x + l0.gutter.w - 1
  let f0 := render s0 80 24
  check r "diagnostic beats git, progress beats git"
    ((f0.get 0 mk).ch == 'E' && (f0.get 1 mk).ch == '▎' &&
    (f0.get 1 mk).style == s0.theme.progress && (f0.get 2 mk).style == s0.theme.progress)
  let f1 := render (s0.applyEngineUpdate { path := some "a.lean", progressLine := some none }) 80 24
  check r "git ▎ modified, ▔ deleted, nothing else"
    ((f1.get 1 mk).ch == '▎' && (f1.get 1 mk).style == Theme.dark.gitModified &&
    (f1.get 2 mk).ch == '▎' && (f1.get 3 mk).ch == ' ' && (f1.get 4 mk).ch == '▔' &&
    (f1.get 4 mk).style == Theme.dark.gitDeleted && (f1.get 4 (mk - 1)).ch == ' ')
  check r "theme: the git mark colours"
    (Theme.dark16.gitAdded.fg == .std 2 && (Theme.ofSpec .light {}).gitDeleted.fg != .default)
  -- the reducer: first frame asks for a status; stale ids dropped; diff for a modified active doc
  let sg : State := { (State.ofDoc { doc := { path := "/r/a.lean" } } 80 24) with
    tree := FileTree.ofRoot "/r" "/r", git := { enabled := true } }
  let (s1, c1) := update sg (.tick 1)
  check r s!"first frame asks for a status {repr (statusJobs c1)}"
    (statusJobs c1 == #[.io (.gitStatus 1 "/r")])
  let (s1b, c1b) := update s1 (.tick 2)
  check r "no second status while one is pending" ((statusJobs c1b).isEmpty)
  let (s1c, c1c) := update s1b (.key (.char 'x') {})
  check r "typing never asks git" ((statusJobs c1c).isEmpty && (diffJobs c1c).isEmpty)
  let ans : GitAnswer :=
    { ok := true, branch := "main",
      entries := #[("/r/a.lean", .modified), ("/r/u.lean", .untracked)] }
  let (s2, _) := update s1c (.app (.gitStatus 7 ans))
  check r "stale status id dropped" (s2.git.branch == "" && s2.git.pending == some 1)
  let (s3, c3) := update s2 (.app (.gitStatus 1 ans))
  check r s!"status applied, diff asked {repr (diffJobs c3)}"
    (s3.git.branch == "main" && s3.git.root? == some "/r" &&
    diffJobs c3 == #[.io (.gitDiff 2 "/r" "/r/a.lean")])
  let (s4, _) := update s3
    (.app (.gitDiff 1 "/r/a.lean" #[{ newStart := 1, newCount := 1, oldCount := 1 }]))
  check r "stale diff id dropped" (s4.cur.gitHunks.isNone)
  let (s5, c5) := update s4
    (.app (.gitDiff 2 "/r/a.lean" #[{ newStart := 1, newCount := 1, oldCount := 1 }]))
  check r "diff applied, not asked again" (s5.cur.gitHunks.map (·.size) == some 1 &&
    (diffJobs c5).isEmpty)
  let (_, c6) := update s5 (.focus true)
  check r "focus in asks for a status" (statusJobs c6 == #[.io (.gitStatus 3 "/r")])
  let (_, c7) := update s5 (.key (.fn 5) {})
  check r "F5 asks for a status" ((statusJobs c7).size == 1)
  let (_, c8) := update s5 (.app (.gitDone "commit" 0 "[main 1234567] second\n"))
  check r "after a commit a status" ((statusJobs c8).size == 1)
  check r "git: a finished commit shows its message"
    ((update s5 (.app (.gitDone "commit" 0 "[main 1234567] second\n"))).1.message ==
    "Committed: 1234567 second")
  -- commit prompt then the job
  -- only the active file is committed (`add -- f`, then `commit -m msg -- f`)
  let s5 := s5.modifyDoc fun d => { d with doc := { d.doc with existed := true } }
  let (sp, _) := Command.run .gitCommit s5
  check r "commit asks for the message" (match sp.overlay with
    | some (.quickPick q) => q.title == State.gitCommitPrompt s5.cur.tabName | _ => false)
  -- a tracked file is committed with `--only` (no add: the index stays as it was)
  let (_, ct) := Command.run .gitCommit { s5 with pickAccepted? := some "msg" }
  check r s!"a tracked file: commit --only, no add {repr ct}"
    (ct == #[.io (.gitRun "/r" #["commit", "--only", "-m", "msg", "--", "/r/a.lean"] "commit")])
  -- an untracked file: added first, unstaged again when its commit fails
  let s5 := { s5 with git := { s5.git with marks := #[("/r/a.lean", .untracked)] } }
  let (sa, cc) := Command.run .gitCommit { s5 with pickAccepted? := some "msg" }
  check r s!"commit adds the active file only {repr cc}"
    (cc == #[.io (.gitRun "/r" #["add", "--", "/r/a.lean"] "add")])
  let (sb, cb) := update sa (.app (.gitDone "add" 0 ""))
  check r s!"then commits that file only {repr cb}"
    (cb.contains (.io (.gitRun "/r" #["commit", "-m", "msg", "--", "/r/a.lean"] "commit")) &&
     sb.git.commitAfterAdd.isNone)
  let (_, cu) := update sb
    (.app (.gitDone "commit" 128 "fatal: cannot do a partial commit during a merge."))
  check r s!"a failed commit of a file IDEiL staged: unstaged again {repr cu}"
    (cu.contains (.io (.gitRun "/r" #["reset", "-q", "--", "/r/a.lean"] "unstage")))
  let (sf, _) := update sa (.app (.gitDone "add" 1 "fatal: nope"))
  check r "a failed add commits nothing"
    (sf.message == "Git add failed: fatal: nope" && sf.git.commitAfterAdd.isNone)
  check r "git: the commit command and its title are in the palette"
      (Command.all.contains .gitCommit && Command.gitCommit.title ==
    "Git: Commit…" &&
    Command.gitStash.title == "Git: Stash" && Command.gitRefresh.title == "Git: Refresh")
  -- missing git: off for the session, quietly; IDEIL_GIT=off: no jobs at all
  let (sm, _) := update s1 (.app (.gitStatus 1 { missing := true }))
  check r "git missing -> disabled, no message" (!sm.git.enabled && sm.message.isEmpty &&
    (statusJobs (update sm (.focus true)).2).isEmpty)
  let (_, coff) := update { sg with git := {} } (.tick 1)
  check r "disabled (IDEIL_GIT=off) -> no git jobs" ((statusJobs coff).isEmpty)
  check r "refresh while off says why"
    ((Command.run .gitRefresh { sg with git := {} }).1.message.startsWith "Git is off")
  -- IO: a real repository (skipped when git is not installed)
  withTempDir fun tmp => do
    let ok ← Ideil.Project.Git.git (← LeanTests.Support.permit .git) tmp #["init", "-q"]
    if ok.any (·.exitCode == 0) then
      Ideil.Rt.IO.writeFile (tmp / "a.lean") "a\nb\nc\n"
      discard <| Ideil.Project.Git.git (← LeanTests.Support.permit .git) tmp #["add", "-A"]
      discard <| Ideil.Project.Git.git (← LeanTests.Support.permit .git) tmp
        #["-c", "user.email=a@b", "-c", "user.name=t", "commit", "-q", "-m", "i"]
      Ideil.Rt.IO.writeFile (tmp / "a.lean") "a\nB\nc\n"
      Ideil.Rt.IO.writeFile (tmp / "u.lean") "u\n"
      let st ← Ideil.Project.Git.status (← LeanTests.Support.permit .git) tmp
      check r s!"status on a temp repo {repr st}" (match st with
        | some (_, es) => es.contains (tmp / "a.lean", .modified) && es.contains
                           (tmp / "u.lean", .untracked)
        | none => false)
      let d ← Ideil.Project.Git.diffU0 (← LeanTests.Support.permit .git) tmp (tmp / "a.lean")
      check r s!"diffU0 on a temp repo {repr d}"
        (d == some #[{ newStart := 2, newCount := 1, oldCount := 1 }])
      let sh ← Ideil.Project.Git.«show» (← LeanTests.Support.permit .git) tmp (tmp / "a.lean")
      check r "git: show HEAD returns the committed text" (sh == some "a\nb\nc\n")
  withTempDir fun d => do
    let nr ← Ideil.Project.Git.status (← LeanTests.Support.permit .git) d
    check r "not a repository -> none" (nr.isNone)

end GitT

/-! ### The line diff, diff tabs, Compare…, Git: Diff with HEAD, the Comparator audit. -/
namespace DiffT

open Ideil.Edit in
private def kinds (rows : Array DiffRow) : List String :=
  rows.toList.map fun r => match r.kind with
    | .equal => "=" | .added => "+" | .removed => "-" | .changed => "~"

private def decl (name kind : String) (line : Nat) (ty : String) (sorry_ : Bool := false)
    (axioms : Array String := #[]) : UIAuditDecl :=
  { name, kind, line, typeText := ty, hasSorry := sorry_, axioms }

private def chal : Array UIAuditDecl := #[decl "double" "definition" 2 "Nat → Nat",
  decl "double_eq" "theorem" 4 "∀ (n : Nat), double n = 2 * n" true #["sorryAx"],
  decl "double_even" "theorem" 6 "∀ (n : Nat), double n % 2 = 0" true #["sorryAx"]]

private def solOk : Array UIAuditDecl := #[decl "double" "definition" 3 "Nat → Nat",
  decl "double_eq" "theorem" 5 "∀ (n : Nat), double n = 2 * n" false #["Quot.sound", "propext"],
  decl "double_even" "theorem" 8 "∀ (n : Nat), double n % 2 = 0" false #["Quot.sound", "propext"]]

open Ideil.Edit in
/-- The line diff, diff tab, Compare… and Comparator audit checks. -/
def run (r : IO.Ref Result) : IO Unit := do
  -- diffLines: empty sides, identical, all changed, an insertion, changed pairing, the cap
  check r "diff of two empty files" ((Diff.diffLines #[] #[]).isEmpty)
  check r "empty left = all added" (kinds (Diff.diffLines #[] #["a", "b"]) == ["+", "+"])
  check r "empty right = all removed" (kinds (Diff.diffLines #["a", "b"] #[]) == ["-", "-"])
  check r "diff: identical texts give only unchanged lines"
      (kinds (Diff.diffLines #["a", "b", "c"] #["a", "b", "c"]) ==
    ["=", "=", "="])
  check r "diff: texts with nothing in common give changed lines"
      (Diff.diffLines #["a", "b"] #["x", "y"] ==
    #[⟨some 0, some 0, .changed⟩, ⟨some 1, some 1, .changed⟩])
  let ins := Diff.diffLines #["a", "b", "c"] #["a", "x", "b", "c", "d"]
  check r s!"insertions {kinds ins}" (kinds ins == ["=", "+", "=", "=", "+"] &&
    ins[1]! == ⟨none, some 1, .added⟩ && ins[2]! == ⟨some 1, some 2, .equal⟩)
  let ch := Diff.diffLines #["a", "b", "c", "d"] #["a", "B", "c", "e", "f"]
  check r s!"removed+added pair into changed {kinds ch}"
    (kinds ch == ["=", "~", "=", "~", "+"] &&
    ch[1]! == ⟨some 1, some 1, .changed⟩ && ch[3]! == ⟨some 3, some 3, .changed⟩ && ch[4]! ==
      ⟨none, some 4, .added⟩)
  let rem := Diff.diffLines #["a", "x", "y", "b"] #["a", "z", "b"]
  check r s!"two removed one added {kinds rem}" (kinds rem == ["=", "~", "-", "="])
  let big := Diff.diffWith #["a", "p", "q", "r", "z"] #["a", "q", "r", "s", "t", "z"] (cap := 4)
  check r s!"over the cap: positional + truncated {kinds big.rows}" (big.truncated &&
    kinds big.rows == ["=", "~", "~", "~", "+", "="])
  check r "under the cap: not truncated" (!(Diff.diffWith #["a", "p"] #["a", "q"]).truncated)
  check r s!"hunks {repr (Diff.hunks ch)}" (Diff.hunks ch == #[⟨1, 2⟩, ⟨3, 5⟩] && Diff.hunks
    #[] == #[])
  -- a diff tab: read-only, the buffer holds the right lines, side by side, Esc closes it
  let a : EditorDoc := docOf "/r/a.lean" "def a := 1\ndef b := 2\ndef c := 3"
  let s0 := State.ofDoc a 80 24
  let (s1, c1) := s0.openDiffDoc
    (DiffData.make "HEAD" "a.lean" #["def a := 1", "def b := 0", "def c := 3"] a.buf.lines)
    (State.diffDocPath "/r/a.lean" "HEAD") "a.lean ⇄ HEAD"
  check r s!"diff tab opened {s1.cur.tabLabel}" (s1.docs.size == 2 && s1.active == 1 &&
    s1.readOnly &&
    s1.cur.kind.isDiff && c1 == #[.docSwitched] && s1.cur.tabLabel == " a.lean ⇄ HEAD " &&
    s1.buf.lines == #["def a := 1", "def b := 2", "def c := 3"])
  let (s1e, _) := s1.updateKey (.char 'x')
  check r "a diff tab refuses edits" (s1e.buf.lines == s1.buf.lines && !s1e.dirty)
  let (s1d, _) := s1.updateKey .down
  check r "Down moves the cursor (Ln 2)" (s1d.buf.cur.line == 1)
  let f := render s1 80 24
  let l := layout s1
  let y := l.text.y + 1
  let lw := l.text.w / 2
  check r
    s!"drawDiffRow: removed left on diffRemovedBg, │, added right on diffAddedBg: {f.rowText y}"
    ((f.get y l.text.x).style.bg == s1.theme.diffRemovedBg && (f.get y (l.text.x + lw)).ch == '│' &&
     (f.get y (l.text.x + lw + 1)).style.bg == s1.theme.diffAddedBg &&
     (f.get (y - 1) l.text.x).style.bg != s1.theme.diffRemovedBg &&
     ((f.rowText y).splitOn "def b := 0").length == 2 &&
       ((f.rowText y).splitOn "def b := 2").length == 2)
  check r s!"the gutter shows the right-hand number and ~: {f.rowText y}"
    ((f.get y (l.gutter.x + l.gutter.w - 1)).ch == '~' &&
      (f.get y (l.gutter.x + l.gutter.w - 3)).ch == '2')
  let (s2, c2) := s1.updateKey .esc
  check r "Esc closes a diff tab without a prompt" (s2.docs.size == 1 && s2.mode == .normal &&
    !s2.cur.kind.isDiff && c2.contains .docSwitched)
  -- Git: Diff with HEAD: the HEAD text arrives as `gitShown`
  let sg := { s0 with git := { enabled := true, root? := some "/r" } }
  let (sg1, cg1) := Command.gitDiffHead.run sg
  -- the file is re-read first
  check r "gitDiffHead asks for HEAD"
    (cg1 == #[.checkDisk true, .io (.gitShow "/r" "/r/a.lean")])
  let (sg2, _) := sg1.update
    (.app (.gitShown "/r/a.lean" (some "def a := 1\ndef b := 0\ndef c := 3\n")))
  check r s!"gitShown opens the diff {sg2.cur.tabName}"
    (sg2.cur.kind.isDiff && sg2.cur.tabName == "a.lean ⇄ HEAD" &&
    ((sg2.cur.kind.diff?.map (·.changedRows)).getD 0) == 1)
  let (sg3, _) := sg1.update (.app (.gitShown "/r/a.lean" none))
  check r "diff: a file without a HEAD version says so" (sg3.message == "No HEAD version of this \
      file" &&
    sg3.docs.size == 1)
  let (sg4, _) := Command.gitDiffHead.run s0
  check r s!"not in git: {sg4.message}" (sg4.message.startsWith "Git is off" || sg4.message ==
    "Not in a git repository")
  -- Compare: Active File with…: quick open, a scanned file is read, then the diff
  let sc := { s0 with tree := FileTree.ofRoot "/r" "/r", scan := some #["a.lean", "b.lean"] }
  let (sc1, _) := Command.compareWith.run sc
  check r "compareWith opens quick open" (sc1.compareFrom? == some "/r/a.lean" &&
    (match sc1.overlay with | some (.quickPick q) => q.titleOverride?.isSome | _ => false))
  let (sc2, _) := (sc1.updateKey (.char 'b')).1.updateKey (.char '.') |>.1 |>.updateKey .enter
  let sc2' := sc2
  let (sc3, _) := sc2'.update (.app (.fileRead "/r/b.lean" (some "def a := 1\ndef b := 5\n")))
  check r s!"compare reads the picked file, then diffs {sc3.cur.tabName}"
    (sc3.cur.tabName == "a.lean ⇄ b.lean" &&
    sc3.compareFrom? == none && sc3.cur.kind.isDiff)
  let (sc4, _) := sc1.updateKey .esc
  check r "Esc in the compare pick clears it" (sc4.compareFrom? == none && sc4.overlay.isNone)
  -- Comparator verdicts on hand-built data
  let ok := Comparator.compare chal solOk "/p/Solution.lean"
  check r s!"audit match: {ok.verdict}" (ok.ok &&
    ok.verdict ==
      "✓ Printed statements match: 3 declarations, 0 sorry, axioms of double_even: \
        Quot.sound, propext" &&
    ok.rows.size == 4 && ok.rows.all (·.ok) && ok.rows[1]!.pos == some ⟨3, 0⟩)
  let tyBad := solOk.set! 1 (decl "double_eq" "theorem" 5 "∀ (n : Nat), double n = n + n")
  let tb := Comparator.compare chal tyBad
  check r s!"audit type mismatch: {tb.verdict}"
    (!tb.ok && tb.verdict == "✗ Solution differs: type mismatch: double_eq" &&
    ((tb.rows[2]!.text.splitOn "✗ type differs").length == 2))
  let miss := Comparator.compare chal (solOk.extract 0 2)
  check r s!"audit missing: {miss.verdict}"
    (!miss.ok && miss.verdict == "✗ Solution differs: missing: double_even")
  let ren := Comparator.compare chal
    ((solOk.extract 0 2).push (decl "double_even'" "theorem" 8 "∀ (n : Nat), double n % 2 = 0"))
  check r s!"audit renamed: {ren.verdict}"
    (ren.verdict == "✗ Solution differs: missing: double_even (renamed to double_even'?)")
  let ax := Comparator.compare chal
    (solOk.set! 2 (decl "double_even" "theorem" 8 "∀ (n : Nat), double n % 2 = 0" false
    #["propext", "myAxiom"]))
  check r s!"audit extra axiom: {ax.verdict}"
    (ax.verdict == "✗ Solution differs: extra axioms: myAxiom (in double_even)")
  let so := Comparator.compare chal
    (solOk.set! 2 (decl "double_even" "theorem" 8 "∀ (n : Nat), double n % 2 = 0" true
    #["sorryAx"]))
  check r s!"audit sorry: {so.verdict}"
    (so.verdict == "✗ Solution differs: 1 sorry (double_even)" &&
    ((so.rows[3]!.text.splitOn "✗ uses sorry").length == 2))
  let hl := Comparator.compare chal
    (solOk.push (decl "helper" "theorem" 9 "True" true #["sorryAx"]))
  check r s!"audit helper with sorry: {hl.verdict}"
    (hl.verdict == "✗ Solution differs: 1 sorry (helper)")
  check r "instance names are matched without the file URI"
    (Comparator.key "«instFoo_external:file:///a/Challenge.lean»" == Comparator.key
      "«instFoo_external:file:///a/Solution.lean»")
  -- the audit flow: both tabs asked in turn, the Audit tab and the diff at the end
  let ch : EditorDoc := docOf "/p/Challenge.lean" "def double (n : Nat) : Nat := n + n\n"
  let sl : EditorDoc := docOf "/p/Solution.lean" "def double (n : Nat) : Nat := n + n\n-- proof\n"
  let docs := #[{ ch with uid := 4, importStamp? := some 3 },
    { sl with uid := 5, importStamp? := some 3 }]
  let board := Board.ofRows <| docs.map fun d =>
    { path := d.doc.path.toString, uid := d.uid, verdict := { engine := some (.ready, d.editGen) } }
  let sa : State :=
    { (State.ofDoc ch 100 30) with docs, board, active := 1, engineLabel := "supervised idle" }
  let (sa1, _) := Command.comparatorAudit.run sa
  let (sa2, ca2) := sa1.update (.tick 1)
  -- the active Solution is asked first, without a tab switch
  check r "audit asks the active Solution first"
    (sa2.active == 1 && !ca2.contains .docSwitched &&
    (sa2.navReq?.map (·.kind)) == some .audit)
  let id1 := sa2.navReqId
  let sa3 := sa2.applyEngineUpdate { path := some "/p/Solution.lean", audit := some (id1, solOk) }
  let (sa4, _) := sa3.update (.tick 2)
  let (sa5, c5) := sa4.update (.tick 3)
  check r "then switches to the Challenge" (sa5.active == 0 && c5.contains .docSwitched &&
    sa5.navReqId != id1 && sa5.auditCache.size == 1)
  let sa6 := sa5.applyEngineUpdate
    { path := some "/p/Challenge.lean", audit := some (sa5.navReqId, chal) }
  let (sa7, _) := sa6.update (.tick 4)
  let (sa8, _) := sa7.update (.tick 5)
  check r s!"verdict in the Audit tab, diff opened: {sa8.message}" (sa8.comparator?.isNone &&
    sa8.panel.tab == .audit && sa8.panel.auditRows.size == 4 && sa8.message.startsWith
      "✓ Printed statements match" &&
    sa8.cur.tabName == "Challenge.lean ⇄ Solution.lean" && sa8.build.visible)
  let (sa9, c9) := { sa8 with focus := .panel, panel := sa8.panel.select 3 4 5 }.updateKey .enter
  check r s!"Enter on a row jumps into the Solution {sa9.doc.path} {repr c9}"
    (sa9.doc.path == "/p/Solution.lean")
  -- Each audit needs two new answers, even when the text has not changed.
  let (sb1, _) := Command.comparatorAudit.run { sa8 with active := 1 }
  let (sb2, _) := sb1.update (.tick 6)
  check r "a repeated audit asks again without a retained answer"
    (sb2.comparator?.isSome && sb2.auditCache.isEmpty && sb2.panel.auditRows.isEmpty &&
      sb2.navReqId != sa8.navReqId)
  let reload := sa2.modifyDoc fun d => d.withText d.buf
  let late := reload.applyEngineUpdate
    { path := some "/p/Solution.lean", audit := some (id1, solOk) }
  let (again, _) := late.update (.tick 7)
  check r "a late answer after an identical reload does not count"
    (again.auditCache.isEmpty && again.navReqId != id1)
  let changed := { sa7 with docs := sa7.docs.modify 1 fun d => d.withText d.buf }
  let (next, _) := changed.update (.tick 8)
  check r "a reload while the other tab answers prevents a verdict"
    (next.comparator?.isSome && !next.message.startsWith "✓")
  let dirty := { sa7 with docs := sa7.docs.modify 1 fun d => RunEol.withEol d (!d.doc.crlf) }
  let (stop, _) := dirty.update (.tick 9)
  check r "an unsaved change of line endings prevents an audit pass"
    (stop.comparator?.isNone && stop.message.contains "save it first")
  -- the external engine: the message, and the diff still opens
  let refusal := "Comparator: Audit needs a project on Lean 4.36.0"
  let (se1, _) := Command.comparatorAudit.run
    { sa with engineLabel := "external idle", engineRefusals := #[("Comparator: Audit", refusal)] }
  let (se2, _) := se1.update (.tick 1)
  check r s!"external engine message: {se2.message}" (se2.message == refusal &&
    se2.cur.kind.isDiff && se2.comparator?.isNone)
  -- the pair: the active file's sibling, else the scan
  let sp0 := State.ofDoc (docOf "/w/x.lean" "") 80 24
  let sp :=
    { sp0 with tree := FileTree.ofRoot "/w" "/w",
               scan := some #["x.lean", "C/Challenge.lean", "C/Solution.lean"] }
  check r s!"pair from the scan {repr sp.comparatorPair?}"
    (sp.comparatorPair?.map (fun (a, b) => (a.toString, b.toString)) ==
      some ("/w/C/Challenge.lean", "/w/C/Solution.lean"))
  check r "pair from the active file"
    (((State.ofDoc (docOf "/q/Solution.lean" "") 80 24).comparatorPair?.map
    fun (a, b) => (a.toString, b.toString)) == some ("/q/Challenge.lean", "/q/Solution.lean"))
  check r "diff: the diff commands and their titles are in the palette"
      (Command.gitDiffHead.title == "Git: Diff with HEAD" &&
    Command.all.contains .comparatorAudit && Command.all.contains .compareWith)
  check r "theme: the diff colours of the 16-colour theme"
      (Theme.dark16.diffAddedBg == Color.green &&
    Theme.dark16.diffRemovedBg == Color.red &&
    (Theme.ofSpec .dark16 {}).diffRemovedBg == Color.red &&
      (Theme.ofSpec .darkPlus {}).diffAddedBg == Theme.dark.diffAddedBg)

end DiffT
/-! ### Code actions -/

namespace CodeActionsT

private def ca (t : String) (pref : Bool := false) (why? : Option String := none)
    (es : Array UITextEdit := #[]) : UICodeAction :=
  { title := t, kind? := some "quickfix", isPreferred := pref, unavailable? := why?, edits := es }

private def tryThis : UICodeAction :=
  ca "Try this: exact Nat.add_comm a b"
    (es := #[{ start := ⟨1, 2⟩, stop := ⟨1, 8⟩, newText := "exact Nat.add_comm a b" }])

/-- `theorem…` / `  exact?` / `def…`, cursor on line 1, the answer for (line 1, generation 0). -/
def st0 (cas : Array UICodeAction := #[tryThis]) (cols := 120) : State :=
  let d := docOf "/t/a.lean" "theorem t : True := by\n  exact?\ndef x := 1\n"
  let d := { d with buf := d.buf.setCursor ⟨1, 0⟩, codeActions := some (1, 0, cas) }
  State.ofDoc d cols 24

private def navKind? (s : State) : Option NavKind := s.navReq?.map (·.kind)

private def answer (s : State) (id : Nat) (cas : Array UICodeAction) (msg : Option String := none) :
  State :=
  (update
    (s.applyEngineUpdate
    { path := some "/t/a.lean", codeActions := some (id, cas), message := msg })
    (.tick (s.nowMs + 1))).1

/-- The code action checks. -/
def run (r : IO.Ref Result) : IO Unit := do
  -- lightbulb: only on the cursor line, only when the marker cell is free
  let s := st0
  let l := layout s
  let mk := l.gutter.x + l.gutter.w - 1
  let f := render s 120 24
  check r s!"lightbulb * in the marker cell {repr (f.get 1 mk)}" ((f.get 1 mk).ch == '*' &&
    (f.get 1 mk).style.fg == s.theme.accent.fg && (f.get 0 mk).ch == ' ' && (f.get 2 mk).ch == ' ')
  let fg := render { s with isGui := true } 120 24
  check r "quick fix: the GUI shows the lightbulb mark" ((fg.get 1 mk).ch == '✦')
  let dW : Diag := { start := ⟨1, 2⟩, stop := ⟨1, 8⟩, severity := .info, message := "Try this" }
  let fd := render (s.setDiagnostics #[dW]) 120 24
  check r ": the lightbulb wins over an info marker" ((fd.get 1 mk).ch == '*')
  let fw := render (s.setDiagnostics #[{ dW with severity := .warning }]) 120 24
  check r "a warning marker wins over the lightbulb" ((fw.get 1 mk).ch == 'W')
  let fp := render (s.applyEngineUpdate { path := some "/t/a.lean", progressLine := some (some 0) })
    120 24
  check r "the lightbulb wins over the progress bar" ((fp.get 1 mk).ch == '*')
  let fs := render (st0 #[]) 120 24
  check r "no actions, no lightbulb" ((fs.get 1 mk).ch == ' ')
  let sMoved := (update s (.key .down {})).1
  check r "other line -> answer not current"
    (!sMoved.hasCodeActions && (render sMoved 120 24 |>.get 1 mk).ch == ' ')
  -- status
  check r s!"status 1 fix: {statusText s}" ((statusText s).endsWith "| 1 fix (Alt-Enter)" ||
    ((statusText s).splitOn "| 1 fix (Alt-Enter)").length == 2)
  check r "quick fix: the status line counts two fixes"
    (((statusText (st0 #[tryThis, ca "b"])).splitOn "2 fixes (Alt-Enter)").length == 2)
  check r "quick fix: the GUI status line shows Cmd-. for one fix"
      ({ s with isGui := true }.fixesStatus == "1 fix (Cmd-.)")
  check r "no actions, no status part" (((statusText (st0 #[])).splitOn "fix").length == 1)
  let path := "/project/a-long-folder/with-a-long-name/actions.lean"
  let sc := s.modifyDoc fun d => { d with doc := { d.doc with path, displayName := path } }
  let sc := { sc with engineLabel := "embedded idle",
                      checkLabel := "check: con-leche partial 39 (400 ms)" }
  for cols in [80, 100, 120, 180] do
    let bar := statusText { sc with cols }
    check r s!"the action hint and check qualification at {cols}: {bar}"
      (bar.length ≤ cols && bar.contains "check: con-leche partial" &&
       (cols < 100 || bar.contains "1 fix (Alt-Enter)") &&
       (cols < 180 || bar.contains path && bar.contains "(400 ms)"))
  -- debounce: a fresh (line, generation) is asked once, 300 ms after the cursor rested on it
  let s1 := { (st0 #[]) with nowMs := 1000 }
  let s1 := s1.modifyDoc fun d => { d with codeActions := none }
  let (a, _) := update s1 (.tick 1000)
  check r "not asked at once" (navKind? a).isNone
  let (b, _) := update a (.tick 1200)
  check r "not asked before 300 ms" (navKind? b).isNone
  let (c, _) := update b (.tick 1301)
  check r s!"asked after 300 ms {repr (navKind? c)}" (navKind? c == some (.codeActions 1) &&
    c.navReq?.any (·.auto))
  let id := c.navReqId
  let (c2, _) := update c (.tick 1700)
  check r "quick fix: the code actions are requested only once" (c2.navReqId == id)
  -- the answer is stored for (line 1, generation 0)
  let d := answer c2 id #[tryThis]
  check r "answer stored and current" (d.currentCodeActions == #[tryThis] && d.hasCodeActions)
  check r "actions: stale id dropped" ((answer c2 (id + 5) #[tryThis]).currentCodeActions.isEmpty)
  -- typing makes it stale (generation), moving makes it stale (line)
  let (e, _) := update d (.key (.char 'x') {})
  check r "an edit drops it (version)" (e.currentCodeActions.isEmpty && e.cur.editGen == 1)
  let (e2, _) := update d (.key .down {})
  check r "another line drops it" (e2.currentCodeActions.isEmpty)
  let (e3, _) := update e2 (.key .up {})
  check r "back on the line it is current again" (e3.currentCodeActions == #[tryThis])
  -- typing keeps postponing the request
  let (t1, _) := update { e with nowMs := 2000 } (.tick 2000)
  let (t2, _) := update t1 (.key (.char ' ') {})
  let (t3, _) := update t2 (.tick 2350)
  check r s!"typing restarts the debounce {repr (navKind? t3)}"
    (t3.navReqId == t2.navReqId && t3.cur.caTrack.due?.any (·.2.2 == 2650))
  -- the slot: an unanswered hover is not replaced (until 5 s)
  let h := (Command.run .hover { s1 with nowMs := 1000 }).1
  let (h1, _) := update h (.tick 1000)
  let (h2, _) := update h1 (.tick 1400)
  check r "an unanswered request keeps the slot" (navKind? h2 == some .hover)
  let (h3, _) := update h2 (.tick 7000)
  check r "... until it is 5 s old" (navKind? h3 == some (.codeActions 1))
  -- quick pick: preferred first, unavailable ones carry their reason
  let items := CodeActions.pickItems
    #[ca "a", ca "b" (pref := true), ca "c" (why? := some "edits another file")]
  check r s!"pick order {repr (items.map (·.label))}"
    (items.map (·.label) == #["b", "a", "c"] &&
    items.map (·.action) == #[.codeAction 1, .codeAction 0, .codeAction 2] && items[2]!.detail ==
      "unavailable: edits another file")
  -- Alt-Enter opens it, Enter applies as one undo group, Ctrl-Z reverts
  let (p, _) := update s (.key .enter { alt := true })
  check r "Alt-Enter opens the Quick Fix pick" (match p.overlay with
    | some (.quickPick q) => q.title == CodeActions.pickTitle && q.items.map (·.label) ==
                              #[tryThis.title]
    | _ => false)
  let (p2, cs2) := update p (.key .enter {})
  check r s!"applied {repr p2.buf.lines}" (p2.buf.getLine 1 == "  exact Nat.add_comm a b" &&
    cs2.contains .docChanged &&
    p2.buf.cur == ⟨1, 24⟩ && p2.message.startsWith "Applied: ")
  let (p3, _) := update p2 (.key (.ctrl 'z') {})
  check r "quick fix: one Ctrl-Z reverts the whole fix" (p3.buf.getLine 1 == "  exact?")
  -- two edits, one undo group
  let two :=
    ca "two"
    (es := #[{ start := ⟨2, 4⟩, stop := ⟨2, 5⟩, newText := "y" },
    { start := ⟨1, 2⟩, stop := ⟨1, 8⟩, newText := "rfl" }])
  let (q2, _) := ((st0 #[two]).applyCodeAction 0)
  let (q3, _) := update q2 (.key (.ctrl 'z') {})
  check r s!"two edits, cursor after the first {repr q2.buf.cur}"
    (q2.buf.getLine 1 == "  rfl" && q2.buf.getLine 2 == "def y := 1" &&
    q2.buf.cur == ⟨1, 5⟩ && q3.buf.getLine 1 == "  exact?" && q3.buf.getLine 2 == "def x := 1")
  check r "unavailable is not applied"
    (((st0 #[ca "u" (why? := some "overlapping edits")]).applyCodeAction 0).1.message.startsWith
    "Cannot apply")
  -- Ctrl-. (GUI, Cmd-. arrives as ctrl) and the palette entry
  check r "Ctrl-. opens the pick"
    (match (update { s with isGui := true } (.key (.char '.') { ctrl := true })).1.overlay with
    | some (.quickPick _) => true | _ => false)
  check r "quick fix: the command and its title are in the palette"
      (Command.all.contains .quickFix && Command.quickFix.title ==
    "Quick Fix…")
  -- with the replace row open Alt-Enter still replaces all
  let (fr, _) := update s (.key (.ctrl 'h') {})
  let (fr2, _) := update { fr with find? := fr.find?.map ({ · with focused := false }) }
    (.key .enter { alt := true })
  check r "Alt-Enter with the replace row open is Replace All" (match fr2.overlay with
    | some (.quickPick _) => false | _ => true)
  -- Alt-Enter before the answer: asks now, opens the pick when the answer comes (with an
  -- engine; the default label `engine: off` answers at once)
  let w :=
    { (st0 #[]).modifyDoc (fun d => { d with codeActions := none }) with
      engineLabel := "embedded idle" }
  let (w1, _) := update w (.key .enter { alt := true })
  check r "Alt-Enter without an answer asks" (navKind? w1 == some (.codeActions 1) &&
    !(w1.navReq?.any (·.auto)) &&
    w1.message == CodeActions.lookingMessage)
  let w2 := answer w1 w1.navReqId #[tryThis]
  check r "... and opens the pick on the answer"
    (match w2.overlay with | some (.quickPick _) => true | _ => false)
  -- external engine: the bridge's message stays, nothing opens
  let x2 := answer w1 w1.navReqId #[] (msg := some "Not available with the external engine")
  check r s!"external message {x2.message}"
    (x2.message == "Not available with the external engine" && x2.overlay.isNone)
  check r "empty answer says so" ((answer w1 w1.navReqId #[]).message ==
    CodeActions.noneMessage)
  -- the kinds of a loft: only they are in the pick, at once or when the answer comes
  let kinds := #[tryThis, ca "Loft skin: smooth" (why? := some "it is the choice now"),
    ca "Loft skin: straight" (es := #[{ start := ⟨1, 8⟩, stop := ⟨1, 8⟩, newText := " x" }])]
  let labels (s : State) := match s.overlay with
    | some (.quickPick q) => q.symbols.map (·.label)
    | _ => #[]
  let some l0 := CodeActions.handle .cadLoftKind (st0 kinds) | check r "loft kinds: a command" false
  check r "loft kinds: the pick has only the kinds of the loft"
    (labels l0.1 == #["Loft skin: smooth", "Loft skin: straight"])
  let some l1 := CodeActions.handle .cadLoftKind w | check r "loft kinds: a command" false
  check r "loft kinds: asks, and opens the pick on the answer"
    (labels l1.1 == #[] && labels (answer l1.1 l1.1.navReqId kinds) ==
      #["Loft skin: smooth", "Loft skin: straight"])
  check r "loft kinds: a line without a loft says so"
    ((answer l1.1 l1.1.navReqId #[tryThis]).message == CodeActions.noLoftMessage &&
      (answer l1.1 l1.1.navReqId #[]).message == CodeActions.noLoftMessage)
  check r "loft kinds: the next Quick Fix has all actions"
    (labels (answer w1 w1.navReqId kinds) |>.contains "Try this: exact Nat.add_comm a b")
  let l2 := ((st0 kinds).applyCodeAction 2).1
  check r "loft kinds: a choice is one edit and one step of undo"
    (l2.buf.getLine 1 == "  exact? x" && (l2.doUndo.1.buf.getLine 1 == "  exact?"))
  -- the text context menu gets Quick Fix… when the line has actions
  check r "context menu Quick Fix…"
    ((ContextMenu.forText false false false true (quickFix := true)).any
    (·.title == "Quick Fix…") &&
    !(ContextMenu.forText false false false true).any (·.title == "Quick Fix…"))

end CodeActionsT

/-! ### VS Code chrome (breadcrumbs, tab ×, status items, outline, indent guides, infoview
and panel buttons) and the declaration marks in the gutter. -/
namespace ChromeT

private def text : String :=
  "namespace Foo\n\ntheorem fine : 1 + 1 = 2 := by\n  decide\n\ndef plain : Nat :=\n    3\nend \
  Foo\n"

private def decl (name : String) (a b : Nat) (status : UIDeclState)
  (kernel : UIKernelState := .notRun) :
  UIDeclStatus :=
  { name, kind := "theorem", start := ⟨a, 0⟩, stop := ⟨b, 5⟩, sel := ⟨a, 8⟩, status, kernel }

private def syms : Array UISymbol := #[
  { name := "Foo", kind := "namespace", selection := (⟨0, 10⟩, ⟨0, 13⟩), depth := 0,
    range := (⟨0, 0⟩, ⟨7, 7⟩) },
  { name := "fine", kind := "declaration", selection := (⟨2, 8⟩, ⟨2, 12⟩), depth := 1,
    range := (⟨2, 0⟩, ⟨3, 8⟩) },
  { name := "plain", kind := "declaration", selection := (⟨5, 4⟩, ⟨5, 9⟩), depth := 1,
    range := (⟨5, 0⟩, ⟨6, 5⟩) }]

/-- `text` at `/w/Ideil/UI/Ex.lean` (workspace `/w`), cursor in `fine`'s body, statuses for
`fine` (accomplished) and `plain` (sorry), the symbols cached; chrome on. -/
def st0 (chrome := true) (cols := 120) (rows := 30) : State :=
  let d : EditorDoc :=
    { buf := (Buffer.ofString text).setCursor ⟨3, 2⟩, doc := { path := "/w/Ideil/UI/Ex.lean" } }
  let decls := #[decl "fine" 2 3 .accomplished, decl "plain" 5 6 .«sorry»]
  let ds : UIDeclStatuses :=
    { decls, text := (Buffer.ofString text).lines, complete := true, run? := some 0 }
  -- (the statuses describe every line of the text, as when they arrive: `applyEngineUpdate`)
  let d := { d with declStatus := some ds, declFresh := some ds.text.size, symbols := syms }
  let s : State := { docs := #[d], cols, rows, tree := { root := "/w", cwd := "/w" } }
  -- (an engine holds the file, confirmed this visit in the statuses' run and is checking it
  -- again: a mark beside a declaration has one behind it)
  let s := LeanTests.Support.saidActive s fun d _ =>
    { engine := some (.busy, d.editGen), confirmed := some 0 }
  { s with prefs := { s.prefs with chrome := ChromePrefs.all chrome } }

private def press (s : State) (col row : Nat) : State × Array Cmd :=
  update s (.mouse { kind := .press, button := .left, col, row })

private def frame (s : State) : Screen := render s.prepareFrame s.cols s.rows

/-- The VS Code chrome checks. -/
def run (r : IO.Ref Result) : IO Unit := do
  -- geometry: every part but the breadcrumbs leaves the layout alone; with the breadcrumbs the
  -- editor starts one row lower; 80x24 with chrome off is today's
  let b : BuildPanel := {}
  let bv : BuildPanel := { visible := true }
  let mut same := true
  let mut shifted := true
  for (cols, rows, n, bp, side, info, bar) in [(80, 24, 1, b, false, false, false),
    (120, 40, 2, bv, true, true, false),
      (140, 40, 3, bv, true, true, true), (100, 30, 1, bv, false, true, true),
        (40, 12, 2, b, true, false, false)] do
    let p : LayoutPrefs := { sidebar := side, infoview := info, commandBar := bar }
    let l0 := Layout.compute p cols rows n bp
    let l1 := Layout.compute { p with chrome := { ChromePrefs.all true with breadcrumbs := false } }
      cols rows n bp
    let l2 := Layout.compute { p with chrome := ChromePrefs.all true } cols rows n bp
    same := same && l0 == l1 && l0.breadcrumbs.isEmpty
    shifted := shifted && l2.breadcrumbs.h == 1 && l2.breadcrumbs.y == l0.text.y && l2.text.y ==
      l0.text.y + 1 &&
      l2.text.h + 1 == l0.text.h && l2.breadcrumbs.x == l0.gutter.x && l2.status == l0.status &&
        l2.panel == l0.panel
  check r "geometry: chrome off (and every part but breadcrumbs) is today's layout" same
  check r "geometry: breadcrumbs take one row under the tab bar" shifted
  check r "geometry: 80x24 chrome off text = ⟨6, 0, 74, 22⟩"
    ((Layout.compute {} 80 24 1 {}).text == ⟨6, 0, 74, 22⟩)
  check r "hit: the breadcrumbs row"
    ((Layout.compute { chrome := ChromePrefs.all true } 80 24 1 {}).hit 10 0 == some .breadcrumbs)
  check r "chromeOn: env wins, then config, then the shell"
    (State.chromeOn (some "on") (some false) false && !State.chromeOn (some "off") none true &&
      State.chromeOn none none true && !State.chromeOn none none false && !State.chromeOn none
        (some false) true)
  -- breadcrumbs: dirs › file › namespace › declaration (the innermost around the cursor)
  let s := st0
  check r "breadcrumbs: Ideil › UI › Ex.lean › Foo › fine"
    ((Chrome.breadcrumbLayout s).1 == " Ideil › UI › Ex.lean › Foo › fine")
  let sNs := s.setBuf (s.buf.setCursor ⟨4, 0⟩)
  check r "breadcrumbs: between declarations only the namespace"
    ((Chrome.breadcrumbLayout sNs).1 == " Ideil › UI › Ex.lean › Foo")
  check r "breadcrumbs: the row is drawn"
    ((frame s).rowText 0 |>.startsWith " Ideil › UI › Ex.lean › Foo › fine")
  -- a press on `UI` opens quick open with `Ideil/UI/`; on `fine` the outline (`@`)
  let (sq, _) := press s 10 0
  check r "breadcrumbs: a press on a directory opens quick open with its prefix"
    (match sq.overlay with | some (.quickPick q) => q.query == "Ideil/UI/" | _ => false)
  let (so, _) := press s 31 0
  check r "breadcrumbs: a press on the symbol opens the outline"
    (match so.overlay with | some (.quickPick q) => q.query.startsWith "@" | _ => false)
  -- chrome off: no row, no request
  check r "breadcrumbs: off by default" ((layout (st0 false)).breadcrumbs.isEmpty)
  -- tab ×: label ` name × `; a press on `×` closes, on the name switches; a dirty tab asks
  let d2 : EditorDoc := { buf := Buffer.ofString "x\n", doc := { path := "/w/B.lean" } }
  let s2 := { s with docs := s.docs.push d2 }
  check r "tabs: each tab label ends with a close mark" ((s2.tabBarItems 100).2.2.map (·.2.2) ==
    #[" Ex.lean × ", " B.lean × "])
  let w0 := " Ex.lean × ".length
  check r "tabAt: name vs close" (s2.tabAt 0 2 == some (0, false) && s2.tabAt 0 (w0 - 2) ==
    some (0, true) &&
    s2.tabAt 0 (w0 + 2) == some (1, false) && s2.tabAt 0 (w0 + " B.lean × ".length - 2) ==
      some (1, true))
  let l2 := layout s2
  let (sc, _) := press s2 (l2.tabBar.x + w0 + " B.lean × ".length - 2) l2.tabBar.y
  check r "tab ×: a press on × closes the tab" (sc.docs.size == 1 && sc.cur.tabName == "Ex.lean")
  let s2d := s2.modifyDoc fun d => { d with doc := { d.doc with dirty := true } }
  let (sd, _) := press s2d (l2.tabBar.x + w0 - 1) l2.tabBar.y
  check r "tab ×: a dirty tab asks first" (sd.docs.size == 2 && sd.mode == .confirmClose 0)
  check r "tab ×: off by default" ((({ s2 with prefs := {} } : State).tabBarItems 100).2.2.map
    (·.2.2) == #[" Ex.lean ", " B.lean "])
  -- status items: left counts, right items, dropped Spaces → UTF-8 → LF → {} Lean 4 before the name
  let dg : Diag := { start := ⟨0, 0⟩, stop := ⟨0, 1⟩, severity := .error, message := "e" }
  let sS0 := s.modifyDoc fun d =>
    { d with doc := { d.doc with path := "Ex.lean" }, diagnostics := #[dg] }
  let sS := { sS0 with git := { sS0.git with branch := "main" } }
  let stAt (n : Nat) := statusText { sS with cols := n }
  check r "status: the left items show branch, counts and path"
    ((stAt 160).startsWith "IDEiL  ⑂ main  ⊗ 1 ⚠ 0  /w/Ideil/UI/Ex.lean")
  check r "status: the right items show indent, encoding and language"
    ((stAt 160).endsWith "Spaces: 2  UTF-8  LF  {} Lean 4 | F1 commands")
  let lens := (List.range 60).map fun k => stAt (150 - k)
  let has (t p : String) : Nat := if (t.splitOn p).length > 1 then 1 else 0
  let order := lens.map fun t => (has t "Spaces", has t "UTF-8", has t "  LF", has t "{} Lean 4")
  check r "status: drop order Spaces, UTF-8, LF, {} Lean 4"
    (order.all fun (a, b, c, d) => a ≤ b && b ≤ c && c ≤ d)
  check r "status: every width fits and keeps the file name while items remain"
    ((List.range 60).all fun k => let t := stAt (150 - k); t.length ≤ 150 - k &&
      ((t.splitOn "{} Lean 4").length == 1 || (t.splitOn "Ex.lean").length > 1))
  check r "status: off keeps today's text" (statusText { sS with prefs := {} } == statusPlain
    { sS with prefs := {} })
  let st := stAt 160
  let lnCol := ((RunChrome.findSub st "Ln ").getD 0) + 1
  check r "status: clicking an item runs its command"
      (RunChrome.statusHit { sS with cols := 160 } lnCol == some .gotoLine &&
    RunChrome.statusHit { sS with cols := 160 } 15 == some .problems && RunChrome.statusHit
      { sS with cols := 160 } 8 == some .gitRefresh)
  -- indent guides: columns 2k inside the leading blanks; blank lines take the next line's indent
  let bI := Buffer.ofString "a\n    b\n\n      c\n  d\n"
  check r "indent guides: the guide columns of a nested fixture"
      ((List.range 5).map (Chrome.indentGuideCols bI ·) ==
    [#[], #[2], #[2, 4], #[2, 4], #[]])
  let sI :=
    { (State.ofDoc { buf := bI } 80 24) with prefs := { chrome := { indentGuides := true } } }
  let fI := frame sI
  check r "indent guides: drawn in the text" ((fI.get 1 (State.textLeft + 2)).ch == '│' &&
    (fI.get 3 (State.textLeft + 4)).ch == '│' &&
    (fI.get 1 (State.textLeft + 0)).ch == ' ')
  let sIs := (sI.setBuf (bI.setCursor ⟨1, 4⟩)).setAnchor (some ⟨1, 0⟩)
  check r "indent guides: never over the selection"
    (((frame sIs).get 1 (State.textLeft + 2)).ch == ' ')
  check r "indent guides: off by default"
    (((frame { sI with prefs := {} }).get 1 (State.textLeft + 2)).ch == ' ')
  -- declaration marks: precedence, first line only, cleared by an edit in the declaration
  check r "declaration glyphs: the stronger state wins" (
    (Chrome.declGlyph (decl "a" 0 0 .accomplished)).map (·.1) == some "–" &&
    (Chrome.declGlyph (decl "a" 0 0 .accomplished .verified)).map (·.1) == some "✓✓" &&
    (Chrome.declGlyph (decl "a" 0 0 .ok .verified)).map (·.1) == some "✓✓" &&
    (Chrome.declGlyph (decl "a" 0 0 .ok)).isNone &&
    (Chrome.declGlyph (decl "a" 0 0 .«sorry» .verified)).map (·.1) == some "?" &&
    (Chrome.declGlyph (decl "a" 0 0 .warning)).map (·.1) == some "!" &&
    (Chrome.declGlyph (decl "a" 0 0 .accomplished .failed)).map (·.1) == some "✗" &&
    (Chrome.declGlyph (decl "a" 0 0 .error)).map (·.1) == some "✗" &&
    (Chrome.declGlyph (decl "a" 0 0 .pending)).map (·.1) == some "⟳")
  -- the dash is `elaborated` (dim, not a tick), the independent acceptance `proved`; a rejected
  -- file proves none of its declarations
  check r "decl glyphs: the dash is elaborated, ✓✓ is proved, a rejected file has no mark" (
    (Chrome.declGlyph (decl "a" 0 0 .accomplished)).map (·.2) == some .elaborated &&
    (Chrome.declGlyph (decl "a" 0 0 .accomplished .verified)).map (·.2) == some .proved &&
    (Chrome.declGlyph (decl "a" 0 0 .accomplished .fileRejected)).isNone &&
    (Chrome.declGlyph (decl "a" 0 0 .ok .fileRejected)).isNone &&
    (Chrome.declGlyph (decl "a" 0 0 .warning .fileRejected)).map (·.1) == some "!" &&
    Chrome.markStyle {} .elaborated == ({} : Theme).dim)
  check r "decl marks: a file the checker rejected without naming a constant is fileRejected" (
    kernelStateOf { rejected := true } #["a"] == .fileRejected &&
    kernelStateOf {} #["a"] == .notRun)
  check r "decl marks: the message line says who accepted it, and that the re-check rejected" (
    (State.declStatusText (decl "a" 0 0 .accomplished .verified)).endsWith
      ", accepted by a second checker" &&
    State.declStatusText (decl "a" 0 0 .accomplished) ==
      "theorem a: no errors reported by Lean's elaborator; not checked by a second checker" &&
    (State.declStatusText (decl "a" 0 0 .accomplished .fileRejected)).endsWith
      ", not accepted: the re-check rejected this file" &&
    State.declStatusText (decl "a" 0 0 .warning) == "theorem a: warning")
  let sM := st0 false
  let fM := frame sM
  let gx := (layout sM).gutter.x
  check r "decl marks: the dash on the theorem's first line only, ? on the sorry one (chrome \
      off too)"
    ((fM.get 2 gx).ch == '–' && (fM.get 3 gx).ch == ' ' && (fM.get 5 gx).ch == '?' &&
      (fM.get 0 gx).ch == ' ' &&
      (fM.get 2 gx).style.fg == sM.theme.dim.fg && (fM.get 2 gx).style.fg != sM.theme.success.fg)
  let sE := (st0 false).setBuf
    ((Buffer.ofString (text.replace "  decide" "  decide!")).setCursor ⟨3, 2⟩)
  check r "decl marks: an edit in the body clears the mark until the next status"
    (((frame sE).get 2 gx).ch == ' ' && ((frame sE).get 5 gx).ch == '?')
  let sV0 := (st0 false).modifyDoc fun d => { d with declStatus := d.declStatus.map fun ds =>
    { ds with decls := ds.decls.modify 0 fun x =>
        { x with kernel := .verified, constants := #["Foo.fine"] } } }
  check r "decl marks: no tick for a verified declaration while the engine checks, and no mark \
      at all while no engine says anything of the document"
    (((frame sV0).get 2 gx).ch == '–' &&
      ((frame (LeanTests.Support.saidActive sV0 fun _ _ => {})).get 2 gx).ch == ' ')
  -- the engine stated this text finished: still no tick from the merged state alone
  let sV1 := LeanTests.Support.saidActive sV0 fun d v =>
    { v with engine := some (.ready, d.editGen) }
  check r "decl marks: no tick from the statuses' own verified state while the document's \
      re-check item is not an acceptance of this text"
    (((frame sV1).get 2 gx).ch == '–')
  -- and the re-check accepted this text, the statuses those of this run: a tick once the tab holds
  -- an acknowledged read of its file
  let accept (t : State) := LeanTests.Support.saidActive (t.modifyDoc fun d =>
    { d with declStatus := d.declStatus.map ({ · with gen? := some d.editGen, run? := some 4 }) })
    fun d v => { v with
      engine := some (.ready, d.editGen), check := some (.accepted, d.editGen), run := some 4 }
  check r "decl marks: no tick on an acceptance for a tab with no acknowledged file"
    (((frame (accept sV1)).get 2 gx).ch == '–')
  let sV := accept (sV1.modifyDoc fun d =>
    { d.readText d.buf.toString with declStatus := d.declStatus, declFresh := d.declFresh })
  check r "decl marks: ✓✓ when verified and two cells are free"
    (((frame sV).get 2 gx).ch == '✓' && ((frame sV).get 2 (gx + 1)).ch == '✓' &&
      ((frame sV).get 2 gx).style.fg == sV.theme.success.fg)
  -- every way the rule of the tick fails takes the tick away, whatever the statuses say
  let noTick (t : State) : Bool := ((frame t).get 2 gx).ch != '✓'
  check r "decl marks: no tick with statuses of a run before, a re-check asked for, running or of \
      another version, an engine that checks again, or unsaved changes"
    (noTick (sV.modifyDoc fun d =>
        { d with declStatus := d.declStatus.map ({ · with gen? := none }) }) &&
      noTick (sV.modifyDoc fun d =>
        { d with declStatus := d.declStatus.map ({ · with run? := some 3 }) }) &&
      noTick (LeanTests.Support.saidActive sV fun _ v => { v with run := some 5 }) &&
      noTick (LeanTests.Support.saidActive sV fun _ v => { v with run := none }) &&
      noTick (LeanTests.Support.saidActive sV fun d v =>
        { v with check := some (.pending, d.editGen) }) &&
      noTick (LeanTests.Support.saidActive sV fun d v =>
        { v with check := some (.running, d.editGen) }) &&
      noTick (LeanTests.Support.saidActive sV fun d v =>
        { v with check := some (.accepted, d.editGen + 1) }) &&
      noTick (LeanTests.Support.saidActive sV fun d v =>
        { v with engine := some (.busy, d.editGen) }) &&
      noTick (sV.modifyDoc fun d => { d with doc := { d.doc with dirty := true } }) &&
      -- a tab closed and opened again is another tab: what was said of the one before is not
      -- said of it, nor of the same tab under another path
      noTick (sV.modifyDoc fun d => { d with uid := d.uid + 100 }) &&
      noTick (sV.modifyDoc fun d => d.withPath "/elsewhere/x.lean" "x.lean") &&
      noTick (LeanTests.Support.report sV { engineRun := some .busy }))
  -- outline: rows, the current one, a press jumps (Go Back returns), the header folds
  let sO := { s with prefs := { s.prefs with sidebar := true } }
  let lO := layout sO
  let orc := Chrome.outlineRect sO lO
  let fO := frame sO
  check r "outline: header and rows" ((fO.rowText orc.y).startsWith " ▾ OUTLINE" &&
    (fO.rowText (orc.y + 1)).startsWith "   {} Foo" && (fO.rowText (orc.y + 3)).startsWith
      "     ƒ plain")
  check r "outline: the current symbol in accent"
    ((fO.get (orc.y + 2) 7).style.fg == sO.theme.accent.fg)
  let (sJ, _) := press sO 8 (orc.y + 3)
  check r "outline: a press jumps to the symbol" (sJ.buf.cur == ⟨5, 4⟩ && sJ.nav.back.size ==
    sO.nav.back.size + 1)
  let (sF, _) := press sO 3 orc.y
  check r "outline: the header folds" (!sF.outlineOpen && Chrome.outlineRows sF (layout sF) == 1)
  check r "outline: off by default"
    (Chrome.outlineRows { sO with prefs := { sO.prefs with chrome := {} } } lO == 0)
  -- symbols: asked once per text version while shown, the answer cached
  let sK0 := { st0 with docs := st0.docs.modify 0 fun d => { d with symbols := #[] } }
  let (sK, _) := update sK0 (.tick 1)
  check r "symbols: asked while the breadcrumbs show"
    ((sK.navReq?.map (·.kind)) == some .symbols && sK.cur.symbolsAsk.isSome)
  let (sK2, _) := update sK (.tick 2)
  check r "symbols: not asked twice" (sK2.navReq?.map (·.id) == sK.navReq?.map (·.id))
  let id := (sK.navReq?.map (·.id)).getD 0
  let (sK3, _) := update (sK2.applyEngineUpdate { symbols := some (id, syms) }) (.tick 3)
  check r "symbols: the answer is cached"
    (sK3.cur.symbols == syms && sK3.cur.symbolsGot == some 0)
  check r "symbols: not asked with the chrome off"
    ((update (st0 false) (.tick 1)).1.navReq?.isNone)
  -- infoview: title `Ex.lean:4:3  ⌖ ‖`, `n goals`, `[ Restart File ]`
  let sInf := { s with prefs := { s.prefs with infoview := true } }
  let sInf := sInf.modifyDoc fun d =>
    { d with info :=
      d.info.apply { goals := #[{ type := "True" }, { type := "False" }] } ⟨3, 2⟩ #[] }
  let li := layout sInf
  let rowsI := Infoview.rowStrings (sInf.infoState.render sInf.theme sInf.infoWidth)
  check r "infoview: title with ⌖ ‖" ((rowsI.getD 0 "") == " Ex.lean:4:3  ⌖ ‖")
  check r "infoview: n goals after Tactic state"
    ((rowsI.getD 1 "") == " ▾ Tactic state  2 goals")
  check r "infoview: [ Restart File ] last" ((rowsI.back?.getD "") == " [ Restart File ]")
  let px := li.infoview.x + 1 + " Ex.lean:4:3  ".length
  let (sP, _) := press sInf px li.infoview.y
  check r "infoview: the pin mark pins the position" (sP.cur.info.pinned == some ⟨3, 2⟩)
  let (sPa, _) := press sInf (px + 2) li.infoview.y
  check r "infoview: ‖ pauses (no goal requests)" (sPa.cur.info.paused && !sPa.goalsAllowed &&
    sInf.goalsAllowed)
  let (sPb, _) := press sPa (px + 2) li.infoview.y
  check r "infoview: ‖ again resumes" (sPb.goalsAllowed)
  let n := rowsI.size
  let rowR := li.infoview.y + n - 1
  let (sR, cR) := press sInf (li.infoview.x + 4) rowR
  check r "infoview: [ Restart File ] emits restartEngine"
    (cR.contains .restartEngine && sR.cur.info.collapsed == sInf.cur.info.collapsed)
  let sRk := sInf.setInfo { sInf.infoState with sel := n - 1 }
  let (_, cRk) := update { sRk with focus := .infoview } (.key .enter {})
  check r "infoview: Enter on [ Restart File ] emits restartEngine" (cRk.contains .restartEngine)
  check r "infoview: off keeps today's title"
    ((Infoview.rowStrings ((st0 false).infoState.render Theme.dark 40)).getD 0
    "" |>.startsWith " Infoview  Ln")
  -- panel: ` ⤢ ×` on the right; ⤢ maximises and restores, × hides
  let sPn := { s with build := { s.build with visible := true } }
  let lp := layout sPn
  check r "panel: ⤢ × in the header" ((frame sPn).rowText lp.panel.y |>.endsWith " ⤢ ×")
  let (sMx, _) := press sPn (lp.panel.x + lp.panel.w - 3) lp.panel.y
  check r "panel: the maximise mark grows the panel"
      (sMx.prefs.panelRows == some 25 && (layout sMx).panel.h == 25)
  let (sMx2, _) := press sMx (lp.panel.x + lp.panel.w - 3) (layout sMx).panel.y
  check r "panel: ⤢ again restores" (sMx2.prefs.panelRows == none && layout sMx2 == lp)
  let (sH, _) := press sPn (lp.panel.x + lp.panel.w - 1) lp.panel.y
  check r "panel: the close mark hides the panel" (!sH.build.visible)
  let (sT, _) := press sPn (lp.panel.x + 3) lp.panel.y
  check r "panel: the tab labels still switch" (sT.panel.tab == .build && sT.build.visible)

end ChromeT

/-- The checks written in this file's `main` before it was split into units: editing, undo, quit,
paste, paging, the key reference, the input decoder, the event reducer, diagnostics, build output,
layout, colour, panes, overlays and wide characters. -/
def coreChecks (r : IO.Ref Result) : IO Unit := do
  let s0 : State := {}
  -- typing, newline, backspace, delete
  let s := typeStr s0 "héllo"
  check r "editing: inserting accented text keeps the characters"
      (s.buf.lines == #["héllo"] && s.buf.cur.col == 5)
  let s := (feed s [.left, .left, .enter]).1
  check r "editing: Enter splits the line at the cursor"
      (s.buf.lines == #["hél", "lo"] && s.buf.cur == ⟨1, 0⟩)
  let s := (feed s [.backspace]).1
  check r "editing: Backspace at the line start joins lines"
      (s.buf.lines == #["héllo"] && s.buf.cur == ⟨0, 3⟩)
  let s := (feed s [.delete, .endKey, .delete]).1
  check r "editing: Delete removes the next character"
      (s.buf.lines == #["hélo"] && s.buf.cur.col == 4)
  check r "editing: an edited document is dirty" s.dirty
  -- undo/redo
  let (s, _) := feed s [.ctrl 'z']
  check r "editing: Ctrl-Z undoes the last edit" (s.buf.lines == #["héllo"])
  let (s, _) := feed s [.ctrl 'y']
  check r "editing: Ctrl-Y redoes the undone edit" (s.buf.lines == #["hélo"])
  -- quit confirm
  let (s1, c1) := feed s [.ctrl 'q']
  check r "quit: with unsaved changes the first Ctrl-Q asks"
      (s1.mode == .confirmQuit && s1.message == s1.quitPromptFor &&
    (s1.message.splitOn "Ctrl-S saves all").length == 2 && c1.isEmpty)
  let (s2, _) := feed s1 [.esc]
  check r "quit: Esc cancels the quit prompt" (s2.mode == .normal && s2.message == "")
  let (s3, c3) := feed s1 [.ctrl 'q']
  check r "quit: a second Ctrl-Q does not answer the quit question" (c3.isEmpty &&
    s3.mode == .confirmQuit)
  let (_, c3b) := feed s1 [.tab, .enter]
  check r "quit: its Discard (Tab, Enter) quits" (c3b == #[.quit])
  let (_, c4) := feed s0 [.ctrl 'q']
  check r "quit: a clean document quits at once" (c4 == #[.quit])
  check r "editing: Ctrl-S requests a save" ((feed s [.ctrl 's']).2 == #[.save])
  -- paste, tab, vertical movement keeps goal column
  let (s, _) := feed s0 [.paste "ab\r\ncdef\rg", .tab]
  check r "editing: a paste inserts its lines" (s.buf.lines == #["ab", "cdef", "g  "])
  let (s, _) := feed s [.up, .endKey, .up, .down]
  check r "motion: vertical moves keep the goal column" (s.buf.cur == ⟨1, 4⟩)
  -- paging on a long buffer scrolls
  let big : State := State.ofDoc { buf := Buffer.ofLines ((Array.range 100).map toString) }
    (rows := 12)
  let (sb, _) := feed big [.pageDown, .pageDown]
  check r "motion: Page Down moves a page and scrolls"
      (sb.buf.cur.line == 20 && sb.scrollLine == 11)
  let (sb, _) := feed sb [.ctrlEnd]
  check r "motion: Ctrl-End goes to the last line and scrolls"
      (sb.buf.cur.line == 99 && sb.scrollLine == 90)
  -- help / goals toggles (the key reference is a palette entry; F9 = infoview)
  let (sh, _) := feed s0 [.fn 1]
  check r "F1 opens the palette" (match sh.overlay with
    | some (.quickPick q) => q.mode == .commands | _ => false)
  let (sh, _) := feed sh ("key ref".toList.map Key.char ++ [.enter])
  check r "help: the help key opens the help page" (sh.mode == .help && sh.overlay.isNone)
  check r "help: the help page swallows typed keys"
      ((feed sh [.char 'z']).1.buf.lines == s0.buf.lines)
  check r "help: Esc and the help key close the help page"
      ((feed sh [.esc]).1.mode == .normal && (feed sh [.fn 1]).1.mode == .normal)
  check r "infoview: F9 shows the goals" ((feed s0 [.fn 9]).1.showGoals)
  -- decoder
  let ks := Input.decodeString
    "a\x1b[A\x1bOB\x1b[3~\x1b[5~\x1b[6~\x1b[1~\x1b[4~\x1bOP\x1b[11~\x7f\x08\x11é\x1b[1;5F"
  check r "input: the decoder turns byte sequences into keys"
      (ks == #[.char 'a', .up, .down, .delete, .pageUp, .pageDown, .home, .endKey,
    .fn 1, .fn 1, .backspace, .backspace, .ctrl 'q', .char 'é', .ctrlEnd])
  let (d, k1) := ({} : Input.Decoder).feed "\x1b".toUTF8
  check r "input: a lone Esc byte stays pending" (k1.isEmpty && d.pending == [0x1b])
  let (_, k2) := d.feed ByteArray.empty
  check r "input: a pending Esc becomes the Esc key on timeout" (k2 == #[.esc])
  let (d, k3) := ({} : Input.Decoder).feed "\x1b[200~x\ny".toUTF8
  let (_, k4) := d.feed "\x1b[201~z".toUTF8
  check r "input: a bracketed paste arriving in chunks is one paste"
      (k3.isEmpty && k4 == #[.paste "x\ny", .char 'z'])
  -- a read timeout inside a paste (the writer paused): the paste stays open, so its rest is pasted,
  -- not typed; it is delivered after `pasteQuietMs` of silence; outside a paste a timeout flushes
  let (pd1, pe1) := ({} : Input.Decoder).feedEvents "\x1b[200~x\ny".toUTF8
  let (pd2, pe2) := pd1.timeout 60
  let (_, pe3) := pd2.feedEvents "z \\alpha (\x1b[201~a".toUTF8
  check r "a paste that pauses for a read timeout stays one paste (its rest is not typed)"
    (pe1.isEmpty && pe2.isEmpty && pd2.paste?.isSome &&
      pe3 == #[.key (.paste "x\nyz \\alpha ("), .key (.char 'a')])
  let (pd4, pe4) := pd1.timeout Input.pasteQuietMs
  check r "a paste silent for pasteQuietMs is delivered and ends"
    (pe4 == #[.key (.paste "x\ny")] && pd4.paste?.isNone && Input.pasteQuietMs == 5000)
  check r "a read timeout outside a paste flushes a bare Esc"
    (((({} : Input.Decoder).feedEvents "\x1b".toUTF8).1.timeout 60).2 == #[InputEvent.key .esc])
  -- events with modifiers, SGR mouse, focus, Alt; the key view is unchanged
  let evs (t : String) : Array InputEvent := (({} : Input.Decoder).feedEvents t.toUTF8).2
  check r "input: Shift-Up decodes to Up in the key view" (Input.decodeString "\x1b[1;2A" == #[.up])
  check r "input: Shift-Up decodes to Up with the shift flag"
      (evs "\x1b[1;2A" == #[.key .up { shift := true }])
  check r "input: Ctrl-End decodes with the ctrl flag"
      (evs "\x1b[1;5F" == #[.key .endKey { ctrl := true }])
  check r "input: an SGR mouse press decodes with zero-based cells" (evs "\x1b[<0;10;5M" ==
    #[.mouse { kind := .press, button := .left, col := 9, row := 4 }])
  check r "input: an SGR mouse drag decodes" (evs "\x1b[<32;11;5M" ==
    #[.mouse { kind := .drag, button := .left, col := 10, row := 4 }])
  check r "input: an SGR wheel up decodes"
    (evs "\x1b[<64;1;1M" == #[.mouse { kind := .wheelUp, col := 0, row := 0 }])
  check r "input: an SGR wheel down decodes"
    (evs "\x1b[<65;1;1M" == #[.mouse { kind := .wheelDown, col := 0, row := 0 }])
  check r "input: a mouse release decodes with the ctrl flag" (evs "\x1b[<16;3;3m" ==
    #[.mouse { kind := .release, button := .left, col := 2, row := 2, mods := { ctrl := true } }])
  check r "mouse key view empty" (Input.decodeString "\x1b[<0;10;5Ma" == #[.char 'a'])
  check r "input: Shift-Tab decodes with the shift flag"
      (evs "\x1b[Z" == #[.key .tab { shift := true }])
  check r "input: an Esc prefix decodes as the Alt flag"
      (evs "\x1bx" == #[.key (.char 'x') { alt := true }] &&
    Input.decodeString "\x1bx" == #[.char 'x'])
  check r "input: focus in and out reports decode"
      (evs "\x1b[I\x1b[O" == #[.focus true, .focus false])
  check r "input: Ctrl-Delete decodes with the ctrl flag"
      (evs "\x1b[3;5~" == #[.key .delete { ctrl := true }])
  let (dm, km) := ({} : Input.Decoder).feedEvents "\x1b[<0;1".toUTF8
  let (_, km2) := dm.feedEvents ";1M".toUTF8
  check r "input: a mouse report split across chunks decodes once complete"
    (km.isEmpty && km2 == #[.mouse { kind := .press, button := .left, col := 0, row := 0 }])
  check r "text: base64 encodes the RFC test vectors"
      (Base64.encode "".toUTF8 == "" && Base64.encode "f".toUTF8 == "Zg==" &&
    Base64.encode "fo".toUTF8 == "Zm8=" && Base64.encode "foo".toUTF8 == "Zm9v" &&
    Base64.encode "foobar".toUTF8 == "Zm9vYmFy" && Base64.encode "é".toUTF8 == "w6k=")
  check r "ansi: the OSC 52 copy and OSC 2 title sequences"
    (Ansi.osc52 "hi" == "\x1b]52;c;aGk=\x07" && Ansi.osc2 "a\x07b" == "\x1b]2;a\u2407b\x07")
  -- the event reducer
  let sd0 := typeStr s0 "x"
  let (sc1, cc1) := update sd0 .closeRequest
  check r "close on dirty asks" (sc1.mode == .confirmQuit && !cc1.contains .quit)
  let (sc2, cc2) := update sc1 .closeRequest
  check r "quit: a second close request does not answer the quit question"
    (!cc2.contains .quit && sc2.mode == .confirmQuit)
  check r "close on clean quits" ((update s0 .closeRequest).2 == #[.quit])
  let (sr, cr) := update { sd0 with message := "m" } (.resize 100 30)
  check r "update: a resize event changes the size and keeps the message"
      (sr.cols == 100 && sr.rows == 30 && cr == #[.redraw] && sr.message == "m")
  let (st1, ct1) := update { sd0 with message := "m" } (.tick 1234)
  check r "update: a tick sets the clock and keeps the message"
      (st1.nowMs == 1234 && ct1.isEmpty && st1.message == "m")
  check r "update: Shift-Tab inserts nothing"
    ((update s0 (.key .tab { shift := true })).1.buf.lines == #[""])
  check r "update: Shift-Left moves the cursor"
    ((update (typeStr s0 "ab") (.key .left { shift := true })).1.buf.cur.col == 1)
  check r "update: a Ctrl-End event goes to the last line"
      ((update big (.key .endKey { ctrl := true })).1.buf.cur.line == 99)
  let (sa, _) := update { sd0 with mode := .confirmQuit } (.key (.char 'y') { alt := true })
  check r "alt-char = esc then char" (sa.mode == .normal && sa.buf.lines == #["xy"])
  check r "update: a mouse press without a target changes nothing"
      ((update sd0 (.mouse { kind := .press, col := 1, row := 1 })).2.isEmpty)
  -- view: diagnostics styles
  let diags : Array Diag := #[
    { start := ⟨0, 9⟩, stop := ⟨0, 10⟩, severity := .error, message := "unknown y" },
    { start := ⟨1, 0⟩, stop := ⟨1, 2⟩, severity := .warning, message := "w" }]
  let sd : State := State.ofDoc
    { buf := Buffer.ofLines #["def x := y", "ok"], diagnostics := diags }
  let scr := render sd 80 24
  let c := scr.get 0 (State.textLeft + 9)
  check r "view: an error cell is red and underlined"
      (c.ch == 'y' && c.style.fg == Color.red && c.style.underline)
  check r "view: a cell without a diagnostic is plain" ((scr.get 0 State.textLeft).style == {})
  check r "view: a warning cell is yellow" ((scr.get 1 State.textLeft).style.fg == Color.yellow)
  check r "view: the gutter shows the error marker" ((scr.get 0 State.gutterWidth).ch == 'E')
  check r "view: the message line shows the error text"
      ((scr.rowText 22).startsWith "error: unknown y")
  check r "view: the status bar shows the file, position and engine"
    ((scr.rowText 23).startsWith "IDEiL  untitled.lean  Ln 1, Col 1  | engine: off")
  let su := sd.applyEngineUpdate { checkLabel := some "check: ok", goalsText := some #["⊢ True"] }
  check r "view: an engine update sets the check label and goals"
      (su.checkLabel == "check: ok" && su.goalsText == #["⊢ True"])
  -- stale diagnostics follow line inserts/joins and in-line edits
  let sh := (feed (sd.setBuf (sd.buf.setCursor ⟨0, 0⟩)) [.enter]).1
  check r "diagnostics: an inserted newline shifts them down"
    (sh.diagnostics[0]!.start == ⟨1, 9⟩ && sh.diagnostics[1]!.start == ⟨2, 0⟩)
  let sh := (feed sh [.backspace]).1
  check r "diagnostics: joining lines shifts them up"
      (sh.diagnostics[0]!.start == ⟨0, 9⟩ && sh.diagnostics[1]!.start == ⟨1, 0⟩)
  let sh := (feed (sd.setBuf (sd.buf.setCursor ⟨0, 4⟩)) [.char 'a', .char 'b']).1
  check r "diagnostics: typing in a line shifts them right"
      (sh.diagnostics[0]!.start == ⟨0, 11⟩ && sh.diagnostics[0]!.stop ==
    ⟨0, 12⟩)
  let sh := (feed (sd.setBuf (sd.buf.setCursor ⟨0, 10⟩)) [.delete]).1
  check r "diagnostics: deleting a line break moves them up" (sh.diagnostics[1]!.start == ⟨0, 10⟩)
  check r "engine: Ctrl-R restarts the engine" ((feed sd [.ctrl 'r']).2 == #[Cmd.restartEngine])
  check r "view: an info diagnostic has the marker I" (severityMarker .info == 'I')
  check r "view: wrapLine breaks long words with an indent"
      (wrapLine 10 "aaaa bbbb cccc" == #["aaaa bbbb", "    cccc"] &&
    wrapLine 8 "abcdefghij" == #["abcdefgh", "    ij"])
  -- diff: identical frames produce nothing, one change produces one run
  check r "screen: equal screens have an empty diff" (Screen.diff scr scr).isEmpty
  let scr2 := scr.set 5 10 { ch := 'Z' }
  check r "screen: one changed cell is one diff entry" ((Screen.diff scr scr2).size == 1)
  -- build output parsing, setup-file JSON, build panel keys
  let pl := Ideil.Project.parseLocation 0
  check r "build output: a Lake error line gives file, line and column"
      ((pl "error: Lakeproj/Bad.lean:6:8: Unknown identifier `x`").map
    (fun e => (e.file, e.line, e.col, e.isError)) == some ("Lakeproj/Bad.lean", 6, 8, true))
  check r "build output: a Lean error line gives file and line" ((pl "./A b/C.lean:12:0: error: \
      oops").isNone &&
    (pl "/abs/C.lean:12:0: error: oops").map (·.line) == some 12)
  check r "build output: a warning line is not an error"
      ((pl "warning: X.lean:1:2: unused").map (·.isError) == some false)
  check r "build output: progress and summary lines are not locations" ((pl "✔ [2/5] Built \
      Lakeproj.A (168ms)").isNone &&
    (pl "error: build failed").isNone)
  let sf :=
    "info: \
    x\n{\"dynlibs\":[],\"importArts\":{\"Lakeproj.A\":\
    [[\"/p/.lake/build/lib/lean/Lakeproj/A.olean\"]]},\"name\":\"Lakeproj.B\"}"
  check r "build: the setup file JSON gives the search path"
      ((Ideil.Project.parseSetupFile sf).toOption.map (·.searchPath) ==
    some #[("/p/.lake/build/lib/lean" : System.FilePath)])
  check r "build: F7 requests a build" ((feed s0 [.fn 7]).2 == #[Cmd.build])
  -- the blueprint's `lake exe vbp build` output
  check r "blueprint: the build and serve arguments of the vbp command"
      (Ideil.Project.vbpArgs .blueprintServe ==
    #["exe", "vbp", "build", "--verbose", "--serve"] &&
    Ideil.Project.vbpArgs .blueprint == #["exe", "vbp", "build", "--verbose"])
  check r "blueprint: the preview URL and port are read from the output"
      (Ideil.Project.parsePreviewUrl? "Preview URL: http://127.0.0.1:8123/" ==
        some "http://127.0.0.1:8123/" &&
    Ideil.Project.previewPort? "http://127.0.0.1:8123/" == some 8123 && Ideil.Project.parsePreviewUrl? "Blueprint: finished x in 3ms" == none)
  check r "progress / vbp error"
    (Ideil.Project.isBlueprintProgress "Blueprint: starting html-multi build" &&
    (pl "error: blueprint/Chapter.lean:3:1: unknown label").map
      (fun e => (e.file, e.line, e.isError)) == some ("blueprint/Chapter.lean", 3, true))
  let ent : BuildEntry := { label := "B.lean:2:1", line := 2, col := 1, isError := true,
                            inOpenFile := true, outLine := 1 }
  let sb := ({ typeStr s0 "a" with rows := 24 } : State).applyEngineUpdate
    { build := some { lines := #["$ lake build", "error: B.lean:2:1: x"], entries := #[ent] } }
  let sb := (feed sb [.enter, .char 'b', .char 'c']).1
  check r "panel: showing the build panel shrinks the editor rows"
      (sb.build.visible && sb.editorRows == 22 - 8)
  let (sj, _) := feed (sb.setBuf (sb.buf.setCursor ⟨0, 0⟩)) [.ctrl 'e']
  check r "panel: Ctrl-E jumps to the first build entry"
      (sj.buf.cur == ⟨1, 1⟩ && sj.build.sel == some 0)
  let (sh, _) := feed sj [.esc]
  check r "panel: Esc hides the build panel" (!sh.build.visible && sh.editorRows == 22)
  -- CRLF, empty file, path shortening, redo cursor, narrow Ctrl-G
  check r "document: CRLF line endings are detected"
      (Document.detectCrlf "a\r\nb\r\n" && !Document.detectCrlf "a\nb\r\n" &&
    !Document.detectCrlf "one line")
  let crlfText := "def a := 1\r\ndef b := 2\r\n"
  let (cb, cnl) := Document.parse (Document.toLf crlfText)
  check r "document: CRLF text parses into lines" (cb.lines == #["def a := 1", "def b := 2"] && cnl)
  check r "document: CRLF text serialises back unchanged"
      (Document.encode cb cnl true == crlfText)
  check r "empty file stays empty"
    (Document.encode (Document.parse "").1 (Document.parse "").2 false == "")
  -- the end-of-line sequence: what decode gives, and what encode writes back
  let rt (raw : String) : Array String × Bool × Bool × String :=
    let x := Document.decode raw
    (x.buf.lines, x.finalNewline, x.crlf, Document.encode x.buf x.finalNewline x.crlf)
  check r "line endings: an LF file round-trips byte for byte"
    (rt "a\nb\n" == (#["a", "b"], true, false, "a\nb\n"))
  check r "line endings: a CRLF file round-trips byte for byte"
    (rt "a\r\nb\r\n" == (#["a", "b"], true, true, "a\r\nb\r\n"))
  check r "line endings: no final newline round-trips, LF and CRLF"
    (rt "a\nb" == (#["a", "b"], false, false, "a\nb") &&
      rt "a\r\nb" == (#["a", "b"], false, true, "a\r\nb"))
  check r "line endings: an empty file and a file of one line without an end are LF, unchanged"
    (rt "" == (#[""], false, false, "") && rt "x" == (#["x"], false, false, "x"))
  check r "line endings: a mixed file takes the sequence of most of its line ends, for every line"
    (rt "a\nb\r\nc\r\n" == (#["a", "b", "c"], true, true, "a\r\nb\r\nc\r\n") &&
      rt "a\r\nb\nc\n" == (#["a", "b", "c"], true, false, "a\nb\nc\n"))
  check r "line endings: one CRLF and one LF is LF (CRLF needs more than half)"
    (rt "a\r\nb\n" == (#["a", "b"], true, false, "a\nb\n"))
  check r "line endings: a lone CR is a line end and counts with CRLF, as in VS Code"
    (rt "a\rb\r" == (#["a", "b"], true, true, "a\r\nb\r\n") &&
      rt "a\rb\nc\n" == (#["a", "b", "c"], true, false, "a\nb\nc\n"))
  check r "line endings: the buffer of any file holds no CR"
    (["a\r\nb\rc\n", "\r", "\r\r\n", "x\r\n\r"].all fun t =>
      (rt t).1.all fun l => !l.contains '\r')
  check r "line endings: the counts of each kind"
    (Document.eolCounts "a\r\nb\nc\rd\r\n" == { lf := 1, crlf := 2, cr := 1 })
  check r "text: long paths are shortened from the left"
      (shortenPath "MyProj/Analysis/Normed.lean" 22 ==
    "…/Analysis/Normed.lean" &&
    shortenPath "short.lean" 20 == "short.lean")
  -- long check verdicts are cut to the verdict and shown in full once
  check r "status: the check label is compacted" (compactCheck "check: declined: use of sorryAx" ==
    "check: declined" &&
    compactCheck "check: con-leche ✓ 1279 (452 ms)" == "check: con-leche ✓" &&
    compactCheck "check: -" == "check: -")
  let sv := { s0 with message := "Saved a.lean (1 line)" }.applyEngineUpdate
    { checkLabel := some "check: declined: use of sorryAx" }
  check r "declined verdict replaces Saved" (sv.message == "check: declined: use of sorryAx" &&
    (s0.applyEngineUpdate { checkLabel := some "check: declined: x" }).message == s0.message)
  -- undo keeps steps within a line budget (the lines each step's change holds), the newest always
  let big : Buffer := { lines := Array.replicate 10 "x" }
  let whole : LineDiff := ⟨0, 0⟩  -- a change of all 10 lines
  let ub := (List.range 50).foldl (fun (u : Undo) _ => u.record big whole big.cur)
    { lineBudget := 100 }
  let u1 := ({ lineBudget := 5 } : Undo).record big whole big.cur
  check r "undo: the history is bounded by a line budget"
      (ub.past.length == 10 && u1.past.length == 1 &&
    ((List.range 1200).foldl (fun (u : Undo) _ => u.record s0.buf whole s0.buf.cur) {}).past.length
      == 1000)
  let su := (feed (typeStr s0 "abc") [.home, .ctrl 'z', .ctrl 'y']).1
  check r "redo cursor after edit" (su.buf.lines == #["abc"] && su.buf.cur == ⟨0, 3⟩)
  let sg := (feed { s0 with cols := 50, rows := 20 } [.fn 9]).1
  check r "infoview: a narrow window says the goals need more columns"
      ((sg.message.splitOn "57 columns").length == 2)
  -- layout
  let l80 := layout s0
  check r "layout: the regions of an 80x24 terminal"
      (l80.text == ⟨6, 0, 74, 22⟩ && l80.message.y == 22 && l80.status.y == 23 &&
    l80.tabBar.h == 0 && l80.gutter == ⟨0, 0, 6, 22⟩ && l80.infoview.w == 0 && l80.sidebar.w == 0 &&
    !l80.tooSmall && s0.editorRows == 22 && s0.textCols == 74)
  let sI := ({ cols := 100, rows := 30 } : State).setShowGoals true
  let l100 := layout sI
  check r "layout: the regions of a 100x30 terminal with the infoview"
      (l100.infoview.x == 60 && l100.infoview.w == 40 &&
    l100.text == ⟨6, 0, 54, 28⟩ && sI.goalsVisible && sI.editorCols == 60)
  check r "layout 50x20 collapses infoview"
    ((layout { sI with cols := 50, rows := 20 }).infoview.w == 0 &&
    -- at 57 columns the infoview yields to keep the editor 30 columns
    (layout { sI with cols := 57 }).infoview.w == 27 &&
      (layout { sI with cols := 56 }).infoview.w == 0 &&
    (layout { sI with cols := 80 }).infoview.w == 40)
  -- collapse order while shrinking: panel (rows < 12), sidebar (< 100 cols), infoview (< 57 cols)
  let sAll : State := { cols := 140, rows := 40, prefs := { sidebar := true, infoview := true },
                        build := { visible := true } }
  let vis (s : State) : Bool × Bool × Bool :=
    let l := layout s; (l.panel.h > 0, l.sidebar.w > 0, l.infoview.w > 0)
  check r "layout: panes collapse in order on a short terminal" (vis sAll == (true, true, true) &&
    vis { sAll with rows := 11 } == (false, true, true) &&
    vis { sAll with cols := 99, rows := 11 } == (false, false, true) &&
    vis { sAll with cols := 56, rows := 11 } == (false, false, false) &&
    vis { sAll with cols := 40, rows := 12 } == (true, false, false) &&
    (layout { sAll with cols := 40, rows := 12 }).text == ⟨6, 0, 34, 6⟩)
  let lA := layout sAll
  check r "layout: the regions with sidebar, infoview and panel"
      (lA.sidebar == ⟨0, 0, 28, 28⟩ && lA.text == ⟨34, 0, 66, 28⟩ &&
    lA.infoview == ⟨100, 0, 40, 28⟩ && lA.panel == ⟨28, 28, 112, 10⟩)
  let hit := lA.hit
  check r "layout: the pane under a cell is found"
      (hit 5 5 == some .sidebar && hit 27 5 == some .sidebarBorder &&
    hit 28 5 == some .gutter && hit 40 5 == some .text && hit 100 5 == some .infoBorder &&
    hit 110 5 == some .infoview && hit 50 28 == some .panelHeader && hit 50 30 == some .panel &&
    hit 0 38 == some .message && hit 0 39 == some .status && hit 140 0 == none &&
    (Layout.compute {} 80 24 2 {}).hit 10 0 == some .tabBar &&
    (Layout.compute {} 80 24 2 {}).text == ⟨6, 1, 74, 21⟩)
  check r "layout: a tiny terminal is reported as too small"
      ((layout { s0 with cols := 7 }).tooSmall &&
    (layout { s0 with rows := 2 }).tooSmall)
  let (sS, _) := s0.toggleSidebar
  check r "sidebar needs 100 columns" (sS.prefs.sidebar &&
    sS.message == "Sidebar needs at least 100 columns (now 80)" &&
    (State.toggleSidebar { s0 with cols := 120 }).1.message == "" &&
    (layout (State.toggleSidebar { s0 with cols := 120 }).1).sidebar.w == 28)
  -- colour
  check r "ansi: the SGR sequence of an italic RGB style"
      (Ansi.sgr { fg := .rgb 1 2 3, italic := true } ==
    "\x1b[0;3;38;2;1;2;3m" &&
    Ansi.sgr { fg := .idx 236, bg := .rgb 9 8 7 } == "\x1b[0;38;5;236;48;2;9;8;7m" &&
    Ansi.sgr { fg := Color.red, underline := true } == "\x1b[0;4;31m")
  check r "ansi: colours quantise to the 256-colour palette"
      (Ansi.quantize Ansi.Caps.c256 (.rgb 0 0 0) == Color.idx 16 &&
    Ansi.quantize Ansi.Caps.c256 (.rgb 255 255 255) == Color.idx 231 &&
    Ansi.quantize Ansi.Caps.c256 (.rgb 128 128 128) == Color.idx 244 &&
    Ansi.quantize Ansi.Caps.c256 (.idx 100) == Color.idx 100)
  let q16 := Ansi.quantize Ansi.Caps.c16 (.rgb 255 0 0)
  check r "ansi: colours quantise to the 16-colour palette"
      ((q16 == Color.std 1 || q16 == Color.bright 1) &&
    Ansi.quantize Ansi.Caps.c16 (.idx 9) == Color.bright 1 && Ansi.quantize Ansi.Caps.c16
      (.idx 16) == Color.std 0 &&
    Ansi.quantize Ansi.Caps.c16 Color.red == Color.red &&
    Ansi.sgr { fg := .rgb 255 0 0 } Ansi.Caps.c16 == "\x1b[0;91m")
  check r "ansi: the colour capability is read from the environment"
      (Ansi.Caps.ofEnv (some "16") (some "truecolor") none == Ansi.Caps.c16 &&
    Ansi.Caps.ofEnv none (some "truecolor") none == ({} : Ansi.Caps) &&
    Ansi.Caps.ofEnv none none (some "xterm-256color") == Ansi.Caps.c256 &&
    Ansi.Caps.ofEnv none none (some "xterm") == Ansi.Caps.c16 &&
    Ansi.Caps.ofEnv (some "256") (some "24bit") none == Ansi.Caps.c256)
  check r "ansi: a frame is written with the colour capability"
    (((Ansi.frame none ((Screen.blank 2 1).putStr 0 0 "x" { fg := .rgb 255 0 0 })
    Ansi.Caps.c16).splitOn
      "\x1b[0;91mx").length == 2)
  check r "theme: the dark theme's editor and diagnostic styles"
      (Theme.dark.editor == {} && (Theme.dark.diag .error).fg == Color.red &&
    Theme.dark.messageFg .error == Color.bright 1 && (Theme.dark.token .comment).italic)
  -- focus and panes
  let lines10 := (Array.range 10).map fun i => s!"{i}123456789abcdef"
  let sB : State := State.ofDoc { buf := Buffer.ofLines lines10 }
  check r "F6 alone stays in editor" ((feed sB [.fn 6]).1.focus == .editor)
  let sG := (feed sB [.fn 9]).1
  let (sG1, _) := feed sG [.fn 6]
  check r "focus: F6 moves the focus to the infoview and back"
      (sG1.focus == .infoview && (feed sG1 [.fn 6]).1.focus == .editor)
  let sGP := { sG with build := { visible := true } }
  check r "F6 cycles visible panes" ((feed sGP [.fn 6]).1.focus == .infoview &&
    (feed sGP [.fn 6, .fn 6]).1.focus == .panel && (feed sGP [.fn 6, .fn 6, .fn 6]).1.focus ==
      .editor &&
    (update sGP (.key (.fn 6) { shift := true })).1.focus == .panel &&
    (feed { sGP with cols := 50 } [.fn 6]).1.focus == .panel)
  let (sD, _) := feed sG1 [.down, .down]
  check r "pane keys do not move the cursor" (sD.buf.cur == ⟨0, 0⟩ && sD.focus == .infoview &&
    (feed sG1 [.char 'x']).1.buf.lines == lines10)
  let (sE, _) := feed sD [.esc, .down]
  check r "esc returns to editor" (sE.focus == .editor && sE.buf.cur == ⟨1, 0⟩)
  check r "hidden pane drops focus" ((feed sG1 [.fn 9]).1.focus == .editor)
  -- 60 plain goal lines (an external engine's pseudo-goal) under the title and the header
  let plain60 : UIGoal :=
    { type := "\n".intercalate ((List.range 60).map toString), goalPrefix := "" }
  let sW := sG.applyEngineUpdate { goals := some ({ goals := #[plain60] }, ⟨0, 0⟩) }
  let (sW1, cW) := update sW (.mouse { kind := .wheelDown, col := 60, row := 5 })
  check r "mouse: the wheel over the infoview scrolls it"
      (sW1.cur.info.scroll == 3 && sW1.buf.cur == sW.buf.cur &&
    sW1.scrollLine == 0 && cW.isEmpty &&
    (update sW1 (.mouse { kind := .wheelUp, col := 60, row := 5 })).1.cur.info.scroll == 0 &&
    ((render sW1 80 24).get 1 46).ch == '2' && ((render sW1 80 24).get 1 40).ch == '│')
  let sBig : State := State.ofDoc { buf := Buffer.ofLines ((Array.range 100).map toString) }
  check r "wheel over text scrolls"
    ((update sBig (.mouse { kind := .wheelDown, col := 10, row := 5 })).1.scrollLine == 3 &&
    (update sBig (.mouse { kind := .wheelDown, col := 10, row := 5 })).1.buf.cur == ⟨0, 0⟩)
  let (sP, _) := update sB (.mouse { kind := .press, button := .left, col := 10, row := 3 })
  check r "mouse: a click in the text places the cursor"
      (sP.buf.cur == ⟨3, 4⟩ && sP.focus == .editor &&
    (update sB (.mouse { kind := .press, button := .left, col := 70, row := 20 })).1.buf.cur ==
      ⟨9, 16⟩)
  check r "mouse: a click focuses the pane under it"
    ((update sG (.mouse { kind := .press, button := .left, col := 60, row := 3 })).1.focus ==
    .infoview)
  let (sDr, _) := update sG (.mouse { kind := .press, button := .left, col := 40, row := 3 })
  let (sDr, _) := update sDr (.mouse { kind := .drag, button := .left, col := 30, row := 3 })
  let (sDr, _) := update sDr (.mouse { kind := .release, button := .left, col := 30, row := 3 })
  check r "mouse: dragging the infoview border resizes it"
      (sDr.prefs.infoWidth == 50 && sDr.drag.isNone &&
    (layout sDr).infoview.x == 30)
  let sPn :=
    { sB with build := { visible := true, data := { lines := (Array.range 30).map toString } } }
  let (sPn1, _) := update sPn (.mouse { kind := .press, button := .left, col := 70, row := 14 })
  let (sPn2, _) := update sPn1 (.mouse { kind := .drag, button := .left, col := 70, row := 10 })
  check r "mouse: dragging the panel header resizes it"
      (sPn1.focus == .panel && (layout sPn2).panel.h == 12 &&
    sPn2.editorRows == 10)
  let (sPn3, _) := feed sPn1 [.pageUp]
  check r "panel: the build panel scrolls and follows the end"
      (sPn.build.firstLine 7 == 23 && sPn3.build.scroll == some 17 &&
    (feed sPn3 [.endKey]).1.build.scroll == none)
  -- overlays (`Overlay.prompt` is the shared dialog; LeanTests/DialogsMouse.lean has the full
  -- dialog checks)
  let dg : Dialog :=
    { title := "Go", body := #["Body line"],
      buttons := #[("A", .cancel), ("B", .cancel), ("C", .cancel)] }
  let sO := sB.openDialog dg
  let selOf (s : State) : Nat := match s.overlay with | some (.prompt d) => d.sel | _ => 99
  check r "dialog: the arrow keys move the button selection"
      (selOf (feed sO [.right, .right]).1 == 2 &&
    selOf (feed sO [.left]).1 == 2 &&
    selOf (feed sO [.tab, .tab, .tab]).1 == 0)
  check r "dialog: Esc and Enter close the dialog"
    ((feed sO [.esc]).1.overlay.isNone && (feed sO [.enter]).1.overlay.isNone &&
    (feed sO [.esc]).1.buf.lines == lines10 && (feed sO [.char 'x']).1.buf.lines == lines10)
  let rP := render sO 80 24
  let rc := dg.rect 80 24
  check r "dialog: the dialog is drawn with title and body"
      (((rP.rowText rc.y).splitOn " Go ").length == 2 &&
    ((rP.rowText (rc.y + 1)).splitOn "Body line").length == 2 && rP.cursor == none &&
    ((rP.rowText (Dialog.buttonRow rc)).splitOn "[A] [B] [C]").length == 2 &&
    (rP.get (Dialog.buttonRow rc) ((dg.buttonCells rc)[0]!.2.1)).style == Theme.dark.popupSel)
  -- wide characters
  check r "text: character widths of wide, narrow and combining characters"
      (charWidth '漢' == 2 && charWidth 'α' == 1 && charWidth '∀' == 1 &&
    charWidth (Char.ofNat 0x301) == 0 && charWidth '⊢' == 1 && charWidth 'ℕ' == 1 &&
    charWidth '⟨' == 1 && charWidth 'a' == 1 && charWidth 'テ' == 2 && charWidth '🙂' == 2 &&
    charWidth '가' == 2 && charWidth (Char.ofNat 0x20000) == 2 && charWidth
      (Char.ofNat 0x3FFFE) == 1)
  check r "text: display widths, prefix widths and columns at a width agree"
      ("-- 漢字 テスト".displayWidth == 14 &&
    prefixWidth "漢x" 1 == 2 && colAtWidth "漢x" 0 == 0 && colAtWidth "漢x" 1 == 0 &&
    colAtWidth "漢x" 2 == 1 && colAtWidth "漢x" 3 == 2 && colAtWidth "ab" 5 == 5)
  let wScr := (Screen.blank 6 1).putStr 0 0 "a漢b"
  check r "screen: a wide character takes two cells"
      ((wScr.get 0 0).ch == 'a' && (wScr.get 0 1).ch == '漢' &&
    !(wScr.get 0 1).cont &&
    (wScr.get 0 2).cont && (wScr.get 0 3).ch == 'b' && !(wScr.get 0 3).cont && wScr.rowText 0 ==
      "a漢b  ")
  let wEdge := (Screen.blank 3 1).putStr 0 0 ("ab漢" ++ String.singleton (Char.ofNat 0x301))
  check r "putStr wide at edge" (wEdge.rowText 0 == "ab " && !(wEdge.get 0 2).cont &&
    ((Screen.blank 4 1).putStr 0 0 ("e" ++ String.singleton (Char.ofNat 0x301) ++ "x")).rowText
      0 == "ex  ")
  let wOver := (wScr.set 0 2 { ch := 'z' }).set 0 3 { ch := 'q' }
  check r "set over half a wide glyph" (wOver.rowText 0 == "a zq  " && !(wOver.get 0 2).cont &&
    ((wScr.set 0 1 { ch := 'y' }).rowText 0 == "ay b  "))
  let sWide : State := State.ofDoc { buf := (Buffer.ofLines #["漢x"]).setCursor ⟨0, 1⟩ } 80 24
  let rW := render sWide 80 24
  check r "wide line render and cursor" (rW.cursor == some (0, State.textLeft + 2) &&
    (rW.get 0 State.textLeft).ch == '漢' && (rW.get 0 (State.textLeft + 1)).cont &&
    (rW.get 0 (State.textLeft + 2)).ch == 'x')
  let outW := Ansi.frame none rW
  check r "ansi wide no filler" ((outW.splitOn "漢x").length == 2)
  let sWideD : State := sWide.setDiagnostics
    #[{ start := ⟨0, 0⟩, stop := ⟨0, 1⟩, severity := .error, message := "e" }]
  let rWD := render sWideD 80 24
  check r "wide underline both cells" ((rWD.get 0 State.textLeft).style.underline &&
    (rWD.get 0 (State.textLeft + 1)).style.underline &&
      !(rWD.get 0 (State.textLeft + 2)).style.underline)
  -- horizontal scroll counts cells: 60 wide chars = 120 cells, cursor at the end
  let longW := String.ofList (List.replicate 60 '漢')
  let sLW := (State.ofDoc { buf := (Buffer.ofLines #[longW]).setCursor ⟨0, 60⟩ } 80
    24).ensureVisible
  let tw := sLW.textCols
  let rLW := render sLW 80 24
  check r "scroll: ensureVisible counts display cells"
      (prefixWidth (String.ofList ((longW.toList.drop sLW.scrollCol)))
    60 < tw &&
    rLW.cursor.isSome && ((rLW.cursor.map (·.2)).getD 0) < State.textLeft + tw)
  let sAscii :=
    (State.ofDoc
    { buf := (Buffer.ofLines #[String.ofList (List.replicate 100 'a')]).setCursor ⟨0, 100⟩ } 80
    24).ensureVisible
  check r "scroll: ensureVisible on ASCII text scrolls by columns"
      (sAscii.scrollCol == 100 + 1 - sAscii.textCols)
  let sClick :=
    (update sWide
    (.mouse { kind := .press, button := .left, col := State.textLeft + 1, row := 0 })).1
  let sClick2 :=
    (update sWide
    (.mouse { kind := .press, button := .left, col := State.textLeft + 2, row := 0 })).1
  check r "click on wide glyph" (sClick.buf.cur.col == 0 && sClick2.buf.cur.col == 1)

/-- A 2 MB (40,000-line) bracketed paste in 4 KB chunks, decoded, applied and rendered in under a
second (a timing unit: the `unit-timing` stage runs it under the timing lock). -/
def pasteTiming (r : IO.Ref Result) : IO Unit := do
  let bigPaste := String.join
    ((List.range 40000).map fun i => s!"def p{i} := {i} -- padding padding padding\n")
  let bytes := ("\x1b[200~" ++ bigPaste ++ "\x1b[201~").toUTF8
  let (pevs, decode) ← LeanTests.Support.timeOf do
    let mut pd : Input.Decoder := {}
    let mut pevs : Array Event := #[]
    for i in [0:(bytes.size + 4095) / 4096] do
      let (d', es) := pd.feedEvents (bytes.extract (i * 4096) ((i + 1) * 4096))
      pd := d'; pevs := pevs ++ es.map Event.ofInput
    return pevs
  let ((ps, lines), apply) ← LeanTests.Support.timeOfPure fun _ =>
    let ps := pevs.foldl (fun s e => (update s e).1) ({ cols := 100, rows := 24 } : State)
    (ps, ps.buf.lines.size)
  let (scr, draw) ← LeanTests.Support.timeOfPure fun _ => render ps 100 24
  let ok := pevs.size == 1 && lines == 40001 && scr.rows == 24
  let parts := note!"decode {decode.msText} ms, apply {apply.msText} ms, render {draw.msText} ms"
  LeanTests.Support.say note!"2 MB paste: {parts}"
  LeanTests.Support.boundCheck (boundsOf r) "2 MB paste < 1 s" (decode + apply + draw)
    (.ofMs 1000) parts (strict := true)
  check r "2 MB paste: one event, 40,001 lines, 24 rows drawn" ok

/-- The theme data's checks (`ThemeTests.run` counts its own pair), added to `r`. -/
def themeTests (r : IO.Ref Result) : IO Unit := do
  let (tp, tf) ← ThemeTests.run
  r.modify fun x => { x with passed := x.passed + tp, failed := x.failed + tf }

/-- The highlighting and decoration checks (`HighlightTests.run` counts a pair), added to `r`. -/
def highlightTests (r : IO.Ref Result) : IO Unit := do
  let hr ← IO.mkRef ((0, 0) : Nat × Nat)
  HighlightTests.run hr
  let (hp, hf) ← hr.get
  r.modify fun x => { x with passed := x.passed + hp, failed := x.failed + hf }

/-- The checks of the test programs' command line (`LeanTests.ProgramArgs`). -/
def programArgsTests (r : IO.Ref Result) : IO Unit :=
  LeanTests.ProgramArgs.run (boundsOf r)

/-- What the unit test program can run. -/
def program : LeanTests.Support.Program where
  name := "ideil-test"
  env := [
    ⟨"IDEIL_TEST_UNITS=NAME,…", "the units with these names (lines of `main`)"⟩,
    ⟨"IDEIL_TEST_SHARD=K/N", "one shard of the units, or the timing units (`timing`)"⟩
  ]

/-- Runs every unit test group and prints the totals; the exit code is 1 on any failure. Each line
`f … r` below is a test unit (`LeanTests/Support/Units.lean`): `IDEIL_TEST_SHARD=1/1` runs the
untimed ones (the `unit` stage of `scripts/qa.sh`), `IDEIL_TEST_SHARD=timing` the timing units one
after the other under the timing lock (the `unit-timing` stage); `--all` runs them all in order. A
start without a selection is refused (`LeanTests/Support/Args.lean`). -/
def main (args : List String) : IO UInt32 := LeanTests.Support.withScratch <| units% do
  -- run as `LeanTests.SpawnHygiene`'s probe: that check's part, nothing else
  if let some code ← LeanTests.SpawnHygiene.probe? then return code
  if let some code ← LeanTests.Support.argsAnswered? program args then return code
  let selected := (← LeanTests.Support.unitPick) != .all
  if let some code ← LeanTests.Support.nothingAsked? program args selected then return code
  let r ← IO.mkRef ({} : Result)
  disableHomeFiles  -- never the user's ~/.config/ideil-cad/ files (Support.Check)
  programArgsTests r
  coreChecks r
  pasteTiming r  -- a timing unit
  lexTests r
  lexTiming r  -- a timing unit
  abbrevTests r
  abbrevTiming r  -- a timing unit
  multiDocTests r
  p1Tests r
  p4Tests r
  p2bTests r
  InfoviewTests.run r
  InfoviewMouseTests.run r
  GoalHoverTests.run r
  ContextMenuTests.run r
  p6Tests r
  p7Tests r
  f1bTests r
  e1bTests r
  u4Tests r
  VtT.run r
  VtT.timing r  -- a timing unit
  EncodeT.run r
  themeTests r  -- theme data
  TermT.run r
  SearchT.run r
  GitT.run r
  DiffT.run r
  ThemeEdT.run r
  CodeActionsT.run r
  ChromeT.run r
  highlightTests r  -- highlighting and decorations
  HighlightTests.timing r  -- a timing unit
  -- last: fork()ing children leaves the parent's pages copy-on-write for a while, which
  -- slowed the 50k-line first-frame timing above by ~15 ms
  LeanTests.SpawnHygiene.run r  -- what spawned children get (probes of this executable)
  PtyT.run r
  let res ← r.get
  let failed := res.failed + (← LeanTests.Support.unitErrors.get)  -- the units that threw
  IO.println s!"unit: {res.passed} passed, {failed} failed{← notComparableNote}"
  return if failed == 0 then 0 else 1
