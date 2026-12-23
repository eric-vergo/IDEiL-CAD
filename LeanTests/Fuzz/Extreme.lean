/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Lang.Lex
import Ideil.Lang.MathScan
import Ideil.Lang.TexUnicode
import Ideil.UI.Markdown
import Ideil.Core.Regex
import Ideil.Project.Ignore
import Ideil.Term.Vt
import Ideil.Term.Input
import Ideil.Edit.Diff
import Ideil.Engine.Protocol
import Ideil.Project.ThemeImport
import Ideil.Project.CodeSiteTex
import Ideil.Lang.Toml
import Ideil.Project.Serve
import Ideil.UI.TexMath
import Ideil.Core.PathFill
import Ideil.UI.View
import Ideil.UI.Update
import LeanTests.Fuzz.Harness
import LeanTests.Support.Timing
import Ideil.UI.Panel
import Ideil.UI.Search
import CadView.Scene

/-!
# Extreme inputs

Inputs too large for the random targets, each run once and timed: deep nesting (a recursive
parser's stack), long runs of one delimiter (a quadratic scan), many parameters, many stars.
A case fails when it panics or takes longer than its limit; a stack overflow ends the process,
which fails the stage too. The limits are far above the times measured on an idle machine, so
that a loaded machine does not fail them; they catch a parser that has turned quadratic or
exponential, not one that got a little slower. The cases of linear tokenizers use `strictMs`, with
inputs sized so that the quadratic scan they replaced takes many times that limit.
-/

namespace LeanTests.Fuzz.Extreme

open Ideil
open LeanTests.Fuzz

/-- `s` repeated `n` times. -/
private def rep (s : String) (n : Nat) : String := String.join (List.replicate n s)

/-- The limit (ms) of the cases that tell a linear tokenizer from a quadratic one. The linear
versions took 0 to 33 ms on a busy machine (load average 13 to 18) and at most 110 ms inside the
gate (load average 30); the quadratic scans they replaced took seconds on inputs of these sizes
(20,000 `[`: 7 s, 20,000 `<a`: 14 s, 50,000 nested `\frac{`: 8 s). One second keeps a ninefold
margin above the loaded run and sits well below the quadratic times. -/
private def strictMs : Nat := 1000

/-- One extreme input: its name, the limit in ms, and the work (its result's size, so the
work is not skipped). -/
private structure Case where
  /-- What is fed to what. -/
  name : String
  /-- The longest it may take (ms). -/
  limitMs : Nat := 5000
  /-- A known open defect: over the limit, the case is
  reported and not failed; within it, the run says that it passes now. -/
  knownOpen : Option String := none
  /-- The work. -/
  run : Unit → Nat

/-- Formula `tex` laid out, made into ops at 14 points and 2x, placed in a 1440 × 900 point window
(its masks cut to it, `TexMath.fitShown`) and every mask that is filled at all filled: the bytes
filled (0 for a rejected formula). -/
private def fillFormula (tex : String) (display : Bool) : Nat :=
  match UI.TexMath.layout tex display with
  | .error _ => 0
  | .ok l =>
    let z := l.at 1694 200
    let (_, ms) := UI.TexMath.fitShown z.ops z.masks 200 (0, 0, 2880, 1800)
    ms.foldl (init := 0) fun n m =>
      if !UI.TexMath.fillable m then n else
      match Core.PathFill.parseViewBox m.viewBox with
      | some (minX, minY, vbW, vbH) =>
        let v : Core.PathFill.Viewport :=
          { minX, minY, vbW, vbH, x := m.vx, y := m.vy, w := m.vw, h := m.vh, aspect := m.aspect,
            mirror := m.mirror }
        n + ((Core.PathFill.fill m.data v m.w m.h).map (·.size)).getD 0
      | none => n

/-- The length of the very long line of the long-line cases: twenty million codepoints, where a
pass over the whole line in a frame (the editor's frames before they were bounded by what is
shown) takes seconds. -/
private def longN : Nat := 20000000

/-- A line of `longN` codepoints: `a`s with `(` at its middle and `)` 10 codepoints after it. -/
private def longLine : String :=
  let half := longN / 2
  ("".pushn 'a' half).push '(' |>.pushn 'a' 9 |>.push ')' |>.pushn 'a' (longN - half - 11)

/-- A terminal state (120 × 30 cells) on a Lean tab whose first line is `longLine`, the caret at
`p`, scrolled `sc` columns sideways, its frame data prepared. -/
private def longState (p : Core.Pos) (sc : Nat := 0) : UI.State :=
  let d : UI.EditorDoc :=
    ({ buf := (Core.Buffer.ofLines #[longLine, "short"]).setCursor p,
       doc := { path := "/w/long.lean" } } : UI.EditorDoc).withLang
  (({ docs := #[d], cols := 120, rows := 30 } : UI.State).setScroll 0 sc).prepareFrame

/-- The long-line cases: every pass a frame or a key makes over a shown line, on `longLine`, each
bounded by what is shown (`Core.Text.renderLimit`, `Core.Text.tokenLimit`). -/
private def longCases : List Case := [
  { name := "editor: frames (cells) showing a 20,000,000-codepoint line, its start and its end",
    limitMs := strictMs, run := fun _ =>
      let a := longState ⟨0, 3⟩
      let b := longState ⟨0, longN⟩ (Core.Text.renderLimit - 40)
      (UI.render a 120 30).cells.size + (UI.render b 120 30).cells.size },
  { name := "editor: End, Down and a typed character elsewhere with it on screen",
    limitMs := strictMs, run := fun _ =>
      let s := longState ⟨0, 3⟩
      let s := (UI.State.update s (.key .endKey {})).1.prepareFrame
      let s := (UI.State.update s (.key .down {})).1.prepareFrame
      let s := (UI.State.update s (.key (.char 'x') {})).1.prepareFrame
      s.buf.cur.col + (UI.render s 120 30).cells.size },
  { name := "display map: the line mapped, its end placed after the marker, a click after it",
    limitMs := strictMs, run := fun _ =>
      let m := UI.LineMap.identity 0 longLine 0
      m.toDisplay longN + m.toBuffer (m.cells + 2) + m.cells },
  { name := "scroll clamp: 40 lines of 20,000,000 codepoints", limitMs := strictMs,
    run := fun _ =>
      (List.replicate 40 longLine).foldl (fun k l => max k (UI.State.fitFrom l 80)) 0 },
  { name := "horizontal wheel: 400 steps right over the line", limitMs := strictMs,
    run := fun _ => Id.run do
      let mut s := longState ⟨0, 0⟩
      for _ in [0:400] do s := s.hscrollBy 50
      return s.scrollCol },
  { name := "brackets: the pair at the middle of the line", limitMs := strictMs, run := fun _ =>
      ((Edit.Brackets.matchAt #[longLine] (fun _ => .normal) ⟨0, longN / 2 + 1⟩).map
        (·.2.col)).getD 0 },
  { name := "indent guides: a blank line of 20,000,000 spaces and one indented that far",
    limitMs := strictMs, run := fun _ =>
      let sp := "".pushn ' ' longN
      let b := Core.Buffer.ofLines #[sp, sp ++ "x", "x"]
      UI.Chrome.indentOf b 0 + UI.Chrome.indentOf b 1 },
  { name := "words and the completion prefix at the line's middle and end", limitMs := strictMs,
    run := fun _ =>
      let b := Core.Buffer.ofLines #[longLine]
      (b.wordAt ⟨0, longN / 2⟩).2 + ((b.identWordAt? ⟨0, longN - 1⟩).map (·.1)).getD 0 +
        (UI.Completion.prefixStartAt b ⟨0, longN⟩).col },
  { name := "lexers: the line in every language", limitMs := strictMs, run := fun _ =>
      (Lang.Lex.scanLine .normal longLine).1.size +
      (Lang.MarkdownLex.scanLine .text longLine).1.size +
      (Lang.TomlLex.scanLine .normal longLine).1.size +
      (Lang.YamlLex.scanLine .normal longLine).1.size +
      (Lang.PythonLex.scanLine .normal longLine).1.size +
      (Lang.ShellLex.scanLine .normal longLine).1.size +
      (Lang.JsonLex.scanLine .normal longLine).1.size +
      (Lang.MathScan.scanLines .markdown #[longLine]).size },
  { name := "quoting panes: a Search row, a Problems row, an infoview message, a hover",
    limitMs := strictMs, run := fun _ =>
      let h : UI.SearchHit := { path := "/w/long.lean", pos := ⟨0, longN / 2⟩, len := 1,
                                text := longLine }
      let d : UI.Diag := { start := ⟨0, 0⟩, stop := ⟨0, 1⟩, severity := .error,
                           message := longLine }
      let p : UI.Problem := { severity := .error, path := "/w/long.lean", label := "long.lean",
                              pos := ⟨0, 0⟩, message := longLine }
      (UI.Search.row "/w" h).1.length + p.row.length +
        (UI.Infoview.messageLines UI.Theme.dark d).size +
        (UI.Hover.layoutAll { signature := longLine, doc := "" }).1.size }]

/-- The TOML reader (`Ideil.Lang.Toml.read?`, which reads a project's `lakefile.toml` once the
project is trusted) on documents at and over its limits (`maxKeyParts`, `maxKeys`, `maxDepth`):
each is read or refused in time linear in its length. At a load average of 21 the reader took at
most 20 ms of CPU time on each, but 220 ms on the 9,999 keys of 64 parts (2.5 MB of text). A
reader that built each key's parts by appending to a list, found a table's key by a scan of its
pairs and copied the map of declared keys at each header took 11.2 s on the key of 32,000 parts,
1.08 s on the keys of 64 parts and 0.62 s on 10,000 keys or headers. -/
private def tomlCases : List Case :=
  let toml (t : String) : Nat := ((Ideil.Lang.Toml.read? t).map (·.size)).getD 0
  let parts (n : Nat) : String := ".".intercalate ((List.range n).map fun i => s!"k{i}")
  [{ name := "lakefile.toml: a key of 32,000 dotted parts", limitMs := strictMs,
     run := fun _ => toml (".".intercalate (List.replicate 32000 "a") ++ " = 1\n") },
   { name := "lakefile.toml: 10,000 keys of the root", limitMs := strictMs,
     run := fun _ => toml (String.join ((List.range 10000).map fun i => s!"k{i} = 1\n")) },
   { name := "lakefile.toml: 9,999 keys of 64 parts that share their first 63", limitMs := strictMs,
     run := fun _ =>
       let pre := parts 63
       toml (String.join ((List.range 9999).map fun i => s!"{pre}.x{i} = 1\n")) },
   { name := "lakefile.toml: 10,000 table headers", limitMs := strictMs,
     run := fun _ => toml (String.join ((List.range 10000).map fun i => s!"[t{i}]\n")) },
   { name := "lakefile.toml: 5,000 array tables with a key each", limitMs := strictMs,
     run := fun _ => toml (rep "[[a]]\nb = 1\n" 5000) },
   { name := "lakefile.toml: an inline table of 9,999 keys", limitMs := strictMs,
     run := fun _ =>
       let pairs := ", ".intercalate ((List.range 9999).map fun i => s!"k{i} = 1")
       toml ("t = { " ++ pairs ++ " }\n") },
   { name := "lakefile.toml: arrays nested 100,000 deep", limitMs := strictMs,
     run := fun _ => toml ("a = " ++ rep "[" 100000 ++ rep "]" 100000 ++ "\n") }]

/-- The size of the scene that `CadView.Scene.decode` reads back, under `caps`, from the encoding of
`s`; a refusal panics, which fails the case. -/
private def sceneBack (s : CadView.Scene) (caps : CadView.Scene.Caps := {}) : Nat :=
  match CadView.Scene.decode s.encode caps with
  | .ok t => t.vertices.size + t.faces.size + t.edges.size
  | .error e => panic! s!"the scene was refused: {e.text}"

/-- The count of faces, and of edges, in the cases of the identifier checks: 2^18, four times the
caps of the format, which the cases raise to it. -/
private def manyParts : Nat := 262144

/-- The CAD scene decoder at its caps: each of the first five cases builds the largest scene that
one cap allows, encodes it and decodes it, and fails when the decoder turns quadratic in the
bytes. The last two hold `manyParts` faces or edges without tags under raised caps, so the check of
their identifiers dominates. Measured on an idle machine, building and encoding included: 180 to
390 ms for each of the first four cases, 130 and 230 ms for the last two. A quadratic check of the
identifiers (each compared with those before it) took 58 s on each of the last two, and 3.9 s on
the cases of 65,536 faces or edges, which is under their limit: only the last two catch it. -/
private def sceneCases : List Case := [
  { name := "scene decoder: 65,536 faces with tags of 256 bytes", run := fun _ =>
      let tags := #["".pushn 't' CadView.Scene.maxTagBytes]
      sceneBack { faces := (Array.range CadView.Scene.maxFaces).map fun i =>
        { id := i.toUInt32, tags } } },
  { name := "scene decoder: 65,536 faces with 32 tags each", run := fun _ =>
      let tags := Array.replicate CadView.Scene.maxFaceTags "t"
      sceneBack { faces := (Array.range CadView.Scene.maxFaces).map fun i =>
        { id := i.toUInt32, tags } } },
  { name := "scene decoder: 65,536 edges of four faces each", run := fun _ =>
      let faces := (Array.range CadView.Scene.maxEdgeFaces).map (·.toUInt32)
      sceneBack
        { faces := faces.map fun id => { id }
          edges := (Array.range CadView.Scene.maxEdges).map fun i =>
            { id := i.toUInt32, faces, points := ⟨Array.replicate 6 0⟩ } } },
  { name := "scene decoder: 2^20 vertices", run := fun _ =>
      sceneBack { vertices := ⟨Array.replicate (6 * CadView.Scene.maxVertices) 0⟩ } },
  { name := "scene decoder: one face of 2^21 triangles", run := fun _ =>
      let triangles := Array.replicate (3 * CadView.Scene.maxTriangles) (0 : UInt32)
      let face : CadView.Scene.Face := { id := 0, triangles }
      sceneBack { vertices := ⟨Array.replicate 6 0⟩, faces := #[face] } },
  { name := "scene decoder: 262,144 faces without tags, the cap of faces raised to that",
    run := fun _ =>
      sceneBack { faces := (Array.range manyParts).map fun i => { id := i.toUInt32 } }
        { faces := manyParts } },
  { name := "scene decoder: 262,144 edges without tags, the cap of edges raised to that",
    run := fun _ =>
      sceneBack { edges := (Array.range manyParts).map fun i =>
        { id := i.toUInt32, points := ⟨Array.replicate 6 0⟩ } } { edges := manyParts } }]

/-- The cases. -/
private def cases : List Case := longCases ++ tomlCases ++ sceneCases ++ [
  { name := "Lean lexer: 100,000 nested `/-`", run := fun _ =>
      (Lang.Lex.scanLine .normal (rep "/-" 100000)).1.size },
  { name := "Lean lexer: a 1 MB string literal line", run := fun _ =>
      (Lang.Lex.scanLine .normal ("\"" ++ rep "a\\\"" 300000)).1.size },
  -- a line of `Core.Text.tokenLimit` codepoints or more is not scanned: the longest one that is
  { name := "Lean lexer: a string literal line of 19,999 codepoints", run := fun _ =>
      (Lang.Lex.scanLine .normal ("\"" ++ rep "a\\\"" 6666 ++ "a")).1.size },
  { name := "math scanner: 100,000 `$`", run := fun _ =>
      (Lang.MathScan.scanLines .markdown #[rep "$" 100000]).size },
  { name := "math scanner: 20,000 lines of `$$`", run := fun _ =>
      (Lang.MathScan.scanLines .markdown (Array.replicate 20000 "$$")).size },
  { name := "TeX approximation: 100,000 nested braces", run := fun _ =>
      (Lang.TexUnicode.approx (rep "{" 100000 ++ "x" ++ rep "}" 100000)).length },
  { name := "TeX approximation: 50,000 nested `\\frac{`", limitMs := strictMs,
    run := fun _ =>
      (Lang.TexUnicode.approx (rep "\\frac{" 50000)).length },
  -- what looking at a formula may cost (each index and command argument a nesting level)
  { name := "TeX approximation: 50,000 nested `\\sqrt[` indices", limitMs := strictMs,
    run := fun _ =>
      (Lang.TexUnicode.approx (rep "\\sqrt[" 50000 ++ "x" ++ rep "]{y}" 50000)).length },
  { name := "TeX approximation: 100,000 nested `\\sqrt` and `\\frac` without braces",
    limitMs := strictMs, run := fun _ =>
      (Lang.TexUnicode.approx (rep "\\sqrt\\frac" 50000 ++ "x")).length },
  { name := "LeAnTeX: `\\sqrt{\\hspace{100000em}}` and `\\left(\\rule{1pt}{100000em}\\right)` \
      laid out at 2x, their masks cut to the window and filled",
    run := fun _ => fillFormula "\\sqrt{\\hspace{100000em}}" false +
      fillFormula "\\left(\\rule{1pt}{100000em}\\right)" true },
  { name := "LeAnTeX: a surd over 1,000 em and delimiters around 1,000 em of rows, cut and filled",
    run := fun _ => fillFormula ("\\sqrt{" ++ rep "\\hspace{100em}" 9 ++ "}") false +
      fillFormula ("\\left(\\begin{matrix}" ++ rep "\\rule{1pt}{90em}\\\\" 10 ++
        "\\end{matrix}\\right)") true },
  { name := "LeAnTeX: formulas past the limits rejected (1,100 em wide, 270,000 glyphs)",
    run := fun _ =>
      let wide := "\\def\\a{\\hspace{100em}}\\def\\b{" ++ rep "\\a" 11 ++ "}\\b"
      let bomb := "\\def\\a{" ++ rep "x" 300 ++ "}\\def\\b{" ++ rep "\\a" 30 ++
        "}\\def\\c{" ++ rep "\\b" 30 ++ "}\\c"
      fillFormula wide false + fillFormula bomb false },
  { name := "Markdown: 100,000 nested `>`", run := fun _ =>
      (UI.Markdown.parse #[rep ">" 100000 ++ " x"]).size },
  { name := "Markdown: 2,000 list levels", run := fun _ =>
      (UI.Markdown.parse ((Array.range 2000).map fun i => rep " " i ++ "- x")).size },
  { name := "Markdown: 100,000 `*`, `_` and backticks inline", run := fun _ =>
      (UI.Markdown.parse #[rep "*_`a" 25000]).size },
  { name := "Markdown: 20,000 `[` inline", limitMs := strictMs,
    run := fun _ => (UI.Markdown.parse #[rep "[" 20000]).size },
  { name := "Markdown: 20,000 `<a` inline", limitMs := strictMs,
    run := fun _ => (UI.Markdown.parse #[rep "<a" 20000]).size },
  -- the editor's highlighting of the same lines, which runs on every edit of the line
  { name := "Markdown highlighting: 100,000 `[`, `![`, `<a` and `\\[` on one line",
    limitMs := strictMs, run := fun _ =>
      (Lang.MarkdownLex.scanLine .text (rep "[![<a\\[" 20000)).1.size },
  { name := "Markdown highlighting: 20,000 `[a]` without a link", limitMs := strictMs,
    run := fun _ => (Lang.MarkdownLex.scanLine .text (rep "[a]" 20000)).1.size },
  { name := "Markdown highlighting: 10,000 `*a ` and `__a ` without a closer",
    limitMs := strictMs,
    run := fun _ => (Lang.MarkdownLex.scanLine .text (rep "*a __a " 10000)).1.size },
  { name := "Markdown highlighting: 400 backtick runs of distinct lengths", limitMs := strictMs,
    run := fun _ => (Lang.MarkdownLex.scanLine .text
      (String.join ((List.range 400).map fun k => rep "`" (k+1) ++ "a"))).1.size },
  { name := "entities: 100,000 `&#`", run := fun _ =>
      (UI.Markdown.decodeEntities (rep "&#" 100000)).length },
  { name := "regex: nesting 10,000 compiles", run := fun _ =>
      match Core.Regex.compile (rep "(" 10000 ++ "a" ++ rep ")" 10000) true with
      | .ok _ => 1 | .error _ => 0 },
  { name := "regex: nesting 100,000 is refused", run := fun _ =>
      match Core.Regex.compile (rep "(" 100000 ++ "a" ++ rep ")" 100000) true with
      | .ok _ => 1 | .error _ => 0 },
  { name := "regex: `(a*)*b` on 100,000 `a`", run := fun _ =>
      match Core.Regex.compile "(a*)*b" true with
      | .ok re => (Core.Regex.allMatches re (rep "a" 100000)).size
      | .error _ => 0 },
  { name := "glob: 20 stars against 40 characters", run := fun _ =>
      if Project.Ignore.globName (rep "*a" 20 ++ "*b").toList (rep "a" 40).toList then 1 else 0 },
  { name := "terminal: a CSI with 100,000 parameters", run := fun _ =>
      ((Term.Vt.VtScreen.new 80 24).feed ("\x1b[" ++ rep "1;" 100000 ++ "m").toUTF8).cols },
  { name := "terminal: an OSC of 1 MB", run := fun _ =>
      ((Term.Vt.VtScreen.new 80 24).feed ("\x1b]0;" ++ rep "x" 1000000 ++ "\x07").toUTF8).cols },
  { name := "terminal: 1 MB of wide characters", run := fun _ =>
      ((Term.Vt.VtScreen.new 80 24).feed (rep "中" 300000).toUTF8).cols },
  { name := "input decoder: 100,000 ESC", run := fun _ =>
      (Term.Input.decodeStringEv (rep "\x1b" 100000)).size },
  { name := "input decoder: an unterminated paste of 1 MB", run := fun _ =>
      (Term.Input.decodeStringEv ("\x1b[200~" ++ rep "x" 1000000)).size },
  { name := "diff: 3,000 against 3,000 distinct lines", run := fun _ =>
      (Edit.Diff.diffWith ((Array.range 3000).map toString)
        ((Array.range 3000).map (s!"x{·}"))).rows.size },
  { name := "import key: 100,000 nested `/-`", run := fun _ =>
      (Engine.Protocol.importKey (rep "/-" 100000)).length },
  -- the TeX macros of a leanblueprint folder (`Project.CodeSiteTex.prelude`)
  { name := "TeX prelude: 20,000 `\\def\\x` without a body", limitMs := strictMs,
    run := fun _ => (Project.CodeSiteTex.prelude (rep "\\def\\x " 20000)).size },
  -- the inline scripts of a served page (`Project.Serve.inlineScriptHashes`)
  { name := "site server: 20,000 distinct inline scripts", limitMs := strictMs,
    run := fun _ => (Project.Serve.inlineScriptHashes
      (String.join ((List.range 20000).map fun k => s!"<script>x{k}</script>")).toUTF8).length },
  { name := "site server: 100,000 `<script` and an unclosed quote", limitMs := strictMs,
    run := fun _ => (Project.Serve.inlineScriptHashes
      (rep "<scripts>" 100000 ++ "<script a=\"" ++ rep "<script>" 100000).toUTF8).length },
  -- a VS Code colour theme file (`Project.ThemeImport`)
  { name := "theme import: 100,000 nested `[`", limitMs := 500, run := fun _ =>
      (Project.ThemeImport.ofTexts (rep "[" 100000 ++ rep "]" 100000)).toOption.isSome.toNat },
  { name := "theme import: a number of 1,000,000 digits and one with a huge exponent",
    limitMs := 500, run := fun _ =>
      (Project.ThemeImport.ofTexts ("{\"a\": " ++ rep "9" 1000000 ++
        ", \"b\": 1e999999999}")).toOption.isSome.toNat },
  { name := "theme import: 5,000 token rules and 5,000 colours", limitMs := 2000,
    run := fun _ =>
      let rules := (List.range 5000).map fun i =>
        s!"\{\"scope\": \"keyword.k{i} string.s{i}\", \"settings\": \{\"foreground\": \"#123456\"}}"
      let colors := (List.range 5000).map fun i => s!"\"key{i}\": \"#ABCDEF\""
      (Project.ThemeImport.ofTexts ("{\"colors\": {" ++ ", ".intercalate colors ++
        "}, \"tokenColors\": [" ++ ", ".intercalate rules ++ "]}")).toOption.isSome.toNat },
  { name := "theme import: 1 MB of comments and an unclosed one", limitMs := 1000,
    run := fun _ =>
      (Project.ThemeImport.ofTexts (rep "// x\n/* y */" 80000 ++ "{} /*")).toOption.isSome.toNat }]

/-- Run every case; the number that failed (each printed as `FAIL: extreme …`). A case's time is
its CPU time where `ps` reads it (else its wall time), measured and compared through the support
module (`LeanTests.Support.timedPure`, `boundCheck`): a busy machine lengthens a process's CPU time
little, and each limit is far above the time measured, so a failure is the work's, never the
load's. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  for c in cases do
    let buf ← IO.mkRef ({} : IO.FS.Stream.Buffer)
    let old ← IO.setStderr (IO.FS.Stream.ofBuffer buf)
    let (n, cpu, wall) ← LeanTests.Support.timedPure c.run
    let _ ← IO.setStderr old
    let err := (← buf.get).data
    if err.size > 0 then
      failed.modify (· + 1)
      IO.println s!"FAIL: extreme {c.name}: panic: {(text (err.extract 0 300)).trimAscii}"
      continue
    -- the bound's report: a known open defect over its limit is printed and not counted
    let over ← IO.mkRef false
    let report (name : String) (ok : Bool) (detail : String) : IO Unit := do
      if ok then return
      over.set true
      match c.knownOpen with
      | some bug => IO.println s!"extreme {name}: {detail} (known open: {bug})"
      | none =>
        failed.modify (· + 1)
        IO.println s!"FAIL: extreme {name}: {detail}"
    LeanTests.Support.boundCheck report c.name cpu (LeanTests.Support.Span.ofMs c.limitMs)
      note!"wall time {wall.msText} ms"
    unless ← over.get do
      let more := match c.knownOpen with
        | some bug => s!"; {bug} passes now: remove its known-open mark"
        | none => ""
      LeanTests.Support.say
        note!"extreme {c.name}: {cpu.msText} ms of CPU time, {wall.msText} ms ({n}){more}"
  failed.get

end LeanTests.Fuzz.Extreme
