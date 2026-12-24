/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Stub
import IdeilGui.Loop
import Ideil.UI.EngineBridge
import LeanTests.Support.Check
import LeanTests.Support.Events

/-!
# Inline math preview: the pure model

Inline math preview, the pure model (run from `LeanTests/Gui.lean`'s `main`):

1. `MathScan.scanLines`: a table of Lean / Markdown / Verso cases (each delimiter, escapes,
   nested comments, `$` in strings and code, Markdown code spans and fences, Verso roles,
   multi-line display blocks), and the fixture `tests/fixtures/math/`.
2. `TexUnicode.approx`: a table.
3. `LineMap`: the identity map equals the old inline formulas; round trips
   `toBuffer (toDisplay c) = c` on every text column with concealed spans and wide glyphs; a cell
   of a concealed span gives its start or end by `frac`.
4. The reducer and the view with `mathPreview` on: the approximation drawn in place, the source
   back with the caret / a selection / a diagnostic in the span, display blocks on rows of their
   own (`ViewRows`), the caret and clicks through the map, up / down keeping the display column,
   `ensureVisible` over block rows; the setting, its command and its config key; nothing changes
   with it off.
5. The keystroke frame time with the setting on and off (printed).

See `docs/design/math-renderer.md`.
-/

namespace MathPreviewModel

open Ideil.Core Ideil.Term Ideil.UI IdeilGui Ideil.Lang
open LeanTests.Support (Check frame)
open Ideil.Lang.MathScan

/-- Substring test. -/
def has (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- The spans of a scan as `line:start-stopLine:stop tex` (display spans marked `D`). -/
def showSpans (a : Array (Array MathSpan)) : String :=
  "; ".intercalate <| a.toList.flatMap fun l => l.toList.map fun s =>
    s!"{s.line}:{s.start}-{s.stopLine}:{s.stop}{if s.display then " D" else ""} {s.tex}"

private def scanStr (k : DocLang) (lines : List String) : String :=
    showSpans (scanLines k lines.toArray)

/-- (name, kind, lines, expected). -/
def scanCases : Array (String × DocLang × List String × String) := #[
  ("line comment $", .lean, ["-- $x$"], "0:3-0:6 x"),
  ("docstring $", .lean, ["/-- $a+b$ -/"], "0:4-0:9 a+b"),
  ("module doc $$", .lean, ["/-! $$x^2$$ -/"], "0:4-0:11 D x^2"),
  ("paren", .lean, ["-- \\(y\\)"], "0:3-0:8 y"),
  ("bracket", .lean, ["-- \\[z\\]"], "0:3-0:8 D z"),
  ("escaped dollars", .lean, ["-- \\$5 and \\$6"], ""),
  ("money: a closer before a digit", .lean, ["-- costs $5 and $6"], ""),
  ("unclosed $", .lean, ["-- an unclosed $x"], ""),
  ("$ in a string", .lean, ["def s := \"$x$\""], ""),
  ("comment after code", .lean, ["def f := x -- $y$"], "0:14-0:17 y"),
  ("string then comment", .lean, ["#eval \"$a$\" -- $b$"], "0:15-0:18 b"),
  ("code span in a comment", .lean, ["-- `$x$` code"], ""),
  ("two spans", .lean, ["-- $x$ and $y$"], "0:3-0:6 x; 0:11-0:14 y"),
  ("adjacent spans", .lean, ["-- $x$$y$"], "0:3-0:6 x; 0:6-0:9 y"),
  ("docstring over lines", .lean, ["/-- first", "  $a$ second -/"], "1:2-1:5 a"),
  ("$$ over lines in a module doc", .lean, ["/-!", "$$", "\\sum", "$$", "-/"],
    "1:0-3:2 D \n\\sum\n"),
  ("\\[ over lines", .lean, ["/-- \\[a", "b\\] -/"], "0:4-1:3 D a\nb"),
  ("nested comments", .lean, ["/- outer /- inner $x$ -/ $y$ -/"], "0:18-0:21 x; 0:25-0:28 y"),
  ("$$ cut by the comment's end", .lean, ["/-- $$ a -/", "def x := 1", "-- b $$"], ""),
  ("$ in code before a comment", .lean, ["def x := f $ g -- $q$"], "0:18-0:21 q"),
  ("Verso role in a docstring", .lean, ["/-- $`\\pi` -/"], "0:4-0:10 \\pi"),
  ("fence in a docstring", .lean, ["/--", "```", "$x$", "```", "$y$ -/"], "4:0-4:3 y"),
  ("opener before a blank", .lean, ["-- $ x$"], ""),
  ("closer after a blank", .lean, ["-- $x $"], ""),
  ("empty $$$$", .lean, ["-- $$$$"], ""),
  ("line comments do not carry $$", .lean, ["-- $$ a", "-- b $$"], ""),
  ("no math in code", .lean, ["theorem t : 1 = 1 := rfl"], ""),
  ("Markdown inline", .markdown, ["a $x$ b"], "0:2-0:5 x"),
  ("Markdown code span", .markdown, ["`$x$`"], ""),
  ("Markdown fence", .markdown, ["```", "$x$", "```"], ""),
  ("Markdown tilde fence", .markdown, ["~~~", "$x$", "~~~"], ""),
  ("Markdown $$ block", .markdown, ["$$", "e=mc^2", "$$"], "0:0-2:2 D \ne=mc^2\n"),
  ("Markdown $$ on one line", .markdown, ["$$a$$"], "0:0-0:5 D a"),
  ("Markdown paren and bracket", .markdown, ["\\(a\\) and \\[b\\]"], "0:0-0:5 a; 0:10-0:15 D b"),
  ("Markdown blank line ends a block", .markdown, ["$$", "", "x$$"], ""),
  ("Markdown heading", .markdown, ["# Title $x$"], "0:8-0:11 x"),
  ("Markdown escape", .markdown, ["price \\$5"], ""),
  ("Markdown code next to math", .markdown, ["`$` and $y$"], "0:8-0:11 y"),
  ("Verso inline role", .lean, ["#doc (Manual) \"T\" =>", "Write $`\\pi` and"], "1:6-1:12 \\pi"),
  ("Verso display role over lines", .lean, ["#doc (M) \"T\" =>", "$$`", "o + x", "`"],
    "1:0-3:1 D \no + x\n"),
  ("Verso fence", .lean, ["#doc (M) \"T\" =>", "```tex", "$`no`", "```"], ""),
  ("Verso metadata", .lean, ["#doc (M) \"T\" =>", "%%%", "$`m`", "%%%", "$`k`"], "4:0-4:4 k"),
  ("Verso plain $ is text", .lean, ["#doc (M) \"T\" =>", "plain $x$ text"], ""),
  ("Verso two-tick role", .lean, ["#doc (M) \"T\" =>", "$``a`b``"], "1:0-1:8 a`b"),
  ("Verso code span", .lean, ["#doc (M) \"T\" =>", "`$x$` and $`y`"], "1:10-1:14 y"),
  ("comment before #doc", .lean, ["-- $a$", "#doc (M) \"T\" =>", "$`b`"], "0:3-0:6 a; 2:0-2:4 b"),
  ("verso from line 0", .verso, ["$`c`"], "0:0-0:4 c"),
  ("no math in other languages", .none, ["-- $x$"], "")]

/-- (TeX, approximation). -/
def approxCases : Array (String × String) := #[
  ("\\sum_{i=0}^n i^2", "∑ᵢ₌₀ⁿ i²"), ("\\pi \\colon \\R^3 \\to \\R^2", "π : ℝ³ → ℝ²"),
  ("\\frac{a}{b}", "a⁄b"), ("\\frac{n+1}{2}", "(n+1)⁄2"), ("\\sqrt{x}", "√x"),
  ("\\sqrt{x+1}", "√(x+1)"),
  ("\\mathbb{R}", "ℝ"), ("\\mathbb{N}", "ℕ"), ("\\mathbb{Z}", "ℤ"), ("\\mathcal{C}", "𝒞"),
  ("\\alpha_{ij}", "αᵢⱼ"), ("x^{2n}", "x²ⁿ"), ("x_1 \\le x_2", "x₁ ≤ x₂"), ("a \\ne b", "a ≠ b"),
  ("\\forall x, \\exists y", "∀ x, ∃ y"), ("A \\subseteq B", "A ⊆ B"), ("x \\in S", "x ∈ S"),
  ("\\infty", "∞"), ("\\int_0^1 f", "∫₀¹ f"), ("\\partial f", "∂ f"), ("e^{i\\pi}", "e^(iπ)"),
  ("\\operatorname{int} X", "int X"), ("\\text{if } x", "if x"), ("\\left( x \\right)", "( x )"),
  ("f \\circ g", "f ∘ g"), ("a \\cdot b", "a ⋅ b"), ("1, \\ldots, n", "1, …, n"),
  ("\\langle x, y \\rangle", "⟨ x, y ⟩"), ("p \\implies q", "p ⟹ q"), ("\\lambda x", "λ x"),
  ("\\unknown{x}", "\\unknown x"), ("x'", "x′"), ("\\{1, 2\\}", "{1, 2}"), ("a \\times b", "a × b"),
  ("\\sin x", "sin x"), ("\\Gamma", "Γ")]

private def scanAndApprox (check : Check) : IO Unit := do
  let mut ok := 0
  for (name, k, lines, want) in scanCases do
    let got := scanStr k lines
    check s!"scan: the case {name} gives its expected spans" (got == want) got
    if got == want then ok := ok + 1
  check s!"scan: at least 40 cases ({scanCases.size})" (scanCases.size ≥ 40) ""
  for (tex, want) in approxCases do
    let got := TexUnicode.approx tex
    check s!"approx: {tex} converts to its Unicode text" (got == want) got
  check s!"approx: at least 30 cases ({approxCases.size})" (approxCases.size ≥ 30) ""
  -- the fixture
  let doc ← IO.FS.readFile "tests/fixtures/math/Doc.lean"
  let lines := (doc.splitOn "\n").toArray
  let sp := (scanLines .lean lines).flatten
  check
      "fixture Doc.lean: 9 spans (inline, display, paren, bracket, multi-line, docstring, \
            comments, Verso role), none in the string"
    (sp.size == 9 && (sp.filter (·.display)).size == 3 && !(sp.any (·.line == 17)) &&
     sp.any (fun s => s.line == 7 && s.stopLine == 9) && sp.any (·.delim == .versoInline))
     (showSpans #[sp])
  let md ← IO.FS.readFile "tests/fixtures/math/Notes.md"
  let sp := (scanLines .markdown (md.splitOn "\n").toArray).flatten
  check
      "fixture Notes.md: inline, paren, a block over lines, one-line display, bracket; \
            nothing in code"
    (sp.size == 5 && (sp.filter (·.display)).size == 3 &&
        !(sp.any fun s => has s.tex "HOME" || has s.tex "not math")) (showSpans #[sp])
  let ch ← IO.FS.readFile "tests/fixtures/math/Chapter.lean"
  let sp := (scanLines .lean (ch.splitOn "\n").toArray).flatten
  check "fixture Chapter.lean: the Verso roles only (two inline, the block, the two-tick role)"
    (sp.size == 4 && sp.all (fun s => s.delim == .versoInline || s.delim == .versoDisplay) &&
     (sp.filter (·.display)).size == 1) (showSpans #[sp])

/-! ## The map -/

/-- The old inline formulas: cells from `origin` to `col`, and the column under a cell. -/
def oldDisp (text : String) (origin col : Nat) : Nat :=
  let seg := (text.toList.drop origin).take (col - origin)
  listWidth seg + (col - origin - seg.length)

private def oldBuf (text : String) (origin x frac : Nat) : Nat :=
  let cs := text.toList.drop origin
  origin + (if frac == 0 then listColAtWidth cs x else listColNearest cs (x * 100 + min frac 99))

private def mapChecks (check : Check) : IO Unit := do
  let texts := #["", "abc", "-- 漢字 and é́ x", "\tcontrol\x01 ok", "αβγ ⊢ ℕ 😀 end"]
  let mut same := true
  let mut bad := ""
  for t in texts do
    for origin in [0, 1, 3, 20] do
      let m := LineMap.identity 0 t origin
      for c in [origin:t.length + 4] do
        if m.toDisplay c != oldDisp t origin c then same := false; bad := s!"{t} {origin} {c}"
      for x in [0:t.length * 2 + 4] do
        for f in [0, 10, 50, 90] do
          if m.toBuffer x f != oldBuf t origin x f then same := false; bad :=
              s!"{t} {origin} x={x} f={f}"
      if m.cells != listWidth (t.toList.drop origin) then same := false; bad :=
          s!"cells {t} {origin}"
  check
      "map: the identity map equals the old inline formulas (toDisplay, toBuffer at frac \
            0/10/50/90, cells)" same bad
  -- concealed spans with wide glyphs around them
  let t := "-- 漢 $x^2$ and $\\alpha$ é漢 $$y$$ end"
  let spans := (scanLines .lean #[t]).getD 0 #[]
  let m := LineMap.build 0 t spans 0 (fun _ => false)
  check "map: three spans concealed, one display row" (m.segs.size == 7 && m.extraRows == 1)
      s!"{repr m.segs}"
  let mut rt := true
  bad := ""
  for s in m.segs do
    if let .text a b := s then
      for c in [a:b] do
        if m.toBuffer (m.toDisplay c) 0 != c then rt := false; bad := s!"{c}"
        if m.toBuffer (m.toDisplay c) 30 != c then rt := false; bad := s!"{c} frac"
  check "map: toBuffer (toDisplay c) = c for every text column (frac 0 and 30)" rt bad
  -- the first span: `$x^2$` at 5..10 drawn as `x²` (2 cells) from cell 5 (`-- 漢 ` is 6 cells)
  let sp := spans[0]!
  let d := m.toDisplay sp.start
  check "map: a concealed span takes its approximation's cells; the text after it follows"
    (d == 6 && m.toDisplay sp.stop == 8 && m.toDisplay (sp.stop + 1) == 9)
        s!"{d} {m.toDisplay sp.stop}"
  check "map: a press on a concealed span's left half → its start, right half → its end (frac)"
    (m.toBuffer 6 20 == sp.start && m.toBuffer 7 80 == sp.stop && m.toBuffer 6 0 == sp.start &&
     m.toBuffer 7 0 == sp.stop) s!"{m.toBuffer 6 20} {m.toBuffer 7 80}"
  check "map: a one-line display span takes no cells"
      (m.toDisplay spans[2]!.start == m.toDisplay spans[2]!.stop) ""
  -- origin cutting a span: shown (the state's rule); `build` conceals only spans at or after it
  let m2 := LineMap.build 0 t spans 7 (fun sp => sp.start < 7)
  check "map: a span cut by the horizontal scroll is shown"
      (m2.segs.all fun | .conceal sp _ => sp.start ≥ 7 | _ => true) ""
  -- ViewRows
  let v := ViewRows.build 10 5 100
  check "math preview: without folding the rows map to themselves"
      (v.rows == #[(10, .text), (11, .text), (12, .text), (13, .text), (14, .text)] &&
        v.rowOf? 12 == some 2 && v.rowOf? 9 == none && v.rowOf? 15 == none) ""
  let v := ViewRows.build 0 6 4 (fun l => if l == 1 then 2 else 0)
  check "rows: two block rows below line 1"
      (v.rows == #[(0, .text), (1, .text), (1, .math 1), (1, .math 2), (2, .text), (3, .text)] &&
        v.rowOf? 2 == some 4)
      s!"{repr v.rows}"
  check "reveal: caret at either end, inside, selection, a diagnostic, the scroll"
    (spanRevealed sp ⟨0, sp.start⟩ none #[] && spanRevealed sp ⟨0, sp.stop⟩ none #[] &&
     !spanRevealed sp ⟨0, sp.stop + 1⟩ none #[] &&
     spanRevealed sp ⟨1, 0⟩ (some (⟨0, 0⟩, ⟨0, 6⟩)) #[] &&
     !spanRevealed sp ⟨1, 0⟩ (some (⟨0, 0⟩, ⟨0, 5⟩)) #[] &&
     spanRevealed sp ⟨1, 0⟩ none #[(⟨0, 7⟩, ⟨0, 8⟩)] &&
     spanRevealed sp ⟨1, 0⟩ none #[] 6 && !spanRevealed sp ⟨1, 0⟩ none #[] 5) ""

/-! ## The editor -/

private def tui (path : String) (txt : String) (on : Bool := true) (cols : Nat := 80)
    (rows : Nat := 24) :
    State :=
  let d : EditorDoc :=
      ({ buf := Buffer.ofString txt, doc := { path := path } } : EditorDoc).withLang
  { State.ofDoc d cols rows with mathPreview := on }

private def at' (s : State) (p : Pos) : State := (s.setBuf (s.buf.setCursor p)).prepareFrame

private def key (s : State) (k : Key) (m : Mods := {}) : State :=
    ((update s (.key k m)).1).prepareFrame

private def textRow (s : State) (scr : Screen) (r : Nat) : String :=
  let t := (layout s).text
  String.ofList ((scr.rowText (t.y + r)).toList.drop t.x)

private def editorChecks (check : Check) : IO Unit := do
  let src :=
      "def a := 1\n-- the square $x^2$ here\n/-- $$\\sum_i i$$ -/\ndef b := 2\n-- \
            1234567890123456789012345"
  let s := (tui "/tmp/m1/A.lean" src).prepareFrame
  let off := (tui "/tmp/m1/A.lean" src (on := false)).prepareFrame
  let scr := render s s.cols s.rows
  check "view: the approximation in place, the source hidden (caret elsewhere)"
    (textRow s scr 1 |>.startsWith "-- the square x² here") (textRow s scr 1)
  check
      "view: a display block on its own row below its line (indented), the line keeps the rest"
    ((textRow s scr 2).startsWith "/-- " && (textRow s scr 2).trimAscii.toString == "/--  -/" &&
     (textRow s scr 3).startsWith "  ∑ᵢ i" && (textRow s scr 4).startsWith "def b")
     s!"{textRow s scr 2}|{textRow s scr 3}"
  let scrOff := render off off.cols off.rows
  check "view: setting off → the source, one row per line"
    ((textRow off scrOff 1).startsWith "-- the square $x^2$ here" &&
        (textRow off scrOff 3).startsWith "def b") ""
  check "view: setting off → the frame equals a tab without the scanner (identity map)"
    (scrOff.cells ==
        (render { off with docs := off.docs.modify 0 fun d => { d with math := {} } } off.cols
          off.rows).cells) ""
  -- the block row's gutter has no number
  check "view: the block row has no line number"
      (!(has (scr.rowText ((layout s).text.y + 3)) "4") &&
        has (scr.rowText ((layout s).text.y + 4)) "4") (scr.rowText ((layout s).text.y + 3))
  -- caret into the span → source back
  let s1 := at' s ⟨1, 15⟩
  let scr1 := render s1 s1.cols s1.rows
  check "view: the caret inside the span shows its source"
      ((textRow s1 scr1 1).startsWith "-- the square $x^2$ here") (textRow s1 scr1 1)
  let s2 := ((at' s ⟨0, 0⟩).setAnchor (some ⟨1, 16⟩)).prepareFrame
  check "view: a selection into the span shows its source"
      ((textRow s2 (render s2 80 24) 1).startsWith "-- the square $x^2$") ""
  let s3 := (s.setDiagnostics
      #[{ start := ⟨1, 15⟩, stop := ⟨1, 16⟩, severity := .error, message := "bad" }]).prepareFrame
  check "view: a diagnostic in the span shows its source"
      ((textRow s3 (render s3 80 24) 1).startsWith "-- the square $x^2$") ""
  -- the cursor's cell after the span: `-- the square ` (14) + `x²` (2) + ` h` → col 21 is cell 18
  let s4 := at' s ⟨1, 21⟩
  let t := (layout s4).text
  check "caret: after a concealed span, the cell through the map"
      ((frame s4).cursor == some (t.y + 1, t.x + 18)) s!"{(frame s4).cursor}"
  let s5 := at' s ⟨3, 4⟩
  check "caret: below a display block, one row further down"
      ((frame s5).cursor == some (t.y + 4, t.x + 4)) s!"{(frame s5).cursor}"
  check "cellOf agrees with the cursor"
      (cellOf s4 (layout s4) ⟨1, 21⟩ == some (t.x + 18, t.y + 1)) ""
  -- clicks
  let c1 := (s.placeCursor (t.x + 18) (t.y + 1)).prepareFrame
  check "click: on the text after a span" (c1.buf.cur == ⟨1, 21⟩) s!"{repr c1.buf.cur}"
  let c2 := (s.placeCursor (t.x + 14) (t.y + 1)).prepareFrame
  check "click: on a concealed span's first cell → its start (revealed)"
      (c2.buf.cur == ⟨1, 14⟩ && (c2.cur.math.on 1).all c2.revealed) s!"{repr c2.buf.cur}"
  let c3 := (s.placeCursor (t.x + 15) (t.y + 1) 80).prepareFrame
  check "click (GUI frac): a concealed span's right half → its end" (c3.buf.cur == ⟨1, 19⟩)
      s!"{repr c3.buf.cur}"
  let c4 := (s.placeCursor (t.x + 3) (t.y + 3)).prepareFrame
  check "click: on a display block's row → into its formula (revealed)"
      (c4.buf.cur == ⟨2, 6⟩ && (c4.cur.math.on 2).all c4.revealed) s!"{repr c4.buf.cur}"
  let c5 := (s.placeCursor (t.x + 2) (t.y + 4)).prepareFrame
  check "click: on the line below the block" (c5.buf.cur == ⟨3, 2⟩) s!"{repr c5.buf.cur}"
  check "hover position: none on a block row, through the map on text"
      (s.bufPosAt (t.x + 3) (t.y + 3) == none && s.bufPosAt (t.x + 18) (t.y + 1) ==
        some (⟨1, 21⟩ : Pos)) ""
  -- up / down keep the display column across the formula
  let u0 := at' s ⟨4, 21⟩
  let u1 := key (key (key u0 .up) .up) .up
  check
      "up: onto the line with the formula at the same display column (buffer column 21 + 4 \
            concealed)"
    (u1.buf.cur == ⟨1, 24⟩) s!"{repr u1.buf.cur}"
  let u3 := key (key (key u1 .down) .down) .down
  check "down again: back to the column it started from" (u3.buf.cur == ⟨4, 21⟩)
      s!"{repr u3.buf.cur}"
  let o1 := key (key (key (at' off ⟨4, 21⟩) .up) .up) .up
  check "up with the setting off: the buffer column as before" (o1.buf.cur == ⟨1, 21⟩)
      s!"{repr o1.buf.cur}"
  -- ensureVisible over block rows
  let many := "\n".intercalate ((List.range 40).map fun i => s!"-- $$x_{i}$$")
  let m0 := (tui "/tmp/m1/B.lean" many).prepareFrame
  let h := (layout m0).text.h
  let m1 := (key (at' m0 ⟨h - 2, 0⟩) .down)
  check "scroll: the caret's row stays on screen when blocks take rows"
    (((m1.viewRows h).rowOf? m1.buf.cur.line).isSome && m1.scrollLine > 0)
        s!"scroll {m1.scrollLine} h {h}"
  -- the setting: command, message, config key
  let (g1, _) :=
      update (tui "/tmp/m1/A.lean" src (on := false)) (.app (.command .toggleMathPreview))
  check "command: Lean: Toggle Math Preview turns it on"
      (g1.mathPreview && has g1.message "Math preview on" &&
    Command.toggleMathPreview.title == "Lean: Toggle Math Preview" &&
    Command.all.contains .toggleMathPreview) g1.message
  -- The default is on (`State.mathPreviewDefault`); a value is written once toggled away
  -- from it
  let (gOff, _) := update (tui "/tmp/m1/A.lean" src) (.app (.command .toggleMathPreview))
  check "config: default on, written once toggled off, read back"
    (State.mathPreviewDefault && (tui "a.lean" "").uiConfig.mathPreview == none &&
        g1.uiConfig.mathPreview == none &&
     gOff.uiConfig.mathPreview == some false &&
     (UIConfig.ofText gOff.uiConfig.toText).mathPreview == some false &&
     !((tui "a.lean" "").withConfig
       (some (some (UIConfig.ofText "mathPreview = off\n")))).mathPreview &&
     ((tui "a.lean" "" (on := false)).withConfig
       (some (some (UIConfig.ofText "sidebar = on\n")))).mathPreview &&
     ((tui "a.lean" "" (on := false)).withConfig
       (some (some (UIConfig.ofText "mathPreview = on\n")))).mathPreview) gOff.uiConfig.toText
  let toml := (tui "/tmp/m1/lakefile.toml" "# $x$" ).prepareFrame
  check "other languages: no preview"
      (!toml.mathActive && (textRow toml (frame toml) 0).startsWith "# $x$") ""
  -- Markdown and Verso tabs
  let md := (tui "/tmp/m1/N.md" "Inline $e^{i\\pi}$ here").prepareFrame
  check "Markdown tab: the approximation"
      ((textRow md (frame md) 0).startsWith "Inline e^(iπ) here") (textRow md (frame md) 0)
  let vs := (tui "/tmp/m1/C.lean" "#doc (M) \"T\" =>\n\nWrite $`\\pi \\to x`.").prepareFrame
  check "Verso chapter: the role's approximation"
      ((textRow vs (frame vs) 2).startsWith "Write π → x.") (textRow vs (frame vs) 2)

/-! ## Timing -/

/-- The keystroke frame with the math preview on, timed (a timing unit: the timing stage of
`scripts/qa.sh` runs it). -/
def timing (check : Check) : IO Unit := do
  -- a 2000-line Lean file, 50 formulas on screen (two per comment line), GUI-sized grid
  let body := (List.range 2000).map fun i =>
    if i % 2 == 0 then s!"-- $\\alpha_{i}$ and $x^2 + \\beta$ {i}" else s!"def d{i} : Nat := {i}"
  let txt := "\n".intercalate body
  let mut res : Array LeanTests.Support.Note := #[]
  let mut times : Array LeanTests.Support.Span := #[]
  for on in [false, true] do
    let s := (tui "/tmp/m1/T.lean" txt (on := on) (cols := 200) (rows := 60)).prepareFrame
    let s := at' s ⟨21, 5⟩
    let n := 40
    let (_, all) ← LeanTests.Support.timeOf do
      let mut st := s
      let mut k := 0
      for _ in [0:n] do
        st := (update st (.key (.char 'x') {})).1
        st := st.prepareFrame
        let scr := render st st.cols st.rows
        k := k + scr.cells.size
      return k
    let one := all / n
    times := times.push one
    res := res.push note!"{if on then "on" else "off"} {one.usText} µs"
  LeanTests.Support.say
      note!"keystroke frame (update + prepareFrame + render, 200×60, 2000 lines, ~50 formulas on \
            screen): {LeanTests.Support.Note.join ", " res}"
  LeanTests.Support.boundCheck check
      "timing: a keystroke frame with the preview on stays under 9 ms" (times.getD 1 .zero)
    (.ofMs 9) (LeanTests.Support.Note.join ", " res) (strict := true)

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  scanAndApprox check
  mapChecks check
  editorChecks check

end MathPreviewModel
