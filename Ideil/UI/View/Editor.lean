/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.RunImage
import Ideil.UI.RunMarkdown
import Ideil.UI.CadDrawn
import Ideil.UI.RunCadSelect
import Ideil.UI.RunFold
import Ideil.UI.RunWebTab
import Ideil.UI.ThemeEditor
import Ideil.UI.View.StatusBar
import Ideil.UI.Welcome
import Ideil.UI.Library

/-!
# Editor area

The cell painter of the editor area is `drawEditor`. For each tab kind it draws these items:

* text rows with each decoration layer (gutter, diagnostics, selection, find matches, highlight,
  lenses, math cells, the markers of bidirectional and invisible characters: `drawEditorLine`);
* display-math block rows;
* the two halves of a diff tab (`drawDiffRow`);
* an image tab (`drawImage`, with `images` and `splitImages`, the textures of the GUI over it);
* a Markdown preview (`drawMarkdown`).

The theme editor, Welcome and web tabs have their own painters (`Ideil.UI.ThemeEditor`,
`Ideil.UI.Welcome`, `Ideil.UI.RunWebTab`).

## Implementation notes

A text row is drawn in one pass over the display map of the line (`State.lineMap`):

* Text segments are drawn cell by cell, with the decoration layers applied in order. A later layer
  wins.
* Concealed math spans are drawn as the formula that LeAnTeX laid out, or as their Unicode
  approximation. The formula is a `FormulaDraw` that the GUI puts over blank cells.

Display math takes its own block rows below its line (`State.viewRows`).
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

open Ideil.Core.Text (padLeft oneLine prefixOf)

/-- True if `(line, col)` is in the half-open range `[a, b)`. -/
@[inline] private def inRange (a b : Pos) (line col : Nat) : Bool :=
  let p : Pos := ⟨line, col⟩
  decide (a ≤ p) && decide (p < b)

/-- Math preview: `cells` cells from (y, x) that hold the Unicode approximation of `tex` (cut, or
padded with blanks). They are in the colors of the editor over the background of `base`. -/
def drawMathCells (scr : Screen) (y x cells : Nat) (tex : String) (base : Style) : Screen :=
  Id.run do
  let style : Style := { base with italic := false, bold := false, underline := false }
  let mut scr := scr
  let mut cx := 0
  for ch in (Ideil.Lang.TexUnicode.approx tex).toList do
    let cw := charWidth ch
    if cw == 0 then continue
    if cx + cw > cells then break
    scr := scr.set y (x + cx) { ch, style }
    if cw == 2 then scr := scr.set y (x + cx + 1) { ch := ' ', style, cont := true }
    cx := cx + cw
  while cx < cells do
    scr := scr.set y (x + cx) { ch := ' ', style }
    cx := cx + 1
  return scr

/-- The error lens of buffer line `line` on screen row `y`. It shows the first line of the most
severe diagnostic that starts on that line, at `x + 2` (`x`: the cell after the drawn text). It is
cut to the cells before `right`, in `th.lens sev` over the background `bg` of the row.

When that diagnostic is a warning and a `#cad` on the same line has a volume (`State.isCadResult`),
the volume with its label comes first, and the warning after it in the cells that are left. A
result that is not confirmed now keeps its words (`State.shownDiags`).

There is no lens in these cases:

* the lens is off;
* fewer than 6 cells are left;
* the row is cut on the right (`»`). -/
def drawLens (scr : Screen) (s : State) (line y x right : Nat) (bg : Ideil.Term.Color)
    (cut : Bool) (w : Nat := 0) : Screen := Id.run do
  if !s.errorLens || cut then return scr
  let lx := x + 2
  if lx + 6 > right then return scr
  -- a diagnostic whose first rows are all cut (`»`) shows its lens on its first
  -- row that is not
  let rowCut (l : Nat) : Bool := w > 1 && (s.lineMap l).cells > w
  let ds := s.diagsOnLine line
  let some d := ds.find? (·.start.line == line) <|>
      ds.find? (fun d => d.start.line < line &&
        (List.range (line - d.start.line)).all (fun k => rowCut (d.start.line + k)))
    | return scr
  -- the first line's start: the lens never reads the rest of a long message
  let msg := ((prefixOf d.message (right - lx + 64)).splitOn "\n").head!.trimAscii.toString
  if msg.isEmpty then return scr
  let put (scr : Screen) (x : Nat) (sev : Severity) (msg : String) : Screen :=
    let st := s.theme.lens sev
    let st := if st.bg == .default then { st with bg } else st
    scr.putStr y x (ellipsize msg (right - x)) st (right - x)
  -- the volume of a `#cad` that also has a warning
  let volume? := if d.severity != .warning then none else do
    let v ← s.diagnostics.find? fun v =>
      v.start.line == d.start.line && v.severity == .info && State.isCadResult v
    let v ← (s.shownDiags s.cur #[v])[0]?
    some ((prefixOf v.message (right - lx + 64)).splitOn "\n").head!.trimAscii.toString
  let some volume := volume? | return put scr lx d.severity msg
  let scr := put scr lx .info volume
  let wx := lx + Ideil.Term.listWidth volume.toList + 2
  return if wx + 6 > right then scr else put scr wx d.severity msg

/-- What the text rows of one frame share, calculated one time (`EditorFrame.of`):

* if the editor has the focus;
* the selected text, whose other occurrences are highlighted;
* the word that a hover hangs from;
* the active indent guide;
* the source of what is selected in the document's CAD view;
* if the gutter is the one that has marks in pixels. -/
structure EditorFrame where
  /-- True if the editor has the focus: the selection in `editor.selection`, else in
  `editor.inactiveSelectionBg`. -/
  focused : Bool := true
  /-- The selected text, when VS Code's selection highlight applies to it (one line, at most 200
  characters, not only blanks). -/
  selText? : Option (Array Char) := none
  /-- The hovered word: line and columns `[a, b)`. -/
  hoverWord? : Option (Nat × Nat × Nat) := none
  /-- The active indent guide: its column and the lines `[a, b]` it is drawn on. -/
  activeGuide? : Option (Nat × Nat × Nat) := none
  /-- The source of what is selected in the document's CAD view (`State.cadSpans`), and the
  background that marks it. -/
  cadSpans : Array (Pos × Pos) := #[]
  /-- See `cadSpans`. -/
  cadBg : Color := .default
  /-- True with pixel chrome if the gutter drawn is that of `layout s`: `PxGutter` draws its marks,
  and the cells under them stay blank. -/
  pxGutter : Bool := false
deriving Inhabited

/-- The active indent guide around the cursor line (the `editor.guides.highlightActiveIndentation`
of VS Code). It is found in this order:

* A line that deeper lines follow owns the guide at its own indent over those lines.
* Else the guide is one level (two columns) left of the indent of the cursor line. It is over the
  lines around the cursor line that are indented past that column.

Only the rows from `top` to `bot` are examined (at most 2000 lines from the cursor). -/
def activeGuide? (b : Buffer) (top bot : Nat) : Option (Nat × Nat × Nat) := Id.run do
  let n := b.lineCount
  let cl := b.cur.line
  if cl ≥ n then return none
  let ind := Chrome.indentOf b
  let i := ind cl
  let header := cl + 1 < n && ind (cl + 1) > i
  if !header && i == 0 then return none
  let col := if header then i else (i - 1) / 2 * 2
  let start := if header then cl + 1 else cl
  let mut a := start
  while a > top && ind (a - 1) > col && start - a < 2000 do a := a - 1
  let mut z := start
  while z + 1 < n && z < bot && ind (z + 1) > col && z - start < 2000 do z := z + 1
  return some (col, a, z)

/-- The columns where `needle` starts in `cs`, left to right, without overlaps. -/
def occurrences (cs needle : Array Char) : Array Nat := Id.run do
  let m := needle.size
  if m == 0 || m > cs.size then return #[]
  let mut out := #[]
  let mut i := 0
  while i + m ≤ cs.size do
    if (List.range m).all fun k => cs[i + k]! == needle[k]! then
      out := out.push i
      i := i + m
    else i := i + 1
  return out

/-- The frame's shared facts for the text rows `top` to `bot` of the active editor, drawn at `l`. -/
def EditorFrame.of (s : State) (l : Layout) (top bot : Nat) : EditorFrame :=
  let selText? := s.selection?.bind fun (a, b) =>
    if a.line != b.line || b.col ≤ a.col || b.col - a.col > 200 then none else
    let cs := (Text.window (s.buf.getLine a.line) a.col (b.col - a.col) s.buf.hint).toList.toArray
    if cs.all (fun c => c == ' ' || c == '\t') then none else some cs
  let hoverWord? := s.hover?.bind fun h =>
    if h.infoAt?.isSome then none else
    (s.buf.identWordAt? h.anchor).map fun (a, b) => (h.anchor.line, a, b)
  let activeGuide? :=
    if s.prefs.chrome.indentGuides then Ideil.UI.activeGuide? s.buf top bot else none
  let cadSpans := if s.cur.kind == .text then s.cadSpans s.cur.doc.path else #[]
  let cadBg := if cadSpans.isEmpty then .default else Cad.sourceBg s.theme
  { focused := s.focus == .editor, selText?, hoverWord?, activeGuide?, cadSpans, cadBg,
    pxGutter := s.pxGeom.isSome && l.gutter == (layout s).gutter }

/-- One editor row `r` (0-based in the text area). It has the line number and marker in the gutter,
then the visible slice of the line. The slice is styled as a layered pass, and later layers win:

1. base (`theme.editor`);
2. the background of the current line;
3. the lexer kind (`theme.token`);
4. the semantic overlay (`State.prepareFrame` already merged it into the frame spans);
5. the background of trailing white space (not on the cursor line);
6. the hovered word, the other occurrences of the selected text, and the source of what is selected
   in the document's CAD view;
7. the background of the selection (`editor.inactiveSelectionBg` without the focus). In the GUI, its
   blanks show as `·` in `editor.whitespace`;
8. find matches (`State.findMatches?`);
9. the matching bracket pair (bold and background, outlined in the GUI);
10. the underline of a pending abbreviation (`State.pendingAbbrev?`);
11. diagnostics: an underline. An error or a warning sets the foreground to the `std` severity
    color, and information keeps a token foreground;
12. a bidirectional or invisible character (`Ideil.Core.Invisible`): its marker in the warning
    color, boxed with pixel chrome.

Without frame data (no `prepareFrame` after the last edit), layers 3-4 are skipped.

In the GUI, the cursor line is outlined in `editor.currentLineBorder` when nothing is selected. The
outline is four 1-point edges, and the left edge is on the left edge of the text, as in VS Code. In
the unfocused group of a split, the outline is drawn only for a theme without a line background, as
VS Code draws it there. -/
private def drawEditorLine (scr : Screen) (s : State) (l : Layout) (fr : EditorFrame)
    (r line : Nat) : Screen :=
  Id.run do
  if line ≥ s.buf.lineCount then return scr
  let th := s.theme
  let y := l.text.y + r
  let gx := l.gutter.x
  let mut scr := scr
  -- (no line has the caret while the keyboard is with the header of a row)
  let cur : Pos := if s.atHeader then ⟨s.buf.lineCount, 0⟩ else s.buf.cur
  let numStyle : Style := if line == cur.line then th.gutterCurrent else th.gutter
  -- the number cells follow the gutter's width (`Layout.gutterWidthFor`)
  let numW := l.gutter.w - min l.gutter.w 2
  -- (the rows of the CAD layout have no line numbers)
  if !s.asRows then scr := scr.putStr y gx (padLeft (toString (line + 1)) numW) numStyle numW
  -- with pixel chrome the chevrons are icons (`PxGutter`)
  if s.pxGeom.isNone && s.folded && s.foldedAt line then
    scr := scr.putStr y (gx + numW) "▸" th.gutterCurrent 1
  -- the declaration mark in the leading cell(s) (`✓✓` only when two cells are blank)
  -- with pixel chrome the mark is a codicon (`PxGutter.declOps`) over the blank cells
  if let some (g, k) := Chrome.declMark s line then
    let free := numW - min numW (toString (line + 1)).length
    let g := if g.length > free then "✓" else g
    let pxDecl := fr.pxGutter && s.uiMetrics.icons
    if free ≥ 1 && !pxDecl then scr := scr.putStr y gx g (Chrome.markStyle th k) free
  let diags := s.diagsOnLine line
  -- the code-action mark on the cursor line wins over an info marker (`I`, e.g.
  -- `Try this:`); errors and warnings keep the cell
  let bulb := s.lightbulbLine? == some line
  let marks := s.marksOnLine line
  let strong := marks.any (·.severity != .info)
  -- with pixel chrome the severity and the lightbulb are codicons drawn by
  -- `PxGutter` over the blank cell
  let pxMarks := fr.pxGutter
  if h : 0 < marks.size ∧ (strong || !bulb) then
    let d := marks[0]
    scr := scr.set y (gx + numW + 1)
      { ch := if pxMarks then ' ' else severityMarker d.severity, style :=
        { fg := (th.diag d.severity).fg, bold := true } }
  else if bulb && !strong then
    scr :=
      scr.set y (gx + numW + 1) { ch := if pxMarks then ' ' else if s.isGui then '✦' else '*',
                                  style := { th.accent with bold := true } }
  else if s.cur.progressLine.any (· ≤ line) then
    -- the elaboration progress bar, from the engine's line down (the leading cell
    -- keeps the declaration mark)
    scr := scr.set y (gx + numW + 1) { ch := '▎', style := th.progress }
  else if let some g := s.cur.gitHunks.bind (Git.gutterMark · line s.buf.lineCount) then
    -- the git change mark, after the diagnostic and the progress bar
    scr := scr.set y (gx + numW + 1) { ch := g.glyph, style := g.style th }
  -- in the card of a row a line ends inside the border (`State.textCols`)
  let w := if s.asRows && s.pxGeom.isSome then l.text.w - 3 else l.text.w
  let lineText := s.buf.getLine line
  let right := l.text.x + w
  -- math preview: the line through its display map (the identity without math)
  let m := s.lineMap line
  -- layer 2: the cursor line's background (default in the terminal theme: nothing changes)
  let onCur := line == cur.line && th.currentLineBg != .default
  let base : Style := if onCur then { th.editor with bg := th.currentLineBg } else th.editor
  if onCur then
    scr := scr.fill y l.text.x w { ch := ' ', style := base }
  -- layers 3-4: lexer spans with the semantic overlay (frame data from `prepareFrame`)
  let spans : Array Ideil.Lang.Lex.Span := (s.cur.hl.spansFor? line).getD #[]
  let mut si := 0
  -- layer 5: trailing whitespace from column `trail` (not on the cursor line); the blanks are
  -- one byte each, so their bytes count them without reading the rest of a long line
  let len := lineText.length
  let trail := if line == cur.line then len + 1
    else len - (lineText.takeEndWhile fun c => c == ' ' || c == '\t').utf8ByteSize
  -- layer 6: selected columns of this line: [selFrom, selTo); a selected line break shows as
  -- one cell
  let (selFrom, selTo) : Nat × Nat := match s.selection? with
    | some (a, b) =>
      if line < a.line || line > b.line then (0, 0) else
      let from_ := if line == a.line then a.col else 0
      let to_ := if line == b.line then b.col else lineText.length + 1
      (from_, to_)
    | none => (0, 0)
  let selBg := if fr.focused then th.selection.bg else th.bgOr .inactiveSelectionBg th.selection.bg
  let wsFg := (th.get .whitespace).fg
  -- layer 6: the hovered word and the other occurrences of the selected text
  let hoverCols : Nat × Nat := match fr.hoverWord? with
    | some (hl, a, b) => if hl == line then (a, b) else (0, 0)
    | none => (0, 0)
  let occ : Array Nat := match fr.selText? with
    | some cs => (occurrences m.chars cs).map (· + m.base)
    | none => #[]
  let occN := (fr.selText?.map (·.size)).getD 0
  -- layer 8: find matches touching this line
  let finds := match s.findMatches? with
    | some ms => ms.filter fun (ab : Pos × Pos) => ab.1.line ≤ line && line ≤ ab.2.line
    | none => #[]
  let findCur := s.findCurrent?
  -- layer 8: bracket pair cells on this line
  let brackets : Array Nat := match s.cur.hl.bracket? with
    | some (a, b) =>
      (if a.line == line then #[a.col] else #[]) ++ (if b.line == line then #[b.col] else #[])
    | none => #[]
  -- layer 9: pending abbreviation
  let abbrev? := s.pendingAbbrev?.bind fun (p, n) =>
    if p.line == line then some (p.col, p.col + n) else none
  -- formulas LeAnTeX rejects show their source, squiggled while the caret is outside (in the
  -- GUI, where a formula is drawn or rejected)
  let mathBad : Array (Nat × Nat) := if !s.mathLeanOn || !s.mathActive then #[]
    else
    (s.cur.math.on line).filterMap fun sp =>
      if sp.singleLine && (s.mathError? sp).isSome &&
        !(sp.line == cur.line && sp.start ≤ cur.col && cur.col ≤ sp.stop)
      then some (sp.start, sp.stop) else none
  let mut col := s.scrollCol
  let mut x := l.text.x
  for seg in m.segs do
    if x ≥ right then break
    match seg with
    | .conceal sp cells =>
      -- math preview: the formula's cells (blank under the formula LeAnTeX draws; the
      -- approximation in the terminal)
      let n := min cells (right - x)
      match (if n == 0 then none else s.mathSized? sp) with
      | some z =>
        scr := scr.fill y x n { ch := ' ', style := base }
        -- the formula is narrower than its cells: the slack goes next to a blank neighbour, so
        -- `$\mathbb{R}$.` reads `ℝ.`: flush right (5) before text after a blank,
        -- flush left (9) after text before a blank, else centred (1)
        let blank (c? : Option Char) : Bool := c?.all fun c => c == ' ' || c == '\t'
        let prevB := sp.start == 0 || blank m.chars[sp.start - 1]?
        let nextB := blank m.chars[sp.stop]?
        -- a formula the right edge cuts starts at its first cell, clipped before the `»` cell
        let cut := n < cells
        let place := if cut then 9 else if prevB && !nextB then 5 else if !prevB && nextB then 9
          else 1
        let clipW := if cut && w > 1 && m.cells > w then w - 1 else w
        let clip := some (l.text.x, l.text.y, clipW, l.text.h)
        scr := { scr with formulas := scr.formulas.push (s.texDraw z x y n 1 place clip) }
      | none => scr := drawMathCells scr y x n sp.tex base
      x := x + cells
      col := sp.stop
    | .text a b =>
      col := a
      for i in [a:b] do
        let ch := m.chars[i - m.base]!
        if x ≥ right then break
        let mut style : Style := base
        -- whether a layer before the diagnostics set the foreground (a token colour, the
        -- abbreviation, a formula's error): an information diagnostic keeps that colour
        let mut fgSet := false
        -- 3-4: token colour
        while h : si < spans.size do
          if spans[si].stop ≤ col then si := si + 1 else break
        if h : si < spans.size then
          let sp := spans[si]
          if sp.start ≤ col then
            let t := th.token sp.kind
            fgSet := t.fg != .default
            style := { style with fg := if t.fg == .default then style.fg else t.fg,
                                  bold := style.bold || t.bold, italic := style.italic || t.italic }
        -- 5
        if col ≥ trail then style := { style with bg := th.trailingWsBg }
        -- 6
        if hoverCols.1 ≤ col && col < hoverCols.2 then
          style := { style with bg := th.bgOr .hoverHighlightBg style.bg }
        if occ.any fun a => a ≤ col && col < a + occN then
          style := { style with bg := th.bgOr .selectionHighlightBg style.bg }
        -- the source of what is selected in the CAD view
        if fr.cadSpans.any (fun (a, b) => inRange a b line col) then
          style := { style with bg := fr.cadBg }
        -- 7: the selection, its blanks shown (VS Code's `renderWhitespace: selection`)
        let mut glyph := ch
        if selFrom ≤ col && col < selTo then
          style := { style with bg := selBg, reverse := th.selection.reverse }
          -- in the GUI: the terminal's own copy of the screen would carry the `·`
          if ch == ' ' && s.isGui then
            glyph := '·'
            style := { style with fg := wsFg }
        -- 8
        if finds.any (fun (a, b) => inRange a b line col) then
          style := match findCur with
            | some (a, b) =>
              if inRange a b line col then { style with bg := th.findCurrentBg }
              else { style with bg := th.findMatchBg }
            | none => { style with bg := th.findMatchBg }
        -- 9: the bracket pair, outlined in the GUI (`editorBracketMatch.border`)
        if brackets.contains col then
          style := { style with bold := true, bg := th.bracketMatchBg }
          if s.isGui then
            let edge := th.fgOr .bracketMatchBorder th.bracketMatchBg
            scr := { scr with decos := scr.decos.push (.box x y 1 1 edge) }
        -- 10
        if let some (a, b) := abbrev? then
          if a ≤ col && col < b then
            style := { style with underline := true, fg := th.abbrevFg }
            fgSet := true
        -- a formula KaTeX failed on: an error's squiggle
        if mathBad.any fun (a, b) => a ≤ col && col < b then
          style := { style with fg := (th.diag .error).fg, underline := true }
          fgSet := true
        -- 11: diagnostics last, most severe first (the first covering one wins); error and
        -- warning set the `std` severity fg, info keeps a colour an earlier layer set (by where
        -- the colour came from, never by comparing colours)
        for d in diags do
          if d.covers line col then
            let ds := th.diag d.severity
            let fg := match d.severity with
              | .info => if fgSet then style.fg else ds.fg
              | _ => ds.fg
            style := { style with fg, underline := ds.underline || style.underline }
            break
        -- a bidirectional or invisible character: its one-cell marker in the warning colour,
        -- with pixel chrome also boxed (VS Code's unicode highlight border); a control as every
        -- cell shows it (`Screen.safeChar`: a C0 control's picture, a C1 control as U+FFFD)
        let ch ← match Invisible.kind? glyph with
          | some k =>
            style := { style with fg := (th.diag .warning).fg }
            if s.pxGeom.isSome then
              scr := { scr with decos := scr.decos.push (.box x y 1 1 (th.diag .warning).fg) }
            pure (Invisible.marker k)
          | none => pure (if s.isGui then Screen.guiCellChar glyph else Screen.safeChar glyph)
        -- x advances by the cell width: a wide glyph and its continuation share the
        -- style (so an underline covers both), a zero-width mark is dropped, a wide glyph
        -- that does not fit before the right edge shows as a space
        let cw := charWidth ch
        if cw == 2 then
          if x + 2 > right then
            scr := scr.set y x { ch := ' ', style }
          else
            scr := scr.set y x { ch, style }
            scr := scr.set y (x + 1) { ch := ' ', style, cont := true }
        else if cw == 1 then
          scr := scr.set y x { ch, style }
        col := col + 1
        x := x + cw
  -- a line longer than the editor draws ends with VS Code's marker (`LineMap.overflowMark`), in the
  -- primary button's colours; otherwise the selected line break after the text
  if m.isCut then
    let bbg := th.bgOr .button th.accent.fg
    let mst : Style := { fg := ThemePalette.controlText th .button bbg, bg := bbg }
    let mark := " " ++ overflowMark m.len ++ " "
    if x < right then scr := scr.putStr y x mark mst (right - x)
    x := x + m.markCells
  else if selFrom ≤ col && col < selTo && x < right then
    scr :=
      scr.set y x { ch := ' ', style := { base with bg := selBg, reverse := th.selection.reverse } }
  -- `»` in the last column of a line cut on the right, `«` in the first when the
  -- view is scrolled right past the start of a non-empty line
  let mark : Style := { th.dim with bg := base.bg }
  -- indent guides in the leading blanks (never over a selected or diagnostic cell)
  -- with pixel chrome VS Code's guides: a 1 point line at the left edge of every indent
  -- level (columns 0, 2, 4 … inside the indentation), decorations in points
  -- the active guide (the block around the cursor) in `editor.indentGuideActive`
  let guideFg (c : Nat) : Color := match fr.activeGuide? with
    | some (ac, a, b) =>
      if c == ac && a ≤ line && line ≤ b then (th.get .indentGuideActive).fg else th.indentGuide.fg
    | none => th.indentGuide.fg
  if s.prefs.chrome.indentGuides && s.pxGeom.isSome && s.mode != .help then
    let ind := Chrome.indentOf s.buf line
    let mut c := 0
    while c < ind do
      if c ≥ s.scrollCol then
        let gx := l.text.x + (c - s.scrollCol)
        if gx ≥ right then break
        scr := { scr with decos := scr.decos.push (.vline gx y 1 .left (guideFg c)) }
      c := c + 2
  else if s.prefs.chrome.indentGuides then
    for c in Chrome.indentGuideCols s.buf line do
      if c < s.scrollCol then continue
      let gx := l.text.x + (c - s.scrollCol)
      if gx ≥ right then break
      if selFrom ≤ c && c < selTo then continue
      if diags.any (·.covers line c) then continue
      let cell := scr.get y gx
      if cell.ch != ' ' then continue
      scr := scr.set y gx { ch := '│', style := { cell.style with fg := guideFg c } }
  -- the GUI's outline of the focused group's cursor line while nothing is selected (VS Code's
  -- `current-line-exact`) in `editor.currentLineBorder`; a theme that leaves it unset (VS Code's
  -- presets that give the line a background) draws it in the colour of the cells under each edge.
  -- Its edges are the line's outer points, the left one on the text's left edge as VS Code's.
  -- In the unfocused group of a split it is drawn for a theme without a line background only, as
  -- VS Code draws it there. A background left at `.default` is resolved to the colour the backend
  -- draws there first: a decoration at `.default` would be painted in the decoration line's colour
  if s.isGui && line == cur.line && s.selection?.isNone && w > 0 &&
      (!s.drawingOther || th.currentLineBg == .default) then
    let edge := th.fgOr .currentLineBorder (ThemePalette.solidBg th base.bg)
    scr := { scr with decos := scr.decos ++ #[.hline y l.text.x w .top edge,
      .hline y l.text.x w .bottom edge, .vline l.text.x y 1 .left edge,
      .vline (l.text.x + w - 1) y 1 .right edge] }
  -- the error lens after the text and after the mark of a closed fold (never on a `»` row)
  let lensX := if (s.foldMark? line).isSome then x + 4 else x
  scr := drawLens scr s line y lensX right base.bg (w > 1 && m.cells > w) w
  if w > 1 && m.cells > w then
    scr := scr.set y (right - 1) { ch := '»', style := mark }
  if w > 1 && s.scrollCol > 0 && len > 0 then
    scr := scr.set y l.text.x { ch := '«', style := mark }
  return scr

/-- One editor row `r` that shows buffer line `scrollLine + r` (the sample of the theme editor). -/
private def drawEditorRow (scr : Screen) (s : State) (l : Layout) (r : Nat) : Screen :=
  drawEditorLine scr s l (EditorFrame.of s l s.scrollLine (s.scrollLine + l.text.h)) r
    (s.scrollLine + r)

/-- Math preview: block row `k` (from 1) below buffer line `line` on screen row `r`. It shows the
`k`-th display formula that ends on the line, indented two cells past the leading blanks of the
line. -/
private def drawMathBlockRow (scr : Screen) (s : State) (l : Layout) (r line k : Nat) : Screen :=
  match s.mathBlockAt? line k with
  | none => scr
  | some (sp, sub) =>
    let lead := ((s.buf.getLine sp.line).toList.takeWhile (· == ' ')).length + 2
    if lead < s.scrollCol then scr else
    let x := l.text.x + (lead - s.scrollCol)
    let right := l.text.x + l.text.w
    if x ≥ right || sub > 0 then scr else
    -- the formula over the block's rows (clipped to the text area), or KaTeX's message
    match s.mathSized? sp, s.mathError? sp with
    | some z, _ =>
      let clip := some (l.text.x, l.text.y, l.text.w, l.text.h)
      let (y, w, h) := (l.text.y + r, right - x, s.mathBlockRows sp)
      -- a formula taller than its block rows (`State.mathRowsMax`) is cut at them
      let cellH := (s.pxGeom.map (·.cellH)).getD 1
      let clip := if z.ascent + z.descent > h * cellH then State.cutRows clip y h else clip
      { scr with formulas := scr.formulas.push (s.texDraw z x y w h 2 clip) }
    | none, some e =>
      scr.putStr (l.text.y + r) x (State.mathErrorText e)
        { s.theme.dim with fg := (s.theme.diag .error).fg } (right - x)
    | none, none =>
      let n := listWidth (Ideil.Lang.TexUnicode.approx sp.tex).toList
      drawMathCells scr (l.text.y + r) x (min n (right - x)) sp.tex s.theme.editor

/-- The changed columns of the two lines of a changed diff row: `[a, b)` of the left line and
`[a, c)` of the right line. They are between the common start and the common end of the drawn parts
of the lines (`Ideil.Core.Text.shownPart`). A diff row stops where the lines of the editor stop. -/
def diffChange (l r : String) : (Nat × Nat) × (Nat × Nat) :=
  let a := (Text.shownPart l).toList.toArray
  let b := (Text.shownPart r).toList.toArray
  let pre := ((List.range (min a.size b.size)).takeWhile fun i => a[i]! == b[i]!).length
  let suf := ((List.range (min a.size b.size - pre)).takeWhile fun i =>
    a[a.size - 1 - i]! == b[b.size - 1 - i]!).length
  ((pre, a.size - suf), (pre, b.size - suf))

/-- One half of a diff row: `text` from `scrollCol` in `[x0, x0 + w)` on `bg`, its columns
`hl.1` to `hl.2` on `hl.3` (the changed text). Only the columns that fit are read, and none past
the line's drawn part (`Ideil.Core.Text.shownPart`). -/
private def drawDiffHalf (scr : Screen) (s : State) (y x0 w : Nat) (text : Option String)
    (bg : Option Color) (hl : Option (Nat × Nat × Color) := none) : Screen := Id.run do
  let base : Style := match bg with
    | some b => { s.theme.editor with bg := b }
    | none => s.theme.editor
  let mut scr := scr
  if bg.isSome then scr := scr.fill y x0 w { ch := ' ', style := base }
  let some t := text.map Text.shownPart | return scr
  let right := x0 + w
  let mut x := x0
  let mut col := s.scrollCol
  for ch in (Text.window t s.scrollCol (w + 1)).toList do
    let ch := Screen.safeChar ch
    let cw := charWidth ch
    if x + cw > right then break
    let style := match hl with
      | some (a, b, c) => if a ≤ col && col < b then { base with bg := c } else base
      | none => base
    if cw == 2 then
      scr := scr.set y x { ch, style }
      scr := scr.set y (x + 1) { ch := ' ', style, cont := true }
    else if cw == 1 then scr := scr.set y x { ch, style }
    x := x + cw
    col := col + 1
  if w > 1 && listWidth (Text.window t s.scrollCol (w + 1)).toList > w then
    scr := scr.set y (right - 1) { ch := '»', style := { s.theme.dim with bg := base.bg } }
  return scr

/-- Row `r` of a diff tab. The text area splits at `w / 2` into these parts:

* the left line, on `diffRemovedBg` for removed or changed rows;
* a `│`;
* the right line, on `diffAddedBg` for added or changed rows.

The gutter shows the line number of the right side and a dim `-` / `+` / `~`. -/
def drawDiffRow (scr : Screen) (s : State) (l : Layout) (d : DiffData) (r : Nat) : Screen :=
  Id.run do
  let i := s.scrollLine + r
  let some row := d.rows[i]? | return scr
  let th := s.theme
  let y := l.text.y + r
  let gx := l.gutter.x
  let numW := l.gutter.w - min l.gutter.w 2
  let numStyle : Style := if i == s.buf.cur.line then th.gutterCurrent else th.gutter
  let num := match row.right with | some j => toString (j + 1) | none => ""
  let mut scr := scr.putStr y gx (padLeft num numW) numStyle numW
  let mark := match row.kind with
    | .removed => '-' | .added => '+' | .changed => '~' | .equal => ' '
  scr := scr.set y (gx + numW + 1) { ch := mark, style := th.dim }
  let w := l.text.w
  if w < 3 then return scr
  let lw := w / 2
  let rw := w - lw - 1
  let lbg := if row.kind == .removed || row.kind == .changed then some th.diffRemovedBg else none
  let rbg := if row.kind == .added || row.kind == .changed then some th.diffAddedBg else none
  let lt := row.left.map fun j => d.left.getD j ""
  let rt := row.right.map fun j => d.right.getD j ""
  -- the changed text inside the lines (VS Code's `diffEditor.removedTextBackground` and
  -- `insertedTextBackground`): all of a removed or added line, the middle of a changed one
  let remBg := th.bgOr .diffRemovedTextBg th.diffRemovedBg
  let addBg := th.bgOr .diffAddedTextBg th.diffAddedBg
  let (lhl, rhl) : Option (Nat × Nat × Color) × Option (Nat × Nat × Color) := match row.kind with
    | .removed => ((lt.map fun t => (0, t.length, remBg)), none)
    | .added => (none, (rt.map fun t => (0, t.length, addBg)))
    | .changed =>
      let ((a, b), (c, e)) := diffChange (lt.getD "") (rt.getD "")
      (some (a, b, remBg), some (c, e, addBg))
    | .equal => (none, none)
  scr := drawDiffHalf scr s y l.text.x lw lt lbg lhl
  scr := scr.set y (l.text.x + lw) { ch := '│', style := th.dim }
  scr := drawDiffHalf scr s y (l.text.x + lw + 1) rw rt rbg rhl
  return scr

/-- An image tab. The gutter is blank. The first row has the toolbar `[Fit] [1:1] [+] [−]` and the
`fit`/`150%` indicator. The last row has `a.png 2×3 PNG 75 B`, or the last rows have the lines of a
generated image (`State.imageLines`: the standing that its file records as a quiet note, then the
source line). The rows between have the editor background. The GUI covers these rows with the
texture (`images`), and the terminal shows a centered `[image 2×3 PNG]` box there. When IDEiL
reads the file (`ImageInfo.checking`), the last row says `a.png checking…` and nothing else is
drawn. -/
def drawImage (scr : Screen) (s : State) (l : Layout) (info : ImageInfo) : Screen := Id.run do
  let th := s.theme
  let a := RunImage.area l
  if a.w == 0 || a.h == 0 then return scr
  let bg : Style := th.editor
  let mut scr := scr
  for r in [0:a.h] do scr := scr.fill (a.y + r) a.x a.w { ch := ' ', style := bg }
  let x0 := l.text.x
  let w := l.text.w
  for (bx, label, _) in RunImage.buttons do
    if bx + label.length ≤ w then
      scr := scr.putStr a.y (x0 + bx) label { th.accent with bg := th.editor.bg, bold := true }
  let ind := Image.scaleText s.cur.img.scalePct
  if RunImage.indicatorCol + ind.length ≤ w then
    scr := scr.putStr a.y (x0 + RunImage.indicatorCol) ind { th.dim with bg := th.editor.bg }
  if a.h ≥ 2 then
    scr :=
      match info.checking, info.source with
      | some _, _ =>
        scr.putStr (a.y + a.h - 1) x0 s!"{s.doc.path.fileName.getD s.doc.path.toString} checking…"
          { th.dim with bg := th.editor.bg } w
      | none, some _ => Id.run do
        -- the standing that the file records (a quiet note), then the source line
        let ls := s.imageLines l
        let top := a.y + a.h - ls.size
        let mut scr := scr
        for t in ls.standing, i in [0:ls.standing.size] do
          scr := scr.putStr (top + i) x0 t { th.dim with bg := th.editor.bg } w
        for t in ls.source, i in [0:ls.source.size] do
          scr := scr.putStr (top + ls.standing.size + i) x0 t
            { th.accent with bg := th.editor.bg } w
        return scr
      | none, none =>
        match info.unreadable with
        | some why => scr.putStr (a.y + a.h - 1) x0 why { th.dim with bg := th.editor.bg } w
        | none =>
          scr.putStr (a.y + a.h - 1) x0 (State.imageMessage s.doc.path info)
            { th.dim with bg := th.editor.bg } w
  let r := s.imageRect l
  if s.isGui || r.isEmpty || info.checking.isSome || info.unreadable.isSome then return scr
  let label := s!"[image {info.dimText}]"
  let bw := label.length + 4
  if bw > r.w || r.h < 3 then
    return scr.putStr (r.y + r.h / 2) r.x label { th.dim with bg := th.editor.bg } r.w
  let bx := r.x + (r.w - bw) / 2
  let by_ := r.y + (r.h - 3) / 2
  let line (l m r : String) : String := l ++ String.ofList (List.replicate (bw - 2) m.front) ++ r
  let st : Style := { th.dim with bg := th.editor.bg }
  scr := scr.putStr by_ bx (line "┌" "─" "┐") st
  scr := scr.putStr (by_ + 1) bx s!"│ {label} │" st
  scr := scr.putStr (by_ + 2) bx (line "└" "─" "┘") st
  return scr

/-- The picture of a CAD view, with pixel chrome: the 3D pass's target on the view's square in
points (`RunCad.squarePt`) when the pass drew the scene shown (its path names the draw, so a new
draw makes a new frame), else the texture of the CPU's picture on the picture's square
(`Cad.Pane.geom`) when a picture of the solid shown along the camera's direction is there. -/
def cadImages (s : State) (l : Layout) : Array ImageDraw := Id.run do
  let p := s.cadDrawn s.cur.cad
  if let some n := p.gpuShown? then
    let some g := RunCad.geom? l p | return #[]
    let (x, y, side) := RunCad.squarePt g
    if side == 0 then return #[]
    return #[{ path := s!"{n.target} {n.draws}", key := n.target, x, y, w := side, h := side,
               pt := true }]
  let some pic := p.shownPicture? | return #[]
  let some g := RunCad.geom? l p | return #[]
  let some (x, y, side) := g.quad? | return #[]
  if p.manualFrame then
    let (left, top, size) := RunCad.squarePt g
    return #[{ path := pic.key, key := pic.key, x := left, y := top, w := size, h := size,
               square? := some (x, y, side), pt := true }]
  return #[{ path := pic.key, key := pic.key, x := x.toNat, y := y.toNat,
             w := side, h := side, pt := true }]

/-- The texture of the GUI over the picture rows of an image tab (`State.imageRect`). It is keyed
by the bytes that the probe of the tab read (`ImageInfo.textureKey`). A CAD view has its picture
(`cadImages`) while its pixels are drawn (`RunCad.drawsPixels`), also below a menu or a list. An
image tab has no texture in these cases:

* in the terminal;
* when an overlay or the key reference covers the editor;
* when IDEiL reads the file of the tab (`ImageInfo.checking`: it is possible that the file is not a
  picture);
* when the file cannot be read now. -/
def images (s : State) (l : Layout) : Array ImageDraw :=
  if s.cur.kind.isCad then if RunCad.drawsPixels s l then cadImages s l else #[] else
  if !s.isGui || l.tooSmall || s.overlay.isSome || s.mode != .normal then #[] else
  let r := s.imageRect l
  let key? := match s.cur.kind with | .image i => i.textureKey | _ => none
  match key? with
  | none => #[]
  | some key =>
    if r.isEmpty then #[] else
    #[{ path := s.doc.path.toString, key, x := r.x, y := r.y, w := r.w, h := r.h,
        scalePct := s.cur.img.scalePct }]

/-- The other editor group's image tab. -/
def splitImages (s : State) (l : Layout) : Array ImageDraw :=
  if l.splitBorder.isEmpty then #[] else let s2 := s.inactiveLook; images s2 (layout s2)

/-- A Markdown preview tab. The gutter is blank. The first row has the toolbar
`Preview: a.md  [Edit source] [Open to the side]`. Below it are the rendered rows
(`Infoview.layoutLines md.rows`) from `scrollLine`. When the editor has the focus, the cursor row is
in the selection color. -/
def drawMarkdown (scr : Screen) (s : State) (l : Layout) (src : System.FilePath) : Screen :=
  Id.run do
  let th := s.theme
  let a := RunMarkdown.area l
  if a.w == 0 || a.h == 0 then return scr
  let mut scr := scr
  for r in [0:a.h] do scr := scr.fill (a.y + r) a.x a.w { ch := ' ', style := th.editor }
  let x0 := l.text.x
  let w := l.text.w
  scr := scr.putStr a.y x0 (RunMarkdown.displayName src) { th.dim with bg := th.editor.bg } w
  for (bx, label, _) in RunMarkdown.buttons src do
    if bx + label.length ≤ w then
      scr := scr.putStr a.y (x0 + bx) label { th.accent with bg := th.editor.bg, bold := true }
  let b := RunMarkdown.layoutAt s.cur w
  -- the display formulas whose head row is scrolled out above the first shown row
  scr := s.mathOverAbove scr (b.spans.getD · #[]) s.scrollLine 0 x0 (a.y + 1) w
    (some (x0, a.y + 1, w, a.h - 1))
  for r in [0:a.h - 1] do
    let i := s.scrollLine + r
    let some row := b.rows[i]? | break
    -- the formulas over their no-break spaces (`Markdown.LB.math`)
    scr :=
      s.mathOverRow scr (b.spans.getD i #[]) x0 (a.y + 1 + r) w (some (x0, a.y + 1, w, a.h - 1))
    let cur := s.focus == .editor && i == s.buf.cur.line
    for x in [0:min row.size w] do
      let c := row[x]!
      let st := c.style
      let st := { st with fg := if st.fg == .default then th.editor.fg else st.fg
                          bg := if st.bg == .default then th.editor.bg else st.bg }
      let st := if !cur then st else if th.selection.reverse then { st with reverse := true }
        else { st with bg := th.selection.bg }
      scr := scr.set (a.y + 1 + r) (x0 + x) { c with style := st }
  return scr

/-- A CAD view tab (`Ideil.UI.RunCad`). The gutter is blank. Row 0 has the toolbar, row 1 the
solids of the document (the one shown in brackets), then the picture's rows, which the GUI covers
with the picture and the edges (`images`, `PxCad.ops`) and which say so in the terminal, then three
rows: the view's label (the word "approximate"), its status, and the CAD worker's words after
`CAD worker:`, each on a row of its own. The picture of the CAD layout has no toolbar and no row of
solids, and its rows are shorter (`RunCad.layoutTexts`). -/
def drawCad (scr : Screen) (s : State) (l : Layout) : Screen := Id.run do
  let th := s.theme
  let a := RunCad.area l
  if a.w == 0 || a.h == 0 then return scr
  let p := s.cur.cad
  let mut scr := scr
  for r in [0:a.h] do scr := scr.fill (a.y + r) a.x a.w { ch := ' ', style := th.editor }
  let x0 := l.text.x
  let w := l.text.w
  let bg := th.editor.bg
  for (bx, label, _) in RunCad.buttonsOf p do
    if bx + label.length ≤ w then
      scr := scr.putStr a.y (x0 + bx) label { th.accent with bg, bold := true }
  if a.h ≥ 2 && !p.inLayout then
    scr := scr.putStr (a.y + 1) x0 RunCad.solidsLead { th.dim with bg } w
    for (x, t, i) in RunCad.solidLabels p do
      if x + t.length ≤ w then
        let st := if p.solids[i]?.any (some ·.decl == p.pick) then
            { th.accent with bg, bold := true }
          else { th.editor with bg }
        scr := scr.putStr (a.y + 1) (x0 + x) t st
  let pr := RunCad.pictureRect l p
  if pr.h > 0 && l.px.isNone then
    let t := "[the picture and the edges are drawn in the GUI window]"
    scr := scr.putStr (pr.y + pr.h / 2) (x0 + (w - min w t.length) / 2) t { th.dim with bg } w
  if a.h ≥ RunCad.topRows p + RunCad.infoRows p then
    let y := a.y + a.h - RunCad.infoRows p
    let warn := p.outOfDate || p.restricted.isSome || !(RunCad.missingText p).isEmpty
    let lines := match s.trialShown? p with
      | some r => RunCadPreview.infoLines p r w
      | none => RunCad.infoLines p w
    for ((t, k), i) in lines.zipIdx do
      let st := if k == 1 then
          (if warn then { (th.diag .warning) with bg } else { th.editor with bg })
        else if k == 4 then { (th.diag .warning) with bg }
        else { th.dim with bg }
      scr := scr.putStr (y + i) x0 t st w
  return scr

/-- Row `k` of the header of the row that has `line`, in cells: a mark for open or closed, the name,
the words after it, and at the right end the problems in the row and its state. The notes are on the
rows after the first. -/
private def drawRowHeader (scr : Screen) (s : State) (l : Layout) (r line k : Nat) : Screen :=
  Id.run do
  let some i := s.cur.fold.rowIdx? line | return scr
  let some v := (s.rowsShown (r + 1)).find? (·.idx == i) | return scr
  let y := l.text.y + r
  let x := l.gutter.x
  let w := l.text.x + l.text.w - x
  let th := s.theme
  -- a row of the selection and the header with the keyboard have its background, and the row of
  -- the caret a weaker one; a row that an undo changed is lit as a match of Find
  let base := if v.inSelection then { th.editor with bg := th.selection.bg, reverse :=
      th.selection.reverse }
    else if v.lit then { th.editor with bg := th.findMatchBg, bold := v.focused }
    else if v.focused then { th.editor with bg := th.selection.bg, reverse := th.selection.reverse,
                                             bold := true }
    else if v.selected then { th.editor with bg := th.bgOr .inactiveSelectionBg th.selection.bg }
    else th.editor
  let mut scr := scr.fill y x w { ch := ' ', style := base }
  let dim := { base with fg := th.dim.fg }
  let head := s.cur.fold.headerRows
  if k ≥ head then
    return scr.putStr y (x + 4) (v.notes.getD (k - head) "") dim (w - min w 5)
  if k > 0 then return scr
  let hd := v.header
  let tone : Style := match hd.tone with
    | .plain | .muted => dim
    | .warn => { base with fg := (th.diag .warning).fg }
    | .bad => { base with fg := (th.diag .error).fg }
    | .proved => { base with fg := (Chrome.markStyle th .proved).fg }
  let words : Array (String × Style) :=
    (if v.errors > 0 then #[(s!"E{v.errors}", { base with fg := (th.diag .error).fg })] else #[]) ++
    (if v.warnings > 0 then #[(s!"W{v.warnings}", { base with fg := (th.diag .warning).fg })]
      else #[]) ++
    (if v.hasSorry then #[("sorry", { base with fg := (th.diag .warning).fg })] else #[]) ++
    (if v.check.isEmpty then #[] else #[(v.check, dim)]) ++
    (if v.ticked then #[("✓✓", { base with fg := (Chrome.markStyle th .proved).fg })] else #[]) ++
    (if hd.state.isEmpty then #[] else #[(hd.state, tone)])
  let mut right := x + w - min w 1
  for (t, st) in words.reverse do
    let n := Ideil.Term.listWidth t.toList
    if right < x + n + 8 then break
    right := right - n
    scr := scr.putStr y right t st n
    right := right - 1
  let at_ := x + 1 + 2 * min hd.indent 8
  scr := scr.putStr y at_ (if v.row.isOpen then "▾" else "▸") dim 1
  let room := right - min right (at_ + 3)
  let name := ellipsize hd.name room
  scr := scr.putStr y (at_ + 2) name { (if hd.struck then dim else base) with bold := true } room
  let nx := at_ + 3 + Ideil.Term.listWidth name.toList
  if nx < right then
    let long := Ideil.Term.listWidth hd.detail.toList > right - nx
    let detail := if long && !hd.short.isEmpty then hd.short else hd.detail
    scr := scr.putStr y nx (ellipsize detail (right - nx)) dim (right - nx)
  return scr

/-- Screen row `r` of a text tab, which shows `part` of the group of buffer line `line`. -/
private def drawPart (scr : Screen) (s : State) (l : Layout) (fr : EditorFrame) (r line : Nat) :
    RowPart → Screen
  | .text =>
    let scr := drawEditorLine scr s l fr r line
    -- the mark after the head of a closed fold
    match s.foldMark? line with
    | some x => scr.putStr (l.text.y + r) (l.text.x + x) " ⋯ "
        { s.theme.dim with bg := s.theme.bgOr .inactiveSelectionBg s.theme.selection.bg } 3
    | none => scr
  | .math k => drawMathBlockRow scr s l r line k
  | .header k => if s.pxGeom.isSome then scr else drawRowHeader scr s l r line k
  | .block _ => scr

/-- The editor area: the painter of the tab kind. For a text or diff tab, it is the gutter and the
text rows (with the block rows of display math). -/
def drawEditor (scr : Screen) (s : State) (l : Layout) : Screen := Id.run do
  if s.cur.kind == .themeEditor then return ThemeEditor.draw scr s l drawEditorRow
  if s.cur.kind == .welcome then return Welcome.draw scr s l
  if s.cur.kind == .library then return Library.draw scr s l
  if let some info := s.cur.kind.image? then return drawImage scr s l info
  if let some src := s.cur.kind.markdownSrc? then return drawMarkdown scr s l src
  if s.cur.kind.isCad then return drawCad scr s l
  if s.cur.kind.isWeb then return RunWebTab.draw scr s l  -- toolbar + the native page
  let mut scr := scr
  -- math preview: rows through `viewRows` (one row per line without display math)
  let rows := s.viewRows l.text.h
  let fr := EditorFrame.of s l s.scrollLine (if s.folded then rows.stopLine + 1
    else s.scrollLine + l.text.h + 1)
  for r in [0:l.text.h] do
    scr := match s.cur.kind with  -- a diff tab draws side by side
      | .diff d => drawDiffRow scr s l d r
      | _ => match rows.rowAt r with
        | some (line, part) => drawPart scr s l fr r line part
        | none => scr
  return scr

/-- The `n` rows of a text tab after its text area (one by default), drawn at the screen rows under
it (from `l.text.y + l.text.h`). They are what a text area `n` rows taller shows in its last rows.
An editor that shows rows in part shows them at its bottom (`View.render`, `Screen.extra`). -/
def drawEditorAfter (scr : Screen) (s : State) (l : Layout) (n : Nat := 1) : Screen := Id.run do
  if s.cur.kind != .text then return scr
  let h := l.text.h
  let rows := s.viewRows (h + n)
  let fr := EditorFrame.of s l s.scrollLine (if s.folded then rows.stopLine + 1
    else s.scrollLine + h + n)
  let mut scr := scr
  for r in [h:h + n] do
    scr := match rows.rowAt r with
      | some (line, part) => drawPart scr s l fr r line part
      | none => scr
  return scr

end Ideil.UI
