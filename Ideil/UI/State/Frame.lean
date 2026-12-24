/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.State.Fold
import Ideil.UI.State.Layout
import Ideil.UI.State.Engine
import Ideil.UI.HoverFlow
import Ideil.UI.PanelRows

/-!
# Frame preparation

The step before each frame and the decoration hooks that it serves:

* the find matches and the current match;
* the pending unicode abbreviation;
* the symbols around the cursor (`enclosingScan`, `EditorDoc.enclosingSyms`,
  `EditorDoc.refreshEnc`);
* `prepareFrame`, which brings the highlight data of the two editor groups up to date for the next
  `render`.

## Implementation notes

The views are pure functions of the state, and they do not run the lexer. All expensive data that a
frame must have is computed one time here, before `render`, and cached in the tab. This is the lexer
cache, the spans of the visible rows, the bracket match, the math spans and the symbols around the
cursor. The "layer" numbers in the docstrings are the decoration layers of `View.decorations`.
-/

namespace Ideil.UI

open Ideil.Core

namespace State

/-! ### Decoration hooks -/

/-- The find matches to highlight (layer 7): those on the visible rows, when the bar is open and its
matches are for the active document. -/
def findMatches? (s : State) : Option (Array (Pos × Pos)) :=
  s.find?.bind fun f =>
    if f.query.isEmpty || f.forPath != s.doc.path then none
    else
      let (first, stop) := s.shownLines (layout s).text.h
      some (Find.visible f.hits first (stop - first))

/-- The current find match (layer 7, `findCurrentBg`). -/
def findCurrent? (s : State) : Option (Pos × Pos) :=
  s.find?.bind fun f => if f.forPath != s.doc.path then none else f.currentMatch?

/-- True if Unicode abbreviations apply in the active tab (enabled, and its language keeps
them: Lean, Markdown). The quick pick's abbreviations stay global. -/
def abbrevOn (s : State) : Bool := s.abbrevEnabled && s.cur.lang.abbrevs

/-- A pending unicode abbreviation: start of the `\` and its length in codepoints (layer 9), from
`EditorDoc.abbrev?`. -/
def pendingAbbrev? (s : State) : Option (Pos × Nat) :=
  match s.cur.abbrev? with
  | some p => if s.abbrevOn && p.valid s.buf then some (p.start, p.len) else none
  | none => none

/-! ### Symbols around the cursor -/

/-- A cheap fingerprint of a symbol array (its size and five spread rows). -/
def symbolsFp (ss : Array UISymbol) : UInt64 := Id.run do
  let n := ss.size
  let mut h : UInt64 := hash n
  for i in [0, n / 4, n / 2, 3 * n / 4, n - min n 1] do
    if let some x := ss[i]? then
      h := mixHash h (mixHash (hash x.name)
        (mixHash (hash x.range.1.line) (mixHash (hash x.range.2.line) (hash x.depth))))
  return h

/-- The indices into `ss` of the symbols around `p`, outermost first. These are the innermost symbol
whose range contains `p` (in preorder, the last such symbol) and its ancestors. The ancestors are
earlier symbols of smaller depth that contain it.

The symbols are in preorder, so they are sorted by their start. A binary search finds the last
symbol that starts at or before `p`. The walk goes back from there. It stops at a top-level symbol
that ends before `p`, because then no earlier symbol can contain `p`. -/
def enclosingIdx (ss : Array UISymbol) (p : Pos) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut depth : Option Nat := none
  let mut lo := 0
  let mut hi := ss.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if decide (ss[mid]!.range.1 ≤ p) then lo := mid + 1 else hi := mid
  let mut i := lo
  while i > 0 do
    i := i - 1
    let x := ss[i]!
    if !(decide (x.range.1 ≤ p) && decide (p < x.range.2)) then
      if x.depth == 0 && decide (x.range.2 ≤ p) then break
      continue
    match depth with
    | none => out := out.push i; depth := some x.depth
    | some d => if x.depth < d then out := out.push i; depth := some x.depth
    if depth == some 0 then break
  return out.reverse

/-- The symbols around `p`, outermost first (`enclosingIdx`'s symbols). -/
def enclosingScan (ss : Array UISymbol) (p : Pos) : Array UISymbol :=
  (enclosingIdx ss p).map (ss[·]!)

/-- The cache entry for the cursor `p` and the symbols `ss` of fingerprint `fp`. It has the symbols
around the cursor and the index of the innermost one. -/
def encEntry (ss : Array UISymbol) (fp : UInt64) (p : Pos) :
    Pos × UInt64 × Array UISymbol × Option Nat :=
  let ix := enclosingIdx ss p
  (p, fp, ix.map (ss[·]!), ix.back?)

/-- `enclosingScan` of the cursor, from the frame's cache when it is current. -/
def _root_.Ideil.UI.EditorDoc.enclosingSyms (d : EditorDoc) : Array UISymbol :=
  match d.encCache with
  | some (p, fp, xs, _) =>
    if p == d.buf.cur && fp == symbolsFp d.symbols then xs else enclosingScan d.symbols d.buf.cur
  | none => enclosingScan d.symbols d.buf.cur

/-- The index into `symbols` of the innermost symbol that the cursor is in. It comes from the cache
of the frame when that is current. Else a binary search finds it, never a scan of the symbols before
it. -/
def _root_.Ideil.UI.EditorDoc.currentSymIdx? (d : EditorDoc) : Option Nat :=
  match d.encCache with
  | some (p, fp, _, i?) =>
    if p == d.buf.cur && fp == symbolsFp d.symbols then i?
    else (enclosingIdx d.symbols d.buf.cur).back?
  | none => (enclosingIdx d.symbols d.buf.cur).back?

/-- Computes the cache again when the cursor or the symbols changed. -/
def _root_.Ideil.UI.EditorDoc.refreshEnc (d : EditorDoc) : EditorDoc :=
  let fp := symbolsFp d.symbols
  match d.encCache with
  | some (p, f, _, _) =>
    if p == d.buf.cur && f == fp then d
    else { d with encCache := some (encEntry d.symbols fp d.buf.cur) }
  | none => { d with encCache := some (encEntry d.symbols fp d.buf.cur) }

/-! ### The frame step -/

/-- Brings the highlight data of the active document up to date for the next `render`. It runs the
lexer on the lines up to the last visible row (and the cursor line). It computes the spans of the
visible rows with the semantic overlay, and the matching bracket pair at the cursor. This is the
only place that runs the lexer. The two shells call it immediately before `render` (`App.tickOnce`).
-/
def prepareFrameGroup (s : State) : State :=
  (s.modifyDoc fun d =>
    let d := d.refreshEnc
    -- a language change starts the cache over
    let d := if d.hl.lang != d.lang then { d with hl := d.hl.reset d.lang } else d
    let lines := d.buf.lines
    let n := lines.size
    -- the rows after the text area that show in part (scrolled by part of a row, or the points
    -- under the last whole row)
    let h := (layout s).text.h + max (if d.scrollSub > 0 then 1 else 0) (s.textRowsAfter)
    -- the lines on screen; with hidden lines among them, only the drawn ones are lexed for colors
    let rows? := if d.fold.map.isEmpty then none else some (s.viewRows h)
    let first := min ((rows?.map (·.top)).getD d.scrollLine) n
    let stop := min ((rows?.map (·.stopLine)).getD (d.scrollLine + h)) n
    let cur := d.buf.cur
    -- the caches taken out of the tab first, so that each is unshared while it is brought up to
    -- date
    let (hl, math0) := (d.hl, d.math)
    let d := { d with hl := {}, math := {} }
    -- at most `far.budget` lines lexed here; visible lines farther down from the guessed window
    let need := max (stop - 1) cur.line
    let hl := (hl.ensure lines need hl.far.budget).view lines first stop
    let spansOf (l : Nat) : Array Ideil.Lang.Lex.Span :=
      let text := lines[l]!
      let sp := (Ideil.Lang.Scan.scanLine d.lang (hl.startState l) text).1
      match d.semTokens with
      | some t => if d.lang.hasEngine then Ideil.Lang.Lex.overlay sp (t.forLine n l text) else sp
      | none => sp
    let vis := match rows? with
      | none => (Array.range (stop - first)).map fun r => spansOf (first + r)
      | some v => v.rows.foldl (init := Array.replicate (stop - first) #[]) fun vis (l, part) =>
        if part == .text && first ≤ l && l < stop then vis.set! (l - first) (spansOf l) else vis
    let key := some (hl.gen, cur)
    let (bracket?, bracketKey) := if hl.bracketKey == key then (hl.bracket?, key)
      else (Ideil.Edit.Brackets.matchAt lines hl.startOfLean cur d.buf.hint, key)
    -- math preview: the spans of the lines lexed above
    let kind := if s.mathPreview && d.kind == .text then
        Ideil.Lang.MathScan.DocLang.ofLang d.lang
      else .none
    let math := if kind == .none && math0.kind == .none then math0
      else math0.ensure kind hl.gen lines hl.startState (min need hl.valid)
        (hl.diffSince math0.gen) hl.far.budget
    -- (the math window starts in the lexer's: its lexer states are known from there)
    let (math, _) := math.view kind hl.gen lines hl.startState first stop hl.far.mathLookback
      (if hl.prov.isEmpty then 0 else hl.provFrom) hl.far.windowMax (hl.valid, hl.provFrom)
    -- lines shown from a guess: the shell asks for the catch-up (`LexAhead`)
    let wants := (stop > 0 && stop - 1 > hl.valid) || (kind != .none && stop > math.valid)
    { d with hl := { hl with visFrom := first, vis, visGen := hl.gen, bracket?, bracketKey, wants },
             math })
  |> fun s' =>
    -- math preview: an edit can change the block rows above the caret; keep the caret on screen
    if !s'.mathActive || s'.cur.math.gen == s.cur.math.gen then s' else
    let p := s'.buf.cur
    let h := (layout s').text.h
    if p.line < s'.scrollLine || p.line ≥ s'.scrollLine + h || s'.folded ||
        ((s'.viewRows h).rowOf? p.line).isSome then s'
    else s'.ensureVisible

/-- The scan of bidirectional and invisible characters of each text tab, brought up to its text.
Only lines that changed after the last frame are read again. A tab whose scan describes its same
lines is not read (one pointer comparison: `Invisible.Scan.update` keeps the lines that it was
brought to). A tab can be loaded again from the disk when a different tab is shown. Such a tab is
compared one time, in the first frame after the reload. It is not compared on each tick until it is
shown. -/
def refreshInvisible (s : State) : State :=
  s.mapAllDocs fun d =>
    if d.kind != .text then d else
    if Ideil.Core.samePtr d.invisible.snap d.buf.lines then d else
    -- the highlight cache describes this text (always, once `prepareFrame` saw the tab): the change
    -- since the scan's own version comes from its log
    let known := Ideil.Core.sameLines d.hl.snap d.buf.lines
    let diff? := if known then d.invisible.tag.bind d.hl.diffSince else none
    let inv := d.invisible
    let d := { d with invisible := {} }
    { d with invisible := { inv.update d.buf.lines diff? with
                            tag := if known then some d.hl.gen else none } }

/-! ### Formulas LeAnTeX lays out -/

/-- Formula `tex` laid out into `texCache`, with its ops made for the em that it is drawn at
(`texEmFor`). The state does not change when the ops are already there. -/
def texEnsure (s : State) (tex : String) (display : Bool) : State :=
  let k := TexMath.key tex display
  let old := s.texCache[k]?
  match old.getD (TexMath.layout tex display s.texAdv s.texMacros.defs) with
  | .error m => if old.isSome then s else { s with texCache := s.texCache.insert k (.error m) }
  | .ok l =>
    let em := s.texEmFor l display
    let dpi := s.mathDpi
    match old, l.sized with
    | some _, some z => if z.em == em && z.dpi == dpi then s else
        { s with texCache := s.texCache.insert k (.ok (l.ensure em dpi)) }
    | _, _ => { s with texCache := s.texCache.insert k (.ok (l.ensure em dpi)) }

/-- The formulas on rows `[first, first + n)` of the rows of a pane, laid out (`texEnsure`). `spans`
is `Infoview.Built.spans`, that of the Markdown preview or of the infoview. Thus a frame that draws
those rows finds them in `texCache`, whatever the cache dropped. -/
def texEnsureRows (s : State) (spans : Array (Array (Nat × Nat × SpanRef)))
    (first n : Nat) : State := Id.run do
  let mut s := s
  for i in [first:first + n] do
    for (_, _, ref) in spans.getD i #[] do
      if ref.isMath then
        if let some (t, d) := ref.name?.bind TexMath.ofKey? then s := s.texEnsure t d
  return s

/-- The formulas of the active tab that the next frame draws, laid out (`texEnsure`):

* those of the editor, from the first row on screen to the rows after the text area, line by line.
  Thus the block rows that the display formulas of a line take are known before the rows below it
  are counted;
* those of a Markdown preview: all of them one time after each render, unless it has more than half
  of `texKeep`. Also those of its rows on screen in each frame (`texEnsureRows`). The second covers
  the time after the cache started again, and a preview of more formulas.

The work is the lines on screen, whatever the length of the document. Past `texKeep` formulas, the
cache starts again. The caret is kept on screen when new block rows above it pushed it off. -/
def prepareTexGroup (s : State) : State := Id.run do
  if !s.mathLeanOn || !s.mathPreview then return s
  let n0 := s.texCache.size
  let mut s := if n0 > texKeep then { s with texCache := {} } else s
  if s.mathActive then
    let h := (layout s).text.h + max 1 s.textRowsAfter
    let mut rows := 0
    let map := s.cur.fold.map
    let mut l := map.owner s.scrollLine
    while rows < h && l < s.buf.lineCount do
      if !map.hides l then
        for sp in s.cur.math.on l do
          if sp.display || sp.singleLine then s := s.texEnsure sp.tex sp.display
        rows := rows + s.mathExtraRows l
      rows := rows + map.groupSize l
      l := map.next l
  if s.cur.kind.isMarkdown && !s.cur.md.texWarm then
    if 2 * s.cur.md.math.size ≤ texKeep then
      for (t, d) in s.cur.md.math do s := s.texEnsure t d
    s := s.modifyDoc fun d => { d with md := { d.md with texWarm := true } }
  if s.cur.kind.isMarkdown then
    -- the rows on screen, as the last render wrapped them (the painter's rows, or at another
    -- width the same formulas a few rows away: `RunMarkdown.layoutAt`)
    s := s.texEnsureRows s.cur.md.built.spans s.scrollLine (layout s).text.h
  if s.texCache.size == n0 || !s.mathActive then return s
  let p := s.buf.cur
  let th := (layout s).text.h
  if p.line < s.scrollLine || p.line ≥ s.scrollLine + th || s.folded ||
      ((s.viewRows th).rowOf? p.line).isSome then return s
  return s.ensureVisible

/-- The infoview of the active tab, laid out for the next frame when its last layout does not fit.
This occurs when its contents, width, theme or the way formulas are drawn changed
(`Infoview.layFits`). The formulas of its messages are laid out first (`texEnsure`). An infoview
that is only scrolled lays out nothing: the frame takes the layout kept in the tab
(`Infoview.buildAll`). -/
def prepareInfoLay (s : State) : State := Id.run do
  let rc := (layout s).infoview
  if rc.isEmpty || rc.w < 2 then return s
  let w := rc.w - 1
  let l := s.infoLine
  let ds := s.shownDiags s.cur
  let st := s.infoState
  if st.layFits s.theme w ds l then
    -- fitted by value only (equal arrays sent again): the kept layout takes the new objects, so
    -- later frames compare pointers
    let s := match st.lay?.bind (·.refresh? st w ds) with
      | some c => s.modifyDoc fun d => { d with info := { d.info with lay? := some c } }
      | none => s
    return infoRowsLaid s rc.h w
  let mut s := s
  -- the messages' formulas laid out first, so that the rows know their cells
  let fs := if st.look?.isSome then Infoview.messageFormulas st.messagesAt else #[]
  if s.mathLeanOn then
    for (t, d) in fs do s := s.texEnsure t d
  let st := s.infoState
  let lay := Infoview.Lay.make st s.theme w ds l
  return infoRowsLaid (s.modifyDoc fun d => { d with info := { d.info with lay? := some lay } })
    rc.h w
where
  /-- The formulas of the rows of the infoview on screen, laid out (`texEnsureRows`), `h` rows `w`
  cells wide. These are the title row and the body rows from the scroll, as `drawInfoview` takes
  them. -/
  infoRowsLaid (s : State) (h w : Nat) : State :=
    let st := s.infoState
    if !s.mathLeanOn || st.look?.isNone then s else
    let b := Infoview.buildAll st s.theme w
    let body := b.rows.size - min b.rows.size 1
    let first := 1 + min st.scroll (body - min body (h - 1))
    (s.texEnsureRows b.spans 0 1).texEnsureRows b.spans first (h - min h 1)

/-- This function does these steps:

1. It puts each position kept as a row and a part of it in its normal form (`normRowSubs`, because a
   zoom changes the row height).
2. It runs `prepareFrameGroup` and `prepareTexGroup` for the focused group and for the visible tab
   of the other group.
3. It runs `refreshInvisible` for each text tab.
4. It lays out the infoview (`prepareInfoLay`).
5. It puts the wheel view of the panel list in its normal form against the list shown
   (`panelViewNorm`).
6. It lays out the hover (`PxHover.prepareHoverFlow`). -/
def prepareFrame (s : State) : State :=
  let s := s.normRowSubs.fitRows.prepareFrameGroup.prepareTexGroup
  let s := if s.isSplit then s.swapped.fitRows.prepareFrameGroup.prepareTexGroup.swapped else s
  PxHover.prepareHoverFlow s.refreshInvisible.prepareInfoLay.panelViewNorm
    (ensure := fun s t d => if s.mathLeanOn then s.texEnsure t d else s)

end State

end Ideil.UI
