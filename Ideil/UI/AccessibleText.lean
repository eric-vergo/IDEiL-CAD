/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.Composition
import Ideil.UI.Update

/-!
# Source text for accessibility

No program of the product uses this module yet, and no window gives its text to macOS: IDEiL makes
no claim of support for a screen reader. The tests hold the positions and the edits.

The snapshot shares the buffer lines. Only a query forces the UTF-16 index. Each logical line
includes its following LF, if present. A storage newline has no position in the editor. Character
navigation can use the platform's composed character ranges. A source position must always be on
a scalar boundary.
-/

namespace Ideil.UI.AccessibleText

open Ideil.Core

/-- A half-open range in UTF-16 code units from the start of the text. -/
structure Range where
  /-- The first unit. -/
  location : Nat
  /-- The number of units. -/
  length : Nat
deriving BEq, Repr

/-- Convert signed native arguments without mapping a negative index or NSNotFound to a caret. -/
def Range.ofNative? (location length : Int) : Option Range := do
  guard (0 ≤ location && 0 ≤ length && location < 0x7fffffffffffffff)
  return ⟨location.toNat, length.toNat⟩

/-- Count the initial entries of a sorted table that satisfy a monotone predicate. -/
private def countBefore (size : Nat) (before : Nat → Bool) : Nat := Id.run do
  let mut lo := 0
  let mut hi := size
  for _ in [0:size] do
    if lo ≥ hi then break
    let mid := (lo + hi) / 2
    if before mid then lo := mid + 1 else hi := mid
  return lo

/-- Code point columns that need two units. ASCII lines need no scan. -/
private def pairs (t : String) : Array Nat := Id.run do
  if t.length == t.utf8ByteSize then return #[]
  let mut out := #[]
  let mut col := 0
  for c in t do
    if c.toNat > 0xffff then out := out.push col
    col := col + 1
  return out

/-- The logical lines, their absolute starts, and the supplementary character columns. -/
structure Index where
  /-- The editable text with the displayed composition. -/
  lines : Array String
  /-- Absolute UTF-16 offsets of the start of each line. -/
  starts : Array Nat
  /-- Code point columns of supplementary characters on each line. -/
  wide : Array (Array Nat)
  /-- Number of UTF-16 units, including line separators. -/
  length : Nat

/-- Index the lines on demand. Reuse the Unicode tables of unchanged rows when available. -/
private def build (lines : Array String) (cache : Option Index) : Index := Id.run do
  let mut starts := #[]
  let mut wide := #[]
  let mut n := 0
  for t in lines do
    let i := starts.size
    let saved := cache.bind fun old => do
      guard (samePtr (← old.lines[i]?) t)
      old.wide[i]?
    let ps := match saved with | some ps => ps | none => pairs t
    starts := starts.push n
    wide := wide.push ps
    n := n + t.length + ps.size + 1
  return ⟨lines, starts, wide, n - 1⟩

/-- The range of a logical line. The last line can be empty. -/
def Index.line? (x : Index) (i : Nat) : Option Range := do
  let a ← x.starts[i]?
  return ⟨a, x.starts.getD (i + 1) x.length - a⟩

/-- The absolute offset of a buffer position. -/
def Index.offset? (x : Index) (p : Pos) : Option Nat := do
  guard (p.col ≤ (← x.lines[p.line]?).length)
  let ps ← x.wide[p.line]?
  return (← x.starts[p.line]?) + p.col + countBefore ps.size (fun i => ps[i]! < p.col)

/-- The position at a scalar boundary, including EOF. The LF belongs to the preceding line. -/
def Index.position? (x : Index) (offset : Nat) : Option Pos := do
  guard (offset ≤ x.length)
  let line := countBefore x.starts.size (fun i => x.starts[i]! ≤ offset) - 1
  let unit := offset - (← x.starts[line]?)
  let ps ← x.wide[line]?
  let n := countBefore ps.size (fun i => ps[i]! + i < unit)
  guard (n == 0 || ps[n - 1]! + n != unit)
  return ⟨line, unit - n⟩

/-- Convert both endpoints. Refuse an overrun or a split surrogate pair at either end. -/
def Index.positions? (x : Index) (r : Range) : Option (Pos × Pos) := do
  guard (r.location ≤ x.length && r.length ≤ x.length - r.location)
  return (← x.position? r.location, ← x.position? (r.location + r.length))

/-- The ordered range between two positions. -/
def Index.range? (x : Index) (a b : Pos) : Option Range := do
  let i ← x.offset? a
  let j ← x.offset? b
  return ⟨min i j, max i j - min i j⟩

/-- Read just the requested range. -/
def Index.string? (x : Index) (r : Range) : Option String := do
  let (a, b) ← x.positions? r
  let first ← x.lines[a.line]?
  if a.line == b.line then return Text.window first a.col (b.col - a.col)
  let mut text := Text.dropCol first a.col
  for i in [a.line + 1:b.line] do
    text := text.push '\n' ++ (← x.lines[i]?)
  return text.push '\n' ++ Text.takeCol (← x.lines[b.line]?) b.col

/-- An immutable view of one source tab. The shell advances the epoch on focus or modal changes,
including changes that restore the same tab and selection before a queued action runs. -/
structure Snapshot where
  /-- The shell's publication epoch. -/
  epoch : Nat
  /-- The editor group. -/
  group : Nat
  /-- The tab identity. -/
  uid : Nat
  /-- The tab's edit generation. -/
  generation : Nat
  /-- Source lines before composition. A change to their text invalidates queued actions. -/
  source : Array String
  /-- The actual caret, independent of selection direction. -/
  caret : Pos
  /-- The other endpoint of the selection. -/
  anchor : Option Pos
  /-- True if source text has keyboard focus. -/
  focused : Bool
  /-- True if text replacement is disabled for the tab. -/
  readOnly : Bool
  /-- True during input method composition, including when the caret is offscreen. -/
  composing : Bool
  /-- The marked text that the frame shows. -/
  marked : Option Ideil.Term.Composition
  /-- The index of the displayed text. Only a text query forces it. -/
  index : Thunk Index

/-- Prepare a source area from the active group or its `inactiveLook`. Pass the frame before
`Composition.apply`. The optional cache is the last index that a query forced. -/
def snapshot? (s : State) (l : Layout) (frame : Ideil.Term.Screen) (epoch : Nat)
    (cache : Option Index := none) : Option Snapshot := do
  let d ← s.docs[s.active]?
  guard (d.kind.hasTextCaret && d.uid != 0)
  let focused := !s.drawingOther && s.mode == .normal && s.editorTakesText
  let composing := !s.drawingOther && !s.composition.text.isEmpty
  let marked := if composing && focused && (Composition.caret? s l frame).isSome then
      some s.composition else none
  let b := d.buf
  let p := b.cur
  let index := Thunk.mk fun _ =>
    match marked with
    | some c =>
      let a := { p with col := p.col - c.replaces }
      build (((b.deleteRange a p).insertText c.text).lines) cache
    | none =>
      match cache with
      | some x => if samePtr x.lines b.lines then x else build b.lines cache
      | none => build b.lines none
  return ⟨epoch, s.activeGroup, d.uid, d.editGen, b.lines, p, d.anchor, focused, d.readOnly,
    composing, marked, index⟩

/-- The selected text range or the insertion point. The marked clause takes precedence. -/
def Snapshot.selection? (v : Snapshot) : Option Range := do
  let x := v.index.get
  let some c := v.marked | x.range? (v.anchor.getD v.caret) v.caret
  let base ← x.offset? { v.caret with col := v.caret.col - c.replaces }
  let a := min c.start c.text.length
  let t := Text.takeCol c.text a
  let u := Text.window c.text a (min c.len (c.text.length - a))
  return ⟨base + t.length + (pairs t).size, u.length + (pairs u).size⟩

/-- True when a queued selection still targets the same focused source and selection. -/
private def current (v : Snapshot) (s : State) (epoch : Nat) : Bool :=
  v.epoch == epoch && v.focused && !v.composing && !s.drawingOther && s.mode == .normal &&
    s.editorTakesText && s.composition.text.isEmpty && v.group == s.activeGroup &&
    v.uid != 0 && v.uid == s.cur.uid && v.generation == s.cur.editGen &&
    sameLines v.source s.buf.lines && v.caret == s.buf.cur &&
    v.anchor == s.anchor && v.readOnly == s.readOnly

/-- Set the explicit range, with the caret at the end. An empty range clears the anchor. -/
def Snapshot.select? (v : Snapshot) (s : State) (epoch : Nat) (r : Range) :
    Option (State × Array Cmd) := do
  guard (current v s epoch)
  let (a, b) ← v.index.get.positions? r
  let st := { (s.setOverwriteArmed false).clearMessage with
    completion? := none, completionPending? := none, chord? := none, hover? := none,
    centerJump := false }
  -- (a place in the text, so the keyboard comes into it)
  let st := st.modifyFold ({ · with parked? := none, rowAnchor? := none })
  let (st, cmds) := (st.setAnchor (some a)).moveSel (a != b) (·.setCursor b)
  return (st.findRefresh.ensureVisible.dropStaleAbbrev, cmds)

/-- Replace the current selection through the editor's paste command, in one undo step. -/
def Snapshot.replace? (v : Snapshot) (s : State) (epoch : Nat) (text : String) :
    Option (State × Array Cmd) := do
  guard (current v s epoch && !s.readOnly)
  let st := { s with completion? := none, completionPending? := none, chord? := none }
  return st.update (.key (.paste text))

/-- The half-open source spans of the visible text rows before the input method draws.
Use the layout for this group. Omit display blocks, markers and glyphs that a scroll
indicator obscures. Include an empty line as a caret position. The result is for a geometry query
outside the frame path. -/
def visibleSource (s : State) (l : Layout) : Array (Pos × Pos) := Id.run do
  let w := if s.cur.kind.isDiff then l.text.w - (l.text.w / 2 + 1) else l.text.w
  if w == 0 || !s.cur.kind.hasTextCaret then return #[]
  let mut spans := #[]
  for (line, part) in (s.viewRows (l.text.h + s.textRowsAfter l)).rows do
    if part != .text then continue
    let m := s.lineMap line
    -- The diff draws only the right marker. A cut line in a diff has no long-line button.
    let cells := if s.cur.kind.isDiff then m.cells - m.markCells else m.cells
    let right := if w > 1 && cells > w then w - 1 else w
    let left := w > 1 && !s.cur.kind.isDiff && m.origin > 0 && m.len > 0
    if left && right ≤ 1 then continue
    -- Past the first cell, the nearest boundary skips a wide glyph with a hidden first
    -- cell. A concealed formula can be wider than two cells. Skip it as a whole.
    let start := if !left then m.origin else if m.isIdentity then m.toBuffer 1 1 else
      m.origin + countBefore (m.drawnEnd - m.origin) (fun i => m.toDisplay (m.origin + i) < 1)
    let last := min m.drawnEnd (m.toBuffer right 0)
    let stop := if m.toDisplay last > right then m.toBuffer (m.toDisplay (last - 1)) 0 else last
    if start < stop || (m.len == 0 && m.origin == 0) then
      spans := spans.push (⟨line, start⟩, ⟨line, stop⟩)
  return spans

end Ideil.UI.AccessibleText
