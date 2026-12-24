/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.State.Nav
import Ideil.UI.State.Math
import Ideil.UI.State.Layout
import Ideil.UI.State.Access
import Ideil.UI.State.Doc
import Ideil.UI.State.Record
import Ideil.UI.Markdown

/-!
# Rendered math: hovers, targets and counts

Pure. This module gives the answers of the drawn formulas of the editor outside the frame itself:

* the formula under a screen cell, and the hover that a mouse at rest shows over it;
* the cell rectangles of the drawn formulas (the `math:<i>` targets of the scripted GUI);
* the counts of the formulas that LeAnTeX laid out and rejected (its `math` probe).

## Main definitions

* `mathSpanAtCell?` and `mathHover?`: the formula under a screen cell, and the hover that a mouse at
  rest shows over it. The hover shows the source, and the message of KaTeX for a formula that
  LeAnTeX rejects.
* `mathCellRects`: the cell rectangles of the drawn formulas.
* `mathCounts`: the formulas laid out and the formulas rejected.

## References

* `docs/design/math-renderer.md`: the formulas LeAnTeX lays out.
-/

namespace Ideil.UI

open Ideil.Core
open Ideil.Lang.MathScan (MathSpan)

namespace State

/-- The formula under screen cell (`col`, `row`) of the editor. This is a concealed formula, a
formula that LeAnTeX rejects (its source), or the display block that a block row shows. -/
def mathSpanAtCell? (s : State) (col row : Nat) : Option MathSpan := do
  if !s.mathActive then none
  let t := (layout s).text
  if col < t.x || row < t.y || col ≥ t.x + t.w then none
  let (line, part) ← (s.viewRows t.h).rowAt (row - t.y)
  if let .math k := part then return (← s.mathBlockAt? line k).1
  if part != .text then none
  let m := s.lineMap line
  let dc := col - t.x
  let mut acc := 0
  for seg in m.segs do
    match seg with
    | .conceal sp n =>
      if dc < acc + n then return sp
      acc := acc + n
    | .text a b =>
      let w := Ideil.Term.listWidth (m.chars.extract a b).toList
      if dc < acc + w then
        let c := m.toBuffer dc 0
        return ← (s.cur.math.on line).find? fun sp =>
          sp.singleLine && sp.start ≤ c && c < sp.stop && (s.mathError? sp).isSome
      acc := acc + w
  none

/-- The source of span `sp` as written (its lines joined). -/
def mathSource (s : State) (sp : MathSpan) : String :=
  if sp.singleLine then
    String.ofList (((s.buf.getLine sp.line).toList.drop sp.start).take (sp.stop - sp.start))
  else
    let first := String.ofList ((s.buf.getLine sp.line).toList.drop sp.start)
    let mid := (List.range (sp.stopLine - sp.line - 1)).map fun i => s.buf.getLine (sp.line + 1 + i)
    let last := String.ofList ((s.buf.getLine sp.stopLine).toList.take sp.stop)
    "\n".intercalate (first :: mid ++ [last])

/-- The hover that a mouse at rest shows over the formula at (`col`, `row`). It has the source, and
the message of KaTeX for a formula that LeAnTeX rejects. -/
def mathHover? (s : State) (col row : Nat) : Option HoverState := do
  let sp ← s.mathSpanAtCell? col row
  let doc := match s.mathError? sp with
    | some e => mathErrorText e
    | none => ""
  let h : UIHover := { signature := s.mathSource sp, doc }
  return Hover.ofAnswer h ⟨sp.line, sp.start⟩ (byMouse := true) (layout s).text.w

/-- The formulas of the Markdown preview (`Markdown.render`). The value is `none` when the math
preview is off. Otherwise it tells how each formula is drawn (`mathLook?`): the layout of LeAnTeX,
its message, or in the terminal the approximation. -/
def mdLook (s : State) : Option Markdown.MathLook := s.mathLook?

/-- The cell rectangles (x, y, w, h) of the drawn formulas of the editor, in screen order. First
come the concealed inline spans, then the display blocks. These are the `math:<i>` targets of the
scripted GUI. -/
def mathCellRects (s : State) : Array (Nat × Nat × Nat × Nat) := Id.run do
  if !s.mathActive then return #[]
  let t := (layout s).text
  let rows := s.viewRows t.h
  let mut out := #[]
  for h : r in [0:rows.rows.size] do
    let (line, part) := rows.rows[r]
    if part == .text then
      let m := s.lineMap line
      let mut x := 0
      for seg in m.segs do
        if x ≥ t.w then break
        match seg with
        | .conceal _ n =>
          if n > 0 && x < t.w then out := out.push (t.x + x, t.y + r, min n (t.w - x), 1)
          x := x + n
        | .text a b =>
          x := x + Ideil.Term.listWidth ((m.chars.extract a b).toList)
    else if let some (sp, 0) := (match part with
        | .math k => s.mathBlockAt? line k | _ => none) then
      let lead := Ideil.Core.Text.leadingSpaces (s.buf.getLine sp.line) + 2
      if lead ≥ s.scrollCol && lead - s.scrollCol < t.w then
        out := out.push
          (t.x + lead - s.scrollCol, t.y + r, t.w - (lead - s.scrollCol), s.mathBlockRows sp)
  return out

/-- The formulas that LeAnTeX knows in the GUI (`texCache`): the number laid out and the number
rejected (the `math` probe of the scripted GUI). In the terminal, both are zero. -/
def mathCounts (s : State) : Nat × Nat :=
  if !s.mathLeanOn then (0, 0) else
  s.texCache.fold (init := (0, 0)) fun (r, f) _ e => match e with
    | .ok _ => (r + 1, f)
    | .error _ => (r, f + 1)

end State

end Ideil.UI
