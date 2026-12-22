/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.Buffer
import Ideil.UI.Theme
import Ideil.Term.Screen
import Ideil.Term.Input
import Ideil.Core.Text
import Ideil.UI.RowScroll
import Ideil.Core.LineDiff
import Ideil.Lang.MathScan

/-!
# Infoview

The Lean infoview of VS Code, as text. It has a title row, then these sections:

* **Tactic state**: one collapsible block for each goal (header, hypotheses, `⊢ target`);
* **Expected type**: term goals;
* **Messages**: the diagnostics that cover the cursor line, as full text;
* **All messages**: the full file, collapsed by default.

`render` is pure. It gives one row of exactly `width` cells for each screen row (row 0 is the
title). `rowToggles` comes from the same builder (`lines`), so its row indexes always agree with
those of `render`. `View.drawInfoview` keeps the title on top and draws body rows from `scroll`.

The goal types are UI mirrors of `Ideil.Engine.Goal` and `Hyp` (this module must not import
`Lean.*`), and `EngineBridge.uiGoalsOf` converts them. `Diag` and `wrapLine` are here (not in
`State.lean`), because the infoview needs them and `State` imports the infoview.

## References

* `docs/design/lean-features.md`: the tagged goal text and the goal hover.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

/-- A diagnostic over the half-open range `[start, stop)` (0-based line, codepoint column). -/
structure Diag where
  /-- Where it starts. -/
  start : Pos
  /-- Where it ends (exclusive). -/
  stop : Pos
  /-- Error, warning or information. -/
  severity : Severity
  /-- The message. It can have more than one line. -/
  message : String
deriving Repr, BEq, DecidableEq, Inhabited

/-- Splits `cs` into pieces of at most `w` items. It breaks at `isSpace` items when it can.
Continuation pieces start with 4 `pad`s. This is the algorithm of `wrapLine`. It is generic, so the
infoview can wrap styled characters with exactly the same breaks.

A piece can also end before a `breakBefore` item. Nothing is removed there: it is a place where a
formula can break. Items `joined` to the item before them are never separated (the cells of a
formula between those places). Such a run that does not fit goes to the next piece as a whole. A run
that does not fit a piece of its own stays in its piece as a whole, past `w` items. A run that
follows only spaces does the same. The caller clips these runs. -/
def wrapItems {α : Type} (w : Nat) (pad : α) (isSpace : α → Bool) (cs : List α)
    (indent : Nat := 4) (joined : α → α → Bool := fun _ _ => false)
    (breakBefore : α → Bool := fun _ => false) : Array (List α) := Id.run do
  let w := max w 8
  let indent := min indent (w / 2)
  -- the items as an array, read by index from the current piece's start: each piece costs its
  -- room (and the joined run it ends at), not the rest of the line
  let xs := cs.toArray
  let n := xs.size
  let get (i : Nat) : α := xs.getD i pad
  -- the end of the joined run that item `i` belongs to
  let runEnd (i : Nat) : Nat := Id.run do
    let mut e := i + 1
    for j in [i + 1:n] do
      if joined (get (j - 1)) (get j) then e := j + 1 else break
    return e
  let mut out : Array (List α) := #[]
  let mut pos := 0
  let mut first := true
  -- every piece takes at least one item, so `n + 1` rounds reach the end
  for _ in [0:n + 1] do
    let ind := if first then [] else List.replicate indent pad
    let room := w - ind.length
    let rest := n - pos
    if rest ≤ room then return out.push (ind ++ (xs.extract pos n).toList)
    -- the last space in the first `room` items, but not at its very start
    let mut cut := room
    for k in [1:room] do
      if isSpace (get (pos + k)) then cut := k
    -- or later: the last place a formula may break, the piece ending before it
    let mut brk : Option Nat := none
    for p in [1:room + 1] do
      if p < rest && breakBefore (get (pos + p)) then brk := some p
    cut := match brk with
      | some p => if p > cut || cut == room then p else cut
      | none => cut
    -- a joined run is not parted: the piece ends before it, or holds all of it when only
    -- spaces come before it
    if cut == room && room < rest && room > 0 &&
        joined (get (pos + room - 1)) (get (pos + room)) then
      let mut start := room - 1
      for t in [0:room - 1] do
        let k := room - 1 - t
        if joined (get (pos + k - 1)) (get (pos + k)) then start := k - 1 else break
      let spaces := (List.range start).all fun k => isSpace (get (pos + k))
      cut := if spaces then runEnd (pos + start) - pos else start
    out := out.push (ind ++ (xs.extract pos (pos + cut)).toList)
    pos := pos + cut
    -- the spaces after the piece are dropped
    for k in [pos:n] do
      if isSpace (get k) then pos := k + 1 else break
    if pos ≥ n then return out
    first := false
  return out

/-- Splits `line` into pieces of at most `w` codepoints. It breaks at spaces when it can.
Continuation pieces are indented by 4 spaces (as Lean indents long hypotheses). -/
def wrapLine (w : Nat) (line : String) : Array String :=
  (wrapItems w ' ' (· == ' ') line.toList).map String.ofList

/-! ### Tagged goal text -/

/-- A span of printed goal text (`Ideil.Engine.Span`): `[start, stop)` codepoints on one line of
the text of the part. `kind` is `const`, `local`, `keyword`, `sort`, `literal`, `mvar` or `other`,
and `name?` is the constant of a `const` span. -/
structure UISpan where
  /-- The first codepoint. -/
  start : Nat
  /-- The codepoint after the last codepoint. -/
  stop : Nat
  /-- What the span is (`const`, `local`, …). -/
  kind : String
  /-- The full name of the constant, for a `const` span. -/
  name? : Option String := none
deriving Repr, BEq, DecidableEq, Inhabited

/-- Which part of a goal (`Ideil.Engine.GoalPart`): the target, the type of hypothesis bundle `i`,
or its `let` value. -/
inductive UIGoalPart where
  /-- The target of the goal. -/
  | target
  /-- The type of hypothesis bundle `i`. -/
  | hyp (i : Nat)
  /-- The `let` value of hypothesis bundle `i`. -/
  | value (i : Nat)
deriving Repr, BEq, DecidableEq, Inhabited

/-- A span that the user can hover, as the infoview shows it. It has the goal, the part, and the
start `(line, col)` of the span in the printed text of the part (what `NavKind.goalHover` sends).
-/
structure SpanRef where
  /-- The index of the goal. -/
  goal : Nat
  /-- The part of the goal. -/
  part : UIGoalPart
  /-- The line of the span in the printed text of the part (0-based). -/
  line : Nat
  /-- The start column of the span there (codepoints). -/
  col : Nat
  /-- The kind of the span (`UISpan.kind`). -/
  kind : String
  /-- The full name of the constant, for a `const` span. -/
  name? : Option String := none
deriving Repr, BEq, Inhabited

/-- True if the span is that of a formula (`math`, `mathBlock`), drawn over its cells and not
hovered. -/
def SpanRef.isMath (r : SpanRef) : Bool := r.kind == "math" || r.kind == "mathBlock"

/-- True if a hover can say something about the kind of the span (`other` and `keyword` answer
`none`). -/
def UISpan.hoverable (sp : UISpan) : Bool := sp.kind != "other" && sp.kind != "keyword"

/-- A hypothesis bundle (`Ideil.Engine.Hyp` without `Lean.*`). -/
structure UIHyp where
  /-- The names that share the type of the bundle (`a b : Nat`). -/
  names : Array String
  /-- The printed type. -/
  type : String
  /-- The printed `let` value, if it is one. -/
  value? : Option String := none
  /-- True if the type is a class (an instance hypothesis). -/
  isInstance : Bool := false
  /-- True if the bundle is not in the previous tactic state (`+`). -/
  isInserted : Bool := false
  /-- True if the bundle is gone in the next tactic state (`-`). -/
  isRemoved : Bool := false
  /-- The spans for each line of `type` (`#[]`: none, for example with the external engine). -/
  typeSpans : Array (Array UISpan) := #[]
  /-- The spans for each line of `value?`. -/
  valueSpans : Array (Array UISpan) := #[]
deriving Repr, BEq, DecidableEq, Inhabited

/-- One goal (`Ideil.Engine.Goal`). `goalPrefix = ""` marks a plain pseudo-goal from the `goalsAt`
text of the external engine. Its lines are shown as they are. -/
structure UIGoal where
  /-- The case name of the goal, if it has one. -/
  userName? : Option String := none
  /-- The hypotheses, in order. -/
  hyps : Array UIHyp := #[]
  /-- The printed target. -/
  type : String
  /-- What comes before the target (`⊢ `, or `""` for a plain pseudo-goal). -/
  goalPrefix : String := "⊢ "
  /-- True if the goal is not in the previous tactic state (`+`). -/
  isInserted : Bool := false
  /-- True if the goal is gone in the next tactic state (`-`). -/
  isRemoved : Bool := false
  /-- The spans for each line of `type`. -/
  typeSpans : Array (Array UISpan) := #[]
deriving Repr, BEq, DecidableEq, Inhabited

/-- The goals at a position (`Ideil.Engine.StructuredGoals`). `note?` replaces "No goals" when
there is nothing to show for a different reason (nothing at the cursor, no engine). -/
structure UIGoals where
  /-- The goals. -/
  goals : Array UIGoal := #[]
  /-- True if this is the expected type of a term, not a tactic state. -/
  isTermGoal : Bool := false
  /-- Shown instead of "No goals" (nothing at the cursor, no engine). -/
  note? : Option String := none
  /-- True if there are no goals and the enclosing declaration is done (`Goals accomplished ✓`). -/
  accomplished : Bool := false
deriving Repr, BEq, DecidableEq, Inhabited

/-- The plain-text projection (`EditorDoc.goalsText`): goals separated by a blank line. -/
def UIGoals.toLines (g : UIGoals) : Array String :=
  if g.goals.isEmpty then #[g.note?.getD "No goals"] else
  let one (x : UIGoal) : Array String :=
    let hs := x.hyps.foldl (fun acc h =>
      acc.push (" ".intercalate h.names.toList ++ " : " ++ h.type ++
        ((h.value?.map (" := " ++ ·)).getD ""))) #[]
    hs ++ ((x.goalPrefix ++ x.type).splitOn "\n").toArray
  let body := g.goals.foldl (init := #[]) fun acc x =>
    (if acc.isEmpty then acc else acc.push "") ++ one x
  if g.isTermGoal then #["expected type:"] ++ body else body

namespace Infoview

/-- A collapsible section of the infoview. -/
inductive Section
  /-- The tactic state (the goals). -/
  | tacticState
  /-- The expected type of a term. -/
  | expectedType
  /-- The messages of the cursor (or pinned) line. -/
  | messages
  /-- Each message of the file (collapsed by default). -/
  | allMessages
deriving BEq, DecidableEq, Repr, Inhabited

/-- What a click or Enter on a row toggles (or presses). -/
inductive Toggle where
  /-- Collapses or expands a section. -/
  | section (s : Section)
  /-- Collapses the hypotheses of a goal. -/
  | goal (i : Nat)
  /-- The `⌖` (pin) button of the title (`prefs.chrome.infoButtons`, `titleButtonAt`). -/
  | pin
  /-- The `‖` (pause) button of the title. -/
  | pause
  /-- The bottom `[ Restart File ]` row. -/
  | restart
  /-- A Markdown preview heading (block index `i`, see `Ideil.UI.Markdown.render`). -/
  | mdHeading (i : Nat)
deriving BEq, DecidableEq, Repr, Inhabited

/-- The part of a line in the infoview. The pixel GUI draws these parts:

* section heads in the UI font with a twistie;
* goal heads with a twistie;
* message heads with their severity icon;
* the restart row as a button. -/
inductive LineRole
  /-- A usual row. -/
  | plain
  /-- A section head. -/
  | section
  /-- The head of a goal (its case name). -/
  | goalHead
  /-- The head of a message, with its severity. -/
  | message (sev : Severity)
  /-- The restart button row. -/
  | restart
deriving BEq, Repr, Inhabited

/-- All that `render` and the keys of the pane need, one entry for each row. -/
structure Built where
  /-- The cells of the rows. -/
  rows : Array (Array Cell) := #[]
  /-- The toggle of each row (the first row of its line). -/
  toggles : Array (Option Toggle) := #[]
  /-- The jump target of each row (each row of its line). -/
  targets : Array (Option Pos) := #[]
  /-- The spans that the user can hover, for each row, as `[c0, c1)` cell columns. -/
  spans : Array (Array (Nat × Nat × SpanRef)) := #[]
  /-- The line role of each row (`LineRole`). Each row of a line has the role of that line. -/
  roles : Array LineRole := #[]
  /-- The logical line of each row (its index in the lines laid out). -/
  lines : Array Nat := #[]
deriving BEq, Inhabited

/-! ## Formulas and the layout cache -/

/-- How the GUI draws a formula of a pane (`MathLook`). -/
inductive MathAns where
  /-- Drawn as `key` over `cells` cells (inline) or `rows` rows (display). An inline formula can
  break after one of the `breaks` cells. The breaks are between its parts, after a relation or a
  binary operator at its top level, as a browser breaks the output of KaTeX. `breaks` increases, and
  each value is in `(0, cells)`. -/
  | drawn (key : String) (cells rows : Nat) (breaks : Array Nat := #[])
  /-- The renderer rejected it with `msg`. The pane shows its source, marked as the editor marks it.
  -/
  | failed (msg : String)
  /-- Not drawn (yet). The pane shows its source or its approximation. -/
  | pending
deriving Repr, BEq, Inhabited

/-- The drawing of a formula in a pane, for its TeX and if it is display math. -/
abbrev MathLook := String → Bool → MathAns

/-- The cells of an inline formula, `cells` no-break spaces. -/
def mathCells (cells : Nat) : String := String.ofList (List.replicate cells '\u00A0')

/-- The places where an inline formula `cells` wide, whose first cell is at codepoint `a` of its
line, can break (`Line.breaks`). These are `a` plus each of `breaks` in `(0, cells)`, one time
each, in increasing order. -/
def mathBreaksAt (a cells : Nat) (breaks : Array Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut last := 0
  for b in breaks do
    if b ≤ last || b ≥ cells then continue
    out := out.push (a + b)
    last := b
  return out

/-- The style in which a pane shows the source of a rejected formula: the error color, underlined
(as the editor marks one). -/
def mathFailStyle (th : Theme) : Style := { fg := (th.diag .error).fg, underline := true }

/-- What the rows of an infoview depend on in addition to the theme:

* its contents;
* the fields of the title;
* the width;
* the drawing of the formulas (`mathSig`). This value changes each time that the drawing of a
  formula can change.

IDEiL compares the arrays by pointer first (`Ideil.Core.sameOrEq`). The same object costs one
comparison, which is what an unchanged infoview gives to each frame. -/
structure LayKey where
  /-- The goals. -/
  goals : UIGoals := {}
  /-- The messages of the line of the cursor. -/
  messagesAt : Array Diag := #[]
  /-- Each message of the file. -/
  allMessages : Array Diag := #[]
  /-- The collapsed sections and goals. -/
  collapsed : Array Toggle := #[]
  /-- The position that the goals are for. -/
  pos : Pos := ⟨0, 0⟩
  /-- The pinned position. -/
  pinned : Option Pos := none
  /-- The flags of the title: stale, paused, buttons, restart, pixel GUI. -/
  flags : Nat := 0
  /-- The file name for the title. -/
  file : String := ""
  /-- The width in cells. -/
  width : Nat := 0
  /-- The drawing of the formulas (`InfoviewState.mathSig`). It is 0 when no formulas are drawn. -/
  mathSig : UInt64 := 0
deriving Inhabited

/-- True if the two keys describe the same rows (pointers first, then contents). -/
def LayKey.fits (a b : LayKey) : Bool :=
  a.width == b.width && a.flags == b.flags && a.pos == b.pos && a.pinned == b.pinned &&
    a.mathSig == b.mathSig && a.file == b.file && sameOrEq a.collapsed b.collapsed &&
    sameOrEq a.goals b.goals && sameOrEq a.messagesAt b.messagesAt &&
    sameOrEq a.allMessages b.allMessages

/-- A laid-out infoview: its rows (`built`) for `key` in `theme`. The theme is the object itself,
and a theme change makes a new one. It also holds the diagnostics and the line from which its
messages were taken, so that the next frame takes the same message arrays (`State.infoState`). -/
structure Lay where
  /-- What the rows were laid out for. -/
  key : LayKey
  /-- The theme that the styles of the rows come from. -/
  theme : Theme
  /-- The rows. -/
  built : Built
  /-- The diagnostics of the document, as IDEiL shows them (`State.shownDiags`), from which the
  messages were taken. -/
  diags : Array Diag := #[]
  /-- The line that the messages are for. -/
  line : Nat := 0
deriving Inhabited
/-- The infoview of one document: its goals and messages, and what is pinned, collapsed, scrolled
and selected. IDEiL keeps it for each tab (`EditorDoc.info`). `State.infoState` adds the fields of
each frame. -/
structure InfoviewState where
  /-- The goals last received. -/
  goals : UIGoals := {}
  /-- The position that the goals are for (cursor, or pinned). -/
  pos : Pos := ⟨0, 0⟩
  /-- The pinned position (`⌖`). The infoview shows it instead of the position of the cursor. -/
  pinned : Option Pos := none
  /-- The diagnostics whose range covers the cursor (or pinned) line. -/
  messagesAt : Array Diag := #[]
  /-- The full file. -/
  allMessages : Array Diag := #[]
  /-- The collapsed sections and goals. -/
  collapsed : Array Toggle := #[.section .allMessages]
  /-- The first body row shown (the title row stays on top). -/
  scroll : Nat := 0
  /-- (GUI) The hundredths of a point of the first body row shown that the wheel scrolled out above
  the body, for the first row `subAt`. The value is less than the cell height. Each other change of
  `scroll` shows full rows again (`subShown`). -/
  scrollSub : Nat := 0
  /-- The first body row that `scrollSub` belongs to. -/
  subAt : Nat := 0
  /-- The selected row (`render` indexing, ≥ 1 after focus), for Enter. -/
  sel : Nat := 0
  /-- True if the pane has the keyboard focus (`State.infoState` sets it on each frame). -/
  focused : Bool := false
  /-- True if the engine became busy after the goals arrived. -/
  stale : Bool := false
  /-- True if auto-show occurred (or the user toggled the pane) for this document. -/
  autoShown : Bool := false
  /-- The span cursor on the selected row (index into its spans that the user can hover,
`rowSpans`). -/
  spanSel : Option Nat := none
  /-- True if the buttons of the chrome are shown (`State.infoState` copies
  `prefs.chrome.infoButtons`), and the file name for the title. -/
  buttons : Bool := false
  /-- True if the `[ Restart File ]` row is shown (not on a read-only tab, because there is no
  engine there). -/
  restart : Bool := true
  /-- The file name for the title. -/
  file : String := ""
  /-- True if the pane is paused (`‖`). There are no goal requests while it is paused (the shown
  goals stay). -/
  paused : Bool := false
  /-- True if the pixel GUI draws the pane (`PxInfoBody`). Then hypothesis names, the turnstile and
  case labels are in the infoview slots of the theme (the `lean4.infoView.*` colors of the Lean 4
  extension). The goal text is in `infoview.goal`. The terminal keeps its styles (`false`). -/
  gui : Bool := false
  /-- (GUI, the math preview on) The formulas of the messages as they are drawn
  (`State.infoState`). `none` means the text of the messages as it is. -/
  look? : Option MathLook := none
  /-- A fingerprint of what `look?` answers (the engine, the geometry, the known drawings). -/
  mathSig : UInt64 := 0
  /-- The last layout (`State.prepareFrame`), used while it fits (`buildAll`). -/
  lay? : Option Lay := none
deriving Inhabited

/-! ## Styles (local, so that `Theme` needs no fields of its own for them) -/

/-- `⊢ target` rows: bold cyan. -/
def targetStyle : Style := { fg := Color.cyan, bold := true }
/-- Inserted hypotheses and goals (`+`): bold green. -/
def insertedStyle : Style := { fg := Color.green, bold := true }
/-- Removed hypotheses and goals (`-`): bold bright red. -/
def removedStyle : Style := { fg := .bright 1, bold := true }

/-- The severity color for the `error:` heads of messages. It is never plain red, because the pty
tests read a red fg as an editor diagnostic. -/
def severityStyle (th : Theme) (s : Severity) : Style := { fg := th.messageFg s, bold := true }

/-- The infoview colors of the Lean 4 extension, from the slots of the theme:

* `.goal-hyp` names;
* `.goal-vdash` (bold, `<strong>`);
* `.goal-case`;
* the goal text in the foreground of the editor. -/
def slotFg (th : Theme) (sl : ThemeSlot) (d : Style) : Style :=
  match (th.get sl).fg with | .default => d | c => { fg := c }
/-- Hypothesis names (`.goal-hyp`). -/
def hypStyle (th : Theme) : Style := slotFg th .infoHyp {}
/-- The turnstile (`.goal-vdash`, bold). -/
def turnstileStyle (th : Theme) : Style :=
  { slotFg th .infoTurnstile targetStyle with bold := true }
/-- Case labels (`.goal-case`, bold). -/
def caseStyle (th : Theme) : Style := { slotFg th .infoCase th.header with bold := true }
/-- The goal text. -/
def goalStyle (th : Theme) : Style := slotFg th .infoGoal {}

/-! ## The row builder -/

/-- One logical line before the wrap. It has styled segments, the fill style for the rest of the
row, and the toggle on its first row. It also has the diagnostic start to which a click or Enter on
any of its rows jumps (the rows of `Messages` and `All messages`). -/
structure Line where
  /-- The styled text. -/
  segs : Array (String × Style)
  /-- The style of the cells of the row after the text. -/
  fill : Style := {}
  /-- What a click or Enter on its first row toggles. -/
  toggle : Option Toggle := none
  /-- Where a click or Enter on any of its rows jumps (the start of a message). -/
  target : Option Pos := none
  /-- The indent of continuation rows (the target of a goal wraps under its text, to the right of
  `⊢ `). -/
  indent : Nat := 4
  /-- The spans that the user can hover, as `[start, stop)` codepoint offsets into the concatenated
`segs`. -/
  spans : Array (Nat × Nat × SpanRef) := #[]
  /-- The codepoint offsets in formula spans before which the formula can break (a row can end
  there), in increasing order. -/
  breaks : Array Nat := #[]
  /-- What the line is, for the drawing of it by the pixel GUI (`PxInfoBody`). -/
  role : LineRole := .plain
deriving Inhabited

private def ln (segs : Array (String × Style)) (fill : Style := {})
    (toggle : Option Toggle := none) : Line := { segs, fill, toggle }

/-- True if `t` is collapsed. -/
def isCollapsed (st : InfoviewState) (t : Toggle) : Bool := st.collapsed.contains t

private def arrow (st : InfoviewState) (t : Toggle) : String :=
  if isCollapsed st t then "▸ " else "▾ "

open Ideil.Core.Text (plural)

/-- ` File.lean:69:83` (1-based line and column). -/
def titleBase (st : InfoviewState) : String :=
  let f := if st.file.isEmpty then "Infoview" else st.file
  s!" {f}:{st.pos.line + 1}:{st.pos.col + 1}"

/-- The title row: ` Infoview  Ln L, Col C  [pinned]  (updating…)`. -/
def titleLine (st : InfoviewState) (th : Theme) : Line :=
  if st.buttons then
    -- ` File.lean:69:83  ⌖ ‖`, a button in `accent` while it is on
    let on (b : Bool) : Style := if b then { th.accent with bold := true } else th.header
    let stale := if st.stale then #[("  (updating…)", th.dim)] else #[]
    ln (#[(titleBase st, th.header), ("  ", th.header), ("⌖", on st.pinned.isSome),
      (" ", th.header),
      ("‖", on st.paused)] ++ stale)
  else
  let base := s!" Infoview  Ln {st.pos.line + 1}, Col {st.pos.col + 1}"
  let pin := if st.pinned.isSome then #[("  [pinned]", th.header)] else #[]
  let stale := if st.stale then #[("  (updating…)", th.dim)] else #[]
  ln (#[(base, th.header)] ++ pin ++ stale)

/-- The button under cell column `c` of the title row (`⌖` pin, `‖` pause). Each button takes its
cell and the cell after it. -/
def titleButtonAt (st : InfoviewState) (c : Nat) : Option Toggle :=
  if !st.buttons then none else
  let x := Ideil.Term.listWidth (titleBase st).toList + 2
  if c + 1 ≥ x && c ≤ x then some .pin
  else if c == x + 2 || c == x + 3 then some .pause
  else none

/-- The style of a span of kind `kind` on a row whose default style is `base`:

* `const`: the semantic function color;
* `local`: the semantic variable color;
* `keyword` and `sort`: the keyword token;
* `literal`: the number token;
* `mvar`: `infoStale`;
* `other`: the row's own style.

Bold stays when the row is bold (targets). -/
def spanStyle (th : Theme) (base : Style) (kind : String) : Style :=
  let tok (k : Ideil.Lang.Lex.Kind) : Style :=
    let t := th.token k
    { base with fg := t.fg, bold := base.bold || t.bold, italic := t.italic }
  match kind with
  | "const" => tok .function
  | "local" => tok .variable
  | "keyword" | "sort" => tok .keyword
  | "literal" => tok .number
  | "mvar" => { base with fg := th.infoStale.fg }
  | _ => base

/-- `text` (lines separated by `\n`, `spans` for each line) as styled segments. It also gives its
spans that the user can hover, as codepoint offsets into `text` shifted by `off`. Without spans,
it gives one segment. -/
def spanSegs (th : Theme) (base : Style) (text : String) (spans : Array (Array UISpan))
    (goal : Nat) (part : UIGoalPart) (off : Nat) :
    Array (String × Style) × Array (Nat × Nat × SpanRef) := Id.run do
  if spans.isEmpty then return (#[(text, base)], #[])
  let lines := (text.splitOn "\n").toArray
  let mut segs : Array (String × Style) := #[]
  let mut refs : Array (Nat × Nat × SpanRef) := #[]
  let mut lineStart := off
  for li in [0:lines.size] do
    let line := lines[li]!
    let cs := line.toList
    let mut col := 0
    for sp in spans.getD li #[] do
      if sp.start < col || sp.stop > cs.length || sp.start ≥ sp.stop then continue
      if sp.start > col then
        segs :=
          segs.push (String.ofList ((cs.drop col).take (sp.start - col)), base)
      segs :=
        segs.push (String.ofList ((cs.drop sp.start).take (sp.stop - sp.start)),
        spanStyle th base sp.kind)
      if sp.hoverable then
        refs := refs.push (lineStart + sp.start, lineStart + sp.stop,
          { goal, part, line := li, col := sp.start, kind := sp.kind, name? := sp.name? })
      col := sp.stop
    if col < cs.length then segs := segs.push (String.ofList (cs.drop col), base)
    if li + 1 < lines.size then segs := segs.push ("\n", base)
    lineStart := lineStart + cs.length + 1
  return (segs.filter (!·.1.isEmpty), refs)

/-- The total codepoints of the segments. -/
def segsLen (segs : Array (String × Style)) : Nat := segs.foldl (· + ·.1.length) 0

/-- Line `j` of `text` with its spans, as segments and refs offset by `off`. -/
def lineSegs (th : Theme) (base : Style) (text : String) (spans : Array (Array UISpan))
    (j : Nat) (goal : Nat) (part : UIGoalPart) (off : Nat) :
    Array (String × Style) × Array (Nat × Nat × SpanRef) :=
  let line := ((text.splitOn "\n").toArray).getD j ""
  let (segs, refs) :=
    spanSegs th base line (if spans.isEmpty then #[] else #[spans.getD j #[]]) goal part off
  (segs, refs.map fun (a, b, r) => (a, b, { r with line := j }))

/-- The lines of a goal: the header at indent 3, the hypotheses and the target at indent 5.
Hypothesis types, `let` values and targets have the colors of their spans, and carry `spans` that
the user can hover. The text is exactly what it was without spans. -/
def goalLines (st : InfoviewState) (th : Theme) (i : Nat) (g : UIGoal) (single : Bool) : Array
    Line :=
  Id.run do
  let t := Toggle.goal i
  let name := match g.userName? with | some n => s!"case {n}" | none => s!"goal {i + 1}"
  let mut out := #[]
  -- a lone unnamed plain goal needs no header (external engine text)
  if !(single && g.userName?.isNone && g.goalPrefix.isEmpty) then
    out :=
      out.push { ln #[("   " ++ arrow st t, {}),
      (name, if st.gui then caseStyle th else th.header)] {} (some t) with role := .goalHead }
  let mark (ins rem : Bool) : String × Style :=
    if ins then ("   + ", insertedStyle) else if rem then ("   - ", removedStyle) else ("     ", {})
  if !isCollapsed st t then
    for hi in [0:g.hyps.size] do
      let h := g.hyps[hi]!
      let st' := if h.isInstance then th.dim else {}
      -- the names in `infoview.hyp` (the infoview's `.goal-hyp`) in the pixel GUI
      let nameSt := if st.gui && !h.isInstance then hypStyle th else st'
      let names := " ".intercalate h.names.toList
      let tl := (h.type.splitOn "\n").toArray
      for j in [0:tl.size] do
        let lead : Array (String × Style) :=
          if j == 0 then #[mark h.isInserted h.isRemoved, (names, nameSt), (" : ", st')]
          else #[("     ", {}), (String.ofList (List.replicate (names.length + 3) ' '), st')]
        let (ts, trefs) := lineSegs th st' h.type h.typeSpans j i (.hyp hi) (segsLen lead)
        let mut segs := lead ++ ts
        let mut refs := trefs
        -- the value goes after the type's last line (as one piece, newlines and all)
        if j + 1 == tl.size then
          if let some v := h.value? then
            let lead2 := segs.push (" := ", st')
            let (vs, vrefs) := spanSegs th st' v h.valueSpans i (.value hi) (segsLen lead2)
            segs := lead2 ++ vs
            refs := refs ++ vrefs
        out := out.push { ln segs with spans := refs }
  let tl := (g.type.splitOn "\n").toArray
  let tgt := if st.gui then goalStyle th else targetStyle
  if g.goalPrefix.isEmpty then
    for r in tl do
      let sty := if r.startsWith "⊢" then tgt else {}
      let segs := if st.gui && r.startsWith "⊢" then
        #[("     ", {}), ("⊢", turnstileStyle th), ((r.drop 1).toString, tgt)]
        else #[("     ", {}), (r, sty)]
      out := out.push { ln segs with indent := if r.startsWith "⊢ " then 7 else 4 }
  else
    let pad := Ideil.Core.Text.spaces g.goalPrefix.length
    for j in [0:tl.size] do
      let m := if j == 0 then mark g.isInserted g.isRemoved else ("     ", {})
      let lead :=
        #[m,
        ((if j == 0 then g.goalPrefix else pad), if st.gui then turnstileStyle th else targetStyle)]
      let (ts, refs) := lineSegs th tgt g.type g.typeSpans j i .target (segsLen lead)
      out := out.push { ln (lead ++ ts) with indent := 5 + g.goalPrefix.length, spans := refs }
  return out

/-- A message: `   error: first line` (with a colored head), and the other lines at indent 5. Each
line jumps to the start of the diagnostic. A line longer than the editor draws is cut there with
`…` (`Ideil.Core.Text.cutLongLines`). Thus a message that quotes a very long line lays out what a
message of `Ideil.Core.Text.renderLimit` codepoints lays out. -/
def messageLines (th : Theme) (d : Diag) (look? : Option MathLook := none) : Array Line :=
  let ls := ((Ideil.Core.Text.cutLongLines d.message).splitOn "\n").toArray
  let out := match look? with
    | some look => mathMessage th d ls look
    | none =>
      #[{ ln #[("   " ++ d.severity.word ++ ":", severityStyle th d.severity),
          (" " ++ ls.getD 0 "", {})] with role := .message d.severity }] ++
        (ls.extract 1 ls.size).map fun l => ln #[("     " ++ l, {})]
  out.map fun (l : Line) => { l with target := some d.start }
where
  /-- The lines of message `d` (text lines `ls`) with the formulas that `look` draws:

  * an inline formula becomes no-break spaces under a `math` span. The GUI draws it over them, and
    `Line.breaks` gives where it can break;
  * a display formula becomes a block of its rows under a `mathBlock` span;
  * a formula that `look` does not draw keeps its source, in `mathFailStyle` when it was
    rejected. -/
  mathMessage (th : Theme) (d : Diag) (ls : Array String) (look : MathLook) : Array Line :=
    Id.run do
    let fs := (Ideil.Lang.MathScan.scanLines .markdown ls).flatten
    let mut out : Array Line := #[]
    let mut cur : Array (String × Style) :=
      #[("   " ++ d.severity.word ++ ":", severityStyle th d.severity), (" ", {})]
    let mut spans : Array (Nat × Nat × SpanRef) := #[]
    let mut breaks : Array Nat := #[]
    let mut k := 0
    let mut i := 0
    let mut col := 0
    let mathRef (kind key : String) (rows : Nat) : SpanRef :=
      { goal := 0, part := default, line := rows, col := 0, kind, name? := some key }
    while i < ls.size do
      let cs := ls[i]!.toList.toArray
      let next? := fs[k]?.filter fun sp => sp.line == i && sp.start ≥ col
      match next? with
      | some sp =>
        k := k + 1
        match look sp.tex sp.display with
        | .failed _ =>
          -- the source as it is, marked
          let before := String.ofList (cs.extract col sp.start).toList
          if !before.isEmpty then cur := cur.push (before, {})
          let src := if sp.stopLine == i then String.ofList (cs.extract sp.start sp.stop).toList
            else String.ofList (cs.extract sp.start cs.size).toList
          cur := cur.push (src, mathFailStyle th)
          if sp.stopLine != i then
            -- a formula over lines: the rest of it on the lines of its own
            let role := if out.isEmpty then LineRole.message d.severity else .plain
            out := out.push { ln cur with spans, breaks, role }
            for j in [i + 1:sp.stopLine] do
              out := out.push (ln #[("     " ++ ls[j]!, mathFailStyle th)])
            let lc := (ls.getD sp.stopLine "").toList.toArray
            cur := #[("     ", {}), (String.ofList (lc.extract 0 sp.stop).toList, mathFailStyle th)]
            spans := #[]
            breaks := #[]
            i := sp.stopLine
          col := sp.stop
        | .drawn key n rows br =>
          let before := String.ofList (cs.extract col sp.start).toList
          if !before.isEmpty then cur := cur.push (before, {})
          if sp.display then
            -- the text before on its own line, then the block's rows, then the rest of the line
            let blank := cur.all (·.1.trimAscii.isEmpty) && spans.isEmpty
            if !(blank && !out.isEmpty) then
              out := out.push { ln cur with spans, role := if out.isEmpty then .message d.severity
                else .plain }
            let lead := "     "
            out := out.push { ln #[(lead, {}), (String.ofList (List.replicate n '\u00A0'), {})] with
              spans := #[(lead.length, lead.length + n, mathRef "mathBlock" key rows)] }
            out := out ++ Array.replicate (rows - min rows 1) (ln #[("", {})])
            cur := #[("     ", {})]
            spans := #[]
            breaks := #[]
          else
            let a := segsLen cur
            cur := cur.push (mathCells n, {})
            spans := spans.push (a, a + n, mathRef "math" key rows)
            breaks := breaks ++ mathBreaksAt a n br
          if sp.stopLine != i then i := sp.stopLine
          col := sp.stop
        | .pending => pure ()
      | none =>
        -- a formula that started before `col` (inside one shown) is skipped
        if fs[k]?.any (fun sp => sp.line == i && sp.start < col) then k := k + 1; continue
        let rest := String.ofList (cs.extract col cs.size).toList
        if !rest.isEmpty then cur := cur.push (rest, {})
        let blank := cur.all (·.1.trimAscii.isEmpty) && spans.isEmpty
        if !(blank && !out.isEmpty && col > 0) then
          let role := if out.isEmpty then LineRole.message d.severity else .plain
          out := out.push { ln cur with spans, breaks, role }
        cur := #[("     ", {})]
        spans := #[]
        breaks := #[]
        col := 0
        i := i + 1
    return out

/-- Each logical line, the title first. -/
def lines (st : InfoviewState) (th : Theme) : Array Line := Id.run do
  let mut out := #[titleLine st th]
  let gs := st.goals.goals
  let sec := if st.goals.isTermGoal then Section.expectedType else .tacticState
  let t := Toggle.section sec
  let head := match sec with
    | .expectedType => "Expected type"
    | _ => if gs.isEmpty || st.buttons then "Tactic state" else
      s!"Tactic state ({plural gs.size "goal"})"
  -- `▾ Tactic state  2 goals` with the count in `accent`
  let count := if st.buttons && !gs.isEmpty && sec != .expectedType then
    #[("  " ++ plural gs.size "goal", th.accent)] else #[]
  out :=
    out.push
      { ln (#[(" " ++ arrow st t, {}), (head, th.header)] ++ count) {} (some t) with
        role := .section }
  if !isCollapsed st t then
    if gs.isEmpty && st.goals.accomplished && st.goals.note?.isNone then
      out := out.push (ln #[("   Goals accomplished ✓", th.success)])
    else if gs.isEmpty then
      out := out.push (ln #[("   " ++ st.goals.note?.getD "No goals", th.dim)])
    else
      for i in [0:gs.size] do
        out := out ++ goalLines st th i gs[i]! (gs.size == 1)
  if !st.messagesAt.isEmpty then
    let t := Toggle.section .messages
    out :=
      out.push { ln #[(" " ++ arrow st t, {}),
      (s!"Messages ({st.messagesAt.size})", th.header)] {} (some t) with role := .section }
    if !isCollapsed st t then
      for d in st.messagesAt do out := out ++ messageLines th d st.look?
  if !st.allMessages.isEmpty then
    let t := Toggle.section .allMessages
    out :=
      out.push { ln #[(" " ++ arrow st t, {}),
      (s!"All messages ({st.allMessages.size})", th.header)] {} (some t) with role := .section }
    if !isCollapsed st t then
      for d in st.allMessages do
        let first := ((Ideil.Core.Text.shownPart d.message).splitOn "\n").headD ""
        out := out.push { ln #[(s!"   L{d.start.line + 1}:C{d.start.col + 1} ", {}),
          (d.severity.word ++ ":", severityStyle th d.severity), (" " ++ first, {})] with
          target := some d.start, role := .message d.severity }
  -- the restart button
  if st.buttons && st.restart then
    out := out.push (ln #[("", {})])
    out :=
      out.push
        { ln #[(" ", {}), ("[ Restart File ]", th.accent)] {} (some .restart) with
          role := .restart }
  return out

/-- Exactly `width` cells from styled characters. Wide glyphs take a continuation cell (or a blank
when they do not fit). Zero-width glyphs are removed. The rest is filled. -/
def cellsOf (cs : List (Char × Style)) (fill : Style) (width : Nat) : Array Cell := Id.run do
  let mut row : Array Cell := #[]
  for (c, sty) in cs do
    let w := charWidth c
    if w == 0 then continue
    if row.size + w > width then
      if row.size < width then row := row.push { style := sty }
      break
    row := row.push { ch := c, style := sty }
    if w == 2 then row := row.push { style := sty, cont := true }
  while row.size < width do row := row.push { style := fill }
  return row

/-- The screen rows of one logical line, wrapped with the algorithm of `wrapLine`. It also gives
the spans that the user can hover for each row, as `[c0, c1)` cell columns (a span that wraps is
on both rows). The cells of a formula (`SpanRef.isMath`) are separated only at its `Line.breaks`.
A formula that is wider than a row and cannot break there is on one row, with its cells past the
row cut. The piece of a formula on each row has the offset of its first cell in the formula in
`SpanRef.col`. -/
def wrapLineCellsSpans (l : Line) (width : Nat) :
    Array (Array Cell) × Array (Array (Nat × Nat × SpanRef)) := Id.run do
  let cs :=
    (l.segs.foldl (fun acc (s, sty) => acc ++ s.toList.map (·, sty)) ([] : List (Char × Style)))
  let items : List (Char × Style × Option Nat) := cs.zipIdx.map fun ((c, sty), i) =>
    (c, sty, some i)
  let csArr := cs.toArray
  let maths := l.spans.filter (·.2.2.isMath)
  let brk (c : Char × Style × Option Nat) : Bool := c.2.2.any (l.breaks.contains ·)
  -- two characters of one formula, the second not a place where it may break
  let joined (a b : Char × Style × Option Nat) : Bool :=
    !brk b && match a.2.2, b.2.2 with
      | some i, some j => maths.any fun (s, e, _) => s ≤ i && j < e
      | _, _ => false
  let pieces := wrapItems width (' ', l.fill, none) (·.1 == ' ') items l.indent joined brk
  let mut rows : Array (Array Cell) := #[]
  let mut spans : Array (Array (Nat × Nat × SpanRef)) := #[]
  for p in pieces do
    rows := rows.push (cellsOf (p.map fun (c, sty, _) => (c, sty)) l.fill width)
    if l.spans.isEmpty then
      spans := spans.push #[]
      continue
    -- the cell column of each character (as `cellsOf` places them)
    let mut x := 0
    let mut here : Array (Nat × Nat × SpanRef) := #[]
    -- the span each entry of `here` is a piece of
    let mut hereK : Array Nat := #[]
    for (c, _, i?) in p do
      let w := charWidth c
      if w == 0 then continue
      if x + w > width then break
      if let some i := i? then
        if let some k := l.spans.findIdx? (fun (a, b, _) => a ≤ i && i < b) then
          let (a, _, r) := l.spans[k]!
          if hereK.back? == some k then
            here := match here.back? with
              | some (c0, _, r') => here.pop.push (c0, x + w, r')
              | none => here
          else
            -- a formula's piece: the offset of its first cell in the formula
            let r := if !r.isMath then r else
              { r with col := (csArr.extract a i).foldl (fun n (c, _) => n + charWidth c) 0 }
            here := here.push (x, x + w, r)
            hereK := hereK.push k
      x := x + w
    spans := spans.push here
  return (rows, spans)

/-- The rows of logical lines `ls` wrapped at `width` (the body of `buildAll`). The Markdown preview
and the hover box lay out the lines of `Markdown.render` with it. -/
def layoutLines (ls : Array Line) (width : Nat) : Built := Id.run do
  let mut b : Built := {}
  for h : i in [0:ls.size] do
    let l := ls[i]
    let (rows, sps) := wrapLineCellsSpans l width
    b := { rows := b.rows ++ rows
           toggles := b.toggles ++
             (Array.range rows.size).map (fun j => if j == 0 then l.toggle else none)
           targets := b.targets ++ Array.replicate rows.size l.target
           spans := b.spans ++ sps
           roles := b.roles ++ Array.replicate rows.size l.role
           lines := b.lines ++ Array.replicate rows.size i }
  return b

/-- The bit flags of the fields of the title for `LayKey.flags`. -/
def flagsOf (st : InfoviewState) : Nat :=
  (if st.stale then 1 else 0) + (if st.paused then 2 else 0) + (if st.buttons then 4 else 0) +
    (if st.restart then 8 else 0) + (if st.gui then 16 else 0)

/-- What the rows of `st` at `width` cells depend on (`LayKey`). -/
def LayKey.of (st : InfoviewState) (width : Nat) : LayKey :=
  { goals := st.goals, messagesAt := st.messagesAt, allMessages := st.allMessages,
    collapsed := st.collapsed, pos := st.pos, pinned := st.pinned, flags := flagsOf st,
    file := st.file, width, mathSig := if st.look?.isSome then st.mathSig else 0 }

/-- The rows of `st` at `width` cells, laid out now (no cache). -/
def buildFresh (st : InfoviewState) (th : Theme) (width : Nat) : Built :=
  layoutLines (lines st th) width

/-- Each row of the infoview `st` at `width` cells, with its toggle, target, spans and role. It is
the last layout (`lay?`) while that was laid out for the same contents, width and theme. Else
IDEiL lays it out now. -/
def buildAll (st : InfoviewState) (th : Theme) (width : Nat) : Built :=
  match st.lay? with
  | some c => if c.key.fits (LayKey.of st width) && samePtr c.theme th then c.built
    else buildFresh st th width
  | none => buildFresh st th width

/-- The toggles, targets, spans and roles of the rows (which do not depend on the theme). They are
those of the last layout while it was laid out for the same contents and width, in any theme. -/
def buildShape (st : InfoviewState) (width : Nat) : Built :=
  match st.lay? with
  | some c => if c.key.fits (LayKey.of st width) then c.built else buildFresh st {} width
  | none => buildFresh st {} width

/-- True if the last layout of `st` (`lay?`) is the one for `width` cells in `th`, with its messages
taken from `diags` at `line`. Then the next frame needs no layout. -/
def layFits (st : InfoviewState) (th : Theme) (width : Nat) (diags : Array Diag) (line : Nat) :
    Bool :=
  match st.lay? with
  | some c => c.key.fits (LayKey.of st width) && samePtr c.theme th && c.line == line &&
    sameOrEq c.diags diags
  | none => false

/-- `c` that holds the objects themselves of `st` and `diags`, when it fits them by value only
(equal arrays sent again as new objects). Thus later frames compare them by pointer (the fast path
of `sameOrEq`) instead of by value. It is `none` when `c` holds those objects already. The rows
stay, because they were laid out for equal contents. -/
def Lay.refresh? (c : Lay) (st : InfoviewState) (width : Nat) (diags : Array Diag) : Option Lay :=
  let k := LayKey.of st width
  if samePtr c.diags diags && samePtr c.key.goals k.goals &&
      samePtr c.key.messagesAt k.messagesAt && samePtr c.key.allMessages k.allMessages &&
      samePtr c.key.collapsed k.collapsed then none
  else some { c with key := k, diags }

/-- The layout of `st` at `width` cells in `th`, laid out now, with its messages taken from `diags`
at `line`. It is the layout cache of each document of the infoview (`State.prepareFrame`). -/
def Lay.make (st : InfoviewState) (th : Theme) (width : Nat) (diags : Array Diag) (line : Nat) :
    Lay :=
  { key := LayKey.of st width, theme := th, built := buildFresh st th width, diags, line }

/-- The formulas of the messages `ds` (TeX, display), by the Markdown rules of `MathScan`. -/
def messageFormulas (ds : Array Diag) : Array (String × Bool) :=
  ds.foldl (init := #[]) fun acc d =>
    if !(d.message.contains '$' || d.message.contains '\\') then acc else
    acc ++ ((Ideil.Lang.MathScan.scanLines .markdown
      ((Ideil.Core.Text.cutLongLines d.message).splitOn "\n").toArray).flatten.map
      fun sp => (sp.tex, sp.display))

/-- The outputs of the builder:

* the rows;
* the toggle of each row (first row of its line);
* the jump target of each row (each row of its line). -/
def build (st : InfoviewState) (th : Theme) (width : Nat) :
    Array (Array Cell) × Array (Option Toggle) × Array (Option Pos) :=
  let b := buildAll st th width
  (b.rows, b.toggles, b.targets)

/-- The spans of each row (`render` indexing), as cell column ranges. These are the spans of goal
text that the user can hover, and the formulas of messages. `hoverSpans` keeps the spans that the
user can hover. -/
def rowSpans (st : InfoviewState) (width : Nat) : Array (Array (Nat × Nat × SpanRef)) :=
  (buildShape st width).spans

/-- The spans of row `i` that the user can hover (those of its goal text, not the formulas). -/
def hoverSpans (st : InfoviewState) (width i : Nat) : Array (Nat × Nat × SpanRef) :=
  ((rowSpans st width).getD i #[]).filter (!·.2.2.isMath)

/-- The span under the span cursor (`sel`, `spanSel`). -/
def selectedSpan? (st : InfoviewState) (width : Nat) : Option (Nat × Nat × SpanRef) := do
  let j ← st.spanSel
  (hoverSpans st width st.sel)[j]?

/-- The span at cell column `c` of row `i`. -/
def spanAtCell? (st : InfoviewState) (width i c : Nat) : Option (Nat × Nat × SpanRef) :=
  (hoverSpans st width i).find? fun (a, b, _) => a ≤ c && c < b

/-- Row `i` of the layout `b` as `render` shows it. The selected row is in the selection color
while the pane has the focus (one background across the row). The span under the span cursor is in
`popupSel` (underlined, not reversed, when `popupSel` is the reverse video). -/
def styledRow (st : InfoviewState) (theme : Theme) (b : Built) (i : Nat) (row : Array Cell) :
    Array Cell :=
  if !(st.focused && st.sel > 0 && i == st.sel) then row else
  let span? := st.spanSel.bind fun j => ((b.spans.getD i #[]).filter (!·.2.2.isMath))[j]?
  let hl (c : Cell) : Cell :=
    let ps := theme.popupSel
    { c with style := if ps.reverse then { c.style with underline := true, bold := true }
                      else { ps with underline := true } }
  -- one selection background across the row; coloured spans keep their fg
  -- (a reverse-video selection reverses the default colours, not each span's)
  let selCell (c : Cell) : Cell :=
    let sel := theme.selection
    if sel.reverse then
      { c with style := { c.style with fg := .default, bg := .default, reverse := true } }
    else { c with style := { c.style with bg := sel.bg, reverse := false } }
  row.zipIdx.map fun (c, x) =>
    match span? with
    | some (c0, c1, _) => if c0 ≤ x && x < c1 then hl c else selCell c
    | none => selCell c

/-- Pure. One `Array Cell` for each row, each exactly `width` cells (wrapped with `wrapLine`, with
continuation indent 4). Row 0 is the title. Callers clip with `scroll`. `styledRow` styles the
selected row. -/
def render (st : InfoviewState) (theme : Theme) (width : Nat) : Array (Array Cell) :=
  let b := buildAll st theme width
  let rows := b.rows
  if st.focused && st.sel > 0 && st.sel < rows.size then
    rows.modify st.sel (styledRow st theme b st.sel)
  else rows

/-- Which rows are toggles (the same row indexing as `render`), for Enter and click. -/
def rowToggles (st : InfoviewState) (width : Nat) : Array (Option Toggle) :=
  (buildShape st width).toggles

/-- The diagnostic start to which each row jumps (rows of `Messages` and `All messages`), with the
same row indexing as `render`. -/
def rowTargets (st : InfoviewState) (width : Nat) : Array (Option Pos) :=
  (buildShape st width).targets

/-- The rows as plain strings (tests, the golden render). -/
def rowStrings (rows : Array (Array Cell)) : Array String :=
  rows.map fun r =>
    (String.ofList (r.toList.filterMap fun c => if c.cont then none else
    some c.ch)).trimAsciiEnd.toString

/-- The largest useful `scroll` for a body of `height` rows. -/
def maxScroll (st : InfoviewState) (width height : Nat) : Nat :=
  let body := (rowToggles st width).size - 1
  body - min body height

/-- `st` with `t` collapsed if it was expanded, expanded if it was collapsed. -/
def toggle (st : InfoviewState) (t : Toggle) : InfoviewState :=
  { st with collapsed := if st.collapsed.contains t then st.collapsed.filter (· != t)
                         else st.collapsed.push t }

/-- Clamps `sel` to the body rows, and scrolls so that it is visible. -/
def clampSel (st : InfoviewState) (width height : Nat) : InfoviewState :=
  let n := (rowToggles st width).size
  let sel := max 1 (min st.sel (n - 1))
  let h := max height 1
  let scroll := min st.scroll (maxScroll st width height)
  let scroll := if sel < scroll + 1 then sel - 1 else if sel ≥ scroll + 1 + h then sel - h else
    scroll
  -- the selection on the first row shown, scrolled in part out of view: shown whole
  { st with sel, scroll, scrollSub := if sel == scroll + 1 then 0 else st.scrollSub }

/-- The keys while the pane has the focus:

* Up, Down, PgUp, PgDn, Home and End move the selected row (the view scrolls with it);
* Enter toggles the section or goal on it;
* Left collapses it and Right expands it (no change when it already is, or on rows without a
  toggle).

`height` is the body height. Enter on a message row belongs to `RunInfoview.key` (it moves the
editor cursor). -/
def update (st : InfoviewState) (k : Key) (width height : Nat) : InfoviewState :=
  let n := (rowToggles st width).size
  let pg := max 1 (height - 1)
  let st := { st with sel := max 1 st.sel }
  let st := match k with
    | .up => { st with sel := st.sel - 1 }
    | .down => { st with sel := st.sel + 1 }
    | .pageUp => { st with sel := st.sel - pg }
    | .pageDown => { st with sel := st.sel + pg }
    | .home | .ctrlHome => { st with sel := 1 }
    | .endKey | .ctrlEnd => { st with sel := n }
    | .enter =>
      match (rowToggles st width).getD st.sel none with
      | some t => toggle st t
      | none => st
    | .left | .right =>
      match (rowToggles st width).getD st.sel none with
      | some t => if isCollapsed st t == (k == .right) then toggle st t else st
      | none =>
        -- on a goal / hypothesis row, move the span cursor
        let n := (hoverSpans st width st.sel).size
        if n == 0 then st else
        let spanSel := if k == .right then
          some (match st.spanSel with | none => 0 | some j => min (j + 1) (n - 1))
          else match st.spanSel with | none | some 0 => none | some j => some (j - 1)
        { st with spanSel }
    | _ => st
  let st := if k == .left || k == .right then st else { st with spanSel := none }
  clampSel st width height

/-- The body row index (`render` indexing) shown at body screen row `r` (0 = the row under the
title), as `View.drawInfoview` draws it. -/
def rowAt (st : InfoviewState) (width height r : Nat) : Nat :=
  1 + min st.scroll (maxScroll st width height) + r

/-- `sel` and `scroll` back in the rows after some rows went away (goals refresh, a collapse). It
does not scroll to `sel`, so a wheel position stays. With `rowHund`, it keeps the position in
points, also the part of a row. `rowHund` is for pixel chrome: rows of that number of hundredths of
a point, with `tail` under the full rows of the body. It only clamps the position to the deepest
position (the last row at the bottom of the body). The infoview page of VS Code keeps its scroll
position in the same way. -/
def clampRows (st : InfoviewState) (width height : Nat) (rowHund : Nat := 0) (tail : Nat := 0) :
    InfoviewState :=
  let n := (rowToggles st width).size
  let st := { st with sel := min st.sel (n - 1) }
  if rowHund == 0 then { st with scroll := min st.scroll (maxScroll st width height) } else
  let body := n - min n 1
  let (mx, mxSub) := RowScroll.maxOf (fun _ => rowHund) body (height * rowHund + tail)
  let sub := if st.subAt == st.scroll then st.scrollSub else 0
  if st.scroll > mx || (st.scroll == mx && sub > mxSub) then
    { st with scroll := mx, scrollSub := mxSub, subAt := mx }
  else { st with scrollSub := sub, subAt := st.scroll }

/-- A left press on row `i` (`render` indexing). Row 0 is the title, which only gets the focus. It
selects the row and toggles its section or goal, as Enter does. It returns the jump target of a
message row for the caller (`RunInfoview.press`), which moves the editor cursor. -/
def press (st : InfoviewState) (i width height : Nat) : InfoviewState × Option Pos :=
  let n := (rowToggles st width).size
  if i == 0 || i ≥ n then (st, none) else
  let target := (rowTargets st width).getD i none
  let st := { st with sel := i, spanSel := none }
  let st := match (rowToggles st width).getD i none with
    | some t => toggle st t
    | none => st
  (clampRows st width height, target)

/-- The hundredths of a point by which the first body row shown is scrolled out. It is
`scrollSub` while the first row is still `subAt`, and 0 in other cases. -/
def subShown (st : InfoviewState) : Nat := if st.subAt == st.scroll then st.scrollSub else 0

/-- The wheel with pixel chrome. It moves the body by `d` points over rows of `rowHund` hundredths
of a point (`RowScroll.move`), between the top and the deepest position. The deepest position is
`maxScroll`. With `tail`, it is the last row at the bottom of the body. `tail` is the hundredths of
a point under the `height` full rows of the body. The infoview of VS Code is a page that ends there.
`sel` stays. -/
def scrollByPt (st : InfoviewState) (width height rowHund : Nat) (d : Int) (tail : Nat := 0) :
    InfoviewState :=
  let body := (rowToggles st width).size - 1
  let (mx, mxSub) := if tail == 0 then (maxScroll st width height, 0) else
    RowScroll.maxOf (fun _ => rowHund) body (height * rowHund + tail)
  let (scroll, scrollSub) :=
    RowScroll.move (fun _ => rowHund) mx st.scroll (subShown st) (d * 100) mxSub
  { st with scroll, scrollSub, subAt := scroll }

/-- Scrolls by `f cur max` (mouse wheel), and does not change `sel`. -/
def scrollBy (st : InfoviewState) (width height : Nat) (f : Nat → Nat → Nat) : InfoviewState :=
  { st with scroll := f st.scroll (maxScroll st width height) }

/-- The diagnostics that cover line `l`. -/
def messagesOn (diags : Array Diag) (l : Nat) : Array Diag :=
  diags.filter fun d =>
    let last := if d.stop.col == 0 && d.stop.line > d.start.line then d.stop.line - 1 else
      d.stop.line
    d.start.line ≤ l && l ≤ last

/-- The message sections for `diags` at line `l` (cursor or pinned). -/
def withDiags (st : InfoviewState) (diags : Array Diag) (l : Nat) : InfoviewState :=
  let sorted := diags.qsort fun a b => decide (a.start < b.start)
  { st with messagesAt := messagesOn sorted l, allMessages := sorted }

/-- New goals for `pos`. A goal that was collapsed before keeps its toggle only when the goal count
is the same. The selection and scroll stay (clamped on the next key). -/
def apply (st : InfoviewState) (g : UIGoals) (pos : Pos) (diags : Array Diag) : InfoviewState :=
  let collapsed := if g.goals.size == st.goals.goals.size then st.collapsed
    else st.collapsed.filter fun | .goal _ => false | _ => true
  let st := { st with goals := g, pos, stale := false, collapsed, spanSel := none }
  withDiags st diags pos.line

/-- Ctrl-K Ctrl-P: pins at `cur`, or unpins. -/
def togglePin (st : InfoviewState) (cur : Pos) : InfoviewState :=
  match st.pinned with
  | some _ => { st with pinned := none }
  | none => { st with pinned := some cur }

/-! Aliases for dot notation (`st.render`, `s.infoState.update ...`). -/
namespace InfoviewState
export Infoview (render rowToggles rowTargets update toggle apply withDiags maxScroll scrollBy
  subShown scrollByPt togglePin clampSel clampRows isCollapsed rowAt press rowSpans selectedSpan?
  spanAtCell? hoverSpans layFits buildAll buildShape)
end InfoviewState

end Infoview

end Ideil.UI
