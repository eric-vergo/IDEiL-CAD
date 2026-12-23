/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Completion
import Ideil.UI.Hover
import Ideil.UI.Nav

/-!
# Navigation requests

The vocabulary of the navigation that the engine answers:

* `NavKind`: hover, definition, completion, references, symbols, rename, goal hover, code actions,
  and other kinds;
* `NavRequest`: what the reducer asks for, held in `State.navReq?`;
* `NavAnswer`: an answer queued by `State.applyEngineUpdate` and handled on the next tick;
* the records that they carry (`UIGoalTermHover`, `UICodeAction`, `CodeActionTrack`).

`Ideil.UI.RunNav` issues and handles them, and the engine bridge answers them.

## Implementation notes

The records mirror those of the engine (`Ideil.Engine.GoalTermHover`, `Ideil.Engine.CodeAction`)
without their `Lean.*` instances. Thus the UI core imports nothing of the Lean library.

## References

* `docs/design/lean-features.md`: engine-backed navigation.
* `docs/design/lean-features.md`: code actions.
-/

namespace Ideil.UI

open Ideil.Core

/-- What a navigation request asks the engine. -/
inductive NavKind where
  /-- The hover box at the position. -/
  | hover
  /-- Where the identifier at the position is defined. -/
  | definition
  /-- The completion items at the position. -/
  | completion
  /-- The references to the identifier at the position, in this document. -/
  | references
  /-- The document's symbols (the outline). -/
  | symbols
  /-- The edits that rename the identifier at the position to `newName`. -/
  | rename (newName : String)
  /-- The file's constants for the Comparator audit (`EngineUpdate.audit`). -/
  | audit
  /-- A hover for the span that starts at `(line, col)` of `part` of goal `goalIdx` of the goals of
  the infoview (`NavRequest.pos` is their position). `jump` means Enter on a `const` span: go to its
  definition, and do not show the box. -/
  | goalHover (goalIdx : Nat) (part : UIGoalPart) (line col : Nat) (jump : Bool := false)
  /-- The code actions of buffer line `line` (`EngineUpdate.codeActions`). -/
  | codeActions (line : Nat)
  /-- The definition location and full name of the identifier at the position, for its hosted
  documentation page (`EngineUpdate.docs`, `Ideil/UI/RunDocs.lean`). `NavKind.tag` 9. -/
  | docs
  /-- The evaluation of `text` (`#eval`, `#check`, …) after the last command of the file
  (`EngineUpdate.scratch`, `Ideil/UI/RunScratch.lean`). `NavKind.tag` 10. -/
  | scratch (text : String)
deriving Repr, BEq, Inhabited

/-- The answer to `NavKind.goalHover`: `Ideil.Engine.GoalTermHover` without `Lean.*`. -/
structure UIGoalTermHover where
  /-- `const`, `local`, `sort`, `literal` or `mvar`: the kind of the hovered span. -/
  kind : String
  /-- The constant's full name (`const`) or the local's user name (`local`). -/
  name? : Option String := none
  /-- The term's type, printed. -/
  typeText : String
  /-- The constant's docstring, if it has one. -/
  doc? : Option String := none
  /-- `const`: where the constant is defined. -/
  defOf? : Option UILocation := none
deriving Repr, BEq, Inhabited

/-- `Ideil.Engine.CodeAction` without `Lean.*`: edits on this document, sorted in descending order.
`unavailable?` tells why the action cannot be applied (the quick pick shows it in gray). -/
structure UICodeAction where
  /-- The title the quick pick shows. -/
  title : String
  /-- The LSP kind (`quickfix`, `refactor`, …). -/
  kind? : Option String := none
  /-- True if the provider marked it as the preferred fix. -/
  isPreferred : Bool := false
  /-- The edits, only on this document, in codepoints. They do not overlap, and they are sorted in
  descending order by start. -/
  edits : Array UITextEdit := #[]
  /-- Why the action cannot be applied. `edits` is then empty. -/
  unavailable? : Option String := none
  /-- `Try exact? here`: when the user chooses it, it asks the engine for the code actions at this
  position. The engine runs `exact?` there. No edit is applied. -/
  runAt? : Option Pos := none
deriving Repr, BEq, Inhabited

/-- The records of the reducer for the automatic code-action requests of one document
(`Ideil.UI.codeActionsKick`). -/
structure CodeActionTrack where
  /-- The (line, edit generation) the cursor rests on and when it is due, in ms
  (`CodeActions.debounceMs`, 300 ms, after the cursor arrived). -/
  due? : Option (Nat × Nat × Nat) := none
  /-- The last (line, generation) asked for. -/
  asked? : Option (Nat × Nat) := none
  /-- The request in flight: id, line, generation. -/
  req? : Option (Nat × Nat × Nat) := none
  /-- True if Alt-Enter was pressed before the answer came: open the quick pick when it does. -/
  openOnAnswer : Bool := false
  /-- True if that pick shows only the kinds of a loft (`Command.cadLoftKind`). -/
  loftOnly : Bool := false
  /-- The request in flight runs `exact?` at this position (`Try exact? here`). -/
  point? : Option Pos := none
deriving Repr, BEq, Inhabited

/-- The latest navigation request of the reducer. The bridge sees it in `Hooks.poll` (it gets the
`State`). It starts the request one time (its `id` is new) when the engine holds the current text. A
completion waits 150 ms after the request first came into view. -/
structure NavRequest where
  /-- The request id, which increases. An answer carries it, and a stale answer is dropped. -/
  id : Nat
  /-- What is asked. -/
  kind : NavKind
  /-- The position asked about (0-based line, codepoint column). -/
  pos : Pos
  /-- The document asked about. -/
  path : System.FilePath
  /-- True if the request was not asked for by a key (automatic completion, mouse hover): no "not
  available" message. -/
  auto : Bool := false
  /-- A code-action request for the empty range at `pos` (not the whole line):
  the engine runs `exact?` on a `sorry` there. -/
  point : Bool := false
  /-- With `NavKind.audit`: the number of the audit (`ComparatorRun.number`). -/
  audit : Nat := 0
deriving Repr, BEq, Inhabited

/-- An answer, queued by `applyEngineUpdate` and handled on the next `.tick`. The reducer must emit
commands (for example `Cmd.openFile`), which `applyEngineUpdate` cannot do. Each answer carries the
id of the `NavRequest` that it answers. -/
inductive NavAnswer where
  /-- The hover box at the position (`none`: nothing there). -/
  | hover (id : Nat) (h : Option UIHover)
  /-- The definition sites of the identifier. -/
  | definitions (id : Nat) (ls : Array UILocation)
  /-- The completion items at the position. -/
  | completions (id : Nat) (items : Array UICompletionItem)
  /-- The references to the identifier in this document, as (start, stop) ranges, and in the
  other built modules (`others`). -/
  | references (id : Nat) (rs : Array (Pos × Pos)) (others : UIProjectRefs := {})
  /-- The rename's edits (`none`: the identifier is defined in another file). -/
  | renameEdits (id : Nat) (es : Option (Array UITextEdit))
  /-- The document's symbols. -/
  | symbols (id : Nat) (ss : Array UISymbol)
  /-- The hover of a goal span (`none`: nothing there). -/
  | goalHover (id : Nat) (h : Option UIGoalTermHover)
  /-- The code actions of the line or position. -/
  | codeActions (id : Nat) (cas : Array UICodeAction)
  /-- Where the identifier is defined (`none` means no definition), and its full name (`""` means no
  hover signature). -/
  | docs (id : Nat) (loc? : Option UILocation) (name : String)
  /-- The messages of the scratch commands (positions in the scratch text). -/
  | scratch (id : Nat) (diags : Array Diag)
deriving Repr, BEq, Inhabited

end Ideil.UI
