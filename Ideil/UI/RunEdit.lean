/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.Reduce
import Ideil.Edit.Comment
import Ideil.Edit.Words
import Ideil.Edit.LineOps

/-!
# Command handlers for edits

The command handler of the edit operations of `Ideil.Edit`, on the `State` of the editor.
`RunEdit.handle` makes these commands:

* toggle comment;
* duplicate line (copy line down) and copy line up;
* move line up and down;
* indent and outdent line;
* delete word left and right;
* the abbreviation toggle.

It is before `RunCore.handle` in `Command.handlers` (`Ideil/UI/Run.lean`), so its
`deleteWordLeft/Right` have precedence. Line operations keep the selection (mapped with the text),
and each is one undo step.
-/

namespace Ideil.UI.RunEdit

open Ideil.Core Ideil.Edit

/-- The lines on which a line operation works: the lines that the selection touches, or the cursor
line. -/
def targetLines (s : State) : Nat × Nat :=
  match s.selection? with
  | some (a, c) => LineOps.selLines a c
  | none => (s.buf.cur.line, s.buf.cur.line)

/-- Applies a line operation as one undo step, and maps the selection anchor with the text. A `none`
result (a move of the first line up) does nothing. From a header it changes nothing
(`State.atCaret`). -/
def lineEdit (s : State) (f : Buffer → Nat → Nat → Option (Buffer × (Pos → Pos)))
    (physical : Option (Document.Layout → Nat → Nat → Option EndChange) := none) :
    State × Array Cmd := s.atCaret fun s =>
  let (lo, hi) := targetLines s
  match f s.buf lo hi with
  | none => (s, #[])
  | some (b, mv) =>
    let anchor := s.anchor.map mv
    let cuts := match physical with
      | none => some []
      | some g => (g s.cur.layout lo (hi + 1)).map fun c => [c]
    let (s', cs) := match cuts with
      | some edits => s.edit (fun _ => b) .other (some edits)
      | none => s.say "Invalid line operation"
    (if s'.buf.lines == b.lines then s'.setAnchor anchor else s', cs)

/-- Deletes the selection, or applies the word deletion `f` (its own undo step). -/
def deleteWord (s : State) (f : Buffer → Buffer) : State × Array Cmd :=
  s.editDelete f .other

/-- The edit commands, or `none` for the other commands. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .toggleComment =>  -- the file's own line comment
    match s.cur.lang.commentPrefix with
    | some pfx => some (lineEdit s fun b lo hi => some (Comment.toggleComment b lo hi pfx))
    | none => some (s.say s!"Toggle Line Comment: {s.cur.lang.name} files have no line comments")
  | .duplicateLine => some (lineEdit s
      (fun b lo hi => some (LineOps.duplicateLines b lo hi)) (some Document.Layout.copyBlock))
  | .copyLineUp => some (lineEdit s
      (fun b lo hi => some (LineOps.copyLinesUp b lo hi)) (some Document.Layout.copyBlock))
  | .indentLines => some (lineEdit s fun b lo hi => some (LineOps.indentLines b lo hi))
  | .outdentLines => some (lineEdit s fun b lo hi => some (LineOps.outdentLines b lo hi))
  | .moveLineUp => some (lineEdit s LineOps.moveLinesUp
      (some fun x lo stop => x.swapBlocks (lo - 1) lo stop))
  | .moveLineDown => some (lineEdit s LineOps.moveLinesDown
      (some fun x lo stop => x.swapBlocks lo stop (stop + 1)))
  | .deleteWordLeft => some (deleteWord s Words.deleteWordLeft)
  | .deleteWordRight => some (deleteWord s Words.deleteWordRight)
  | .toggleAbbrev =>
    let enabled := !s.abbrevEnabled
    let word := if enabled then "on" else "off"
    let s1 := s.setAbbrev none
    some ({ s1 with abbrevEnabled := enabled, message := "Unicode abbreviations " ++ word }, #[])
  | _ => none

end Ideil.UI.RunEdit
