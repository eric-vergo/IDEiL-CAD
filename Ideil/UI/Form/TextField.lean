/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Term.Input

/-!
# A text field of one line

The text of a field with its caret, its selection and its own undo. Every field of a form that takes
text is a `TextField`. It has no geometry: the painter measures the text and asks for `scrolled`.

A place in the text is a number of characters from its start. The selection lies between the caret
and the anchor.

## Main definitions

* `Ideil.UI.TextField`: the field.
* `Ideil.UI.TextField.key`: what a key does, with the two effects that a field asks of its host
  (`Ideil.UI.TextField.Effect`).
-/

namespace Ideil.UI

open Ideil.Term

/-- The text and the selection of a field at one time, for its undo. -/
structure TextField.Snap where
  /-- The text. -/
  text : String
  /-- The caret. -/
  caret : Nat
  /-- The other end of the selection. -/
  anchor : Nat
deriving Repr, BEq, Inhabited

/-- A text field of one line. -/
structure TextField where
  /-- The text. -/
  text : String := ""
  /-- The caret, in characters from the start. -/
  caret : Nat := 0
  /-- The other end of the selection; the caret itself when nothing is selected. -/
  anchor : Nat := 0
  /-- The states before the present one, the latest first. -/
  past : List TextField.Snap := []
  /-- The states that undo left, the latest first. -/
  future : List TextField.Snap := []
  /-- True while typed characters go on with the last step of the undo. -/
  typing : Bool := false
  /-- The points by which the text is scrolled to the left. -/
  scroll : Nat := 0
deriving Repr, BEq, Inhabited

namespace TextField

/-- The most characters that a field takes. -/
def limit : Nat := 400

/-- The most steps that the undo of a field keeps. -/
def undoMax : Nat := 200

/-- What a field asks of its host after a key. -/
inductive Effect
  /-- Nothing. -/
  | none
  /-- Put this text on the clipboard. -/
  | copy (text : String)
  /-- Paste the clipboard. -/
  | paste
deriving Repr, BEq, Inhabited

/-- `t` as one line: a line break or a tab is a space, other control characters go. -/
def oneLine (t : String) : String :=
  String.ofList <| t.toList.filterMap fun c =>
    if c == '\n' || c == '\r' || c == '\t' then some ' '
    else if c.toNat < 32 || c.toNat == 127 then Option.none else some c

/-- The field with the text `t`, all of it selected. -/
def ofText (t : String) : TextField :=
  let t := String.ofList ((oneLine t).toList.take limit)
  { text := t, caret := t.length, anchor := 0 }

/-- The first and the last place of the selection. -/
def span (f : TextField) : Nat × Nat := (min f.caret f.anchor, max f.caret f.anchor)

/-- True when characters are selected. -/
def hasSelection (f : TextField) : Bool := f.caret != f.anchor

/-- The text selected. -/
def selected (f : TextField) : String :=
  let (a, b) := f.span
  String.ofList ((f.text.toList.drop a).take (b - a))

/-- The caret at `i`, with the selection up to it when `extend` holds. -/
def goTo (f : TextField) (i : Nat) (extend : Bool := false) : TextField :=
  let i := min i f.text.length
  { f with caret := i, anchor := if extend then f.anchor else i, typing := false }

/-- All of the text selected. -/
def selectAll (f : TextField) : TextField :=
  { f with caret := f.text.length, anchor := 0, typing := false }

/-- The present state. -/
def snap (f : TextField) : Snap := ⟨f.text, f.caret, f.anchor⟩

/-- The selection replaced by `t`, cut to `limit`. `typed` characters after one another are one
step of the undo. -/
def replace (f : TextField) (t : String) (typed : Bool := false) : TextField :=
  let (a, b) := f.span
  let cs := f.text.toList
  let new := (oneLine t).toList.take (limit - min limit (cs.length - (b - a)))
  let text := String.ofList (cs.take a ++ new ++ cs.drop b)
  let at_ := a + new.length
  if text == f.text then { f with caret := at_, anchor := at_ } else
  let past := if typed && f.typing then f.past else (f.snap :: f.past).take undoMax
  { f with text, caret := at_, anchor := at_, past, future := [], typing := typed }

/-- True for a character of a word: a letter, a digit, `_`, or the point of a number. -/
def isWord (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c.toNat > 127

/-- The start of the word before the place `i`. -/
def wordLeft (f : TextField) (i : Nat) : Nat :=
  let before := (f.text.toList.take i).reverse
  let gap := before.takeWhile fun c => !isWord c
  i - gap.length - ((before.drop gap.length).takeWhile isWord).length

/-- The end of the word after the place `i`. -/
def wordRight (f : TextField) (i : Nat) : Nat :=
  let after := f.text.toList.drop i
  let gap := after.takeWhile fun c => !isWord c
  i + gap.length + ((after.drop gap.length).takeWhile isWord).length

/-- The word around the place `i` selected, or the character there when it is of no word. -/
def selectWord (f : TextField) (i : Nat) : TextField :=
  let cs := f.text.toList
  let i := min i cs.length
  let left := ((cs.take i).reverse.takeWhile isWord).length
  let right := ((cs.drop i).takeWhile isWord).length
  if left + right == 0 then { f with anchor := i, caret := min (i + 1) cs.length, typing := false }
  else { f with anchor := i - left, caret := i + right, typing := false }

/-- The selection removed, or the text between the caret and `i` when nothing is selected. -/
def deleteTo (f : TextField) (i : Nat) : TextField :=
  if f.hasSelection then f.replace "" else
  { f with anchor := min i f.text.length }.replace ""

/-- The state before the last step. -/
def undo (f : TextField) : TextField :=
  match f.past with
  | [] => f
  | p :: rest =>
    { f with text := p.text, caret := p.caret, anchor := p.anchor, past := rest,
             future := f.snap :: f.future, typing := false }

/-- The state that the last undo left. -/
def redo (f : TextField) : TextField :=
  match f.future with
  | [] => f
  | p :: rest =>
    { f with text := p.text, caret := p.caret, anchor := p.anchor, past := f.snap :: f.past,
             future := rest, typing := false }

/-- The field after the key `k`, and what it asks of its host. `none`: the key is not for a field
of one line. The keys are those of the editor: words with Alt, the ends of the line with Cmd, Shift
extends the selection, and Cmd (Ctrl) with A, C, X, V, Z and Y. -/
def key (f : TextField) (k : Key) (m : Mods) : Option (TextField × Effect) :=
  let sh := m.shift
  let go (i : Nat) : Option (TextField × Effect) := some (f.goTo i sh, .none)
  let (a, b) := f.span
  match k with
  | .char c =>
    if m.ctrl || (m.alt && c.toNat < 128) then Option.none
    else some (f.replace c.toString (typed := !f.hasSelection), .none)
  | .paste t => some (f.replace t, .none)
  | .backspace =>
    let to := if m.cmd then 0 else if m.alt || m.ctrl then f.wordLeft f.caret else f.caret - 1
    some (f.deleteTo to, .none)
  | .delete =>
    let to := if m.cmd then f.text.length
      else if m.alt || m.ctrl then f.wordRight f.caret else f.caret + 1
    some (f.deleteTo to, .none)
  | .left =>
    if m.cmd then go 0 else if m.alt || m.ctrl then go (f.wordLeft f.caret)
    else if f.hasSelection && !sh then go a else go (f.caret - 1)
  | .right =>
    if m.cmd then go f.text.length else if m.alt || m.ctrl then go (f.wordRight f.caret)
    else if f.hasSelection && !sh then go b else go (f.caret + 1)
  | .home | .ctrlHome => go 0
  | .endKey | .ctrlEnd => go f.text.length
  | .ctrl 'a' => some (f.selectAll, .none)
  | .ctrl 'c' => some (f, if f.hasSelection then .copy f.selected else .none)
  | .ctrl 'x' => some (if f.hasSelection then (f.replace "", .copy f.selected) else (f, .none))
  | .ctrl 'v' => some (f, .paste)
  | .ctrl 'z' => some (if sh then f.redo else f.undo, .none)
  | .ctrl 'y' => some (f.redo, .none)
  | _ => Option.none

/-- The place in the text under `x`, in points from the start of the text; `width t` is the width
of `t` as drawn. -/
def placeAt (f : TextField) (width : String → Nat) (x : Nat) : Nat := Id.run do
  let cs := f.text.toList
  let mut before := 0
  for i in [0:cs.length] do
    let next := width (String.ofList (cs.take (i + 1)))
    if 2 * x < before + next then return i
    before := next
  return cs.length

/-- The field scrolled so that the caret shows in a room of `room` points. -/
def scrolled (f : TextField) (width : String → Nat) (room : Nat) : TextField :=
  let x := width (String.ofList (f.text.toList.take f.caret))
  let most := width f.text + 2 - min (width f.text + 2) room
  let s := if x < f.scroll then x else if x + 2 > f.scroll + room then x + 2 - room else f.scroll
  { f with scroll := min s most }

end TextField

end Ideil.UI
