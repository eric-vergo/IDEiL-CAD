/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.Buffer
import Ideil.Core.CadOps

/-!
# The edits of the features of a part

What a command or a form of the CAD workspace asks the writer of the source to do
(`FeatureEdit`), and what it gets back (`FeatureEdits`): edits of the text, all computed from one
version of it, or a sentence that says why there are none.

The CAD worker computes the edits (`CadView.Cad.Write` in the document's own environment), and the
editor writes them, as one undo step and only into the text that they were computed from
(`Ideil.UI.RunFeature`). Text that is not understood is never rewritten.

A feature is named by the whole name of its definition, as in `Feature.decl`.

## Main definitions

* `Ideil.Core.Cad.FeatureEdit`: what is asked.
* `Ideil.Core.Cad.FeatureEdits`: the edits.
* `Ideil.Core.Cad.applyEdits`: the text after the edits, for a preview.
-/

namespace Ideil.Core.Cad

/-- Which features take a new feature as their input in place of the one that it changes. -/
inductive Follow where
  /-- The feature that used it, when there is one; two or more are a refusal that names them. -/
  | one
  /-- Every feature that used it. -/
  | all
  /-- None: the new feature is a branch of its own. -/
  | none
  deriving Repr, BEq, Inhabited

/-- A change of the features of a part. -/
inductive FeatureEdit where
  /-- A new feature `name`, written after the feature `after` (empty: after the last one). An empty
  `name` stands for the first free one of `Make.stem`. When the feature changes `after`, those that
  `follow` names take it as their input, and `#cad after` becomes `#cad name`. -/
  | insert (make : Make) (name after : String) (follow : Follow)
  /-- The arguments of the feature, its input and its sign become those of `make`. An argument
  whose text is the same, and every comment, stays as it is. -/
  | change (feature : String) (make : Make)
  /-- Another name, at every place that uses it. -/
  | rename (feature name : String)
  /-- The definition goes. With `reconnect` the features that use it take its input, when it has
  exactly one; without it, a feature that is used is refused with the list of its users. -/
  | delete (feature : String) (reconnect : Bool)
  /-- Switches the feature off, so that it gives its input, or on again. -/
  | suppress (feature : String) (off : Bool)
  /-- The definition goes to another place, with its comments: directly below the definition `by_`,
  or directly above it. Nothing changes its meaning; when something would then stand above what it
  uses, that is a refusal. -/
  | move (feature by_ : String) (below : Bool)
  deriving Repr, BEq, Inhabited

/-- One replacement: the range `start` to `stop` of the text, half open, becomes `newText`. -/
structure SourceEdit where
  /-- Its first place. -/
  start : Pos
  /-- The place after its last character. -/
  stop : Pos
  /-- The text that stands there now, its line endings made LF. The editor compares it. -/
  oldText : String
  /-- The new text, with LF as its line endings. -/
  newText : String
  deriving Repr, BEq, Inhabited

/-- The answer of the writer. -/
structure FeatureEdits where
  /-- The version of the text that the edits are of. -/
  version : Nat
  /-- The edits, in the order of the text; no two overlap. -/
  edits : Array SourceEdit
  /-- The whole name of the feature that is to be selected afterwards; empty for none. -/
  select : String := ""
  /-- What was done, for the status line. -/
  title : String := ""
  /-- What the user should know: a text that still has an old name, for instance. -/
  note : String := ""
  deriving Repr, BEq, Inhabited

/-- The most edits of an answer. -/
def maxSourceEdits : Nat := 4096

/-- The most bytes of the new texts of an answer. -/
def maxSourceBytes : Nat := 262144

/-- The text of the lines `lines` from `a` to `b`, its line endings made LF. -/
def textBetween (lines : Array String) (a b : Pos) : String :=
  let part (i : Nat) : String :=
    let l := lines.getD i ""
    let l := if i == b.line then (l.take b.col).toString else l
    let l := if i == a.line then (l.drop a.col).toString else l
    if i < b.line && l.endsWith "\r" then (l.dropEnd 1).toString else l
  "\n".intercalate ((List.range' a.line (b.line + 1 - a.line)).map part)

/-- Why the edits `es` are not edits of the lines `lines`, when they are not: a place is outside,
two overlap or are out of order, two insert at one place, the text there is another one, or they are
too many. -/
def editsRefusal? (lines : Array String) (es : Array SourceEdit) : Option String := Id.run do
  if es.size > maxSourceEdits || es.foldl (fun n e => n + e.newText.utf8ByteSize) 0 > maxSourceBytes
    then return some "the change of the text is too large"
  let mut last : Pos := ⟨0, 0⟩
  let mut inserted? : Option Pos := none
  for e in es do
    let inside (p : Pos) : Bool := (lines[p.line]?).any fun l =>
      p.col ≤ (if l.endsWith "\r" then l.length - 1 else l.length)
    let le (a b : Pos) : Bool := a.line < b.line || (a.line == b.line && a.col ≤ b.col)
    unless inside e.start && inside e.stop && le e.start e.stop && le last e.start do
      return some "the change is not in the text of the document"
    if textBetween lines e.start e.stop != e.oldText then
      return some "the text of the document is another one than the change was made for"
    if e.start == e.stop then
      -- (which of the two texts comes first would be a guess)
      if inserted? == some e.start then return some "the change writes twice at one place"
      inserted? := some e.start
    last := e.stop
  return none

/-- The lines `lines` after the edits `es`, joined with LF; for a preview, which writes nothing. A
line keeps its own CR. New lines get none. -/
def applyEdits (lines : Array String) (es : Array SourceEdit) : String := Id.run do
  let mut out := ""
  let mut at_ : Pos := ⟨0, 0⟩
  let raw (a b : Pos) : String :=
    "\n".intercalate <| (List.range' a.line (b.line + 1 - a.line)).map fun i =>
      let l := lines.getD i ""
      let l := if i == b.line then (l.take b.col).toString else l
      if i == a.line then (l.drop a.col).toString else l
  for e in es do
    out := out ++ raw at_ e.start ++ e.newText
    at_ := e.stop
  let last := lines.size - 1
  return out ++ raw at_ ⟨last, (lines.getD last "").length⟩

end Ideil.Core.Cad
