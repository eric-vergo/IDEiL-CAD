/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Core.Buffer

/-!
# The features of a part

A part is a `.lean` file: each of its definitions that makes a solid is a *feature*. The CAD worker
reads the features from the elaborated file, without computing any geometry
(`Ideil.Engine.FeatureAnswer`), and the interface shows them as the rows of a tree. The types here
are what both sides agree on, so they depend on neither Lean's elaborator nor the interface.

* `Features` is the whole answer about one version of a document: its commands in the order of the
  text, and the features.
* A feature is one or more *calls* of operations. The first call is the one that makes it; the
  others stand in arguments, as `cylinder …` does in `(← base) \ cylinder …`.
* `Built` is what is known of one feature after it was evaluated. It is asked for one feature at a
  time. It says what leancad did, and nothing about a proof: only IDEiL's re-check gives a theorem
  its mark.

Every position is a line and a column in characters, both from 0, in the version that the answer
names.

## Main definitions

* `Ideil.Core.Cad.Features`, `Ideil.Core.Cad.Command`, `Ideil.Core.Cad.Feature`.
* `Ideil.Core.Cad.Call`, `Ideil.Core.Cad.Arg`.
* `Ideil.Core.Cad.Built`.

## References

* `docs/design/cad-features.md`: how the features are read and shown.
-/

namespace Ideil.Core.Cad

/-- A piece of the document, from `start` up to `stop`, without the character at `stop`. -/
structure Span where
  /-- The first position. -/
  start : Pos
  /-- The position after the last character. -/
  stop : Pos
  deriving Repr, BEq, Inhabited

/-- True if `s` holds the position `p`, its two ends included. -/
def Span.has (s : Span) (p : Pos) : Bool :=
  compare s.start p != .gt && compare p s.stop != .gt

/-- True if `t` lies in `s`. -/
def Span.holds (s t : Span) : Bool :=
  compare s.start t.start != .gt && compare t.stop s.stop != .gt

/-- How much of a feature the interface understands. -/
inductive Grade where
  /-- Known operations on earlier features and on values that are written out. A form can show and
  write all of it. -/
  | full
  /-- A known call with an argument that is computed, or a call of a function that is not the
  kernel's. A form shows such an argument as its text. -/
  | partly
  /-- Anything else. It is shown, and never rewritten. -/
  | code
  deriving Repr, BEq, Inhabited

/-- What a definition gives. -/
inductive FeatureKind where
  /-- One solid. -/
  | solid
  /-- Several bodies. -/
  | bodies
  /-- A loft. -/
  | loft
  /-- A sketch. -/
  | sketch
  /-- A function with parameters that gives one of the others. It has no shape of its own. -/
  | function
  /-- A value that holds solids, such as a list of them. It has no shape of its own. -/
  | group
  deriving Repr, BEq, Inhabited

/-- The kind of an argument, read from the type of the parameter. -/
inductive ArgKind where
  /-- A number, also a whole one. -/
  | number
  /-- A point or a vector. -/
  | point
  /-- True or false. -/
  | check
  /-- One of the values of a type that lists them. -/
  | choice
  /-- A text or a name. -/
  | text
  /-- A solid or bodies: a feature, or a call that makes one. -/
  | solid
  /-- A sketch. -/
  | sketch
  /-- A selector of edges. -/
  | edges
  /-- A selector of faces. -/
  | faces
  /-- A rule: a function that says yes or no. -/
  | rule
  /-- A list, of solids or of anything else. -/
  | list
  /-- Another type. -/
  | other
  deriving Repr, BEq, Inhabited

/-- One argument of a call. -/
structure Arg where
  /-- The name of the parameter in the declaration of the operation. One that fits no parameter is
  called `argument` with its name or its number (`Arg.fits`). -/
  name : String
  /-- Its kind. -/
  kind : ArgKind := .other
  /-- The place of the value; of `(name := value)` only the value. `none` when the argument is not
  written, and the call has its default. -/
  span? : Option Span := none
  /-- The text there, its line endings made LF; empty when it is not written. -/
  text : String := ""
  /-- True for `(name := value)`. -/
  named : Bool := false
  /-- True when the value is written out: a number, a point of such numbers, a word, a list of
  these, the name of a feature, or a call whose own arguments are. False for a computed value,
  which a form must show as its text. True when the argument is not written. -/
  plain : Bool := true
  /-- The feature that the value names, a place in `Features.features`. -/
  feature? : Option Nat := none
  /-- The calls that the value consists of, places in `Feature.calls`: one for a call, one for each
  such member of a list. -/
  calls : Array Nat := #[]
  deriving Repr, BEq, Inhabited

/-- True unless the call has the argument in no parameter that its function is known to have. -/
def Arg.fits (a : Arg) : Bool := !a.name.startsWith "argument "

/-- One call of an operation in the text of a feature. -/
structure Call where
  /-- The operation, a stable name: the last part of the kernel's name for it (`block`,
  `cylinder`, `filleted`), `union`, `inter` and `diff` for `∪`, `∩` and `\`, `same` for a body that
  is another feature alone, and `call` for a function that is not the kernel's. -/
  operation : String
  /-- The whole name of the declaration that is called: `Union.union`, `Inter.inter` and
  `SDiff.sdiff` for the signs. -/
  callee : String := ""
  /-- The place of the call. -/
  span : Span
  /-- The arguments in the order of the parameters. -/
  args : Array Arg := #[]
  /-- The call in whose argument this one stands: a smaller place in `Feature.calls`. -/
  parent? : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- A theorem linked to a feature with `cad_proves`. Its mark is that of IDEiL's re-check for the
declaration at `line`; the CAD worker gives none. -/
structure LinkedTheorem where
  /-- Its full name. -/
  decl : String
  /-- Its name as the file writes it. -/
  name : String
  /-- The line of its name, `none` for a theorem of another file. -/
  line? : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- A definition of the file that makes a solid. -/
structure Feature where
  /-- Its full name: what a request for its shape or its state takes. -/
  decl : Lean.Name
  /-- Its name as the file writes it. -/
  name : String
  /-- What it gives. -/
  kind : FeatureKind := .solid
  /-- Its docstring; empty without one. -/
  doc : String := ""
  /-- The whole command, from its docstring to its end. -/
  span : Span
  /-- The place of its name. -/
  nameSpan? : Option Span := none
  /-- The place of its value, after `:=`. -/
  bodySpan? : Option Span := none
  /-- The calls, the one that makes the feature first; empty when the body is no call. -/
  calls : Array Call := #[]
  /-- The features that its value uses, by their places in `Features.features`, in that order. -/
  uses : Array Nat := #[]
  /-- See `Grade`. -/
  grade : Grade := .code
  /-- True when the text switches the feature off, and it gives its input. -/
  suppressed : Bool := false
  /-- True when its definition has an error, or uses `sorry`. -/
  broken : Bool := false
  /-- The theorems linked to it, in the order of their links. -/
  theorems : Array LinkedTheorem := #[]
  deriving Repr, BEq, Inhabited

/-- The operation that makes the feature; empty when the body is no call. -/
def Feature.operation (f : Feature) : String := (f.calls[0]?.map (·.operation)).getD ""

/-- True when the feature has a shape that a CAD view shows by its name: a solid, several bodies or
a loft. -/
def Feature.shows (f : Feature) : Bool :=
  match f.kind with
  | .solid | .bodies | .loft => true
  | .sketch | .function | .group => false

/-- What a command of the file is, for its row. -/
inductive CommandKind where
  /-- The imports. -/
  | header
  /-- A definition that makes a solid (`Command.features`). -/
  | feature
  /-- `#cad` or `#sketch`; `Command.features` are those that its term names. -/
  | shown
  /-- A theorem or an example; `Command.features` are those that it is linked to. -/
  | statement
  /-- Another definition, such as a number that features use. -/
  | definition
  /-- `open`, `namespace`, `section`, `end`, `variable`, `set_option` and their kin. -/
  | setting
  /-- A comment that stands alone, or the text of a module. -/
  | note
  /-- Any other command, and text that Lean does not read as one. -/
  | code
  deriving Repr, BEq, Inhabited

/-- One command of the file. -/
structure Command where
  /-- Its place, from its docstring to its last token. -/
  span : Span
  /-- What it is. -/
  kind : CommandKind := .code
  /-- The name that it declares as the file writes it, or the word that it starts with. -/
  name : String := ""
  /-- The features that it is about, by their places in `Features.features`. -/
  features : Array Nat := #[]
  deriving Repr, BEq, Inhabited

/-- The commands and the features of one version of a document. -/
structure Features where
  /-- The version. -/
  version : Nat := 0
  /-- The commands in the order of the text. They do not overlap. -/
  commands : Array Command := #[]
  /-- The features in the order of the text. -/
  features : Array Feature := #[]
  deriving Repr, BEq, Inhabited

/-- The most commands, and the most features, in a `Features`. -/
def maxFeatures : Nat := 4096

/-- The most calls of a feature. -/
def maxCalls : Nat := 256

/-- leancad's own mark on the shape of a feature. It is no label of a value, which only `#cad`
gives, and it says nothing about a proof. -/
inductive ShapeMark where
  /-- By exact arithmetic alone. -/
  | exact
  /-- From numbers that were rounded on purpose, as most angles in degrees are. -/
  | rounded
  /-- With floating point in some part, or for a reason that makes leancad's mark unreliable. -/
  | approximate
  deriving Repr, BEq, Inhabited

/-- The word of a mark. -/
def ShapeMark.word : ShapeMark → String
  | .exact => "exact"
  | .rounded => "rounded"
  | .approximate => "approximate"

/-- What the boundary of a feature says about the features that it uses. The boundaries are compared
part by part (`CadView.Cad.Feature.sameBoundary`), so everything but `untold` is certain. -/
inductive Effect where
  /-- Nothing is known, or it is another solid than each of them. -/
  | untold
  /-- It is the same solid as each of these features, which it uses. -/
  | sameAs (of : Array Lean.Name)
  /-- Its boundary is empty: nothing is left. -/
  | nothing
  /-- It has several bodies, and in each of these pairs the two are shown to have some volume in
  common. With `seems` that rests on recipes that are not exact. -/
  | overlap (pairs : Array (String × String)) (seems : Bool := false)
  /-- An incomplete overlap check, by position in the list of body names. `skipped` holds
  floating-point recipes, `pairs` the known overlaps, and `unresolved` the bodies in undecided
  pairs. With `limited`, there were too many such pairs to check their boxes. -/
  | mixed (skipped : Array Nat) (pairs : Array (Nat × Nat)) (seems : Bool)
      (unresolved : Array Nat := #[]) (limited : Bool := false)
deriving Repr, BEq, Inhabited

/-- What the constraints of a sketch leave. -/
inductive Drawn where
  /-- They fix everything. -/
  | fixed
  /-- Something can still move. -/
  | free
  /-- They do not hold together, or something that the sketch takes from its part is not there. -/
  | conflict
  deriving Repr, BEq, Inhabited

/-- What is known of one feature. -/
inductive Built where
  /-- Nothing was asked yet. -/
  | notChecked
  /-- leancad built it. `bodies` are the names of its bodies when it has several, and `effect` is
  what its boundary says. -/
  | built (mark : ShapeMark) (bodies : Array String) (effect : Effect := .untold)
  /-- leancad refuses it: its sentence, the operation that refused (empty when not known), and the
  feature that refused first, when that is an earlier one. -/
  | refused (why operation : String) (origin? : Option Lean.Name)
  /-- Its definition has an error, so there is nothing to build. -/
  | broken
  /-- It is not evaluated, for a reason for which `#cad` does not evaluate a term, in the words of
  `#cad`'s error; or its evaluation failed. -/
  | notEvaluated (why : String)
  /-- What was known is of an older text. -/
  | outOfDate
  /-- It is a sketch: what its constraints leave, the degrees of freedom left, and what is wrong
  with one in conflict. -/
  | sketched (state : Drawn) (freedom : Nat) (why : String)
  deriving Repr, BEq, Inhabited

/-- The word of a state for the row of its feature. -/
def Built.word : Built → String
  | .notChecked => "not checked"
  | .built .. => "built"
  | .refused .. => "refused"
  | .broken => "error"
  | .notEvaluated _ => "not evaluated"
  | .outOfDate => "out of date"
  | .sketched .fixed .. => "fully defined"
  | .sketched .free .. => "free"
  | .sketched .conflict .. => "conflict"

end Ideil.Core.Cad
