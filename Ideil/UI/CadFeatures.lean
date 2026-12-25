/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.CadFeature
import Ideil.UI.CadLinks

/-!
# The features of a CAD view, and how a feature, the picture and the text find each other

`Parts` is what a CAD view knows of the features of its document: the list, the state of each
feature that was asked for, and the feature up to which the part is shown.

A feature is linked to the faces that its text made (`Links.ofSpan`), and a face to the feature
whose text made it (`featureOfFace?`), by the links of the scene shown (`Ideil.UI.Cad.Links`).

The rows of the text are those of `Ideil.UI.CommandRows`, and a feature belongs to the row that has
its lines.

## Main definitions

* `Ideil.UI.Cad.Parts`: the list and the states.
* `Ideil.UI.Cad.Links.ofSpan`, `Ideil.UI.Cad.featureOfFace?`, `Ideil.UI.Cad.featureAt?`.

## References

* `docs/design/cad-features.md`: how the features are read and shown.
-/

namespace Ideil.UI.Cad

open Ideil.Core.Cad (Built Feature Features Span)

/-! ### What a view knows of the features -/

/-- The state of one feature, with the version of the text that it was asked for. -/
structure KnownState where
  /-- The version. -/
  version : Nat
  /-- The feature. -/
  decl : Lean.Name
  /-- The answer. -/
  built : Built
  deriving Repr, BEq, Inhabited

/-- Why the picture ends before the end of the part: leancad refuses a step. -/
structure Stopped where
  /-- The name of the first step that is not built. -/
  step : String
  /-- The name of the last one before it that is built, up to which the part is shown. -/
  last : String
  /-- The solid that the view is to show again when the text is another one. -/
  solid : Lean.Name
  deriving Repr, BEq, Inhabited

/-- The features of a CAD view's document, as the view keeps them. -/
structure Parts where
  /-- The last list; its version says of which text. -/
  list? : Option Features := none
  /-- The last state of each feature asked for. -/
  states : Array KnownState := #[]
  /-- The features whose states are to be asked for: those whose rows are on the screen. -/
  wanted : Array Lean.Name := #[]
  /-- The feature up to which the part is shown, in the place of the solid of a `#cad` command. -/
  upTo? : Option Lean.Name := none
  /-- Set while `upTo?` was not chosen by the user but is the last step before a refused one. -/
  stopped? : Option Stopped := none
  /-- The features whose states are asked for before those of `wanted`. -/
  first : Array Lean.Name := #[]
  /-- How many answers came, and how often `upTo?` was chosen. Whoever keeps what it made from the
  list and the states compares it. -/
  stamp : Nat := 0
  deriving Repr, Inhabited

namespace Parts

/-- The features of the text at `version`. -/
def of? (p : Parts) (version : Nat) : Option Features := p.list?.filter (·.version == version)

/-- The feature `decl` in the last list. -/
def find? (p : Parts) (decl : Lean.Name) : Option Feature :=
  p.list?.bind (·.features.find? (·.decl == decl))

/-- What is known of the feature `decl` for the text at `version`. An answer about another text is
`outOfDate`, whatever it said; a definition with an error is known from the list alone. -/
def stateOf (p : Parts) (version : Nat) (decl : Lean.Name) : Built :=
  if (((p.of? version).bind (·.features.find? (·.decl == decl))).map (·.broken)).getD false then
    .broken
  else match p.states.find? (·.decl == decl) with
    | none => .notChecked
    | some k => if k.version == version then k.built else .outOfDate

/-- True if the state of the feature `decl` at `version` is still to come: it has one and the worker
has not given it. A feature that is no solid, loft or sketch has no state. -/
def lacksState (p : Parts) (version : Nat) (decl : Lean.Name) : Bool :=
  (p.of? version).any (·.features.any fun x =>
    x.decl == decl && (x.shows || x.kind == .sketch) && !x.broken) &&
  !p.states.any fun k => k.decl == decl && k.version == version

/-- The feature whose state is to be asked for next at `version`: that of the feature shown first,
then the wanted ones in their order, without those of which `failed` says that the request for
their state failed. -/
def nextState? (p : Parts) (version : Nat) (failed : Lean.Name → Bool := fun _ => false) :
    Option Lean.Name :=
  (p.upTo?.toArray ++ p.first ++ p.wanted).find? fun d => p.lacksState version d && !failed d

/-- `p` with the state `built` of `decl` at `version`. -/
def withState (p : Parts) (version : Nat) (decl : Lean.Name) (built : Built) : Parts :=
  { p with states := (p.states.filter (·.decl != decl)).push { version, decl, built }
           stamp := p.stamp + 1 }

/-- `p` with the list `f`. The states of features that are gone are dropped, and so is the end of
the part shown when its feature is gone. -/
def withList (p : Parts) (f : Features) : Parts :=
  let has (d : Lean.Name) : Bool := f.features.any (·.decl == d)
  { p with list? := some f, stamp := p.stamp + 1, states := p.states.filter fun k => has k.decl
           upTo? := p.upTo?.filter has
           stopped? := if p.upTo?.any has then p.stopped? else none }

end Parts

/-! ### A feature, its text and its faces -/

/-- The feature whose command holds the line `l`. -/
def featureAt? (f : Features) (l : Nat) : Option Nat :=
  f.features.findIdx? fun x => x.span.start.line ≤ l && l ≤ x.span.stop.line

/-- True when the piece `i` of `l` lies in `s`. -/
private def Links.inSpan (l : Links) (s : Span) (i : Nat) : Bool :=
  match l.parts[i]? with
  | some { module? := none, range? := some (a, b), .. } =>
    s.holds ⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩⟩
  | _ => false

/-- The faces of `s` that the text in `span` made. When it made none itself, as a call of a function
of the file does not, the faces that went through it. -/
def Links.ofSpan (l : Links) (s : Shape) (span : Span) : Array Part :=
  let faces := Array.range s.faces.size
  let made := faces.filter fun f => (l.makers f).any (l.inSpan span)
  let some_ := if made.isEmpty then faces.filter fun f => (l.faces.getD f #[]).any (l.inSpan span)
    else made
  some_.map .face

/-- The feature whose text made the face `face`: of its makers, the first that lies in one. -/
def featureOfFace? (f : Features) (l : Links) (face : Nat) : Option Nat :=
  (l.makers face).findSome? fun i => f.features.findIdx? fun x => l.inSpan x.span i

end Ideil.UI.Cad
