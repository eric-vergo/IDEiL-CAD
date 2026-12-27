/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Project.CadScene

/-!
# The features of a CAD document, checked

The CAD worker runs the folder's code, so its answers about the features are checked here as its
other answers are (`Ideil.Project.CadScene`): every index is a place of the list it counts, every
range is a range of the document, and the texts of arguments are taken from the document itself and
not from the worker.

## Main definitions

* `Ideil.Project.CadWorker.checkFeatures`: the checks.
* `Ideil.Project.CadWorker.Session.features`: the commands and the features of the document.
* `Ideil.Project.CadWorker.Session.state`: what leancad gives for one feature.

## References

* `docs/design/cad-features.md`: how the features are read and shown.
-/

namespace Ideil.Project.CadWorker

open Ideil.Engine Ideil.Engine.Protocol
open Ideil.Core.Cad (Arg Call Feature Features Built maxFeatures maxCalls)

/-- The engine's range of the span `s`. -/
def rangeOf (s : Ideil.Core.Cad.Span) : Range :=
  ⟨⟨s.start.line, s.start.col⟩, ⟨s.stop.line, s.stop.col⟩⟩

/-- `t`, cut where it has more than `maxTextBytes` characters. -/
def shortened (t : String) : String :=
  if t.utf8ByteSize ≤ maxTextBytes then t else (t.take maxTextBytes).toString

/-- The features `f` with every text of an argument taken from `text`, or why they are refused: a
list is too long, a name is too large, a place is outside its list, or the place of a command, a
feature or a call is not one of the document, or a command does not come after the one before it. -/
def checkFeatures (text : String) (f : Features) : Except String Features := do
  let n := f.features.size
  if n > maxFeatures || f.commands.size > maxFeatures then throw "the file has too many commands"
  let lines := (text.splitOn "\n").toArray
  let long (t : String) : Bool := t.utf8ByteSize > maxTextBytes
  let mut last : Ideil.Core.Pos := ⟨0, 0⟩
  for c in f.commands do
    if long c.name then throw "a name is too long"
    unless rangeIn lines (rangeOf c.span) && compare last c.span.start != .gt do
      throw "a command is not in the document"
    if c.features.any (· ≥ n) then throw "a command names a feature that is not there"
    last := c.span.stop
  let features ← f.features.mapM fun (x : Feature) => do
    if long x.name || x.theorems.any (fun t => long t.name || long t.decl) then
      throw "a name is too long"
    unless rangeIn lines (rangeOf x.span) do throw "a feature is not in the document"
    if x.uses.any (· ≥ n) then throw "a feature uses one that is not there"
    if x.calls.size > maxCalls then throw "a feature has too many calls"
    let calls ← x.calls.zipIdx.mapM fun ((c, i) : Call × Nat) => do
      if long c.operation || long c.callee then throw "a name is too long"
      unless rangeIn lines (rangeOf c.span) do throw "a call is not in the document"
      if c.parent?.any (· ≥ i) then throw "a call lies in one that does not come before it"
      let args ← c.args.mapM fun (a : Arg) => do
        if long a.name then throw "a name is too long"
        if a.feature?.any (· ≥ n) || a.calls.any fun k => k ≤ i || k ≥ x.calls.size then
          throw "an argument names something that is not there"
        let span? := a.span?.filter fun s => rangeIn lines (rangeOf s)
        pure { a with span?, text := (span?.map (textIn lines <| rangeOf ·)).getD "" }
      pure { c with args }
    let keep (s? : Option Ideil.Core.Cad.Span) := s?.filter fun s =>
      rangeIn lines (rangeOf s) && x.span.holds s
    let theorems := x.theorems.map fun t => { t with line? := t.line?.filter (· < lines.size) }
    pure { x with
      doc := shortened x.doc, calls, theorems, nameSpan? := keep x.nameSpan?,
      bodySpan? := keep x.bodySpan? }
  return { f with features }

/-- The commands and the features of the document, checked (`checkFeatures`). -/
def Session.features (s : Session) : IO (Except String Features) :=
  s.answerOf .cadFeatures s.cfg.listMs "features of the part" fun resp v text =>
    match resp with
    | .cadFeatures f => if f.version != v then .error staleText else checkFeatures text f
    | _ => .error "the CAD worker gave another answer"

/-- What leancad gives for the feature `decl` of the document, with the version of the document. -/
def Session.state (s : Session) (decl : Lean.Name) : IO (Except String (Nat × Built)) :=
  s.answerOf (.cadState · decl) s.cfg.sceneMs "state of the feature" fun resp v _ =>
    match resp with
    | .cadState w d b =>
      if w != v || d != decl then .error staleText else
      .ok (v, match b with
        | .refused why op origin? => .refused (shortened why) (shortened op) origin?
        | .notEvaluated why => .notEvaluated (shortened why)
        | .built mark bodies effect =>
          .built mark ((bodies.extract 0 maxFeatures).map shortened) <| match effect with
            | .mixed skipped pairs seems unresolved limited =>
              -- Keep an index past the list of names so an omission still gets a warning.
              .mixed (skipped.extract 0 (maxFeatures + 1)) (pairs.extract 0 maxFeatures) seems
                (unresolved.extract 0 (maxFeatures + 1)) limited
            | .overlap pairs seems => .overlap ((pairs.extract 0 maxFeatures).map fun (a, b) =>
              (shortened a, shortened b)) seems
            | e => e
        | .sketched st n why => .sketched st n (shortened why)
        | b => b)
    | _ => .error "the CAD worker gave another answer"

/-- The longest text of a pick, in bytes. A longer one gives no pick. -/
def maxPickBytes : Nat := 2000

/-- `x` with its sentences cut short and without a pick that is too long, or why it cannot be read.
-/
def checkPicks (x : Ideil.Core.Cad.PartPicks) : Except String Ideil.Core.Cad.PartPicks := do
  if !x.closed then throw "a pick names an edge that is not there"
  let one (p : Ideil.Core.Cad.PickText) : Ideil.Core.Cad.PickText :=
    if p.text.utf8ByteSize > maxPickBytes then { why := "its names are too long for a pick" }
    else { p with why := shortened p.why }
  let group (g : Ideil.Core.Cad.GroupPick) : Ideil.Core.Cad.GroupPick :=
    if g.text.utf8ByteSize > maxPickBytes then {} else g
  return { edges := x.edges.map fun e => { e with pick := one e.pick, group := group e.group }
           faces := x.faces.map fun f =>
             { f with pick := one f.pick, around := f.around.map group } }

/-- The picks that mean the edges and faces of the solid `decl` of the document, with the version of
the document. -/
def Session.picks (s : Session) (decl : Lean.Name) :
    IO (Except String (Nat × Ideil.Core.Cad.PartPicks)) :=
  s.answerOf (.cadPicks · decl) s.cfg.sceneMs "names of the edges and faces" fun resp v _ =>
    match resp with
    | .cadPicks w d x =>
      if w != v || d != decl then .error staleText else (checkPicks x).map (v, ·)
    | _ => .error "the CAD worker gave another answer"

end Ideil.Project.CadWorker
