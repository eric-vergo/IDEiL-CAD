/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lean
import LeanKernel
import CadView.Scene.Basic
import CadView.Scene.Color
import CadView.Cad.Exactness
import CadView.Cad.Weaker
import CadView.Cad.Recheck
import CadView.Cad.Report
import CadView.Cad.SeveralReport
import CadView.Cad.Record
import CadView.Cad.Link
import CadView.Cad.Shown
import CadView.Cad.MeasureMemo
import CadView.Cad.MeasurePin
import CadView.Cad.Start

/-!
# The `#cad` command

`#cad t`, for a term `t` of type `LeanKernel.Solid` or `LeanKernel.Res LeanKernel.Solid`, evaluates
the solid while the file is elaborated and reports what leancad computes, as ordinary messages at
places in the source, so that every editor shows them:

* the values (volume, area, the counts of the boundary) as information at the term, each with its
  label: "exact, not proved" or "approximate" (`CadView.Cad.reportText`);
* a refusal as an error at the smallest part of the term whose own value leancad refuses. Each part
  of the term that is a solid is evaluated on its own, from the outside in. When that part is a
  definition, its body is looked at one level down, and the message names the refused part of it.
  A failure of the boundary, which belongs to no single part, is an error at the whole term, with
  leancad's reason in words;
* a reported volume that contradicts the bounds that leancad computes, for a recipe without bounds
  from `LeanKernel.Solid.volumeWithin`, at the depth `cad.boundsDepth` (outside them, or a negative
  volume or area) as an error at the term, with the numbers and none of the values
  (`CadView.Cad.compareWithBounds`, `CadView.Cad.contradictionText`); a volume not compared with
  bounds (the comparison did not decide or did not finish, or leancad has no box of the whole
  recipe that holds a point) as a warning beside the values (`CadView.Cad.boundsWarning?`); a depth
  above `CadView.Cad.maxBoundsDepth` as an error at the term, before anything is computed;
* a term that rests on `sorry` or on an axiom other than `propext`, `Classical.choice` and
  `Quot.sound`, through a proof in it or in a definition that it reaches, or through a `@[csimp]`
  lemma that can act on its code, as an error at each smallest part that brings the proof in, which
  names the constant and its axioms, and no values: compiled code relies on proofs, and the
  compiler on such lemmas, without checking them, so the term is not evaluated
  (`CadView.Cad.unprovedProofs`), as `#eval` does not evaluate a term that uses `sorry`; and a
  term whose scan stopped at its budget (`cad.scanBudget`), which has not seen every such proof, as
  an error at the whole term, not evaluated either; the same for a term that relies on a declaration
  outside leancad and Lean's own library that Lean's kernel does not accept when it checks it again
  (`CadView.Cad.recheck`: a theorem admitted while `debug.skipKernelTC` was set, or added by a
  metaprogram without the kernel's check), on a declaration whose kernel's version is not the one
  that Lean elaborated and compiled, on unsafe code other than the body of a `partial` definition
  or of a definition by recursion, or on more declarations than `cad.kernelBudget`, and for every
  term while the environment holds a declaration under a name of the compiler's own code
  (`CadView.Cad.compilerNamedDecls`);
* a reason why the values are not exact as a warning at the smallest part of the term that holds
  the surfaces involved, at the use of a function that makes leancad's word unreliable
  (`CadView.Cad.weakerList`), or at a part that gives a box by hand (`CadView.Cad.handBoxUses`);
* the statements of linked theorems (`@[cad_proves t]`), with what their axioms rule out.

The label is "exact, not proved" only under the live host lease, after Lean's kernel checks
the proposed data against the closed term, and a fresh measuring program supplies the report.
Both boundary marks must permit it. The complete scan must have no remaining reason for a
weaker label. Only a visible angle with two exact marks and a checked value can leave the scan.
A measurement has no proof. An ordinary import gets approximate values with an explanation.

## Cost

The ordinary computation runs in its own task and cannot be stopped. A timeout leaves that
task running. One wait deadline covers the whole, angles and helper. The binding has a separate
heartbeat limit. The import caches only completed data (`CadView.Cad.MeasureMemo`).
Before any of this, the axioms of the constants that the scan met and of the whole term are looked
up in one search that looks at each constant once (`CadView.Cad.unprovedProofs`,
`CadView.Cad.axiomsOf`), which reads the table of axioms that Lean keeps for each imported module;
a term that rests on `sorry` or another axiom, or whose scan stopped, is refused at each
elaboration and never kept in the memo. Then Lean's kernel checks again the declarations that the
term relies on (`CadView.Cad.recheck`); what it accepted is kept for the import and the state of
the file, so that a declaration is checked once while nothing below it changes.

## The record

Each `#cad` adds a definition that holds its term and a record of it
(`CadView.Cad.Record`, `CadView.Cad.records`): its source range as byte offsets of the UTF-8 text
that Lean reads (the file's text with its line endings made LF), the name of that definition, and
whether the term is a `Res`, and the words of the error when `#cad` refuses to evaluate it
(`CadView.Cad.Record.refused?`), which it decides also with `cad.evaluate` false. A tool such as
IDEiL's CAD worker lists the solids of a file from the records and evaluates one with `evalConst`,
but not one that `#cad` refuses (`CadView.Cad.View.recordOf`).

## Main definitions

* `CadView.Cad.cad`: the command.
* `CadView.Cad.Measure.Selection.label?`: the label of a report.
* `CadView.Cad.locate`: the smallest refused part.

## Tags

CAD, command, diagnostics, label
-/

/-- How many constants `#cad` looks through for a function whose use makes its label weaker. -/
register_option cad.scanBudget : Nat := {
  defValue := CadView.Cad.scanBudget
  descr := "how many constants #cad looks through, in the term and the definitions it uses, for a \
    function of leancad that makes its label weaker; a term that reaches more gets the label \
    approximate"
}

/-- How many declarations `#cad` has Lean's kernel check again before it evaluates its solid. -/
register_option cad.kernelBudget : Nat := {
  defValue := CadView.Cad.kernelBudget
  descr := "how many declarations outside leancad and Lean's own library, in the reach of the term \
    of #cad (its definitions, theorems and proofs, and what they use), #cad has Lean's kernel \
    check again before it evaluates the term; a term that relies on more is not evaluated"
}

/-- Whether `#cad` evaluates its solid. -/
register_option cad.evaluate : Bool := {
  defValue := true
  descr := "whether #cad evaluates its solid and reports leancad's values; when false, #cad only \
    records the solid, for a tool that evaluates it on request (IDEiL's CAD worker sets it)"
}

/-- Identify the compilation context in reports that Lake can save for replay.
This option affects presentation only. -/
register_option cad.compilation : Bool := {
  defValue := false
  descr := "identify a #cad report saved at compilation for later replay by Lake"
}

/-- How deep `#cad` computes the bounds that it compares the reported volume with, for a solid that
has none from `LeanKernel.Solid.volumeWithin`. -/
register_option cad.boundsDepth : Nat := {
  defValue := 12
  descr := "how deep #cad computes the bounds on the volume of a solid's recipe that it compares \
    leancad's reported volume with (LeanKernel.Solid.volumeBetween), where the solid has no other \
    bounds (cad.bounds): its boxes are halved until \
    each leaves at most 2^-depth of the whole undecided; a greater depth gives closer bounds, at a \
    cost that multiplies with each step (CadView.Cad.maxBoundsDepth is the largest depth accepted)"
}

/-- How long `#cad` works on a solid, in milliseconds. -/
register_option cad.timeout : Nat := {
  defValue := 30000
  descr := "how long #cad works on a solid, in milliseconds: the bounds on its volume, Lean's \
    check of the recipe and the measuring program stop then (leancad's own computation in the \
    process of the file cannot be stopped, and goes on)"
}

/-- Whether `#cad` computes tight bounds on the volume. -/
register_option cad.bounds : Bool := {
  defValue := true
  descr := "whether #cad computes tight bounds on the volume of a solid from its recipe \
    (LeanKernel.Solid.volumeWithin), beside or in the place of leancad's value"
}

namespace CadView.Cad

open Lean Elab Command Term Meta LeanKernel

/-! ### Evaluation -/

/-- The type of a solid, or of the result of an operation when `result` is true. -/
def solidType (result : Bool) : Expr :=
  if result then mkApp2 (.const ``Except [0, 0]) (.const ``Refusal []) (.const ``Solid [])
  else .const ``Solid []

/-- The type of a part of several bodies, or of the result of an operation when `result` is true. -/
def bodiesType (result : Bool) : Expr :=
  if result then mkApp2 (.const ``Except [0, 0]) (.const ``Refusal []) (.const ``Bodies [])
  else .const ``Bodies []

/-- The type of a loft, or of the result of an operation that makes one when `result` is true, or
of a loft with solids when `built` is true. -/
def loftTypeOf (result : Bool) (built : Bool := false) : Expr :=
  if !built then if result then Measure.loftType else .const ``Loft []
  else if result then
    mkApp2 (.const ``Except [0, 0]) (.const ``Refusal []) (.const ``Loft.Built [])
  else .const ``Loft.Built []

-- Refuse to read the value of `decl` as one of the type `ty` when it is declared with another.
private def declaredAs (env : Environment) (decl : Name) (ty : Expr) : Except String Unit :=
  unless (env.find? decl).map (·.type) == some ty do
    throw s!"{decl} is not declared with the type that is read"

/-- `f` of the value of the definition `decl` of `env`, a solid (`result` false) or the result of
an operation (`result` true). -/
unsafe def evalWithUnsafe {α : Type} (env : Environment) (opts : Options) (decl : Name)
    (result : Bool) (f : Res Solid → α) : Except String α := do
  declaredAs env decl (solidType result)
  if result then return f (← env.evalConst (Res Solid) opts decl)
  else return f (.ok (← env.evalConst Solid opts decl))

/-- `f` of the value of the definition `decl` of `env`, a solid (`result` false) or the result of
an operation (`result` true), or the error of the evaluation. -/
@[implemented_by evalWithUnsafe]
opaque evalWith {α : Type} (env : Environment) (opts : Options) (decl : Name) (result : Bool)
    (f : Res Solid → α) : Except String α

/-- As `evalWithUnsafe`, for a part of several bodies. -/
unsafe def evalBodiesUnsafe {α : Type} (env : Environment) (opts : Options) (decl : Name)
    (result : Bool) (f : Res Bodies → α) : Except String α := do
  declaredAs env decl (bodiesType result)
  if result then return f (← env.evalConst (Res Bodies) opts decl)
  else return f (.ok (← env.evalConst Bodies opts decl))

/-- As `evalWith`, for a definition `decl` that is a part of several bodies or the result of an
operation with it. -/
@[implemented_by evalBodiesUnsafe]
opaque evalBodies {α : Type} (env : Environment) (opts : Options) (decl : Name) (result : Bool)
    (f : Res Bodies → α) : Except String α

/-- As `evalWithUnsafe`, for a loft. -/
unsafe def evalLoftUnsafe {α : Type} (env : Environment) (opts : Options) (decl : Name)
    (result : Bool) (f : Res Loft → α) : Except String α := do
  declaredAs env decl (loftTypeOf result)
  if result then return f (← env.evalConst (Res Loft) opts decl)
  else return f (.ok (← env.evalConst Loft opts decl))

/-- As `evalWith`, for a definition `decl` that is a loft or the result of an operation with it. -/
@[implemented_by evalLoftUnsafe]
opaque evalLoft {α : Type} (env : Environment) (opts : Options) (decl : Name) (result : Bool)
    (f : Res Loft → α) : Except String α

/-- As `evalWithUnsafe`, for a loft with solids. -/
unsafe def evalBuiltUnsafe {α : Type} (env : Environment) (opts : Options)
    (decl : Name) (result : Bool) (f : Loft.Built → α) : Except String α := do
  declaredAs env decl (loftTypeOf result true)
  if result then
    return f (match ← env.evalConst (Res Loft.Built) opts decl with
      | .ok b => b
      | .error why => .refused why)
  else return f (← env.evalConst Loft.Built opts decl)

/-- As `evalWith`, for a definition `decl` that is a loft with solids or the result of an operation
with one, whose refusal is a refused recipe. -/
@[implemented_by evalBuiltUnsafe]
opaque evalBuilt {α : Type} (env : Environment) (opts : Options) (decl : Name) (result : Bool)
    (f : Loft.Built → α) : Except String α

/-- The value of the definition `decl` of `env`, the arguments of a loft. -/
unsafe def evalRecipeUnsafe (env : Environment) (opts : Options) (decl : Name) :
    Except String Measure.LoftRecipe :=
  env.evalConst Measure.LoftRecipe opts decl

/-- The value of the definition `decl` of `env`, the arguments of a loft, or the error of the
evaluation. -/
@[implemented_by evalRecipeUnsafe]
opaque evalRecipe (env : Environment) (opts : Options) (decl : Name) :
    Except String Measure.LoftRecipe

/-- `f` of the value of `decl` (`evalWith`), computed in a task of its own. -/
def spawnWith {α : Type} (env : Environment) (opts : Options) (decl : Name) (result : Bool)
    (f : Res Solid → α) : Task (Except String α) :=
  Task.spawn (prio := .dedicated) fun _ => evalWith env opts decl result f

/-- The value of `decl`, a solid as in `evalWith`, computed in a task of its own: first the recipe
(`Measure.boundable?`), then the measurement (`Measure.capture`), both from one evaluation. -/
def spawnComputation (env : Environment) (opts : Options) (decl : Name) (result : Bool)
    (depth : Nat) : BaseIO Measure.Computation := do
  let recipe ← IO.Promise.new (α := Option ByteArray)
  -- (`spawnWith` keeps the evaluation inside a task: written into an action here, it would run
  -- before the task is made)
  let whole ← BaseIO.mapTask (t := spawnWith env opts decl result id) (prio := .dedicated) fun
    | .error e => do recipe.resolve none; return .error e
    | .ok v => do
      recipe.resolve (Measure.boundable? result v)
      return .ok (Measure.capture depth result v)
  return { recipe := recipe.resultD none, whole }

/-- The value of the task `t` when it ends within `ms` milliseconds, else `none`. The wait stops
early, with an exception, when the elaboration is cancelled; the task goes on either way. -/
def awaitFor {α : Type} (t : Task α) (ms : Nat) (session : Option Measure.Session := none) :
    CoreM (Option α) := do
  let start ← IO.monoMsNow
  repeat
    Core.checkInterrupted
    if let some s := session then
      if (← s.status) == .stale then return none
    if ← IO.hasFinished t then return some t.get
    if (← IO.monoMsNow) - start ≥ ms then return none
    IO.sleep 5
  return none

/-- The name `base_i` with the least index `i` such that `env` holds neither it nor its twin
`Compiler.mkUnsafeRecName (base_i)`: the compiler runs the value of a twin in the place of a
definition that has one, so a twin that a file declared in advance would replace the code of the
definition that `#cad` adds. -/
def freshName (env : Environment) (base : Name) : Name :=
  base.appendIndexAfter (freshIndex env base 1)
where
  /-- The least index from `first` on whose name and twin `env` does not hold. -/
  freshIndex (env : Environment) (base : Name) (first : Nat) : Nat := Id.run do
    let taken (n : Name) := env.contains n || env.contains (Compiler.mkUnsafeRecName n)
    let mut i := first
    while taken (base.appendIndexAfter i) do i := i + 1
    return i

/-- The least index that the next temporary definition of `#cad` may take in this process. -/
private initialize nextTemporary : IO.Ref Nat ← IO.mkRef 1

/-- A name as `freshName` gives, for a definition that `#cad` drops after its use. No two calls in
one process give the same name, whatever their environments, so nothing that a process keeps by
name, as the interpreter keeps the native code of a name, can serve a later definition. -/
def temporaryName (env : Environment) (base : Name) : BaseIO Name :=
  nextTemporary.modifyGet fun first =>
    let i := freshName.freshIndex env base first
    (base.appendIndexAfter i, i + 1)

/-- Add the definition `n : ty := e` and compile it. -/
def addSolidDecl (n : Name) (ty e : Expr) : CoreM Unit :=
  addAndCompile <| .defnDecl {
    name := n, levelParams := [], type := ty, value := e, hints := .opaque, safety := .safe }

/-- All diagnostic parts share the deadline of the solid. -/
structure Window where
  /-- Authorization and cancellation of the current command. -/
  session : Measure.Session
  /-- Absolute monotonic deadline in milliseconds. -/
  deadline : Nat

-- Evaluate a diagnostic part in a task of its own. Drop its temporary definition.
private def spawnPart {α : Type} (e ty : Expr) (result : Bool) (f : Res Solid → α) :
    CoreM (Task (Except String α)) :=
  withoutModifyingEnv do
    let n ← temporaryName (← getEnv) `_cadPart
    addSolidDecl n ty e
    return spawnWith (← getEnv) (← getOptions) n result f

/-- Evaluate a diagnostic part while the request remains current. Wait only until the command
deadline. -/
def evalPart {α : Type} (e ty : Expr) (result : Bool) (w : Window) (f : Res Solid → α) :
    CoreM (Option (Except String α)) := do
  if (← IO.monoMsNow) ≥ w.deadline || (← w.session.status) == .stale then return none
  let t ← spawnPart e ty result f
  awaitFor t (w.deadline - (← IO.monoMsNow)) (some w.session)

/-! ### The parts of a term -/

/-- A part of the term of a `#cad` command that is a solid. -/
structure Piece where
  /-- Its syntax. -/
  stx : Syntax
  /-- Its range in the file. -/
  range : Syntax.Range
  /-- Its elaborated term, closed. -/
  expr : Expr
  /-- Its type: the type of the result of an operation when true, `LeanKernel.Solid` when false. -/
  result : Bool
  deriving Inhabited

/-- The term information of the tree `t`, at any depth, except that of a term that compiled code
erases (`CadView.Cad.erased`: a proof, a type or a function that makes types) and of everything
inside it, which builds no part of the solid. -/
partial def keptTermInfos : InfoTree → MetaM (Array TermInfo)
  | .context _ t => keptTermInfos t
  | .node (.ofTermInfo ti) cs => do
    if ← withLCtx ti.lctx {} do erased (← instantiateMVars ti.expr) then return #[]
    cs.foldlM (init := #[ti]) fun acc c => return acc ++ (← keptTermInfos c)
  | .node _ cs => cs.foldlM (init := #[]) fun acc c => return acc ++ (← keptTermInfos c)
  | .hole _ => return #[]

/-- True if the range `a` lies inside the range `b`, ends included. -/
def Piece.within (a b : Syntax.Range) : Bool :=
  b.start ≤ a.start && a.stop ≤ b.stop

/-- True if the ranges `a` and `b` are the same. -/
def Piece.sameRange (a b : Syntax.Range) : Bool :=
  a.start == b.start && a.stop == b.stop

/-- The parts of the term `whole` that are solids, from the term information of `trees`: each
part with a range in the source, a closed elaborated term and a type of solids, one for each
range, outside the proofs and types of the term (`keptTermInfos`). `whole` itself comes first. -/
def piecesOf (whole : Piece) (trees : Array InfoTree) : TermElabM (Array Piece) := do
  let mut out := #[whole]
  for t in trees do
    for ti in ← keptTermInfos t do
      let some r := ti.stx.getRange? (canonicalOnly := true) | continue
      unless Piece.within r whole.range do continue
      if out.any (Piece.sameRange ·.range r) then continue
      let e ← instantiateMVars ti.expr
      if e.hasMVar || e.hasFVar || e.hasLooseBVars || e.hasSyntheticSorry then continue
      let kind ← try solidKind? (← inferType e) catch _ => pure none
      let some result := kind | continue
      out := out.push { stx := ti.stx, range := r, expr := e, result }
  return out

/-- The parts of `all` directly inside `p`: inside it and inside no other part that is inside
it, in the order of the source. -/
def kidsOf (all : Array Piece) (p : Piece) : Array Piece :=
  let inner := all.filter fun q => Piece.within q.range p.range && !Piece.sameRange q.range p.range
  let direct := inner.filter fun q => !inner.any fun r =>
    Piece.within q.range r.range && !Piece.sameRange q.range r.range
  direct.qsort (·.range.start < ·.range.start)

/-- The type of the term with the record `r`. -/
def Record.type (r : Record) : Expr :=
  if r.loft then loftTypeOf r.result r.built
  else if r.bodies then bodiesType r.result else solidType r.result

/-- Whether `ty` is the type of a loft with solids, or of the result of an operation with one. -/
def isBuilt (ty : Expr) : MetaM Bool :=
  isDefEq ty (loftTypeOf false true) <||> isDefEq ty (loftTypeOf true true)

/-- Whether `ty` is the type of a loft, with `true` for the result of an operation. -/
def loftKind? (ty : Expr) : MetaM (Option Bool) := do
  if ← isDefEq ty (loftTypeOf false true) then return some false
  if ← isDefEq ty (loftTypeOf true true) then return some true
  if ← isDefEq ty (loftTypeOf false) then return some false
  if ← isDefEq ty (loftTypeOf true) then return some true
  return none

/-- Why leancad refuses the value of `e` (of the type `solidType result`), if it does; `none`
also when the evaluation fails or exceeds the command deadline. -/
def refusalOf (e : Expr) (result : Bool) (win : Window) : TermElabM (Option Refusal) := do
  let r ← evalPart e (solidType result) result win fun
    | .ok s => s.no
    | .error why => some why
  match r with
  | some (.ok why?) => return why?
  | _ => return none

/-- The smallest part of the refused part `p` whose own value leancad refuses, with the reason:
the first refused part directly inside `p`, searched again, or `p` itself with `why` when no part
directly inside it is refused. -/
partial def locate (all : Array Piece) (p : Piece) (why : Refusal) (win : Window) :
    TermElabM (Piece × Refusal) := do
  for k in kidsOf all p do
    if let some w ← refusalOf k.expr k.result win then
      return ← locate all k w win
  return (p, why)

/-- The largest closed parts of `e` that are solids, not under a binder and outside the parts that
compiled code erases (`CadView.Cad.erased`), in order. -/
partial def exprKids (e : Expr) : MetaM (Array (Expr × Bool)) := do
  let mut out := #[]
  for a in e.getAppArgs do
    if a.hasLooseBVars || a.hasFVar || a.hasMVar then continue
    if ← erased a then continue
    match ← (try solidKind? (← inferType a) catch _ => pure none) with
    | some result => out := out.push (a, result)
    | none => out := out ++ (← exprKids a)
  return out

/-- The smallest refused part of the closed term `e`, searched in its terms as `locate` searches
in the source. -/
partial def locateExpr (e : Expr) (why : Refusal) (win : Window) : TermElabM (Expr × Refusal) := do
  for (k, result) in ← exprKids e do
    if let some w ← refusalOf k result win then
      return ← locateExpr k w win
  return (e, why)

/-- The refusal of the part `p` in words, with leancad's own sentence. When `p` is a use of a
definition outside leancad, its body is searched one level down (`locateExpr`), and the message
names the refused part of it. -/
def refusalText (p : Piece) (why : Refusal) (win : Window) : TermElabM String := do
  let plain := s!"leancad refused this part: {why.why}"
  let some c := p.expr.getAppFn.constName? | return plain
  if (moduleOf? (← getEnv) c).any fun m => isKernel m || isLeanLibrary m then return plain
  let some body ← (try unfoldDefinition? p.expr catch _ => pure none) | return plain
  let body := body.headBeta
  let (part, w) ← locateExpr body why win
  if part == body then return plain
  let line := match ← findDeclarationRanges? c with
    | some r => s!" (line {r.range.pos.line})"
    | none => ""
  return s!"leancad refused a part of {c}{line}, {← ppExpr part}: {w.why}"

/-! ### The angles of `LeanKernel.degrees` -/

/-- The angle and the mark of the temporary definition `decl`. -/
unsafe def evalMarkUnsafe (env : Environment) (opts : Options) (decl : Name) :
    Except String (Rat × Exactness) :=
  env.evalConst (Rat × Exactness) opts decl

/-- The proposed angle and its ordinary mark, or the error of evaluation. -/
@[implemented_by evalMarkUnsafe]
opaque evalMark (env : Environment) (opts : Options) (decl : Name) :
    Except String (Rat × Exactness)

/-- Evaluate the argument and its ordinary mark together. Neither clears a scan hit. -/
def spawnMark (a : Expr) : CoreM (Task (Except String (Rat × Exactness))) := do
  try
    withoutModifyingEnv do
      let n ← temporaryName (← getEnv) `_cadAngle
      let rat := Lean.mkConst ``Rat
      let mark := Lean.mkConst ``Exactness
      let ty := mkApp2 (Lean.mkConst ``Prod [0, 0]) rat mark
      let pair := mkApp4 (Lean.mkConst ``Prod.mk [0, 0]) rat mark (.bvar 0)
        (mkApp (Lean.mkConst ``degreesExactness) (.bvar 0))
      addSolidDecl n ty (.letE `angle rat a pair false)
      let env ← getEnv
      let opts ← getOptions
      return Task.spawn (prio := .dedicated) fun _ => evalMark env opts n
  catch e => return .pure (.error (← e.toMessageData.toString))

/-- The scan of the term `e` (`CadView.Cad.scan` with `budget`, the angles `exact` that leancad
marks exact and the lemmas of the form of a `@[csimp]` lemma `forms`), with a hit for each lemma
of its replacements that rests on an axiom other than the three standard ones (`unprovedHits`). -/
def scanTerm (env : Environment) (e : Expr) (budget : Nat) (forms : CsimpForms)
    (exact : Array Expr := #[]) : MetaM Scan := do
  let s ← scan env e budget exact forms
  return { s with hits := sortHits (s.hits ++ (← unprovedHits s)) }

/-- What `#cad` knows of the calls of `LeanKernel.degrees` in its term. -/
structure Angles where
  /-- The scan of the term, with the calls taken out whose angle leancad marks exact. -/
  scan : Scan
  /-- The angles of the other visible calls, each with leancad's mark (`none` when it was not
  computed in time). -/
  marks : Array (Expr × Option Exactness) := #[]
  /-- The lemmas that can put other code in the place of a constant that the code computing the
  solid or leancad's mark names (`angleBlockers`). When there is one, no angle is asked about. -/
  replaced : Array Name := #[]
  /-- The angles that leancad marks exact, whose calls `scan` takes for the angle alone. -/
  exact : Array Expr := #[]
  deriving Inhabited

private structure Proposals where
  args : Array Expr := #[]
  values : Array Rat := #[]
  marks : Array (Option Exactness) := #[]
  replaced : Array Name := #[]
  failure : Option Measure.Failure := none

private def angleProposal (session : Measure.Session) (key : MemoKey) (deadline : Nat) :
    CoreM (Option (Rat × Exactness)) := do
  repeat
    Core.checkInterrupted
    if (← session.status) == .stale then return none
    if let some task ← Measure.angleTask? session key (spawnMark key.term) then
      return (← awaitFor task (deadline - (← IO.monoMsNow)) (some session)).bind Except.toOption
    if (← IO.monoMsNow) ≥ deadline then return none
    IO.sleep 2
  return none

-- Find every eligible expression before starting any task. degreesArgs deduplicates by
-- expression, and warningsFor retains every source occurrence of a rounded argument.
private def anglesOf (session : Measure.Session) (env : Environment) (e : Expr) (s : Scan)
    (forms : CsimpForms) (budget deadline : Nat) : MetaM Proposals := do
  unless s.hits.any (·.1.name == ``degrees) do return {}
  let replaced := angleBlockers env s
  unless replaced.isEmpty do return { replaced }
  let mut keys := #[]
  for a in ← degreesArgs e do
    let sa ← scan env a budget (forms := forms)
    unless angleAskable sa do continue
    if keys.size ≥ Measure.maxAngles then return { failure := some .data }
    keys := keys.push (memoKey env a sa 0)
  let mut p : Proposals := {}
  for k in keys do
    let answer ← if p.failure.isSome then pure none else angleProposal session k deadline
    p := { p with args := p.args.push k.term, marks := p.marks.push (answer.map Prod.snd) }
    match answer with
    | some (r, _) => p := { p with values := p.values.push r }
    | none =>
      let why := if (← IO.monoMsNow) ≥ deadline then Measure.Failure.timeout else .data
      p := { p with failure := some why }
  return p

private def finalScan (env : Environment) (e : Expr) (s : Scan) (forms : CsimpForms)
    (budget : Nat) (p : Proposals) (marks : Array (Option Exactness)) : MetaM Angles := do
  let rows := p.args.zip marks
  let exact := rows.filterMap fun (a, m) => if m == some .exact then some a else none
  let cleared ← if exact.isEmpty then pure s else scanTerm env e budget forms exact
  return ⟨cleared, rows.filter (·.2 != some .exact), p.replaced, exact⟩

/-! ### Labels and warnings -/

/-- The surfaces of each part of `all`, evaluated (an empty list for a part whose evaluation fails,
is refused or exceeds the command deadline). -/
def surfsOfPieces (all : Array Piece) (win : Window) : TermElabM (Array (List Surf)) :=
  all.mapM fun p => do
    let r ← evalPart p.expr (solidType p.result) p.result win fun
      | .ok s => s.surfsOf
      | .error _ => []
    return match r with
      | some (.ok l) => l
      | _ => []

/-- True if every surface of `want` is one of `have_`, as leancad tells two surfaces apart
(`LeanKernel.Surf.same`). -/
def holdsAll (have_ want : List Surf) : Bool :=
  want.all fun s => have_.any fun t => (t.same s).isSome

/-- The index in `all` of the smallest part that satisfies `ok`, or `0` (the whole term). -/
def smallest (all : Array Piece) (ok : Nat → Bool) : Nat := Id.run do
  let mut best := 0
  for i in [0:all.size] do
    if ok i then
      let a := all[i]!.range
      let b := all[best]!.range
      if a.stop.byteIdx - a.start.byteIdx < b.stop.byteIdx - b.start.byteIdx then best := i
  return best

/-- The indices in `all` of the smallest parts that satisfy `ok`: each such part with no other such
part inside it. The whole term (index `0`) when no part satisfies `ok`. -/
def smallestEach (all : Array Piece) (ok : Nat → Bool) : Array Nat :=
  let hits := (List.range all.size).filter ok
  let least := hits.filter fun i => !hits.any fun j =>
    Piece.within all[j]!.range all[i]!.range && !Piece.sameRange all[j]!.range all[i]!.range
  if least.isEmpty then #[0] else least.toArray

/-- The warning for the angle `a` of a call of `LeanKernel.degrees` that leancad does not mark
exact, with leancad's mark `m` (`none` when it was not computed). -/
def angleText (a : Expr) (m : Option Exactness) : MetaM String := do
  let what := s!"the angle {← ppExpr a} of LeanKernel.degrees"
  return match m with
    | some .rounded => s!"leancad marks {what} rounded (LeanKernel.degreesExactness): degrees \
        gives the cosine and sine of a nearby angle, so the values are exact only for a solid near \
        this one"
    | some k => s!"leancad marks {what} {k} (LeanKernel.degreesExactness)"
    | none => s!"leancad's mark for {what} (LeanKernel.degreesExactness) could not be confirmed"

/-- The reason why no angle of `LeanKernel.degrees` was asked about: the lemmas `thms`
(`angleBlockers`). -/
def replacedText (thms : Array Name) : String :=
  let names := ", ".intercalate (thms.map (·.eraseMacroScopes.toString)).toList
  let (lemmas, can) := if thms.size == 1 then ("lemma", "can") else ("lemmas", "can each")
  s!"#cad does not ask leancad whether degrees rounds an angle, because the {lemmas} {names}, of \
    the form of a @[csimp] lemma, {can} put other code in the place of a function that the \
    compiled code of this term or of leancad's mark names"

/-- The warnings for a report whose label is approximate, grouped by part, as (part, sentences):
when leancad's word on the boundary is not exact, each sign of floating point at the smallest part
of the term that holds its surfaces (or leancad's mark at the whole term when the boundary shows
no sign); each angle of `a.marks` at every smallest part whose compiled code calls
`LeanKernel.degrees` with it; and each function of the scan `a.scan` at every smallest part that
uses it (a function used in two places has a warning at each), with the reason why no angle was
asked about (`a.replaced`) beside each use of `degrees`. The scan is complete here: `#cad`
evaluates no term whose scan stopped. -/
def warningsFor (all : Array Piece) (word : KernelWord) (a : Angles)
    (surfs : Array (List Surf)) (other : Option KernelWord := none) :
    TermElabM (Array (Nat × Array String)) := do
  let s := a.scan
  let mut out : Array (Nat × Array String) := #[]
  let add := fun (out : Array (Nat × Array String)) (i : Nat) (w : String) =>
    match out.findIdx? (·.1 == i) with
    | some j => if out[j]!.2.contains w then out else out.modify j fun (i, ws) => (i, ws.push w)
    | none => out.push (i, #[w])
  for w in #[word] ++ other.toArray do
    if w.exact then continue
    if w.mark == .rounded then
      out := add out 0 "leancad marks an input of this recipe as rounded"
    if w.inexact.isEmpty then
      if w.mark == .approximate then
        out := add out 0 "leancad marks this recipe or its boundary as approximate"
    else
      for r in w.inexact do
        let i := smallest all fun j => holdsAll (surfs[j]!) r.surfs
        out := add out i r.words
  let env ← getEnv
  -- what compiled code keeps of each part: a warning goes only where the part runs what it names
  let kept ← all.mapM fun p => keptParts p.expr a.exact
  for (angle, m) in a.marks do
    let text ← angleText angle m
    for i in smallestEach all fun j => kept[j]!.angles.contains angle do
      out := add out i text
  for (w, origin) in s.hits do
    let what := if origin == w.name then s!"{userName w.name} {w.why}"
      else s!"{userName origin} uses {userName w.name}, which {w.why}"
    -- a box given by hand in the term itself goes at the parts that give it, not at every use of
    -- the function of leancad that takes it
    let at_ (j : Nat) : Bool :=
      if w.name == origin && takesBox env origin then kept[j]!.byHand.contains origin
      else kept[j]!.consts.contains origin
    for i in smallestEach all at_ do
      out := add out i what
      if w.name == ``degrees && !a.replaced.isEmpty then out := add out i (replacedText a.replaced)
  return out

/-- How an axiom is named in a message: `sorry` for `sorryAx`, a proof by compiled code for an
axiom that stands for one (`isCompiledAxiom`, as `native_decide` adds), else "the axiom" and its
name as the user wrote it. -/
def axiomWords (a : Name) : String :=
  if a == ``sorryAx then "sorry"
  else if isCompiledAxiom a then "a proof by compiled code (native_decide)"
  else s!"the axiom {(privateToUserName? a).getD a}"

/-- The axioms `axs` as a list in words (`axiomWords`). -/
def axiomsText (axs : Array Name) : String :=
  ", ".intercalate (axs.map axiomWords).toList

/-- The name `n` (as the user wrote it, `userName`) cut before its first internal component, with
that component's text: `(n, none)` for a name with none. A name that Lean makes for a declaration
of its own has the name of the declaration it was made for before such a component: `d._proof_1`
for a proof in the definition `d`, `d._unsafe_rec` for the body of the `partial` definition `d`. -/
def splitInternal (n : Name) : Name × Option String :=
  let cs := (userName n).components
  match cs.findIdx? (·.isInternal) with
  | some i =>
    let k := match cs[i]! with
      | .str _ s => s
      | c => toString c
    ((cs.take i).foldl (· ++ ·) .anonymous, some k)
  | none => (userName n, none)

/-- How a constant `c` is named in a message about the term whose definition is `decl`
(`addSolidDecl`): as the user wrote it; for a name that Lean made, by what it was made for: "a
proof in this part" for a proof that Lean put in a declaration of its own when it elaborated the
term or added `decl`, "the body of `d`" for the twin `Compiler.mkUnsafeRecName d` that the compiler
runs in the place of `d` (the body of a `partial` or recursive definition, also one that a macro
made), "a proof in `d`" for a proof in the declaration `d`, and "code that Lean made for `d`" for
any other; a name of the form that Lean's compiler gives to its own code (`compilerNamed`) as it is
written, as Lean makes no declaration under such a name. -/
def constWords (decl c : Name) : String :=
  if decl.isPrefixOf c && c != decl then "a proof in this part"
  else if let some d := Compiler.isUnsafeRecName? c then s!"the body of {userName d}"
  else if compilerNamed c then toString (userName c)
  else match splitInternal c with
    | (n, none) => toString n
    | (d, some k) =>
      -- a lemma that Lean made while it elaborated the term, outside any declaration
      let whose := if d.isAnonymous then "this part" else toString d
      if k == "_unsafe_rec" then s!"the body of {whose}"
      else if k.startsWith "_proof" then s!"a proof in {whose}"
      else s!"code that Lean made for {whose}"

/-- How the constant `c` is named in a reason why a term is not evaluated (`constWords`, with the
term's definition `decl`), with what it does in compiled code when it is the lemma of one of the
replacements `replaced` (`CadView.Cad.Scan.replaced`): the compiler relies on the equation of
such a lemma as on a proof. -/
def proofWords (decl : Name) (replaced : Array Replacement) (c : Name) : String :=
  match replaced.find? (·.thm == c) with
  | some r =>
    let how := if r.inForce then "puts" else "can put"
    s!"the lemma {userName c} (it {how} {userName r.target} in the place of \
      {userName r.source} in compiled code)"
  | none => constWords decl c

/-- The reason why a term is not evaluated: the constant `c` rests on the axioms `axs` (`c` itself
when `axs` is `#[c]`), and the term, whose definition is `decl`, reaches it through its constant
`origin`. A constant that Lean made for `origin` itself (a proof in it, its body) is named as part
of `origin` (`constWords`), and the lemma of a replacement of `replaced` by what it puts in place
(`proofWords`). -/
def unprovedText (decl c : Name) (axs : Array Name) (origin : Name)
    (replaced : Array Replacement := #[]) : String :=
  let own := axs == #[c]
  if c == origin || (splitInternal c).1 == userName origin then
    if own then s!"this part uses {axiomWords c}"
    else s!"{proofWords decl replaced c} rests on {axiomsText axs}"
  else if own then s!"{constWords decl origin} uses {axiomWords c}"
  else s!"{constWords decl origin} uses {proofWords decl replaced c}, which rests on \
    {axiomsText axs}"

/-- The reason `u` of `recheck` in words, for the term whose definition is `decl`: the term itself
is "this term", any other declaration is named as `constWords` names it. -/
def uncheckedText (decl : Name) (u : Unchecked) : String :=
  let w (c : Name) : String := if c == decl then "this term" else constWords decl c
  match u with
  | .rejected c why => s!"Lean's kernel does not accept {w c}: {why}"
  | .unfinished c why => s!"Lean's kernel did not finish its check of {w c}: {why} (each \
      declaration is checked within the maxHeartbeats and maxRecDepth of the command)"
  | .cycle c d => s!"{w c} uses {w d}, which leads back to {w c}: a declaration defined through \
      itself, which Lean's kernel does not accept"
  | .missing c d => s!"{w c} uses {userName d}, which the environment does not hold, which \
      Lean's kernel does not accept"
  | .overBudget size budget more =>
    s!"the term relies on {if more then "more than " else ""}{size} \
      {if size == 1 && !more then "declaration" else "declarations"} outside leancad and Lean's \
      own library, more than #cad has Lean's kernel check again ({budget}), so none of them was \
      checked (to check more: set_option cad.kernelBudget <declarations> in #cad …)"
  | .twoDeclarations c => s!"the environment holds two declarations of {w c}: the one that Lean's \
      kernel holds is not the one that Lean elaborated and compiled, as after Lean's kernel \
      refused a declaration whose error was not shown, or a metaprogram added one without the \
      kernel's check, under a name that is taken"
  | .unsafeCode c => s!"{w c} is unsafe code, which Lean's kernel checks without the rules that \
      keep a proof true, so a proof in it can be false without sorry or an axiom"

/-- Why `#cad` evaluates no term whose scan stopped at the budget `budget`. -/
def unscannedText (budget : Nat) : String :=
  s!"the term reaches more definitions than #cad looks through ({budget} \
    {if budget == 1 then "constant" else "constants"}), so it cannot rule out a proof that the \
    compiled code relies on and that rests on sorry or another axiom (to look through more: \
    set_option cad.scanBudget <constants> in #cad …)"

/-- The reasons for a term that rests on an axiom other than the three standard ones, each with the
constant of the term at whose uses it is given: for each constant of `unproved`
(`unprovedProofs`), one for each constant of the term through which the term reaches it, except
the reason of that constant itself, or of an axiom alone, when another constant reached through it
rests on the same axioms and says more. The term's definition is `decl` and its replacements are
`replaced` (`unprovedText`). -/
def unprovedReasons (decl : Name) (unproved : Array (Name × Array Name × Array Name))
    (replaced : Array Replacement := #[]) : Array (Name × String) := Id.run do
  let mut out := #[]
  for (c, axs, origins) in unproved do
    for o in origins do
      let others := unproved.filter fun (c', _, os) => c' != c && c' != o && os.contains o
      if (c == o || axs == #[c]) && axs.all (fun a => others.any (·.2.1.contains a)) then continue
      out := out.push (o, unprovedText decl c axs o replaced)
  return out

/-- The errors for a term that rests on an axiom other than the three standard ones, or whose
scan did not see every proof, grouped by part, as (part, sentences): each reason of
`unprovedReasons` at every smallest part of `all` that uses its constant of the term, the axioms
`rest` of the whole term (found when `unproved` is empty) at the whole term, and, when the scan
stopped at its budget `budget` (`complete` false), that reason at the whole term. The lemmas of the
replacements `replaced` are named by what they put in place (`proofWords`). -/
def proofRefusals (decl : Name) (all : Array Piece)
    (unproved : Array (Name × Array Name × Array Name)) (rest : Array Name) (complete : Bool)
    (budget : Nat) (replaced : Array Replacement := #[]) (whole : Array String := #[]) :
    Array (Nat × Array String) := Id.run do
  let mut out : Array (Nat × Array String) := #[]
  let add := fun (out : Array (Nat × Array String)) (i : Nat) (w : String) =>
    match out.findIdx? (·.1 == i) with
    | some j => if out[j]!.2.contains w then out else out.modify j fun (i, ws) => (i, ws.push w)
    | none => out.push (i, #[w])
  for (o, w) in unprovedReasons decl unproved replaced do
    for i in smallestEach all fun j => (all[j]!.expr.find? (·.isConstOf o)).isSome do
      out := add out i w
  unless rest.isEmpty do out := add out 0 s!"the term rests on {axiomsText rest}"
  unless complete do out := add out 0 (unscannedText budget)
  for w in whole do out := add out 0 w
  return out

/-- Every reason of `proofRefusals`, each once, in its order, without the parts: what the CAD worker
shows for a scene or a picture of the term (`CadView.Cad.Record.refused?`). -/
def proofReasons (decl : Name) (unproved : Array (Name × Array Name × Array Name))
    (rest : Array Name) (complete : Bool) (budget : Nat) (replaced : Array Replacement := #[])
    (whole : Array String := #[]) : Array String := Id.run do
  let mut out : Array String := #[]
  for (_, w) in unprovedReasons decl unproved replaced do
    unless out.contains w do out := out.push w
  unless rest.isEmpty do out := out.push s!"the term rests on {axiomsText rest}"
  unless complete do out := out.push (unscannedText budget)
  for w in whole do unless out.contains w do out := out.push w
  return out

/-- The most reasons that one warning gives in full. -/
def reasonsShown : Nat := 4

/-- `t` with each name `«n_external:file:...»` as `n`. Lean ends the name that it makes for an
instance in a file outside each package with `_external:file:` and the path of the file. -/
def withoutPaths (t : String) : String :=
  match t.splitOn "_external:file:" with
  | [] => t
  | first :: rest => rest.foldl (init := first) fun out seg =>
    match (out.splitOn "«").reverse, seg.splitOn "»" with
    | name :: before@(_ :: _), _ :: after@(_ :: _) =>
      "«".intercalate before.reverse ++ name ++ "»".intercalate after
    | _, _ => out ++ "_external:file:" ++ seg

/-- The reasons `ws` of one warning as one text: the first `reasonsShown` of them, and how many
more there are. -/
def reasonsText (ws : Array String) : String :=
  let shown := withoutPaths ("; ".intercalate (ws.extract 0 reasonsShown).toList)
  if ws.size ≤ reasonsShown then shown
  else
    let more := ws.size - reasonsShown
    s!"{shown}; and {more} more {if more == 1 then "reason" else "reasons"} of these kinds"

/-- Why `#cad` evaluates no term while the environment holds the declarations `ns` (not empty),
whose names have the form that Lean's compiler gives to the code that it makes for a definition
(`compilerNamedDecls`): the first `reasonsShown` of them by name, and how many more there are. -/
def compilerNamedText (ns : Array Name) : String :=
  let names := (ns.map (toString <| userName ·)).qsort (· < ·)
  let shown := ", ".intercalate (names.extract 0 reasonsShown).toList
  let more := names.size - reasonsShown
  let list := if names.size ≤ reasonsShown then shown else s!"{shown} and {more} more"
  let (whose, has) := if names.size == 1 then ("whose name", "has") else ("whose names", "have")
  s!"the environment holds {list}, {whose} {has} the form that Lean's compiler gives to the code \
    that it makes for a definition; compiled code is found by its name, so #cad cannot tell which \
    code runs for this term"

/-- The error of a term that `#cad` does not evaluate, with its reasons `ws` (`reasonsText`), and,
when `proofs` is true (a reason is about a proof), why a proof matters to compiled code. -/
def refusedText (ws : Array String) (proofs : Bool := true) : String :=
  let why := if proofs then " Compiled code relies on proofs without checking them: with a false \
    proof it can read outside an array or take a case that cannot happen, compute what is not the \
    value of the term, or crash." else ""
  s!"#cad does not evaluate this solid: {reasonsText ws}.{why}"

/-- The statements of the linked theorems `thms`, with what their axioms rule out. Show up to
256 characters of each statement as Lean prints it. Keep the notes outside that limit. -/
def linksText (thms : Array Name) : MetaM String := do
  let limit := 256
  let mut lines := #["Theorems linked to this solid",
    "A link means only that the statement mentions this solid. See the mark beside each theorem \
      for IDEiL's re-check. This message gives no verdict."]
  for t in thms do
    let statement := (← ppExpr (← getConstInfo t).type).pretty
    let text := if statement.length ≤ limit then statement
      else s!"{statement.take limit}… (first {limit} characters)"
    lines := lines.push s!"{t} : {text}"
    if let some note := axiomNote? (← collectAxioms t) then
      lines := lines.push s!"{t}: {note}."
  return "\n".intercalate lines.toList

/-! ### The command -/

/-! ### Shells that leave no hollow -/

/-- A call of `LeanKernel.Solid.shell` or `LeanKernel.Solid.hollowed` in a term. -/
private structure WallCall where
  /-- The call. It can have variables of the term around it. -/
  call : Expr
  /-- The definition of the file that has the call, `none` for the term itself. -/
  within? : Option Name
  /-- A closed term of the type `solidType true`: an error with leancad's words when the wall is
  shown to leave no hollow, else a solid. -/
  probe : Expr

-- What leancad has to say whether the wall of a call leaves a hollow.
private def wallTest? : Name → Option Name
  | ``Solid.shell => some (``Solid ++ `shellFills)
  | ``Solid.hollowed => some (``Solid ++ `hollowedFills)
  | _ => none

-- `x.elim (.ok s) .error` for `x : Option Refusal`.
private def probeOf (test : Name) (args : Array Expr) : Expr :=
  let (r, s) := (.const ``Refusal [], .const ``Solid [])
  mkApp5 (.const ``Option.elim [0, 1]) r (solidType true) (mkAppN (.const test []) args)
    (mkApp3 (.const ``Except.ok [0, 0]) r s args[0]!) (mkApp2 (.const ``Except.error [0, 0]) r s)

/-- The first calls in `e` that make a wall: in the term, in the steps of a `do` block, and in the
definitions of the file that it uses, `depth` of them inside each other. A call that runs only in
some cases, in a branch or in a function, is left out: whether it ran is not known. -/
private partial def wallCalls (e : Expr) (depth : Nat := 8) (within? : Option Name := none) :
    StateT Nat MetaM (Array WallCall) := do
  if (← get) == 0 then return #[]
  modify (· - 1)
  match e with
  | .mdata _ e => wallCalls e depth within?
  | .letE n ty v b _ =>
    let inner ← withLetDecl n ty v fun x => do
      (← wallCalls (b.instantiate1 x) depth within?).mapM fun c =>
        return { c with probe := ← mkLetFVars #[x] c.probe (usedLetOnly := false) }
    return (← wallCalls v depth within?) ++ inner
  | .app .. | .const .. =>
    let .const f _ := e.getAppFn | return #[]
    let args := e.getAppArgs
    if f == ``Bind.bind && args.size == 6 then
      let steps ← wallCalls args[4]! depth within?
      let .lam n ty b _ := args[5]!.consumeMData | return steps
      let inner ← withLocalDeclD n ty fun x => do
        (← wallCalls (b.instantiate1 x) depth within?).mapM fun c => do
          let rest ← mkLambdaFVars #[x] c.probe
          let step := args.set! 3 (.const ``Solid []) |>.set! 5 rest
          return { c with probe := mkAppN e.getAppFn step }
      return steps ++ inner
    if let some test := wallTest? f then
      -- (the test is about the offset that a shell takes when no other one is given)
      let plain := args.size == 3 ||
        args.size == 4 && args[3]!.consumeMData.isConstOf ``Solid.sharply
      if plain && (← getEnv).contains test then
        return (← wallCalls args[0]! depth within?).push
          { call := e, within?, probe := probeOf test (args.extract 0 3) }
    if #[``ite, ``dite, ``cond].contains f || (← isMatcher f) then return #[]
    let ours := (moduleOf? (← getEnv) f).all fun m => !isKernel m && !isLeanLibrary m
    if ours && depth > 0 then
      if let some b ← (try unfoldDefinition? e catch _ => pure none) then
        return ← wallCalls b.headBeta (depth - 1) (some f)
    let mut found := #[]
    for a in args do
      found := found ++ (← wallCalls a depth within?)
    return found
  | _ => return #[]

private initialize wallsBusy : IO.Ref Bool ← IO.mkRef false

/-- Warn at each wall of the term `all[0]!` that leancad shows to leave no hollow. leancad measures
such a solid, so this is no refusal. The search finds one more boundary, which cannot be stopped:
the command waits two seconds for it, and none begins while another one runs. -/
private def warnOfWalls (session : Measure.Session) (all : Array Piece) : TermElabM Unit := do
  let whole := all[0]!
  let (calls, _) ← (wallCalls whole.expr).run 2000
  let deadline := (← IO.monoMsNow) + 2000
  for c in calls.toSubarray 0 4 do
    if ← wallsBusy.modifyGet fun b => (b, true) then return
    let refusal? : Res Solid → Option Refusal
      | .error why => if why.kind == .invalid then some why else none
      | .ok _ => none
    let task ← try spawnPart c.probe (solidType true) true refusal?
      catch ex =>
        wallsBusy.set false
        if ex.isInterrupt then throw ex else continue
    discard <| BaseIO.mapTask (fun _ => wallsBusy.set false) task
    let answer ← awaitFor task (deadline - (← IO.monoMsNow)) (some session)
    let some (.ok (some why)) := answer | continue
    let place := (all.find? (·.expr.consumeMData == c.call)).getD whole
    let where_ := match c.within? with
      | some n => s!"A shell in {n} is solid"
      | none => "This shell is solid"
    logWarningAt place.stx m!"{where_}: {why.why}"

/-- A color of a body in the command `#cad`: the name of the body and a color, both as text. -/
syntax cadColor := str " := " str

/-- `#cad t` reports leancad's values for the solid `t` (a `LeanKernel.Solid` or a
`LeanKernel.Res LeanKernel.Solid`) with their labels, its refusals at the refused part, and the
theorems linked to it (see the module docstring of `CadView.Cad.Command`). For a part of several
bodies (`LeanKernel.Bodies` or `LeanKernel.Res LeanKernel.Bodies`) it reports each body by itself,
and their volumes added up. `#cad t where "top.inside" := "red", "top.outside" := "#3366cc"` gives
colors to bodies for the CAD view; they change nothing else. -/
syntax (name := cad) "#cad " term (ppLine "where " cadColor,+)? : command

/-- The colors that the clause `where "top.inside" := "red", …` of a command gives, each with the
place and the name of its body. A color that is no word of `Scene.colorWords` and not of the form
`#rrggbb`, and a second color for a body, are errors at their places and are left out. -/
def colorsOf (stx : Syntax) : CoreM (Array (Syntax × String × UInt32)) := do
  let mut out := #[]
  for c in stx[1].getSepArgs do
    let (some name, some text) := (c[0].isStrLit?, c[2].isStrLit?) | continue
    let some color := Scene.colorOf? text
      | logErrorAt c[2] m!"#cad does not know the color {text}. A color is one of \
          {", ".intercalate (Scene.colorWords.map (·.1)).toList}, or # and six digits such as \
          #cc3322."
        continue
    if out.any fun (_, n, _) => n == name then
      logErrorAt c[0] m!"the body {name} has two colors"
      continue
    out := out.push (c[0], name, color)
  return out

/-! ### Bounds on the volume -/

/-- The bounds on the volume of the solid of a command, being computed or known. -/
private structure BoundsJob where
  /-- The bytes under which the memo has them. -/
  key : ByteArray
  /-- The computation. -/
  task : Task Measure.BoundsAnswer
  /-- The recipe that Lean's kernel accepted for the term, when the verified measuring program
  computes the bounds; else they are not confirmed, for this reason. -/
  bound : Except Measure.Failure Measure.BoundRequest
  /-- True when the verified measuring program computes the bounds of what Lean's kernel accepted
  for the term. -/
  confirmed : Bool := bound.isOk

/-- How long a command with a host that hears of late answers waits for the bounds beside a value
that it has, in milliseconds. -/
private def boundsPatience : Nat := 500

/-- How long such a command waits for leancad's value when it has bounds to show, and for Lean's
check of its recipe. -/
private def valuePatience : Nat := 2000
/-- How long such a command waits for leancad's value at most, in milliseconds. -/
private def longestWait : Nat := 15000

/-- How long such a command lets Lean's kernel check, before its message is there, what no other run
can take over: the angles, the parts and a term with constants of its own command, in milliseconds.
A check that is cut gives the weaker label. A `cad.timeout` above the usual one asks to wait for it
(`patient`). The check of a recipe goes on beside the command (`Measure.checkingTask?`). -/
private def checkPatience : Nat := 5000

private def checkBy (deadline : Nat) (patient : Bool) : BaseIO Nat := do
  let soon := (← IO.monoMsNow) + checkPatience
  return if patient then deadline else min deadline soon

-- `before` is the environment before the command.
private def startBounds (session : Measure.Session) (before : Environment) (whole : Piece)
    (depth deadline limit : Nat) (patient : Bool) (recipe : ByteArray) :
    CoreM (Option BoundsJob) := do
  let hosted := session.lease.tool.isSome && (← session.status) == .live
  let build := if hosted then session.lease.build else ⟨Array.replicate 32 0⟩
  let some bytes := Measure.proposedFor? build depth whole.result recipe | return none
  let some request := Measure.request? bytes | return none
  let task (bound? : Option Measure.BoundRequest) :=
    -- bounds that nothing confirms are never found under the key of confirmed ones
    let key := if bound?.isSome then bytes else "weak".toUTF8 ++ bytes
    return (key, ← Measure.boundsTask session key limit
      (Measure.calculateBounds session (bound?.map (·.question))
        (Measure.boundsUntil request.value) limit))
  let checking? ← if !hosted || patient then pure none else
    Measure.checkingTask? session before depth whole.result whole.expr bytes limit fun bound => do
      let (_, bounds) ← task (some bound)
      discard <| IO.wait bounds
  let bound ← if !hosted then pure (.error .origin) else match checking? with
    | some c => match ← awaitFor c.bound valuePatience (some session) with
      | some r => pure r
      | none =>
        Measure.leaveChecking session c
        pure (.error .checking)
    | none => Measure.onThread do
      Measure.Budget.within (← checkBy deadline patient) fun fuel =>
        (Measure.bindRequest fuel build depth whole.result whole.expr #[] bytes).run
  let (key, task) ← task bound.toOption
  return some { key, task, bound }

/-- What the command says of the bounds of `job?` now. With a host that elaborates the command again
it waits `patience` milliseconds, else until they are there. -/
private def boundsNow (session : Measure.Session) (job? : Option BoundsJob) (limit patience : Nat) :
    CoreM Bounds := do
  let some job := job? | return .off
  let told : Measure.BoundsAnswer → Bounds
    | .ok a =>
      .found { a with checking := job.bound matches .error .checking } job.confirmed
    | .error why => .none why
  let hosted := session.lease.late?.isSome
  -- (the computation ends by itself at its limit)
  if let some r ← awaitFor job.task (if hosted then patience else limit + 5000) (some session) then
    return told r
  if ← Measure.leaveBounds session job.key job.task then return .running
  let last ← awaitFor job.task (limit + 5000) (some session)
  return (last.map told).getD (.none (Measure.Failure.noBounds .timeout))

/-- Wait until `ready` holds, at most `ms` milliseconds. -/
private def waitUntil (session : Measure.Session) (ms : Nat) (ready : BaseIO Bool) :
    CoreM Unit := do
  let start ← IO.monoMsNow
  repeat
    Core.checkInterrupted
    if (← session.status) == .stale then return
    if (← ready) || (← IO.monoMsNow) - start ≥ ms then return
    IO.sleep 5

/-! ### Lofts -/

-- The smallest call of `LeanKernel.Loft.through` in the source of the term `whole`: its syntax.
private partial def loftCall? (trees : Array InfoTree) (whole : Piece) :
    TermElabM (Option Syntax) := do
  let mut best : Option (Syntax × Nat) := none
  for t in trees do
    for ti in ← keptTermInfos t do
      let some r := ti.stx.getRange? (canonicalOnly := true) | continue
      unless Piece.within r whole.range do continue
      unless (← instantiateMVars ti.expr).getAppFn.isConstOf ``Loft.through do continue
      let n := r.stop.byteIdx - r.start.byteIdx
      -- (the name alone is not the call)
      unless (← instantiateMVars ti.expr).getAppNumArgs == 5 do continue
      if best.all (n < ·.2) then best := some (ti.stx, n)
  return best.map (·.1)

-- The call of `LeanKernel.Loft.through` that the loft `e` is by definition, and its arguments,
-- evaluated. Lean's kernel compares the call with `e`, and the arguments with those of the call.
private def loftRecipe? (e : Expr) (win : Window) :
    TermElabM (Option (Expr × Measure.LoftRecipe)) := do
  -- (smart unfolding would use a definition `f._sunfold` of the file, which can have other marks)
  let some call ← withOptions (smartUnfolding.set · false)
    (try whnfUntil e ``Loft.through catch _ => pure none) | return none
  unless call.getAppNumArgs == 5 do return none
  let value := mkAppN (mkConst ``Measure.LoftRecipe.mk) call.getAppArgs
  let t ← withoutModifyingEnv do
    let n ← temporaryName (← getEnv) `_cadLoft
    addSolidDecl n (mkConst ``Measure.LoftRecipe) value
    let (env, opts) := (← getEnv, ← getOptions)
    return Task.spawn (prio := .dedicated) fun _ => evalRecipe env opts n
  match ← awaitFor t (win.deadline - (← IO.monoMsNow)) (some win.session) with
  | some (.ok r) => return some (call, r)
  | _ => return none

-- Whether the term `e`, or a definition outside leancad and Lean's own library that it uses, names
-- a constant that computes in floating point (`floatingPoint`). leancad's own work on a loft does,
-- and the scan cannot tell it from that of the outlines. True also when more than `budget`
-- definitions are used.
private def ownFloats (env : Environment) (e : Expr) (budget : Nat) : Bool := Id.run do
  let mut todo := e.getUsedConstants
  let mut seen : NameSet := {}
  for _ in [0:budget] do
    let some c := todo.back? | return false
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if floatingPoint env c then return true
    if (moduleOf? env c).any fun m => isKernel m || isLeanLibrary m then continue
    if let some v := (env.find? c).bind (·.value? (allowOpaque := true)) then
      todo := todo ++ v.getUsedConstants
    if let some i := Compiler.getImplementedBy? env c then todo := todo.push i
  return !todo.isEmpty

-- The lofts whose bounds are computed in this process, at most 64, each with a number.
private initialize ownLofts : IO.Ref (Nat × List (MemoKey × Nat)) ← IO.mkRef (0, [])

-- The key in the memo of bounds for the term with the key `k` that is computed in this process.
-- It is the same as long as the term and all that it relies on are.
private def ownKey (k : MemoKey) : BaseIO ByteArray := do
  let n ← ownLofts.modifyGet fun (next, known) =>
    match known.find? (·.1 == k) with
    | some (_, n) => (n, (next, known))
    | none => (next, (next + 1, (k, next) :: known.take 63))
  return s!"own {n}".toUTF8

-- Start the computation of the bounds of the loft `whole`: by the measuring program when Lean's
-- kernel accepts its recipe for the term, else in this process, from the recipe or from the value
-- of the definition `decl`. A loft with solids (`built`) is always computed in this process.
private def startLoft (session : Measure.Session) (whole : Piece) (decl : Name) (built : Bool)
    (memo : MemoKey) (deadline limit : Nat) : TermElabM BoundsJob := do
  let hosted := session.lease.tool.isSome && (← session.status) == .live
  let found? ← if built then pure none else loftRecipe? whole.expr ⟨session, deadline⟩
  let recipe? := found?.map (·.2)
  let build := if hosted then session.lease.build else ⟨Array.replicate 32 0⟩
  let bytes? := recipe?.bind fun r => Measure.loftPayload? ⟨build, r⟩
  let bound? ← match bytes?, found? with
    | some bytes, some (call, _) =>
      if !hosted then pure none else Measure.onThread do
        Measure.Budget.within deadline fun fuel =>
          return (← (Measure.bindLoft fuel build whole.expr call bytes).run).toOption
    | _, _ => pure none
  let own ← ownKey memo
  let key := match bytes?, bound? with
    | some bytes, some _ => bytes
    | some bytes, none => "weak".toUTF8 ++ bytes
    | none, _ => own
  let (env, opts) := (← getEnv, ← getOptions)
  let task ← Measure.boundsTask session key limit <|
    Measure.calculateBounds session (bound?.map (·.question)) (fun _ => return match recipe? with
      | some r => Measure.loftBounds r.loft
      | none =>
        match if built then evalBuilt env opts decl whole.result Measure.builtBounds
          else evalLoft env opts decl whole.result Measure.loftBounds with
        | .ok a => a
        | .error e => .error s!"#cad could not evaluate this loft: {e}") limit
  return { key, task, bound := .error .origin, confirmed := bound?.isSome }

-- What the command says of the loft `whole`, `built` for a recipe with solids or another such
-- shape: the bounds on its volume, or why leancad refuses it.
private def reportLoft (whole : Piece) (built : Bool) (trees : Array InfoTree)
    (bounds : Bounds) : TermElabM Unit := do
  let compilation := cad.compilation.get (← getOptions)
  match bounds with
  | .found a confirmed =>
    logInfoAt whole.stx (boundsAloneText a confirmed "leancad gives no exact volume and no area \
      for a loft." compilation)
  | .running =>
    let kind := if built then "shape" else "loft"
    logInfoAt whole.stx s!"leancad has not finished this {kind} yet: it is still being \
      measured, and its number appears here by itself when the computation has ended."
  | .none why =>
    if why.startsWith Measure.approximateWords then
      logInfoAt whole.stx (why ++ atBuildText compilation)
    else if why.startsWith Measure.noVolumeWords then logWarningAt whole.stx why
    else if why.startsWith "leancad refused " then
      logErrorAt ((← loftCall? trees whole).getD whole.stx) why
    else logErrorAt whole.stx s!"There are no bounds on the volume of this loft: {why}."
  | .off => logErrorAt whole.stx "There is no number to show: leancad gives only bounds on the \
      volume of a loft, and set_option cad.bounds false turns them off."

private def bindWhole (session : Measure.Session) (fuel : Measure.Budget) (whole : Piece)
    (depth deadline : Nat) (c : Measure.Candidate) (p : Proposals)
    (known? : Option (Except Measure.Failure Measure.BoundRequest)) :
    ExceptT Measure.Failure CoreM (Measure.BoundRequest × Measure.Completed) := do
  unless (← session.status) == .live do throwThe Measure.Failure .origin
  if let some why := p.failure then throwThe Measure.Failure why
  -- the check of the same recipe for the same term does not begin again where it failed
  if let some (.error why) := known? then throwThe Measure.Failure why
  let build := session.lease.build
  let some bytes := Measure.proposed? build depth whole.result c p.values
    | throwThe Measure.Failure .data
  let b ← Measure.bindRequest fuel build depth whole.result whole.expr p.args bytes
    (known?.bind (·.toOption))
  return (b, ← Measure.confirm session b deadline)

-- Never trust a diagnostic part to move a clean warning unless its own recipe checks.
private def checkedSurfs (session : Measure.Session) (fuel : Measure.Budget) (p : Piece)
    (depth deadline : Nat) : CoreM (List Surf) := do
  if (← IO.monoMsNow) ≥ deadline || (← session.status) != .live then return []
  let build := session.lease.build
  let answer ← evalPart p.expr (solidType p.result) p.result ⟨session, deadline⟩
    fun v => Measure.payload? ⟨build, depth, p.result, v, #[]⟩
  let some (.ok (some bytes)) := answer | return []
  let .ok bound ← (Measure.bindRequest fuel build depth p.result p.expr #[] bytes).run | return []
  let .ok solid := bound.request.value | return []
  return solid.surfsOf

private def needsSurfs (w : KernelWord) : Bool := !w.exact && !w.inexact.isEmpty

-- Keep all kernel calls on one task. The extended kernel environments never leave the task.
private def choose (session : Measure.Session) (all : Array Piece) (depth deadline : Nat)
    (patient : Bool) (c : Measure.Candidate) (p : Proposals)
    (known? : Option (Except Measure.Failure Measure.BoundRequest)) :
    CoreM (Measure.Selection × Array (List Surf)) := do
  let stop ← checkBy deadline patient
  Measure.Budget.within stop fun fuel => do
  let confirmation ← (bindWhole session fuel all[0]! depth deadline c p known?).run
  let sel := Measure.select c.outcome p.marks confirmation
  let localize := match sel.outcome with
    | .failed why | .counted _ why => !why.surfs.isEmpty
    | .measured _ w _ => needsSurfs w || sel.otherWord.any needsSurfs
    | _ => false
  let mut surfaces := Array.replicate all.size []
  if localize && sel.failure.isNone then
    for i in [1:all.size] do
      try
        surfaces := surfaces.set! i (← checkedSurfs session fuel all[i]! depth deadline)
      catch _ => pure ()
  return (sel, surfaces)

-- Publish the accumulated messages while the host still holds the current generation.
-- When authorization alone lapses, retry publication with the ordinary approximate text.
private def publish (session : Measure.Session) (prior : MessageLog) (verified : Bool) :
    CoreM Bool := fun _ state => do
  let next := (← state.get).messages
  state.modify fun s => { s with messages := prior }
  let retry ← IO.mkRef false
  session.commit (publishing := true) fun access => do
    if access == .stale then return
    if verified && access != .live then retry.set true
    else state.modify fun s => { s with messages := next }
  retry.get

/-- The candidate `c` with its volume compared with leancad's bounds at the depth of `key`, for a
solid without bounds from `LeanKernel.Solid.volumeWithin`; `none` when the comparison does not end
by `deadline`. The memo keeps it, and a host that hears of late answers gets it then. `whole`
computes the candidate from the term where `c` has no recipe. -/
private def comparedAt (session : Measure.Session) (key : MemoKey) (result : Bool)
    (c : Measure.Candidate) (deadline : Nat) (whole : CoreM Measure.Computation) :
    CoreM (Option Measure.Candidate) := do
  let start : CoreM Measure.Computation :=
    match c.recipe.bind (Measure.solidOf? result) with
    | none => whole
    | some s =>
      return {
        recipe := .pure c.recipe
        whole := Task.spawn (prio := .dedicated) fun _ => .ok (c.compared s key.depth) }
  let ⟨_, task⟩ ← Measure.candidateTask session key start (wait := cad.timeout.get (← getOptions))
  match ← awaitFor task (deadline - (← IO.monoMsNow)) (some session) with
  | some (.ok c) => return some c
  | some (.error _) => return none
  | none =>
    discard <| Measure.leave session key task
    return none

private def reportFailure (whole : Piece) (why : Refusal) (all : Array Piece)
    (surfs : Array (List Surf)) (counts? : Option Counts) (bounds : Bounds) :
    TermElabM Unit := do
  -- a solid with bounds on its volume has an answer
  let severity : MessageSeverity := match bounds with
    | .found .. | .running => .warning
    | .off | .none _ => .error
  let more := match bounds with
    | .running => " Bounds on its volume are being computed."
    | .none no => s!" There are no bounds on its volume either: {no}."
    | .off | .found .. => ""
  let compilation := cad.compilation.get (← getOptions)
  let says := if counts?.isNone then "leancad gives no exact volume, no area and no boundary for \
      this solid: the warning says why."
    else "leancad gives no exact volume and no area for this solid: the warning says why."
  let says := match counts? with
    | some c => s!"{countsText c}\n{says}"
    | none => says
  match bounds with
  | .found a confirmed => logInfoAt whole.stx (boundsAloneText a confirmed says compilation)
  | _ => if let some c := counts? then logInfoAt whole.stx (countsText c)
  let about := if why.surfs.isEmpty then "" else
    s!"{if why.why.endsWith "." then "" else "."} It is about {Inexact.surfsWords why.surfs}."
  let did := if counts?.isSome then "measure" else "build or measure"
  logAt whole.stx m!"leancad did not {did} the boundary of this solid: \
    {why.why}{about}{more}" severity
  unless why.surfs.isEmpty do
    let i := smallest all fun j => holdsAll (surfs[j]!) why.surfs
    if i != 0 then
      logAt all[i]!.stx m!"leancad did not {did} the boundary of the whole term \
        at surfaces of this part: {Inexact.surfsWords why.surfs}" severity

-- The bounds `b` with what `#cad` knows of the numbers in the term: the marks of its angles, and
-- what the scan `s` still holds against it, the angles taken out that are exact. So the label of
-- bounds never stands alone beside a call of `LeanKernel.degrees` that rounds or can round, in the
-- term or in a definition that it uses, as `LeanKernel.tanDeg` does, or beside
-- `LeanKernel.acosDeg`.
private def knowing (s : Scan) (marks : Array (Option Exactness)) (b : Bounds) : Bounds :=
  b.knowing marks (!s.complete || s.hits.any (·.1.unmarked))

private def reportSelection (all : Array Piece) (depth : Nat) (s : Scan)
    (forms : CsimpForms) (budget : Nat) (p : Proposals) (sel : Measure.Selection)
    (surfs : Array (List Surf)) (bounds : Bounds) : TermElabM Unit := do
  let whole := all[0]!
  let t := whole.stx
  let e := whole.expr
  let env ← getEnv
  let angles ← finalScan env e s forms budget p sel.marks
  let bounds := knowing angles.scan (angles.marks.map (·.2)) bounds
  match sel.outcome with
  | .refused why => logErrorAt t m!"leancad refused this part: {why.why}"
  | .failed why => reportFailure whole why all surfs none bounds
  | .counted c why => reportFailure whole why all surfs (some c) bounds
  | .contradicted c => logErrorAt t (contradictionText c depth s.byHand s.surfaces)
  | .measured m word check =>
    let against := match bounds with
      | .found a _ => some (m.volume.against a)
      | _ => none
    let compilation := cad.compilation.get (← getOptions)
    if let .found a confirmed := bounds then
      match m.volume.beside word.exact bounds with
      | .shown => pure ()
      | .hidden =>
        logInfoAt t (boundsAloneText a confirmed "leancad's approximate values are not shown: its \
          volume does not lie within the bounds." compilation)
        return
      | .error =>
        logErrorAt t (disagreementText m.volume a
          (byHandAdvice s.byHand ++ surfacesAdvice s.surfaces))
        return
    let allows := angles.scan.complete && angles.scan.hits.isEmpty
    let l := (sel.label? allows).getD .approximate
    let mut text := reportText l m compilation bounds
    let links := linksTo env e
    unless links.isEmpty do text := text ++ "\n" ++ (← linksText links)
    logInfoAt t text
    -- close bounds that hold the value say more than the wider ones of the comparison
    let compared := against == some .inside && bounds.close
    -- a volume that is held against close bounds, or will be, needs no other comparison
    let warning := if compared || (bounds.close && check matches .notCompared) then none
      else boundsWarning? check depth
    if against == some .open_ then
      logWarningAt t "The volume of this solid is not shown to lie within its bounds."
    if let some w := warning then logWarningAt t w
    if let some w := sel.otherBounds.bind (boundsWarning? · depth) then
      if !compared && some w != warning then logWarningAt t w
    if let some failure := sel.failure then logWarningAt t failure.words
    if sel.differs then
      logWarningAt t "The ordinary CAD result differs from the independent measurement. \
        The values shown are from the independent measurement."
    if l == .approximate then
      -- An angle that leancad marks exact in this process, and that nothing confirmed, has a
      -- warning of its own. The one that `degrees` rounds some angles is not about it.
      let named ← if sel.failure.isNone then pure angles.scan
        else (·.scan) <$> finalScan env e s forms budget p p.marks
      for (i, ws) in ← warningsFor all word { angles with scan := named } surfs sel.otherWord do
        let values := if bounds matches .found _ true then "area and the boundary" else "values"
        logWarningAt all[i]!.stx m!"Not exact here, so the {values} of this solid are \
          approximate: {reasonsText ws}."

-- The candidate `c` was measured at the depth `first`. Where that is `noComparison` and there are
-- no bounds that reached their aim to hold its volume against, `compared` gives it with the
-- comparison at `depth`.
private def confirmAndReport (session : Measure.Session) (all : Array Piece) (s : Scan)
    (forms : CsimpForms) (budget first depth deadline limit : Nat) (patient : Bool)
    (c : Measure.Candidate) (compared : Nat → CoreM (Option Measure.Candidate))
    (job? : Option BoundsJob) : TermElabM Unit := do
  let p ← anglesOf session (← getEnv) all[0]!.expr s forms budget deadline
  if (← session.status) == .stale then return
  let known? := job?.map (·.bound)
  let (sel, surfaces) ← Measure.onThread (choose session all first deadline patient c p known?)
  Core.checkInterrupted
  let bounds ← match sel.outcome with
    | .measured .. | .failed .. | .counted .. => boundsNow session job? limit boundsPatience
    | .refused .. | .contradicted .. => pure .off
  let mut c := c
  let mut sel := sel
  let mut surfaces := surfaces
  if first == noComparison && sel.outcome matches .measured .. && !bounds.reached then
    -- (the comparison and its confirmation get five seconds at least)
    let deadline := max deadline ((← IO.monoMsNow) + 5000)
    if let some k ← compared deadline then
      c := k
      (sel, surfaces) ← Measure.onThread (choose session all depth deadline patient c p known?)
  if (← session.status) == .stale then return
  let prior ← Core.getMessageLog
  let mut surfs := surfaces
  if sel.failure.isSome then
    if let .measured _ w _ := c.outcome then
      if needsSurfs w then surfs ← surfsOfPieces all ⟨session, deadline⟩
  let committed ← IO.mkRef false
  let retry ← try
    reportSelection all depth s forms budget p sel surfs bounds
    let again ← publish session prior
      ((sel.failure.isNone && sel.outcome matches .measured ..) || bounds matches .found _ true)
    committed.set true
    pure again
  finally
    unless ← committed.get do Core.setMessageLog prior
  if retry then
    let weak := Measure.select c.outcome p.marks (.error .origin)
    reportSelection all depth s forms budget p weak surfaces bounds.weak
    discard <| publish session prior false
  Core.checkInterrupted

/-! ### Parts of several bodies -/

/-- The body `t` of the part `r`, or the refusal: the term that Lean's kernel is asked about for
the recipe of a body. -/
def bodyAt (r : Res Bodies) (t : String) : Res Solid := r.bind (·.body t)

-- The part `whole` as a term of the type `Res Bodies`.
private def asResult (whole : Piece) : Expr :=
  if whole.result then whole.expr else
    mkApp3 (.const ``Except.ok [0, 0]) (.const ``Refusal []) (.const ``Bodies []) whole.expr

-- The term of the body `name` of the part `whole`.
private def bodyPiece (whole : Piece) (name : String) : Piece :=
  { whole with
    expr := mkApp2 (.const ``bodyAt []) (asResult whole) (mkStrLit name), result := true }

-- Whether the term `e` with the scan `s` can reach a split.
private def splits (e : Expr) (s : Scan) : Bool :=
  let names := #[``Bodies.split, ``Solid.split, ``Bodies.splitEach, ``Solid.splitEach]
  let has (x : Expr) := (x.find? fun c => c.isConst && names.contains c.constName!).isSome
  !s.complete || has e || s.deps.any fun d => d.value?.any has

-- Whether the recipes `parts` are the bodies of the part `whole`, by Lean's kernel. They are looked
-- at together, since each of them can need all splits and copies before it. Where the kernel does
-- not accept them so, they are looked at one after the other until one is not accepted or the time
-- is over, but not for a part with a split (`cut`), of which one body tells no more than all.
private def bindBodies (session : Measure.Session) (whole : Piece) (first deadline : Nat)
    (parts : Array (String × Option ByteArray)) (cut : Bool) (asks : Except Measure.Failure Unit) :
    CoreM (Array (Except Measure.Failure Measure.BoundRequest)) := do
  if let .error why := asks then return parts.map fun _ => .error why
  let build := session.lease.build
  Measure.onThread <| Measure.Budget.within deadline fun fuel => do
    let all := parts.mapM fun (name, recipe?) => do
      let bytes ← recipe?.bind (Measure.proposedFor? build first true ·)
      return (name, (bodyPiece whole name).expr, bytes)
    if let some all := all then
      match ← (Measure.bindBodies fuel build first (asResult whole) all.toList).run with
      | .ok l => return l.toArray.map .ok
      | .error why =>
        if why == .timeout then return parts.map fun _ => .error why
        -- a check that ran out of its limit says nothing against the recipes
        if why == .budget then return parts.map fun _ => .error why
        if cut then return parts.map fun _ => .error .split
    let mut out := #[]
    let mut no? : Option Measure.Failure := none
    for (name, recipe?) in parts do
      if let some why := no? then
        out := out.push (.error why)
        continue
      let some bytes := recipe?.bind (Measure.proposedFor? build first true ·)
        | out := out.push (.error .data)
          continue
      let r ← (Measure.bindRequest fuel build first true (bodyPiece whole name).expr #[] bytes).run
      if let .error why := r then no? := some why
      out := out.push r
    return out

/-- What the command says of one body, beside its line in the message. -/
private structure BodyNotes where
  /-- Errors, each a sentence. -/
  errors : Array String := #[]
  /-- Warnings, each a sentence. -/
  warnings : Array String := #[]
  /-- Why its values are not exact, each a reason. -/
  reasons : Array String := #[]
  /-- What a reader has to know of its recipe (`LeanKernel.Solid.remarks`), each a sentence. -/
  remarks : Array String := #[]

private def BodyNotes.warn (n : BodyNotes) (w : String) : BodyNotes :=
  { n with warnings := n.warnings.push w }

-- The line and the notes of a body: the same decisions, in the same order, as `reportSelection`
-- and `reportFailure` make for a single solid. `angles` is the scan of the whole term.
private def bodyRow (whole : Piece) (depth : Nat) (s : Scan) (angles : Angles) (name : String)
    (sel : Measure.Selection) (bounds : Bounds) : TermElabM (BodyRow × BodyNotes) := do
  let bounds := knowing angles.scan (angles.marks.map (·.2)) bounds
  let failure (why : Refusal) (did : String) : BodyRow × BodyNotes :=
    let told := s!"leancad did not {did} its boundary: {why.why}"
    let fine := bounds matches .found .. | .running
    ({ name, bounds, why := if fine then "leancad gives no exact volume" else "no volume" },
      if fine then { warnings := #[told] } else { errors := #[told] })
  match sel.outcome with
  | .refused why =>
    return ({ name, why := "refused" }, { errors := #[s!"leancad refused it: {why.why}"] })
  | .failed why => return failure why "build or measure"
  | .counted _ why => return failure why "measure"
  | .contradicted c =>
    return ({ name, why := "no value: it contradicts the bounds of its recipe" },
      { errors := #[contradictionText c depth s.byHand s.surfaces] })
  | .measured m word check =>
    if let .found a _ := bounds then
      match m.volume.beside word.exact bounds with
      | .shown => pure ()
      | .hidden =>
        return ({ name, bounds, why := "leancad's approximate value does not lie within them" }, {})
      | .error =>
        return ({ name, why := "no value: two volumes disagree" },
          { errors := #[disagreementText m.volume a
            (byHandAdvice s.byHand ++ surfacesAdvice s.surfaces)] })
    let allows := angles.scan.complete && angles.scan.hits.isEmpty
    let l := (sel.label? allows).getD .approximate
    let against := match bounds with
      | .found a _ => some (m.volume.against a)
      | _ => none
    let mut notes : BodyNotes := {}
    let compared := against == some .inside && bounds.close
    unless compared || (bounds.close && check matches .notCompared) do
      if let some w := boundsWarning? check depth then
        notes := notes.warn w
    if against == some .open_ then
      notes := notes.warn "The volume is not shown to lie within its bounds."
    if let some why := sel.failure then
      notes := notes.warn why.words
    if sel.differs then
      notes := notes.warn "The ordinary CAD result differs from the independent measurement. The \
        values shown are from the independent measurement."
    if l == .approximate then
      let ws := (← warningsFor #[whole] word angles #[[]] sel.otherWord).flatMap (·.2)
      unless ws.isEmpty do notes := { notes with reasons := #[reasonsText ws] }
    return ({ name, value? := some (l, m.volume), bounds }, notes)

-- What the message says: the rows, which bodies overlap, and each note once with the bodies that it
-- is about.
private def sayBodies (whole : Piece) (rows : Array BodyRow) (meets : Meets)
    (notes : Array BodyNotes) : TermElabM Unit := do
  let t := whole.stx
  logInfoAt t (bodiesText rows meets (cad.compilation.get (← getOptions)))
  if let some w := meets.warning? then logWarningAt t w
  if let some w := meets.open? then logInfoAt t w
  let named := rows.zip notes
  let all (f : BodyNotes → Array String) : Array (String × Array String) :=
    gathered <| named.flatMap fun (r, n) => (f n).map (·, r.name)
  let of (names : Array String) : String := bodiesWords names rows.size
  for (w, names) in all (·.remarks) do logInfoAt t m!"In {of names}: {w}"
  for (w, names) in all (·.errors) do logErrorAt t m!"In {of names}: {w}"
  for (w, names) in all (·.warnings) do logWarningAt t m!"In {of names}: {w}"
  for (w, names) in all (·.reasons) do
    logWarningAt t m!"Not exact in {of names}, so the values there are approximate: \
      {w}."
  if rows.any (·.waiting) then
    logInfoAt t "leancad has not finished these bodies yet: they are still being measured, and \
      their numbers appear here by themselves when each has ended."

/-- The most time that the bounds of one body get at least, in milliseconds. -/
private def leastBounds : Nat := 2000

-- `#cad` for the part `whole` of several bodies, whose definition is `decl`. All bodies together
-- have the time of the command. `named` are the names in its clause of colors.
private def reportBodies (session : Measure.Session) (env : Environment) (whole : Piece)
    (decl : Name) (s : Scan) (forms : CsimpForms) (budget depth ms : Nat)
    (named : Array (Syntax × String)) : TermElabM Unit := do
  let t := whole.stx
  let prior ← Core.getMessageLog
  let bounded := cad.bounds.get (← getOptions)
  let first := if bounded then noComparison else depth
  let limit := min ms 600000
  let began ← IO.monoMsNow
  let deadline := began + max limit 5000
  let hosted := session.lease.late?.isSome
  let patient := !hosted || ms > cad.timeout.defValue
  -- a host that hears of late answers elaborates the command again, so it is not held back
  let waits (soon : Nat) : BaseIO Nat := do
    let now ← IO.monoMsNow
    return if patient then deadline - now else min soon (deadline - now)
  let opts ← getOptions
  let work : CoreM (Task (Except String (Res Bodies))) := pure <|
    Task.spawn (prio := .dedicated) fun _ => evalBodies env opts decl whole.result id
  let task ← Measure.partsTask session (memoKey env whole.expr s first) s.byHand.isEmpty work
  let patience ← if ms == 0 then pure 0 else waits valuePatience
  let some answer ← awaitFor task patience (some session)
    | if (← session.status) == .stale then return
      let comes ← Measure.leaveSome session [task.map (sync := true) fun _ => ()]
      let next := if comes then ": its bodies are still being worked out, and they appear here by \
          themselves when that has ended."
        else ", so no body is shown. Its computation cannot be stopped and goes on. To wait \
          longer: set_option cad.timeout <milliseconds> in #cad …"
      -- what comes by itself asks nothing of the reader
      logAt t m!"leancad has not finished this part yet{next}"
        (if comes then .information else .warning)
      discard <| publish session prior false
      return
  let part ← match answer with
    | .error err =>
      logErrorAt t m!"#cad could not evaluate this part: {err}"
      discard <| publish session prior false
      return
    | .ok (.error why) =>
      let place := match why.feature with
        | some f => s!"leancad refused the feature {f}"
        | none => "leancad refused this part"
      logErrorAt t m!"{place}: {why.why}"
      discard <| publish session prior false
      return
    | .ok (.ok part) => pure part
  let parts := part.bodies
  let names := parts.map (·.1)
  for (r, n) in named do
    unless names.contains n do
      logWarningAt r m!"there is no body {nameText n}; the bodies are {bodiesWords names 0}"
  if let some n := names.find? fun n => names.count n > 1 then
    logErrorAt t m!"{names.count n} bodies have the name {nameText n}, so no body is told by its \
      name. No value is shown."
    discard <| publish session prior false
    return
  if parts.isEmpty then
    logErrorAt t "this part has no body"
    discard <| publish session prior false
    return
  -- the reports of the bodies, then the bounds, both beside each other
  -- (a body in floating point has its line of the message from the task that keeps the bodies)
  let missing := Refusal.mk .unsupported "its recipe is too large for #cad" [] none none
  let measured ← parts.mapM fun (_, recipe?, _) => match recipe? with
    | some recipe => Measure.bodyTask session first recipe
    | none => pure (.pure (.ok (.failed missing)))
  let live := (← session.status) == .live && session.lease.tool.isSome
  let cut := splits whole.expr s
  let bound ← bindBodies session whole first (← checkBy deadline patient)
      (parts.map fun (name, recipe?, _) => (name, recipe?)) cut <|
    if live then .ok () else .error .origin
  let each := max leastBounds (2 * limit / parts.size)
  let build := if live then session.lease.build else ⟨Array.replicate 32 0⟩
  let mut within : Array (Option (Task Measure.BoundsAnswer)) := #[]
  for ((_, recipe?, _), b) in parts.zip bound do
    let some bytes := recipe?.bind (Measure.proposedFor? build first true ·)
      | within := within.push none
        continue
    let some request := Measure.request? bytes | within := within.push none; continue
    if !bounded || !Measure.canBound request.value then
      within := within.push none
      continue
    let b? := b.toOption
    let key := if b?.isSome then bytes else "weak".toUTF8 ++ bytes
    within := within.push <| some <| ← Measure.boundsTask session key each <|
      Measure.calculateBounds session (b?.map (·.question)) (Measure.boundsUntil request.value) each
  let stop := (← IO.monoMsNow) + (← waits valuePatience)
  let left : BaseIO Nat := return stop - (← IO.monoMsNow)
  let p ← anglesOf session env whole.expr s forms budget deadline
  let mut rows : Array BodyRow := #[]
  let mut notes : Array BodyNotes := #[]
  let mut pending : List (Task Unit) := []
  let mut verified := false
  for i in [0:parts.size] do
    let (name, recipe?, line?) := parts[i]!
    if let some line := line? then
      let row : BodyRow ← match ← awaitFor line (← left) (some session) with
        | some line => pure { name, why := line }
        | none =>
          pending := line.map (sync := true) (fun _ => ()) :: pending
          pure { name, waiting := hosted
                 why := if hosted then "approximate, being measured"
                   else "approximate, not measured in time" }
      if (← session.status) == .stale then return
      rows := rows.push { row with inFloats := true }
      notes := notes.push {}
      continue
    let asked := bound[i]?.getD (.error .data)
    let outcome? ← awaitFor measured[i]! (← left) (some session)
    let bounds ← match within[i]! with
      | none => pure (if bounded then .none "its recipe has none" else .off)
      | some b => match ← awaitFor b (← left) (some session) with
        | some (.ok a) => pure (.found a asked.isOk)
        | some (.error why) => pure (.none why)
        | none =>
          pending := b.map (sync := true) (fun _ => ()) :: pending
          pure (if hosted then .running else .none (Measure.Failure.noBounds .timeout))
    if (← session.status) == .stale then return
    match outcome? with
    | none =>
      pending := measured[i]!.map (sync := true) (fun _ => ()) :: pending
      rows := rows.push { name, bounds := knowing s #[] bounds, waiting := hosted
                          why := if hosted then "being measured" else "not measured in time" }
      notes := notes.push {}
    | some (.error why) =>
      rows := rows.push { name, bounds := knowing s #[] bounds, why := "no volume" }
      notes := notes.push { warnings := #[why] }
    | some (.ok outcome) =>
      let mut c : Measure.Candidate := ⟨outcome, recipe?⟩
      -- where there are no bounds to hold the volume against, leancad's own at `depth` do it
      if bounded && bounds matches .none _ && outcome matches .measured .. then
        if let some solid := recipe?.bind (Measure.solidOf? true) then
          let work := Task.spawn (prio := .dedicated) fun _ => c.compared solid depth
          if let some k ← awaitFor work (deadline - (← IO.monoMsNow)) (some session) then c := k
      let (sel, _) ← Measure.onThread <|
        choose session #[bodyPiece whole name] first deadline patient c p (some asked)
      let angles ← finalScan env whole.expr s forms budget p sel.marks
      if (sel.failure.isNone && outcome matches .measured ..) || bounds matches .found _ true then
        verified := true
      let (row, note) ← bodyRow whole depth s angles name sel bounds
      rows := rows.push row
      notes := notes.push note
  notes := Array.zipWith (as := notes) (bs := parts) fun n (_, recipe?, _) =>
    match recipe?.bind (Measure.solidOf? true) with
    | some solid => { n with remarks := solid.remarks.toArray }
    | none => n
  let meets? ← awaitFor part.overlaps (← left) (some session)
  if meets?.isNone then pending := part.overlaps.map (sync := true) (fun _ => ()) :: pending
  Core.checkInterrupted
  if (← session.status) == .stale then return
  let links := linksTo env whole.expr
  let sayLinks : TermElabM Unit := do
    unless links.isEmpty do logInfoAt t (← linksText links)
  let comes ← Measure.leaveSome session pending (soon := rows.all (·.waiting))
  let rows' := if comes then rows else rows.map ({ · with waiting := false })
  -- where the scan calls the recipes approximate, bodies only seem to overlap
  let said (l : List Overlap) :=
    if s.complete && s.hits.isEmpty then l else l.map ({ · with mark := .approximate })
  let meets := (meets?.map fun (l, mark) => Meets.of (said l) mark).getD
    (if comes then .running else .late)
  sayBodies whole rows' meets notes
  sayLinks
  if ← publish session prior verified then
    -- the host does not confirm this command any more: every number has its weaker label
    let weak := rows'.map fun r => { r with
      value? := r.value?.map fun (_, v) => (.approximate, v), bounds := r.bounds.weak }
    let why : BodyNotes := { warnings := #[Measure.Failure.origin.words] }
    sayBodies whole weak meets (notes.map fun n =>
      { n with warnings := n.warnings ++ why.warnings })
    sayLinks
    discard <| publish session prior false

private initialize retired : IO.Ref Bool ← IO.mkRef false

private def checkedHost (host : Measure.Host) : Measure.Host := fun env ctx => do
  let lease ← host env ctx
  return { lease with
    guardAccess := fun publishing f =>
      lease.guardAccess publishing fun level => do
        if level == .live && (← retired.get) then f .ordinary else f level }

/-- What decides whether a term may be evaluated. A term that rests on `sorry` or another axiom is
not: its compiled code relies on proofs that need not hold. A term whose scan stopped at its budget
is not, since the scan did not see every proof. Nor is one that relies on a declaration that Lean's
kernel does not accept when it checks it again, and none is while the environment holds a
declaration under a name of the compiler's own code. This holds in every process. -/
structure Vetted where
  /-- The lemmas that the scan read. -/
  forms : CsimpForms
  /-- The scan of the term. -/
  scan : Scan
  /-- The constants that rest on another axiom (`unprovedProofs`). -/
  unproved : Array (Name × Array Name × Array Name)
  /-- The other axioms of the whole term, looked for when `unproved` is empty. -/
  rest : Array Name
  /-- The reasons that belong to the whole term. -/
  whole : Array String
  /-- True when a reason is about a proof. -/
  proofs : Bool
  /-- True when the term is not evaluated. -/
  refused : Bool

/-- Looks through the closed term `e`, whose definition `decl` the environment holds, with the
budget `budget` for the scan and `cad.kernelBudget` for the kernel's check. -/
def vet (decl : Name) (e : Expr) (budget : Nat) : MetaM Vetted := do
  let env ← getEnv
  let forms ← csimpForms
  let scan ← scanTerm env e budget forms
  let unproved ← unprovedProofs scan
  let rest ← if unproved.isEmpty && scan.complete then
      pure (nonstandard (← collectAxioms decl))
    else pure #[]
  let unchecked ← if scan.complete then
      recheck (recheckRoots decl scan) (cad.kernelBudget.get (← getOptions))
    else pure #[]
  let named ← compilerNamedDecls
  let whole := unchecked.map (uncheckedText decl) ++
    (if named.isEmpty then #[] else #[compilerNamedText named])
  let proofs := !unproved.isEmpty || !rest.isEmpty || !scan.complete || !unchecked.isEmpty
  return { forms, scan, unproved, rest, whole, proofs, refused := proofs || !named.isEmpty }

/-- The words of `#cad`'s error for the term of the definition `decl`, `none` when it may be
evaluated (`Record.refused?`). `budget` is that of the scan. -/
def Vetted.refused? (v : Vetted) (decl : Name) (budget : Nat) : Option String :=
  if v.refused then
    some (refusedText (proofReasons decl v.unproved v.rest v.scan.complete budget v.scan.replaced
      v.whole) v.proofs)
  else none

-- `#cad` for the term of `stx`, or for the solid `solid?` that a library shows in its place.
-- `before` is the environment before the command, the object that the state of the command has.
private partial def runCad (host : Measure.Host) (stx : Syntax) (before : Environment)
    (solid? : Option Expr := none) :
    TermElabM Unit := do
  let t := stx[1]
  let colored ← if solid?.isSome then pure #[] else colorsOf stx[2]
  let colors := colored.map (·.2)
  let ms := cad.timeout.get (← getOptions)
  let budget := cad.scanBudget.get (← getOptions)
  let depth := cad.boundsDepth.get (← getOptions)
  let n0 := (← getInfoState).trees.size
  let e ← if let some e := solid? then pure e else withEnableInfoTree true do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  if e.hasSyntheticSorry then return
  let ty ← inferType e
  -- a term of another type is shown by solids when a library says how (`CadView.Cad.Shown`)
  if !(← isSolidType ty) && (← loftKind? ty).isNone && !e.hasMVar && !e.hasFVar then
    let thm := freshName (← getEnv) ((← getEnv).mainModule ++ `_cadSet)
    if let some solids ← shownBy? t e thm (say := cad.evaluate.get (← getOptions)) budget then
      for (s, words?) in solids do
        if let some words := words? then
          if cad.evaluate.get (← getOptions) then logInfoAt t words
        runCad host stx before s
      return
  let loft? ← loftKind? ty
  let bodies? ← bodiesKind? ty
  let some result ← (match loft? <|> bodies? with | some r => pure (some r) | none => solidKind? ty)
    | throwErrorAt t "#cad needs a solid (LeanKernel.Solid or LeanKernel.Res LeanKernel.Solid), a \
        part of several bodies (LeanKernel.Bodies or LeanKernel.Res LeanKernel.Bodies) or \
        a loft (LeanKernel.Res LeanKernel.Loft, LeanKernel.Loft.Built or \
        LeanKernel.Res LeanKernel.Loft.Built), not a term of type{indentExpr ty}"
  if e.hasMVar || e.hasFVar then
    throwErrorAt t "#cad needs a closed term: this one depends on variables or holes"
  let some range := t.getRange? | throwErrorAt t "#cad needs a term with a place in the source"
  -- the definition that holds the term
  let decl := freshName (← getEnv) ((← getEnv).mainModule ++ `_cad)
  let built ← isBuilt ty
  let holds := if loft?.isSome then loftTypeOf result built
    else if bodies?.isSome then bodiesType result else solidType result
  addSolidDecl decl holds e
  let v ← vet decl e budget
  let s := v.scan
  let env ← getEnv
  let record : Record :=
    { decl := decl, start := range.start.byteIdx, stop := range.stop.byteIdx, result := result,
      loft := loft?.isSome, built, bodies := bodies?.isSome, colors,
      refused? := v.refused? decl budget }
  modifyEnv (recordExt.addEntry · record)
  unless cad.evaluate.get (← getOptions) do return
  let entries := commandElabAttribute.getEntries (← getEnv) `CadView.Cad.cad
  let unique := entries.length == 1 && entries.all (·.isBuiltin)
  unless unique do retired.set true
  let session ← Measure.beginSession (checkedHost host)
  if (← session.status) == .stale then return
  let prior ← Core.getMessageLog
  if depth > maxBoundsDepth then
    logErrorAt t m!"#cad compares the volume of a solid with bounds at a depth of at most \
      {maxBoundsDepth}, and cad.boundsDepth is {depth}: the cost of the bounds multiplies with \
      each step of the depth, and leancad's computation cannot be stopped. No value of this solid \
      is shown. To compare at a depth that #cad accepts: \
      set_option cad.boundsDepth <depth> in #cad …"
    discard <| publish session prior false
    return
  let trees := ((← getInfoState).trees.toArray.extract n0 (← getInfoState).trees.size)
  let whole : Piece := { stx := t, range, expr := e, result }
  if v.refused then
    let all ← piecesOf whole trees
    for (i, ws) in proofRefusals decl all v.unproved v.rest s.complete budget s.replaced v.whole do
      logErrorAt all[i]!.stx (refusedText ws v.proofs)
    discard <| publish session prior false
    return
  if loft?.isSome then
    let limit := min ms 600000
    let bounds ← if !cad.bounds.get (← getOptions) then pure .off else do
      let job ← startLoft session whole decl built (memoKey env e s depth)
        ((← IO.monoMsNow) + limit) limit
      let patience := if ms == 0 then 0 else valuePatience
      boundsNow session (some job) limit patience
    Core.checkInterrupted
    if (← session.status) == .stale then return
    let rounds := !s.complete || ownFloats env e budget ||
      s.hits.any fun (w, _) => w.unmarked && w.why != floatWhy
    let bounds := bounds.knowing #[] rounds
    reportLoft whole built trees bounds
    if ← publish session prior (bounds matches .found _ true) then
      reportLoft whole built trees bounds.weak
      discard <| publish session prior false
    return
  if bodies?.isSome then
    reportBodies session env whole decl s v.forms budget depth ms
      (colored.map fun (r, n, _) => (r, n))
    return
  if let some (r, _) := colored[0]? then
    logErrorAt r "only the bodies of a part of several bodies have colors"
  let bounded := cad.bounds.get (← getOptions)
  -- bounds of the recipe take the place of the comparison, which is made only where there are none
  let first := if bounded then noComparison else depth
  let started ← IO.mkRef false
  let start (depth : Nat) : CoreM Measure.Computation := do
    started.set true
    spawnComputation env (← getOptions) decl result depth
  let key := memoKey env e s first
  let ⟨recipe, task⟩ ← Measure.candidateTask session key (start first) (wait := ms)
  let began ← IO.monoMsNow
  let limit := min ms 600000
  -- (the check of a value that is there gets five seconds at least)
  let deadline := began + max limit 5000
  let hosted := session.lease.late?.isSome
  -- (a limit above the usual one asks to wait)
  let patient := !hosted || ms > cad.timeout.defValue
  let longest := if patient then ms else min ms longestWait
  let mut answer ← if ms == 0 && (← started.get) then pure none
    else awaitFor task (if bounded then min longest boundsPatience else longest) (some session)
  let mut job? : Option BoundsJob := none
  if answer.isNone && bounded then
    -- the bounds need the recipe alone, which is there long before a slow boundary is
    let left := return deadline - (← IO.monoMsNow)
    let waits := return longest - ((← IO.monoMsNow) - began)
    waitUntil session (← waits) do return (← IO.hasFinished task) || (← IO.hasFinished recipe)
    if (← IO.hasFinished recipe) && (← left) > 0 then
      if let some bytes := recipe.get then
        job? ← startBounds session before whole first deadline limit patient bytes
    let job := job?
    waitUntil session (← waits) do
      if ← IO.hasFinished task then return true
      unless !patient && (← IO.monoMsNow) - began ≥ valuePatience do return false
      match job with
      | some job => IO.hasFinished job.task
      | none => return false
    if ← IO.hasFinished task then answer := some task.get
  if (← session.status) == .stale then return
  -- the host elaborates the command again after the end of the computation (`comes`)
  let comes ← if answer.isNone then Measure.leave session key task else pure false
  -- (a computation that ended at this moment has its answer at once)
  if answer.isNone && !comes && hosted then answer ← awaitFor task 1000 (some session)
  if (← session.status) == .stale then return
  -- Show what `render` writes of the bounds, without their word when the host does not confirm it.
  let present (bounds : Bounds) (render : Bounds → TermElabM Unit) : TermElabM Unit := do
    render bounds
    if ← publish session prior (bounds matches .found _ true) then
      render bounds.weak
      discard <| publish session prior false
  let sayWalls (all : Array Piece) : TermElabM Unit := do
    if (← session.status) == .stale then return
    let prior ← Core.getMessageLog
    warnOfWalls session all
    discard <| publish session prior false
  -- What a reader has to know of the recipe itself, such as a sketch with freedom left.
  let sayRemarks (c : Measure.Candidate) : TermElabM Unit := do
    let some solid := c.recipe.bind (Measure.solidOf? whole.result) | return
    if solid.remarks.isEmpty || (← session.status) == .stale then return
    let prior ← Core.getMessageLog
    logInfoAt t (remarksText solid.remarks)
    discard <| publish session prior false
  match answer with
  | none =>
    let waited := (← IO.monoMsNow) - began
    -- (no angle has its mark yet)
    present (knowing s #[] (← boundsNow session job? limit 0)) fun bounds => do
      if let .found a confirmed := bounds then
        logInfoAt t (boundsAloneText a confirmed "The exact volume, the area and the boundary are \
          not measured yet." (cad.compilation.get (← getOptions)))
      let next := if comes then "it is still being measured, and its number appears here by itself \
          when the computation has ended. leancad cannot be stopped."
        else "so no value is shown. leancad cannot be stopped: its computation goes on, and this \
          command shows the result when it is elaborated again after the computation has ended."
      let after := if waited < longest then "yet" else s!"after {longest} ms"
      logAt t m!"leancad has not finished this solid {after}\
        {if comes then ":" else ","} {next}{if comes then "" else
          " To wait longer: set_option cad.timeout <milliseconds> in #cad …"}"
        (if comes then .information else .warning)
    return
  | some (.error err) => logErrorAt t m!"#cad could not evaluate this solid: {err}"
  | some (.ok c) =>
    let win := Window.mk session deadline
    if bounded && job?.isNone then
      if let some bytes := c.recipe then
        job? ← startBounds session before whole first deadline limit patient bytes
    match c.outcome with
    | .refused why =>
      let all ← piecesOf whole trees
      let (p, w) ← locate all whole why win
      logErrorAt p.stx (← refusalText p w win)
    | .failed why | .counted _ why =>
      let counts? := if let .counted k _ := c.outcome then some k else none
      let all ← piecesOf whole trees
      let surfaces ← if why.surfs.isEmpty then pure #[] else surfsOfPieces all win
      -- (no angle has a confirmed mark here)
      present (knowing s #[] (← boundsNow session job? limit boundsPatience))
        (reportFailure whole why all surfaces counts?)
      sayWalls all
      sayRemarks c
      return
    | .contradicted why => logErrorAt t (contradictionText why depth s.byHand s.surfaces)
    | .measured .. =>
      let compared := fun deadline =>
        comparedAt session { key with depth } result c deadline (start depth)
      let all ← piecesOf whole trees
      confirmAndReport session all s v.forms budget first depth deadline limit patient c compared
        job?
      sayWalls all
      sayRemarks c
      return
  discard <| publish session prior false

private def elabCadWith (host : Measure.Host) : CommandElab := fun stx => do
  -- (`liftTermElabM` makes another object of it in each run)
  let before ← getEnv
  liftTermElabM (runCad host stx before)

/-- The ordinary elaborator has no host permission. -/
def elabCad : CommandElab := elabCadWith fun _ _ => pure Measure.ordinary

/-- Register the trusted host closure once during protected initialization, before project
options and imports. Startup must authenticate both the host and this compiled closure.
An already installed command or a call after initialization is an error. -/
def installCadHost (host : Measure.Host) : IO Unit := do
  unless (← Lean.initializing) && !(← retired.get) do
    retired.set true
    throw (IO.userError "CAD startup has finished")
  let entries := (← commandElabAttribute.tableRef.get).findD `CadView.Cad.cad []
  unless entries.isEmpty do
    retired.set true
    throw (IO.userError "Duplicate CAD startup")
  commandElabAttribute.addBuiltin `CadView.Cad.cad `CadView.Cad.elabCad (elabCadWith host)

/-- Install a callback from the verified startup environment before the first user import.
The bridge lets a host use the same guard in a runtime that interprets this module. -/
def installCadBridge : Installer := fun bridge =>
  installCadHost fun env ctx => do
    let (generation, build, paths, guardAccess, late?) ← bridge Measure.programIdentity env ctx
    let tool := paths.map fun stage => do
      let (file, dir, cleanup) ← stage
      return (Measure.Tool.mk file dir, cleanup)
    return ⟨generation, build, tool, fun publishing f =>
      guardAccess publishing fun current verified =>
        f (if !current then .stale else if verified then .live else .ordinary), late?⟩

initialize offer installCadBridge

end CadView.Cad
