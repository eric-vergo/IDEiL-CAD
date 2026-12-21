/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lean
import LeanKernel
import CadView.Scene.Basic
import CadView.Cad.Exactness
import CadView.Cad.Weaker
import CadView.Cad.Recheck
import CadView.Cad.Report
import CadView.Cad.Record
import CadView.Cad.Link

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
* a reported volume that contradicts the bounds that leancad computes for the recipe at the depth
  `cad.boundsDepth` (outside them, or a negative volume or area) as an error at the term, with the
  numbers and none of the values (`CadView.Cad.compareWithBounds`,
  `CadView.Cad.contradictionText`); a volume not compared with bounds (the comparison did not
  decide, or leancad has no box of the whole recipe that holds a point) as a warning beside the
  values (`CadView.Cad.boundsWarning?`); a depth above `CadView.Cad.maxBoundsDepth` as an error at
  the term, before anything is computed;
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

The label is "exact, not proved" only when leancad's word on the boundary is exact
(`CadView.Cad.kernelWord`) and the scan of the term (`CadView.Cad.scan`) saw everything the term
reaches and found no function of `CadView.Cad.weakerList` and no box given by hand; a call of
`LeanKernel.degrees` written in the term with an angle that leancad marks exact is not counted
(`CadView.Cad.anglesOf`). The comparison with the bounds never makes a label stronger: it can only
hide the values. No label is inferred from the absence of an error, and `#cad` never calls a value
or a bound proved.

## Cost

leancad runs in a task of its own while `#cad` waits for at most `cad.timeout` milliseconds
(default 15000). leancad's code cannot be stopped: a solid that takes longer is shown as still
being computed, with no value, and its computation goes on. The comparison with the bounds runs in
the same task, after leancad's report. Its result is kept in a memo, keyed by the term, by the
depth of the bounds, by the constants it reaches outside leancad and Lean's own library, with their
types, values and what gives their compiled code (`implemented_by`, `extern`, an initialization),
and by the lemmas declared outside them that can put other code in the place of a constant in
compiled code (`CadView.Cad.memoKey`), so that the next elaboration of the same command shows
it, and an unchanged command costs nothing when it is elaborated again: its messages only read the
texts of the values computed in the task (`CadView.Cad.Enclosed`). The memo keeps the newest 64
results. leancad's marks for the
angles of `LeanKernel.degrees` are computed only for a solid that leancad measured, in tasks of
their own that are kept in a second memo of the same kind, keyed by the angle, and waited for
together for at most `cad.timeout` milliseconds. Both memos belong to one import of the file's
modules (`CadView.Cad.ImportRef`): a process that imports again, after a module was rebuilt or
for another file, starts with empty memos, so that no result computed with other code is shown.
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
* `CadView.Cad.labelOf`: the label of a report.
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

/-- How deep `#cad` computes the bounds on the volume that it compares the reported volume with. -/
register_option cad.boundsDepth : Nat := {
  defValue := 8
  descr := "how deep #cad computes the bounds on the volume of a solid's recipe that it compares \
    leancad's reported volume with (LeanKernel.Solid.volumeBetween): its boxes are halved until \
    each leaves at most 2^-depth of the whole undecided; a greater depth gives closer bounds, at a \
    cost that multiplies with each step (CadView.Cad.maxBoundsDepth is the largest depth accepted)"
}

/-- How long `#cad` waits for leancad, in milliseconds. -/
register_option cad.timeout : Nat := {
  defValue := 15000
  descr := "how long #cad waits for leancad, in milliseconds, before it shows the solid as still \
    being computed (leancad's computation cannot be stopped, and goes on)"
}

namespace CadView.Cad

open Lean Elab Command Term Meta LeanKernel

/-! ### Evaluation -/

/-- `f` of the value of the definition `decl` of `env`, a solid (`result` false) or the result of
an operation (`result` true). -/
unsafe def evalWithUnsafe {α : Type} (env : Environment) (opts : Options) (decl : Name)
    (result : Bool) (f : Res Solid → α) : Except String α := do
  if result then return f (← env.evalConst (Res Solid) opts decl)
  else return f (.ok (← env.evalConst Solid opts decl))

/-- `f` of the value of the definition `decl` of `env`, a solid (`result` false) or the result of
an operation (`result` true), or the error of the evaluation. -/
@[implemented_by evalWithUnsafe]
opaque evalWith {α : Type} (env : Environment) (opts : Options) (decl : Name) (result : Bool)
    (f : Res Solid → α) : Except String α

/-- `f` of the value of `decl` (`evalWith`), computed in a task of its own. -/
def spawnWith {α : Type} (env : Environment) (opts : Options) (decl : Name) (result : Bool)
    (f : Res Solid → α) : Task (Except String α) :=
  Task.spawn (prio := .dedicated) fun _ => evalWith env opts decl result f

/-- The value of the task `t` when it ends within `ms` milliseconds, else `none`. The wait stops
early, with an exception, when the elaboration is cancelled; the task goes on either way. -/
def awaitFor {α : Type} (t : Task α) (ms : Nat) : CoreM (Option α) := do
  let start ← IO.monoMsNow
  repeat
    if ← IO.hasFinished t then return some t.get
    if (← IO.monoMsNow) - start ≥ ms then return none
    Core.checkInterrupted
    IO.sleep 5
  return none

/-- The name `base_i` with the least index `i` such that `env` holds neither it nor its twin
`Compiler.mkUnsafeRecName (base_i)`: the compiler runs the value of a twin in the place of a
definition that has one, so a twin that a file declared in advance would replace the code of the
definition that `#cad` adds. -/
def freshName (env : Environment) (base : Name) : Name := Id.run do
  let taken (n : Name) := env.contains n || env.contains (Compiler.mkUnsafeRecName n)
  let mut i := 1
  while taken (base.appendIndexAfter i) do i := i + 1
  return base.appendIndexAfter i

/-- Add the definition `n : ty := e` and compile it. -/
def addSolidDecl (n : Name) (ty e : Expr) : CoreM Unit :=
  addAndCompile <| .defnDecl {
    name := n, levelParams := [], type := ty, value := e, hints := .opaque, safety := .safe }

/-- `f` of the value of the closed term `e : ty`, computed in a task, and waited for for at most
`ms` milliseconds (`none` when it takes longer). The definition that the evaluation needs is
removed again. -/
def evalPart {α : Type} (e ty : Expr) (result : Bool) (ms : Nat) (f : Res Solid → α) :
    TermElabM (Option (Except String α)) := do
  let t ← withoutModifyingEnv do
    let n := freshName (← getEnv) `_cadPart
    addSolidDecl n ty e
    return spawnWith (← getEnv) (← getOptions) n result f
  awaitFor t ms

/-! ### The memo -/

/-- The compiled code (Lean's IR) of each of the constants `roots` that the module being elaborated
declares, and of each declaration of that module that this code calls, transitively, sorted by
name, each as its text. The code of a definition is fixed when it is compiled, and can differ for
the same declarations: a definition compiled while an `implemented_by` that it uses named other
code keeps that code after the attribute is set back. -/
def moduleCode (env : Environment) (roots : Array Name) : Array (Name × String) := Id.run do
  let here := IR.declMapExt.getState env
  let mut seen : Std.HashSet Name := {}
  let mut work := roots.filter fun c => (env.getModuleIdxFor? c).isNone
  let mut out := #[]
  while !work.isEmpty do
    let c := work.back!
    work := work.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some d := here.find? c then
      out := out.push (c, toString d)
      for f in IR.collectUsedDecls env [d] do
        if !seen.contains f && here.contains f then work := work.push f
  return out.qsort fun a b => a.1.toString < b.1.toString

/-- What the result of a `#cad` command depends on: its term, the constants outside leancad and
Lean's own library that the term reaches, with their types and values, the compiled code of those
that the module being elaborated declares, the declarations exported under a symbol of their code,
the lemmas that can put other code in the place of a constant in the code that computes it, and the
depth of the bounds that the reported volume is compared with. -/
structure MemoKey where
  /-- The elaborated term. -/
  term : Expr
  /-- The depth of the bounds on the volume that the result was compared with (`cad.boundsDepth`);
  `0` for leancad's mark of an angle, which is compared with none. -/
  depth : Nat
  /-- The constants that the term reaches, with their types and values (`Scan.deps`). -/
  deps : Array Dep
  /-- The `@[csimp]` lemmas in force that are declared outside leancad and Lean's own library, and
  the lemmas of the scan's replacements (`Scan.replaced`), each with its type, sorted by name. -/
  rewrites : Array Dep := #[]
  /-- The compiled code of the constants that the term reaches and that the module being elaborated
  declares, with the code of that module that it calls (`moduleCode`). -/
  code : Array (Name × String) := #[]
  /-- The constants that the term reaches, each with a declaration exported under a symbol of its
  code (`Scan.exportedUnder`). -/
  exportedUnder : Array (Name × Name) := #[]
  deriving BEq

/-- The key of the memo for the term `e` whose scan is `s` in `env`, compared with the bounds at the
depth `depth`: a result computed while a lemma was in force, or while a definition the term reaches
had been compiled with one or with other code, is never served for a key without it, and a result
compared at one depth is never served for another. -/
def memoKey (env : Environment) (e : Expr) (s : Scan) (depth : Nat) : MemoKey :=
  let thms := sortedNames ((foreignCsimp env).map (·.2.2) ++ s.replaced.map (·.thm))
  let rewrites := thms.map fun n =>
    { name := n, type := ((env.find? n).map (·.type)).getD (.sort 0), value? := none }
  { term := e, depth, deps := s.deps, rewrites, code := moduleCode env (s.deps.map (·.name)),
    exportedUnder := s.exportedUnder }

/-- The results of leancad that one import keeps (`CadView.Cad.registerImportRef`), newest last,
each a task that may still run. Another import, also of the same modules in the same process,
starts with none. -/
initialize memo : EnvExtension (ImportRef (Array (MemoKey × Task (Except String Outcome)))) ←
  registerImportRef #[]

/-- The most results that `memo` keeps, and the most marks that `angleMemo` keeps. -/
def memoCap : Nat := 64

/-- The task for `key` in the memo `ref` of the current import: the one that `ref` holds, or
`start`'s, which `ref` then keeps (dropping its oldest task when it holds `memoCap`); `start`'s
alone when there is no memo. -/
def memoIn {α : Type} (ref : ImportRef (Array (MemoKey × Task α))) (key : MemoKey)
    (start : CoreM (Task α)) : CoreM (Task α) := do
  let some ref := ref | start
  if let some (_, t) := (← ref.get).find? (·.1 == key) then return t
  let t ← start
  ref.modify fun a => (if a.size ≥ memoCap then a.extract 1 a.size else a).push (key, t)
  return t

/-- The task of the result for `key`: the one in `memo` for the current import, or `start`'s
(`memoIn`). -/
def memoTask (key : MemoKey) (start : CoreM (Task (Except String Outcome))) :
    CoreM (Task (Except String Outcome)) := do
  memoIn (memo.getState (← getEnv)) key start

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

/-- The type of a solid, or of the result of an operation when `result` is true. -/
def solidType (result : Bool) : Expr :=
  if result then mkApp2 (.const ``Except [0, 0]) (.const ``Refusal []) (.const ``Solid [])
  else .const ``Solid []

/-- Why leancad refuses the value of `e` (of the type `solidType result`), if it does; `none`
also when the evaluation fails or takes more than `ms` milliseconds. -/
def refusalOf (e : Expr) (result : Bool) (ms : Nat) : TermElabM (Option Refusal) := do
  let r ← evalPart e (solidType result) result ms fun
    | .ok s => s.no
    | .error why => some why
  match r with
  | some (.ok why?) => return why?
  | _ => return none

/-- The smallest part of the refused part `p` whose own value leancad refuses, with the reason:
the first refused part directly inside `p`, searched again, or `p` itself with `why` when no part
directly inside it is refused. -/
partial def locate (all : Array Piece) (p : Piece) (why : Refusal) (ms : Nat) :
    TermElabM (Piece × Refusal) := do
  for k in kidsOf all p do
    if let some w ← refusalOf k.expr k.result ms then
      return ← locate all k w ms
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
partial def locateExpr (e : Expr) (why : Refusal) (ms : Nat) : TermElabM (Expr × Refusal) := do
  for (k, result) in ← exprKids e do
    if let some w ← refusalOf k result ms then
      return ← locateExpr k w ms
  return (e, why)

/-- The refusal of the part `p` in words, with leancad's own sentence. When `p` is a use of a
definition outside leancad, its body is searched one level down (`locateExpr`), and the message
names the refused part of it. -/
def refusalText (p : Piece) (why : Refusal) (ms : Nat) : TermElabM String := do
  let plain := s!"leancad refused this part: {why.why}"
  let some c := p.expr.getAppFn.constName? | return plain
  if (moduleOf? (← getEnv) c).any fun m => isKernel m || isLeanLibrary m then return plain
  let some body ← (try unfoldDefinition? p.expr catch _ => pure none) | return plain
  let body := body.headBeta
  let (part, w) ← locateExpr body why ms
  if part == body then return plain
  let line := match ← findDeclarationRanges? c with
    | some r => s!" (line {r.range.pos.line})"
    | none => ""
  return s!"leancad refused a part of {c}{line}, {← ppExpr part}: {w.why}"

/-! ### The angles of `LeanKernel.degrees` -/

/-- The value of the definition `decl` of `env`, of type `LeanKernel.Exactness`. -/
unsafe def evalMarkUnsafe (env : Environment) (opts : Options) (decl : Name) :
    Except String Exactness :=
  env.evalConst Exactness opts decl

/-- The value of the definition `decl` of `env`, of type `LeanKernel.Exactness`, or the error of
the evaluation. -/
@[implemented_by evalMarkUnsafe]
opaque evalMark (env : Environment) (opts : Options) (decl : Name) : Except String Exactness

/-- leancad's marks for angles that one import keeps (`CadView.Cad.registerImportRef`), newest
last: for each angle (with the lemmas in force, `memoKey`), the task that computes
`LeanKernel.degreesExactness` of it, which may still run. -/
initialize angleMemo : EnvExtension (ImportRef (Array (MemoKey × Task (Except String Exactness)))) ←
  registerImportRef #[]

/-- A task that computes leancad's mark for the angle `a`, a closed term of type `Rat`:
`LeanKernel.degreesExactness a`. The definition that the evaluation needs is removed again; when
it cannot be added, the task holds the error. -/
def spawnMark (a : Expr) : CoreM (Task (Except String Exactness)) := do
  try
    withoutModifyingEnv do
      let n := freshName (← getEnv) `_cadAngle
      addSolidDecl n (.const ``Exactness []) (mkApp (.const ``degreesExactness []) a)
      let env ← getEnv
      let opts ← getOptions
      return Task.spawn (prio := .dedicated) fun _ => evalMark env opts n
  catch e => return .pure (.error (← e.toMessageData.toString))

/-- The task of leancad's mark for the angle `a`, whose scan is `s` (`spawnMark`): the one in
`angleMemo` for its key (`memoKey`, with the depth `0`), or a new one, which `angleMemo` then
keeps. -/
def markTask (env : Environment) (a : Expr) (s : Scan) : CoreM (Task (Except String Exactness)) :=
  memoIn (angleMemo.getState env) (memoKey env a s 0) (spawnMark a)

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
  deriving Inhabited

/-- What `#cad` knows of the calls of `LeanKernel.degrees` in the term `e`, from its scan `s`
(`scanTerm` with `budget` and `forms`). The calls asked about are those written in `e` itself,
outside its proofs and types, whose angle is closed (`degreesArgs`) and reaches nothing outside
leancad and Lean's own library (`angleAskable`); a call inside a definition runs code compiled
before, which need not compute the definition's value. For each of their angles, leancad's mark
is computed in a task (`markTask`); the tasks are started together and waited for together for
at most `ms` milliseconds. The calls whose angle leancad marks exact are not counted in the term's
scan (`keptParts`); every other use of `degrees` stays a hit. No angle is asked about, and the
scan stays `s`, while `angleBlockers` names a lemma. -/
def anglesOf (env : Environment) (e : Expr) (s : Scan) (forms : CsimpForms) (budget ms : Nat) :
    MetaM Angles := do
  unless s.hits.any (·.1.name == ``degrees) do return { scan := s }
  let replaced := angleBlockers env s
  unless replaced.isEmpty do return { scan := s, replaced }
  let mut tasks := #[]
  for a in ← degreesArgs e do
    let sa ← scan env a budget (forms := forms)
    unless angleAskable sa do continue
    tasks := tasks.push (a, ← markTask env a sa)
  let start ← IO.monoMsNow
  let marks ← tasks.mapM fun (a, t) => do
    let left := ms - ((← IO.monoMsNow) - start)
    return (a, match ← awaitFor t left with
      | some (.ok m) => some m
      | _ => none)
  let exact := marks.filterMap fun (a, m) => if m == some .exact then some a else none
  let cleared ← if exact.isEmpty then pure s else scanTerm env e budget forms exact
  return { scan := cleared, marks := marks.filter (·.2 != some .exact) }

/-! ### Labels and warnings -/

/-- The label of the values of a solid: "exact, not proved" only when leancad's word `word` is
exact (its mark on the boundary, `CadView.Cad.kernelWord`) and the scan `s` of the term is
complete and found nothing that weakens the label (`Scan.hits`: a function of `weakerList`,
floating point, compiled code that is other code than its value, an opaque constant of Lean's own
library, a lemma that puts other code in the place of a function and rests on an axiom, a box
given by hand; a call of `LeanKernel.degrees` in the term whose angle leancad marks exact is not
counted, `anglesOf`); else "approximate". -/
def labelOf (word : KernelWord) (s : Scan) : Scene.Label :=
  if word.exact && s.complete && s.hits.isEmpty then .exact else .approximate

/-- The surfaces of each part of `all`, evaluated (an empty list for a part whose evaluation fails,
is refused or takes more than `ms` milliseconds). -/
def surfsOfPieces (all : Array Piece) (ms : Nat) : TermElabM (Array (List Surf)) :=
  all.mapM fun p => do
    let r ← evalPart p.expr (solidType p.result) p.result ms fun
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
    | none => s!"leancad's mark for {what} (LeanKernel.degreesExactness) was not computed"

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
no sign); each angle of `a.marks` at every smallest part that holds its call of
`LeanKernel.degrees`; and each function of the scan `a.scan` at every smallest part that uses it
(a function used in two places has a warning at each), with the reason why no angle was asked
about (`a.replaced`) beside each use of `degrees`. The scan is complete here: `#cad` evaluates no
term whose scan stopped. -/
def warningsFor (all : Array Piece) (word : KernelWord) (a : Angles) (ms : Nat) :
    TermElabM (Array (Nat × Array String)) := do
  let s := a.scan
  let mut out : Array (Nat × Array String) := #[]
  let add := fun (out : Array (Nat × Array String)) (i : Nat) (w : String) =>
    match out.findIdx? (·.1 == i) with
    | some j => if out[j]!.2.contains w then out else out.modify j fun (i, ws) => (i, ws.push w)
    | none => out.push (i, #[w])
  unless word.exact do
    if word.inexact.isEmpty then
      out := add out 0 s!"leancad marks the boundary of this solid {word.mark}: floating point \
        decided a part of it"
    else
      let surfs ← surfsOfPieces all ms
      for r in word.inexact do
        let i := smallest all fun j => holdsAll (surfs[j]!) r.surfs
        out := add out i r.words
  for (angle, m) in a.marks do
    let text ← angleText angle m
    let call (t : Expr) : Bool := t.isAppOfArity ``degrees 1 && t.appArg! == angle
    for i in smallestEach all fun j => (all[j]!.expr.find? call).isSome do
      out := add out i text
  let env ← getEnv
  -- what compiled code keeps of each part: a warning goes only where the part runs what it names
  let kept ← all.mapM fun p => keptParts p.expr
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

/-- The reasons `ws` of one warning as one text: the first `reasonsShown` of them, and how many
more there are. -/
def reasonsText (ws : Array String) : String :=
  let shown := "; ".intercalate (ws.extract 0 reasonsShown).toList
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

/-- `#cad t` reports leancad's values for the solid `t` (a `LeanKernel.Solid` or a
`LeanKernel.Res LeanKernel.Solid`) with their labels, its refusals at the refused part, and the
theorems linked to it (see the module docstring of `CadView.Cad.Command`). -/
syntax (name := cad) "#cad " term : command

/-- The elaborator of `#cad` (see the module docstring). -/
@[command_elab cad]
def elabCad : CommandElab := fun stx => liftTermElabM do
  let t := stx[1]
  let ms := cad.timeout.get (← getOptions)
  let budget := cad.scanBudget.get (← getOptions)
  let depth := cad.boundsDepth.get (← getOptions)
  let n0 := (← getInfoState).trees.size
  let e ← withEnableInfoTree true do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  if e.hasSyntheticSorry then return
  let ty ← inferType e
  let some result ← solidKind? ty
    | throwErrorAt t "#cad needs a solid (LeanKernel.Solid or LeanKernel.Res LeanKernel.Solid), \
        not a term of type{indentExpr ty}"
  if e.hasMVar || e.hasFVar then
    throwErrorAt t "#cad needs a closed term: this one depends on variables or holes"
  let some range := t.getRange? | throwErrorAt t "#cad needs a term with a place in the source"
  -- the definition that holds the term
  let decl := freshName (← getEnv) ((← getEnv).mainModule ++ `_cad)
  addSolidDecl decl (solidType result) e
  -- a term that rests on `sorry` or another axiom is not evaluated: its compiled code relies on
  -- proofs that need not hold; the axioms of the whole term too, for what the scan did not see;
  -- and a term whose scan stopped at its budget is not, since the scan did not see every proof.
  -- This holds in every process, the CAD worker's (`cad.evaluate` false) too, through the record.
  let env ← getEnv
  let forms ← csimpForms
  let s ← scanTerm env e budget forms
  let unproved ← unprovedProofs s
  let rest ← if unproved.isEmpty && s.complete then pure (nonstandard (← collectAxioms decl))
    else pure #[]
  -- Lean's kernel checks again every declaration that the term relies on, and no term is evaluated
  -- while the environment holds a declaration under a name of the compiler's own code
  let unchecked ← if s.complete then
      recheck (recheckRoots decl s) (cad.kernelBudget.get (← getOptions))
    else pure #[]
  let named ← compilerNamedDecls
  let wholeWhy := unchecked.map (uncheckedText decl) ++
    (if named.isEmpty then #[] else #[compilerNamedText named])
  let proofs := !unproved.isEmpty || !rest.isEmpty || !s.complete || !unchecked.isEmpty
  let refused := proofs || !named.isEmpty
  let record : Record :=
    { decl := decl, start := range.start.byteIdx, stop := range.stop.byteIdx, result := result,
      refused? := if refused then
        some (refusedText (proofReasons decl unproved rest s.complete budget s.replaced wholeWhy)
          proofs)
      else none }
  modifyEnv (recordExt.addEntry · record)
  unless cad.evaluate.get (← getOptions) do return
  if depth > maxBoundsDepth then
    throwErrorAt t "#cad compares the volume of a solid with bounds at a depth of at most \
      {maxBoundsDepth}, and cad.boundsDepth is {depth}: the cost of the bounds multiplies with \
      each step of the depth, and leancad's computation cannot be stopped. No value of this solid \
      is shown. To compare at a depth that #cad accepts: \
      set_option cad.boundsDepth <depth> in #cad …"
  let trees := ((← getInfoState).trees.toArray.extract n0 (← getInfoState).trees.size)
  let whole : Piece := { stx := t, range, expr := e, result }
  if refused then
    let all ← piecesOf whole trees
    for (i, ws) in proofRefusals decl all unproved rest s.complete budget s.replaced wholeWhy do
      logErrorAt all[i]!.stx (refusedText ws proofs)
    return
  -- the memo only when the scan saw every definition that the result depends on
  let start : CoreM (Task (Except String Outcome)) := do
    return spawnWith env (← getOptions) decl result (measureRes depth)
  let task ← if s.complete then memoTask (memoKey env e s depth) start else start
  match ← awaitFor task ms with
  | none =>
    logWarningAt t m!"leancad has not finished this solid after {ms} ms, so no value is shown. \
      leancad cannot be stopped: its computation goes on, and this command shows the result when \
      it is elaborated again after the computation has ended. To wait longer: \
      set_option cad.timeout <milliseconds> in #cad …"
  | some (.error err) => throwErrorAt t "#cad could not evaluate this solid: {err}"
  | some (.ok (.refused why)) =>
    let all ← piecesOf whole trees
    let (p, w) ← locate all whole why ms
    logErrorAt p.stx (← refusalText p w ms)
  | some (.ok (.failed why)) =>
    let about := if why.surfs.isEmpty then "" else
      s!"{if why.why.endsWith "." then "" else "."} It is about {Inexact.surfsWords why.surfs}."
    logErrorAt t m!"leancad did not build or measure the boundary of this solid: {why.why}{about}"
    unless why.surfs.isEmpty do
      -- the smallest part that holds the surfaces of leancad's reason
      let all ← piecesOf whole trees
      let surfs ← surfsOfPieces all ms
      let i := smallest all fun j => holdsAll (surfs[j]!) why.surfs
      if i != 0 then
        logErrorAt all[i]!.stx m!"leancad did not build or measure the boundary of the whole term \
          at surfaces of this part: {Inexact.surfsWords why.surfs}"
  | some (.ok (.contradicted c)) =>
    logErrorAt t (contradictionText c depth s.byHand)
  | some (.ok (.measured m word check)) =>
    let angles ← anglesOf env e s forms budget ms
    let l := labelOf word angles.scan
    let mut text := reportText l m
    let links := linksTo env e
    unless links.isEmpty do text := text ++ "\n" ++ (← linksText links)
    logInfoAt t text
    if let some w := boundsWarning? check depth then logWarningAt t w
    if l == .approximate then
      let all ← piecesOf whole trees
      for (i, ws) in ← warningsFor all word angles ms do
        logWarningAt all[i]!.stx m!"Not exact here, so the values of this solid are \
          approximate: {reasonsText ws}."

end CadView.Cad
