/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.MeasureParent
import CadView.Cad.Weaker

/-!
# Measurement data of one import

The import keeps bytes of completed measurements, never a binding, a label, a permission or
the environment of a task. One queue limits the three kinds together. A lookup checks the
whole key. The command checks the binding in the current environment even on a hit.
-/

namespace CadView.Cad

open Lean LeanKernel Measure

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

/-- Maximum number of results of each kind in an import. -/
def memoCap : Nat := 64

namespace Measure

/-- Limit for all retained data of this memo, excluding runtime overhead. -/
def cacheLimit : Nat := 32 * 1024 * 1024

-- Count repeated payloads even when they share memory. Stop on terms with syntax metadata
-- (which can hold source files), oversized trees or any unaccounted payload.
private abbrev Charge := StateT Nat Option

private def add (n : Nat) : Charge Unit := do
  modify (· + n)
  guard ((← get) ≤ cacheLimit)

private def number (n : Nat) : Charge Unit := add (16 + n.log2 / 8)

private def nameBytes (n : Name) : Charge Unit := do
  let mut p := n
  repeat
    add 32
    match p with
    | .anonymous => break
    | .str q s => add s.utf8ByteSize; p := q
    | .num q k => number k; p := q

private def levelBytes (l : Level) : Charge Unit := do
  let mut todo := [l]
  repeat
    let a :: rest := todo | break
    add 48
    todo := rest
    match a with
    | .zero => pure ()
    | .succ b => todo := b :: todo
    | .max b c | .imax b c => todo := b :: c :: todo
    | .param n => nameBytes n
    | .mvar _ => failure

private def exprBytes (e : Expr) : Charge Unit := do
  let mut todo := [e]
  repeat
    let a :: rest := todo | break
    add 64
    todo := rest
    match a with
    | .sort l => levelBytes l
    | .const n ls => nameBytes n; ls.forM levelBytes
    | .app b c => todo := b :: c :: todo
    | .lam n b c _ | .forallE n b c _ => nameBytes n; todo := b :: c :: todo
    | .letE n b c d _ => nameBytes n; todo := b :: c :: d :: todo
    | .proj n i b => nameBytes n; number i; todo := b :: todo
    | .lit (.natVal n) | .bvar n => number n
    | .lit (.strVal s) => add s.utf8ByteSize
    | .mdata md b =>
      for (k, v) in md.entries do
        add 64
        nameBytes k
        match v with
        | .ofString s => add s.utf8ByteSize
        | .ofName n => nameBytes n
        | .ofNat n => number n
        | .ofInt n => number n.natAbs
        | .ofBool _ => pure ()
        | .ofSyntax _ => failure
      todo := b :: todo
    | .mvar _ | .fvar _ => failure

private def chargeKey (key : MemoKey) : Charge Unit := do
  add 128
  exprBytes key.term
  number key.depth
  for ds in #[key.deps, key.rewrites] do
    for d in ds do
      add (160 + d.symbol.utf8ByteSize)
      nameBytes d.name
      exprBytes d.type
      d.value?.forM exprBytes
      d.impl?.forM nameBytes
      d.init?.forM nameBytes
      d.export?.forM nameBytes
  for (n, code) in key.code do
    add (64 + code.utf8ByteSize)
    nameBytes n
  for (n, m) in key.exportedUnder do
    add 32
    nameBytes n
    nameBytes m

private abbrev CandidateTask := Task (Except String Candidate)

private inductive Datum where
  | pending (key : MemoKey) (id : Nat) (answer : CandidateTask)
  | whole (key : MemoKey) (outcome : ByteArray) (recipe : Option ByteArray)
  | angle (key : MemoKey) (rat : Rat) (mark : Exactness)
  | clean (result : Completed)

private def charge : Datum → Charge Unit
  | .pending key id _ => do chargeKey key; number id
  | .whole key output recipe => do
    chargeKey key
    add (output.size + (recipe.map (·.size)).getD 0)
  | .angle key r _ => do
    chargeKey key
    number r.num.natAbs
    number r.den
  | .clean c => add c.size

private def kind : Datum → Nat
  | .whole .. | .pending .. => 0
  | .angle .. => 1
  | .clean .. => 2

private abbrev Entries := Array (Datum × Nat)

private initialize cache : EnvExtension (ImportRef Entries) ← registerImportRef #[]

private def admit (a : Entries) (d : Datum) (bytes : Nat) : Entries := Id.run do
  let mut total := bytes
  let mut count := 1
  let mut kept := #[]
  for (entry, size) in a.reverse do
    let same := kind entry == kind d
    if same && count ≥ memoCap then continue
    if total + size > cacheLimit then break
    if same then count := count + 1
    total := total + size
    kept := kept.push (entry, size)
  return kept.reverse.push (d, bytes)

private def save (s : Session) (ref : ImportRef Entries) (d : Datum) : BaseIO Unit := do
  let some ref := ref | return
  let some (_, n) := (charge d).run 64 | return
  s.commit fun level => do
    if level == .stale || (level != .live && kind d == 2) then return
    locked <| ref.modify (admit · d n)

private def lookup {α : Type} (ref : ImportRef Entries) (f : Datum → Option α) :
    BaseIO (Option α) := do
  let some ref := ref | return none
  let entries ← locked ref.get
  return entries.reverse.findSome? fun (d, _) => f d

private initialize nextJob : IO.Ref Nat ← IO.mkRef 0

-- Keep only a promise reader in the memo while the task runs. Drop that reader before
-- resolving the promise so that no uncharged result or environment stays in the memo.
private def finish (s : Session) (ref : IO.Ref Entries) (id : Nat) (key : MemoKey)
    (value : Except String Candidate) : BaseIO Unit := do
  let packed := do
    let c ← value.toOption
    let d := Datum.whole key (← comparable? c.outcome) c.recipe
    let (_, size) ← (charge d).run 64
    return (d, size)
  s.commit fun level => locked <| ref.modify fun entries => Id.run do
    let some i := entries.findIdx? (fun
      | (.pending _ token _, _) => token == id
      | _ => false)
      | return entries
    let rest := entries.eraseIdx! i
    let some (d, size) := packed | return rest
    if level == .stale then return rest
    return admit rest d size

/-- Share an ongoing computation or read a complete candidate. The importing environment
owns its queue. No job can replace the result of a newer reservation. -/
def candidateTask (s : Session) (key : MemoKey) (start : CoreM CandidateTask) :
    CoreM CandidateTask := do
  let some ref := cache.getState (← getEnv) | start
  let hit ← lookup (some ref) fun
    | .pending k _ t => if k == key then some t else none
    | .whole k b recipe =>
      if k != key then none else
        (cachedOutcome? b).map fun o => Task.pure (.ok ⟨o, recipe⟩)
    | _ => none
  if let some t := hit then return t
  let id ← locked <| nextJob.modifyGet fun n => (n, n + 1)
  let promise ← IO.Promise.new (α := Except String Candidate)
  let t := promise.resultD (.error "The CAD computation did not finish.")
  let work ← start
  save s (some ref) (.pending key id t)
  BaseIO.chainTask (prio := .dedicated) work fun value => do
    finish s ref id key value
    promise.resolve value
  return t

private initialize angleBusy : IO.Ref Bool ← IO.mkRef false

/-- Only one angle evaluation can run at a time. Release its slot after completion, even
when the command stops waiting. A busy slot returns no task. -/
def angleTask? (s : Session) (key : MemoKey)
    (start : CoreM (Task (Except String (Rat × Exactness)))) :
    CoreM (Option (Task (Except String (Rat × Exactness)))) := do
  let ref := cache.getState (← getEnv)
  let hit ← lookup ref fun
    | .angle k r m => if k == key then some (r, m) else none
    | _ => none
  if let some m := hit then return some (.pure (.ok m))
  if ← locked (angleBusy.modifyGet fun b => (b, true)) then return none
  let handed ← IO.mkRef false
  let t ← try
    let task ← start
    handed.set true
    pure task
  finally
    unless ← handed.get do locked (angleBusy.set false)
  return some (← BaseIO.mapTask (t := t) (prio := .dedicated) fun result => do
    try
      if let .ok (r, m) := result then save s ref (.angle key r m)
      return result
    finally locked (angleBusy.set false))

/-- A hit reuses a complete reply only after a new binding for these exact bytes. -/
def confirm (s : Session) (bound : BoundRequest) (deadline : Nat) :
    ExceptT Failure CoreM Completed := do
  unless (← s.status) == .live do throwThe Failure .origin
  if s.lease.tool.isNone then throwThe Failure .unavailable
  let ref := cache.getState (← getEnv)
  let hit ← lookup ref fun
    | .clean c => if c.key == bound.bytes then some c else none
    | _ => none
  if let some done := hit then return done
  let done ← calculate s bound deadline
  if (← IO.monoMsNow) ≥ deadline then throwThe Failure .timeout
  save s ref (.clean done)
  return done

end Measure
end CadView.Cad
