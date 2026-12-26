/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.MeasureParent
import CadView.Cad.Weaker

/-!
# Measurement data of one import

The import keeps bytes of completed measurements, never a binding, a label, a permission or
the environment of a task. One queue limits the three kinds together. A lookup checks the
whole key. The command checks the binding in the current environment even on a hit.

## Computations that go on

Nothing stops a computation of leancad. It goes on after the wait of its command, and when an edit
has taken the command away. Two rules say what becomes of it.

**What is kept.** A value is a fact about its key in its import: the key holds everything on which
the value depends (`MemoKey`). So the value goes to the memo of the import in which the computation
was started, under the key for which it was started, whatever has become of the command. The memo
gets complete values only: an evaluation that throws leaves nothing, and nothing cuts one short. A
command reads the value only for the same key over the same import, so it gets what it would compute
itself. The memo decides neither if the command shows it nor with which label. The lease of that
command does (`Session.commit`), and the independent measurement.

A command that stops waiting says so to its host (`leave`), and the host elaborates it again when
the computation has ended. When such a computation gave no value that can be kept, the memo keeps
the reason in the place of the value (`Datum.failed`). So the command that is elaborated again says
why there is no number, and does not start the same work again. A command that waits longer than
that work took starts it again.

**Whose it is** (`Owner`). A computation belongs to one command: to the first that asked for it, as
long as a document has this command (`Lease.held`), and then to the next command that a document has
and that asks for the same key over the same import. The host counts by this if leancad works for
the present text or for a command that no document has any more. An edit that takes a command away
lies before the end of that command. So it takes away all commands below too, and Lean elaborates
each of them again, so each asks again. Thus the owner is the highest command of the text among
those with the same solid, and the computation does not lose its owner when a lower one is deleted.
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
  /-- The depth of the bounds on the volume that the result was compared with (`cad.boundsDepth`),
  or `noComparison`; `0` for leancad's mark of an angle, which is compared with none. -/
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

private unsafe def sameEnvUnsafe (a b : Environment) : Bool := ptrEq a b

/-- True only if `a` and `b` are the same object. Whoever asks holds both, so neither has the
address of one that is gone. Two equal environments can give `false`: the caller then does its work
again. -/
@[implemented_by sameEnvUnsafe]
opaque sameEnv (a b : Environment) : Bool

private unsafe def sameImportUnsafe (a b : Environment) : Bool :=
  ptrEq a.header.regions b.header.regions

/-- True only if `a` and `b` grew from one import, thus have the same imported declarations and code
(as for `sameEnv`, `false` says nothing). -/
@[implemented_by sameImportUnsafe]
opaque sameImport (a b : Environment) : Bool

-- True for metadata that holds syntax, which can hold a whole source file.
private def holdsSyntax (md : MData) : Bool :=
  md.entries.any fun (_, v) => match v with
    | .ofSyntax _ => true
    | _ => false

/-- The term `e` without the metadata that holds syntax. The elaborator leaves it in the values of
some definitions. It means nothing for what they compute, and the memo keeps no term that has it. -/
partial def withoutSyntax (e : Expr) : Expr :=
  let noted : Expr → Bool
    | .mdata md _ => holdsSyntax md
    | _ => false
  if (e.find? noted).isNone then e else e.replace fun
    | .mdata md b => if holdsSyntax md then some (withoutSyntax b) else none
    | _ => none

/-- The key of the memo for the term `e` whose scan is `s` in `env`, compared with the bounds at the
depth `depth`: a result computed while a lemma was in force, or while a definition the term reaches
had been compiled with one or with other code, is never served for a key without it, and a result
compared at one depth is never served for another. -/
def memoKey (env : Environment) (e : Expr) (s : Scan) (depth : Nat) : MemoKey :=
  let thms := sortedNames ((foreignCsimp env).map (·.2.2) ++ s.replaced.map (·.thm))
  let rewrites := thms.map fun n =>
    { name := n, type := ((env.find? n).map (withoutSyntax ·.type)).getD (.sort 0)
      value? := none }
  let deps := s.deps.map fun d =>
    { d with type := withoutSyntax d.type, value? := d.value?.map withoutSyntax }
  { term := withoutSyntax e, depth, deps, rewrites, code := moduleCode env (s.deps.map (·.name)),
    exportedUnder := s.exportedUnder }

/-- Maximum number of results of each kind in an import. -/
def memoCap : Nat := 64

namespace Measure

/-- Limit for all retained data of this memo, excluding runtime overhead. The key of a part made
from a sketch counts about 20 MiB, nearly all of it terms of the sketch library that the
environment holds anyway, so a file with a few such commands stays below it. -/
def cacheLimit : Nat := 128 * 1024 * 1024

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

/-- A computation of a solid: its recipe, for the bounds on its volume, which is there when the term
is evaluated (`none` when there can be no bounds), and the candidate after it. -/
structure Computation where
  /-- The bytes of the recipe (`boundable?`). -/
  recipe : Task (Option ByteArray)
  /-- The candidate. -/
  whole : Task (Except String Candidate)

/-- The command to which a computation belongs while it runs, and `none` when it has ended. The
computation holds its owner, and with it the function by which the host counts the command. -/
private abbrev Owner := IO.Ref (Option Session)

/-- The command of `s` asks for the computation of `o`, and takes it over when no document has the
owner any more. That is asked first, and it is final. Then the guard of `s` sees to it that a
command of an earlier text, which can ask late, takes nothing. (One guard is not asked inside the
other: both can hold the same lock.) A computation that ended meanwhile gets no owner again. -/
private def Owner.join (o : Owner) (s : Session) : BaseIO Unit := do
  let some owner ← o.get | return
  unless ← owner.lease.held do
    s.lease.whileHeld <| o.modify fun now? => now?.map fun _ => s

/-- What a part of several bodies is made of. -/
structure PartBodies where
  /-- The bodies, each by its name and the bytes of its recipe (`bodyRecipe?`), `none` for a recipe
  that is too large and for a body in floating point, which has its line of the message instead
  (`approximateLine`), computed in a task. -/
  bodies : Array (String × Option ByteArray × Option (Task String))
  /-- The pairs of bodies that are not shown to be apart, and how exact it is that the others are
  (`LeanKernel.Bodies.meetings`). -/
  overlaps : Task (List Overlap × Exactness)
  deriving Inhabited

/-- The bodies of a part, or why leancad refuses the part. -/
abbrev Parts := Except Refusal PartBodies

private inductive Datum where
  | pending (key : MemoKey) (id : Nat) (answer : Computation) (owner : Owner) (left : IO.Ref Bool)
  | whole (key : MemoKey) (outcome : ByteArray) (recipe : Option ByteArray)
  | failed (key : MemoKey) (why : String) (took : Nat)
  | angle (key : MemoKey) (rat : Rat) (mark : Exactness)
  | clean (result : Completed)
  | boundsPending (key : ByteArray) (id : Nat) (answer : Task BoundsAnswer) (owner : Owner)
  | bounds (key : ByteArray) (answer : BoundsAnswer) (limit : Nat)
  | partsPending (key : MemoKey) (id : Nat) (answer : Task (Except String Parts)) (owner : Owner)
  | parts (key : MemoKey) (answer : Except String Parts)
  | bodyPending (key : ByteArray) (id : Nat) (answer : Task (Except String Outcome)) (owner : Owner)
  | body (key : ByteArray) (answer : Except String ByteArray)

private def charge : Datum → Charge Unit
  | .pending key id .. => do chargeKey key; number id
  | .whole key output recipe => do
    chargeKey key
    add (output.size + (recipe.map (·.size)).getD 0)
  | .failed key why took => do
    chargeKey key
    add why.utf8ByteSize
    number took
  | .angle key r _ => do
    chargeKey key
    number r.num.natAbs
    number r.den
  | .clean c => add c.size
  | .boundsPending key id .. => do add key.size; number id
  | .bounds key answer limit => do
    add key.size
    number limit
    match answer with
    | .ok a => do number a.lo.num.natAbs; number a.lo.den; number a.hi.num.natAbs; number a.hi.den
    | .error why => add why.utf8ByteSize
  | .partsPending key id .. => do chargeKey key; number id
  | .parts key answer => do
    chargeKey key
    match answer with
    | .error why => add why.utf8ByteSize
    | .ok (.error why) => do
      add (why.why.utf8ByteSize + 256)
      -- (only the words of a refusal are kept)
      guard why.operands.isEmpty
    | .ok (.ok part) => do
      -- (a pair of bodies that may overlap has two names that are there already)
      add (64 * part.bodies.size * part.bodies.size)
      for (name, recipe?, line?) in part.bodies do
        -- (a line of the message is a few words)
        if line?.isSome then add 1024
        add (64 + name.utf8ByteSize + (recipe?.map (·.size)).getD 0)
  | .bodyPending key id .. => do add key.size; number id
  | .body key answer => do
    add key.size
    match answer with
    | .ok b => add b.size
    | .error why => add why.utf8ByteSize

private def kind : Datum → Nat
  | .whole .. | .pending .. | .failed .. => 0
  | .angle .. => 1
  | .clean .. => 2
  | .boundsPending .. | .bounds .. => 3
  | .partsPending .. | .parts .. => 4
  | .bodyPending .. | .body .. => 5

-- How many results of the kind of `d` an import keeps. A part can have many bodies, each with its
-- report and its bounds.
private def capOf (d : Datum) : Nat := if kind d == 3 || kind d == 5 then 16 * memoCap else memoCap

private abbrev Entries := Array (Datum × Nat)

private initialize cache : EnvExtension (ImportRef Entries) ← registerImportRef #[]

private def admit (a : Entries) (d : Datum) (bytes : Nat) : Entries := Id.run do
  let mut total := bytes
  let mut count := 1
  let mut kept := #[]
  for (entry, size) in a.reverse do
    let same := kind entry == kind d
    if same && count ≥ capOf d then continue
    if total + size > cacheLimit then break
    if same then count := count + 1
    total := total + size
    kept := kept.push (entry, size)
  return kept.reverse.push (d, bytes)

/-- Puts `d` in the memo of its import, unless it is too large. `guard` is asked with the entry
ready, and does the short action that puts it there, or not. -/
private def save (ref : ImportRef Entries) (d : Datum)
    (guard : BaseIO Unit → BaseIO Unit := id) : BaseIO Unit := do
  let some ref := ref | return
  let some (_, n) := (charge d).run 64 | return
  guard <| locked <| ref.modify (admit · d n)

private def lookup {α : Type} (ref : ImportRef Entries) (f : Datum → Option α) :
    BaseIO (Option α) := do
  let some ref := ref | return none
  let entries ← locked ref.get
  return entries.reverse.findSome? fun (d, _) => f d

private initialize nextJob : IO.Ref Nat ← IO.mkRef 0

/-- Why a computation that ended has no number to show: its result is too large for the memo. -/
def tooLargeText : String :=
  "the computation has ended, but its result is too large to be kept for the command. To show it, \
    let the command wait to the end: set_option cad.timeout <milliseconds> in #cad …"

-- The computation `id` has ended, `took` milliseconds after its start. In one step its entry goes,
-- and that of its value comes when there is a value and it is not too large. So a command that asks
-- finds one of the two. When there is none and a command stopped waiting (`left`), the reason
-- comes. No lease is asked (the section "Computations that go on").
-- Keep only a promise reader in the memo while the task runs. Drop that reader before
-- resolving the promise so that no uncharged result or environment stays in the memo.
private def finish (ref : IO.Ref Entries) (id : Nat) (key : MemoKey) (left : IO.Ref Bool)
    (took : Nat) (value : Except String Candidate) : BaseIO Unit := do
  let sized (d : Datum) : Option (Datum × Nat) := do
    let (_, size) ← (charge d).run 64
    return (d, size)
  let packed := do
    let c ← value.toOption
    sized (.whole key (← comparable? c.outcome) c.recipe)
  let why := match value with
    | .ok _ => tooLargeText
    | .error e => (e.take 4000).toString
  let reason := if packed.isSome then none else sized (.failed key why took)
  locked do
    let packed := if ← left.get then packed <|> reason else packed
    ref.modify fun entries => Id.run do
      let some i := entries.findIdx? (fun
        | (.pending _ token .., _) => token == id
        | _ => false)
        | return entries
      let rest := entries.eraseIdx! i
      let some (d, size) := packed | return rest
      return admit rest d size

/-- Share an ongoing computation or read a complete candidate. The importing environment
owns its queue. No job can replace the result of a newer reservation. The command of `s` takes over
an ongoing computation whose command is gone (`Owner.join`). The command waits at most `wait`
milliseconds: a reason that the memo keeps in the place of a value holds for it only when the work
took as long or longer. -/
def candidateTask (s : Session) (key : MemoKey) (start : CoreM Computation) (wait : Nat := 0) :
    CoreM Computation := do
  let some ref := cache.getState (← getEnv) | start
  let hit ← lookup (some ref) fun
    | .pending k _ t owner _ => if k == key then some (t, some owner) else none
    | .whole k b recipe =>
      if k != key then none else
        (cachedOutcome? b).map fun o => (⟨.pure recipe, .pure (.ok ⟨o, recipe⟩)⟩, none)
    | .failed k why took =>
      if k == key && wait ≤ took then some (⟨.pure none, .pure (.error why)⟩, none) else none
    | _ => none
  if let some (t, owner?) := hit then
    if let some owner := owner? then owner.join s
    return t
  let id ← locked <| nextJob.modifyGet fun n => (n, n + 1)
  let promise ← IO.Promise.new (α := Except String Candidate)
  let owner : Owner ← IO.mkRef (some s)
  let left ← IO.mkRef false
  let began ← IO.monoMsNow
  let ⟨recipe, work⟩ ← start
  let t := ⟨recipe, promise.resultD (.error "The CAD computation did not finish.")⟩
  save (some ref) (.pending key id t owner left)
  BaseIO.chainTask (prio := .dedicated) work fun value => do
    finish ref id key left ((← IO.monoMsNow) - began) value
    owner.set none
    promise.resolve value
  return t

/-- The command of `s` stops waiting for the computation `t` of `key`, which goes on. Its host hears
when that has ended (`Lease.late?`), so that it elaborates the command again. By then the memo has
the value, or the reason why there is none. The result is false when nobody will do so: the host
does not do this, or the memo has no computation of `key` that runs (it has just ended, or its key
is too large). -/
def leave (s : Session) (key : MemoKey) (t : CandidateTask) : CoreM Bool := do
  let some tell := s.lease.late? | return false
  let some ref := cache.getState (← getEnv) | return false
  let some (id, left) ← lookup (some ref) fun
      | .pending k id _ _ left => if k == key then some (id, left) else none
      | _ => none
    | return false
  let runs ← locked do
    let runs := (← ref.get).any fun
      | (.pending _ token .., _) => token == id
      | _ => false
    if runs then left.set true
    return runs
  if runs then tell (t.map (sync := true) fun _ => ())
  return runs

/-- The bounds on the volume of the recipe with the bytes `key`: from the memo, from the computation
of them that runs, or from a new one (`calculateBounds`), which gets at most `limit` milliseconds.
Bounds that a shorter limit cut off are computed again. The answer is kept also when there are no
bounds, so that a command which is elaborated again does not start the same work. -/
def boundsTask (s : Session) (key : ByteArray) (limit : Nat)
    (start : BaseIO Bool → BaseIO BoundsAnswer) : CoreM (Task BoundsAnswer) := do
  let ref := cache.getState (← getEnv)
  let hit ← lookup ref fun
    | .boundsPending k _ t owner => if k == key then some (t, some owner) else none
    | .bounds k answer had =>
      let enough := limit ≤ had || answer.toOption.any (·.reached)
      if k == key && enough then some (.pure answer, none) else none
    | _ => none
  if let some (t, owner?) := hit then
    if let some owner := owner? then owner.join s
    return t
  let id ← locked <| nextJob.modifyGet fun n => (n, n + 1)
  let owner : Owner ← IO.mkRef (some s)
  let wanted : BaseIO Bool := do
    let some now ← owner.get | return false
    now.wanted
  let promise ← IO.Promise.new (α := BoundsAnswer)
  let t := promise.resultD (.error "the computation did not finish")
  save ref (.boundsPending key id t owner)
  discard <| BaseIO.asTask (prio := .dedicated) do
    let answer ← start wanted
    if let some ref := ref then
      let done := Datum.bounds key answer limit
      let size := ((charge done).run 64).map Prod.snd
      -- nobody waits for work that was dropped, and its entry says nothing
      let kept ← wanted
      locked <| ref.modify fun entries => Id.run do
        let some i := entries.findIdx? (fun
          | (.boundsPending _ token .., _) => token == id
          | _ => false)
          | return entries
        let rest := entries.eraseIdx! i
        return match size with
          | some n => if kept then admit rest done n else rest
          | none => rest
    owner.set none
    promise.resolve answer
  return t

/-- As `leave`, for the bounds `t` with the bytes `key`. -/
def leaveBounds (s : Session) (key : ByteArray) (t : Task BoundsAnswer) : CoreM Bool := do
  let some tell := s.lease.late? | return false
  let runs ← lookup (cache.getState (← getEnv)) fun
    | .boundsPending k .. => if k == key then some () else none
    | _ => none
  if runs.isNone then return false
  tell (t.map (sync := true) fun _ => ())
  return true

/-! ### The bodies of a part

A part of several bodies is evaluated once, and then each body is measured by itself. The memo has
what was measured under the bytes of the body's recipe, and not under the term. So a body that an
edit leaves as it was is not measured again, whatever became of the others. -/

/-- How many bodies of a part are measured at a time. -/
private def bodySlots : Nat := 4

private initialize bodiesBusy : IO.Ref Nat ← IO.mkRef 0

-- Wait for one of the places for a body, as long as `wanted` holds.
private def bodyPlace (wanted : BaseIO Bool) : BaseIO Bool := do
  repeat
    unless ← wanted do return false
    if ← locked <| bodiesBusy.modifyGet fun n => if n < bodySlots then (true, n + 1) else (false, n)
      then return true
    IO.sleep 5
  return false

-- True while a document has the command of `owner`.
private def Owner.wanted (owner : Owner) : BaseIO Bool := do
  let some now ← owner.get | return false
  now.wanted

-- Put `d` in the place of the entry `id` of the kind that `mine` finds, or take that away.
private def settle (ref : ImportRef Entries) (mine : Datum → Bool) (d? : Option Datum) :
    BaseIO Unit := do
  let some ref := ref | return
  let sized? := d?.bind fun d => ((charge d).run 64).map fun (_, n) => (d, n)
  locked <| ref.modify fun entries => Id.run do
    let some i := entries.findIdx? (mine ·.1) | return entries
    let rest := entries.eraseIdx! i
    match sized? with
    | some (d, n) => return admit rest d n
    | none => return rest

-- Measure the body with the recipe `recipe` at the depth `depth` with `work`, or find its report.
private def bodyIn (ref : ImportRef Entries) (s : Session) (depth : Nat) (recipe : ByteArray)
    (work : Unit → Outcome) : BaseIO (Task (Except String Outcome)) := do
  let key := recipe.push depth.toUInt8
  let hit ← lookup ref fun
    | .bodyPending k _ t owner => if k == key then some (t, some owner) else none
    | .body k answer => if k != key then none else match answer with
        | .error why => some (.pure (.error why), none)
        | .ok b => (cachedOutcome? b).map fun o => (.pure (.ok o), none)
    | _ => none
  if let some (t, owner?) := hit then
    if let some owner := owner? then owner.join s
    return t
  let id ← locked <| nextJob.modifyGet fun n => (n, n + 1)
  let owner : Owner ← IO.mkRef (some s)
  let promise ← IO.Promise.new (α := Except String Outcome)
  let t := promise.resultD (.error "the computation did not finish")
  save ref (.bodyPending key id t owner)
  let mine : Datum → Bool := fun
    | .bodyPending _ token .. => token == id
    | _ => false
  let wanted ← patient owner.wanted
  discard <| BaseIO.asTask (prio := .dedicated) do
    unless ← bodyPlace wanted do
      settle ref mine none
      owner.set none
      promise.resolve (.error "the command is gone")
      return
    -- (leancad cannot be stopped: a body that is begun is measured to the end)
    let outcome ← IO.wait (Task.spawn (prio := .dedicated) work)
    locked <| bodiesBusy.modify (· - 1)
    settle ref mine <| some <| .body key <| match comparable? outcome with
      | some b => .ok b
      | none => .error tooLargeText
    owner.set none
    promise.resolve (.ok outcome)
  return t

/-- The report of the body with the recipe `recipe` (`bodyRecipe?`), at the depth `depth`: from the
memo, from the work that is under way, or measured now. -/
def bodyTask (s : Session) (depth : Nat) (recipe : ByteArray) :
    CoreM (Task (Except String Outcome)) := do
  bodyIn (cache.getState (← getEnv)) s depth recipe fun _ =>
    match solidOf? true recipe with
    | some solid => measureSolid depth solid
    | none => .failed "the recipe of this body was not read back"

/-- The bodies of the part with the key `key`: from the memo, from the evaluation that is under way,
or evaluated now by `start`. After a new evaluation its bodies are measured at once at the depth of
the key (`bodyTask` finds them), with the boundaries that the evaluation found, and it is looked at
which of them overlap. Where `boxed` is false, the part has a box given by hand, and no box tells
that two bodies are apart. -/
def partsTask (s : Session) (key : MemoKey) (boxed : Bool)
    (start : CoreM (Task (Except String (Res Bodies)))) : CoreM (Task (Except String Parts)) := do
  let ref := cache.getState (← getEnv)
  let hit ← lookup ref fun
    | .partsPending k _ t owner => if k == key then some (t, some owner) else none
    | .parts k answer => if k == key then some (.pure answer, none) else none
    | _ => none
  if let some (t, owner?) := hit then
    if let some owner := owner? then owner.join s
    return t
  let id ← locked <| nextJob.modifyGet fun n => (n, n + 1)
  let owner : Owner ← IO.mkRef (some s)
  let promise ← IO.Promise.new (α := Except String Parts)
  let t := promise.resultD (.error "the computation did not finish")
  let work ← start
  save ref (.partsPending key id t owner)
  BaseIO.chainTask (prio := .dedicated) work fun value => do
    let answer : Except String Parts := value.map fun
      | .error why => .error { why with operands := [] }
      | .ok b => .ok {
          bodies := b.list.toArray.map fun x => (x.name, bodyRecipe? x, x.shown.map fun v =>
            Task.spawn (prio := .dedicated) fun _ => approximateLine v)
          overlaps := Task.spawn (prio := .dedicated) fun _ => b.meetings (boxed := boxed) }
    if let .ok (.ok b) := value then
      let now := (← owner.get).getD s
      for x in b.list do
        if let some recipe := bodyRecipe? x then
          discard <| bodyIn ref now key.depth recipe fun _ => captureBody key.depth x
    settle ref (fun | .partsPending _ token .. => token == id | _ => false)
      (some (.parts key answer))
    owner.set none
    promise.resolve answer
  return t

/-- The command of `s` stops waiting for `tasks`, which go on. Its host elaborates it again when
they have ended, or, where `soon`, when one has ended and the others had `pause` milliseconds more.
A host does this a few times only, so a command with many bodies asks for it `soon` once, and then
waits for the rest together. The result is false when the host does not do this. -/
def leaveSome (s : Session) (tasks : List (Task Unit)) (soon : Bool := false)
    (pause : Nat := 5000) : BaseIO Bool := do
  let some tell := s.lease.late? | return false
  match h : tasks with
  | [] => return false
  | t :: rest =>
    tell (← BaseIO.asTask (prio := .dedicated) do
      if soon then
        discard <| IO.waitAny (t :: rest) (by simp)
        let stop := (← IO.monoMsNow) + pause
        while (← IO.monoMsNow) < stop && !(← (t :: rest).allM (IO.hasFinished ·)) do IO.sleep 50
      else for u in t :: rest do discard <| IO.wait u)
    return true

/-! ### Lean's check of a recipe that outlasts its command

A command does not hold back its number until Lean's kernel has checked that the recipe is the value
of the term. The check goes on beside it, and the host elaborates the command again when it has
ended. This is the one answer about a term that a later run takes from an earlier one, so it is kept
for the very environment object in which the check was made, that before the command, with the term
and the bytes. The text above the command is then the same run of Lean, and the kernel would be
asked the same question. Nothing of it goes to the memo of the import. -/

/-- A check by Lean's kernel that the recipe of a command is the value of its term. -/
structure Checking where
  /-- The answer. -/
  bound : Task (Except Failure BoundRequest)
  /-- Ends when the check has ended, and what follows it. -/
  ended : Task Unit

private structure Check where
  id : Nat
  env : Environment
  term : Expr
  bytes : ByteArray
  limit : Nat
  work : Checking
  owner : Owner

private initialize checks : IO.Ref (Array Check) ← IO.mkRef #[]

-- How many checks run, and how many can: each can need a few gigabytes.
private initialize checksBusy : IO.Ref Nat ← IO.mkRef 0
private def checksSlots : Nat := 1

-- How many checks wait for a place.
private initialize checksWaiting : IO.Ref Nat ← IO.mkRef 0

-- How long an answer is kept for the runs that follow, in milliseconds.
private def checkKept : Nat := 60000

/-- Lean's check that the recipe with the bytes `bytes` is the value of the term `e` in `env`, the
environment before the command of `s`: the one that runs or has just ended for the same three, or a
new one. It takes at most `limit` milliseconds from the time when the place for it is free,
and ends when no document has the command any more. `next` follows a check that accepted the recipe.
It is `none` when `env` does not have all constants of the term. -/
def checkingTask? (s : Session) (env : Environment) (depth : Nat) (result : Bool) (e : Expr)
    (bytes : ByteArray) (limit : Nat) (next : BoundRequest → CoreM Unit) :
    CoreM (Option Checking) := do
  unless e.getUsedConstants.all env.contains do return none
  let hit ← locked do
    return (← checks.get).find? fun c =>
      sameEnv c.env env && c.bytes == bytes && limit ≤ c.limit && c.term == e
  if let some c := hit then
    c.owner.join s
    return some c.work
  let id ← locked <| nextJob.modifyGet fun n => (n, n + 1)
  let owner : Owner ← IO.mkRef (some s)
  let wanted : BaseIO Bool := do
    let some now ← owner.get | return false
    now.wanted
  -- the same command elaborated again needs seconds to come to its check: a check whose command
  -- is gone waits for it, and only shortly when another check needs the place
  let wanted ← patient wanted do return if (← checksWaiting.get) == 0 then 15000 else 2000
  let cut ← IO.CancelToken.new
  have : Nonempty (Except Failure BoundRequest) := ⟨.error .origin⟩
  let answer ← IO.Promise.new (α := Except Failure BoundRequest)
  let ended ← IO.Promise.new (α := Unit)
  let work : Checking := ⟨answer.resultD (.error .origin), ended.resultD ()⟩
  let drop : BaseIO Unit := locked <| checks.modify (·.filter (·.id != id))
  locked <| checks.modify (·.push { id, env, term := e, bytes, limit, work, owner })
  let build := s.lease.build
  let check (deadline : Nat) : CoreM (Except Failure BoundRequest) :=
    Budget.within deadline fun fuel =>
      (bindRequest fuel build depth result e #[] bytes).run
  let ctx := { (← readThe Core.Context) with cancelTk? := some cut }
  let state := { (← getThe Core.State) with env }
  let run {α : Type} (act : CoreM α) : BaseIO (Except Exception α) :=
    ((withCurrHeartbeats act).run' ctx state).toBaseIO
  discard <| BaseIO.asTask (prio := .dedicated) do
    let mut mine := false
    checksWaiting.modify (· + 1)
    while (← wanted) && !mine do
      mine ← locked <| checksBusy.modifyGet fun n =>
        if n < checksSlots then (true, n + 1) else (false, n)
      unless mine do IO.sleep 20
    checksWaiting.modify (· - 1)
    let mut kept := false
    if mine then
      -- an edit that takes the command away ends the check, and no later command finds it
      let over ← IO.mkRef false
      let deadline := (← IO.monoMsNow) + limit
      discard <| BaseIO.asTask (prio := .dedicated) do
        while !(← over.get) do
          unless ← wanted do
            drop
            cut.set
          -- the kernel needs seconds to give back the memory of a check that was cut, and nobody
          -- waits for that (the first answer of a promise stands)
          if (← IO.monoMsNow) ≥ deadline + 500 && !(← answer.isResolved) then
            answer.resolve (.error .timeout)
            ended.resolve ()
          IO.sleep 50
      let r ← run (check deadline)
      locked <| checksBusy.modify (· - 1)
      if let .ok r := r then
        kept := true
        answer.resolve r
        if let .ok b := r then discard <| run (next b)
      over.set true
    unless kept do
      drop
      answer.resolve (.error .origin)
    owner.set none
    ended.resolve ()
    if kept then
      IO.sleep checkKept.toUInt32
      drop
  return some work

/-- As `leave`, for the check `c`. -/
def leaveChecking (s : Session) (c : Checking) : BaseIO Unit := do
  if let some tell := s.lease.late? then tell c.ended

/-- An evaluation of an angle that runs. -/
private structure Turn where
  /-- What it computes. -/
  key : MemoKey
  /-- The memo of the import in which it was started. -/
  memo : ImportRef Entries
  /-- The command to which it belongs. -/
  owner : Owner

private initialize angleTurn : IO.Ref (Option Turn) ← IO.mkRef none

/-- Only one angle evaluation can run at a time. Release its slot after completion, even
when the command stops waiting. A busy slot returns no task. When the evaluation in it is the one
that the command of `s` asks for, the command takes it over if its command is gone (`Owner.join`),
and finds the mark in the memo when it has ended. -/
def angleTask? (s : Session) (key : MemoKey)
    (start : CoreM (Task (Except String (Rat × Exactness)))) :
    CoreM (Option (Task (Except String (Rat × Exactness)))) := do
  let ref := cache.getState (← getEnv)
  let hit ← lookup ref fun
    | .angle k r m => if k == key then some (r, m) else none
    | _ => none
  if let some m := hit then return some (.pure (.ok m))
  let owner : Owner ← IO.mkRef (some s)
  let mine : Turn := { key, memo := ref, owner }
  if let some other ← locked (angleTurn.modifyGet fun now => (now, now <|> some mine)) then
    let same ← match other.memo, ref with
      | some a, some b => a.ptrEq b
      | _, _ => pure false
    if same && other.key == key then other.owner.join s
    return none
  let handed ← IO.mkRef false
  let t ← try
    let task ← start
    handed.set true
    pure task
  finally
    unless ← handed.get do locked (angleTurn.set none)
  return some (← BaseIO.mapTask (t := t) (prio := .dedicated) fun result => do
    try
      if let .ok (r, m) := result then save ref (.angle key r m)
      return result
    finally
      owner.set none
      locked (angleTurn.set none))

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
  save ref (.clean done) fun put => s.commit fun level => do if level == .live then put
  return done

end Measure
end CadView.Cad
