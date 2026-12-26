/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.MeasureData
import CadView.Cad.Recheck

/-!
# Binding measurement inputs to the terms that Lean elaborated

Read the very bytes sent to the measuring program. Quote those data at fixed constructor types.
For the whole and each requested angle, ask Lean's kernel to check equality with
the original closed expression. Drop the resulting environment. This says nothing about the
correctness of the measurement. No project instance, tactic or evaluation is used here.

## Main definitions

* `CadView.Cad.Measure.Budget.within`: one budget for a command, including its parts.
* `CadView.Cad.Measure.bindRequest`: check a proposal and all its angle rows.
* `CadView.Cad.Measure.bindBodies`: check the recipes of all bodies of a part at once.

## Tags

CAD, kernel, definitional equality
-/

namespace CadView.Cad.Measure

open Lean LeanKernel

private def ratQ (q : Rat) : Expr :=
  let n := match q.num with
    | .ofNat x => mkApp (mkConst ``Int.ofNat) (mkRawNatLit x)
    | .negSucc x => mkApp (mkConst ``Int.negSucc) (mkRawNatLit x)
  mkApp2 (mkConst ``mkRat) n (mkRawNatLit q.den)

private def boolQ (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)

private def listQ {α : Type} (ty : Expr) (quoteOne : α → Expr) (xs : List α) : Expr :=
  let cons := mkApp (mkConst ``List.cons [0]) ty
  xs.reverse.foldl (fun t x => mkApp2 cons (quoteOne x) t) (mkApp (mkConst ``List.nil [0]) ty)

private def prodQ (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) a b

private def pairQ (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y

-- The recursive functions here receive only decoded trees of bounded depth.
private def surdQ : Surd → Expr
  | .flat ⟨ts⟩ =>
    let n := mkConst ``Nat
    let r := mkConst ``Rat
    let items := listQ (prodQ n r) (fun (i, q) => pairQ n r (mkRawNatLit i) (ratQ q)) ts
    mkApp (mkConst ``Surd.flat) (mkApp (mkConst ``Flat.mk) items)
  | .ext a b r => mkApp3 (mkConst ``Surd.ext) (surdQ a) (surdQ b) (surdQ r)

private def pairSurdQ (p : Surd × Surd) : Expr :=
  pairQ (mkConst ``Surd) (mkConst ``Surd) (surdQ p.1) (surdQ p.2)

private def pointQ (p : P3) : Expr :=
  mkApp4 (mkConst ``V3.mk) (mkConst ``Surd) (surdQ p.x) (surdQ p.y) (surdQ p.z)

private def conicQ (c : Conic) : Expr :=
  mkAppN (mkConst ``Conic.mk) #[surdQ c.xx, surdQ c.xy, surdQ c.yy, surdQ c.x, surdQ c.y,
    surdQ c.o]

private def surfQ : Surf → Expr
  | .plane a b =>
    mkAppN (mkConst ``Surf.plane) #[pointQ a, surdQ b]
  | .sphere a b =>
    mkAppN (mkConst ``Surf.sphere) #[pointQ a, surdQ b]
  | .cyl a b c =>
    mkAppN (mkConst ``Surf.cyl) #[pointQ a, pointQ b, surdQ c]
  | .cone a b c =>
    mkAppN (mkConst ``Surf.cone) #[pointQ a, pointQ b, surdQ c]
  | .torus a b c d =>
    mkAppN (mkConst ``Surf.torus) #[pointQ a, pointQ b, surdQ c,
      surdQ d]
  | .quad a b c d e =>
    mkAppN (mkConst ``Surf.quad) #[pointQ a, pointQ b, surdQ c,
      surdQ d, surdQ e]
  | .tube a b c =>
    mkAppN (mkConst ``Surf.tube) #[pointQ a, pointQ b, pointQ c]
  | .trough a b c =>
    mkAppN (mkConst ``Surf.trough) #[pointQ a, pointQ b, pointQ c]
  | .wall a b c d =>
    mkAppN (mkConst ``Surf.wall) #[pointQ a, pointQ b, pointQ c,
      surdQ d]
  | .horn a b c d =>
    mkAppN (mkConst ``Surf.horn) #[pointQ a, pointQ b, pointQ c,
      pointQ d]
  | .egg a b c d =>
    mkAppN (mkConst ``Surf.egg) #[pointQ a, pointQ b, pointQ c,
      pointQ d]
  | .husk a b c d e f =>
    mkAppN (mkConst ``Surf.husk) #[pointQ a, pointQ b, pointQ c,
      pointQ d, boolQ e, surdQ f]
  | .plate a b c d =>
    mkAppN (mkConst ``Surf.plate) #[pointQ a, pointQ b, pointQ c,
      surdQ d]
  | .eave a b c d =>
    mkAppN (mkConst ``Surf.eave) #[pointQ a, pointQ b, pointQ c,
      pointQ d]
  | .bead a b c d e =>
    mkAppN (mkConst ``Surf.bead) #[pointQ a, pointQ b, pointQ c,
      pointQ d, boolQ e]
  | .spun a b c =>
    mkAppN (mkConst ``Surf.spun) #[pointQ a, pointQ b, conicQ c]
  | .lathe a b c d e f =>
    mkAppN (mkConst ``Surf.lathe) #[pointQ a, pointQ b, pairSurdQ c,
      pairSurdQ d, pairSurdQ e, surdQ f]
  | .saddle a b c d =>
    mkAppN (mkConst ``Surf.saddle) #[pointQ a, pointQ b, pointQ c,
      pointQ d]

private def weightQ : Weight → Expr
  | .one => mkConst ``Weight.one
  | .cos => mkConst ``Weight.cos
  | .square => mkConst ``Weight.square
  | .over k => mkApp (mkConst ``Weight.over) (surdQ k)

private def swingQ (s : Swing) : Expr :=
  mkAppN (mkConst ``Swing.mk) #[weightQ s.weight, surdQ s.p, surdQ s.q, surdQ s.r, surdQ s.lo,
    surdQ s.hi]

private def monoQ (m : Mono) : Expr :=
  mkApp3 (mkConst ``Mono.mk) (mkRawNatLit m.pow) (listQ (mkConst ``Surd) surdQ m.arcs)
    (listQ (mkConst ``Swing) swingQ m.swings)

private def valQ (v : Val) : Expr :=
  let m := mkConst ``Mono
  let s := mkConst ``Surd
  mkApp (mkConst ``Val.mk)
    (listQ (prodQ m s) (fun (a, b) => pairQ m s (monoQ a) (surdQ b)) v.terms)

private def operandQ : Refusal.Operand → Expr
  | .surf s => mkApp (mkConst ``Refusal.Operand.surf) (surfQ s)
  | .number n => mkApp (mkConst ``Refusal.Operand.number) (surdQ n)
  | .point p => mkApp (mkConst ``Refusal.Operand.point) (pointQ p)
  | .measure v => mkApp (mkConst ``Refusal.Operand.measure) (valQ v)

private def kindQ : Refusal.Kind → Expr
  | .invalid => mkConst ``Refusal.Kind.invalid
  | .unsupported => mkConst ``Refusal.Kind.unsupported
  | .tooClose => mkConst ``Refusal.Kind.tooClose
  | .undecided => mkConst ``Refusal.Kind.undecided
  | .noRoot => mkConst ``Refusal.Kind.noRoot
  | .digits => mkConst ``Refusal.Kind.digits
  | .unclosed => mkConst ``Refusal.Kind.unclosed
  | .unclassified => mkConst ``Refusal.Kind.unclassified
  | .contradicted => mkConst ``Refusal.Kind.contradicted

private def refusalQ (r : Refusal) : Expr :=
  let string := mkConst ``String
  let word : Option String → Expr
    | none => mkApp (mkConst ``Option.none [0]) string
    | some w => mkApp2 (mkConst ``Option.some [0]) string (mkStrLit w)
  mkApp5 (mkConst ``Refusal.mk) (kindQ r.kind) (mkStrLit r.why)
    (listQ (mkConst ``Refusal.Operand) operandQ r.operands) (word r.operation) (word r.feature)

private def cornerQ (p : Rat × Rat × Rat) : Expr :=
  let r := mkConst ``Rat
  pairQ r (prodQ r r) (ratQ p.1) (pairQ r r (ratQ p.2.1) (ratQ p.2.2))

private def boxQ : Option Box → Expr
  | none => mkApp (mkConst ``Option.none [0]) (mkConst ``Box)
  | some b =>
    let q := mkApp2 (mkConst ``Box.mk) (cornerQ b.lo) (cornerQ b.hi)
    mkApp2 (mkConst ``Option.some [0]) (mkConst ``Box) q

private def noteQ (note : LeanKernel.Note) : Expr :=
  let ⟨mark, tags, sides, named, remarks, whole⟩ := note
  let m := match mark with
    | .exact => mkConst ``Exactness.exact
    | .rounded => mkConst ``Exactness.rounded
    | .approximate => mkConst ``Exactness.approximate
  let string := mkConst ``String
  let names := listQ string mkStrLit
  let surf := mkConst ``Surf
  let many := mkApp (mkConst ``List [0]) string
  mkApp6 (mkConst ``LeanKernel.Note.mk) m (names tags)
    (listQ (prodQ surf many) (fun (s, l) => pairQ surf many (surfQ s) (names l)) sides)
    (boolQ named) (names remarks) (boolQ whole)

private def solidQ : Solid → Expr
  | .prim ss box =>
    let s := mkConst ``Surf
    let b := mkConst ``Bool
    let sides := listQ (prodQ s b) (fun (x, flip) => pairQ s b (surfQ x) (boolQ flip)) ss
    mkApp2 (mkConst ``Solid.prim) sides (boxQ box)
  | .union x y => mkApp2 (mkConst ``Solid.union) (solidQ x) (solidQ y)
  | .inter x y => mkApp2 (mkConst ``Solid.inter) (solidQ x) (solidQ y)
  | .diff x y => mkApp2 (mkConst ``Solid.diff) (solidQ x) (solidQ y)
  | .refused r => mkApp (mkConst ``Solid.refused) (refusalQ r)
  | .note n s => mkApp2 (mkConst ``Solid.note) (noteQ n) (solidQ s)

private def valueQ (r : Request) : Option (Expr × Expr) := do
  let s := mkConst ``Solid
  let f := mkConst ``Refusal
  if r.result then
    let t := mkApp2 (mkConst ``Except [0, 0]) f s
    match r.value with
    | .ok x => return (t, mkApp3 (mkConst ``Except.ok [0, 0]) f s (solidQ x))
    | .error e => return (t, mkApp3 (mkConst ``Except.error [0, 0]) f s (refusalQ e))
  let .ok x := r.value | none
  return (s, solidQ x)

/-- Why the command has no confirmation. An interrupt remains a cancellation of the command. -/
inductive Failure where
  /-- No verified startup for this command. -/
  | origin
  /-- The trusted measuring program is unavailable. -/
  | unavailable
  /-- The data do not fit the format or the command limits. -/
  | data
  /-- The check ran out of fuel or another kernel resource. -/
  | budget
  /-- The kernel did not accept the proposed recipe for the term. -/
  | recipe
  /-- The kernel did not accept this angle row for the corresponding argument. -/
  | angle (index : Nat)
  /-- The deadline for confirmation passed. -/
  | timeout
  /-- No complete, comparable reply arrived for these inputs. -/
  | reply
  /-- The measuring program needed too much memory. -/
  | memory
  /-- Lean's check of the recipe goes on, and its answer comes later (`Checking`). -/
  | checking
  /-- The bodies of the part come from a split, and Lean's kernel did not work out which bodies it
  goes through. It does where boxes tell that, but not where a boundary has to. -/
  | split
  deriving BEq

/-- The limit in raw heartbeats shared by all equality checks of a command. A raw heartbeat is one
small allocation of Lean's kernel. A chamfer or a round of one edge of a block needs about
100,000,000, and the whole program stays near 4 GB with it; a file with several of them reached
6.6 GB in plain `lean`. A part whose features decide by boundaries takes three times that memory
for as many (`maxGrowth`). Lengths from an angle halved a few times need up to 20,000,000. -/
def maxFuel : Nat := 120000000

/-- The longest time that all equality checks of an allowance take together, in milliseconds, also
where the command has more (`cad.timeout`). -/
def maxTime : Nat := 30000

/-- How much the memory of the process may grow during a check before the check is cut, in
kilobytes. The growth is looked at twice a second. -/
def maxGrowth : Nat := 4 * 1024 * 1024

/-- A command-local allowance. Use it only on the task that created it. -/
structure Budget where
  private mk ::
  private first : Nat
  private last : IO.Ref Nat
  private cap : Nat
  private cut : IO.CancelToken
  /-- The time that the checks took, in milliseconds, where they have a limit (`maxTime`). -/
  private spent? : Option (IO.Ref Nat)
  /-- True when a check was cut at `maxTime` or `maxGrowth`. -/
  private over : IO.Ref Bool

/-- Cut the checks of the allowance when `deadline` has passed or `cancel?` is set. Lean's kernel
asks one token, so a task watches both. -/
private partial def Budget.watch (deadline : Nat) (cancel? : Option IO.CancelToken)
    (cut : IO.CancelToken) (done : IO.Ref Bool) : BaseIO Unit := do
  if ← done.get then return
  let canceled ← match cancel? with
    | some tk => tk.isSet
    | none => pure false
  if canceled || (← IO.monoMsNow) ≥ deadline then cut.set
  else
    IO.sleep 20
    Budget.watch deadline cancel? cut done

/-- Do `act` on a thread of its own, with the state of the command. What it adds to that
is dropped. -/
def onThread {α : Type} (act : CoreM α) : CoreM α := do
  let task ← EIO.asTask (prio := .dedicated)
    ((withCurrHeartbeats act).run' (← readThe Core.Context) (← getThe Core.State))
  match ← IO.wait task with
  | .ok r => pure r
  | .error ex => throw ex

/-- Do `act` with an allowance, started before any of the proposed inputs is decoded or quoted. No
check goes on after `deadline`, in milliseconds on the monotonic clock, or when all of them have
taken `maxTime`. Only on a thread of its own (`onThread`): what Lean's kernel did before on the
same thread counts too. -/
def Budget.within {α : Type} (deadline : Nat) (act : Budget → CoreM α) (cap : Nat := maxFuel) :
    CoreM α := do
  let n ← IO.getNumHeartbeats
  let cut ← IO.CancelToken.new
  let done ← IO.mkRef false
  discard <| BaseIO.asTask (prio := .dedicated)
    (Budget.watch deadline (← readThe Core.Context).cancelTk? cut done)
  try act ⟨n, ← IO.mkRef n, min cap maxFuel, cut, some (← IO.mkRef 0), ← IO.mkRef false⟩
  finally done.set true

/-- As `Budget.within`, with no limit of time, for a thread of its own too. -/
def Budget.start (cap : Nat := maxFuel) : CoreM Budget := do
  let n ← IO.getNumHeartbeats
  let cut ← match (← readThe Core.Context).cancelTk? with
    | some tk => pure tk
    | none => IO.CancelToken.new
  return ⟨n, ← IO.mkRef n, min cap maxFuel, cut, none, ← IO.mkRef false⟩

private abbrev Check := ExceptT Failure CoreM

private def fuel (b : Budget) : Check USize := do
  Core.checkInterrupted
  let n ← IO.getNumHeartbeats
  let prev ← b.last.get
  let left := b.cap - (n - b.first)
  if n < prev || left == 0 || left ≥ USize.size then throwThe Failure .budget
  b.last.set n
  -- The kernel has a count of its own for the thread, over all its checks, of only some of the
  -- allocations: a check stopped at 2.7 to 5.3 times its limit in the count that is read here. So
  -- all checks have the same limit. (A limit of zero would be none.)
  return (max 1 (b.cap * 2 / 5)).toUSize

-- Well-founded recursion in leancad's arithmetic on nested radicals has opaque
-- termination evidence. Expose a bounded number of steps, using the very same
-- relation and its original proof at the limit. The argument of f is a proof.
private def unroll {α β : Type} {r : α → α → Prop} (wf : WellFounded r)
    (f : WellFounded r → β) : β :=
  f ⟨Nat.rec (motive := fun _ => ∀ x, Acc r x) wf.apply
    (fun _ ih x => Acc.intro x fun y _ => ih y) 32⟩

private theorem unroll_eq {α β : Type} {r : α → α → Prop} (wf : WellFounded r)
    (f : WellFounded r → β) : f wf = unroll wf f := rfl

private abbrev Expansion := Std.HashMap Name (Option Expr)

private def replaceDefs (e : Expr) (seen : Expansion) : Expr :=
  e.replace fun x => if x.isConst then (seen[x.constName!]? |>.join) else none

-- Only expand definitions of LeanKernel and their dependencies in it. Preserve
-- sharing and leave unrelated definitions untouched. No project declaration is expanded.
private def expand (env : Environment) : Nat → Name → StateM Expansion Unit
  | 0, _ => pure ()
  | n+1, key => do
    if key.getRoot != `LeanKernel || (← get).contains key then return
    let some (.defnInfo info) := env.find? key | return
    unless info.levelParams.isEmpty do return
    let refs := info.value.getUsedConstants
    for ref in refs do expand env n ref
    let seen ← get
    let changed := refs.any fun ref => (seen[ref]? |>.join).isSome
    modify (·.insert key (if changed then some (replaceDefs info.value seen) else none))

-- A candidate proof of exactly the original equality. Its two sides must reduce to e
-- and q in the same kernel environment. The binder stands only for termination evidence.
-- The constants `roots` of e are expanded.
private def angleProof? (env : Environment) (ty e : Expr) (roots : Array Name) :
    Option Expr := do
  guard (e.find? (·.isConstOf ``degrees)).isSome
  let key := `LeanKernel.Surd.addIn._unary._proof_1
  let some wf := env.find? key | none
  guard (wf.type.isAppOfArity ``WellFounded 2)
  let h := mkFVar ⟨`terminationEvidence⟩
  let start : Expansion := ({} : Expansion).insert key (some h)
  let start := start.insert `LeanKernel.Surd.mulOut._unary._proof_1 (some h)
  let (_, seen) := (roots.forM (expand env 64)).run start
  let expanded := e.replace fun x =>
    if x.isConst && roots.contains x.constName! then seen[x.constName!]?.join else none
  guard (expanded != e)
  let f := mkLambda `h .default wf.type (expanded.abstract #[h])
  let #[α, r] := wf.type.getAppArgs | none
  return mkApp5 (mkConst ``unroll_eq) α ty r (mkConst key) f

-- What prints the memory of the process `$0` twice a second, in kilobytes, until that has ended.
private def growthScript : String :=
  "while m=$(/bin/ps -o rss= -p \"$0\"); do echo $m; /bin/sleep 0.5; done"

-- Cut the check of `b` when the memory of this process has grown by `maxGrowth` since the first
-- look. One other process does all looks: starting one copies the tables of all memory that this
-- process has, which is slow in the middle of a check.
private partial def Budget.watchGrowth (b : Budget) (done : IO.Ref Bool) : IO Unit := do
  let child ← IO.Process.spawn {
    cmd := "/bin/sh", args := #["-c", growthScript, toString (← IO.Process.getPID)]
    inheritEnv := false, stdin := .null, stdout := .piped, stderr := .null }
  let rec go (first? : Option Nat) : IO Unit := do
    let some uses := (← child.stdout.getLine).trimAscii.toString.toNat? | return
    if ← done.get then return
    let first := first?.getD uses
    if uses > first + maxGrowth then
      b.over.set true
      b.cut.set
    else go (some first)
  try go none
  finally
    try child.kill catch _ => pure ()
    discard child.wait

-- Cut the check of `b` when `stop` has passed. After its first moments its memory is watched too.
private partial def Budget.guard (b : Budget) (done : IO.Ref Bool) (stop look : Nat)
    (looks : Bool := false) : BaseIO Unit := do
  if ← done.get then return
  let now ← IO.monoMsNow
  if now ≥ stop then
    b.over.set true
    b.cut.set
  else
    let start := !looks && now ≥ look
    if start then discard <| IO.asTask (prio := .dedicated) (b.watchGrowth done)
    IO.sleep 20
    Budget.guard b done stop look (looks || start)

-- Let Lean's kernel do `act`, for no longer than the checks of the allowance have left.
private def timed {α : Type} (b : Budget) (act : Unit → α) : IO α := do
  let some spent := b.spent? | IO.lazyPure act
  let began ← IO.monoMsNow
  let done ← IO.mkRef false
  discard <| BaseIO.asTask (prio := .dedicated)
    (b.guard done (began + (maxTime - (← spent.get))) (began + 300))
  let r ← IO.lazyPure act
  done.set true
  spent.modify (· + ((← IO.monoMsNow) - began))
  return r

private def accepts (b : Budget) (ty e q proof : Expr) (bad : Failure) : Check Bool := do
  let env := (← getEnv).toKernelEnv
  let decl := Declaration.thmDecl {
    name := freshCheckName env, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) ty e q
    value := proof }
  let remaining ← fuel b
  let verdict ← timed b fun _ => env.addDeclCore remaining 4000 decl (some b.cut)
  if let .error .interrupted := verdict then
    -- the command itself was cancelled, or its time is over
    Core.checkInterrupted
    throwThe Failure (if ← b.over.get then .budget else .timeout)
  discard <| fuel b
  match verdict with
  | .error .deterministicTimeout | .error .excessiveMemory | .error .deepRecursion =>
    throwThe Failure .budget
  | .error (.declTypeMismatch ..) => pure false
  | .error _ => throwThe Failure bad
  | .ok _ => pure true

-- Evidence for a closed projection or list step. A singleton supplies its own
-- equality. A list step crosses the iterator's opaque Shrink conversion, so use
-- the library's rules for that operation. Never inspect an opaque body.
private def evidence? (env : Environment) (x : Expr) :
    Option (Level × Expr × Expr × Expr) := do
  guard (!x.hasLooseBVars)
  if let some (α, p, c) := x.app3? ``Subtype.val then
    let .lam _ _ b _ := p | none
    let some (_, .bvar 0, v) := b.eq? | none
    guard (!v.hasLooseBVars)
    let [u] := x.getAppFn.constLevels! | none
    return (u, α, v, mkApp3 (mkConst ``Subtype.property [u]) α p c)
  let some (_, _, _, it) := x.app4? ``Std.Iter.step | none
  let some (β, xs) := it.app2? ``List.iter | none
  let [u] := it.getAppFn.constLevels! | none
  let (name, args) ← match xs.app3? ``List.cons with
    | some (_, y, ys) => some (``List.step_iter_cons, #[β, y, ys])
    | none => if xs.isAppOf ``List.nil then some (``List.step_iter_nil, #[β]) else none
  let some lemma := env.find? name | none
  let mut t := lemma.type.instantiateLevelParams lemma.levelParams [u]
  for arg in args do
    let .forallE _ _ body _ := t | none
    t := body.instantiate1 arg
  let some (α, _, v) := t.eq? | none
  return (u.succ, α, v, mkAppN (mkConst name [u]) args)

-- Expose a projection or step inside a directly named definition. Restrict the
-- search to one layer and eight rewrites. Only a proof of e = q passes accepts.
private def congruence? (env : Environment) (ty e : Expr) : Option Expr := do
  let hasRule (x : Expr) :=
    (x.isAppOfArity ``Subtype.val 3 || x.isAppOfArity ``Std.Iter.step 4) &&
      (evidence? env x).isSome
  let mut term := e.replace fun x => do
    let .const n [] := x | none
    let some (.defnInfo d) := env.find? n | none
    guard (d.levelParams.isEmpty && (d.value.find? hasRule).isSome)
    return d.value
  let mut proof := none
  for _ in [:8] do
    let some x := term.find? hasRule | break
    let (u, α, v, h) ← evidence? env x
    let z := mkFVar ⟨`argument⟩
    let body := term.replace fun a => if a == x then some z else none
    let f := mkLambda `z .default α (body.abstract #[z])
    let step := mkApp6 (mkConst ``congrArg [u, 1]) α ty x v f h
    let next := f.bindingBody!.instantiate1 v
    proof := some (match proof with
      | none => step
      | some prior => mkApp6 (mkConst ``Eq.trans [1]) ty e term next prior step)
    term := next
  proof

private def checkEq (b : Budget) (ty e q : Expr) (bad : Failure) : Check Unit := do
  if e.hasMVar || e.hasFVar || e.hasLooseBVars then throwThe Failure bad
  if ← accepts b ty e q (mkApp2 (mkConst ``Eq.refl [1]) ty q) bad then return
  let step := congruence? (← getEnv) ty e
  discard <| fuel b
  if let some proof := step then
    if ← accepts b ty e q proof bad then return
  let some proof := angleProof? (← getEnv) ty e #[``degrees] | throwThe Failure bad
  if ← accepts b ty e q proof bad then return
  -- A part built from a cosine or sine with a root inside a root computes with it in other
  -- functions of leancad too, which need the same steps. The kernel judges this proof alike.
  if let some proof := angleProof? (← getEnv) ty e e.getUsedConstants then
    if ← accepts b ty e q proof bad then return
  throwThe Failure bad

/-- Data accepted by Lean's kernel for this invocation only. Do not cache this record. -/
structure BoundRequest where
  private mk ::
  /-- The immutable bytes used by the kernel check and sent in this attempt. -/
  bytes : ByteArray
  /-- The decoded inputs for reply validation. -/
  request : Request
  private term : Expr

/-- Check the outgoing bytes against the instantiated term and ordered closed angle arguments.
Use the same budget to check any diagnostic part. A part must be checked against its own term.
The checks add no declarations to the elaborator's environment. `known?` is an earlier result for
the same environment: its recipe is not checked again for the same term. -/
def bindRequest (b : Budget) (build : ByteArray) (depth : Nat) (result : Bool) (e : Expr)
    (angles : Array Expr) (bytes : ByteArray) (known? : Option BoundRequest := none) :
    ExceptT Failure CoreM BoundRequest := do
  if ← b.cut.isSet then
    Core.checkInterrupted
    throwThe Failure .timeout
  discard <| fuel b
  let some r := request? bytes | throwThe Failure .data
  unless r.build == build && depth == r.depth && result == r.result &&
      angles.size == r.angles.size do throwThe Failure .data
  let some (ty, q) := valueQ r | throwThe Failure .data
  -- the same recipe was accepted for the same term by this command
  let known := known?.any fun k => k.term == e && k.request.result == result &&
    recipe? result k.request.value == recipe? result r.value
  unless known do checkEq b ty e q .recipe
  for i in [:angles.size] do
    checkEq b (mkConst ``Rat) angles[i]! (ratQ r.angles[i]!) (.angle i)
  discard <| fuel b
  return ⟨bytes, r, e⟩

/-! ### Bodies -/

/-- The names and the recipes of the bodies of a part, in order. -/
def recipesOf (r : Res Bodies) : Res (List (String × Solid)) :=
  r.map (·.list.map fun x => (x.name, x.solid))

/-- As `bindRequest`, for all bodies of the part `e` (a term of the type `Res Bodies`) at once: ask
Lean's kernel whether their names and recipes are those of `parts`. Each part has its name, the term
of its recipe (`bodyAt`) and the bytes of its request. The bodies of a split are worked out once,
not again for each of them. No two names may be the same, since the name tells which body a term
means. -/
def bindBodies (b : Budget) (build : ByteArray) (depth : Nat) (e : Expr)
    (parts : List (String × Expr × ByteArray)) : ExceptT Failure CoreM (List BoundRequest) := do
  if ← b.cut.isSet then
    Core.checkInterrupted
    throwThe Failure .timeout
  discard <| fuel b
  unless (parts.map (·.1)).eraseDups.length == parts.length do throwThe Failure .data
  let string := mkConst ``String
  let solid := mkConst ``Solid
  let read ← parts.mapM fun (name, term, bytes) => do
    let some r := request? bytes | throwThe Failure .data
    unless r.build == build && depth == r.depth && r.result && r.angles.isEmpty do
      throwThe Failure .data
    let .ok s := r.value | throwThe Failure .data
    return (pairQ string solid (mkStrLit name) (solidQ s), (⟨bytes, r, term⟩ : BoundRequest))
  let why := mkConst ``Refusal
  let list := mkApp (mkConst ``List [0]) (prodQ string solid)
  checkEq b (mkApp2 (mkConst ``Except [0, 0]) why list) (mkApp (mkConst ``recipesOf) e)
    (mkApp3 (mkConst ``Except.ok [0, 0]) why list (listQ (prodQ string solid) (·.1) read)) .recipe
  discard <| fuel b
  return read.map (·.2)

/-! ### Lofts -/

private def legQ : Solid.Leg → Expr
  | .to p => mkApp (mkConst ``Solid.Leg.to) (pairSurdQ p)
  | .arc c ccw p => mkApp3 (mkConst ``Solid.Leg.arc) (pairSurdQ c) (boolQ ccw) (pairSurdQ p)
  | .bend c w p => mkApp3 (mkConst ``Solid.Leg.bend) (pairSurdQ c) (surdQ w) (pairSurdQ p)

private def matchingQ : Loft.Matching → Expr
  | .leastTwist => mkConst ``Loft.Matching.leastTwist
  | .byDirection => mkConst ``Loft.Matching.byDirection
  | .inOrder => mkConst ``Loft.Matching.inOrder
  | .starting l =>
    mkApp (mkConst ``Loft.Matching.starting) (listQ (mkConst ``Nat) mkRawNatLit l)
  | .byHand l =>
    let r := mkConst ``Rat
    mkApp (mkConst ``Loft.Matching.byHand) (listQ (mkApp (mkConst ``List [0]) r) (listQ r ratQ) l)

private def endQ : Loft.End → Expr
  | .free => mkConst ``Loft.End.free
  | .square h => mkApp (mkConst ``Loft.End.square) (ratQ h)
  | .leaning a h => mkApp2 (mkConst ``Loft.End.leaning) (ratQ a) (ratQ h)

private def tiltQ (t : Option Loft.Tilt) : Expr :=
  let ty := mkConst ``Loft.Tilt
  match t with
  | none => mkApp (mkConst ``Option.none [0]) ty
  | some t => mkApp2 (mkConst ``Option.some [0]) ty <|
    mkApp3 (mkConst ``Loft.Tilt.mk) (ratQ t.degrees) (pairSurdQ t.axis) (pairSurdQ t.about)

private def markQ : Exactness → Expr
  | .exact => mkConst ``Exactness.exact
  | .rounded => mkConst ``Exactness.rounded
  | .approximate => mkConst ``Exactness.approximate

private def loftQ (r : LoftRecipe) : Expr :=
  let leg := mkConst ``Solid.Leg
  let outline := fun (s : Loft.Outline) =>
    mkApp5 (mkConst ``Loft.Outline.mk) (pairSurdQ s.start) (listQ leg legQ s.legs) (ratQ s.height)
      (tiltQ s.tilt) (markQ s.mark)
  mkApp5 (mkConst ``LoftRecipe.mk) (listQ (mkConst ``Loft.Outline) outline r.outlines)
    (mkConst (if r.skin == .straight then ``Loft.Skin.straight else ``Loft.Skin.smooth))
    (matchingQ r.matching) (endQ r.below) (endQ r.above)

/-- The type of a call of `LeanKernel.Loft.through`. -/
def loftType : Expr :=
  mkApp2 (mkConst ``Except [0, 0]) (mkConst ``Refusal) (mkConst ``Loft)

/-- As `BoundRequest`, for a loft. -/
structure BoundLoft where
  private mk ::
  /-- The immutable bytes used by the kernel check and sent in this attempt. -/
  bytes : ByteArray
  /-- The decoded inputs for reply validation. -/
  request : LoftRequest

/-- Ask Lean's kernel whether the term `e` is the call `call` of `LeanKernel.Loft.through`, and
whether the arguments of that are those in `bytes`. Two calls can be equal by definition where their
arguments are not: `LeanKernel.Loft.through` does not use the marks of the outlines, and the word
for the bounds rests on them (`LoftRecipe.standing`). -/
def bindLoft (b : Budget) (build : ByteArray) (e call : Expr) (bytes : ByteArray) :
    ExceptT Failure CoreM BoundLoft := do
  if ← b.cut.isSet then
    Core.checkInterrupted
    throwThe Failure .timeout
  let some r := loftRequest? bytes | throwThe Failure .data
  unless r.build == build do throwThe Failure .data
  unless call.isAppOfArity ``Loft.through 5 do throwThe Failure .data
  checkEq b loftType e call .recipe
  checkEq b (mkConst ``LoftRecipe) (mkAppN (mkConst ``LoftRecipe.mk) call.getAppArgs)
    (loftQ r.recipe) .recipe
  discard <| fuel b
  return ⟨bytes, r⟩

end CadView.Cad.Measure
