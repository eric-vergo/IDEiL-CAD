/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.Support.Timing

/-!
# The units of a test main: shards and the timing stage

A test main whose body is written `units% do …` (the stub suite's `main` in `LeanTests/Gui.lean`)
treats every top-level line of the form `f … ck …` or `f … r …` (a test module's checks called
with the check callback `ck` or the result counter `r`) as a *unit*, numbered in the order of the
lines; every other line (the set-up, the totals) runs as written. A new test module's line is a
unit without anyone listing it. What runs is picked by the environment:

* nothing set: every unit, in order, when the program is started with `--all`
  (`lake exe ideil-gui-test --all`; without it a test program starts nothing,
  `LeanTests/Support/Args.lean`).
* `IDEIL_TEST_SHARD=k/n` (`1 ≤ k ≤ n`): the units numbered `i` with `i % n = k - 1`, except the
  timing units. With `IDEIL_TEST_CLAIMS=<folder>` as well, the shards share out the units as they
  go instead: each untimed unit runs in the shard that first makes the folder's entry `<i>`, so the
  shards of `scripts/qa.sh` together run every untimed unit once whatever each one costs. They take
  the units in the order of their cost in `IDEIL_TEST_COSTS=<file>` (an earlier run's unit lines,
  below; the most expensive first, units the file does not name before all others), and each ends
  with `units: <c> claimed here of <u> untimed` on stdout. A claim records its shard
  (`<i>/by`, `k/n`); with `IDEIL_TEST_RERUN` set a shard claims nothing and runs again exactly the
  units it claimed (the retry of `scripts/qa.sh`).
* `IDEIL_TEST_SHARD=timing`: the timing units alone, one after the other, each under the
  machine-wide timing lock (`acquireTimingLock`; when other runs keep it more than
  `IDEIL_TIMING_LOCK_WAIT` seconds in all, default 120, the rest measure without it). A timing
  unit is one whose function's last name component contains `timing` (`PixelChromeBase.timing`,
  `ThDesigner.runTiming`): its checks bound a measured time. When one of its checks fails while
  the 1-minute load average is above `IDEIL_TIMING_MAX_LOAD` (default: the core count), or
  without the lock, the unit runs once more; when it then still fails so, each failed check prints
  `NOT COMPARABLE: <name> (<why>)` on stderr and counts as not comparable instead of failed
  (`notComparable`); a failure at or below that load under the lock is a failure.
* `IDEIL_TEST_UNITS=a,b,…`: the units whose function is named `a`, `b`, … (the whole name or its
  last two components, `PixelChromeBase.timing`), timing units included. A name that matches no
  unit is a failed check (`FAIL: IDEIL_TEST_UNITS names no unit: <name>`), so a selector
  naming a function that is not a unit cannot pass with no checks.

A timing unit runs under the timing stage's rule (the lock, the retry, the not-comparable verdict
above the load limit) whatever picked it: the timing stage, `IDEIL_TEST_UNITS`, or a run of every
unit.

A unit that throws is one failed check (`guardUnit`, printed `FAIL: unit <name> ended with an
error`), which the main adds to its failed count (`unitErrors`); the units after it still run, so
one failing unit never ends a shard.

`IDEIL_TEST_UNIT_TIMES` (any value) prints one line per unit run on stdout:
`unit <TAB> <number> <TAB> <name> <TAB> <milliseconds> <TAB> <checks>`.
-/

namespace LeanTests.Support

/-- The checks counted so far by `count` and `countPair` (a unit's count is the difference). -/
initialize checksSeen : IO.Ref Nat ← IO.mkRef 0

/-- One check held back while a timing unit runs: its name, whether it held, and what counting it
does (`count`'s ordinary work). -/
structure Held where
  /-- The check's name. -/
  name : String
  /-- Whether it held. -/
  ok : Bool
  /-- Count it as `count` would have. -/
  replay : IO Unit

/-- While a timing unit runs in the timing stage: the checks it made so far, held back. -/
initialize holding : IO.Ref (Option (Array Held)) ← IO.mkRef none

/-- Whether a function name is a timing unit's: its last component contains `timing`. -/
def isTimingUnit (name : String) : Bool :=
  let last := ((name.splitOn ".").getLast?.getD name).toLower
  (last.splitOn "timing").length > 1

/-- What the environment picks: a shard `(k, n)` (`k` from 0), the timing stage, a list of names,
or everything. -/
inductive UnitPick where
  /-- Every unit (nothing set). -/
  | all
  /-- Shard `k` of `n` (`k` from 0): the untimed units numbered `k` modulo `n`. -/
  | shard (k n : Nat)
  /-- The timing units alone, under the timing lock. -/
  | timing
  /-- The units with these names. -/
  | names (ns : List String)
  deriving Repr, BEq

/-- `IDEIL_TEST_SHARD` and `IDEIL_TEST_UNITS` read; a malformed shard is an error (a gate must not
run nothing and pass). -/
def unitPick : IO UnitPick := do
  if let some s ← IO.getEnv "IDEIL_TEST_SHARD" then
    if s == "timing" then return .timing
    match s.splitOn "/" with
    | [a, b] =>
      match a.toNat?, b.toNat? with
      | some k, some n => if 1 ≤ k && k ≤ n then return .shard (k - 1) n
      | _, _ => pure ()
    | _ => pure ()
    throw (IO.userError s!"IDEIL_TEST_SHARD={s}: want k/n with 1 ≤ k ≤ n, or timing")
  if let some s ← IO.getEnv "IDEIL_TEST_UNITS" then
    return .names ((s.splitOn ",").filter (!·.isEmpty))
  return .all

/-- Whether unit `i` named `name` runs under `p`. -/
def UnitPick.runs (p : UnitPick) (name : String) (i : Nat) : Bool :=
  match p with
  | .all => true
  | .shard k n => !isTimingUnit name && i % n == k
  | .timing => isTimingUnit name
  | .names ns =>
    let parts := name.splitOn "."
    let short := ".".intercalate (parts.drop (parts.length - 2))
    ns.contains name || ns.contains short

/-- Run `act` holding its checks back; the held checks. When `act` throws, the checks it made are
counted as they are and the error goes on. -/
def holdChecks (act : IO Unit) : IO (Array Held) := do
  holding.set (some #[])
  let res ← act.toBaseIO
  let hs := (← holding.get).getD #[]
  holding.set none
  match res with
  | .ok () => return hs
  | .error e =>
    for h in hs do h.replay
    throw e

/-- The half-second tries the timing stage has left for waiting on the timing lock
(`IDEIL_TIMING_LOCK_WAIT` seconds in all, default 120): once they are spent, the units measure
without it. -/
initialize lockTriesLeft : IO.Ref (Option Nat) ← IO.mkRef none

/-- The load an attempt ran under: the larger of the 1-minute load averages read before and after
it. The average follows the machine's work with a delay of about a minute, so a burst of load that
ends during the attempt shows only in the reading before it, and one that starts during it only in
the reading after it. -/
def attemptLoad (before after : Float) : Float := max before after

/-- `act` with the load it ran under (`attemptLoad` of the readings of `sample` before and after
it). -/
def sampledAround {α : Type} (sample : IO Float) (act : IO α) : IO (α × Float) := do
  let before ← sample
  let a ← act
  let after ← sample
  return (a, attemptLoad before after)

/-- True if the failures of an attempt are not comparable: it ran under a load above `maxLoad`
(`attemptLoad`), or without the timing lock. -/
def unfairAttempt (load maxLoad : Float) (locked : Bool) : Bool := load > maxLoad || !locked

/-- One attempt at a timing unit: under the timing lock when it can be had within the tries left
(else without it, `timingLockHeld` set so the unit's own lock calls do not wait either), its checks
held back; the checks, the load it ran under (`sampledAround`: the larger of the readings before
and after it), and whether it held the lock. -/
def timingAttempt (name : String) (act : IO Unit) : IO (Array Held × Float × Bool) := do
  let left ← match ← lockTriesLeft.get with
    | some n => pure n
    | none => pure ((((← IO.getEnv "IDEIL_TIMING_LOCK_WAIT").bind String.toNat?).getD 120) * 2)
  let t0 ← IO.monoMsNow
  let locked ← acquireTimingLock s!"timing unit {name} (ideil-gui-test)" (max left 1)
  let spent := ((← IO.monoMsNow) - t0) / 500
  lockTriesLeft.set (some (left - min left spent))
  if !locked then IO.eprintln s!"timing lock busy: {name} measured without it"
  timingLockHeld.set true
  try
    let (hs, load) ← sampledAround loadAvg (holdChecks act)
    return (hs, load, locked)
  finally
    timingLockHeld.set false
    if locked then releaseTimingLock

/-- The load limit the running timing unit asked for (`capTimingLoad`), for this run of it only. -/
initialize unitLoadCap : IO.Ref (Option Float) ← IO.mkRef none

/-- Called by a timing unit whose times a lower load than the stage's limit already distorts (a
step of a few milliseconds on a machine whose efficiency cores take work at moderate load): its
failed checks measured above `load` are reported not comparable, as above the stage's limit. -/
def capTimingLoad (load : Float) : IO Unit := unitLoadCap.set (some load)

/-- A timing unit in the timing stage (`timingAttempt`): once more when a check failed above the
load limit (the stage's, or the lower one the unit asked for with `capTimingLoad`) or without the
lock, then its checks counted, or the failed ones reported not comparable when it failed again
so. -/
def runTimingUnit (name : String) (act : IO Unit) : IO Unit := do
  unitLoadCap.set none
  let first ← timingAttempt name act
  let stage ← timingMaxLoad
  let maxLoad := match ← unitLoadCap.get with
    | some c => min stage c
    | none => stage
  unitLoadCap.set none
  let unfair (r : Array Held × Float × Bool) := unfairAttempt r.2.1 maxLoad r.2.2
  let (hs, load, locked) ← if first.1.any (!·.ok) && unfair first then timingAttempt name act
    else pure first
  for h in hs do
    if h.ok || !unfair (hs, load, locked) then h.replay
    else
      let why := if locked then s!"load {load} > {maxLoad}" else "timing lock busy"
      IO.eprintln s!"NOT COMPARABLE: {h.name} ({why})"
      notComparable.modify (· + 1)

/-- The units that ended with an error instead of returning: each is one failed check, which a
test main adds to its failed count. -/
initialize unitErrors : IO.Ref Nat ← IO.mkRef 0

/-- Run unit `name`'s checks; when they throw, the error is one failed check: counted in
`unitErrors` and given to `report` as `FAIL: unit <name> ended with an error` with the error on the
next line (on stderr by default), and nothing is thrown on. -/
def guardUnit (name : String) (act : IO Unit) (report : String → IO Unit := IO.eprintln) :
    IO Unit := do
  try act catch e =>
    unitErrors.modify (· + 1)
    report s!"FAIL: unit {name} ended with an error\n  {e}"

/-- Process-wide settings that a unit may change only for its own duration, each with a reading of
its value (`kept`): a test main registers them as it sets them up (`LeanTests.Support.Check`). -/
initialize keptState : IO.Ref (Array (String × IO String)) ← IO.mkRef #[]

/-- Register a process-wide setting `name`, read by `read`, that every unit must leave as it found
it (`runUnitNow`); a name registered already is kept once. -/
def kept (name : String) (read : IO String) : IO Unit :=
  keptState.modify fun ps => if ps.any (·.1 == name) then ps else ps.push (name, read)

/-- Run `act`, then report each setting of `keptState` that it left changed as one failed check
(counted in `unitErrors`, printed `FAIL: unit <name> left <setting> changed`). Such a unit makes
the units after it depend on running after it, which a run of one unit alone or a shard would not
show. -/
def keepState (name : String) (act : IO Unit) (report : String → IO Unit := IO.eprintln) :
    IO Unit := do
  let probes ← keptState.get
  let before ← probes.mapM (·.2)
  act
  for ((setting, read), old) in probes.zip before do
    let now ← read
    if now != old then
      unitErrors.modify (· + 1)
      report s!"FAIL: unit {name} left {setting} changed\n  {old} → {now}"

/-- Run unit `i` now, with its time when `IDEIL_TEST_UNIT_TIMES` is set. A timing unit runs under
the timing stage's rule (`runTimingUnit`) however it was picked: in the timing stage, by name, or
in a run of every unit (the test binary run directly), so a failure above the load limit is
reported not comparable there too. A unit that throws is one failed check (`guardUnit`) and the
units after it run: one failing unit never ends a shard. A unit that leaves a setting of
`keptState` changed is one failed check too (`keepState`). -/
def runUnitNow (p : UnitPick) (name : String) (i : Nat) (act : IO Unit) : IO Unit := do
  let c0 ← checksSeen.get
  let t0 ← IO.monoMsNow
  keepState name <|
    guardUnit name (if p == .timing || isTimingUnit name then runTimingUnit name act else act)
  if (← IO.getEnv "IDEIL_TEST_UNIT_TIMES").isSome then
    IO.println s!"unit\t{i}\t{name}\t{(← IO.monoMsNow) - t0}\t{(← checksSeen.get) - c0}"

/-- The names of `IDEIL_TEST_UNITS` that matched a unit so far (`checkUnitsNamed`). -/
initialize unitsNamed : IO.Ref (List String) ← IO.mkRef []

/-- The untimed units a shard with a claims folder has seen, in order, to share out at the end
(`runQueued`): name, number, checks. -/
initialize queued : IO.Ref (Array (String × Nat × IO Unit)) ← IO.mkRef #[]

/-- The claims folder of the shards (`IDEIL_TEST_CLAIMS`), when the environment names one with a
shard. -/
def claimsDir? (p : UnitPick) : IO (Option System.FilePath) := do
  match p with
  | .shard .. => return (← IO.getEnv "IDEIL_TEST_CLAIMS").filter (!·.isEmpty) |>.map (⟨·⟩)
  | _ => return none

/-- Run test unit `i` (its function's name `name`) when the environment picks it
(`IDEIL_TEST_SHARD`, `IDEIL_TEST_UNITS`); a shard with a claims folder queues it for `runQueued`
instead. -/
def testUnit (name : String) (i : Nat) (act : IO Unit) : IO Unit := do
  let p ← unitPick
  if (← claimsDir? p).isSome then
    if !isTimingUnit name then queued.modify (·.push (name, i, act))
    return
  if p.runs name i then
    if let .names ns := p then
      unitsNamed.modify fun m => m ++ ns.filter fun n => UnitPick.runs (.names [n]) name i
    runUnitNow p name i act

/-- After the last unit: under `IDEIL_TEST_UNITS`, each name that matched no unit is one failed
check (counted in `unitErrors`, printed `FAIL: IDEIL_TEST_UNITS names no unit: <name>`). -/
def checkUnitsNamed : IO Unit := do
  let .names ns ← unitPick | return
  let seen ← unitsNamed.get
  for n in ns do
    unless seen.contains n do
      unitErrors.modify (· + 1)
      IO.eprintln s!"FAIL: IDEIL_TEST_UNITS names no unit: {n}"

/-- The costs (ms) of an earlier run's unit lines (`unit <TAB> i <TAB> name <TAB> ms <TAB> …`), by
name, the largest when a name has several; empty when the file cannot be read. -/
def readCosts (f : System.FilePath) : IO (List (String × Nat)) := do
  let text ← try IO.FS.readFile f catch _ => pure ""
  let mut out : List (String × Nat) := []
  for l in text.splitOn "\n" do
    match l.splitOn "\t" with
    | "unit" :: _ :: name :: ms :: _ =>
      let c := ms.toNat?.getD 0
      out := (name, max c ((out.lookup name).getD 0)) :: out.filter (·.1 != name)
    | _ => pure ()
  return out

/-- After the last unit line: the names of `IDEIL_TEST_UNITS` checked (`checkUnitsNamed`); a shard
with a claims folder then runs the queued units, the most expensive first by `IDEIL_TEST_COSTS`
(the unknown ones before all), each when this shard claims it. -/
def runQueued : IO Unit := do
  let p ← unitPick
  checkUnitsNamed
  let some dir ← claimsDir? p | return
  IO.FS.createDirAll dir
  let costs ← match ← IO.getEnv "IDEIL_TEST_COSTS" with
    | some f => readCosts f
    | none => pure []
  let key (u : String × Nat × IO Unit) : Nat :=
    match costs.lookup u.1 with | some c => c + 1 | none => 1000000000
  let qs ← queued.get
  let order := qs.qsort fun a b => key a > key b || (key a == key b && a.2.1 < b.2.1)
  let me := match p with | .shard k n => s!"{k + 1}/{n}" | _ => ""
  let rerun := (← IO.getEnv "IDEIL_TEST_RERUN").isSome
  let mut mine := 0
  for (name, i, act) in order do
    let claimed ← if rerun then
        (try pure ((← IO.FS.readFile (dir / toString i / "by")).trimAscii.toString == me)
         catch _ => pure false)
      else do
        let got ← try IO.FS.createDir (dir / toString i); pure true catch _ => pure false
        if got then IO.FS.writeFile (dir / toString i / "by") me
        pure got
    if claimed then
      mine := mine + 1
      runUnitNow p name i act
  IO.println s!"units: {mine} claimed here of {qs.size} untimed"

/-- A latency check outside the timing stage (a suite without timing units, such as the engine
suite, whose bound is on a round trip between processes): it counts as `check` would, except that
a failure while the 1-minute load average is above `timingMaxLoad` prints
`NOT COMPARABLE: <name> (load <l> > <max>)` on stderr and counts as not comparable instead of
failed, as the timing stage reports a timing unit's failure. The check's own condition is unchanged:
the functional half of such a property belongs in a check of its own, with a wait that does not
measure the machine. -/
def loadBoundCheck (check : String → Bool → String → IO Unit) (name : String) (ok : Bool)
    (detail : String) : IO Unit := do
  if ok then return ← check name ok detail
  let load ← loadAvg
  let maxLoad ← timingMaxLoad
  if load > maxLoad then
    IO.eprintln s!"NOT COMPARABLE: {name} (load {load} > {maxLoad}; {detail})"
    notComparable.modify (· + 1)
  else check name ok detail

/-- `, <n> not comparable` when timing checks were reported not comparable, else `""` (for a test
main's totals line). -/
def notComparableNote : IO String := do
  let n ← notComparable.get
  return if n == 0 then "" else s!", {n} not comparable"

/-- `units% do …`: a `do` block whose top-level lines `f … ck …` / `f … r …` are test units
(`testUnit`), numbered in order, with `runQueued` after the last of them; the module docstring
says what runs. `units% [names] do …` also binds the array of unit names in that order. -/
syntax (name := unitsDo) "units% " ("[" ident "]")? "do " doSeq : term

/-- Whether a `do` element is a unit's line: `f a₁ … aₙ` with `f` a name and some `aᵢ` the
identifier `ck` or `r`; the name of `f`. -/
def unitLine? (e : Lean.Syntax) : Option Lean.Name :=
  if e.getKind != `Lean.Parser.Term.doExpr then none else
  let t := e[0]
  if t.getKind != `Lean.Parser.Term.app || !t[0].isIdent then none else
  if t[1].getArgs.any fun a => a.isIdent && (a.getId == `ck || a.getId == `r) then
    some t[0].getId
  else none

macro_rules
  | `(units% $[[$id]]? do $seq) => do
    let s := seq.raw
    let itemsIx := if s.getKind == `Lean.Parser.Term.doSeqBracketed then 1 else 0
    let items := s[itemsIx].getArgs
    let mut out : Array Lean.Syntax := #[]
    let mut names : Array (Lean.TSyntax `term) := #[]
    let mut last : Option Nat := none
    for j in [0:items.size] do
      if (unitLine? items[j]![0]).isSome then last := some j
    for j in [0:items.size] do
      let item := items[j]!
      if let some f := unitLine? item[0] then
        let t : Lean.TSyntax `term := ⟨item[0][0]⟩
        let e ← `(doElem| LeanTests.Support.testUnit $(Lean.Syntax.mkStrLit f.toString)
          $(Lean.Syntax.mkNumLit (toString names.size)) $t)
        out := out.push (item.setArg 0 e)
        names := names.push (← `($(Lean.Syntax.mkStrLit f.toString)))
        if last == some j then
          let q ← `(doElem| LeanTests.Support.runQueued)
          out := out.push ((item.setArg 0 q).setArg 1 Lean.mkNullNode)
      else
        out := out.push item
    let seq' : Lean.TSyntax `Lean.Parser.Term.doSeq := ⟨s.setArg itemsIx (s[itemsIx].setArgs out)⟩
    if let some id := id then return ← `(let $id : Array String := #[$names,*]; do $seq')
    `(do $seq')

end LeanTests.Support
