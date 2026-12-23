/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.Fuzz.Runner
import LeanTests.Fuzz.Text
import LeanTests.Fuzz.Term
import LeanTests.Fuzz.Net
import LeanTests.Fuzz.Project
import LeanTests.Fuzz.Streams
import LeanTests.Fuzz.Regex
import LeanTests.Fuzz.Wheel
import LeanTests.Fuzz.EditCaches
import LeanTests.Fuzz.Statements
import LeanTests.Fuzz.Extreme
import LeanTests.Fuzz.Theme
import LeanTests.Fuzz.Manifest
import LeanTests.Fuzz.LakefileToml
import LeanTests.Fuzz.CadScene
import LeanTests.Fuzz.Ndof
import LeanTests.Support.Args

/-!
# `ideil-fuzz`: random inputs for IDEiL's parsers

The `fuzz` stage of `scripts/qa.sh` runs it at a fixed seed and count; `scripts/fuzz-long.sh`
runs it at random seeds for a while (`--long`). The harness and the targets are in
`LeanTests/Fuzz/`.

```
ideil-fuzz [--seed N] [--count N] [--scale N] [--target a,b] [--cases DIR] [--found DIR]
           [--no-write] [--no-replay] [--no-selftest] [--no-extreme] [--long SECONDS]
           [--list] [--all]
```

A run replays the stored cases (`tests/fixtures/fuzz`, or `--cases`), checks the harness on its
planted bugs (`--no-selftest` skips that), then runs every target (or those of `--target`) on
`--count` inputs (2000; scaled by the target's weight) from `--seed` (7); a failure is shrunk
and written under `--found` (the cases folder) unless `--no-write`. `--long S` repeats the
targets with fresh random seeds, inputs four times as long (or `--scale`), until `S` seconds have
passed, and prints every seed it used. The last line is `FUZZ PASS …` or `FUZZ FAIL …`; the exit
code is 0 or 1 (2 for a bad argument). `--all` stands for a run with every default; a start without
an argument is refused.
-/

open LeanTests.Fuzz

/-- What the fuzz program can be asked for. Its options can stand together (`parseArgs`). -/
def program : LeanTests.Support.Program where
  name := "ideil-fuzz"
  opts := [
    ⟨"--list", "the targets, a line on each; no input runs"⟩,
    ⟨"--target A,B", "these targets alone"⟩,
    ⟨"--long SECONDS", "random seeds until SECONDS have passed"⟩,
    ⟨"--seed N", "the seed (7)"⟩,
    ⟨"--count N", "the inputs of a target (2000)"⟩,
    ⟨"--scale N", "the size of the inputs"⟩,
    ⟨"--cases DIR", "the folder of the stored cases"⟩,
    ⟨"--found DIR", "the folder for inputs that fail"⟩,
    ⟨"--no-write", "no input that fails is written"⟩,
    ⟨"--no-replay", "without the stored cases"⟩,
    ⟨"--no-selftest", "without the self-test"⟩,
    ⟨"--no-extreme", "without the extreme inputs"⟩
  ]

/-- Every target, in the order they run. -/
def allTargets : List Target := Text.targets ++ Term.targets ++ Net.targets ++
  Project.targets ++ Streams.targets ++ Regex.targets ++ Wheel.targets ++ EditCaches.targets ++
  Statements.targets ++ Theme.targets ++ Manifest.targets ++ LakefileToml.targets ++
  CadScene.targets ++ Ndof.targets

/-- The options of a run. -/
structure Opts where
  /-- The run's seed, count, scale and found folder. -/
  cfg : RunCfg := {}
  /-- Only these targets (all when empty). -/
  only : List String := []
  /-- The stored cases. -/
  cases : System.FilePath := "tests/fixtures/fuzz"
  /-- Whether `--found` was given (else found inputs go to the cases folder). -/
  foundSet : Bool := false
  /-- Replay the stored cases. -/
  replay : Bool := true
  /-- Run the self-test. -/
  selftest : Bool := true
  /-- `--long`: seconds of random seeds. -/
  long? : Option Nat := none
  /-- `--list`: print the targets and stop. -/
  list : Bool := false
  /-- Run the extreme inputs (not with `--target`). -/
  extreme : Bool := true

/-- The options of `args`, or what is wrong with them. -/
def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--seed" :: v :: r, o => num v fun n => parseArgs r { o with cfg.seed := n }
  | "--count" :: v :: r, o => num v fun n => parseArgs r { o with cfg.count := n }
  | "--scale" :: v :: r, o => num v fun n => parseArgs r { o with cfg.scale := max n 1 }
  | "--long" :: v :: r, o => num v fun n => parseArgs r { o with long? := some n }
  | "--target" :: v :: r, o => parseArgs r { o with only := v.splitOn "," }
  | "--cases" :: v :: r, o => parseArgs r { o with cases := v }
  | "--found" :: v :: r, o => parseArgs r { o with cfg.found := v, foundSet := true }
  | "--no-write" :: r, o => parseArgs r { o with cfg.write := false }
  | "--no-replay" :: r, o => parseArgs r { o with replay := false }
  | "--no-selftest" :: r, o => parseArgs r { o with selftest := false }
  | "--no-extreme" :: r, o => parseArgs r { o with extreme := false }
  | "--all" :: r, o => parseArgs r o
  | "--list" :: r, o => parseArgs r { o with list := true }
  | a :: _, _ => .error s!"unknown argument {a}"
where
  /-- `v` as a number, passed on. -/
  num (v : String) (k : Nat → Except String Opts) : Except String Opts :=
    match v.toNat? with
    | some n => k n
    | none => .error s!"not a number: {v}"

/-- Run `targets` once with `cfg`; the number of failed targets. -/
def runAll (cfg : RunCfg) (targets : List Target) : IO (Nat × Nat) := do
  let mut failed := 0
  let mut inputs := 0
  for t in targets do
    let o ← runTarget cfg t
    inputs := inputs + o.inputs
    if o.failure.isSome || o.reachFail.isSome then failed := failed + 1
  return (failed, inputs)

/-- Replay, self-test, then the targets once (or for `--long` seconds); see the module docstring. -/
def main (args : List String) : IO UInt32 := do
  if args.head? == some "--help" then
    IO.println program.help
    return 0
  if args.isEmpty then return ← program.refuse "nothing is selected"
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => return ← program.refuse e
  let o := if o.foundSet then o else { o with cfg.found := o.cases }
  if o.list then
    for t in allTargets do IO.println s!"{t.name}: {t.doc}"
    return 0
  let unknown := o.only.filter fun n => !allTargets.any (·.name == n)
  if !unknown.isEmpty then
    IO.eprintln s!"ideil-fuzz: no target {unknown}"; return 2
  let targets := if o.only.isEmpty then allTargets else allTargets.filter (o.only.contains ·.name)
  let t0 ← IO.monoMsNow
  let mut failed := 0
  let mut summary : List String := []
  if o.replay then
    let r ← replay o.cases allTargets o.only
    IO.println s!"replay: {r.cases} cases, {r.failed} failed, {r.open_} open"
    failed := failed + r.failed
    summary := summary ++ [s!"{r.cases} cases replayed", s!"{r.open_} open"]
  if o.selftest then
    let scratch ← IO.FS.createTempDir
    let f ← selftest scratch
    Ideil.Rt.IO.removeAll scratch
    failed := failed + f
    summary := summary ++ [if f == 0 then "selftest ok" else s!"selftest {f} failed"]
  if o.extreme && o.only.isEmpty then
    let f ← Extreme.run
    failed := failed + f
    summary := summary ++ [if f == 0 then "extremes ok" else s!"extremes {f} failed"]
  match o.long? with
  | none =>
    let (f, n) ← runAll o.cfg targets
    failed := failed + f
    summary := summary ++ [s!"{targets.length} targets", s!"{n} inputs", s!"seed {o.cfg.seed}"]
  | some secs =>
    let scale := if o.cfg.scale == 1 then 4 else o.cfg.scale
    let mut rounds := 0
    let mut n := 0
    while (← IO.monoMsNow) - t0 < secs * 1000 do
      let seed := (← IO.getRandomBytes 4).foldl (fun a x => a * 256 + x.toNat) 0
      IO.println s!"== round {rounds + 1}, seed {seed}, scale {scale}"
      let (f, k) ← runAll { o.cfg with seed, scale } targets
      failed := failed + f
      n := n + k
      rounds := rounds + 1
    summary := summary ++ [s!"{rounds} rounds", s!"{n} inputs"]
  let ms := (← IO.monoMsNow) - t0
  let verdict := if failed == 0 then "FUZZ PASS" else s!"FUZZ FAIL ({failed} failed)"
  IO.println s!"{verdict}: {", ".intercalate summary}, {ms} ms"
  return if failed == 0 then 0 else 1
