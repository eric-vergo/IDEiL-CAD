/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# The plants of the clock rule's self-test

Ways around the clock rule (`LeanTests/Reach/Clocks.lean`), as text: `ideil-reach clocks-selftest`
compiles each into a module of its own in a scratch folder, against the built tree, treats each
module as a test module, and requires every planted finding (`expected`) to be reported and the
control module (`ClockPlantControl`) to give no finding. The plants are never part of the real
suite: they exist only as these strings and in the scratch folder.

Among them are the routes a check over source text cannot see: a private constant of the support
module named by its mangled name in an `elab`, code elaborated from a string literal, a clock read
inside an interpolated string, a clock through a macro or through a name bound to it, and a sleep
in a task as a timer. Others are found only by the reachability of a clock: the toolchain's
wrappers whose names do not say `now` or `sleep` (`Timestamp.since`, `getHighResolutionTime`,
`getUpTime`, `Sleep.mk` and `wait`), a wait of the product whose result is no number, the native
view's event times, a private declaration, an instance that Lean names, and a race of a spinning
task against the work (`IO.hasFinished`, `IO.waitAny`). A module of `native-allow.txt` may hold no
native code over any type. A row of `clock-allow.txt` records its declaration's references: a
second clock read in a declaration whose row records one is reported.
-/

namespace LeanTests.Reach.ClockPlants

/-- The modules of the plants and of the control, each with its source. -/
def modules : Array (String × String) := #[
  ("ClockPlantPrivate", r#"
import Lean
import LeanTests.Support.Timing

open Lean Elab Term in
/-- A private constant of the support module, named by its mangled name. -/
elab "peekNs" : term => do
  return mkConst (Name.mkNum `_private.LeanTests.Support.Timing 0 ++ `LeanTests.Support.Span.ns)

open LeanTests.Support

/-- A Bool that depends on a measured time. -/
def leakFast : IO Bool := do
  let (_, s) ← timeOf (pure ())
  let ns : Nat := (peekNs) s
  return ns < 1000000
"#),
  ("ClockPlantText", r#"
import Lean
import LeanTests.Support.Timing

open Lean Elab Command in
/-- Elaborates the command in the string `s` (a text rule sees no code in a string). -/
elab "run_text " s:str : command => do
  match Parser.runParserCategory (← getEnv) `command s.getString with
  | .ok stx => elabCommand stx
  | .error e => throwError e

run_text "unsafe def peekU (x : LeanTests.Support.Span) : Nat := unsafeCast x"
run_text "@[implemented_by peekU] opaque peekS (x : LeanTests.Support.Span) : Nat"
"#),
  ("ClockPlantNative", r#"
import Lean
import LeanTests.Support.Timing

/-- A C function bound under a name of the test. -/
@[extern "lean_nat_add"] opaque bound (s : LeanTests.Support.Span) : Nat

/-- A safe declaration with a hand-written twin, which the compiler takes in its place. -/
def twin (_s : LeanTests.Support.Span) : Nat := 0
/-- The twin. -/
unsafe def twin._unsafe_rec (s : LeanTests.Support.Span) : Nat := unsafeCast s

/-- Two functions, one replaced by the other when compiled. -/
def f (n : Nat) : Nat := n
/-- The replacement. -/
def g (n : Nat) : Nat := n
/-- The replacement's proof. -/
@[csimp] theorem f_eq_g : @f = @g := rfl

/-- An evaluation of a constant by its name. -/
unsafe def evalIt (env : Lean.Environment) : Except String Nat :=
  env.evalConst Nat {} `x
"#),
  ("ClockPlantInstance", r#"
import LeanTests.Support.Timing

open LeanTests.Support

/-- An instance that decides nothing about a span (still refused). -/
instance spanEq : BEq Span := ⟨fun _ _ => true⟩

section
/-- A local instance. -/
local instance noteHash : Hashable Note := ⟨fun _ => 0⟩
end
"#),
  ("ClockPlantClocks", r#"
import Ideil.Rt.IO
import Ideil.Project.Recovery
import Std.Time
import Std.Internal.UV.System
import Std.Internal.UV.Timer

/-- A clock behind a name. -/
def aliased : IO Nat := do
  let clock := IO.monoMsNow
  clock

/-- A clock read inside an interpolated string. -/
def inText : IO String := return s!"{← IO.monoNanosNow}"

/-- A macro for a clock. -/
macro "tick" : term => `(IO.monoNanosNow)

/-- A clock through the macro. -/
def byMacro : IO Nat := tick

/-- The wall clock. -/
def wall : IO Std.Time.Timestamp := Std.Time.Timestamp.now

/-- The runtime's clock. -/
def runtime : IO Nat := Ideil.Rt.IO.monoMs

/-- The heartbeats. -/
def beats : IO Nat := IO.getNumHeartbeats

/-- The high-resolution clock of libuv. -/
def uv : IO UInt64 := Std.Internal.UV.System.hrtime

/-- When a process started. -/
def started : IO Nat := Ideil.Project.Recovery.procStart 1

/-- A clock read with a row of the allow-list (allowed). -/
def allowed : IO Nat := IO.monoMsNow

/-- A second clock read in a declaration whose row records one. -/
def allowedOnce : IO Nat := do
  let a ← IO.monoMsNow
  let b ← IO.monoMsNow
  return a + b
"#),
  ("ClockPlantFileTime", r#"
/-- A file's modification time. -/
def mtime : IO Bool := do
  let m ← System.FilePath.metadata "/"
  return m.modified.sec > 0
"#),
  ("ClockPlantRace", r#"
import LeanTests.Support.Timing

/-- A wall-time Bool with no clock read: a sleeping task as a timer. -/
def raceFast (act : IO Unit) : IO Bool := do
  let flag ← IO.mkRef false
  let _t ← IO.asTask (do IO.sleep 100; flag.set true)
  act
  return !(← flag.get)
"#),
  ("ClockPlantReach", r#"
import Std.Time
import Std.Async
import Ideil.Rt.IO
import Ideil.Rt.Proc
import Ideil.Rt.Pty
import IdeilGui.Native
import IdeilGui.NativeView

/-- The time since a wall-clock reading (no `now` in its name). -/
def sinceIt (t : Std.Time.Timestamp) : IO Std.Time.Duration := t.since

/-- libuv's high-resolution clock through the toolchain's wrapper. -/
def hr : IO Std.Time.Nanosecond.Offset := Std.Async.System.getHighResolutionTime

/-- The machine's uptime through the toolchain's wrapper. -/
def up : IO Std.Time.Second.Offset := Std.Async.System.getUpTime

/-- A sleep of the toolchain's asynchronous tasks, made and waited for. -/
def asleep : Std.Async.Async Unit := do
  let s ← Std.Async.Sleep.mk 10
  s.wait

/-- A wait of the product with a time limit, whose result is no number: whether it ended in time. -/
def waitsOption : IO Bool := do
  return (← Ideil.Rt.IO.runUngated { cmd := "/usr/bin/true" } (some 10)).isSome

/-- The arrival times of the native view's events. -/
def nativeStamps : IO Nat := return (← IdeilGui.NativeView.stamps).size

/-- A private declaration that reads a clock. -/
private def privClock : IO Nat := IO.monoMsNow

/-- An instance, named by Lean, whose value reads a clock. -/
instance : Inhabited (IO Nat) := ⟨IO.monoMsNow⟩

/-- A race without a clock or a sleep: a task that spins, and whether it ended before the work. -/
def spinRace (act : IO Unit) : IO Bool := do
  let t ← IO.asTask (pure ((List.range 1000000).foldl (· + ·) 0))
  act
  return !(← IO.hasFinished t)

/-- The same race through the first task of two to end. -/
def anyRace (act : IO Unit) : IO Bool := do
  let spin ← IO.asTask (pure ((List.range 1000000).foldl (· + ·) 0))
  let work ← IO.asTask act
  match ← IO.waitAny [spin.map (fun _ => true), work.map (fun _ => false)] with
  | b => return b
"#),
  ("ClockPlantListed", r#"
import LeanTests.Support.Timing

/-- Unsafe code in a module of the allow-list: allowed. -/
unsafe def castNat (n : Nat) : Nat := unsafeCast n

/-- Unsafe code over any type, which a measured time can instantiate. -/
unsafe def peekAny {α : Type} (x : α) : Nat := unsafeCast x

/-- A safe wrapper over any type, compiled from that code: refused in a module of the list. -/
@[implemented_by peekAny] def peek {α : Type} (_x : α) : Nat := 0

/-- A measured time in the same module: refused. -/
def spanOf : IO LeanTests.Support.Span := do
  let (_, s) ← LeanTests.Support.timeOf (pure ())
  return s
"#),
  ("ClockPlantControl", r#"
import LeanTests.Support.Timing

open LeanTests.Support

/-- A choice with data (its constructor index is compiled from unsafe code that Lean makes). -/
inductive Pick where
  | one
  | more (n : Nat)

/-- A recursion that Lean compiles from an unsafe twin it makes. -/
partial def count (n : Nat) : Nat := if n == 0 then 0 else count (n - 1) + 1

/-- The measured forms a test may use. -/
def measured (check : Check) : IO Unit := do
  let (_, s) ← timeOf (pure ())
  let (_, cpu, wall) ← timed (pure ())
  let both := s + cpu + wall - Span.ofMs 1
  boundCheck check "a bound" both (Span.ofMs 5) (detail := note!"took {both.msText} ms")
  checkNote check "a state" (count 3 == 3) "a note from a string"
  waitUntil (pure true) 100
  waitCheck check "a wait" (pure true) 100
  say (helper 2)
where
  /-- A helper. -/
  helper (n : Nat) : Note := note!"{n} runs"
"#)]

/-- The findings each plant must give: the rule group, the file and the declaration, as the start
of a problem line of `Clocks.problems`. -/
def expected : List String := [
  "private: ClockPlantPrivate.lean: leakFast",
  "native: ClockPlantText.lean: peekS (peekU) is unsafe",
  "native: ClockPlantText.lean: peekS is implemented by peekU",
  "clock: ClockPlantText.lean: _aux_ClockPlantText___elabRules_commandRun_text__1",
  "native: ClockPlantNative.lean: bound",
  "native: ClockPlantNative.lean: twin._unsafe_rec",
  "native: ClockPlantNative.lean: f_eq_g",
  "native: ClockPlantNative.lean: evalIt",
  "instance: ClockPlantInstance.lean: spanEq",
  "instance: ClockPlantInstance.lean: noteHash",
  "clock: ClockPlantClocks.lean: aliased",
  "clock: ClockPlantClocks.lean: inText",
  "clock: ClockPlantClocks.lean: byMacro",
  "clock: ClockPlantClocks.lean: wall",
  "clock: ClockPlantClocks.lean: runtime",
  "clock: ClockPlantClocks.lean: beats",
  "clock: ClockPlantClocks.lean: uv",
  "clock: ClockPlantClocks.lean: started",
  "clock: ClockPlantFileTime.lean: mtime",
  "timer: ClockPlantRace.lean: raceFast",
  "native: ClockPlantListed.lean: spanOf names a measured time",
  "native: ClockPlantListed.lean: peek is native code over any type",
  "native: ClockPlantListed.lean: peekAny is native code over any type",
  "clock: ClockPlantReach.lean: sinceIt",
  "clock: ClockPlantReach.lean: hr",
  "clock: ClockPlantReach.lean: up",
  "timer: ClockPlantReach.lean: asleep",
  "timer: ClockPlantReach.lean: waitsOption",
  "clock: ClockPlantReach.lean: waitsOption",
  "clock: ClockPlantReach.lean: nativeStamps",
  "clock: ClockPlantReach.lean: privClock",
  "clock: ClockPlantReach.lean: instInhabitedIONat",
  "timer: ClockPlantReach.lean: spinRace",
  "timer: ClockPlantReach.lean: anyRace",
  "scripts/clock-allow.txt: ClockPlantControl.lean noSuchDecl has no clock",
  "clock record: ClockPlantClocks.lean: allowedOnce records \"IO.monoMsNow*1\" and refers to \
    \"IO.monoMsNow*2\"",
  "scripts/native-allow.txt: ClockPlantFileTime.lean holds no native code"]

/-- The rows of `clock-allow.txt` the self-test reads: one that allows a clock read, one whose
record names one clock read where its declaration has two, one stale. -/
def clockRows : String :=
  "ClockPlantClocks.lean\tallowed\ta planted row\tIO.monoMsNow*1\n\
   ClockPlantClocks.lean\tallowedOnce\ta planted row that records one clock read\t\
   IO.monoMsNow*1\nClockPlantControl.lean\tnoSuchDecl\tstale\n"

/-- The rows of `native-allow.txt` the self-test reads: a listed module, and one stale. -/
def nativeRows : String :=
  "ClockPlantListed.lean\ta planted row\nClockPlantFileTime.lean\tstale\n"

end LeanTests.Reach.ClockPlants
