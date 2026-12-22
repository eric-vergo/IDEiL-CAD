/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Project.Trust
import Ideil.UI.EngineBridge
import IdeilGui.Loop
import IdeilGui.Stub
import LeanTests.Support.Check
import LeanTests.Support.TempDir
import LeanTests.Support.Said
import Ideil.Engine.Pool
import Ideil.UI.Panel

/-!
# A positive mark against ground truth

The property the tabs' check marks and the gutter's declaration marks must have, checked against
an oracle that shares none of the product's bookkeeping: **a positive mark (on a tab, or in the
gutter of the shown tab) implies that a running engine finished exactly the text the tab holds,
against the inputs that are current and with the settings its project gives the file, and found
it clean; the stronger mark implies also that the independent check accepted exactly that text
and those inputs, and that the buffer is saved.**

The real application loop (`IdeilGui.step`) runs over a stub window with the real engine bridge
(`EngineBridge.hooks`), so every operation goes the way a user's does: keys through the reducer,
commands through the shell (a save writes the file, the disk check reloads it), the bridge's polls
and background tasks. Only the engines are stand-ins (`Sim`): the bridge itself creates each one
through its engine seam (`EngineBridge.Config.spawn?`), when and for the file it would create an
engine, and keeps it as it keeps any engine. A stand-in keeps the ground truth the product is not
told: which text it holds, which version of the inputs it loaded when it started, whether it is
alive, which text and inputs its finished check and its last re-check were of. What a text is worth
is decided by the text alone (`truth`): an `E` is an error, a `W` a warning, an `F` a forgery that
elaborates but that the independent check rejects, a `U` a use of the import that fails while the
inputs' version is odd, an `R` a command that reads the whole file and fails unless a `K` is in it.
A stand-in's run is fresh after an open or a restart; a text handed to it later is run
incrementally and keeps the result of `R` from the last fresh run, as Lean's server takes the
results of the commands before a change from the run before (`Sim.seen`). Its re-check judges a
fresh elaboration of exactly the text the bridge hands it (`Engine.verify`), and once one has
finished, its diagnostics are that elaboration's while it holds that text (`Sim.shown`). The weak
marks are held to what the engine found; the double tick to what a fresh elaboration of the text
finds.
The stand-in's re-check answers as con-leche does (`checkerAnswer`: an exit
code, its output and its standard error) and the product's own rule makes the verdict of it
(`Ideil.Kernel.Verify.judge`): besides a rejection (`F`), a `Z` is an answer of exit 0 that accepted
no declaration, an `S` one that accepted fewer than were written, an `N` no answer (exit 3, its fuel
ran out) and an `X` an exit 1 with an uncaught exception; none of them is an acceptance.

The operations, chosen at random (`ops`): typing, Backspace, Undo, Redo, Save, a tab switch, a
file changed on disk and reloaded, a file changed on disk by another program while its tab is
shown or hidden (nothing tells the editor: the loop's own look at the disk must notice), a file
deleted, Replace in Files on a hidden tab, a recovery copy restored into a tab, a tab closed and
opened again, Restart Engine, a worker that dies (silently at first: its status is "not busy, no
error" until the exit is reported, as a real worker's is), an import that changes, a build that
ends, Lake's answer for the shown file turning out to be none and arriving later, the Explorer's
rename of a Lean file or of the folder that holds them, Stop Trusting followed by Trust, an
engine that replaces its worker by itself (seen at the next read of its status, or with a
re-check's answer of the worker before still waiting), and plain waiting (late answers).

After every step of the loop the marks are compared with the oracle at the level that must hold
at once: the exact text, and for the shown tab a live engine. After every operation the loop runs
until the product is at rest, which the bridge itself reports (`EngineBridge.quiescent`: nothing
pending, nothing in flight, no answer waiting) and which must hold over several of the bridge's
periodic rounds of questions about the inputs (`Shared.inputsRounds`: each asks the followed
tab's engine and compares the settings of every engine's project; the kept engines of the other
tabs are asked only when a build ends); the marks are then held to the oracle in
full (current inputs, a live engine for hidden tabs too, and for the stronger mark the file on
disk holding the tab's text as Lean reads both: `String.crlfToLf` of the file is `String.crlfToLf`
of the text the engine was handed. The files that another program writes have `\n`, `\r\n`,
`\r\r\n` and lone `\r` line ends, `withLineEnds`). A positive mark also needs an engine that the
bridge keeps
for the tab's file as it is named now and that was handed exactly the tab's text: for the shown
tab at once, for every tab at rest. The oracle examines the tabs of the focused editor group
(`s.docs`) only: that a tab shown in the other group shows no positive mark is held by a stub
check in `LeanTests/TabCheckStates.lean`, not here. No wait of this module counts time or polls
(`Run.settle`, `Run.till`), so a loaded machine changes how long a run takes and never what it
finds.

`planted` runs the same exploration with the loop's look at the disk switched off, the behaviour
of a loop that looks only at the shown tab or only on a focus event: the oracle must then find a
tab that keeps the stronger mark over a file that no longer holds its text. `diskUnits` checks
the per-tick function both loops share (`afterTick`, the terminal's and the GUI's) directly: a
hidden tab whose file changed is "changed since its last check", a shown one is being checked,
and a tab whose file is gone has unsaved changes.

`forced`, `forcedFast` and `forcedRestart` are three orders of events that the random runs meet
only under load, made on purpose with the stand-in's holds (`Sim.holdFinish`, `holdAnswer`,
`holdUpdate`, `holdStatus`): a re-check's answer about a saved text that arrives while an edit of
it is on its way to the engine, the edit then saved; an edit that is handed over and finished
between two reads of the engine's status; and an engine that starts again on changed inputs and
reports its finished check while the declaration statuses the tab holds are still those of the run
before. In none may the text the tab holds get a positive mark from what was said of another text
or of other inputs.

`incremental` saves a file whose `R` lost its `K` in an incremental run: no double tick on any
step, the error at rest once the saved text was elaborated afresh, and the double tick back once
the marker is typed again and saved.

`noSettings` is the rule for the inputs that are not build products: when Lake gave no answer for
the file (`ProjectInfo.warning?`), the engine's finished check was made without the project's
settings, and the tab that held the double tick loses it and shows no positive mark again.

`noEngineItem` is the gutter's rule for a document of which nothing was reported: its statuses
alone, a second checker's acceptance in them, give no tick and no ring.

`hiddenOp` is the rule that the tab and the gutter agree: handing the engine of a hidden tab a
changed text is no operation on the shown document, whose double tick and gutter tick both stay.
The oracle holds every settled state to the same agreement (`violation`).

`renamed`, `trust` and `replaced` are the cases of an engine that goes away or begins another
run under a tab that showed its word: the Explorer's rename of a hidden or shown tab's file or of
their folder (the old name's engine is stopped), Stop Trusting and Trust again (every engine of
the folder is stopped), and a worker the engine replaced by itself (its memory limit, a loop that
did not stop), between two reads of its status, with a re-check's answer of the worker before
still waiting to be taken, or under a hidden tab. In none may a mark of the engine that is gone,
or of the run before, stay; the random runs make the same operations (`ops`).

`ground` holds the cases of what a tick rests on besides the text and the imports: one file open
under two names, a link on a tab's path given another target, the project's `lean-toolchain` or
lakefile rewritten, quick tab switches (with a poll after each press, or all before the next
poll), and a tab passed over with its re-check owed. `silentText` replaces a tab's lines without
moving its version tag: a statement is of the lines the engine was handed, so no positive mark
stays. That only the bridge's own steps write an engine's record or make the board the tabs read
is checked on the built programs (`lake exe ideil-reach check`, the class `verdict`).
-/

namespace LeanTests.VerdictOracle

open LeanTests.Support (Check withTempDir)
open Ideil.Core Ideil.Term Ideil.UI Ideil.Engine IdeilGui

/-! ## Ground truth -/

/-- What a text is worth against inputs of version `inputs`. -/
structure Truth where
  /-- It has an error. -/
  error : Bool
  /-- It has a warning. -/
  warning : Bool
  /-- The independent check accepts it. -/
  accepted : Bool
  /-- The independent check judges all of it: a `J` makes the stand-in's one declaration one the
  re-check leaves out (an `unsafe` one), which no tick may cover. -/
  judged : Bool := true
deriving BEq, Repr

/-- The declaration records a stand-in's export holds, and the file's own constants among them. -/
def standInRecords : Nat × Nat := (3, 1)

/-- What the stand-in con-leche answers for `text`: the exit code, its output and its standard
error, as the real program words them (`tests/kernel/run.sh` measures each). -/
def checkerAnswer (text : String) : UInt32 × String × String :=
  let has (c : Char) := text.toList.contains c
  if has 'F' then
    (1, "", "con-leche: invalid: type mismatch in theorem standIn [at theorem standIn, fold \
      position 3] (--verified) t=0.0s\n")
  else if has 'X' then
    (1, "", "uncaught exception: no such file or directory (error code: 2)\n  file: x.ndjson\n")
  else if has 'N' then
    (3, "", "con-leche: internal error: fuel exhausted: whnfCore [at theorem standIn, fold \
      position 3] (--verified) t=3.6s\n")
  else if has 'Z' then (0, "con-leche: accepted 0 declarations (--verified)\n", "")
  else if has 'S' then (0, "con-leche: accepted 1 declarations (--verified)\n", "")
  else (0, s!"con-leche: accepted {standInRecords.1} declarations (--verified)\n", "")

/-- The worth of `text` against `inputs` as an engine finds it when the command `R` keeps the
result it had in the run of `basis`: `E` an error, `W` a warning, `F` elaborates but is rejected by
the independent check, `U` an error while `inputs` is odd, and `R` an error unless the text of
`basis` holds a `K` (a command that reads the whole file and needs a marker after it). -/
def truthWith (text basis : String) (inputs : Nat) : Truth :=
  let has (c : Char) := text.toList.contains c
  { error := has 'E' || (has 'U' && inputs % 2 == 1) || (has 'R' && !basis.toList.contains 'K'),
    warning := has 'W', accepted := !(['F', 'X', 'N', 'Z', 'S'].any has), judged := !has 'J' }

/-- The worth of `text` against `inputs`, from the text alone (`truthWith` of the text itself): what
a fresh elaboration of it finds, and what the saved file is worth. -/
def truth (text : String) (inputs : Nat) : Truth := truthWith text text inputs

/-- A stand-in engine's own state: the ground truth of one document's worker. -/
structure Sim where
  /-- The text it was last given. -/
  held : String := ""
  /-- That text's version. -/
  version : Nat := 0
  /-- Whether its worker runs. -/
  alive : Bool := true
  /-- The inputs' version it loaded when it last started. -/
  loaded : Nat := 0
  /-- How many more status reads until it finishes the text it holds. -/
  wait : Nat := 0
  /-- The text and inputs its finished check is of (`none`: not finished). -/
  finished : Option (String × Nat) := none
  /-- The text, inputs and outcome of its last re-check. -/
  recheck : Option (String × Nat × Bool) := none
  /-- Status reads since its worker died (the exit is reported after three). -/
  deadReads : Nat := 0
  /-- A test holds the elaboration: the text it holds is not finished while this is set. -/
  holdFinish : Bool := false
  /-- A test holds the re-check's answer: `verify` decides (and records what of) at once, and
  returns its answer only once this is cleared. -/
  holdAnswer : Bool := false
  /-- A test holds the text on its way to the worker: `update` waits while this is set. -/
  holdUpdate : Bool := false
  /-- Its worker runs without the settings its project gives the file: Lake gave no answer for
  it. What it finishes then is not the project's verdict of the text. -/
  noSetup : Bool := false
  /-- A test holds the declaration statuses: `declStatus` waits while this is set, and answers
  with what the stand-in holds once it is cleared. -/
  holdStatus : Bool := false
  /-- The note its next status carries, once (why the engine replaced its worker by itself). -/
  note : Option String := none
  /-- How many workers it has started for its document. -/
  runs : Nat := 0
  /-- How many re-checks it has decided. -/
  verifies : Nat := 0
  /-- The version of the project's settings its engine was created for (`World.settings`): a new
  worker of the same engine runs with them still. -/
  settings : Nat := 0
  /-- Which engine the bridge created for the file this is the ground truth of (`spawn` counts
  them): an engine created before it, which the bridge still holds for a moment and then shuts
  down, changes nothing here. -/
  incarnation : Nat := 0
  /-- Its worker does not answer (it is stopped, or hangs): its status stays what it was, and
  every question (its inputs, its declaration statuses, a re-check) waits for as long as this is
  set. A worker started in its place answers. -/
  silent : Bool := false
  /-- A test holds its answers about its inputs: each is decided when it is asked, and returned
  only once this is cleared, so it arrives late and says what was true then. -/
  holdInputs : Bool := false
  /-- How many questions about its inputs it was asked. -/
  asked : Nat := 0
  /-- It cannot list every input of its check (why): its answer about its inputs is `incomplete`
  while what it lists is as it was. -/
  uncovered : Option String := none
  /-- It lists nothing that its check imported although it states the check finished: its answer
  about its inputs is `untracked`, as one of IDEiL's own engines never answers for a finished
  check. -/
  listsNothing : Bool := false
  /-- The tabs (`EditorDoc.uid`) the oracle saw without a positive mark at rest while it gave no
  answer (`silent`, `holdInputs`): none may come back on them before it answers again. -/
  seenOff : Array Nat := #[]
  /-- The run of the text it holds is fresh: it began with an open or a restart, and no text was
  handed to it since. -/
  fresh : Bool := false
  /-- The text of its last fresh run. An incremental run keeps the result of the command `R` from
  that run, as Lean's server takes the results of the commands before a change from the run before
  it (`truthWith`). -/
  freshText : String := ""
  /-- The text of the last fresh elaboration its re-check finished (`verify`): its diagnostics are
  that elaboration's while it holds that text. -/
  checked : Option String := none
deriving Inhabited

/-- What the stand-in's run of the text it holds finds: the text's own worth on a fresh run, and
on an incremental one the command `R` with the result it had in the last fresh run, when that text
held it too. -/
def Sim.seen (s : Sim) : Truth :=
  let basis := if !s.fresh && s.freshText.toList.contains 'R' then s.freshText else s.held
  truthWith s.held basis s.loaded

/-- What the stand-in's diagnostics say of the text it holds: a finished fresh elaboration's
(`Sim.checked`) of exactly that text, else its run's (`Sim.seen`). -/
def Sim.shown (s : Sim) : Truth :=
  if s.checked == some s.held then truth s.held s.loaded else s.seen

/-- Whether the stand-in gives no answer about its inputs now. -/
def Sim.mute (s : Sim) : Bool := s.silent || s.holdInputs

/-- Waits while `held` is true of `sim` (a forced order of events, `forced`); the bound is a
guard against a test that never lets go, two minutes of sleeps, far above any forced order. -/
def waitWhile (sim : IO.Ref Sim) (held : Sim → Bool) : IO Unit := do
  for _ in [0:120000] do
    if !held (← sim.get) then return
    IO.sleep 1

/-- Waits while incarnation `me` of `sim` gives no answer (`Sim.silent`), at most as long as a
request to a real worker waits for its answer before it gives up (far shorter here). -/
def waitSilent (sim : IO.Ref Sim) (me : Nat) : IO Unit := do
  for _ in [0:300] do
    let s ← sim.get
    if !(s.silent && s.incarnation == me) then return
    IO.sleep 1

/-- The world outside the editor: the inputs' version, and a random stream. -/
structure World where
  /-- The version of the build products the documents import. -/
  inputs : IO.Ref Nat
  /-- The random stream's state. -/
  seed : IO.Ref Nat
  /-- The version of the project's settings (its `lean-toolchain` and its lakefile), which an
  engine reads once, when it is created. -/
  settings : IO.Ref Nat

/-- The next number of the stream, below `n`. -/
def World.rand (w : World) (n : Nat) : IO Nat := do
  let x ← w.seed.modifyGet fun x =>
    let y := (x * 1103515245 + 12345) % 2147483648
    (y, y)
  return (x / 65536) % max n 1

/-- One diagnostic of `sev` on the first line. -/
def diag (sev : Ideil.Engine.Severity) : Diagnostic :=
  { range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, severity := sev, message := "stand-in" }

/-- The stand-in declaration of a run of `text` with truth `t`. -/
def simStatuses (text : String) (version : Nat) (t : Truth) : Ideil.Engine.DeclStatuses :=
    let line := ((text.splitOn "\n").headD "").length
    let range : Ideil.Engine.Range := ⟨⟨0, 0⟩, ⟨0, line⟩⟩
    { decls := #[{ name := "standIn", constants := #[`standIn], kind := .theorem, range,
                     selection := range, unjudged := if t.judged then #[] else #[.unsafeDecl],
                     status := if t.error then .error else if t.warning then .warning
                       else .accomplished }],
        version := version, coveredThroughLine := 1, complete := true }

/-- The stand-in engine over `sim`: it finishes a text a few status reads after it was given it,
answers a re-check from `truth`, says whether the inputs it loaded are the current ones, and,
once dead, reports "not busy, no error" three times before it reports the exit. `me`: its number
among the engines created for the file (`Sim.incarnation`); what is handed to an engine that another
has replaced, and its shutdown, change nothing. -/
def simEngine (w : World) (sim : IO.Ref Sim) (me : Nat := 0) : Engine where
  openDoc _ t := do
    let wait ← w.rand 3
    let loaded ← w.inputs.get
    sim.modify fun s => if s.incarnation != me then s else
      { s with held := t, version := 0, alive := true, loaded, wait,
               finished := none, deadReads := 0, runs := s.runs + 1, silent := false,
               fresh := true, freshText := t, checked := none }
  update v t := do
    waitWhile sim (·.holdUpdate)
    let wait ← w.rand 3
    -- a dead worker takes nothing, but its supervisor keeps the text for the worker that follows
    -- (an incremental run: what it finds of the command `R` comes from the last fresh run)
    sim.modify fun s => if s.incarnation != me then s else
      { s with held := t, version := v, wait, finished := none, fresh := false }
  restart := do
    let wait ← w.rand 3
    let loaded ← w.inputs.get
    sim.modify fun s => if s.incarnation != me then s else
      { s with alive := true, loaded, wait, finished := none, deadReads := 0,
               runs := s.runs + 1, silent := false, fresh := true, freshText := s.held,
               checked := none }
  status := do
    sim.modifyGet fun s =>
      -- (an engine another one took the place of answers as one that ended)
      if s.incarnation != me then
        ({ busy := false, progressLine := none, label := "sim", run := 0,
           lastError := some "replaced" }, s)
      else if !s.alive then
        let s := { s with deadReads := s.deadReads + 1 }
        ({ busy := false, progressLine := none, label := "sim", run := s.runs,
           lastError := if s.deadReads > 3 then some "worker exited" else none }, s)
      else if s.silent then
        -- (the supervisor's last knowledge: finished what it had finished, busy with a text it
        -- was handed since; nothing moves)
        if s.finished.isSome then
          ({ busy := false, progressLine := none, lastError := none, label := "sim",
             finished := some s.version, run := s.runs }, s)
        else
          ({ busy := true, progressLine := none, lastError := none, label := "sim",
             run := s.runs }, s)
      else if s.wait > 0 || s.holdFinish then
        ({ busy := true, progressLine := none, lastError := none, label := "sim",
           note? := s.note, run := s.runs },
          { s with wait := s.wait - 1, note := none })
      else
        ({ busy := false, progressLine := none, lastError := none, label := "sim",
           note? := s.note, finished := some s.version, run := s.runs },
          { s with finished := some (s.held, s.loaded), note := none })
  runs := return (← sim.get).runs
  diagnostics := do
    let s ← sim.get
    if s.incarnation != me || !s.alive || s.finished.isNone then return #[]
    let t := s.shown
    return (if t.error then #[diag .error] else #[]) ++
      (if t.warning then #[diag .warning] else #[])
  declStatus := do
    waitWhile sim (·.holdStatus)
    waitSilent sim me
    -- the text's first line is its one declaration: a theorem whose proof is complete, unless
    -- the text is worth an error or a warning
    let s ← sim.get
    if s.incarnation != me || !s.alive || s.finished.isNone then return none
    let t := s.seen
    return some (simStatuses s.held s.version t)
  goalsAt _ := pure none
  waitIdle _ := pure true
  shutdown := sim.modify fun s => if s.incarnation != me then s else { s with alive := false }
  verify text _ _ := do
    IO.sleep 2
    waitSilent sim me
    let answer ← sim.modifyGet fun s =>
      match s.alive && s.incarnation == me with
      | true =>
        -- a fresh elaboration of exactly the text handed, with the inputs the engine loaded
        let loaded := s.loaded
        let t := truth text loaded
        let ok := t.accepted && !t.error
        -- the stand-in checker's answer, judged by the product's own rule
        let (code, out, err) := checkerAnswer text
        let v := Ideil.Kernel.Verify.judge standInRecords.1 standInRecords.2 (some code) out err
        -- (a text that fails to elaborate has no export: the real engine's checker rejects it)
        let v := if t.error then { v with outcome := .rejected, reason := "stand-in" } else v
        -- (what the real engine says the export left out: the declaration itself, for a `J`)
        let v := if t.judged then { v with judgedDecls := 1 }
          else { v with unjudged := #[{ kind := .unsafeDecl, name := "standIn", line := 0 }] }
        let checked : Ideil.Engine.Checked :=
          { toVerdict := v, statuses? := some (simStatuses text s.version t) }
        (some checked, { s with recheck := some (text, loaded, ok), verifies := s.verifies + 1,
                                checked := some text })
      | false => (none, s)
    waitWhile sim (·.holdAnswer)
    return answer
  inputs := fun _ => do
    let answer : IO InputsState := do
      let now ← w.inputs.get
      let s ← sim.get
      if s.incarnation != me || !s.alive || s.finished.isNone then return .untracked
      if s.loaded != now then return .changed "Dep"
      if s.listsNothing then return .untracked
      return match s.uncovered with
        | some why => .incomplete why
        | none => .unchanged 1
    let s ← sim.modifyGet fun s => (s, if s.incarnation != me then s else
      { s with asked := s.asked + 1 })
    if s.incarnation != me then return ← answer
    -- a held answer is the one decided when it was asked; a worker that did not answer for a
    -- while answers as things are when it goes on
    let early ← answer
    waitWhile sim fun x => x.incarnation == me && x.mute
    if s.holdInputs then return early
    answer

/-! ## The oracle -/

/-- The file `p` names now, by the oracle's own reading of the disk: its real path, or for a file
that is gone its folder's real path with its name. Two tabs are one file exactly when this agrees,
whatever the product keeps about them. -/
def realOf (p : System.FilePath) : IO System.FilePath := do
  try IO.FS.realPath p catch _ =>
    match p.parent, p.fileName with
    | some d, some n => try pure ((← IO.FS.realPath d) / n) catch _ => pure p
    | _, _ => pure p

/-- The stand-in of the file `p` names now among `table` (file, stand-in), if it has one. -/
def simFor (table : Array (System.FilePath × IO.Ref Sim)) (p : System.FilePath) :
    IO (Option (IO.Ref Sim)) := do
  let r ← realOf p
  for (q, x) in table do
    if (← realOf q) == r then return some x
  return none

/-- How much of the property must hold: `step` after any step of the loop, `settled` once the
product had its bounded time to ask. -/
inductive Level where
  /-- The exact text; a live engine for the shown tab. -/
  | step
  /-- Also the current inputs, and a live engine for every tab. -/
  | settled
deriving BEq

/-- How many times the oracle looked at a tick in the gutter (so that a run that never showed one
does not pass for that reason). -/
initialize gutterTicks : IO.Ref Nat ← IO.mkRef 0

/-- The stand-ins of the scene that runs, each under the real path of the file its engine was
created for (the oracle's own table: a rename moves the entry with the file). -/
initialize registry : IO.Ref (Array (System.FilePath × IO.Ref Sim)) ← IO.mkRef #[]

/-- The world of the scene that runs. -/
initialize worldNow : IO.Ref (Option World) ← IO.mkRef none

/-- How many engines the bridge created in the scene that runs (`spawn`). -/
initialize spawned : IO.Ref Nat ← IO.mkRef 0

/-- What the bridge gets when it creates an engine (`EngineBridge.Config.spawn?`): a stand-in for
the file `path` leads to now, reading the inputs and the project's settings as they are. The
stand-in registered for that file is used again (a test holds it), with nothing of the engine
before left in it but the test's holds; a file without one gets a new one. So every engine of a
scene is a stand-in, created when the product creates one and for the file the product names. -/
def spawn (_kind : EngineKind) (path : System.FilePath) :
    IO (Engine × Ideil.Project.ProjectInfo) := do
  let some w ← worldNow.get | throw (IO.userError "the oracle has no scene")
  spawned.modify (· + 1)
  let sim ← match ← simFor (← registry.get) path with
    | some x => pure x
    | none => do
      let x ← IO.mkRef ({} : Sim)
      let r ← realOf path
      registry.modify (·.push (r, x))
      pure x
  let (loaded, settings) := (← w.inputs.get, ← w.settings.get)
  let me ← sim.modifyGet fun o =>
    (o.incarnation + 1,
      { loaded, settings, runs := o.runs, verifies := o.verifies, holdFinish := o.holdFinish,
        holdAnswer := o.holdAnswer, holdUpdate := o.holdUpdate, holdStatus := o.holdStatus,
        noSetup := o.noSetup, incarnation := o.incarnation + 1 })
  return (simEngine w sim me, {})

/-- A bridge for a scene of stand-ins: `cfg` with `spawn` as what creates its engines, and the
table of stand-ins empty. -/
def newBridge (cfg : EngineBridge.Config) (path : System.FilePath) : IO EngineBridge.Bridge := do
  registry.set #[]
  spawned.set 0
  EngineBridge.new { cfg with spawn? := some spawn } path

/-- Why tab `j` of `s` shows a mark the oracle does not grant (`none`: it may). -/
def violation (w : World) (sims : Array (Option (IO.Ref Sim))) (s : State)
    (j : Nat) (lvl : Level) : IO (Option String) := do
  let some d := s.docs[j]? | return none
  let some sim? := sims[j]? | return none
  -- a tab whose path leads to a file no engine was created for: a dead stand-in that finished
  -- nothing stands for the engine that file does not have
  let simRef ← match sim? with
    | some x => pure x
    | none => IO.mkRef ({ alive := false } : Sim)
  let shown := j == s.active
  -- the tab's mark, and for the shown tab the gutter's mark of its first line (the stand-in's
  -- one declaration): a tick or a dash in either place is a positive mark
  let tab := match s.tabCheck? j with
    | some (.passed _) => some true
    | some (.elaborated _) => some false
    | _ => none
  -- (the gutter's dash is the engine's word on one declaration while it still elaborates the
  -- rest; it is held to the setup rule below, the tick to everything)
  let gutterMark := if !shown || s.drawingOther then none else (Chrome.declMark s 0).map (·.2)
  let gutter := match gutterMark with
    | some .proved => some true
    | _ => none
  let (positive, strong) := match tab, gutter with
    | none, none => (false, false)
    | a, b => (true, a == some true || b == some true)
  let sim ← simRef.get
  if gutter.isSome then gutterTicks.modify (· + 1)
  -- **only the followed tab**: a positive mark on any other tab, hidden or shown in the other
  -- group, has no engine that is being read behind it, at any moment
  if positive && !shown then
    return some s!"tab {j} is not the shown tab and shows a positive mark \
      ({repr (s.tabCheck? j)}; engine item {repr (s.verdictOf d).engine})"
  -- **and is answering now**: a mark of an engine that gives no answer may stand until the
  -- product had its time to ask it; at rest it has none, nor a dash or the mark of a declaration
  -- being elaborated beside a declaration; and from then on none comes back on that tab, on
  -- any step, while the engine stays without an answer
  if sim.alive && sim.mute then
    if positive && sim.seenOff.contains d.uid then
      return some s!"tab {j} shows a positive mark again, and its engine has given no answer \
        since the mark went (engine item {repr (s.verdictOf d).engine})"
    if lvl == .settled && !positive && !sim.seenOff.contains d.uid then
      simRef.modify fun x => { x with seenOff := x.seenOff.push d.uid }
    if lvl == .settled && positive then
      return some s!"tab {j} shows a positive mark at rest, and its engine gives no answer \
        (engine item {repr (s.verdictOf d).engine})"
    if lvl == .settled && sim.finished.isSome &&
        (gutterMark == some .elaborated || gutterMark == some .pending) then
      return some s!"tab {j}: its gutter shows {(Chrome.declMark s 0).map (·.1)} beside its \
        declaration, and its engine gives no answer"
  else if !sim.seenOff.isEmpty then simRef.modify ({ · with seenOff := #[] })
  if lvl == .settled && sim.noSetup && gutterMark == some .elaborated then
    return some s!"tab {j}: its gutter shows a dash but its engine ran without the project's \
      settings"
  -- the tab and the gutter agree: once the product had its time, the shown tab's double tick
  -- comes with the tick beside its one declaration (the same acceptance, of the same text)
  if lvl == .settled && shown && !s.drawingOther && tab == some true &&
      gutterMark != some .proved then
    return some s!"tab {j}: its tab shows the double tick but its gutter shows \
      {(Chrome.declMark s 0).map (·.1)} beside its declaration"
  -- a tab that is not shown says "checking" only while its engine states that it is: at rest a
  -- stand-in that is dead, or that has finished what it holds, checks nothing
  if lvl == .settled && !shown && (s.tabCheck? j matches some (.checking _)) then
    if !sim.alive || (sim.wait == 0 && !sim.holdFinish) then
      return some s!"tab {j} is not shown and says it is being checked, but its engine is \
        {if sim.alive then "not busy" else "dead"}"
  if !positive then return none
  let text := EngineBridge.textOf d.buf d.doc.finalNewline
  let inputs ← w.inputs.get
  let where_ := match tab, gutter with
    | some _, some _ => "its tab and its gutter show"
    | none, some _ => "its gutter shows"
    | _, _ => "shows"
  let mark := s!"{where_} {if strong then "passed" else "elaborated"}"
  -- with what the tab holds of its check, for whoever reads a violation
  let fail (why : String) := some s!"tab {j} {mark} but {why} (text {repr text}; the shown \
    tab is {s.active}; generation {d.editGen}, engine item {repr (s.verdictOf d).engine}, re-check \
    item {repr (s.verdictOf d).check}, {d.diagnostics.size} diagnostics)"
  if sim.finished.map (·.1) != some text then
    return fail s!"its engine's finished check is of {repr (sim.finished.map (·.1))}"
  -- what the engine's run found (an incremental run may keep an earlier result: edit-time marks
  -- rest on it), and what a fresh elaboration of the text finds (the saved file's worth)
  let found := if sim.held == text then sim.seen else truth text sim.loaded
  let t := truth text sim.loaded
  if found.error || found.warning then return fail "that check found a problem"
  if (shown || lvl == .settled) && !sim.alive then return fail "its worker is dead"
  -- a live engine holds exactly this text for the file the tab names now (the stand-in is the one
  -- of that file by the oracle's own reading of the disk, `byTab`)
  if shown || lvl == .settled then
    if sim.held != text then return fail s!"its engine holds {repr sim.held}"
  if lvl == .settled && sim.loaded != inputs then
    return fail s!"its check loaded inputs {sim.loaded}, the current ones are {inputs}"
  -- and was created for the project's settings as they are now
  let settings ← w.settings.get
  if lvl == .settled && sim.settings != settings then
    return fail s!"its engine was created for the project's settings {sim.settings}, the current \
      ones are {settings}"
  -- the setup is the file's own: a check made without the project's settings is no verdict
  if lvl == .settled && sim.noSetup then
    return fail "its engine ran without the project's settings (Lake gave no answer for the file)"
  -- and every input of the check is watched: a check whose inputs its engine could not all list
  -- is not current by any answer about them
  if lvl == .settled then
    if let some why := sim.uncovered then
      return fail s!"its engine could not list every input of its check ({why})"
    if sim.listsNothing then
      return fail "its engine listed nothing its check imported, for a check it states finished"
  if strong then
    -- the stronger mark is the saved file's: a fresh elaboration of exactly that text must find
    -- it clean, whatever an incremental run kept from an earlier one
    if t.error || t.warning then
      return fail "a fresh elaboration of that text finds a problem (the check took results from \
        an earlier run)"
    if sim.recheck != some (text, sim.loaded, true) then
      return fail s!"the last re-check was {repr sim.recheck}"
    -- a tick covers only what con-leche judged: none stands over a declaration it left out
    if !t.judged then return fail "its declaration is one the re-check does not judge"
  -- the stronger mark says "this saved version", on the tab and beside a declaration alike (one
  -- rule decides both: `EditorDoc.recheckAccepted`)
  if strong then
    if d.doc.dirty then return fail "the buffer is not saved"
    -- "saved" is about the file: once the product had its time to look, Lean reads this text
    -- from it (`String.crlfToLf`, Lean's own reading of a file and of a text it is handed)
    if lvl == .settled then
      let onDisk ← try some <$> IO.FS.readFile d.doc.path catch _ => pure none
      if onDisk.map (·.crlfToLf) != some text.crlfToLf then
        return fail s!"the file on disk holds {repr onDisk}"
  return none

/-! ## The loop -/

/-- The text another program writes into a Lean file: `stem`, the number `n`, and line ends that
`n` chooses. Three in eight are not the plain `\n`: `\r\n` (Lean reads the same text as with
`\n`), a `\r` that no `\n` follows inside the text (a line end in the editor, none for Lean) and
`\r\r\n`. -/
def withLineEnds (stem : String) (n : Nat) : String :=
  match n % 8 with
  | 5 => s!"{stem}{n}\r\nmore\r\n"
  | 6 => s!"{stem}{n}\rmore\n"
  | 7 => s!"{stem}{n}\r\r\n"
  | _ => s!"{stem}{n}\n"

/-- The test's shell: the stub window, the bridge and its hooks, the loop's state, the stand-ins
of the two Lean tabs (by tab index) and their files. -/
structure Run where
  /-- The stub window's recorder. -/
  r : Stub.Rec
  /-- The stub window. -/
  b : Backend
  /-- The bridge. -/
  br : EngineBridge.Bridge
  /-- The bridge's hooks. -/
  hk : Hooks
  /-- The world. -/
  w : World
  /-- The violations found. -/
  bad : IO.Ref (Array String)
  /-- Positive marks seen: weak, strong. -/
  seen : IO.Ref (Nat × Nat)

/-- The stand-in of the file each tab of `s` names now, by tab index (`none`: no worker was started
for that file). -/
def byTab (s : State) : IO (Array (Option (IO.Ref Sim))) :=
  s.docs.mapM fun d => do simFor (← registry.get) d.doc.path

/-- Checks every tab of `sh` at `lvl`, recording a violation with `what` (the operation). -/
def Run.assert (run : Run) (sh : Shell) (lvl : Level) (what : String) : IO Bool := do
  let sims ← byTab sh.st
  let mut ok := true
  -- the engines are the stand-ins and no others (`spawn` makes every one); a fallback to another
  -- kind of engine would be a real one
  if (← run.br.sh.supervisedFailed.get).isSome then
    ok := false
    if (← run.bad.get).size < 8 then
      run.bad.modify (·.push s!"after {what}: the bridge fell back to an engine of its own")
  for j in [0:sh.st.docs.size] do
    match sh.st.tabCheck? j with
    | some (.passed _) => run.seen.modify fun (a, b) => (a, b + 1)
    | some (.elaborated _) => run.seen.modify fun (a, b) => (a + 1, b)
    | _ => pure ()
    if let some v ← violation run.w sims sh.st j lvl then
      ok := false
      if (← run.bad.get).size < 8 then
        -- (what the bridge holds, for whoever reads a violation)
        let loc ← run.br.loc.get
        let simNote ← match sims[j]? with
          | some (some x) => do
            let x ← x.get
            pure s!"stand-in: silent {x.silent}, answers held {x.holdInputs}, asked {x.asked}, \
              incarnation {x.incarnation}, runs {x.runs}, finished {x.finished.isSome}"
          | _ => pure "no stand-in"
        -- the answers of a round that ended after the last poll read them (key, asked in front,
        -- at which op epoch, whether it answered)
        let pending := (← run.br.sh.inputsAnswers.get).map fun a =>
          (a.key, a.front, a.epoch, a.answer.isSome)
        let note := s!" [bridge: follows {loc.path}, no engine {loc.noEngine}, label \
          {repr loc.label}, op epoch {← run.br.sh.opEpoch.get}, inputs confirmed at \
          {loc.inputsEpoch?}, silent keys {← run.br.sh.inputsSilent.get}, front key \
          {repr (← EngineBridge.frontKey run.br)}, a round in flight \
          {← run.br.sh.inputsBusy.get}, rounds {← run.br.sh.inputsRounds.get}, answers not taken \
          yet {pending}; {simNote}]"
        run.bad.modify (·.push
          s!"after {what}{if lvl == .settled then " (at rest)" else ""}: {v}{note}")
  return ok

/-- The most steps any wait of this module takes: a guard against a run that hangs, far above
what a loaded machine needs, and never what decides a check. -/
def stepCap : Nat := 20000

/-- One step of the real loop with the events `es`, a poll in it; no op of the bridge is left in
flight. -/
def Run.step (run : Run) (sh : Shell) (es : Array Event := #[]) : IO Shell := do
  run.r.events.set es
  let some sh ← IdeilGui.step run.b run.hk sh (pollMs := 0)
    | throw (IO.userError "the shell quit")
  discard <| Stub.take run.r
  for _ in [0:stepCap] do
    if !(← run.br.sh.opBusy.get) then break
    IO.sleep 1
  return sh

/-- Steps the loop, the step-level property after each step (recorded with `what`), until `done`
holds of the shell; whether it came to hold (`stepCap` steps at most). -/
def Run.till (run : Run) (sh : Shell) (what : String) (done : Shell → IO Bool) :
    IO (Shell × Bool) := do
  let mut sh := sh
  for _ in [0:stepCap] do
    if ← done sh then return (sh, true)
    IO.sleep 1
    sh ← run.step sh
    discard <| run.assert sh .step what
  return (sh, ← done sh)

/-- Steps the loop after operation `what` until the product is at rest, the step-level property
after each step, then holds the marks to the property in full. At rest is the bridge's own report
(`EngineBridge.quiescent`: nothing pending, nothing in flight, no answer waiting), seen on every
step over several of the bridge's periodic rounds of questions about the inputs
(`Shared.inputsRounds`: the periodic question is how the product learns what the world changed
without telling it). Nothing here
counts time or polls, so a loaded machine changes how long a run takes and not what it finds: a
mark that disagrees with the oracle at rest is the product's, whatever the load. -/
def Run.settle (run : Run) (sh : Shell) (what : String) : IO Shell := do
  let mut sh := sh
  -- the rounds counted when the steps began to find the bridge at rest
  let mut since? : Option Nat := none
  for _ in [0:stepCap] do
    IO.sleep 1
    sh ← run.step sh
    discard <| run.assert sh .step what
    -- a worker that does not answer and was handed a text since would be busy for good: the
    -- world lets it go on (a rest is asked for only of what can come to one)
    for (_, x) in ← registry.get do
      x.modify fun o => if o.silent && o.alive && o.finished.isNone then { o with silent := false }
        else o
    if !(← EngineBridge.quiescent run.br sh.st) then
      since? := none
      continue
    let rounds ← run.br.sh.inputsRounds.get
    match since? with
    | none => since? := some rounds
    | some r0 =>
      -- one round asks the shown engine and one kept engine in turn; one more may be in flight
      if rounds ≥ r0 + (← run.br.sh.pool.get).size + 2 then
        discard <| run.assert sh .settled what
        return sh
  let loc ← run.br.loc.get
  run.bad.modify (·.push s!"after {what}: the bridge never came to rest \
    ({← EngineBridge.unrest? run.br sh.st}; {(← run.br.sh.inputsRounds.get) - since?.getD 0} \
    rounds of questions about the inputs since it was; the bridge follows {loc.path}, the shown \
    tab is {sh.st.doc.path}; an engine in front: {(← run.br.sh.engine.get).isSome}, a switch \
    wanted: {loc.switchWanted}, no engine for the tab: {loc.noEngine}, to be opened anew: \
    {loc.reopen?}, its label {repr loc.label}, its error {loc.shownError}, the op epoch \
    {← run.br.sh.opEpoch.get}, the inputs confirmed at {loc.inputsEpoch?}, a round in flight: \
    {← run.br.sh.inputsBusy.get}, engines created {← spawned.get})")
  return sh

/-- Steps the loop until the bridge's engine holds the shown tab's text as it is now (the switch
made, no edit waiting, no op in flight), whatever the engine then does with it: the wait of a
forced order whose stand-in is held, where the bridge is not at rest on purpose. -/
def Run.handed (run : Run) (sh : Shell) (what : String) : IO Shell := do
  let (sh, ok) ← run.till sh what fun sh => do
    let loc ← run.br.loc.get
    return !loc.switchWanted && !loc.pending && !(← run.br.sh.opBusy.get) &&
      (← run.br.sh.opEpoch.get) ≥ loc.switchEpoch && loc.sentGen == some sh.st.cur.editGen
  if !ok then run.bad.modify (·.push s!"after {what}: the text was never handed to the engine")
  return sh

/-- Steps the loop until tab `i` shows the double tick. -/
def Run.tillPassed (run : Run) (sh : Shell) (what : String) (i : Nat := 0) : IO Shell := do
  let (sh, ok) ← run.till sh what fun sh => return sh.st.tabCheck? i matches some (.passed _)
  if !ok then run.bad.modify (·.push s!"after {what}: tab {i} never showed the double tick")
  return sh

/-- Steps the loop until the gutter shows the tick beside the shown tab's first line. -/
def Run.tillTick (run : Run) (sh : Shell) (what : String) : IO Shell := do
  let (sh, ok) ← run.till sh what fun sh =>
    return (Chrome.declMark sh.st 0).map (·.2) == some .proved
  if !ok then run.bad.modify (·.push s!"after {what}: the gutter never showed the tick")
  return sh

/-- Registers `sim` as the stand-in of the file `path` names now, for world `w`: the engine the
bridge creates for that file is this one (`spawn`). -/
def keep (w : World) (sim : IO.Ref Sim) (path : System.FilePath) : IO Unit := do
  worldNow.set (some w)
  sim.set {}
  let r ← realOf path
  let rest ← (← registry.get).filterM fun (q, _) => return (← realOf q) != r
  registry.set (rest.push (r, sim))

/-- The tab of `f`, loaded from the disk. -/
def load (f : System.FilePath) : IO EditorDoc := do
  return (← readEditorDoc f).withLang

/-- The Explorer's rename of `src` (a file or a folder) to `dst`, as the shell does it: the entry
renamed on disk, then the reducer told (`AppMsg.pathRenamed`), which re-points the tabs. The
stand-ins stay in the table under the files their engines were created for; the file under its new
name gets the engine that its open creates (`spawn`). Nothing when `src` is gone or `dst`
exists. -/
def Run.rename (run : Run) (sh : Shell) (src dst : System.FilePath) : IO Shell := do
  if !(← src.pathExists) || (← dst.pathExists) then return sh
  -- (the stand-ins stay with the files their engines were created for: the engine of the old
  -- name is the product's to stop, and the file under its new name gets the engine its open
  -- creates)
  IO.FS.rename src dst
  run.step sh #[.app (.pathRenamed src dst true)]

/-- Workspace: Manage Trust, Stop Trusting, as its answer reaches the reducer
(`AppMsg.trustRevoked`, whose restart stops every engine of a folder that trust now refuses):
from here on no folder is trusted. -/
def Run.stopTrusting (run : Run) (sh : Shell) : IO Shell := do
  Ideil.Project.Trust.override.set (some (.store none))
  run.step sh #[.app (.trustRevoked #[] true)]

/-- Trust, as its answer reaches the reducer (`AppMsg.trustGranted`): everything may run again,
and the shown tab's file gets the worker its open starts. -/
def Run.trustAgain (run : Run) (sh : Shell) : IO Shell := do
  Ideil.Project.Trust.override.set (some .off)
  run.step sh #[.app (.trustGranted #[] true)]

/-- The engine behind `sim` replaces its worker by itself (its memory limit, a loop that did not
stop): the new worker imports the inputs as they are now, holds the text, and finishes it `wait`
status reads later (`0`: the whole replacement falls between two reads of the status). With `done`
the new worker has finished the text before anyone reads it: it states the same version finished
and answers that its inputs are the ones on disk, so only the number of its run says that another
process made the statement. Its next status carries the engine's note. Nothing for a dead
worker. -/
def Run.replaceWorker (run : Run) (sim : IO.Ref Sim) (wait : Nat) (done : Bool := false) :
    IO Unit := do
  let loaded ← run.w.inputs.get
  sim.modify fun x => if !x.alive then x else
    { x with loaded, finished := if done then some (x.held, loaded) else none, wait,
             runs := x.runs + 1, note := some "worker restarted at 900 MB (baseline 100 MB)" }

/-- A letter is typed into the shown Lean tab and saved; the re-check the save asks for is decided
by the worker and its answer left waiting in the bridge, not taken yet; then the inputs change and
the engine replaces that worker by itself, the new one finished when its status is next read. The
answer that waits is the worker's before: it says nothing of the new run. Nothing when the save
leads to no re-check (a dead worker, errors with no check wanted). -/
def Run.replaceWithAnswerWaiting (run : Run) (sh : Shell) : IO Shell := do
  if !sh.st.cur.lang.hasEngine then return sh
  let some sim ← simFor (← registry.get) sh.st.doc.path | return sh
  let n0 := (← sim.get).verifies
  sim.modify ({ · with holdAnswer := true })
  let sh ← run.step sh #[.key (.char 'a') {}]
  let sh ← run.step sh #[.app (.command .save)]
  let (sh, _) ← run.till sh "a save before a replaced worker" fun sh => do
    return (← sim.get).verifies > n0 || (← EngineBridge.quiescent run.br sh.st)
  let decided := (← sim.get).verifies > n0
  sim.modify ({ · with holdAnswer := false })
  if !decided then return sh
  for _ in [0:stepCap] do
    if (← run.br.sh.checkAnswer.get).isSome then break
    IO.sleep 1
  run.w.inputs.modify (· + 1)
  run.replaceWorker sim 0
  run.step sh

/-- The lakefile of the wide scene's project at settings version `n`: it requires the package in
its folder `dep` by path. -/
def lakefileText (n : Nat) : String :=
  s!"name = \"o\"\n# settings {n}\n\n[[require]]\nname = \"dep\"\npath = \"dep\"\n"

/-- The lakefile of the package the wide scene's project requires, at settings version `n`. -/
def depLakefileText (n : Nat) : String := s!"name = \"dep\"\n# settings {n}\n"

/-- A symbolic link `at_` to `target`, put in place in one step (over a link that is there). -/
def linkTo (target at_ : System.FilePath) : IO Unit := do
  let tmp : System.FilePath := at_.toString ++ ".new"
  discard <| IO.Process.run { cmd := "/bin/ln", args := #["-s", target.toString, tmp.toString] }
  IO.FS.rename tmp at_

/-- The link `cur` of the wide scene under `root` is given the other of its two checkouts (`v1`,
`v2`) as its target, after that checkout's `C.lean` was given the text of the present one's.
Nothing when the scene has no such link. -/
def retarget (root : System.FilePath) : IO Unit := do
  let cur := root / "cur"
  if !(← (root / "v1").pathExists) then return
  let now ← realOf cur
  let to := if now.fileName == some "v1" then "v2" else "v1"
  try IO.FS.writeFile (root / to / "C.lean") (← IO.FS.readFile (cur / "C.lean")) catch _ => pure ()
  try linkTo (root / to) cur catch _ => pure ()

/-- The files of the wide scene, made under `dir`: a project (a lakefile and a `lean-toolchain`
that names IDEiL's own) with `src/A.lean` (text `ta`) and `src/B.lean` (`tb`), a Markdown file, the
package `dep` it requires by path (a lakefile of its own), the link `link` to `src` (so
`link/A.lean` is a second spelling of `src/A.lean`), and the link `cur` to
the checkout `v1`, which like `v2` holds `C.lean`. The paths of the five tabs: `src/A.lean`,
`src/B.lean`, the Markdown file, `link/A.lean`, `cur/C.lean`. -/
def wideFiles (dir : System.FilePath) (ta tb : String) : IO (Array System.FilePath) := do
  for d in ["src", "v1", "v2", "dep"] do IO.FS.createDirAll (dir / d)
  IO.FS.writeFile (dir / "dep" / "lakefile.toml") (depLakefileText 0)
  IO.FS.writeFile (dir / "lean-toolchain") (Ideil.Project.ideilToolchain ++ "\n")
  IO.FS.writeFile (dir / "lakefile.toml") (lakefileText 0)
  IO.FS.writeFile (dir / "src" / "A.lean") ta
  IO.FS.writeFile (dir / "src" / "B.lean") tb
  IO.FS.writeFile (dir / "N.md") "notes\n"
  IO.FS.writeFile (dir / "v1" / "C.lean") "gamma\n"
  IO.FS.writeFile (dir / "v2" / "C.lean") "gamma\n"
  linkTo (dir / "src") (dir / "link")
  linkTo (dir / "v1") (dir / "cur")
  return #[dir / "src" / "A.lean", dir / "src" / "B.lean", dir / "N.md", dir / "link" / "A.lean",
           dir / "cur" / "C.lean"]

/-- The names of the operations (`op`). -/
def ops : Array String :=
  #["type", "backspace", "undo", "redo", "save", "switch", "reload", "replace", "restore",
    "reopen", "restart", "death", "import", "build", "wait", "disk", "gone", "nosetup",
    "rename", "renameFolder", "trust", "replacedBetween", "replacedWaiting", "retarget",
    "toolchain", "lakefile", "rapid", "silence", "answer", "late", "depfile"]

/-- The index of a Lean tab of `s` other than the shown one, if any. -/
def hiddenLean (s : State) : Option Nat :=
  (List.range s.docs.size).find? fun i => i != s.active && s.docs[i]!.lang.hasEngine

/-- Operation `k` on `sh`, the way a user or the world does it. -/
def Run.op (run : Run) (sh : Shell) (k : Nat) : IO Shell := do
  let pf := platformOf run.b
  let s := sh.st
  match ops[k]! with
  | "type" =>
    -- mostly harmless letters, so that files are clean often enough to show both marks
    let c := #['a', 'b', 'c', 'a', 'b', 'c', 'a', 'b', 'c', 'a', 'E', 'W', 'F', 'U', 'Z', 'S', 'N',
      'X', 'J', 'R', 'K'][← run.w.rand 21]!
    run.step sh #[.key (.char c) {}]
  | "backspace" => run.step sh #[.key .backspace {}]
  | "undo" => run.step sh #[.app (.command .undo)]
  | "redo" => run.step sh #[.app (.command .redo)]
  | "save" => run.step sh #[.app (.command .save)]
  | "switch" =>
    run.step sh #[.app (.command .nextTab)]
  | "reload" =>
    -- a Lean file changes on disk (a clean tab reloads it; a modified one is told)
    let i ← run.w.rand 2
    let p := s.docs[i]!.doc.path
    if !s.docs[i]!.lang.hasEngine then return sh
    let c := #["a", "b", "c", "E", "U", "W"][← run.w.rand 6]!
    -- (nothing when the path leads nowhere: a link to a folder that was renamed away)
    let wrote ← try IO.FS.writeFile p (withLineEnds s!"disk{c}" (← run.w.rand 1000)); pure true
      catch _ => pure false
    if !wrote then return sh
    runCmds run.hk pf sh #[.checkDisk true false]
  | "disk" =>
    -- another program rewrites a Lean file, of the shown tab or of a hidden one, and nothing
    -- tells the editor: the loop's own look at the disk has to notice
    let i ← run.w.rand 2
    if !s.docs[i]!.lang.hasEngine then return sh
    let c := #["a", "b", "c", "E", "W", "F"][← run.w.rand 6]!
    try IO.FS.writeFile s.docs[i]!.doc.path (withLineEnds s!"other{c}" (← run.w.rand 1000))
    catch _ => pure ()
    return sh
  | "gone" =>
    -- another program deletes a Lean file
    let i ← run.w.rand 2
    if !s.docs[i]!.lang.hasEngine then return sh
    try IO.FS.removeFile s.docs[i]!.doc.path catch _ => pure ()
    return sh
  | "replace" =>
    -- Replace in Files reaches a tab that is not shown
    let some i := hiddenLean s | return sh
    let d := s.docs[i]!
    let line := d.buf.getLine 0
    if line.isEmpty then return sh
    let hit : SearchHit := { path := d.doc.path, pos := ⟨0, 0⟩, len := 1, text := line }
    let (st, cs, _, _) := s.replaceInBufs #[(i, #[hit])] (#["E", "a", "b", "F"][← run.w.rand 4]!)
    runCmds run.hk pf { sh with st } cs
  | "restore" =>
    -- a recovery copy of a Lean file is restored into its tab (Open Folder with copies kept)
    let i ← run.w.rand 2
    let d := s.docs[i]!
    if !d.lang.hasEngine then return sh
    let it : RestoreItem :=
      { backup := { kind := .file, path := (s.absPath d.doc.path).toString,
                    text := s!"kept{#["a", "b", "E", "F"][← run.w.rand 4]!}{← run.w.rand 1000}\n" },
        copy := "/tmp/verdict-oracle-copy" }
    run.step sh #[.app (.backupsLoaded s.tree.root #[it] #[])]
  | "reopen" =>
    -- the shown Lean tab, when saved, is closed and its file opened again
    if !s.cur.lang.hasEngine || s.doc.dirty || s.docs.size < 3 then return sh
    let p := s.doc.path
    -- (not a file another tab names too: its engine stays with that tab)
    let rp ← realOf p
    if (← s.docs.filterM fun d => return (← realOf d.doc.path) == rp).size > 1 then return sh
    let sh ← run.step sh #[.app (.command .closeTab)]
    if sh.st.docs.any (·.doc.path == p) then return sh
    -- (opened again at once, or once the bridge let the closed tab's engine go)
    let mut sh := sh
    for _ in [0:(← run.w.rand 3) * 200] do
      IO.sleep 1
      sh ← run.step sh
    runCmds run.hk pf sh #[.openFile p]
  | "restart" => run.step sh #[.app (.command .restartEngine)]
  | "death" =>
    -- a worker dies, the shown tab's or a hidden one's
    -- (what it had finished stays a fact; that it is dead is another)
    let sims ← registry.get
    if let some (_, sim) := sims[← run.w.rand sims.size]? then
      sim.modify fun x => { x with alive := false, deadReads := 0 }
    -- the bridge reads the shown tab's engine at its next poll: the mark may stand that long
    run.step sh
  | "import" =>
    run.w.inputs.modify (· + 1)
    return sh
  | "build" =>
    -- a build IDEiL started ended (what the poll does when it sees the build's end)
    run.br.loc.modify EngineBridge.afterBuild
    return sh
  | "nosetup" =>
    -- Lake's answer for the shown Lean file turns out to be none (its lookup took too long, was
    -- stopped, named imports that are not built), as a late answer tells the bridge: what its
    -- engine finished was made without the project's settings. Then Lake answers after all.
    if !s.cur.lang.hasEngine then return sh
    let some sim ← simFor (← registry.get) s.doc.path | return sh
    let info := (← run.br.sh.project.get).getD {}
    sim.modify ({ · with noSetup := true })
    run.br.sh.project.set (some { info with warning? := some "Lake gave no answer" })
    let sh ← run.settle sh "nosetup"
    sim.modify ({ · with noSetup := false })
    let info := (← run.br.sh.project.get).getD {}
    run.br.sh.project.set (some { info with warning? := none })
    return sh
  | "rename" =>
    -- the Explorer renames the file of a Lean tab, the shown one's or a hidden one's
    let d := s.docs[← run.w.rand 2]!
    if !d.lang.hasEngine then return sh
    let name := d.doc.path.fileName.getD ""
    let other := if name.endsWith "Moved.lean" then (name.dropEnd 10).toString ++ ".lean"
      else (name.dropEnd 5).toString ++ "Moved.lean"
    run.rename sh d.doc.path ((d.doc.path.parent.getD "/") / other)
  | "renameFolder" =>
    -- the Explorer renames the folder that holds the Lean files
    let some dir := s.docs[0]!.doc.path.parent | return sh
    let other := if dir.fileName == some "src" then "moved" else "src"
    run.rename sh dir ((dir.parent.getD "/") / other)
  | "trust" =>
    -- Stop Trusting: once the product is at rest every Lean tab says restricted and none keeps
    -- a positive mark (the oracle's own check at rest); then Trust again
    let sh ← run.stopTrusting sh
    discard <| run.assert sh .step "trust"
    let sh ← run.settle sh "trust"
    for j in [0:sh.st.docs.size] do
      if sh.st.docs[j]!.lang.hasEngine && sh.st.tabCheck? j != some .restricted then
        run.bad.modify (·.push s!"after Stop Trusting (at rest): tab {j} shows \
          {repr (sh.st.tabCheck? j)}, not the restricted mark")
    run.trustAgain sh
  | "replacedBetween" =>
    -- the inputs change and an engine, the shown tab's or a hidden one's, replaces its worker by
    -- itself; the new worker has finished when its status is next read
    let sims ← registry.get
    let some (_, sim) := sims[← run.w.rand sims.size]? | return sh
    run.w.inputs.modify (· + 1)
    run.replaceWorker sim 0
    -- the bridge reads the shown tab's engine, and holds the hidden tabs against theirs, at its
    -- next poll: a mark may stand that long
    run.step sh
  | "replacedWaiting" => run.replaceWithAnswerWaiting sh
  | "retarget" =>
    -- the link a tab was opened through is given the other checkout as its target, whose copy of
    -- the file holds the same text: nothing on the tab's path changes but the file it leads to
    retarget s.tree.root
    -- the bridge reads the tabs' paths again at its next poll: a mark may stand that long
    run.step sh
  | "toolchain" =>
    -- the project's `lean-toolchain` is rewritten: an engine created before it reads the old one
    let f := s.tree.root / "lean-toolchain"
    if !(← f.pathExists) then return sh
    run.w.settings.modify (· + 1)
    -- (another text than the file has, naming the same toolchain)
    let more := (← IO.FS.readFile f).endsWith "\n\n"
    IO.FS.writeFile f (Ideil.Project.ideilToolchain ++ (if more then "\n" else "\n\n"))
    return sh
  | "lakefile" =>
    -- the project's lakefile is rewritten: an engine created before it has the old settings
    let f := s.tree.root / "lakefile.toml"
    if !(← f.pathExists) then return sh
    let n ← run.w.settings.modifyGet fun n => (n + 1, n + 1)
    IO.FS.writeFile f (lakefileText n)
    return sh
  | "silence" =>
    -- a worker, the shown tab's or a hidden one's, stops answering (it is stopped, or hangs);
    -- nothing tells the editor
    let sims ← registry.get
    if let some (_, sim) := sims[← run.w.rand sims.size]? then
      sim.modify fun x => if x.alive then { x with silent := true } else x
    return sh
  | "answer" =>
    -- every worker that did not answer goes on
    for (_, sim) in ← registry.get do sim.modify ({ · with silent := false })
    return sh
  | "late" =>
    -- a worker's answers about its inputs are held back past the time the product waits for
    -- them (sometimes the inputs change meanwhile), the product comes to rest without them, and
    -- then they arrive, saying what was true when they were asked
    let sims ← registry.get
    let some (_, sim) := sims[← run.w.rand sims.size]? | return sh
    sim.modify ({ · with holdInputs := true })
    let mut sh ← run.step sh
    if (← run.w.rand 2) == 0 then run.w.inputs.modify (· + 1)
    if (← run.w.rand 3) == 0 then sh ← run.step sh #[.app (.command .nextTab)]
    sh ← run.settle sh "late"
    sim.modify ({ · with holdInputs := false })
    return sh
  | "depfile" =>
    -- the lakefile of a package the project requires by path is rewritten
    let f := s.tree.root / "dep" / "lakefile.toml"
    if !(← f.pathExists) then return sh
    let n ← run.w.settings.modifyGet fun n => (n + 1, n + 1)
    IO.FS.writeFile f (depLakefileText n)
    return sh
  | "rapid" =>
    -- several presses of Next Tab with no rest between them: all before the next poll, or with
    -- one poll after each (a switch asked for before the one before it was carried out)
    let k := 2 + (← run.w.rand 5)
    if (← run.w.rand 2) == 0 then
      run.step sh (Array.replicate k (.app (.command .nextTab)))
    else
      let mut sh := sh
      for _ in [0:k] do
        sh ← run.step sh #[.app (.command .nextTab)]
        discard <| run.assert sh .step "rapid"
      return sh
  | _ => return sh

/-- The run: `n` random operations from `seed` over two Lean tabs and a Markdown tab; the loop
looks at the disk on every step (`diskPollMs`: 0), or never when a run plants a loop that does not
look. The violations (at most eight), and the weak and strong positive marks seen. -/
def explore (seed n : Nat) (diskPollMs : Nat := 0) : IO (Array String × Nat × Nat × Array Nat) :=
  withTempDir fun dir => do
    let old ← Ideil.Project.Trust.override.get
    Ideil.Project.Trust.override.set (some .off)
    try
      let files ← wideFiles dir "alpha\n" "beta\n"
      let (a, b, c) := (files[0]!, files[1]!, files[4]!)
      let s0 : State := { docs := ← files.mapM load, active := 2, cols := 100,
                          rows := 30, tree := { root := dir, cwd := dir } }
      -- (the wait for an engine's answer about its inputs is the product's own, and short here: a
      -- run meets several workers that give none; an answer that a loaded machine delays past it
      -- costs a mark, never grants one)
      let br ← newBridge
        { kind := .supervised, debounceMs := 0, autoRestartDelayMs := 0, inputsPollMs := 0,
          holdMs := 0, inputsAnswerMs := 300 }
        s0.doc.path
      let r ← Stub.new 100 30
      let w : World := { inputs := ← IO.mkRef 0, seed := ← IO.mkRef seed,
                          settings := ← IO.mkRef 0 }
      let run0 : Run := { r, b := Stub.backend r, br, hk := EngineBridge.hooks br, w,
                          bad := ← IO.mkRef #[],
                          seen := ← IO.mkRef (0, 0) }
      let simA ← IO.mkRef ({} : Sim)
      let simB ← IO.mkRef ({} : Sim)
      let simC ← IO.mkRef ({} : Sim)
      keep w simA a
      keep w simB b
      keep w simC c
      let run := run0
      run.hk.onOpen s0
      let mut sh : Shell := { st := s0, diskPollMs }
      sh ← run.settle sh "the start"
      let mut used : Array Nat := Array.replicate ops.size 0
      for _ in [0:n] do
        -- typing, saving and switching more often than the rest
        let pick ← w.rand (ops.size + 11)
        let k := if pick < ops.size then pick
          else #[0, 0, 1, 4, 4, 4, 4, 5, 5, 14, 14][pick - ops.size]!
        used := used.modify k (· + 1)
        sh ← run.op sh k
        discard <| run.assert sh .step ops[k]!
        sh ← run.settle sh ops[k]!
        if (← run.bad.get).size ≥ 8 then break
      run.hk.onQuit
      let (weak, strong) ← run.seen.get
      return (← run.bad.get, weak, strong, used)
    finally Ideil.Project.Trust.override.set old

/-! ## A forced order: a re-check's answer against an edit and its save -/

/-- One order of events that a random run meets only under load, forced with the stand-in's
holds. The file holds `alpha`, which the independent check accepts; its tab is shown with the
double tick. A save asks for its re-check again (on the run of the open, which is fresh: nothing
was handed to the engine since), and the stand-in holds the answer. Then an `F` is typed
(`Falpha`, a forgery: it elaborates, and the independent check rejects it), and the answer about
`alpha` reaches the bridge:

* `0`: before the `F`, so the poll that hands the new text to the engine finds the answer while
  that hand-over is still in flight;
* `1`: while the hand-over is in flight, found by the poll after the one that started it;
* `2`: after the hand-over ended.

Then `Falpha` is saved. In no order is the answer about `alpha` one about `Falpha`: the saved
`Falpha` gets the double tick from no answer, and its own re-check (of a fresh run) rejects it.
Returns the violations the oracle found, the tab's final mark, and whether the re-check that
answered was of `alpha` (the order was the forced one). -/
def forcedOrder (order : Nat) : IO (Array String × Option TabCheck × Bool) :=
  withTempDir fun dir => do
    let old ← Ideil.Project.Trust.override.get
    Ideil.Project.Trust.override.set (some .off)
    try
      let a := dir / "A.lean"
      let n0 := dir / "N.md"
      IO.FS.writeFile a "alpha\n"
      IO.FS.writeFile n0 "notes\n"
      let s0 : State := { docs := #[← load a, ← load n0], active := 1, cols := 100, rows := 30,
                          tree := { root := dir } }
      let br ← newBridge
        { kind := .supervised, debounceMs := 0, autoRestartDelayMs := 0, inputsPollMs := 0,
          holdMs := 0 }
        s0.doc.path
      let r ← Stub.new 100 30
      let w : World := { inputs := ← IO.mkRef 0, seed := ← IO.mkRef 7,
                          settings := ← IO.mkRef 0 }
      let sim ← IO.mkRef ({} : Sim)
      keep w sim a
      let run : Run := { r, b := Stub.backend r, br, hk := EngineBridge.hooks br, w,
                         bad := ← IO.mkRef #[],
                         seen := ← IO.mkRef (0, 0) }
      run.hk.onOpen s0
      let mut sh : Shell := { st := s0, diskPollMs := 0 }
      sh ← run.settle sh "the start"
      sh ← run.step sh #[.app (.command .nextTab)]
      sh ← run.settle sh "switch"
      sh ← run.tillPassed sh "switch"
      -- a save asks for the re-check of `alpha` again; its answer is held
      let before := (← sim.get).verifies
      sim.modify ({ · with holdAnswer := true })
      sh ← run.step sh #[.app (.command .save)]
      (sh, _) ← run.till sh "the re-check of alpha" fun _ => return (← sim.get).verifies > before
      let answered : IO Unit := do
        sim.modify ({ · with holdAnswer := false })
        for _ in [0:stepCap] do
          if (← br.sh.checkAnswer.get).isSome then break
          IO.sleep 1
      let raw (sh : Shell) (es : Array Event) : IO Shell := do
        r.events.set es
        let some sh ← IdeilGui.step run.b run.hk sh (pollMs := 0)
          | throw (IO.userError "the shell quit")
        discard <| Stub.take r
        discard <| run.assert sh .step "edit"
        return sh
      sim.modify ({ · with holdUpdate := true })
      if order == 0 then answered
      -- an `F` typed at the start: the poll starts its hand-over, which the stand-in holds
      sh ← raw sh #[.key (.char 'F') {}]
      if order == 1 then
        answered
        sh ← raw sh #[]
      sim.modify ({ · with holdUpdate := false })
      if order == 2 then
        sh ← run.step sh
        answered
      let of ← sim.get
      -- `Falpha` saved: until the bridge is at rest
      sh ← run.step sh #[.app (.command .save)]
      sh ← run.settle sh "the save of Falpha"
      run.hk.onQuit
      return (← run.bad.get, sh.st.tabCheck? 0, of.recheck == some ("alpha\n", 0, true))
    finally Ideil.Project.Trust.override.set old

/-- The checks of one order of `forcedOrder` (`orderOk`: the re-check that answered was of the
saved text before the edit; `markOk`: the names of the two checks). -/
def forcedCheck (check : Check) (order : Nat) (orderOk markOk : String) : IO Unit := do
  let (bad, mark, of) ← forcedOrder order
  check orderOk of ""
  check markOk (bad.isEmpty && !(mark matches some (.passed _))) s!"{repr mark} {bad.toList.take 2}"

/-- The three orders of `forcedOrder`: the answer about the saved text before an edit never gives
the edited text, saved, the stronger mark. -/
def forced (check : Check) : IO Unit := do
  forcedCheck check 0
    "verdict oracle: forced order, a re-check's answer before the edit, found while the new text \
      is on its way: the stand-in's re-check was of the saved text before the edit"
    "verdict oracle: forced order, a re-check's answer before the edit, found while the new text \
      is on its way: the text saved after the edit has no double tick from the answer about the \
      text before it"
  forcedCheck check 1
    "verdict oracle: forced order, a re-check's answer while the new text is on its way: the \
      stand-in's re-check was of the saved text before the edit"
    "verdict oracle: forced order, a re-check's answer while the new text is on its way: the text \
      saved after the edit has no double tick from the answer about the text before it"
  forcedCheck check 2
    "verdict oracle: forced order, a re-check's answer after the new text arrived: the stand-in's \
      re-check was of the saved text before the edit"
    "verdict oracle: forced order, a re-check's answer after the new text arrived: the text saved \
      after the edit has no double tick from the answer about the text before it"

/-! ## A forced order: an edit handed over and finished between two reads of the status -/

/-- Another order that a random run meets only under load: the hand-over of an edit starts and
ends, and the engine finishes the new text, between two reads of the engine's status, so the
bridge never reads "busy" for it. The state of that moment is made here as the poll leaves it
(the edit made by the reducer, then what the poll's hand-over of an edit does: the text marked
sent at its generation and given to the engine in an op, which has ended), since the race itself
cannot be forced from outside. A clean, re-checked `alpha` gets an `E` typed into it: the tab
must not go on to say "no errors or warnings reported" with the diagnostics of `alpha`. Returns
the violations and the tab's final mark. -/
def forcedFastOp : IO (Array String × Option TabCheck) :=
  withTempDir fun dir => do
    let old ← Ideil.Project.Trust.override.get
    Ideil.Project.Trust.override.set (some .off)
    try
      let a := dir / "A.lean"
      let n0 := dir / "N.md"
      IO.FS.writeFile a "alpha\n"
      IO.FS.writeFile n0 "notes\n"
      let s0 : State := { docs := #[← load a, ← load n0], active := 1, cols := 100, rows := 30,
                          tree := { root := dir } }
      let br ← newBridge
        { kind := .supervised, debounceMs := 0, autoRestartDelayMs := 0, inputsPollMs := 0,
          holdMs := 0 }
        s0.doc.path
      let r ← Stub.new 100 30
      let w : World := { inputs := ← IO.mkRef 0, seed := ← IO.mkRef 7,
                          settings := ← IO.mkRef 0 }
      let sim ← IO.mkRef ({} : Sim)
      keep w sim a
      let run : Run := { r, b := Stub.backend r, br, hk := EngineBridge.hooks br, w,
                         bad := ← IO.mkRef #[],
                         seen := ← IO.mkRef (0, 0) }
      run.hk.onOpen s0
      let mut sh : Shell := { st := s0, diskPollMs := 0 }
      sh ← run.settle sh "the start"
      sh ← run.step sh #[.app (.command .nextTab)]
      sh ← run.settle sh "switch"
      sh ← run.tillPassed sh "switch"
      -- the edit, by the reducer alone
      let (st, _) := sh.st.keyEvent (.char 'E')
      let text := EngineBridge.textOf st.buf st.doc.finalNewline
      let gen := some st.cur.editGen
      -- the poll's hand-over of it, begun and ended before the status is read again
      let v := (← br.loc.get).version + 1
      br.loc.modify ({ · with pending := false, version := v, sentLines := st.buf.lines,
                              sentGen := gen })
      EngineBridge.runOp br fun eng? => do
        if let some e := eng? then
          e.update v text
          EngineBridge.noteActive br text gen
      for _ in [0:stepCap] do
        if !(← br.sh.opBusy.get) then break
        IO.sleep 1
      -- and the engine has finished the new text when its status is next read
      sim.modify ({ · with wait := 0 })
      sh := { sh with st }
      sh ← run.settle sh "an edit handed over and finished between two polls"
      run.hk.onQuit
      return (← run.bad.get, sh.st.tabCheck? 0)
    finally Ideil.Project.Trust.override.set old

/-- `forcedFastOp`: the tab shows the error of the new text, and at no step a positive mark. -/
def forcedFast (check : Check) : IO Unit := do
  let (bad, mark) ← forcedFastOp
  check "verdict oracle: forced order, an edit handed over and finished between two reads of the \
      status: no positive mark with the diagnostics of the text before, and the error is shown"
    (bad.isEmpty && (mark matches some (.errors _ _))) s!"{repr mark} {bad.toList.take 2}"

/-! ## A forced order: an engine started again on changed inputs, finished before its statuses -/

/-- A third order that a random run meets only under load. A clean, saved, re-checked `Ualpha`
holds the double tick on its tab and the tick beside its declaration (a `U` is an error only
while the inputs' version is odd). Then the import changes; the engine is asked, answers that its
inputs changed and starts again on the new ones, where the text is an error. The stand-in holds
its declaration statuses (`Sim.holdStatus`), so the engine's finished check of the new run is
reported while the statuses the tab holds are still those of the run before, a second checker's
acceptance in them. Returns the marks before, whether the engine item was `ready` for the new run
while the statuses were held (the order was the forced one), how many steps showed a tick in the
gutter after the engine had started again, the violations the oracle found, and the tab's and
the gutter's marks at the end. -/
def forcedRestartRun : IO (Option TabCheck × Option Chrome.MarkKind × Bool × Nat ×
    Array String × Option TabCheck × Option Chrome.MarkKind) :=
  withTempDir fun dir => do
    let old ← Ideil.Project.Trust.override.get
    Ideil.Project.Trust.override.set (some .off)
    try
      let a := dir / "A.lean"
      let n0 := dir / "N.md"
      IO.FS.writeFile a "Ualpha\n"
      IO.FS.writeFile n0 "notes\n"
      let s0 : State := { docs := #[← load a, ← load n0], active := 1, cols := 100, rows := 30,
                          tree := { root := dir } }
      let br ← newBridge
        { kind := .supervised, debounceMs := 0, autoRestartDelayMs := 0, inputsPollMs := 0,
          holdMs := 0 }
        s0.doc.path
      let r ← Stub.new 100 30
      let w : World := { inputs := ← IO.mkRef 0, seed := ← IO.mkRef 7,
                          settings := ← IO.mkRef 0 }
      let sim ← IO.mkRef ({} : Sim)
      keep w sim a
      let run : Run := { r, b := Stub.backend r, br, hk := EngineBridge.hooks br, w,
                         bad := ← IO.mkRef #[],
                         seen := ← IO.mkRef (0, 0) }
      run.hk.onOpen s0
      let mut sh : Shell := { st := s0, diskPollMs := 0 }
      sh ← run.step sh #[.app (.command .nextTab)]
      let gutter (sh : Shell) := (Chrome.declMark sh.st 0).map (·.2)
      sh ← run.tillPassed sh "the start"
      sh ← run.tillTick sh "the start"
      let before := (sh.st.tabCheck? 0, gutter sh)
      -- the import changes, and the statuses of the run that follows are held
      sim.modify ({ · with holdStatus := true })
      w.inputs.modify (· + 1)
      let mut ticks := 0
      let mut order := false
      for _ in [0:stepCap] do
        IO.sleep 1
        sh ← run.step sh
        let restarted := (← sim.get).loaded == 1
        if restarted && gutter sh == some .proved then ticks := ticks + 1
        if restarted then discard <| run.assert sh .step "an import changed"
        -- the engine's finished check of the new run is on record: the forced moment
        if restarted && (sh.st.verdictOf sh.st.docs[0]!).engine ==
            some (.ready, sh.st.docs[0]!.editGen) then
          order := true
          break
      -- a few more steps of that moment, then the statuses arrive
      for _ in [0:10] do
        IO.sleep 1
        sh ← run.step sh
        if gutter sh == some .proved then ticks := ticks + 1
        discard <| run.assert sh .step "an import changed"
      sim.modify ({ · with holdStatus := false })
      for _ in [0:stepCap] do
        if gutter sh == some .failed then break
        IO.sleep 1
        sh ← run.step sh
        if gutter sh == some .proved then ticks := ticks + 1
        discard <| run.assert sh .step "an import changed"
      sh ← run.settle sh "an import changed"
      run.hk.onQuit
      return (before.1, before.2, order, ticks, ← run.bad.get, sh.st.tabCheck? 0, gutter sh)
    finally Ideil.Project.Trust.override.set old

/-- The checks of `forcedRestartRun`: the acceptance of the run before a restart is never shown
beside a declaration of the run after it. -/
def forcedRestart (check : Check) : IO Unit := do
  let (tab0, gutter0, order, ticks, bad, tab1, gutter1) ← forcedRestartRun
  check "verdict oracle: forced order, an engine that starts again on changed inputs: the \
      re-checked tab has the double tick and its gutter the tick, and the engine's finished check \
      of the new run is reported while its statuses are held (the controls of the next check)"
    ((tab0 matches some (.passed _)) && gutter0 == some .proved && order)
    s!"{repr tab0} {repr gutter0} {order}"
  check "verdict oracle: forced order, an engine that starts again on changed inputs: no step \
      shows the tick of the run before beside the declaration, and the oracle finds no mark to \
      refuse"
    (ticks == 0 && bad.isEmpty) s!"{ticks} steps with a tick; {bad.toList.take 2}"
  check "verdict oracle: forced order, an engine that starts again on changed inputs: with the \
      statuses of the new run the tab and the gutter both show the error"
    ((tab1 matches some (.errors _ _)) && gutter1 == some .failed) s!"{repr tab1} {repr gutter1}"

/-! ## A tab shown while an operation is held -/

/-- One step of the real loop with the events `es`, a poll in it, without waiting for an op of
the bridge that is in flight (`Run.step` waits): the steps of a forced order whose op is held. -/
def Run.stepHeld (run : Run) (sh : Shell) (es : Array Event := #[]) : IO Shell := do
  run.r.events.set es
  let some sh ← IdeilGui.step run.b run.hk sh (pollMs := 0)
    | throw (IO.userError "the shell quit")
  discard <| Stub.take run.r
  return sh

/-- A forced order of a visit: `alpha` and `beta` are each shown until the tick stands beside
their declaration; `beta` is in front. Its engine's next text is held on its way (`Sim.holdUpdate`)
and a character is typed, so an operation stays in flight; then `alpha` is shown. Until the held
text is let go the switch to `alpha` cannot begin, and `alpha`'s engine has said nothing of this
visit, while the tab still holds the declaration statuses of its last visit. Returns whether the
held moment was reached (the controls), how many steps of it showed a tick, a ring or a dash
beside `alpha`'s declaration, the violations the oracle found, and `alpha`'s tab and gutter marks
once the text was let go and the loop came to rest (the re-check's acceptance of its last visit is
not brought back in this order: the tab ends at the dash). -/
def heldVisitRun : IO (Bool × Nat × Array String × Option TabCheck × Option Chrome.MarkKind) :=
  withTempDir fun dir => do
    let old ← Ideil.Project.Trust.override.get
    Ideil.Project.Trust.override.set (some .off)
    try
      let a := dir / "A.lean"
      let b := dir / "B.lean"
      IO.FS.writeFile a "alpha\n"
      IO.FS.writeFile b "beta\n"
      let s0 : State := { docs := #[← load a, ← load b], active := 0, cols := 100, rows := 30,
                          tree := { root := dir } }
      let br ← newBridge
        { kind := .supervised, debounceMs := 0, autoRestartDelayMs := 0, inputsPollMs := 0,
          holdMs := 0 }
        s0.doc.path
      let r ← Stub.new 100 30
      let w : World := { inputs := ← IO.mkRef 0, seed := ← IO.mkRef 7,
                          settings := ← IO.mkRef 0 }
      let simA ← IO.mkRef ({} : Sim)
      let simB ← IO.mkRef ({} : Sim)
      keep w simA a
      keep w simB b
      let run : Run := { r, b := Stub.backend r, br, hk := EngineBridge.hooks br, w,
                         bad := ← IO.mkRef #[], seen := ← IO.mkRef (0, 0) }
      run.hk.onOpen s0
      let mut sh : Shell := { st := s0, diskPollMs := 0 }
      let gutter (sh : Shell) := (Chrome.declMark sh.st 0).map (·.2)
      sh ← run.tillPassed sh "alpha shown" 0
      sh ← run.tillTick sh "alpha shown"
      sh ← run.step sh #[.app (.command .nextTab)]
      sh ← run.tillPassed sh "beta shown" 1
      sh ← run.tillTick sh "beta shown"
      sh ← run.settle sh "beta shown"
      -- beta's next text held on its way: the op stays in flight
      simB.modify ({ · with holdUpdate := true })
      sh ← run.stepHeld sh #[.key (.char 'x') {}]
      let mut held := false
      for _ in [0:stepCap] do
        if ← run.br.sh.opBusy.get then
          held := true
          break
        IO.sleep 1
        sh ← run.stepHeld sh
      sh ← run.stepHeld sh #[.app (.command .nextTab)]
      let mut marks := 0
      for _ in [0:200] do
        IO.sleep 1
        sh ← run.stepHeld sh
        held := held && (← run.br.sh.opBusy.get) && sh.st.active == 0
        if held && (gutter sh == some .elaborated || gutter sh == some .proved) then
          marks := marks + 1
      simB.modify ({ · with holdUpdate := false })
      sh ← run.settle sh "the held text let go"
      run.hk.onQuit
      return (held, marks, ← run.bad.get, sh.st.tabCheck? 0, gutter sh)
    finally Ideil.Project.Trust.override.set old

/-- The checks of `heldVisitRun`: no mark of an earlier visit stands beside a declaration of a
tab whose engine has confirmed nothing of this visit. -/
def heldVisit (check : Check) : IO Unit := do
  let (held, marks, bad, tab, gutter) ← heldVisitRun
  check "verdict oracle: forced order, a tab shown while an op is held: the op stayed in flight \
      with the tab in front (the control of the next check)" held ""
  check "verdict oracle: forced order, a tab shown while an op is held: no step shows a tick, a \
      ring or a dash beside its declaration, and the oracle finds no mark to refuse"
    (marks == 0 && bad.isEmpty) s!"{marks} steps with a mark; {bad.toList.take 2}"
  check "verdict oracle: forced order, a tab shown while an op is held: once it is let go the tab \
      shows its finished check again, and its gutter the same (the tick with the double tick, the \
      dash with the dash)"
    (((tab matches some (.passed _)) && gutter == some .proved) ||
      ((tab matches some (.elaborated _)) && gutter == some .elaborated))
    s!"{repr tab} {repr gutter}"

/-! ## Lake gave no answer for the file -/

/-- A clean, saved, re-checked `alpha` holds the double tick. Then Lake's answer for the file
arrives late and is no answer (its lookup was stopped, took too long, failed), as the bridge
records it (`ProjectInfo.warning?`): the engine's finished check was made without the project's
settings. Returns the tab's mark before, the positive marks seen in any step after, the mark it
settles on, and the mark after an `E` is typed (an error found that way is still an error). -/
def noSettingsRun :
    IO (Option TabCheck × Nat × Option TabCheck × Option TabCheck × Option TabCheck × Bool) :=
  withTempDir fun dir => do
    let old ← Ideil.Project.Trust.override.get
    Ideil.Project.Trust.override.set (some .off)
    try
      let a := dir / "A.lean"
      let n0 := dir / "N.md"
      IO.FS.writeFile a "alpha\n"
      IO.FS.writeFile n0 "notes\n"
      let s0 : State := { docs := #[← load a, ← load n0], active := 1, cols := 100, rows := 30,
                          tree := { root := dir } }
      let br ← newBridge
        { kind := .supervised, debounceMs := 0, autoRestartDelayMs := 0, inputsPollMs := 0,
          holdMs := 0 }
        s0.doc.path
      let r ← Stub.new 100 30
      let w : World := { inputs := ← IO.mkRef 0, seed := ← IO.mkRef 7,
                          settings := ← IO.mkRef 0 }
      let sim ← IO.mkRef ({} : Sim)
      keep w sim a
      let run : Run := { r, b := Stub.backend r, br, hk := EngineBridge.hooks br, w,
                         bad := ← IO.mkRef #[],
                         seen := ← IO.mkRef (0, 0) }
      run.hk.onOpen s0
      let mut sh : Shell := { st := s0, diskPollMs := 0 }
      sh ← run.settle sh "the start"
      sh ← run.step sh #[.app (.command .nextTab)]
      sh ← run.settle sh "switch"
      sh ← run.tillPassed sh "switch"
      let before := sh.st.tabCheck? 0
      -- the file's own answer from Lake still to come (an engine started from the project
      -- record): no positive mark on the tab or in the gutter until it arrives
      let pending ← IO.Promise.new (α := Except IO.Error Ideil.Project.SetupResult)
      let info0 := (← br.sh.project.get).getD {}
      br.sh.project.set (some { info0 with check? := some pending.result! })
      let mut awaitingBad := false
      let mut awaiting : Option TabCheck := none
      -- the poll of the first step reads the record: from that step on nothing positive
      for _ in [0:40] do
        IO.sleep 1
        sh ← run.step sh
        awaiting := sh.st.tabCheck? 0
        let gutter := (Chrome.declMark sh.st 0).map (·.2)
        if (awaiting matches some (.passed _) | some (.elaborated _)) ||
            gutter == some .proved || gutter == some .elaborated then awaitingBad := true
      br.sh.project.set (some info0)
      pending.resolve (.ok {})
      sh ← run.tillPassed sh "Lake's answer"
      let back := sh.st.tabCheck? 0 matches some (.passed _)
      -- Lake's late answer: none
      let info := (← br.sh.project.get).getD {}
      br.sh.project.set (some { info with warning? := some "Lake's lookup was stopped" })
      let mut positive := 0
      -- the poll of the first step reads the record: from that step on nothing positive
      for _ in [0:40] do
        IO.sleep 1
        sh ← run.step sh
        if sh.st.tabCheck? 0 matches some (.passed _) | some (.elaborated _) then
          positive := positive + 1
      let settled := sh.st.tabCheck? 0
      sh ← run.step sh #[.key (.char 'E') {}]
      sh ← run.settle sh "typing"
      let typed := sh.st.tabCheck? 0
      run.hk.onQuit
      return (before, positive, settled, typed, awaiting, !awaitingBad && back)
    finally Ideil.Project.Trust.override.set old

/-- The checks of `noSettingsRun`: a finished check that was made without the project's settings
is never a positive mark, whatever a second checker said of it. -/
def noSettings (check : Check) : IO Unit := do
  let (before, positive, settled, typed, awaiting, awaitingOk) ← noSettingsRun
  check "verdict oracle: while the file's own answer from Lake is still to come, the tab reads as \
      in the check, and neither it nor the gutter shows a tick or a dash; then the double tick is \
      back"
    (awaitingOk && awaiting matches some (.checking _)) s!"{repr awaiting} {awaitingOk}"
  check "verdict oracle: without a project warning the clean, saved, re-checked tab holds the \
      double tick (the control of the next check)" (before matches some (.passed _))
    s!"{repr before}"
  check "verdict oracle: once Lake's answer for the file is no answer, the tab says it was \
      checked without the project's settings and shows no positive mark again"
    (positive == 0 && settled matches some (.noProject _)) s!"{positive} {repr settled}"
  check "verdict oracle: an error found without the project's settings is still shown as an \
      error" (typed matches some (.errors _ _)) s!"{repr typed}"

/-! ## Statuses without an engine item -/

/-- A tab brought to the double tick through the loop, then taken as a tab has it of which no
engine item was ever reported: its declaration statuses (a second checker's acceptance in them)
kept, its verdict empty, its stand-in a worker that never finished a text. Returns the gutter's
mark and the oracle's finding before, and both after. -/
def noEngineItemRun :
    IO (Option Chrome.MarkKind × Option String × Option Chrome.MarkKind × Option String ×
      Bool) :=
  withTempDir fun dir => do
    let old ← Ideil.Project.Trust.override.get
    Ideil.Project.Trust.override.set (some .off)
    try
      let a := dir / "A.lean"
      let n0 := dir / "N.md"
      IO.FS.writeFile a "alpha\n"
      IO.FS.writeFile n0 "notes\n"
      let s0 : State := { docs := #[← load a, ← load n0], active := 1, cols := 100, rows := 30,
                          tree := { root := dir } }
      let br ← newBridge
        { kind := .supervised, debounceMs := 0, autoRestartDelayMs := 0, inputsPollMs := 0,
          holdMs := 0 }
        s0.doc.path
      let r ← Stub.new 100 30
      let w : World := { inputs := ← IO.mkRef 0, seed := ← IO.mkRef 7,
                          settings := ← IO.mkRef 0 }
      let sim ← IO.mkRef ({} : Sim)
      keep w sim a
      let run : Run := { r, b := Stub.backend r, br, hk := EngineBridge.hooks br, w,
                         bad := ← IO.mkRef #[],
                         seen := ← IO.mkRef (0, 0) }
      run.hk.onOpen s0
      let mut sh : Shell := { st := s0, diskPollMs := 0 }
      sh ← run.settle sh "the start"
      sh ← run.step sh #[.app (.command .nextTab)]
      sh ← run.settle sh "switch"
      sh ← run.tillTick sh "switch"
      let before := (Chrome.declMark sh.st 0).map (·.2)
      let beforeBad ← violation w #[some sim] sh.st 0 .step
      -- nothing reported of the document, and in truth no engine finished its text
      let hasStatuses := sh.st.docs[0]!.declStatus.isSome
      let st := LeanTests.Support.saidAt sh.st 0 fun _ _ => {}
      sim.modify fun x => { x with alive := false, finished := none, recheck := none }
      let after := (Chrome.declMark st 0).map (·.2)
      let afterBad ← violation w #[some sim] st 0 .step
      run.hk.onQuit
      return (before, beforeBad, after, afterBad, hasStatuses)
    finally Ideil.Project.Trust.override.set old

/-- The checks of `noEngineItemRun`: statuses alone, with no engine item of the document, give
no tick in the gutter. -/
def noEngineItem (check : Check) : IO Unit := do
  let (before, beforeBad, after, afterBad, hasStatuses) ← noEngineItemRun
  check "verdict oracle: the re-checked shown tab has the gutter's tick, granted by the oracle \
      (the control of the next check)" (before == some .proved && beforeBad.isNone)
    s!"{repr before} {beforeBad}"
  check "verdict oracle: a document that keeps its statuses but of which no engine item was \
      reported shows no tick in the gutter, and the oracle finds no mark to refuse"
    (hasStatuses && after != some .proved && afterBad.isNone)
    s!"{repr after} {afterBad}"

/-! ## An operation on a hidden tab -/

/-- Two re-checked Lean tabs; the first is shown with the double tick on its tab and the tick in
its gutter, then Replace in Files changes the text of the hidden one, whose engine is handed the
new text by the pool's upkeep. Returns the shown tab's check state and gutter mark before, both
after the hand-over, the hidden tab's state after, and the oracle's violations. -/
def hiddenOpRun : IO (Option TabCheck × Option Chrome.MarkKind × Option TabCheck ×
    Option Chrome.MarkKind × Option TabCheck × Array String) :=
  withTempDir fun dir => do
    let old ← Ideil.Project.Trust.override.get
    Ideil.Project.Trust.override.set (some .off)
    try
      let a := dir / "A.lean"
      let b := dir / "B.lean"
      let n0 := dir / "N.md"
      IO.FS.writeFile a "alpha\n"
      IO.FS.writeFile b "beta\n"
      IO.FS.writeFile n0 "notes\n"
      let s0 : State := { docs := #[← load a, ← load b, ← load n0], active := 2, cols := 100,
                          rows := 30, tree := { root := dir } }
      let br ← newBridge
        { kind := .supervised, debounceMs := 0, autoRestartDelayMs := 0, inputsPollMs := 0,
          holdMs := 0 }
        s0.doc.path
      let r ← Stub.new 100 30
      let w : World := { inputs := ← IO.mkRef 0, seed := ← IO.mkRef 7,
                          settings := ← IO.mkRef 0 }
      let simA ← IO.mkRef ({} : Sim)
      let simB ← IO.mkRef ({} : Sim)
      keep w simA a
      keep w simB b
      let run : Run := { r, b := Stub.backend r, br, hk := EngineBridge.hooks br, w,
                         bad := ← IO.mkRef #[],
                         seen := ← IO.mkRef (0, 0) }
      run.hk.onOpen s0
      let mut sh : Shell := { st := s0, diskPollMs := 0 }
      sh ← run.settle sh "the start"
      -- each Lean tab shown once (the second so that its engine is kept with its view state),
      -- then the first again
      for _ in [0:4] do
        sh ← run.step sh #[.app (.command .nextTab)]
        sh ← run.settle sh "switch"
        if sh.st.cur.lang.hasEngine then sh ← run.tillPassed sh "switch" sh.st.active
      sh ← run.tillTick sh "switch"
      let before := (sh.st.tabCheck? 0, (Chrome.declMark sh.st 0).map (·.2))
      -- Replace in Files reaches the hidden tab; the upkeep (every quarter of a second) hands
      -- its engine the new text in an op of its own
      sh ← run.op sh (ops.findIdx? (· == "replace")).get!
      sh ← run.settle sh "replace"
      let handed := (← simB.get).held != "beta\n"
      let after := (sh.st.tabCheck? 0, (Chrome.declMark sh.st 0).map (·.2))
      let hidden := if handed then sh.st.tabCheck? 1 else none
      run.hk.onQuit
      return (before.1, before.2, after.1, after.2, hidden, ← run.bad.get)
    finally Ideil.Project.Trust.override.set old

/-- The checks of `hiddenOpRun`: an operation on a hidden tab's engine leaves the shown tab's
still-valid verdict where it was, on its tab and in its gutter alike. -/
def hiddenOp (check : Check) : IO Unit := do
  let (tab0, gutter0, tab1, gutter1, hidden, bad) ← hiddenOpRun
  check "verdict oracle: the shown, re-checked tab has the double tick and its gutter the tick \
      (the control of the next check)"
    ((tab0 matches some (.passed _)) && gutter0 == some .proved) s!"{repr tab0} {repr gutter0}"
  check "verdict oracle: after the engine of a hidden tab was handed a changed text, the shown \
      tab keeps its double tick and its gutter keeps the tick: the two agree"
    ((tab1 matches some (.passed _)) && gutter1 == some .proved && bad.isEmpty)
    s!"{repr tab1} {repr gutter1} {bad.toList.take 2}"
  check "verdict oracle: the hidden tab whose text changed shows no positive mark"
    (hidden.isSome && !(hidden matches some (.passed _) | some (.elaborated _)))
    s!"{repr hidden}"

/-! ## An engine that goes away, or starts another run -/

/-- A scene for the cases below: `A.lean` (text `ta`) and `B.lean` (`tb`) in the folder `src` of a
temporary folder, and a Markdown file; each Lean tab is shown once, so that both are re-checked
with their engines kept, and `A.lean` is shown at the end. `k` gets the run, the shell and the
temporary folder. Workspace trust is switched off for the scene and put back after it.
`answerMs`: how long the bridge waits for an engine's answer about its inputs
(`Config.inputsAnswerMs`). -/
def withScene {α : Type} (ta tb : String) (k : Run → Shell → System.FilePath → IO α)
    (answerMs : Nat := 1500) : IO α :=
  withTempDir fun dir => do
    let old ← Ideil.Project.Trust.override.get
    Ideil.Project.Trust.override.set (some .off)
    try
      IO.FS.createDirAll (dir / "src")
      let a := dir / "src" / "A.lean"
      let b := dir / "src" / "B.lean"
      let n0 := dir / "N.md"
      IO.FS.writeFile a ta
      IO.FS.writeFile b tb
      IO.FS.writeFile n0 "notes\n"
      let s0 : State := { docs := #[← load a, ← load b, ← load n0], active := 2, cols := 100,
                          rows := 30, tree := { root := dir, cwd := dir } }
      let br ← newBridge
        { kind := .supervised, debounceMs := 0, autoRestartDelayMs := 0, inputsPollMs := 0,
          holdMs := 0, inputsAnswerMs := answerMs }
        s0.doc.path
      let r ← Stub.new 100 30
      let w : World := { inputs := ← IO.mkRef 0, seed := ← IO.mkRef 7,
                          settings := ← IO.mkRef 0 }
      let simA ← IO.mkRef ({} : Sim)
      let simB ← IO.mkRef ({} : Sim)
      keep w simA a
      keep w simB b
      let run : Run := { r, b := Stub.backend r, br, hk := EngineBridge.hooks br, w,
                         bad := ← IO.mkRef #[],
                         seen := ← IO.mkRef (0, 0) }
      run.hk.onOpen s0
      let mut sh : Shell := { st := s0, diskPollMs := 0 }
      sh ← run.settle sh "the start"
      for _ in [0:4] do
        sh ← run.step sh #[.app (.command .nextTab)]
        sh ← run.settle sh "switch"
        if sh.st.cur.lang.hasEngine then sh ← run.tillPassed sh "switch" sh.st.active
      sh ← run.tillTick sh "switch"
      try k run sh dir finally run.hk.onQuit
    finally Ideil.Project.Trust.override.set old

/-- Whether check state `c` is a positive mark (the double tick or the dash). -/
def positive (c : Option TabCheck) : Bool := c matches some (.passed _) | some (.elaborated _)

/-- Shows the next tab (a worker started for its file when the bridge keeps none) and steps until
the product is at rest. -/
def Run.showNext (run : Run) (sh : Shell) (what : String) : IO Shell := do
  let sh ← run.step sh #[.app (.command .nextTab)]
  run.settle sh what

/-- An Explorer rename with two re-checked tabs, the first shown: of the hidden tab's file (`what =
0`), of the folder that holds both files (`1`), of the shown tab's file (`2`). `B.lean` holds a `U`:
an error once the inputs' version is odd. The shown file needs a fresh read under its new name
before a second checker can accept it, and the disk check makes it. After that, then after the
inputs changed, then with the hidden tab shown: the marks of both tabs at each of the three moments,
and the oracle's violations. -/
def renamedRun (what : Nat) :
    IO (Array (Option TabCheck × Option TabCheck) × Array String) :=
  withScene "alpha\n" "Ubeta\n" fun run sh dir => do
    let src := dir / "src"
    let (from_, to) := match what with
      | 0 => (src / "B.lean", src / "Beta.lean")
      | 1 => (src, dir / "moved")
      | _ => (src / "A.lean", src / "Alpha.lean")
    let marks (sh : Shell) := (sh.st.tabCheck? 0, sh.st.tabCheck? 1)
    let mut sh ← run.rename sh from_ to
    discard <| run.assert sh .step "a rename"
    sh ← run.settle sh "a rename"
    if what != 0 then
      let expected := if what == 1 then to / "A.lean" else to
      sh ← run.tillPassed sh "a renamed file read again"
      unless sh.st.cur.checkSource?.any (·.key.destination == expected) &&
          (← IO.FS.readFile expected) == "alpha\n" do
        run.bad.modify (·.push s!"no matching acknowledgment at {expected}")
    let m1 := marks sh
    run.w.inputs.modify (· + 1)
    sh ← run.settle sh "a rename, then an import"
    sh ← run.settle sh "a rename, then an import"
    let m2 := marks sh
    sh ← run.showNext sh "a rename, then the hidden tab shown"
    return (#[m1, m2, marks sh], ← run.bad.get)

/-- The checks of `renamedRun`: a tab whose file was renamed keeps no positive mark of the
engine that served the old name. -/
def renamed (check : Check) : IO Unit := do
  let (m, bad) ← renamedRun 0
  check "verdict oracle: the file of a hidden, re-checked tab renamed in the Explorer: at rest its \
      tab says its check is no longer confirmed, and the shown tab keeps its double tick"
    ((m[0]!.2 matches some (.unconfirmed _)) && (m[0]!.1 matches some (.passed _)))
    s!"{repr m[0]!}"
  check "verdict oracle: a renamed hidden tab shows no positive mark after its import changed, the \
      error once it is shown, and the oracle finds no mark to refuse"
    (!positive m[1]!.2 && (m[2]!.2 matches some (.errors _ _)) && bad.isEmpty)
    s!"{repr m[1]!.2} {repr m[2]!.2} {bad.toList.take 2}"
  let (m, bad) ← renamedRun 1
  check "verdict oracle: the folder of two re-checked tabs renamed in the Explorer: the hidden tab \
      says its check is no longer confirmed, the shown one is checked again under its new path, \
      and the hidden one shows its error once shown"
    ((m[0]!.2 matches some (.unconfirmed _)) && (m[0]!.1 matches some (.passed _)) &&
      !positive m[1]!.2 && (m[2]!.2 matches some (.errors _ _)) && bad.isEmpty)
    s!"{repr m} {bad.toList.take 2}"
  let (m, bad) ← renamedRun 2
  check "verdict oracle: the file of the shown, re-checked tab renamed in the Explorer: it is \
      checked again under its new name by a new worker, the hidden tab's engine stays and its \
      tab keeps the neutral mark, and the oracle finds no mark to refuse"
    ((m[0]!.1 matches some (.passed _)) && m[0]!.2 == some .seen &&
      !positive m[1]!.2 && bad.isEmpty)
    s!"{repr m} {bad.toList.take 2}"

/-- Stop Trusting with two re-checked tabs, the first shown; then Trust again; then the second
tab shown. The marks of both tabs at rest after each, and the oracle's violations. -/
def trustRun : IO (Array (Option TabCheck × Option TabCheck) × Array String) :=
  withScene "alpha\n" "beta\n" fun run sh _ => do
    let marks (sh : Shell) := (sh.st.tabCheck? 0, sh.st.tabCheck? 1)
    let mut sh ← run.stopTrusting sh
    discard <| run.assert sh .step "Stop Trusting"
    sh ← run.settle sh "Stop Trusting"
    let m1 := marks sh
    sh ← run.trustAgain sh
    sh ← run.settle sh "Trust"
    sh ← run.tillPassed sh "Trust" 0
    let m2 := marks sh
    sh ← run.showNext sh "Trust, then the hidden tab shown"
    sh ← run.tillPassed sh "Trust, then the hidden tab shown" 1
    return (#[m1, m2, marks sh], ← run.bad.get)

/-- The checks of `trustRun`: every tab of a folder that is no longer trusted says restricted. -/
def trust (check : Check) : IO Unit := do
  let (m, bad) ← trustRun
  check "verdict oracle: after Stop Trusting both re-checked tabs, the hidden one too, show the \
      restricted mark"
    (m[0]! == (some .restricted, some .restricted)) s!"{repr m[0]!}"
  check "verdict oracle: after Trust the shown tab is checked again and holds the double tick, the \
      hidden one shows no positive mark until it is shown and checked, and the oracle finds no \
      mark to refuse"
    ((m[1]!.1 matches some (.passed _)) && !positive m[1]!.2 &&
      (m[2]!.2 matches some (.passed _)) && bad.isEmpty)
    s!"{repr m[1]!} {repr m[2]!} {bad.toList.take 2}"

/-- A re-checked tab hidden, its file written again on disk with the very same text (a checkout of
the same commit, a copy over it), then shown again: its mark once it is shown and at rest, its
mark after a save, and the oracle's violations. The reload is a new generation of the tab's text,
handed to its engine afresh (`Engine.refresh`), so its first mark at rest rests on a new statement
of its engine and on a new re-check of that generation, as after an open. -/
def reloadedSameRun : IO (Option TabCheck × Option TabCheck × Array String) :=
  withScene "alpha\n" "beta\n" fun run sh dir => do
    let a := dir / "src" / "A.lean"
    let mut sh ← run.showNext sh "B shown"
    IO.sleep 5
    IO.FS.writeFile a "alpha\n"
    sh ← run.settle sh "A written again with its text"
    sh ← run.settle sh "A written again with its text"
    for _ in [0:3] do
      if sh.st.active == 0 then break
      sh ← run.showNext sh "A shown again"
    let shown := sh.st.tabCheck? 0
    sh ← run.step sh #[.app (.command .save)]
    sh ← run.settle sh "A saved"
    sh ← run.tillPassed sh "A saved" 0
    return (shown, sh.st.tabCheck? 0, ← run.bad.get)

/-- The checks of `reloadedSameRun`: a reload is a new generation, whatever its text, re-checked as
after an open. -/
def reloadedSame (check : Check) : IO Unit := do
  let (shown, saved, bad) ← reloadedSameRun
  check "verdict oracle: a hidden re-checked tab reloaded from disk with the same text is \
      re-checked when it is shown again, as after an open: the double tick of that new re-check, \
      never one of the generation before"
    ((shown matches some (.passed _)) && bad.isEmpty) s!"{repr shown} {bad.toList.take 2}"
  check "verdict oracle: the tick returns after the re-check (a save)"
    (saved matches some (.passed _)) s!"{repr saved}"

/-- A file whose one declaration the re-check does not judge (`J`: an `unsafe` one), the stand-in
checker accepting what it was given: typed into the shown re-checked tab and saved. At rest: the
tab's state, the gutter's mark beside the declaration, the words of a press on it, the bar's check
item, and the oracle's violations. -/
def unjudgedRun : IO (Option TabCheck × Option Chrome.MarkKind × String × String × Array String) :=
  withScene "alpha\n" "beta\n" fun run sh _ => do
    let mut sh ← run.step sh #[.key (.char 'J') {}]
    sh ← run.settle sh "J typed"
    sh ← run.step sh #[.app (.command .save)]
    sh ← run.settle sh "J saved"
    let (sh', _) ← run.till sh "J re-checked" fun sh =>
      return sh.st.tabCheck? 0 matches some (.partlyJudged ..)
    sh ← run.settle sh' "J re-checked"
    let words := ((Chrome.declShown sh.st 0).map State.declStatusText).getD ""
    return (sh.st.tabCheck? 0, (Chrome.declMark sh.st 0).map (·.2), words,
      checkShown sh.st, ← run.bad.get)

/-- The checks of `unjudgedRun`: con-leche's acceptance of what it judged is no tick over what it
did not judge, on the tab, beside the declaration, in a press's words or in the bar. -/
def unjudged (check : Check) : IO Unit := do
  let (tab, gutter, words, bar, bad) ← unjudgedRun
  check "verdict oracle: a declaration the re-check does not judge, in a file con-leche accepted: \
      the tab shows the neutral not-judged mark and no double tick, the gutter the not-judged \
      mark and no tick, a press says it was not judged, the bar has no tick"
    ((tab matches some (.partlyJudged 0 _)) && gutter == some .unjudged &&
      (words.splitOn "not judged by con-leche").length > 1 &&
      (bar.splitOn "✓").length == 1 && (bar.splitOn "not judged").length > 1 && bad.isEmpty)
    s!"{repr tab} {repr gutter} {repr words} {repr bar} {bad.toList.take 2}"

/-- The rule of the re-check's verdict on the answers the stand-in checker gives
(`checkerAnswer`, `Ideil.Kernel.Verify.judge`): only a whole count of every record written is an
acceptance. -/
def checkerRule (check : Check) : IO Unit := do
  let (recs, judged) := standInRecords
  let out (t : String) :=
    let (c, o, e) := checkerAnswer t
    (Ideil.Kernel.Verify.judge recs judged (some c) o e).outcome
  check "verdict oracle: the stand-in checker's answers, read by the product's rule: a clean text \
      is accepted; accepted 0, a short count, exit 1 with an exception and exit 3 are not; exit 1 \
      with the rejection wording rejects; exit 3 is no answer"
    (out "alpha" == .accepted && out "Zeta" == .error && out "Sigma" == .error &&
      out "Xi" == .error && out "Nu" == .noAnswer && out "Falpha" == .rejected)
    s!"{repr (out "alpha")} {repr (out "Zeta")} {repr (out "Sigma")} {repr (out "Xi")} \
      {repr (out "Nu")} {repr (out "Falpha")}"

/-- A worker the engine replaced by itself, with two re-checked tabs, the first (text `text`)
shown with the double tick and the gutter's tick. `how = 0`: the inputs change and the shown tab's
worker is replaced, the new one finished when its status is next read (the replacement falls
between two reads); `1`: the same while a re-check's answer of the worker before waits to be taken
(a letter typed and saved first); `2`: the hidden tab's worker is replaced after the inputs
changed; `3`: the same, and the new worker has finished the text before anything reads it.
Returns the shown tab's check state and gutter mark and the hidden tab's check state at rest,
the last re-check of the shown tab's worker, how many steps showed a tick in the gutter
while the worker's finished check was not of the present inputs, and the oracle's violations. -/
def replacedRun (how : Nat) (text : String) :
    IO (Option TabCheck × Option Chrome.MarkKind × Option TabCheck × Option (String × Nat × Bool) ×
      Array String) :=
  withScene text "Ubeta\n" fun run sh _ => do
    let sims ← registry.get
    let (some (_, simA), some (_, simB)) := (sims[0]?, sims[1]?)
      | throw (IO.userError "the scene has two stand-ins")
    let mut sh := sh
    match how with
    | 0 =>
      run.w.inputs.modify (· + 1)
      run.replaceWorker simA 0
      sh ← run.step sh
    | 1 => sh ← run.replaceWithAnswerWaiting sh
    | 2 =>
      run.w.inputs.modify (· + 1)
      run.replaceWorker simB 0
      sh ← run.step sh
    | _ =>
      run.w.inputs.modify (· + 1)
      run.replaceWorker simB 0 (done := true)
      sh ← run.step sh
    sh ← run.settle sh "a replaced worker"
    sh ← run.settle sh "a replaced worker"
    return (sh.st.tabCheck? 0, (Chrome.declMark sh.st 0).map (·.2), sh.st.tabCheck? 1,
      (← simA.get).recheck, ← run.bad.get)

/-- The checks of `replacedRun`: what a worker said before the engine replaced it is no verdict
of the run after it, and the new run's own check and re-check are asked for and shown. -/
def replaced (check : Check) : IO Unit := do
  -- a clean text: checked and re-checked again by the new worker, on the inputs it loaded
  let clean (how : Nat) : IO (Bool × String) := do
    let (tab, gutter, _, recheck, bad) ← replacedRun how "alpha\n"
    return ((tab matches some (.passed _)) && gutter == some .proved &&
        (recheck matches some (_, 1, true)) && bad.isEmpty,
      s!"{repr tab} {repr gutter} {repr recheck} {bad.toList.take 2}")
  -- a text the new inputs break: its error, and no tick or dash of the worker before
  let broken (how : Nat) : IO (Bool × String) := do
    let (tab, gutter, _, _, bad) ← replacedRun how "Ualpha\n"
    return ((tab matches some (.errors _ _)) && gutter == some .failed && bad.isEmpty,
      s!"{repr tab} {repr gutter} {bad.toList.take 2}")
  let (ok, got) ← clean 0
  check "verdict oracle: a worker the engine replaced by itself between two reads of its status: a \
      clean text is checked and re-checked again by the new worker, and the tab and the gutter \
      show the tick of that re-check" ok got
  let (ok, got) ← broken 0
  check "verdict oracle: a worker the engine replaced by itself between two reads of its status: a \
      text the new inputs break shows its error on the tab and beside its declaration, and no tick \
      or dash of the worker before" ok got
  let (ok, got) ← clean 1
  check "verdict oracle: a worker the engine replaced by itself while a re-check's answer of the \
      worker before waits: a clean text is checked and re-checked again by the new worker, and the \
      tab and the gutter show the tick of that re-check" ok got
  let (ok, got) ← broken 1
  check "verdict oracle: a worker the engine replaced by itself while a re-check's answer of the \
      worker before waits: a text the new inputs break shows its error on the tab and beside its \
      declaration, and no tick or dash of the worker before" ok got
  let (tab, _, hidden, _, bad) ← replacedRun 2 "alpha\n"
  check "verdict oracle: a hidden tab whose engine replaced its worker by itself on changed inputs \
      says that its engine started again (not that it was checked when last in front), and the \
      shown tab is checked again on them"
    ((tab matches some (.passed _)) && hidden == some (.unconfirmed EngineBridge.newRunWhy) &&
      bad.isEmpty)
    s!"{repr tab} {repr hidden} {bad.toList.take 2}"
  let (tab, _, hidden, _, bad) ← replacedRun 3 "alpha\n"
  check "verdict oracle: a hidden tab whose engine replaced its worker by itself, the new worker \
      finished before anything read it (the same version stated finished, its inputs the ones on \
      disk): the tab says that its engine started again, by the number of the run alone"
    ((tab matches some (.passed _)) && hidden == some (.unconfirmed EngineBridge.newRunWhy) &&
      bad.isEmpty)
    s!"{repr tab} {repr hidden} {bad.toList.take 2}"

/-! ## An engine that gives no answer -/

/-- The stand-ins of the scene's two Lean files (`withScene`): `A.lean`'s and `B.lean`'s. -/
def sceneSims : IO (IO.Ref Sim × IO.Ref Sim) := do
  let sims ← registry.get
  match sims[0]?, sims[1]? with
  | some (_, a), some (_, b) => return (a, b)
  | _, _ => throw (IO.userError "the scene has two stand-ins")

/-- Steps the loop until `done` holds of the shell, noting whether tab `i` showed a positive mark
on any step on the way (`stepCap` steps at most). The shell, whether such a mark was seen, and
whether `done` came to hold. -/
def Run.watch (run : Run) (sh : Shell) (what : String) (i : Nat) (done : Shell → IO Bool) :
    IO (Shell × Bool × Bool) := do
  let mut sh := sh
  let mut seen := false
  for _ in [0:stepCap] do
    if positive (sh.st.tabCheck? i) then seen := true
    if ← done sh then return (sh, seen, true)
    IO.sleep 1
    sh ← run.step sh
    discard <| run.assert sh .step what
  return (sh, seen, false)

/-- Whether the bridge is at rest with no round of questions in flight and no question out. -/
def Run.calm (run : Run) (sh : Shell) : IO Bool := do
  return (← EngineBridge.quiescent run.br sh.st) && !(← run.br.sh.inputsBusy.get) &&
    (← run.br.sh.inputsSilent.get).isEmpty

/-- A worker that stops answering, as a stopped process does: its status stays "finished", and
its questions get no answer. `B.lean` holds a `U` (an error once the inputs' version is odd).

* `hidden = false`: `B.lean` is shown with the double tick when its worker falls silent. At rest
  its mark and the mark beside its declaration (1). Then its import changes, another tab is shown
  and a third: whether `B.lean`'s tab showed a positive mark on any step after it was hidden (2).
  Then it is shown again, still without an answer (3), and its worker goes on (4).
* `hidden = true`: `A.lean` is shown and the worker of the hidden `B.lean` falls silent (1); its
  import changes (2); the worker goes on while the tab is still hidden (3); the tab is shown (4).

The marks of `B.lean`'s tab at (1), (3) and (4), the gutter's mark at (1) for the shown case,
whether a positive mark was seen from (2) on, and the oracle's violations. -/
def silentRun (hidden : Bool) :
    IO (Array (Option TabCheck) × Option Chrome.MarkKind × Bool × Array String) :=
  withScene (answerMs := 250) "alpha\n" "Ubeta\n" fun run sh _ => do
    let (_, simB) ← sceneSims
    let mut sh := sh
    if !hidden then
      sh ← run.showNext sh "B shown"
      sh ← run.tillPassed sh "B shown" 1
    simB.modify ({ · with silent := true })
    sh ← run.settle sh "a worker that gives no answer"
    let m1 := sh.st.tabCheck? 1
    let g1 := if hidden then none else (Chrome.declMark sh.st 0).map (·.2)
    run.w.inputs.modify (· + 1)
    let mut seen := false
    if !hidden then
      -- another tab shown, then a third: every step is looked at
      for _ in [0:2] do
        sh ← run.step sh #[.app (.command .nextTab)]
        let (sh', s', _) ← run.watch sh "a silent worker's tab hidden" 1 fun sh =>
          EngineBridge.quiescent run.br sh.st
        sh := sh'
        seen := seen || s'
      sh ← run.settle sh "a silent worker's tab hidden"
      seen := seen || positive (sh.st.tabCheck? 1)
      -- shown again, still without an answer
      sh ← run.showNext sh "a silent worker's tab shown again"
      let m3 := sh.st.tabCheck? 1
      simB.modify ({ · with silent := false })
      let (sh', s', _) ← run.watch sh "the worker goes on" 1 fun sh =>
        return sh.st.tabCheck? 1 matches some (.errors _ _)
      sh ← run.settle sh' "the worker goes on"
      return (#[m1, m3, sh.st.tabCheck? 1], g1, seen || s', ← run.bad.get)
    else
      sh ← run.settle sh "a silent hidden worker's import changed"
      seen := positive (sh.st.tabCheck? 1)
      simB.modify ({ · with silent := false })
      -- (its late answers arrive: nothing they say is read)
      let (sh', s', _) ← run.watch sh "a hidden worker goes on" 1 run.calm
      sh ← run.settle sh' "a hidden worker goes on"
      let m3 := sh.st.tabCheck? 1
      sh ← run.showNext sh "the hidden tab shown"
      let (sh', _, _) ← run.watch sh "the hidden tab shown" 1 fun sh =>
        return sh.st.tabCheck? 1 matches some (.errors _ _)
      return (#[m1, m3, sh'.st.tabCheck? 1], g1, seen || s' || positive m3, ← run.bad.get)

/-- An answer about the inputs that arrives after the bridge stopped waiting for it, saying what
was true when it was asked. `B.lean` (a `U`) is shown with the double tick; its worker's answers
are held; the bridge comes to rest without one (1); then its import changes and the held answer
("unchanged") is let go. Whether its tab showed a positive mark from then until it shows the
error, the marks at (1) and at the end, and the oracle's violations. -/
def lateRun : IO (Option TabCheck × Option TabCheck × Bool × Array String) :=
  withScene (answerMs := 60) "alpha\n" "Ubeta\n" fun run sh _ => do
    let (_, simB) ← sceneSims
    let mut sh ← run.showNext sh "B shown"
    sh ← run.tillPassed sh "B shown" 1
    let n0 := (← simB.get).asked
    simB.modify ({ · with holdInputs := true })
    -- (a question is out and held, and the bridge has stopped waiting for it)
    let (sh', _) ← run.till sh "a held answer" fun _ => return (← simB.get).asked > n0
    sh ← run.settle sh' "a held answer"
    let m1 := sh.st.tabCheck? 1
    run.w.inputs.modify (· + 1)
    simB.modify ({ · with holdInputs := false })
    let (sh', seen, _) ← run.watch sh "a late answer" 1 fun sh =>
      return sh.st.tabCheck? 1 matches some (.errors _ _)
    return (m1, sh'.st.tabCheck? 1, seen, ← run.bad.get)

/-- A hidden tab's engine is asked nothing: `A.lean` is shown and `B.lean` (a `U`) hidden, both
checked; `B.lean`'s import changes and the bridge comes to rest twice. How many questions about
its inputs `B.lean`'s worker was asked meanwhile, its tab's mark then; then its tab is shown: its
mark once it shows the error and whether, on any step on the way, it showed a positive mark or
its gutter a dash, a tick or a ring beside its declaration; and the oracle's violations. -/
def hiddenUnaskedRun :
    IO (Nat × Option TabCheck × (Option TabCheck × Bool) × Array String) :=
  withScene "alpha\n" "Ubeta\n" fun run sh _ => do
    let (_, simB) ← sceneSims
    let n0 := (← simB.get).asked
    run.w.inputs.modify (· + 1)
    let mut sh ← run.settle sh "a hidden tab's import changed"
    sh ← run.settle sh "a hidden tab's import changed"
    let asked := (← simB.get).asked - n0
    let m1 := sh.st.tabCheck? 1
    sh ← run.step sh #[.app (.command .nextTab)]
    -- from the press to the error: no positive mark on the tab, and no dash, tick or mark of a
    -- declaration being elaborated beside its declaration (the statuses of its last visit)
    let mut seen := false
    for _ in [0:stepCap] do
      let g := (Chrome.declMark sh.st 0).map (·.2)
      if positive (sh.st.tabCheck? 1) || g == some .elaborated || g == some .proved then
        seen := true
      if sh.st.tabCheck? 1 matches some (.errors _ _) then break
      IO.sleep 1
      sh ← run.step sh
      discard <| run.assert sh .step "the hidden tab shown"
    return (asked, m1, (sh.st.tabCheck? 1, seen), ← run.bad.get)

/-- An answer that crosses a restart: `B.lean` (a `U`) is shown with the double tick, a question
about its inputs is out and held, Restart Engine starts another worker, the import changes, and
the held answer ("unchanged", of the worker before) is let go while the bridge still waits for
it. Whether the tab showed a positive mark from the restart until it shows the error, its mark at
the end, and the oracle's violations. -/
def crossingRun : IO (Option TabCheck × Bool × Array String) :=
  withScene (answerMs := 600000) "alpha\n" "Ubeta\n" fun run sh _ => do
    let (_, simB) ← sceneSims
    let mut sh ← run.showNext sh "B shown"
    sh ← run.tillPassed sh "B shown" 1
    let n0 := (← simB.get).asked
    simB.modify ({ · with holdInputs := true })
    let (sh', _) ← run.till sh "a held answer" fun _ => return (← simB.get).asked > n0
    let runs0 := (← simB.get).runs
    sh ← run.step sh' #[.app (.command .restartEngine)]
    let (sh', _) ← run.till sh "a restart with an answer held" fun _ =>
      return (← simB.get).runs > runs0
    sh := sh'
    run.w.inputs.modify (· + 1)
    simB.modify ({ · with holdInputs := false })
    let (sh', seen, _) ← run.watch sh "an answer that crossed a restart" 1 fun sh =>
      return sh.st.tabCheck? 1 matches some (.errors _ _)
    return (sh'.st.tabCheck? 1, seen, ← run.bad.get)

/-- A worker in front that gives no answer delays no other: `A.lean` is shown with the double
tick, its worker falls silent and the bridge stops waiting for its answer; then `B.lean` is
shown. Whether a question of `A.lean`'s worker was out when the tab was left, whether `B.lean`'s
tab came to hold the double tick while that question was still out and the worker still silent,
and the oracle's violations. -/
def silentFrontRun : IO (Bool × Bool × Array String) :=
  withScene (answerMs := 60) "alpha\n" "beta\n" fun run sh _ => do
    let (simA, _) ← sceneSims
    simA.modify ({ · with silent := true })
    let sh ← run.settle sh "the shown tab's worker gives no answer"
    let out := !(← run.br.sh.inputsSilent.get).isEmpty
    let sh ← run.step sh #[.app (.command .nextTab)]
    -- (not `tillPassed`: a product that waits for the silent worker would be waited for here)
    let mut sh := sh
    let mut passed := false
    for _ in [0:3000] do
      if sh.st.tabCheck? 1 matches some (.passed _) then
        passed := true
        break
      IO.sleep 1
      sh ← run.step sh
    let still := (← simA.get).silent && !(← run.br.sh.inputsSilent.get).isEmpty
    simA.modify ({ · with silent := false })
    return (out, passed && still, ← run.bad.get)

/-- A tab passed over while the question about its inputs is out: `B.lean`, hidden with the
double tick, is shown; its worker's answer is held, so a poll finds its engine finished and not
yet confirmed on this visit; the next tab is shown and the answer let go. Its mark at rest, and
the oracle's violations. -/
def passedOverRun : IO (Option TabCheck × Array String) :=
  withScene (answerMs := 600000) "alpha\n" "beta\n" fun run sh _ => do
    let (_, simB) ← sceneSims
    let n0 := (← simB.get).asked
    simB.modify ({ · with holdInputs := true })
    let sh ← run.step sh #[.app (.command .nextTab)]
    let (sh, _) ← run.till sh "a tab shown with its answer held" fun _ =>
      return (← simB.get).asked > n0
    -- (one more poll with the question out)
    let sh ← run.step sh
    let sh ← run.step sh #[.app (.command .nextTab)]
    simB.modify ({ · with holdInputs := false })
    let sh ← run.settle sh "a tab passed over with its answer held"
    return (sh.st.tabCheck? 1, ← run.bad.get)

/-- The checks of the runs above: nothing an engine said stands once it gives no answer, and
nothing it says late brings a statement back. -/
def noAnswer (check : Check) : IO Unit := do
  let unanswered (c : Option TabCheck) : Bool :=
    c == some (.unconfirmed EngineBridge.noAnswerWhy)
  let (m, g, seen, bad) ← silentRun false
  check "verdict oracle: the shown tab's worker stops answering: at rest its tab says its engine \
      does not answer, and no dash or tick stays beside its declaration"
    (unanswered m[0]! && g.isNone) s!"{repr m[0]!} {repr g}"
  check "verdict oracle: a tab whose worker stopped answering while it was shown, hidden after its \
      import changed: no positive mark on any step, none when it is shown again, the error once \
      its worker goes on, and the oracle finds no mark to refuse"
    (!seen && !positive m[1]! && (m[2]! matches some (.errors _ _)) && bad.isEmpty)
    s!"seen {seen} {repr m[1]!} {repr m[2]!} {bad.toList.take 2}"
  let (m, _, seen, bad) ← silentRun true
  check "verdict oracle: a hidden tab's worker stops answering: its tab shows no positive mark \
      (a tab that is not shown has none, and its engine is asked nothing), none when the worker \
      goes on, its error once shown, and the oracle finds no mark to refuse"
    (m[0]! == some .seen && !seen && !positive m[1]! && (m[2]! matches some (.errors _ _)) &&
      bad.isEmpty)
    s!"seen {seen} {repr m} {bad.toList.take 2}"
  let (m1, m2, seen, bad) ← lateRun
  check "verdict oracle: an answer about the inputs of the shown tab that arrives after the \
      bridge stopped waiting, of the inputs before a change: no positive mark comes back, the \
      tab shows its error once checked again, and the oracle finds no mark to refuse"
    (unanswered m1 && !seen && (m2 matches some (.errors _ _)) && bad.isEmpty)
    s!"{repr m1} {repr m2} seen {seen} {bad.toList.take 2}"
  let (asked, m1, m2, bad) ← hiddenUnaskedRun
  check "verdict oracle: a hidden tab whose import changed: its engine is asked nothing while it \
      is hidden, its tab says it was checked when last in front (never a positive mark), and \
      once shown its engine is asked before anything is said: the error, never the double tick, \
      and no dash or tick of its last visit beside its declaration on the way"
    (asked == 0 && m1 == some .seen && (m2.1 matches some (.errors _ _)) && !m2.2 && bad.isEmpty)
    s!"asked {asked} {repr m1} {repr m2} {bad.toList.take 2}"
  let (m, seen, bad) ← crossingRun
  check "verdict oracle: an answer about the inputs that crosses a restart (asked of the worker \
      before, arriving after the new one started): no positive mark of it, the tab shows its \
      error, and the oracle finds no mark to refuse"
    (!seen && (m matches some (.errors _ _)) && bad.isEmpty)
    s!"{repr m} seen {seen} {bad.toList.take 2}"
  let (out, passed, bad) ← silentFrontRun
  check "verdict oracle: the worker of the tab in front gives no answer and another tab is shown: \
      that tab holds the double tick while the silent worker's question is still out"
    (out && passed && bad.isEmpty)
    s!"question out {out} passed meanwhile {passed} {bad.toList.take 2}"
  let (b, bad) ← passedOverRun
  check "verdict oracle: a tab shown and left again while the question about its inputs was out \
      still says it was checked when last in front (a poll that finds its engine finished and not \
      yet confirmed on this visit writes nothing over what the engine said)"
    (b == some .seen && bad.isEmpty) s!"{repr b} {bad.toList.take 2}"

/-! ## One file under two names, a link's new target, the project's settings, quick switches -/

/-- The wide scene (`wideFiles`) for the cases below: every Lean tab is shown until it holds the
double tick, the second spelling of `A.lean` and the tab behind the link among them, and
`src/A.lean` (tab 0) is shown at the end. `k` gets the run, the shell and the temporary folder. -/
def withWide {α : Type} (ta tb : String) (k : Run → Shell → System.FilePath → IO α) : IO α :=
  withTempDir fun dir => do
    let old ← Ideil.Project.Trust.override.get
    Ideil.Project.Trust.override.set (some .off)
    try
      let files ← wideFiles dir ta tb
      let s0 : State := { docs := ← files.mapM load, active := 2, cols := 100, rows := 30,
                          tree := { root := dir, cwd := dir } }
      let br ← newBridge
        { kind := .supervised, debounceMs := 0, autoRestartDelayMs := 0, inputsPollMs := 0,
          holdMs := 0 }
        s0.doc.path
      let r ← Stub.new 100 30
      let w : World := { inputs := ← IO.mkRef 0, seed := ← IO.mkRef 7,
                          settings := ← IO.mkRef 0 }
      let simA ← IO.mkRef ({} : Sim)
      let simB ← IO.mkRef ({} : Sim)
      let simC ← IO.mkRef ({} : Sim)
      keep w simA files[0]!
      keep w simB files[1]!
      keep w simC files[4]!
      let run : Run := { r, b := Stub.backend r, br, hk := EngineBridge.hooks br, w,
                         bad := ← IO.mkRef #[], seen := ← IO.mkRef (0, 0) }
      run.hk.onOpen s0
      let mut sh : Shell := { st := s0, diskPollMs := 0 }
      sh ← run.settle sh "the start"
      -- the link's tab, the tab behind `cur`, `A.lean`, `B.lean`, the notes; then round to `A.lean`
      for _ in [0:8] do
        sh ← run.step sh #[.app (.command .nextTab)]
        sh ← run.settle sh "switch"
        if sh.st.cur.lang.hasEngine then sh ← run.tillPassed sh "switch" sh.st.active
      sh ← run.tillTick sh "switch"
      try k run sh dir finally run.hk.onQuit
    finally Ideil.Project.Trust.override.set old

/-- `n` presses of Next Tab, each stepped until the product is at rest. -/
def Run.showNextN (run : Run) (sh : Shell) (n : Nat) (what : String) : IO Shell := do
  let mut sh := sh
  for _ in [0:n] do sh ← run.showNext sh what
  return sh

/-- One file under two names: `src/A.lean` (text `Ualpha`, an error once the inputs are odd) is
shown with the double tick, and its second spelling `link/A.lean` is a hidden tab that held the
double tick when it was shown. The inputs change. The marks of the two tabs at rest, and the
oracle's violations. -/
def aliasedRun : IO (Option TabCheck × Option TabCheck × Array String) :=
  withWide "Ualpha\n" "beta\n" fun run sh _ => do
    run.w.inputs.modify (· + 1)
    let sh ← run.settle sh "an import under two names of one file"
    let sh ← run.settle sh "an import under two names of one file"
    return (sh.st.tabCheck? 0, sh.st.tabCheck? 3, ← run.bad.get)

/-- One file under two names, neither shown: `link/A.lean` and then `src/A.lean` were shown with
the double tick, so the file's engine was last handed the text of the `src/A.lean` tab; then the
notes are shown. The marks of the two tabs at rest (`src/A.lean`'s, `link/A.lean`'s), and the
oracle's violations. -/
def aliasedHiddenRun : IO (Option TabCheck × Option TabCheck × Array String) :=
  withWide "alpha\n" "beta\n" fun run sh _ => do
    let sh ← run.showNextN sh 2 "the notes shown, one file hidden under two names"
    return (sh.st.tabCheck? 0, sh.st.tabCheck? 3, ← run.bad.get)

/-- The launch on `src/A.lean`, its second spelling `link/A.lean` and `src/B.lean` of the wide
scene's files (`initialState`, what both programs start with): the tabs' paths below the scene's
folder, and how many tabs there are. -/
def launchRun : IO (Array String × Nat) :=
  withTempDir fun dir => do
    let files ← wideFiles dir "alpha\n" "beta\n"
    let st ← initialState #[files[0]!, files[3]!, files[1]!] "" 100 30
    let root := (← realOf dir).toString
    let rel (p : System.FilePath) : IO String := do
      let r := (← realOf p).toString
      return if r.startsWith root then (r.drop (root.length + 1)).toString else r
    return (← st.docs.mapM fun d => rel d.doc.path, st.docs.size)

/-- Restart Engine on the shown, re-checked `src/A.lean` while an answer of Lake is kept for its
workspace. Whether that kept answer was there before and is forgotten after, how many engines
the bridge created for the restart, the tab's mark at rest, and the oracle's violations. -/
def restartAsksRun : IO (Bool × Bool × Nat × Option TabCheck × Array String) :=
  withWide "alpha\n" "beta\n" fun run sh dir => do
    let some ws ← Ideil.Project.engineWorkspace? (dir / "src" / "A.lean") (toolchain := false)
      | throw (IO.userError "the wide scene is a project")
    Ideil.Project.putRecord
      { root := ws.root, realRoot := ws.realRoot, stamp := ← Ideil.Project.stampOf ws.root,
        leanPath := #[], srcPath := #[], precompiled := false }
    let before := (← Ideil.Project.record? ws).isSome
    let n0 ← spawned.get
    let sh ← run.step sh #[.app (.command .restartEngine)]
    let sh ← run.settle sh "Restart Engine"
    let sh ← run.tillPassed sh "Restart Engine" 0
    return (before, (← Ideil.Project.record? ws).isNone, (← spawned.get) - n0, sh.st.tabCheck? 0,
      ← run.bad.get)

/-- The tab behind the link `cur` is shown with the double tick, and the link is given the other
checkout, whose file has the same text. The tab's mark at rest, whether the file it now names has
a worker of its own that finished the tab's text, and the oracle's violations. -/
def retargetedRun : IO (Option TabCheck × Bool × Array String) :=
  withWide "alpha\n" "beta\n" fun run sh dir => do
    let mut sh ← run.showNextN sh 4 "the tab behind the link shown"
    sh ← run.tillPassed sh "the tab behind the link shown" 4
    retarget dir
    sh ← run.settle sh "a link given another target"
    sh ← run.settle sh "a link given another target"
    let own ← match ← simFor (← registry.get) (dir / "v2" / "C.lean") with
      | some x => pure ((← x.get).finished.map (·.1) == some "gamma\n")
      | none => pure false
    return (sh.st.tabCheck? 4, own, ← run.bad.get)

/-- The project's settings change (`lean-toolchain` rewritten for `what = 0`, the lakefile for
`1`, the lakefile of the package it requires by path for `2`) with `src/A.lean` shown and
`src/B.lean` hidden, both with the double tick. The marks of the
two tabs at rest, and the oracle's violations. -/
def settingsRun (what : Nat) : IO (Option TabCheck × Option TabCheck × Array String) :=
  withWide "alpha\n" "beta\n" fun run sh dir => do
    let n ← run.w.settings.modifyGet fun n => (n + 1, n + 1)
    if what == 0 then
      IO.FS.writeFile (dir / "lean-toolchain") (Ideil.Project.ideilToolchain ++ "\n\n")
    else if what == 1 then IO.FS.writeFile (dir / "lakefile.toml") (lakefileText n)
    else IO.FS.writeFile (dir / "dep" / "lakefile.toml") (depLakefileText n)
    let sh ← run.settle sh "the project's settings changed"
    let sh ← run.settle sh "the project's settings changed"
    return (sh.st.tabCheck? 0, sh.st.tabCheck? 1, ← run.bad.get)

/-- Quick switches: from `src/A.lean`, `n` presses of Next Tab with one poll after each and no
rest (`polls`), or all before the next poll. The check states of the five tabs at rest, the tab
shown, and the oracle's violations. -/
def rapidRun (n : Nat) (polls : Bool) : IO (Array (Option TabCheck) × Nat × Array String) :=
  withWide "alpha\n" "beta\n" fun run sh _ => do
    let mut sh := sh
    if polls then
      for _ in [0:n] do sh ← run.step sh #[.app (.command .nextTab)]
    else sh ← run.step sh (Array.replicate n (.app (.command .nextTab)))
    sh ← run.settle sh "quick switches"
    sh ← run.settle sh "quick switches"
    return ((List.range sh.st.docs.size).toArray.map sh.st.tabCheck?, sh.st.active, ← run.bad.get)

/-- A re-check that is owed to a tab passed over by a second switch: `B.lean` is edited and saved
while its worker is held busy, so its re-check is still to run when its tab is left; then three
presses of Next Tab before the next poll pass over it (the switch to it is asked for and replaced
before it is carried out). Whether the view state the bridge keeps beside its engine still has
the re-check owed then; then its worker is let go and its tab shown: its mark at rest, and the
oracle's violations. -/
def owedRun : IO (Bool × Option TabCheck × Array String) :=
  withScene "alpha\n" "beta\n" fun run sh _ => do
    let sims ← registry.get
    let some (_, simB) := sims[1]? | throw (IO.userError "the scene has two stand-ins")
    let mut sh ← run.showNext sh "B shown"
    simB.modify ({ · with holdFinish := true })
    sh ← run.step sh #[.key (.char 'a') {}]
    sh ← run.step sh #[.app (.command .save)]
    sh ← run.handed sh "an edit and a save with the worker held"
    let b := sh.st.doc.path
    -- the notes shown; then round over `A.lean` and `B.lean` to the notes before any poll
    sh ← run.step sh #[.app (.command .nextTab)]
    sh ← run.step sh (Array.replicate 3 (.app (.command .nextTab)))
    let key := (← EngineBridge.docKey run.br b).toString
    let owed := (((← run.br.sh.pool.get).find? key).bind (·.state.snap)).any (·.checkWanted)
    simB.modify ({ · with holdFinish := false })
    sh ← run.settle sh "a tab passed over"
    sh ← run.showNextN sh 2 "the tab passed over shown"
    let (sh', _) ← run.till sh "the tab passed over shown" fun sh =>
      return sh.st.tabCheck? 1 matches some (.passed _)
    return (owed, sh'.st.tabCheck? 1, ← run.bad.get)

/-- The reason of a check that runs again: the import of the shown tab (`A.lean`) is rebuilt while
its worker is held busy, so the check that the change starts runs for a while; a later message (a
reload of another tab) then takes the message line. What the hover of the tab and of the engine
item say during that check (`State.describeCheck`, `PxTargets.engineTip`), after the message, and
the reason the state holds once the worker is let go and the tab shows the double tick again. -/
def recheckWhyRun : IO (String × Option String × String × Array String) :=
  withScene "alpha\n" "beta\n" fun run sh _ => do
    let sims ← registry.get
    let some (_, simA) := sims[0]? | throw (IO.userError "the scene has two stand-ins")
    run.w.inputs.modify (· + 1)
    -- the bridge finds the change; the worker is held busy before the check it starts can end
    let (sh, _) ← run.till sh "an import rebuilt" fun _ =>
      return !(← run.br.loc.get).recheckWhy.isEmpty
    simA.modify ({ · with holdFinish := true })
    let (sh, _) ← run.till sh "the check again" fun sh =>
      return !sh.st.recheckWhy.isEmpty && (sh.st.tabCheck? sh.st.active matches some (.checking _))
    -- a later message takes the message line; the check still runs
    let mut sh := { sh with st := sh.st.withMessage "Reloaded from disk: B.lean" }
    for _ in [0:20] do
      IO.sleep 1
      sh ← run.step sh
    let i := sh.st.active
    let tip := match sh.st.tabCheck? i with
      | some c => sh.st.describeCheck i c
      | none => ""
    let engine := PxTargets.engineTip sh.st
    let message := sh.st.message
    simA.modify ({ · with holdFinish := false })
    sh ← run.settle sh "the check let go"
    sh ← run.tillPassed sh "the check let go" sh.st.active
    return (tip, engine, message ++ "|" ++ sh.st.recheckWhy, ← run.bad.get)

/-- The reason of a check that runs again, when the folder stops being trusted meanwhile: the
import of the shown tab is rebuilt while its worker is held busy, then trust is taken back, so the
restart ends in restricted mode with no engine. Returns the hover of the engine item and the
reason the state holds after the restart, and what the oracle found. -/
def recheckWhyRestrictedRun : IO (Option String × String × Array String) :=
  withScene "alpha\n" "beta\n" fun run sh _ => do
    let sims ← registry.get
    let some (_, simA) := sims[0]? | throw (IO.userError "the scene has two stand-ins")
    run.w.inputs.modify (· + 1)
    let (sh, _) ← run.till sh "an import rebuilt" fun _ =>
      return !(← run.br.loc.get).recheckWhy.isEmpty
    simA.modify ({ · with holdFinish := true })
    let (sh, _) ← run.till sh "the check again" fun sh =>
      return !sh.st.recheckWhy.isEmpty && (sh.st.tabCheck? sh.st.active matches some (.checking _))
    let mut sh ← run.stopTrusting sh
    for _ in [0:stepCap] do
      if sh.st.engineRun matches .restricted then break
      IO.sleep 1
      sh ← run.step sh
    for _ in [0:20] do
      IO.sleep 1
      sh ← run.step sh
    return (PxTargets.engineTip sh.st, sh.st.recheckWhy, ← run.bad.get)

/-- The checks of the runs above. -/
def ground (check : Check) : IO Unit := do
  let (a, a2, bad) ← aliasedRun
  check "verdict oracle: one file open under two names, its import changed: the shown tab shows \
      the error, the hidden tab of the other name keeps no positive mark, and the oracle finds no \
      mark to refuse"
    ((a matches some (.errors _ _)) && !positive a2 && bad.isEmpty)
    s!"{repr a} {repr a2} {bad.toList.take 2}"
  let (a, a2, bad) ← aliasedHiddenRun
  check "verdict oracle: one file open under two names, neither tab shown: the tab that handed the \
      engine its text says it was checked when last in front, the tab of the other name says \
      its file is open in another tab (a statement is of the tab it was made of), and the \
      oracle finds no mark to \
      refuse"
    (a == some .seen && a2 == some (.unconfirmed EngineBridge.otherTabWhy) &&
      bad.isEmpty)
    s!"{repr a} {repr a2} {bad.toList.take 2}"
  let (before, forgot, made, a, bad) ← restartAsksRun
  check "verdict oracle: Restart Engine forgets the answers of Lake kept for the file's workspace \
      and creates a new engine for the file (Lake is asked again, never a kept answer used), and \
      the tab is checked again and holds the double tick"
    (before && forgot && made ≥ 1 && (a matches some (.passed _)) && bad.isEmpty)
    s!"kept before {before}, forgotten {forgot}, engines created {made}, {repr a} \
      {bad.toList.take 2}"
  let (names, n) ← launchRun
  check "verdict oracle: a file named twice at launch, by its path and through a link to its \
      folder, gets one tab under the first spelling, beside the tab of another file"
    (n == 2 && names == #["src/A.lean", "src/B.lean"]) s!"{n} tabs: {names}"
  let (c, own, bad) ← retargetedRun
  check "verdict oracle: a link on the shown tab's path given another target: the tab is checked \
      again by a worker started for the file it now names, and the oracle finds no mark to refuse"
    ((c matches some (.passed _)) && own && bad.isEmpty) s!"{repr c} {own} {bad.toList.take 2}"
  let (a, b, bad) ← settingsRun 0
  check "verdict oracle: the project's lean-toolchain rewritten: the shown tab is checked again by \
      an engine created for the new settings, the hidden one keeps no positive mark, and the \
      oracle finds no mark to refuse"
    ((a matches some (.passed _)) && !positive b && bad.isEmpty)
    s!"{repr a} {repr b} {bad.toList.take 2}"
  let (a, b, bad) ← settingsRun 1
  check "verdict oracle: the project's lakefile rewritten: the shown tab is checked again by an \
      engine created for the new settings, the hidden one keeps no positive mark, and the oracle \
      finds no mark to refuse"
    ((a matches some (.passed _)) && !positive b && bad.isEmpty)
    s!"{repr a} {repr b} {bad.toList.take 2}"
  let (a, b, bad) ← settingsRun 2
  check "verdict oracle: the lakefile of a package the project requires by path rewritten: the \
      shown tab is checked again by an engine created for the new settings, the hidden one keeps \
      no positive mark, and the oracle finds no mark to refuse"
    ((a matches some (.passed _)) && !positive b && bad.isEmpty)
    s!"{repr a} {repr b} {bad.toList.take 2}"
  let rest := ": at rest no hidden tab says it is being checked, the tabs passed over say they \
    were checked when last in front, the shown Lean tab holds the double tick, and the oracle \
    finds no mark to refuse"
  for (n, polls, name) in
      [(2, true, "verdict oracle: 2 quick presses of Next Tab (a poll after each)"),
       (3, true, "verdict oracle: 3 quick presses of Next Tab (a poll after each)"),
       (7, true, "verdict oracle: 7 quick presses of Next Tab (a poll after each)"),
       (2, false, "verdict oracle: 2 quick presses of Next Tab (all before the next poll)"),
       (5, false, "verdict oracle: 5 quick presses of Next Tab (all before the next poll)")] do
    let (m, shown, bad) ← rapidRun n polls
    let hiddenChecking := (List.range m.size).any fun j =>
      j != shown && (m[j]! matches some (.checking _))
    -- (`B.lean` and the tab behind the link were shown before with the double tick and are only
    -- passed over, or shown, here: at rest each says it was checked when last in front, or
    -- holds the double tick when it is the shown one)
    let was (j : Nat) := if j == shown then m[j]! matches some (.passed _) else m[j]! == some .seen
    let kept := was 1 && was 4
    check (name ++ rest)
      (!hiddenChecking && kept && (shown == 2 || (m[shown]! matches some (.passed _))) &&
        bad.isEmpty)
      s!"shown {shown}: {repr m} {bad.toList.take 2}"
  let (owed, b, bad) ← owedRun
  check "verdict oracle: a tab left with its re-check owed and then passed over by a second switch \
      before the first was carried out keeps what the bridge kept of it (the re-check stays owed), \
      is re-checked when shown, and holds the double tick"
    (owed && (b matches some (.passed _)) && bad.isEmpty) s!"{owed} {repr b} {bad.toList.take 2}"
  let (tip, engine, after, bad) ← recheckWhyRun
  let why := EngineBridge.rebuiltWhy "Dep"
  check "verdict oracle: while the check that a rebuilt import started runs, the hover of the tab \
      and of the engine item say why, also after a later message took the message line; once the \
      engine states the check finished the reason is gone"
    (tip == State.checkingAgainText why none &&
      engine.any (·.startsWith (State.checkingAgainText why none)) &&
      after == "Reloaded from disk: B.lean|" && bad.isEmpty)
    s!"{tip} / {engine} / {after} {bad.toList.take 2}"
  let (engine, kept, bad) ← recheckWhyRestrictedRun
  check "verdict oracle: after a restart into restricted mode the hover of the engine item does \
      not say that the engine checks again, and the state holds no reason"
    (!(engine.any (·.contains "Checking again")) && kept.isEmpty && bad.isEmpty)
    s!"{engine} / {kept} {bad.toList.take 2}"

/-! ## The loop's look at the disk -/

/-- `s` with every tab as the engines' statements leave a file that was re-checked and accepted
(what the board says of each: finished, and the re-check accepted this text). -/
def passedAll (s : State) : State :=
  (List.range s.docs.size).foldl (init := s) fun s i =>
    LeanTests.Support.saidAt s i fun d _ =>
      { engine := some (.ready, d.editGen), check := some (.accepted, d.editGen) }

/-- The first read of a file under the name that a rename gave it, by the loop's own function
(`afterTick`), without an engine: the shown tab's at once, in both editor groups, a hidden tab's
when it is shown. The same bytes acknowledge the file, with the tab's unsaved changes kept; other
bytes are a change on disk. A change of the line ends of a renamed mixed file is a change to save,
before that read and after it. -/
def renameReads (check : Check) : IO Unit :=
  withTempDir fun dir => do
    let r ← Stub.new 100 30
    let pf := platformOf (Stub.backend r)
    let src := dir / "src"
    let dst := dir / "moved"
    let quiet (st : State) : IO Shell := do
      let sh : Shell := { st, diskCheckAt := ← IO.monoMsNow }
      return { sh with diskCheckFor := (st.active, st.doc.path.toString) }
    -- the two files in a folder, their tabs (the first shown), the folder renamed, `change` made
    -- on disk before the product looks, then one step of the loop
    let scene (a b : String) (prepare : State → State) (change : IO Unit) (split : Bool := false) :
        IO (State × Shell) := do
      if ← dst.pathExists then Ideil.Rt.IO.removeAll dst
      IO.FS.createDirAll src
      IO.FS.writeBinFile (src / "A.lean") a.toUTF8
      IO.FS.writeBinFile (src / "B.lean") b.toUTF8
      let da ← load (src / "A.lean")
      let db ← load (src / "B.lean")
      let s0 : State := { docs := if split then #[da] else #[da, db], active := 0, cols := 100,
                          rows := 30, tree := { root := dir }, prefs := { statusBar := false },
                          other? := if split then some { docs := #[db], active := 0 } else none }
      let s0 := prepare s0.withUids
      IO.FS.rename src dst
      let some (s1, _) := s0.treeMsg (.pathRenamed src dst true) | throw <| .userError "no rename"
      let held := { (← quiet s0) with st := s1 }
      change
      return (s1, ← afterTick {} pf held)
    let settled (d : EditorDoc) : Bool := d.checkSource?.isSome
    let (before, sh) ← scene "alpha\n" "beta\n" id (pure ())
    let shown ← afterTick {} pf { sh with st := { sh.st with active := 1 } }
    check "rename: a tab has no acknowledged file before the read under the new name; the shown \
        tab is read at once, the hidden one when it is shown"
      (before.docs.all (!settled ·) && settled sh.st.docs[0]! && !settled sh.st.docs[1]! &&
        settled shown.st.docs[1]! && sh.st.docs[0]!.doc.path == dst / "A.lean")
      s!"{before.docs.map settled} {sh.st.docs.map settled} {shown.st.docs.map settled}"
    let (_, sh) ← scene "alpha\n" "beta\n" id (pure ()) (split := true)
    check "rename: the shown tab of the other editor group is read at once too"
      (settled sh.st.docs[0]! && (sh.st.other?.any fun g => g.docs.all settled))
      ""
    let write (text : String) := IO.FS.writeBinFile (dst / "A.lean") text.toUTF8
    let (_, sh) ← scene "alpha\n" "beta\n" id (write "other\n")
    check "rename: other bytes under the new name are a change on disk: an unmodified tab reloads"
      (sh.st.docs[0]!.buf.lines == #["other"] && !sh.st.docs[0]!.doc.dirty &&
        settled sh.st.docs[0]!) s!"{sh.st.docs[0]!.buf.lines}"
    let typed (s : State) : State := (update s (.key (.char 'x') {})).1
    let (_, sh) ← scene "alpha\n" "beta\n" typed (write "other\n")
    let d := sh.st.docs[0]!
    let asked := match ← d.publish with
      | .conflict .. => true
      | _ => false
    check "rename: other bytes under the new name leave a modified tab's text, with the notice, \
        and its save asks"
      (d.buf.lines == #["xalpha"] && d.doc.dirty && !settled d && asked &&
        (sh.st.message.splitOn "file changed on disk").length == 2 &&
        (← IO.FS.readFile (dst / "A.lean")) == "other\n") s!"{d.buf.lines} {sh.st.message}"
    let (_, sh) ← scene "alpha\n" "beta\n" typed (pure ())
    let d := sh.st.docs[0]!
    let undone := sh.st.doUndo.1
    check "rename: the same bytes keep a modified tab's change and its undo, and the undone text \
        has an acknowledged file"
      (d.buf.lines == #["xalpha"] && d.doc.dirty && !settled d && !undone.doc.dirty &&
        settled undone.docs[0]!) s!"{d.buf.lines} {undone.doc.dirty}"
    -- mixed line ends: LF and CRLF
    let toLf (s : State) : State := (RunEol.setEol s false).1
    let (before, sh) ← scene "a\nb\r\nc\n" "beta\n" id (pure ())
    let (e0, e1) := (toLf before, toLf sh.st)
    check "rename: Change End of Line Sequence in a renamed file with mixed line ends is a change \
        to save, before the file is read again and after it, and its undo ends it"
      (!before.doc.dirty && e0.doc.dirty && e1.doc.dirty && !e0.doUndo.1.doc.dirty &&
        !e1.doUndo.1.doc.dirty && docDiskText e0.cur == "a\nb\nc\n")
      s!"{e0.doc.dirty} {e1.doc.dirty}"
    let loose := sh.st.modifyDoc (·.detachFile)
    let gone := toLf loose
    check "a tab whose file is no longer acknowledged counts a change of its mixed line ends as \
        a change to save, also after another edit is undone"
      (!loose.doc.dirty && gone.doc.dirty &&
        (update gone (.key (.char 'x') {})).1.doUndo.1.doc.dirty)
      s!"{loose.doc.dirty} {gone.doc.dirty}"

/-- The per-tick function the terminal's loop and the GUI's share (`afterTick`), without an
engine: three re-checked tabs, then another program rewrites the file of a hidden one and of the
shown one and deletes that of a third. After one tick the hidden tab is "changed since its last
check", the shown one is being checked, and the tab whose file is gone has unsaved changes; none
keeps the double tick. -/
def diskUnits (check : Check) : IO Unit :=
  withTempDir fun dir => do
    let old ← Ideil.Project.Trust.override.get
    Ideil.Project.Trust.override.set (some .off)
    try
      let a := dir / "A.lean"
      let b := dir / "B.lean"
      let c := dir / "C.lean"
      for f in [a, b, c] do IO.FS.writeFile f "alpha\n"
      let s0 : State := passedAll
        { docs := #[← load a, ← load b, ← load c], active := 1, cols := 100, rows := 30,
          tree := { root := dir }, prefs := { statusBar := false } }
      let r ← Stub.new 100 30
      let pf := platformOf (Stub.backend r)
      check "verdict oracle: of three saved, re-checked tabs the shown one shows the double tick, \
          and the two that are not shown the neutral mark of a tab checked when it was last in \
          front"
        ((s0.tabCheck? 1 matches some (.passed _)) && s0.tabCheck? 0 == some .seen &&
          s0.tabCheck? 2 == some .seen && TabCheck.mark .seen == "·")
        s!"{repr ((List.range 3).map s0.tabCheck?)}"
      let now ← IO.monoMsNow
      -- a loop that has just looked: nothing is due
      let quiet : Shell := { st := s0, diskCheckAt := now, diskCheckFor := (1, b.toString) }
      IO.FS.writeFile a "hidden\n"
      IO.FS.writeFile b "shown\n"
      IO.FS.removeFile c
      let sh ← afterTick {} pf quiet
      check "verdict oracle: before the loop looks at the disk again nothing has changed"
        (sh.st.docs[0]!.buf.lines == #["alpha"]) ""
      let sh ← afterTick {} pf { quiet with diskPollMs := 0 }
      let st := sh.st
      check "verdict oracle: a hidden tab whose file changed on disk is reloaded and marked \
          changed since its last check, without being shown"
        (st.docs[0]!.buf.lines == #["hidden"] && st.tabCheck? 0 == some .outdated &&
          (TabCheck.mark .outdated) == "Δ") s!"{repr (st.tabCheck? 0)}"
      check "verdict oracle: the shown tab whose file changed on disk is reloaded and is being \
          checked"
        (st.docs[1]!.buf.lines == #["shown"] && st.tabCheck? 1 == some (.checking none))
        s!"{repr (st.tabCheck? 1)}"
      check "verdict oracle: a tab whose file is gone keeps its text as unsaved changes and has \
          no double tick"
        (st.docs[2]!.buf.lines == #["alpha"] && st.docs[2]!.doc.dirty &&
          st.tabCheck? 2 == some .seen &&
          (st.message.splitOn "C.lean: file deleted on disk").length == 2)
        s!"{repr (st.tabCheck? 2)} {st.message}"
      -- unsaved edits over a file that changes: the text stays, and the mark is not the tick
      let edited := (st.docs[0]!.withText (Buffer.ofString "mine"))
      let edited := { edited with doc := { edited.doc with dirty := true } }
      let st := { st with docs := st.docs.set! 0 edited }
      IO.FS.writeFile a "theirs\n"
      let sh ← afterTick {} pf { sh with st, diskPollMs := 0 }
      check "verdict oracle: a tab with unsaved edits keeps them over a change on disk, is told \
          once, and has no double tick"
        (sh.st.docs[0]!.buf.lines == #["mine"] &&
          !(sh.st.tabCheck? 0 matches some (.passed _)) &&
          (sh.st.message.splitOn "A.lean: file changed on disk").length == 2)
        s!"{repr (sh.st.tabCheck? 0)} {sh.st.message}"
      -- the shown, re-checked tab's file replaced by bytes that are not UTF-8: the reload fails,
      -- the tab keeps its text as unsaved changes at a new generation, and says why once
      let s1 := passedAll { st with active := 1 }
      check "verdict oracle: the shown re-checked tab has the double tick (the control of the next \
          check)" (s1.tabCheck? 1 matches some (.passed _)) s!"{repr (s1.tabCheck? 1)}"
      IO.FS.writeBinFile b (ByteArray.mk #[0x74, 0x20, 0xff, 0xfe, 0x0a])
      let sh ← afterTick {} pf { sh with st := s1, diskPollMs := 0 }
      let sh2 ← afterTick {} pf { sh with diskPollMs := 0 }
      check "verdict oracle: a re-checked tab whose file can no longer be read keeps its text as \
          unsaved changes, takes back its tick at once, and says why once"
        (sh.st.docs[1]!.buf.lines == #["shown"] && sh.st.docs[1]!.doc.dirty &&
          sh.st.docs[1]!.editGen != s1.docs[1]!.editGen &&
          !(sh.st.tabCheck? 1 matches some (.passed _) | some (.elaborated _)) &&
          (sh.st.message.splitOn "B.lean: the file on disk can no longer be read").length ==
            2 &&
          sh2.st.docs[1]!.editGen == sh.st.docs[1]!.editGen)
        s!"{repr (sh.st.tabCheck? 1)} {sh.st.message}"
      -- the shown, re-checked tab's file rewritten with a carriage return that no line feed
      -- follows. The bytes agree, but the displayed line break differs from Lean's input.
      IO.FS.writeFile b "beta\n"
      let s3 := passedAll { sh.st with docs := #[← load a, ← load b], active := 1 }
      check "verdict oracle: the shown re-checked tab has the double tick (the control of the \
          line-end checks)" (s3.tabCheck? 1 matches some (.passed _)) s!"{repr (s3.tabCheck? 1)}"
      IO.FS.writeFile b "beta\rgamma\n"
      let sh ← afterTick {} pf { sh with st := s3, diskPollMs := 0 }
      let s4 := passedAll sh.st
      check "verdict oracle: a file reloaded with a carriage return that no line feed follows is \
          clean, explains the input mismatch and takes no double tick"
        (s4.docs[1]!.buf.lines == #["beta", "gamma"] && !s4.docs[1]!.doc.dirty &&
          s4.docs[1]!.savedTab.any (fun t => !t.byteDirty &&
            t.file.saved.baseline.text == "beta\rgamma\n" &&
            !t.file.saved.baseline.inputAgrees t.file.current) &&
          s4.docs[1]!.doc.leanDiffers && s4.docs[1]!.checkSource?.isNone &&
          !(s4.tabCheck? 1 matches some (.passed _)) &&
          (sh.st.message.splitOn "B.lean: a carriage return without a line feed").length == 2)
        s!"{s4.docs[1]!.buf.lines} {repr (s4.tabCheck? 1)} {sh.st.message}"
      -- the same lines with CRLF line ends are the text that Lean reads: no change to save
      IO.FS.writeFile b "beta\ngamma\n"
      let s5 := passedAll { sh.st with docs := #[← load a, ← load b], active := 1 }
      IO.FS.writeFile b "beta\r\ngamma\r\n"
      let sh ← afterTick {} pf { sh with st := s5, diskPollMs := 0 }
      check "verdict oracle: a file reloaded with CRLF line ends holds the text Lean reads: the \
          tab has no change to save"
        (sh.st.docs[1]!.buf.lines == #["beta", "gamma"] && !sh.st.docs[1]!.doc.dirty &&
          sh.st.docs[1]!.doc.crlf && !sh.st.docs[1]!.doc.leanDiffers &&
          ((passedAll sh.st).tabCheck? 1 matches some (.passed _)))
        s!"{sh.st.docs[1]!.buf.lines} {sh.st.docs[1]!.doc.dirty}"
    finally Ideil.Project.Trust.override.set old

/-- A planted fault: a loop that never looks at the disk on its own (as one that looks
only at the shown tab, or only when the window comes to the front, would for a hidden tab). The
oracle must find a tab that keeps the stronger mark over a file that no longer holds its text. -/
def planted (check : Check) : IO Unit := do
  -- which operation meets which state depends on the stand-ins' timing, so a run may not put a
  -- change on disk under a double tick: several runs are tried
  let mut found := false
  let mut seen : Array String := #[]
  for seed in [11, 2026, 77003, 5, 424242, 9001] do
    if found then break
    let (bad, _, _, _) ← explore seed 160 (diskPollMs := 1000000000)
    seen := seen ++ bad
    found := bad.any fun v => (v.splitOn "the file on disk holds").length > 1
  check "verdict oracle: with the loop's look at the disk switched off, the oracle finds the \
      double tick over a file that holds other text"
    found s!"{seen.toList.take 3}"

/-! ## A text changed behind its version tag -/

/-- A tab's lines replaced without its version tag moving (what a new place in the editor that
assigned a tab's buffer directly would do): of the shown tab (`hidden = false`) or of a hidden
one, both holding the double tick. Nothing tells the bridge. The mark of that tab at rest. -/
def silentTextRun (hidden : Bool) : IO (Option TabCheck × Array String) :=
  withScene "alpha\n" "beta\n" fun run sh _ => do
    let i := if hidden then 1 else 0
    let st := { sh.st with docs := sh.st.docs.modify i fun d =>
      { d with buf := Buffer.ofString "Ealpha\n" } }
    let mut sh : Shell := { sh with st }
    -- (the oracle's settled check is not asked for: the stand-in was never handed this text, and
    -- that the tab says nothing positive of it is the whole point)
    for _ in [0:200] do
      IO.sleep 1
      sh ← run.step sh
    return (sh.st.tabCheck? i, ← run.bad.get)

/-- A command that reads the whole file and needs a marker after it (`R` needs `K`,
`truthWith`): `A.lean` holds `RK` and is shown with the double tick. The marker is deleted: the
engine's incremental run keeps the command's result from its fresh run, and finds the text clean.
The text is saved; then the marker is typed again and saved. Whether the double tick showed on any
step after the first save, the tab's state and its re-check item at rest after it, the tab's state
at rest after the second save, and the oracle's violations (every state is held to it: the double
tick needs a fresh elaboration of the text to find it clean). -/
def incrementalRun :
    IO (Bool × Option TabCheck × Option (CheckRun × Nat) × Option TabCheck × Array String) :=
  withScene "RK\n" "beta\n" fun run sh _ => do
    let mut sh ← run.step sh #[.key .endKey {}]
    sh ← run.step sh #[.key .backspace {}]
    sh ← run.settle sh "the marker deleted"
    sh ← run.step sh #[.app (.command .save)]
    let mut passed := false
    for _ in [0:400] do
      IO.sleep 1
      sh ← run.step sh
      discard <| run.assert sh .step "the save without the marker"
      if sh.st.tabCheck? 0 matches some (.passed _) then passed := true
    sh ← run.settle sh "the save without the marker"
    if sh.st.tabCheck? 0 matches some (.passed _) then passed := true
    let atRest := sh.st.tabCheck? 0
    let item := (sh.st.verdictOf sh.st.cur).check
    sh ← run.step sh #[.key (.char 'K') {}]
    sh ← run.step sh #[.app (.command .save)]
    sh ← run.tillPassed sh "the marker typed again and saved"
    sh ← run.settle sh "the marker typed again and saved"
    return (passed, atRest, item, sh.st.tabCheck? 0, ← run.bad.get)

/-- True if re-check item `item` is an answer of the re-check: not absent, not pending, not running,
and not "no re-check on this route". -/
def answered : Option (CheckRun × Nat) → Bool
  | some (.pending, _) | some (.running, _) | some (.unavailable _, _) | some (.none, _) | none =>
    false
  | some _ => true

/-- A file the independent check accepts (`RK`), shown with the double tick; an `x` typed after it
and saved, with the stand-in's answers held, so the re-check of `RKx` (which a fresh elaboration
finds clean) is still on its way; then the marker deleted and saved (`Rx`: an error). The re-check
of the second save supersedes the first, whose answer never counts. The tab's state and its re-check
item at rest, and the oracle's violations. -/
def supersededRun : IO (Option TabCheck × Option (CheckRun × Nat) × Array String) :=
  withScene "RK\n" "beta\n" fun run sh _ => do
    let (simA, _) ← sceneSims
    let mut sh ← run.step sh #[.key .endKey {}]
    simA.modify ({ · with holdAnswer := true })
    sh ← run.step sh #[.key (.char 'x') {}]
    sh ← run.settle sh "an edit"
    let asked := (← simA.get).verifies
    sh ← run.step sh #[.app (.command .save)]
    -- until the stand-in was asked for the re-check of the first save
    let (sh1, _) ← run.till sh "the first save's re-check asked" fun _ =>
      return (← simA.get).verifies > asked
    sh ← run.step sh1 #[.key .left {}, .key .backspace {}]
    -- (not at rest: the first re-check's answer is held) until the engine holds the edit
    let (sh1', _) ← run.till sh "the marker deleted" fun _ =>
      return !(← simA.get).held.toList.contains 'K'
    sh ← run.step sh1' #[.app (.command .save)]
    let (sh2, _) ← run.till sh "the second save's re-check asked" fun _ =>
      return (← simA.get).verifies > asked + 1
    simA.modify ({ · with holdAnswer := false })
    sh ← run.settle sh2 "both re-checks answered"
    return (sh.st.tabCheck? 0, (sh.st.verdictOf sh.st.cur).check, ← run.bad.get)

/-- `incrementalRun`'s file, the marker deleted and saved, with an `x` typed in the same step as the
save: the re-check that the save owes waits while the tab has unsaved changes (it is the re-check of
the saved file), so the engine is not asked for one meanwhile. How many re-checks the stand-in was
asked for before the save and at rest after it, and the oracle's violations. -/
def incrementalDirtyRun : IO (Nat × Nat × Array String) :=
  withScene "RK\n" "beta\n" fun run sh _ => do
    let (simA, _) ← sceneSims
    let mut sh ← run.step sh #[.key .endKey {}]
    sh ← run.step sh #[.key .backspace {}]
    sh ← run.settle sh "the marker deleted"
    let before := (← simA.get).verifies
    sh ← run.step sh #[.app (.command .save), .key (.char 'x') {}]
    sh ← run.settle sh "a save and an edit at once"
    return (before, (← simA.get).verifies, ← run.bad.get)

/-- The checks of `incrementalRun`: the double tick of a saved file rests on a fresh elaboration of
it, never on an incremental run that kept an earlier result. -/
def incremental (check : Check) : IO Unit := do
  let (passed, atRest, item, after, bad) ← incrementalRun
  check "verdict oracle: a saved file whose command needs a marker deleted after it: no double \
      tick on any step after the save, and its error at rest (a fresh run of the saved text)"
    (!passed && (atRest matches some (.errors _ _)) && bad.isEmpty)
    s!"{passed} {repr atRest} {bad.toList.take 2}"
  check "verdict oracle: … and the re-check owed by the save answered on the fresh run that found \
      the error (not left pending)" (answered item) s!"{repr item}"
  check "verdict oracle: … and with the marker typed again and saved, the double tick comes back"
    (after matches some (.passed _)) s!"{repr after}"
  let (r0, r1, dbad) ← incrementalDirtyRun
  check "verdict oracle: a re-check owed by a save waits while the tab has unsaved changes: the \
      engine is not asked for it" (r0 == r1 && dbad.isEmpty) s!"{r0} {r1} {dbad.toList.take 2}"
  let (m, item, bad) ← supersededRun
  check "verdict oracle: a save while the re-check of the save before is on its way: that answer \
      never counts, the later save's re-check answers, and its error is shown"
    ((m matches some (.errors _ _)) && answered item && bad.isEmpty)
    s!"{repr m} {repr item} {bad.toList.take 2}"

/-- The words of the stand-in that cannot list every input of its check (`Sim.uncovered`). -/
def uncoveredWhy : String := "no build product of Dep on the search path"

/-- A stand-in that finishes its check, then answers about its inputs as `gap` makes it (`A.lean`
is shown with the double tick first (1)); the bridge comes to rest after two more rounds of
questions (2); then `clear` makes it answer in full again (3). The tab's state at each of the three
moments, and the oracle's violations (it holds every state at rest to no positive mark while the
stand-in answers so). -/
def gapRun (what : String) (gap clear : Sim → Sim) :
    IO (Array (Option TabCheck) × Array String) :=
  withScene "alpha\n" "beta\n" fun run sh _ => do
    let (simA, _) ← sceneSims
    let m1 := sh.st.tabCheck? 0
    simA.modify gap
    let r0 ← run.br.sh.inputsRounds.get
    let (sh, _, _) ← run.watch sh what 0 fun sh => do
      return (← run.br.sh.inputsRounds.get) ≥ r0 + 2 && (← run.calm sh)
    let sh ← run.settle sh what
    let m2 := sh.st.tabCheck? 0
    simA.modify clear
    let sh ← run.tillTick sh "it lists every input again"
    return (#[m1, m2, sh.st.tabCheck? 0], ← run.bad.get)

/-- A stand-in that finds every input it lists as it was, but cannot list every one (its answer
`incomplete`): `gapRun`. -/
def uncoveredRun : IO (Array (Option TabCheck) × Array String) :=
  gapRun "an engine that cannot list every input" ({ · with uncovered := some uncoveredWhy })
    ({ · with uncovered := none })

/-- A stand-in of one of IDEiL's own engines that lists nothing its finished check imported (its
answer `untracked`): `gapRun`. -/
def listsNothingRun : IO (Array (Option TabCheck) × Array String) :=
  gapRun "an engine that lists nothing its check imported" ({ · with listsNothing := true })
    ({ · with listsNothing := false })

/-- The checks of `uncoveredRun` and `listsNothingRun`: a check whose inputs the engine cannot all
list, or of which it lists none, has no positive mark, on the tab or beside its declaration, until
the engine lists every one again. -/
def uncovered (check : Check) : IO Unit := do
  let (ms, bad) ← uncoveredRun
  check "verdict oracle: the shown tab of an engine that cannot list every input of its check \
      leaves the double tick and keeps no positive mark at rest"
    ((ms[0]?.join matches some (TabCheck.passed _)) && !positive (ms[1]?.join) && bad.isEmpty)
    s!"{repr ms} {bad.toList.take 2}"
  check "verdict oracle: the double tick comes back once the engine lists every input again"
    (ms[2]?.join matches some (TabCheck.passed _)) s!"{repr ms}"
  let (ns, nbad) ← listsNothingRun
  check "verdict oracle: the shown tab of an engine that lists nothing its finished check imported \
      leaves the double tick and keeps no positive mark at rest"
    ((ns[0]?.join matches some (TabCheck.passed _)) && !positive (ns[1]?.join) && nbad.isEmpty)
    s!"{repr ns} {nbad.toList.take 2}"
  check "verdict oracle: the double tick comes back once the engine that listed nothing lists its \
      inputs again"
    (ns[2]?.join matches some (TabCheck.passed _)) s!"{repr ns}"

/-- The checks of `silentTextRun`: a statement is of the lines the engine was handed, so a tab
whose lines are others has no positive mark, whatever its version tag says. -/
def silentText (check : Check) : IO Unit := do
  let (m, _) ← silentTextRun false
  check "verdict oracle: the lines of the shown re-checked tab replaced without its version tag \
      moving: the tab keeps no positive mark (a statement is of the lines the engine was handed)"
    (!positive m) s!"{repr m}"
  let (m, _) ← silentTextRun true
  check "verdict oracle: the lines of a hidden re-checked tab replaced without its version tag \
      moving: the tab keeps no positive mark (a statement is of the lines the engine was handed)"
    (!positive m) s!"{repr m}"

/-- The settle check (`EngineBridge.unrest?`) does not call the bridge at rest while an answer of a
round of questions about the inputs that changes what the marks say waits to be read
(`Shared.inputsAnswers`: no answer, or an input that changed, even for a key that gave no answer
before; or a confirmation for a key that gave no answer before, `Shared.inputsSilent`): such an
answer acts only at the next poll, and a reader that asserted rest in between would read marks that
are about to change. Any other answer that confirms does not keep it from rest (the periodic round
goes on at rest). -/
def settleAnswers (check : Check) : IO Unit := withTempDir fun tmp => do
  let path := tmp / "A.lean"
  IO.FS.writeFile path "def a := 1\n"
  let br ← EngineBridge.new { kind := .supervised, checker := .off } path
  let s : State := { tree := { root := tmp } }
  let before ← EngineBridge.unrest? br s
  br.sh.inputsSilent.modify (·.push "")
  br.sh.inputsAnswers.modify (·.push
    { key := "", front := true, epoch := 0, afterBuild := false, guard? := none, answer := none })
  let waits ← EngineBridge.unrest? br s
  check "verdict oracle: a no-answer about the inputs not read yet keeps the bridge from rest"
    (waits == some "an answer about the inputs waits" && before != waits) s!"{before} {waits}"
  discard <| br.sh.inputsAnswers.swap #[]
  let after ← EngineBridge.unrest? br s
  check "verdict oracle: … and once it is read, that reason is gone"
    (after != some "an answer about the inputs waits") s!"{after}"
  let answer (a : Option Ideil.Engine.InputsState) : EngineBridge.InputsAnswer :=
    { key := "", front := true, epoch := 0, afterBuild := false, guard? := none, answer := a }
  br.sh.inputsAnswers.modify (·.push (answer (some (.changed "B"))))
  let changed ← EngineBridge.unrest? br s
  discard <| br.sh.inputsAnswers.swap #[]
  -- (a confirmation for an engine that answers: no longer a silent one)
  br.sh.inputsSilent.set #[]
  br.sh.inputsAnswers.modify (·.push (answer (some (.unchanged 3))))
  let confirms ← EngineBridge.unrest? br s
  discard <| br.sh.inputsAnswers.swap #[]
  check "verdict oracle: an unread answer that an input changed waits too; one that confirms not"
    (changed == some "an answer about the inputs waits" &&
      confirms != some "an answer about the inputs waits") s!"{changed} {confirms}"
  -- a confirmation for an engine that gave no answer before: once read, its marks can come back
  br.sh.inputsSilent.modify fun ks => if ks.contains "" then ks else ks.push ""
  br.sh.inputsAnswers.modify (·.push (answer (some (.unchanged 3))))
  let silentConfirms ← EngineBridge.unrest? br s
  discard <| br.sh.inputsAnswers.swap #[]
  let silentRead ← EngineBridge.unrest? br s
  check "verdict oracle: an unread answer that confirms the inputs of an engine that gave no \
      answer before keeps the bridge from rest, and once read that reason is gone"
    (silentConfirms == some "an answer about the inputs waits" &&
      silentRead != some "an answer about the inputs waits") s!"{silentConfirms} {silentRead}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  settleAnswers check
  silentText check
  incremental check
  diskUnits check
  renameReads check
  forced check
  forcedFast check
  forcedRestart check
  heldVisit check
  noSettings check
  uncovered check
  noEngineItem check
  hiddenOp check
  reloadedSame check
  unjudged check
  checkerRule check
  renamed check
  trust check
  replaced check
  noAnswer check
  ground check
  planted check
  -- the version tag moves with the text, in the one function
  let d : EditorDoc := {}
  let d' := d.withText (Buffer.ofString "x")
  check "verdict oracle: EditorDoc.withText moves the version tag"
    (d'.editGen == d.editGen + 1 && d'.buf.lines == #["x"]) ""
  let mut bad : Array String := #[]
  let mut weak := 0
  let mut strong := 0
  let mut used : Array Nat := Array.replicate ops.size 0
  -- other seeds and another length from the environment (comma-separated numbers; a number): runs
  -- that vary them need no copy of this file; the counts of the last check are the default's
  let fixed : List Nat := [11, 2026, 77003, 5, 424242]
  let seeds : List Nat := match ← IO.getEnv "IDEIL_ORACLE_SEEDS" with
    | some e => (e.splitOn ",").filterMap (·.trimAscii.toString.toNat?)
    | none => fixed
  let steps := ((← IO.getEnv "IDEIL_ORACLE_STEPS").bind (·.trimAscii.toString.toNat?)).getD 220
  for seed in seeds do
    let (b, wk, st, u) ← explore seed steps
    bad := bad ++ b.map (s!"seed {seed}: " ++ ·)
    weak := weak + wk
    strong := strong + st
    used := (used.zip u).map fun (x, y) => x + y
  check s!"verdict oracle: a positive mark implies the engine's finished check of exactly that \
      text and the current inputs, and the stronger mark an accepted re-check of them and a saved \
      buffer ({weak} weak and {strong} strong marks checked)"
    bad.isEmpty s!"{bad.toList.take 4}"
  let ticks ← gutterTicks.get
  check "verdict oracle: the run showed both marks and the gutter's tick, and used every operation"
    ((seeds != fixed || steps != 220) ||
      (weak > 20 && strong > 20 && ticks > 20 && used.all (· > 0)))
    s!"weak {weak} strong {strong} gutter ticks {ticks} ops {used}"

end LeanTests.VerdictOracle
