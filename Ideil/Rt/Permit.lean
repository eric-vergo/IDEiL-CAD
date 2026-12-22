/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean.LoadDynlib
import Ideil.Rt.IO

/-!
# Permits: the proof that workspace trust permitted a start

IDEiL runs the code of a folder without a sandbox. Thus, IDEiL treats a folder that the user did not
write as hostile code. In restricted mode, IDEiL starts nothing that the folder selects and loads
none of its code. A type holds this rule.

These starts and loads go only through the functions of this module (`Permit.spawn`, `Permit.run`,
`Permit.loadDynlib`, `Permit.loadPlugin`):

* a process that runs the code of a folder. Examples are the worker of the engine, `lean --server`,
  Lake, git with the configuration of the folder, the site generator and the extraction worker;
* code loaded into a process of IDEiL (the precompiled library of a project, its plugins).

Each of these functions takes a `Permit`. This is a value whose constructor is private to this
module. Safe Lean code gets a permit only from `Permit.ask` or from `Permit.ofInvocation`.
`Permit.ask` asks the one trust decision of the process (`Permit.installTrustDecision`, which
`Ideil.Project.Trust` calls one time). `Permit.ofInvocation` is for the engine program's own
invocation. `Permit.withEnd` makes a permit end earlier, never later. A start site that calls one of
these functions, and whose trust check was removed, has no `Permit` to give, and does not compile.
Unsafe code can make a permit from nothing. The reach gate lists each such route that it knows
(below).

## Main definitions

* `Permit.For`: what a permit is for (the effects that run the code of a folder).
* `Permit e`: the proof that the trust decision permitted `e` for a subject.
* `Permit.installTrustDecision`, `Permit.ask`: the one decision, and the way to a permit.
* `Permit.ofInvocation`: the permit of the engine program (a worker, the command line).
* `Permit.stillHeld`: a check that the authority that made a permit is still valid. It is for a
  process that runs long enough for trust to be taken back during its run.
* `Permit.withEnd`: a permit that also ends when nobody waits for its process any more.
* `Permit.spawn`, `Permit.run`, `Permit.loadDynlib`, `Permit.loadPlugin`: the gated starts.

## Implementation notes

The primitives without a gate stay for the starts that run none of the code of a folder. These are
IDEiL's own tools by full path, and the shell of the user. These primitives are
`Ideil.Rt.IO.spawnUngated`, `runUngated` and `Ideil.Rt.Pty.spawnUngated`.

## What holds the rule, and what does not

The type holds this much: a call of `Permit.spawn`, `run`, `loadDynlib` or `loadPlugin` must have a
`Permit`. Only `ask` and `ofInvocation` make one from nothing. The type does not prevent a
declaration that calls a different function instead. That function can be the primitive without a
gate, Lean's own process start, or `Lean.loadDynlib`.

The reach gate (`lake exe ideil-reach check`, `LeanTests/Reach.lean`) checks this on the built
program, after elaboration. It examines each declaration of IDEiL, and of the packages linked with
it, from which one of these effects is reachable. The effects are a process start, a load of native
code, an import of compiled modules, an elaboration and an evaluation. "Reachable" means along the
references that the compiler follows. Each such declaration must be a function that takes a
`Permit`, or it must have a line with its reason in `LeanTests/Reach/Allow.lean`. The gate examines
the references up to the first function that takes a permit. It also stops at a function that the
list names as safe to call from all places. It does not examine what is behind those functions.

The same rule applies to each declaration that refers to `installTrustDecision`, `ofInvocation` or
the constructor. It also applies to references to `unsafeCast`, `sorryAx` or the erased-proof
constants of the compiler. It also applies to each declaration that returns a permit and is unsafe,
opaque or bound to C. The gate reads the environment, not the text. Thus, it finds a reference to
one of the primitives that it lists, in any form. Examples are an `open`, a namespace, and a second
binding of a C symbol. It does not find an effect reached through a constant that is on none of its
lists.

The type and the gate do not prove one property. This property is that a function which takes a
permit uses it for the folder and the effect that it was asked for. A reader must examine the
function for that. The gate follows references. Thus, it checks a function value given to other code
where the primitive is named, not where the value is called. In the library of the toolchain, tables
find the elaborators, so the gate names the entry points of elaboration one by one. Its limits for
the C layer are in `LeanTests/Reach/CObjects.lean`.

A permit is not consumed and has no time limit. A start site asks for a new permit before each start
(`Supervised.State.gate`). Thus, a folder whose trust was taken back gets none. A process that lives
longer than its start (a Lake lookup) asks `Permit.stillHeld` when it runs. That question goes to
the authority that made the permit, never to a different one:

* a permit of the trust decision asks the decision again about the path that it was given for;
* a permit of the process's own invocation is valid while the process runs, because the trust
  store never permitted it. (The supervisor of the worker ends the worker when trust is taken back,
  and a command line is the user's own order.)

`Permit.withEnd` adds a second question, which can only end the permit.
-/

namespace Ideil.Rt

/-- What a `Permit` is for: the effects that run a folder's code. -/
inductive Permit.For where
  /-- An elaboration: Lake's lookup of the file, the worker or server that elaborates it, and
  the project's native code loaded for it. -/
  | engine
  /-- `lake build` and the other Lake commands that elaborate the folder's lakefile. -/
  | lake
  /-- `git` with the folder's own configuration. -/
  | git
  /-- The blueprint and site generators and the extraction that reads a build. -/
  | blueprint
deriving Repr, BEq, DecidableEq, Inhabited

/-- The proof that the trust decision of the process permitted `e` for `subject`. Only `Permit.ask`
makes one, because the constructor is private to this module. -/
structure Permit (e : Permit.For) where
  private mk ::
  /-- The folder or file the decision was about, as the decision names it. -/
  subject : String
  /-- The path that the trust decision was asked about (`Permit.ask`). It is `none` for a permit of
  the process's own invocation (`Permit.ofInvocation`), which no trust decision made. -/
  private asked? : Option System.FilePath
  /-- The reason that ends the permit although its authority is still valid (`Permit.withEnd`). -/
  private ended : IO (Option String) := pure none

namespace Permit

/-- A trust decision. For an effect and the path that it runs for, the decision gives the subject
that it permits, or the refusal to show. -/
abbrev Decider := Permit.For → System.FilePath → IO (Except String String)

/-- The process's trust decision (`none` until `installTrustDecision`). -/
private initialize decider : IO.Ref (Option Decider) ← IO.mkRef none

/-- The refusal when no trust decision is installed: nothing of any folder runs. -/
def notInstalled : String :=
  "no workspace-trust decision is installed in this process: nothing of a folder runs"

/-- Installs the trust decision of the process. `Ideil.Project.Trust` calls it one time, when the
program starts. A second call throws and changes nothing. Thus, no later code can replace the
decision. -/
def installTrustDecision (d : Decider) : IO Unit := do
  let had ← decider.modifyGet fun old => (old.isSome, old.orElse fun _ => some d)
  if had then throw (IO.userError "a workspace-trust decision is already installed")

/-- The permit for `e` at `path`. The function asks the installed decision. It throws the refusal of
the decision (or `notInstalled`) when the decision does not permit it. This is the one way to a
`Permit`. -/
def ask (e : Permit.For) (path : System.FilePath) : IO (Permit e) := do
  let some d ← decider.get | throw (IO.userError notInstalled)
  match ← d e path with
  | .ok subject => return { subject, asked? := some path }
  | .error why => throw (IO.userError why)

/-- The permit of a process whose own start is the authority. These processes are:

* the worker of the engine, which a supervisor that held a permit for the folder started. The worker
  reads no trust store of its own;
* the `ideil-engine` command line, where the user named the file or folder (as with a run of `lean`
  on it).

This is not a trust decision. The reach gate (`LeanTests/Reach/Allow.lean`, class `mint`) permits a
reference to it only in two declarations of the engine program. -/
def ofInvocation (e : Permit.For) (subject : String := "this process's own invocation") :
    IO (Permit e) :=
  return { subject, asked? := none }

/-- A check that the authority that made `p` is still valid. The result is `none` when it is, or
else the refusal to show.

* A permit of the trust decision (`Permit.ask`) asks the decision again about the same path and
  effect. Thus, it ends when trust is taken back.
* A permit of the process's own invocation (`Permit.ofInvocation`) is valid while the process
  runs.
* A permit that was made to end earlier (`Permit.withEnd`) also ends for that reason.

A decision that throws counts as a refusal, with the text of the error. -/
def stillHeld {e : Permit.For} (p : Permit e) : IO (Option String) := do
  try
    if let some why ← p.ended then return some why
    let some path := p.asked? | return none
    let some d ← decider.get | return some notInstalled
    match ← d e path with
    | .ok _ => return none
    | .error why => return some why
  catch err => return some (toString err)

/-- `p`, until `ended` gives a reason. The new permit ends with the authority of `p`, and also when
nobody waits for its process any more (a file that was closed, a newer text). It never holds when
`p` does not, so it takes the place of `p` everywhere. -/
def withEnd {e : Permit.For} (p : Permit e) (ended : IO (Option String)) : Permit e :=
  { p with ended := do
      if let some why ← ended then return some why
      p.ended }

/-- Starts a process that runs a folder's code (`Ideil.Rt.IO.spawnUngated` behind a permit). -/
def spawn {e : Permit.For} (_p : Permit e) (a : IO.SpawnArgs) : IO IO.Child :=
  IO.spawnUngated a

/-- Runs a process that runs a folder's code to its end (`Ideil.Rt.IO.runUngated` behind a
permit). -/
def run {e : Permit.For} (_p : Permit e) (a : IO.SpawnArgs) (timeoutMs? : Option Nat := none)
    (pollMs : Nat := 10) : IO (Option IO.Output) :=
  IO.runUngated a timeoutMs? pollMs

/-- Loads a project's precompiled library into this process (`Lean.loadDynlib`). -/
def loadDynlib (_p : Permit .engine) (path : System.FilePath) : IO Unit :=
  Lean.loadDynlib path

/-- Loads a project's plugin into this process (`Lean.loadPlugin`). -/
def loadPlugin (_p : Permit .engine) (path : System.FilePath) : IO Unit :=
  Lean.loadPlugin path

end Permit

end Ideil.Rt
