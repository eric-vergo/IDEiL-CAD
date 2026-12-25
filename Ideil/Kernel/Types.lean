/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean.Data.Json
import Lean.Elab.InfoTree.Types
import Lean.Environment

/-!
# Kernel data

The data types of `Ideil.Kernel.Verify` are in this module, with the same fully qualified names.
Thus, `Engine.verify` can name them and the worker protocol can serialize them. The functions stay
in `Ideil/Kernel/Verify.lean`. This module also holds `ElabResult`, the input of the re-check: the
engine fills it in, and the export reads its last environment. This module imports no engine module,
so the engine layer can be on top of the kernel layer.
-/

/-- Checker exit codes on the wire (the toolchain has JSON instances only for `UInt64`). -/
instance : Lean.ToJson UInt32 := ⟨fun n => Lean.toJson n.toNat⟩
instance : Lean.FromJson UInt32 := ⟨fun j => do
  let n ← j.getNat?
  if n < UInt32.size then return n.toUInt32 else throw s!"{n} does not fit in UInt32"⟩

namespace Ideil.Kernel

/-- The environment after one command of the elaborated file. -/
structure CommandEnv where
  /-- 0-based line where the command starts. -/
  line : Nat
  /-- The environment after the command. -/
  env : Lean.Environment
  /-- The information tree of the command, `none` when Lean kept none. -/
  tree? : Option Lean.Elab.InfoTree := none

/-- What an in-process engine elaborated: the imported environment and the environment after
each command, in order. The re-check exports from the last one (`finalEnv`). -/
structure ElabResult where
  /-- The environment after the imports. -/
  headerEnv : Lean.Environment
  /-- One entry per command, in order. -/
  commands : Array CommandEnv

/-- The environment after the last command. -/
def ElabResult.finalEnv (r : ElabResult) : Lean.Environment :=
  (r.commands.back?.map (·.env)).getD r.headerEnv

end Ideil.Kernel

namespace Ideil.Kernel.Verify

/-- The second checker run on the saved file. -/
inductive Checker where
  /-- `con-leche --verified`, the toolchain's checker written and proved in Lean. -/
  | conLeche
  /-- No checker. -/
  | off
deriving BEq, Inhabited, Repr, Lean.ToJson, Lean.FromJson

/-- How a checker run ended (`Ideil.Kernel.Verify.judge` is the rule). -/
inductive Outcome where
  /-- The checker exited 0 and said that it accepted at least as many declarations as IDEiL wrote.
  IDEiL counts them as the checker counts them (`Ideil.Kernel.Verify.Census.declarations`). Also,
  the export held a record of each declaration of the file that IDEiL meant to judge. -/
  | accepted
  /-- The checker exited 1 with its rejection text (`invalid:`). That is, it rejected a declaration.
  -/
  | rejected
  /-- The checker exited 2: it declined to decide (a use of `sorryAx`, another axiom it does not
  take, such as the one `native_decide` adds). -/
  | declined
  /-- The checker exited 3: it gave no answer (a usage or parse error, its fuel ran out). -/
  | noAnswer
  /-- No verdict. One of these occurred:

  * the export was not complete;
  * the checker exited 0 but did not say that it accepted each record;
  * the checker exited 1 without a rejection (an uncaught exception);
  * the checker gave a different exit code;
  * an exception occurred during the export. -/
  | error
  /-- The checker did not finish in the time limit, and IDEiL killed it. -/
  | timeout
  /-- The export of the file with all that it uses is over the limit of the re-check
  (`Ideil.Kernel.Verify.exportMax`). No checker ran. -/
  | tooLarge
  /-- No checker ran. The checker is switched off, or its program was not found, or the program is
  not the one that IDEiL was built with. Or the file declares nothing to check. -/
  | unavailable
deriving BEq, Inhabited, Repr, Lean.ToJson, Lean.FromJson

/-- The most bytes that the export of a re-check can have: 1 GiB. The exporter stops at this limit.
The limit bounds the tables that the exporter keeps in this process, the size of the private file,
and the memory of the checker. -/
def exportMax : Nat := 1024 * 1024 * 1024

/-- The time limit (ms) of the checker for an export of `bytes` bytes: `timeoutMs`, and one more
millisecond for each 4 KiB. -/
def checkerTime (timeoutMs bytes : Nat) : Nat := timeoutMs + bytes / 4096

/-- What a re-check in progress does now. It is shown while it runs, and it decides nothing. -/
inductive Stage where
  /-- The declarations of the file and all that they use are written for the checker. -/
  | exporting
  /-- The checker runs on an export of `bytes` bytes. -/
  | checking (bytes : Nat)
deriving BEq, Inhabited, Repr, Lean.ToJson, Lean.FromJson

/-- Why the re-check does not judge an item of the file. -/
inductive UnjudgedKind where
  /-- An `unsafe` declaration: the exporter writes no unsafe constant, and no safe declaration
  can use one. -/
  | unsafeDecl
  /-- A `partial` definition. The constant that holds its body (the `_unsafe_rec` helper of the
  compiler, of `partial` safety) is not in the export. What the file can state about the definition
  rests on the opaque constant of its name, which is judged. -/
  | partialImpl
  /-- An `example`: it adds no constant to the environment, so there is nothing to export.
  Found wherever Lean elaborated one: written in the file, under a command combinator, made by
  a macro or by a command elaborator (`Ideil.Engine.Embedded.foundOf`). -/
  | exampleCmd
  /-- A declaration that Lean elaborated, but whose constant did not stay in the environment.
  Examples are a `recall`, or a command that elaborated a declaration and then put the environment
  back. Nothing of it is in the export. -/
  | discardedDecl
  /-- A command for which Lean kept no record of what it elaborated. Its information tree is not
  there, or information trees were switched off. What it elaborated is not known. Thus, it is not
  known that the file holds only judged items. -/
  | unseenCmd
deriving BEq, Inhabited, Repr, Lean.ToJson, Lean.FromJson

/-- An item of the file the re-check does not judge (`Ideil.Kernel.Verify.unjudgedOf`). -/
structure Unjudged where
  /-- Why it is not judged. -/
  kind : UnjudgedKind
  /-- The name of the declaration as the user wrote it (`example` for an example), with the macro
  scopes erased. It is empty for a constant that was not kept and whose name is internal. -/
  name : String
  /-- 0-based line of the declaration. -/
  line : Nat
deriving BEq, Inhabited, Repr, Lean.ToJson, Lean.FromJson

/-- The result of an export of the constants of a file and of a checker run on them. -/
structure Verdict where
  /-- How the run ended. -/
  outcome : Outcome
  /-- The exit code of the checker. It is `none` for a timeout or when no checker ran. -/
  code : Option UInt32 := none
  /-- The declarations the checker said it accepted (`accepted N declarations`). -/
  accepted : Nat := 0
  /-- The declarations IDEiL wrote into the export (with the dependency closure), counted as
  con-leche counts them (`Ideil.Kernel.Verify.Census.declarations`). -/
  records : Nat := 0
  /-- The number of the constants of the file that IDEiL meant to judge. These are the safe
  constants, because the exporter writes no unsafe constant. IDEiL confirmed that each of them has a
  record in the export. -/
  judged : Nat := 0
  /-- A short reason for a decline, a rejection, no answer or an error. -/
  reason : String := ""
  /-- An exported local type or body contains a placeholder for elaborator error recovery. -/
  hasRecovery : Bool := false
  /-- An exported local type or body contains a non-synthetic `sorry`. -/
  hasHole : Bool := false
  /-- Export plus checker wall time. -/
  ms : Nat := 0
  /-- Size of the exported NDJSON in bytes. -/
  exportBytes : Nat := 0
  /-- The part of `ms` that the export used. -/
  exportMs : Nat := 0
  /-- The checker that was asked to run. -/
  checker : Checker := .conLeche
  /-- The declaration a rejection or decline names (`[at theorem bad, …]`), if any. -/
  failingDecl? : Option Lean.Name := none
  /-- The declarations of the file whose constants all went into the export. An engine that knows
  the commands of the file fills this in. If not, it is `0`. -/
  judgedDecls : Nat := 0
  /-- The items of the file that the re-check does not judge: `unsafe` declarations, the bodies of
  `partial` definitions, and `example`s. An engine that knows the commands of the file fills this
  in. If this list is not empty, an acceptance is an acceptance of the judged part only. -/
  unjudged : Array Unjudged := #[]
deriving BEq, Inhabited, Repr, Lean.ToJson, Lean.FromJson

/-- The checker named the axiom that Lean uses for holes and error recovery. -/
def declinedForSorry (reason : String) : Bool :=
  if reason.startsWith "not implemented yet: use of the sorryAx axiom in " then true
  else match reason.splitOn " via sorryAx; first skipped: " with
    | [n, _] => n.toNat?.any (· > 0)
    | _ => false

/-- Only a decline for a local placeholder can lead to a separate check of other declarations. -/
def Verdict.canCheckPart (v : Verdict) : Bool :=
  v.checker == .conLeche && v.outcome == .declined && v.code == some 2 &&
    (v.hasRecovery || v.hasHole) && declinedForSorry v.reason

end Ideil.Kernel.Verify
