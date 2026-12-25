/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import LeanExport.Basic
import Ideil.Kernel.Types
import Ideil.Kernel.CheckerPins
import Ideil.Rt.IO
import Ideil.Rt.SharedRuntime
import Ideil.Rt.Sysroot
import Ideil.Rt.TestHooks

/-!
# On-save verified re-check

This module exports the constants that the file itself defines as NDJSON with `LeanExport`. The
exporter closes the set under dependencies, but it never exports the whole import closure (see
`docs/design/second-checker.md`). The module writes the export into a new private folder and reads
it back, both in pieces, so the process never holds the text of the export (`exportTo`,
`censusOf`). An export of more than `exportMax` bytes is given up, and no checker runs. Then it runs
`con-leche --verified --jobs=N FILE` on it. `check` never throws. Each outcome is a `Verdict`, and
`judge` decides it:

* Exit 0 is an acceptance only if two conditions are true. First, the output of the checker has its
  line `con-leche: accepted N declarations`, and `N` is at least the number of declarations that
  IDEiL wrote. IDEiL counts them as con-leche counts them (`Census.declarations`). That is, each
  declaration record counts one, and all the `quot` records of the quotient package together count
  one. Second, before the run, IDEiL confirmed two facts about the file that it read back. The file
  holds a record of each declaration that IDEiL means to judge, and the file ends with a complete
  last line. (con-leche accepts three kinds of such files with exit 0 and a smaller count. These are
  an empty file, a file with only the metadata line, and a file cut at a line boundary.)
* Exit 1 is a rejection only with the rejection text of the checker (`invalid:`). Exit 1 with a
  different output (an uncaught exception, such as a file that is not there) is an error.
* Exit 2 is a decline (a use of `sorryAx`, or a different axiom that the checker does not accept).
* Exit 3 is no answer (a usage or parse error, or its fuel ran out). It is never a rejection.
* All other exit codes, an incomplete export and an exception during the export are errors.

IDEiL takes a verdict only from the checker program that IDEiL was built with (`checkerPins`: its
size and sha256, recorded at build time). IDEiL reads the program one time and compares its bytes
with the pin. Then it writes the same bytes into the private folder of the run (mode 0700) and runs
them from there (`stageChecker`). Thus, the program that runs is the program that IDEiL compared. A
program that is different gives `unavailable` with the reason. The editor shows this as "no second
checker", and never as a tick.

The folder of a run holds the export and the copy of the checker, and its name holds the id of the
process that made it (`withCheckDir`). The run removes it. A process that is killed during a run
leaves it: the app removes the ones of its own processes when it quits, and each run first removes
the ones whose process is gone (`removeCheckDirs`).
-/

namespace Ideil.Kernel.Verify

open Lean

-- `Checker`, `Outcome`, `Verdict`: `Ideil/Kernel/Types.lean` (serialised by the worker).

namespace Checker

/-- The checker's executable name (`off` for none). -/
def name : Checker → String
  | .conLeche => "con-leche"
  | .off => "off"

/-- The checker named `s`, `none` for an unknown name. -/
def parse? : String → Option Checker
  | "con-leche" => some .conLeche
  | "off" => some .off
  | _ => none

end Checker

/-- The constants added after the imports. These are the declarations of the file itself, with the
auxiliary ones such as `match_1` and the equation lemmas. -/
def localConstants (env : Environment) : Array Name :=
  env.constants.foldStage2 (fun acc n _ => acc.push n) #[]

/-- True if constant `ci` is one that the re-check does not include. Such a constant is an unsafe
constant (the exporter writes none), or a `partial` definition. An example of a `partial` definition
is the `_unsafe_rec` helper that the compiler adds next to a recursive definition. The kernel of
Lean lets no safe declaration use either one. Thus, no theorem rests on them. -/
def notJudged (ci : ConstantInfo) : Bool :=
  ci.isUnsafe || match ci with
    | .defnInfo d => d.safety == .partial
    | _ => false

/-- True if `n` is the copy that the compiler makes of a safe definition: `X._unsafe_rec` next to a
definition `X` of `safe` safety. Structural or well-founded recursion adds such a copy. Its
equations are those of `X`, which the re-check judges. The copy is only what compiled code runs. The
helper of a `partial def` is not such a copy, because `X` is then an opaque constant and the helper
holds the only body. -/
def compilerCopy (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p "_unsafe_rec" =>
    match env.find? p with
    | some (.defnInfo d) => d.safety == .safe
    | _ => false
  | _ => false

/-- The reason why the re-check does not include the constant `n` of the file (with info `ci`). The
editor uses this name for it (`UnjudgedKind`). The result is `none` in two cases:

* the re-check judges the constant (`notJudged` is false);
* the constant is the copy that the compiler makes of a judged definition (`compilerCopy`). -/
def unjudgedKind? (env : Environment) (n : Name) (ci : ConstantInfo) : Option UnjudgedKind :=
  if !notJudged ci || compilerCopy env n then none
  else if ci.isUnsafe then some .unsafeDecl
  else some .partialImpl

/-- The constants of `names` that the re-check does not include (`unjudgedKind?`). `names` holds the
constants of the file from one command. Each constant goes to the declaration that it belongs to.
That declaration is the longest of `owners` that is a prefix of the name of the constant, or else
the constant itself. (`owners` are the constants of the command that the user sees.) The result has
one entry for each such declaration. The entry is `unsafeDecl` when one of its excluded constants is
unsafe. -/
def unjudgedOf (env : Environment) (names owners : Array Name) :
    Array (Name × UnjudgedKind) := Id.run do
  let mut out : Array (Name × UnjudgedKind) := #[]
  for n in names do
    let some ci := env.find? n | continue
    let some k := unjudgedKind? env n ci | continue
    let longest : Option Name := owners.foldl (init := none) fun best o =>
      if !o.isPrefixOf n then best
      else match best with
        | some b => if o.getNumParts > b.getNumParts then some o else best
        | none => some o
    let root := longest.getD n
    match out.findIdx? (·.1 == root) with
    | some i =>
      out := out.modify i fun (r, k0) => (r, if k0 == .unsafeDecl then k0 else k)
    | none => out := out.push (root, k)
  return out

/-- The file's own constants the re-check judges: `localConstants` without the ones it leaves
out (`notJudged`). -/
def judgedConstants (env : Environment) : Array Name :=
  env.constants.foldStage2 (fun acc n ci => if notJudged ci then acc else acc.push n) #[]

/-- `LeanExport.dumpEnv env (some names)`, but with small initial hash maps. The default state of
`dumpEnv` allocates space for ten million expressions in advance (for exports of whole libraries).
This allocation alone costs about 0.4 s for each call. -/
def dumpConstants (env : Environment) (names : Array Name) : IO Unit := do
  let st : LeanExport.State := {
    visitedNames := (Std.HashMap.emptyWithCapacity 4096).insert .anonymous 0
    visitedLevels := (Std.HashMap.emptyWithCapacity 256).insert .zero 0
    visitedExprs := Std.HashMap.emptyWithCapacity 16384
    noMDataExprs := Std.HashMap.emptyWithCapacity 1024 }
  let act : LeanExport.M Unit := do
    LeanExport.initState env
    LeanExport.dumpMetadata
    for c in names do
      modify fun st => { st with noMDataExprs := {} }
      LeanExport.dumpConstant c
  let _ ← StateT.run (ReaderT.run act { env }) st

/-- NDJSON for `names` and their dependency closure. The exporter prints with `IO.println`. The
output is captured on this thread only. The re-check does not use this function, because the text of
a file that uses much of Mathlib has hundreds of megabytes (`exportTo`). -/
def exportNdjson (env : Environment) (names : Array Name) : IO String := do
  let (out, _) ← IO.FS.withIsolatedStreams (isolateStderr := false) (dumpConstants env names)
  return out

/-- The bytes that the export and its census hold at one time: 1 MiB. -/
def chunkBytes : Nat := 1024 * 1024

/-- How a caller follows a re-check in progress. -/
structure Watch where
  /-- Receives each stage when it starts. -/
  say : Stage → IO Unit := fun _ => pure ()
  /-- True when nobody waits for the verdict any more. The export and the checker then stop. -/
  over : IO Bool := return false

/-- The error of a re-check that stopped because `Watch.over` is true. -/
def overError : IO.Error := .userError "the re-check was given up"

/-- Writes the NDJSON of `names` and their dependency closure to `f`, in pieces of `chunkBytes`. The
result is the number of bytes, or `none` when the export has more than `max` bytes. The export then
stopped there. The exporter prints with `IO.println`, and only the standard output of this thread
goes to `f`. -/
def exportTo (f : Ideil.Rt.IO.Fd) (env : Environment) (names : Array Name)
    (max : Nat := exportMax) (over : IO Bool := return false) : IO (Option Nat) := do
  let buf ← IO.mkRef ""
  let count ← IO.mkRef 0
  let large ← IO.mkRef false
  let put (s : String) : IO Unit := do
    let n ← count.modifyGet fun n => (n + s.utf8ByteSize, n + s.utf8ByteSize)
    if n > max then
      large.set true
      throw overError
    let full ← buf.modifyGet fun b =>
      let b := b ++ s
      (decide (b.utf8ByteSize ≥ chunkBytes), b)
    if full then
      if ← over then throw overError
      f.writeAll (← buf.swap "").toUTF8
  let stream : IO.FS.Stream :=
    { flush := pure (), read := fun _ => return .empty, getLine := return "", putStr := put,
      write := fun b => match String.fromUTF8? b with
        | some s => put s
        | none => throw (.userError "the export is not text"),
      isTty := return false }
  let old ← IO.setStdout stream
  try
    try dumpConstants env names finally discard <| IO.setStdout old
    f.writeAll (← buf.swap "").toUTF8
    return some (← count.get)
  catch e => if ← large.get then return none else throw e

/-! ### What the export file holds -/

/-- What an export file holds, as IDEiL reads it back before the checker runs. -/
structure Census where
  /-- The declaration records (`def`, `thm`, `opaque`, `axiom`, `inductive`, `quot` lines). -/
  records : Nat := 0
  /-- Of `records`, the `quot` records (the exporter writes one per constant of the quotient
  package: `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`). -/
  quotRecords : Nat := 0
  /-- True if a `quot` record of kind `type` (the record of `Quot` itself) is one of them. -/
  quotType : Bool := false
  /-- Of `records`, the `axiom` records of `Quot.sound` and `sorryAx`. -/
  builtinAxioms : Nat := 0
  /-- The constants the declaration records name (an inductive record names its types,
  constructors and recursors). -/
  declared : Std.HashSet Name := {}
  /-- True if the file is not empty, ends with a newline, and its last line is a JSON object. -/
  complete : Bool := false
  /-- The reason why the file cannot be read as an export, if there is one. An example is a line
  that is not JSON where JSON is necessary. Another example is a name record that refers to a name
  that is not given yet. -/
  problem? : Option String := none
deriving Inhabited

/-- The declarations of the export as con-leche counts them in its verdict line. The `--help` of
con-leche calls them "the stream's accepted declaration records", and it counts a copy of a record
of its built-in prelude. The count is one for each declaration record, with these exceptions:

* All the `quot` records together are one declaration. They are counted when the record of `Quot`
  itself is one of them. con-leche installs the quotient package as one block of its prelude and
  drops the copy in the export.
* The `axiom` records of `Quot.sound` (part of that block) and of `sorryAx` are not counted.
  con-leche tolerates `sorryAx` and never takes it as a declaration of the file.

Each exception was measured on the con-leche and con-ron of Lean 4.36.0, on exports with and without
each record (`docs/design/second-checker.md`, "The count"). -/
def Census.declarations (c : Census) : Nat :=
  c.records - c.quotRecords + (if c.quotType then 1 else 0) - c.builtinAxioms

/-- The keys of a declaration record. -/
def declKeys : Array String := #["def", "thm", "opaque", "axiom", "inductive", "quot"]

/-- The name `j` (a name index of the export) stands for in `names`. -/
private def nameAt (names : Std.HashMap Nat Name) (j : Json) : Option Name := do
  let i ← (j.getNat?).toOption
  if i == 0 then return .anonymous else names[i]?

/-- The names a declaration record `body` (the value of its key `k`) declares. -/
private def declNames (names : Std.HashMap Nat Name) (k : String) (body : Json) :
    Option (Array Name) := do
  if k == "inductive" then
    let mut out := #[]
    for part in ["types", "ctors", "recs"] do
      let some (.arr xs) := (body.getObjVal? part).toOption | none
      for x in xs do
        out := out.push (← nameAt names (← (x.getObjVal? "name").toOption))
    return out
  return #[← nameAt names (← (body.getObjVal? "name").toOption)]

/-- A census in progress. The export is read in pieces, and no more of it is kept than the names it
gave and one line. -/
structure CensusReader where
  /-- The names that the name records gave. -/
  names : Std.HashMap Nat Name := {}
  /-- What the lines so far hold. `complete` is false until `finish`. -/
  census : Census := {}
  /-- The last complete line. -/
  last : ByteArray := .empty
  /-- The bytes after the last newline. -/
  rest : ByteArray := .empty
deriving Inhabited

namespace CensusReader

/-- The start of a name record. -/
private def nameHead : ByteArray := "{\"in\":".toUTF8

/-- The starts of the declaration records, with their keys. -/
private def declHeads : Array (String × ByteArray) :=
  declKeys.map fun k => (k, s!"\{\"{k}\":".toUTF8)

/-- True if `b` has the bytes `head` at `i`, before `stop`. -/
private def headAt (b head : ByteArray) (i stop : Nat) : Bool :=
  i + head.size ≤ stop && head.size.all fun j _ => b.get! (i + j) == head.get! j

/-- The reader after the line of `b` from `start` to `stop` (without its newline). Only the name
records and the declaration records are parsed. The function skips expression and level records by
their first key. Nothing is read after a line that cannot be read (`Census.problem?`). -/
def line (r : CensusReader) (b : ByteArray) (start stop : Nat) : CensusReader :=
  if r.census.problem?.isSome then r else
  let bad (why : String) : CensusReader :=
    { r with census := { r.census with problem? := some why } }
  let json? : Unit → Option Json := fun _ => do
    (Json.parse (← String.fromUTF8? (b.extract start stop))).toOption
  if headAt b nameHead start stop then
    match json? () with
    | none => bad "a name record is not JSON"
    | some o =>
    match ((o.getObjVal? "in").bind (·.getNat?)).toOption with
    | none => bad "a name record has no index"
    | some i =>
      let n? : Option Name :=
        match (o.getObjVal? "str").toOption, (o.getObjVal? "num").toOption with
          | some s, _ => do
            let p ← nameAt r.names (← (s.getObjVal? "pre").toOption)
            return .str p (← (s.getObjVal? "str" >>= (·.getStr?)).toOption)
          | none, some n => do
            let p ← nameAt r.names (← (n.getObjVal? "pre").toOption)
            return .num p (← (n.getObjVal? "i" >>= (·.getNat?)).toOption)
          | none, none => none
      match n? with
      | none => bad s!"name record {i} is not well formed"
      | some n => { r with names := r.names.insert i n }
  else
    match declHeads.find? fun (_, h) => headAt b h start stop with
    | none => r
    | some (k, _) =>
      match json? () with
      | none => bad s!"a {k} record is not JSON"
      | some o =>
      match (o.getObjVal? k).toOption with
      | none => bad s!"a {k} record has no body"
      | some body =>
      match declNames r.names k body with
      | none => bad s!"a {k} record names an unknown name"
      | some ns =>
        let isQuot := k == "quot"
        let quotType := isQuot && (body.getObjValAs? String "kind").toOption == some "type"
        let builtin := k == "axiom" && ns.any fun n => n == ``Quot.sound || n == ``sorryAx
        let c := r.census
        { r with census :=
            { c with records := c.records + 1,
                     quotRecords := c.quotRecords + if isQuot then 1 else 0,
                     quotType := c.quotType || quotType,
                     builtinAxioms := c.builtinAxioms + if builtin then 1 else 0,
                     declared := ns.foldl (·.insert ·) c.declared } }

/-- The place of the first newline of `b` from `i` on. -/
private def newline? (b : ByteArray) (i : Nat) : Option Nat :=
  if h : i < b.size then if b[i] == 10 then some i else newline? b (i + 1) else none
termination_by b.size - i

/-- The reader after the next bytes `piece` of the export. -/
def feed (r : CensusReader) (piece : ByteArray) : CensusReader := Id.run do
  -- (no newline is in what is kept, so the search starts at the new bytes)
  let from' := r.rest.size
  let b := if from' == 0 then piece else r.rest ++ piece
  let mut r := { r with rest := .empty }
  let mut start := 0
  let mut seek := from'
  let mut last? : Option (Nat × Nat) := none
  while true do
    let some stop := newline? b seek | break
    r := r.line b start stop
    last? := some (start, stop)
    start := stop + 1
    seek := start
  if let some (i, j) := last? then r := { r with last := b.extract i j }
  return { r with rest := b.extract start b.size }

/-- The census of all that was read. It is complete when the bytes end with a newline and the last
line is a JSON object. -/
def finish (r : CensusReader) : Census :=
  if r.census.problem?.isSome then r.census
  else if !r.rest.isEmpty then (r.line r.rest 0 r.rest.size).census
  else
    let ok := (String.fromUTF8? r.last).any fun l =>
      (Json.parse l).toOption.any fun | .obj _ => true | _ => false
    { r.census with complete := ok }

end CensusReader

/-- The contents of the export text `nd` (`Census`). -/
def census (nd : String) : Census := (({} : CensusReader).feed nd.toUTF8).finish

/-- The census of the export at `file`, with the number of bytes read. The file is read in pieces of
`chunkBytes`. The result is `none` when the file has more than `max` bytes. The function fails when
`file` is not a regular file. -/
def censusOf (file : System.FilePath) (max : Nat := exportMax) (over : IO Bool := return false) :
    IO (Option (Census × Nat)) :=
  Ideil.Rt.IO.withFd (Ideil.Rt.IO.Fd.openUser file) fun f => do
    unless (← f.stat).kind == .file do throw (.userError s!"{file}: not a regular file")
    let mut r : CensusReader := {}
    let mut bytes := 0
    while true do
      if ← over then throw overError
      let b ← f.readSome chunkBytes
      if b.isEmpty then break
      bytes := bytes + b.size
      if bytes > max then return none
      r := r.feed b
    return some (r.finish, bytes)

/-- The reason why the export with census `c` does not cover the constants `judged` (the safe
constants of the file itself). The export is not complete, or it cannot be read, or it has no record
of one of them. The result is `none` when the export covers all of them. -/
def coverageProblem? (c : Census) (judged : Array Name) : Option String :=
  if let some p := c.problem? then some s!"the export could not be read back: {p}"
  else if !c.complete then some "the export file does not end with a complete line"
  else match judged.find? (!c.declared.contains ·) with
    | some n => some s!"the export holds no record of {n}"
    | none => none

/-- `coverageProblem?` for constants given by their printed names (`Name.toString`, as a list of
names written by another program gives them). -/
def coverageProblemNamed? (c : Census) (names : Array String) : Option String :=
  if let some p := c.problem? then some s!"the export could not be read back: {p}"
  else if !c.complete then some "the export file does not end with a complete line"
  else
    let declared : Std.HashSet String := c.declared.fold (init := {}) fun s n => s.insert n.toString
    match names.find? (!declared.contains ·) with
    | some n => some s!"the export holds no record of {n}"
    | none => none

/-! ### The checker program -/

/-- The path of a bundled checker. It is in the `bin` folder of the sysroot. In the test build, when
the toolchain hook is set, it is in the `bin` folder of the hook
(`Ideil.Rt.TestHooks.Hook.toolchain`). The product runs no checker that an environment variable
names, because the product shows its answer as a verified check. -/
def checkerPath (exe : String) : IO System.FilePath := do
  if let some tc ← Ideil.Rt.TestHooks.get .toolchain then
    return (tc : System.FilePath) / "bin" / exe
  return (← Ideil.Rt.sysroot) / "bin" / exe

/-- The reason why the bytes `b`, read from `path`, are not the checker `exe` that IDEiL was built
with. The pins `pins` (by default `checkerPins`) give the size and the sha256. The result is `none`
when the bytes are the pinned checker. -/
def pinMismatch? (exe : String) (path : System.FilePath) (b : ByteArray)
    (pins : Array CheckerPin := checkerPins) : Option String :=
  match pins.find? (·.name == exe) with
  | none => some s!"this build of IDEiL recorded no {exe} to compare {path} with"
  | some pin =>
    let differs := s!"{path} is not the {exe} this IDEiL was built with"
    if b.size != pin.bytes then some s!"{differs} ({b.size} bytes, the build's has {pin.bytes})"
    else if Ideil.Rt.sha256Bytes b != pin.sha256 then some s!"{differs} (its sha256 differs)"
    else none

/-- The program to run as the checker `exe` in the private folder `dir` (mode 0700), or the reason
why there is none.

The function reads the program at `checkerPath exe` one time. Then it compares the bytes with the
pins (`pinMismatch?`). If they are the pinned bytes, the function writes the same bytes to `dir/exe`
and makes that file executable for this user only. That copy is the program that runs. Thus, IDEiL
never runs a program that was put in the place of the toolchain program after the comparison. In the
test build, with the toolchain hook set, the program is the stand-in of the hook. IDEiL runs it
where it is and does not compare it. -/
def stageChecker (exe : String) (dir : System.FilePath)
    (pins : Array CheckerPin := checkerPins) : IO (Except String System.FilePath) := do
  let path ← checkerPath exe
  if (← Ideil.Rt.TestHooks.get .toolchain).isSome then
    return if ← Ideil.Rt.IO.fileExists path then .ok path else .error s!"{exe} not found"
  let some pin := pins.find? (·.name == exe)
    | return .error s!"this build of IDEiL recorded no {exe} to compare {path} with"
  -- (read with a limit of one byte more than the pin's size: a larger program is refused unread)
  let b ← match ← Ideil.Rt.IO.readUser path (pin.bytes + 1) with
    | .ok b _ => pure b
    | .absent => return .error s!"{exe} not found"
    | .refused (.tooLarge size _) =>
      return .error s!"{path} is not the {exe} this IDEiL was built with ({size} bytes, the \
        build's has {pin.bytes})"
    | .refused r => return .error s!"{path} {r.text}"
  if let some why := pinMismatch? exe path b pins then return .error why
  let copy := dir / exe
  try
    Ideil.Rt.IO.withFd (Ideil.Rt.IO.Fd.openPrivate copy) (·.writeAll b)
    IO.setAccessRights copy { user := { read := true, write := true, execution := true } }
  catch e => return .error s!"the checker could not be staged: {e}"
  return .ok copy

/-- The worker count passed as `--jobs`: half the hardware threads `hw`, at most 8 and at least
2. -/
def jobsFor (hw : Nat) : Nat := max 2 (min 8 (hw / 2))

/-- `jobsFor` of this machine's hardware threads. -/
def jobs : Nat := jobsFor (System.Platform.Internal.getHardwareConcurrency ()).toNat

/-! ### The rule -/

private def clip (s : String) (n : Nat := 160) : String :=
  if s.length ≤ n then s else (s.take n).toString ++ "…"

/-- The count from the verdict line `con-leche: accepted N declarations …` of con-leche in `out`.
The line must start with exactly that text, and `N` must be a decimal numeral. The result is `none`
if there is no such line. -/
def parseAccepted? (out : String) : Option Nat := do
  let pre := "con-leche: accepted "
  let line ← (out.splitOn "\n").find? (·.startsWith pre)
  let rest := (line.drop pre.length).toString
  let (n, tail) := match rest.splitOn " " with
    | n :: tail => (n, tail)
    | [] => ("", [])
  if !(tail.head? == some "declarations") then none
  n.toNat?

/-- True if `l` is one of the informational lines of the checker (its progress heartbeat,
`--progress`). These lines never carry the reason for a verdict. -/
def informational (l : String) : Bool :=
  ["con-leche: parse done", "con-leche: install ", "con-leche: check ", "con-leche: done:",
    "progress"].any (l.startsWith ·)

/-- True if line `l` carries the rejection text of the checker. -/
def rejectionLine (l : String) : Bool := l.startsWith "con-leche: invalid: "

/-- True if line `l` carries the decline text of the checker. This text is one of these:

* `declined: REASON`
* `not implemented yet: REASON`
* the summary of a run that skipped the declarations that rest on an axiom that the checker
  tolerates (`sorryAx`). An example of this summary is `declined (N declarations checked, K skipped
  for tolerated axioms) (--verified): K via sorryAx; first skipped: NAMES`.
-/
def declineLine (l : String) : Bool :=
  l.startsWith "con-leche: declined: " || l.startsWith "con-leche: declined (" ||
    l.startsWith "con-leche: not implemented yet: "

/-- `s` with the macro scopes of each name in it erased, as `Name.eraseMacroScopes` erases them. The
function drops each `._@.` up to the end of the `._hyg.N` that follows it (`hid._@.M._hyg.3` ↦
`hid`). The main module there can be the address of a file. The function keeps text without a whole
tail of this form as it is. -/
partial def eraseMacroScopesIn (s : String) : String :=
  match s.splitOn "._@." with
  | [] | [_] => s
  | head :: rest =>
    let tail := "._@.".intercalate rest
    match tail.splitOn "._hyg." with
    | [] | [_] => s
    | _ :: after =>
      let after := "._hyg.".intercalate after
      -- the scopes: numbers separated by dots
      let cs := after.toList
      let isScope (c : Char) := c.isDigit || c == '.'
      let n := (cs.takeWhile isScope).length
      -- a trailing dot belongs to the text after the name
      let n := if n > 0 && cs[n - 1]? == some '.' then n - 1 else n
      if n == 0 || !(cs.headD ' ').isDigit then s
      else head ++ eraseMacroScopesIn (String.ofList (cs.drop n))

/-- The reason in line `l`. The function drops these parts:

* a `con-leche: ` prefix;
* the location and mode tail (` [at theorem bad, …] (--verified) t=0.1s`);
* the verdict word (`declined: `, `invalid: `, `internal error: `).

It shows each name in the reason with its macro scopes erased (`eraseMacroScopesIn`). The summary of
the skipped declarations (`declineLine`) becomes its detail followed by its counts:
`1 via sorryAx; first skipped: bad (295 declarations checked, 1 skipped for tolerated axioms)`. -/
def reasonOf (l : String) : String :=
  let l := l.trimAscii.toString
  let l := if l.startsWith "con-leche: " then (l.drop "con-leche: ".length).toString else l
  let l := match l.splitOn ") (--verified): " with
    | [head, detail] =>
      if head.startsWith "declined (" then
        s!"{detail} ({(head.drop "declined (".length).toString})"
      else l
    | _ => l
  let l := match l.splitOn " [at " with
    | head :: _ :: _ => head
    | _ => l
  let l := match l.splitOn " (--verified)" with
    | head :: _ :: _ => head
    | _ => l
  let l := ["declined: ", "invalid: ", "internal error: "].foldl (init := l) fun l p =>
    if l.startsWith p then (l.drop p.length).toString else l
  clip (eraseMacroScopesIn l)

/-- The reason of a run that ended with exit code `code`, from its standard error `err` and its
output `out`. The reason is the first line that carries the text that the code calls for (a
rejection for 1, a decline for 2). If there is no such line, the reason is the first line that is
not informational (`informational`). That line must also not be the verdict line of an acceptance.
The function reads the standard error first. -/
def parseReason (code : UInt32) (out err : String) : String :=
  let lines := ((err.splitOn "\n") ++ (out.splitOn "\n")).map (·.trimAscii.toString)
    |>.filter (!·.isEmpty)
  let wanted := lines.find? fun l => (code == 1 && rejectionLine l) || (code == 2 && declineLine l)
  let any := lines.find? fun l => !informational l && !l.startsWith "con-leche: accepted "
  reasonOf ((wanted <|> any).getD "")

/-- The declaration that con-leche names in its location tag:
`… [at theorem bad, fold position 302] …` ↦ `bad` (`Foo.bar` for a dotted name). If there is no tag,
the result is the first declaration that con-leche names as skipped
(`… first skipped: second, first` ↦ `second`). -/
def parseFailingDecl? (out : String) : Option Name := do
  let rest ← match out.splitOn "[at " with
    | _ :: r :: _ => some r
    | _ =>
      match out.splitOn "first skipped: " with
      | _ :: r :: _ =>
        let w := ((r.splitOn "\n").head?.getD "").takeWhile fun c =>
          !(c == ',' || c == ')' || c.isWhitespace)
        let n := w.toString.toName
        if n.isAnonymous then none else return n
      | _ => none
  let tag := ((rest.splitOn ",").head?.getD "").splitOn "]" |>.head?.getD ""
  let words := (tag.splitOn " ").filter (!·.isEmpty)
  let w ← match words with
    | [_kind, name] => some name
    | _ => none
  let n := w.toName
  if n.isAnonymous then none else some n

/-- **The rule of the verdict of the re-check.** This function tells what a con-leche run says. The
run is on an export of `records` declarations (`Census.declarations`, the unit of count of
con-leche). The export covers the `judged` constants of the file (`coverageProblem?` found nothing).
The inputs are the exit code `code?` (`none`: killed at the time limit), the output `out` and the
standard error `err`.

The function decides by the exit code first and by the text second:

* 0 with a verdict line whose count is at least `records` accepts.
* 0 without that line, or with a rejection, a decline or a failure in its output, is an error.
* 1 with the rejection text rejects. 1 without it is an error.
* 2 declines.
* 3 is no answer.
* All other codes are errors. -/
def judge (records judged : Nat) (code? : Option UInt32) (out err : String) : Verdict :=
  let base : Verdict := { outcome := .error, code := code?, records, judged }
  match code? with
  | none => { base with outcome := .timeout }
  | some 0 =>
    -- an exit 0 whose output also rejects, declines or failed says two things: no acceptance
    let all := ((err ++ "\n" ++ out).splitOn "\n").map (·.trimAscii.toString)
    if let some l := all.find? fun l =>
        rejectionLine l || declineLine l || l.startsWith "uncaught exception" ||
          l.startsWith "con-leche: internal error" then
      { base with reason := s!"con-leche exited 0 but also said: {reasonOf l}" }
    else
    match parseAccepted? out with
    | some n =>
      if n ≥ records then { base with outcome := .accepted, accepted := n }
      else { base with accepted := n,
                       reason := s!"con-leche said it accepted {n} declarations of the \
                         {records} written" }
    | none => { base with reason := "con-leche exited 0 without its verdict line" }
  | some 1 =>
    let all := err ++ "\n" ++ out
    if ((all.splitOn "\n").map (·.trimAscii.toString)).any rejectionLine then
      { base with outcome := .rejected, reason := parseReason 1 out err,
                  failingDecl? := parseFailingDecl? all }
    else { base with reason := parseReason 1 out err }
  | some 2 =>
    { base with outcome := .declined, reason := parseReason 2 out err,
                failingDecl? := parseFailingDecl? (err ++ "\n" ++ out) }
  | some 3 => { base with outcome := .noAnswer, reason := parseReason 3 out err }
  | some c => { base with reason := s!"exit code {c}: {parseReason c out err}" }

/-- The start of the name of a run's private folder, before the id of the process that made it. -/
def checkDirStem : String := "ideil-check-"

/-- The process that made the folder named `name`, when `name` is `checkDirStem`, the id, the time
and the count of `Ideil.Rt.IO.createTempDir`, joined by hyphens. -/
def checkDirPid? (name : String) : Option Nat := do
  guard (name.startsWith checkDirStem)
  let [pid, time, count] := (name.drop checkDirStem.length).toString.splitOn "-" | none
  discard time.toNat?
  discard count.toNat?
  pid.toNat?

/-- Removes from the folder `base` each private folder of a run (`checkDirPid?`) whose process id
satisfies `gone`. A symbolic link and a file of such a name stay, and so does a folder whose process
`gone` cannot decide or that cannot be removed. -/
def removeCheckDirs (base : System.FilePath) (gone : Nat → IO Bool) : IO Unit := do
  for name in ← (try Ideil.Rt.IO.listDir base catch _ => pure #[]) do
    let some pid := checkDirPid? name | continue
    try
      if (← Ideil.Rt.IO.lstat (base / name)).kind == .dir && (← gone pid) then
        Ideil.Rt.IO.removeAll (base / name)
    catch _ => pure ()

/-- Runs `act` on a new private folder (mode 0700) and removes the folder. The folders that runs of
gone processes left are removed first (`removeCheckDirs`). -/
private def withCheckDir {α : Type} (act : System.FilePath → IO α) : IO α := do
  removeCheckDirs (← Ideil.Rt.IO.tempBase) fun pid =>
    return (← Ideil.Rt.IO.probeProcess pid) == .gone
  let dir ← Ideil.Rt.IO.createTempDir (mode := 0o700)
    (stem := s!"{checkDirStem}{← IO.Process.getPID}")
  tryFinally (act dir) (try Ideil.Rt.IO.removeAll dir catch _ => pure ())

/-- Runs `cmd args` with a timeout. The result is `none` on timeout, and when `over` is true. The
child is then killed. Each
`DYLD_` variable of this process is unset for the child (as `Ideil.Engine.SharedRuntime.loaderEnv`
does for the worker). If not, the dynamic loader can load other libraries into the checker. -/
def runWithTimeout (cmd : String) (args : Array String) (timeoutMs : Nat)
    (over : IO Bool := return false) : IO (Option (UInt32 × String × String)) := do
  let env := (← Ideil.Rt.IO.environ).filterMap fun (k, _) =>
    if k.startsWith "DYLD_" then some (k, none) else none
  let some o ← Ideil.Rt.IO.runUngated { cmd, args, env } (timeoutMs? := some timeoutMs)
      (over := over)
    | return none
  return some (o.exitCode, o.stdout, o.stderr)

/-- Runs `checker` on the NDJSON file `file` in the private folder `dir`, and judges the run
(`judge`). The file was written with `records` declarations (`Census.declarations`) and covers the
`judged` constants. IDEiL takes no verdict from a program that is not the one that IDEiL was built
with (`stageChecker`). The outcome is then `unavailable` with the reason. -/
def runChecker (checker : Checker) (dir file : System.FilePath) (records judged : Nat)
    (timeoutMs : Nat := 30000) (over : IO Bool := return false) : IO Verdict := do
  let exe := checker.name
  let path ← match ← stageChecker exe dir with
    | .ok p => pure p
    | .error why => return { outcome := .unavailable, reason := why, checker, records, judged }
  let r ← runWithTimeout path.toString #["--verified", s!"--jobs={jobs}", file.toString] timeoutMs
    over
  let v := match r with
    | some (code, out, err) => judge records judged (some code) out err
    | none => judge records judged none "" ""
  return { v with checker }

/-- Why the re-check does not run on an export of more than `max` bytes. -/
def tooLargeReason (max : Nat) : String :=
  s!"the file with all that it uses is more than {max / 1000000} MB, the limit of the second check"

/-- The re-check of an export `file` that a different program wrote, of the constants printed in
`names`. The proofs gate uses this function (`scripts/proofs-check.sh`). It applies the rule of the
re-check of the editor. Before con-leche runs, the function reads the file and takes its census
(`census`, `coverageProblemNamed?`). con-leche runs on a private copy (`runChecker`, with its folder
made here), with the time limit `timeoutMs`. A file of more than `exportMax` bytes is not read to
its end, and no checker runs on it. -/
def checkExport (file : System.FilePath) (names : Array String) (timeoutMs : Nat := 600000) :
    IO Verdict := do
  let t0 ← Ideil.Rt.IO.monoMs
  try
    let some (c, bytes) ← censusOf file
      | return { outcome := .tooLarge, reason := tooLargeReason exportMax, judged := names.size }
    if let some why := coverageProblemNamed? c names then
      return { outcome := .error, reason := why, records := c.declarations, judged := names.size,
               exportBytes := bytes }
    let v ← withCheckDir fun dir =>
      runChecker .conLeche dir file c.declarations names.size timeoutMs
    return { v with ms := (← Ideil.Rt.IO.monoMs) - t0, exportBytes := bytes }
  catch e =>
    return { outcome := .error, reason := clip (toString e), ms := (← Ideil.Rt.IO.monoMs) - t0 }

/-- Why there is nothing to check: the file declares no constant the re-check judges. -/
def nothingToCheck : String := "the file declares no constant for the re-check to check"

/-- The re-check of the constants `names` of `env` in the private folder `dir`. This is the middle
part of `check`. `t0` is the time when the re-check started. -/
private def inDir (checker : Checker) (timeoutMs : Nat) (dir : System.FilePath)
    (env : Environment) (names : Array Name) (t0 max : Nat) (watch : Watch) : IO Verdict := do
  let file := dir / "check.ndjson"
  let large : Verdict :=
    { outcome := .tooLarge, reason := tooLargeReason max, checker, judged := names.size }
  let some written ← Ideil.Rt.IO.withFd (Ideil.Rt.IO.Fd.openPrivate file)
      fun f => exportTo f env names max watch.over
    | return large
  let some (c, read) ← censusOf file max watch.over | return large
  let t1 ← Ideil.Rt.IO.monoMs
  let refuse (reason : String) : Verdict :=
    { outcome := .error, reason, checker, records := c.declarations, judged := names.size }
  let v ← if read != written then
      pure (refuse s!"the export has {read} bytes, and {written} were written")
    else match coverageProblem? c names with
    | some why => pure (refuse why)
    | none => do
      watch.say (.checking written)
      runChecker checker dir file c.declarations names.size (checkerTime timeoutMs written)
        watch.over
  return { v with exportBytes := written, exportMs := t1 - t0 }

/-- Export exactly the specified roots and their dependencies. The census must find every root
in the private copy before the checker runs. The export has at most `max` bytes, and the checker
gets more time for a large one (`checkerTime`). -/
def checkRoots (checker : Checker) (env : Environment) (names : Array Name) (timeoutMs : Nat)
    (watch : Watch := {}) (max : Nat := exportMax) : IO Verdict := do
  if checker == .off then return { outcome := .unavailable, checker }
  let t0 ← Ideil.Rt.IO.monoMs
  try
    if names.isEmpty then
      return { outcome := .unavailable, reason := nothingToCheck, checker }
    watch.say .exporting
    let v ← withCheckDir fun dir => inDir checker timeoutMs dir env names t0 max watch
    return { v with ms := (← Ideil.Rt.IO.monoMs) - t0 }
  catch e =>
    return { outcome := .error, reason := clip (toString e), checker,
             ms := (← Ideil.Rt.IO.monoMs) - t0 }

/-- Exports the constants of the file from `env` and checks them. The function writes the export
into a new private folder and reads it back. Before the checker runs, it confirms that the export
covers the constants of the file itself (`census`, `coverageProblem?`). -/
def check (checker : Checker) (env : Environment) (timeoutMs : Nat := 30000)
    (watch : Watch := {}) (max : Nat := exportMax) : IO Verdict := do
  if checker == .off then return { outcome := .unavailable, checker }
  let names := judgedConstants env
  let v ← checkRoots checker env names timeoutMs watch max
  unless v.outcome == .declined && declinedForSorry v.reason do return v
  let contains (p : Expr → Bool) := names.any fun n =>
    (env.find? n).any fun ci => p ci.type || (ci.value? true).any p
  return { v with hasRecovery := contains Expr.hasSyntheticSorry,
                  hasHole := contains Expr.hasNonSyntheticSorry }

/-- The status label for a non-synthetic hole. -/
def sorryLabel : String := "check: skipped: the file uses sorry"

/-- What the local constants establish about the decline. A checker message alone does not
identify which kind of placeholder led to it. -/
def Verdict.sorryCause (v : Verdict) : String :=
  if v.hasRecovery then
    if v.hasHole then "error recovery and sorry" else "error recovery"
  else if v.hasHole then "the file uses sorry" else "sorryAx in the export"

/-- The words of a run that gave no answer (exit 3), for the badge and the marks: never a
rejection. -/
def noAnswerWords (reason : String) : String := s!"con-leche gave no answer: {reason}"

/-- How the editor names an item the re-check does not judge, with its line (1-based). -/
def Unjudged.text (u : Unjudged) : String :=
  match u.kind with
  | .unsafeDecl => s!"`unsafe` {u.name} (line {u.line + 1})"
  | .partialImpl => s!"`partial` {u.name} (line {u.line + 1})"
  | .exampleCmd => s!"an `example` (line {u.line + 1})"
  | .discardedDecl =>
    if u.name.isEmpty then s!"a declaration whose constant was not kept (line {u.line + 1})"
    else s!"{u.name}, whose constant was not kept (line {u.line + 1})"
  | .unseenCmd => s!"a command with no record of what it elaborated (line {u.line + 1})"

/-- The badge in the status bar while a re-check runs: what it waits for now. -/
def Stage.label : Stage → String
  | .exporting => "check: running: writing the declarations for con-leche"
  | .checking bytes => s!"check: running: con-leche checks {(bytes + 999999) / 1000000} MB"

/-- The badge in the status bar. It tells what the checker did:

* `✓` with a count, when the checker accepted that many declarations and the file holds nothing that
  the re-check does not judge.
* `partly judged:` with the counts, and no tick, when two conditions are true. The checker accepted
  what it was given, and the file holds items that the re-check does not judge (`Verdict.unjudged`).
* For a decline, that nothing was re-checked. -/
def Verdict.label (v : Verdict) : String :=
  match v.outcome with
  | .accepted =>
    if v.unjudged.isEmpty then s!"check: {v.checker.name} ✓ {v.accepted} ({v.ms} ms)"
    else s!"check: partly judged: {v.checker.name} accepted {v.judgedDecls}, \
      {v.unjudged.size} not judged ({v.ms} ms)"
  | .declined =>
    if declinedForSorry v.reason then s!"check: skipped: {v.sorryCause}"
    else s!"check: declined: {v.reason}"
  | .rejected => s!"check: rejected: {v.reason}"
  | .noAnswer => s!"check: no answer: {v.reason}"
  | .error => if v.reason.isEmpty then "check: error" else s!"check: error: {v.reason}"
  | .timeout => "check: timeout"
  | .tooLarge => s!"check: too large: {v.reason}"
  | .unavailable => if v.checker == .off then "check: off" else s!"check: n/a ({v.reason})"

/-- The CLI verdict line (`ideil-engine --check`). -/
def Verdict.line (v : Verdict) : String :=
  let base := match v.outcome with
    | .accepted => s!"{v.checker.name}: accepted {v.accepted} declarations"
    | .declined =>
    let why := if declinedForSorry v.reason then s!"{v.sorryCause}: " else ""
    s!"{v.checker.name}: declined: {why}{v.reason}"
    | .rejected => s!"{v.checker.name}: rejected: {v.reason}"
    | .noAnswer => s!"{v.checker.name}: no answer: {v.reason}"
    | .error => s!"{v.checker.name}: error: {v.reason}"
    | .timeout => s!"{v.checker.name}: timeout"
    | .tooLarge => s!"{v.checker.name}: not run: {v.reason}"
    | .unavailable => s!"{v.checker.name}: unavailable: {v.reason}"
  let notJudged := if v.unjudged.isEmpty then ""
    else s!"; not judged: {", ".intercalate (v.unjudged.map (·.text)).toList}"
  s!"{base} ({v.ms} ms, {v.records} records, {v.judged} judged, export {v.exportBytes} bytes in \
    {v.exportMs} ms){notJudged}"

/-- Exit code for the CLI: 0 accepted, 1 rejected, 2 declined, 3 no answer, an error, an
export over the limit or no checker, 4 a timeout. -/
def Verdict.exitCode (v : Verdict) : UInt32 :=
  match v.outcome with
  | .accepted => 0
  | .rejected => 1
  | .declined => 2
  | .timeout => 4
  | .noAnswer | .error | .tooLarge | .unavailable => 3

end Ideil.Kernel.Verify
