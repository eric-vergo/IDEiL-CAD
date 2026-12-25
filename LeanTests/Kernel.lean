/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import Ideil.Kernel.Verify
import LeanTests.Support.Args

/-!
# The re-check's rule, and con-leche on hand-built declarations

`ideil-kernel-test`:

* the rule of the verdict (`Ideil.Kernel.Verify.judge`) on the answers con-leche gives: an
  acceptance needs exit 0, the verdict line and a count of at least the declarations written
  (`Census.declarations`: the quotient package's `quot` records are one); exit 0
  with `accepted 0`, a short count or no line, exit 1 without the rejection wording (an uncaught
  exception), exit 3 (usage, parse, fuel) and any other code are no acceptance; exit 1 with
  `invalid:` rejects, exit 2 declines, exit 3 is no answer, never a rejection;
* what the export file holds (`census`, `coverageProblem?`): an empty file, a file with only the
  metadata line, a file cut at a line boundary and a file cut inside a line are refused before
  any checker runs;
* the worker count (`jobsFor`) and the program's comparison with its pin (`pinMismatch?`);
* the real con-leche of the toolchain, staged as the product stages it (`check`): a theorem added
  without any kernel check whose proof does not prove it is rejected, well-typed declarations are
  accepted with a count of at least the records written, and the C++ kernel rejects the bad one
  too (a check of the test).

Run by `tests/kernel/run.sh`. Exit code 0 when every check passes.
-/

open Lean Ideil.Kernel

private def mkThm (name : Name) (type value : Expr) : Declaration :=
  .thmDecl { name, levelParams := [], type, value, all := [name] }

private def mkDefn (name : Name) (type value : Expr) : Declaration :=
  .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe, all :=
                [name] }

/-- `env` with `d` added and no kernel check, as a file that sets `debug.skipKernelTC` adds it. -/
def addUnchecked (env : Environment) (d : Declaration) : IO Environment :=
  match env.addDeclCore 0 0 d none (doCheck := false) with
  | .ok e => pure e
  | .error _ => throw <| .userError "addDeclCore without checking failed"

/-- The metadata line of an export. -/
def metaLine : String :=
  "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"}}}\n"

/-- An export of one theorem `t` (a name, one expression line, the theorem). -/
def oneThm : String :=
  metaLine ++ "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"t\"}}\n" ++
    "{\"ie\":0,\"sort\":0}\n" ++
    "{\"thm\":{\"all\":[1],\"levelParams\":[],\"name\":1,\"type\":0,\"value\":0}}\n"

/-- With `--all`, runs the checks; exit code 0 when every check passes. -/
def main (args : List String) : IO UInt32 := do
  let program : LeanTests.Support.Program := { name := "ideil-kernel-test" }
  if let some code ← LeanTests.Support.argsAnswered? program args then return code
  if let some code ← LeanTests.Support.nothingAsked? program args then return code
  let pass ← IO.mkRef 0
  let fail ← IO.mkRef 0
  let report (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
    let tail := if detail.isEmpty then "" else ": " ++ detail
    IO.println s!"{if ok then "PASS" else "FAIL"} {name}{tail}"
    if ok then pass.modify (· + 1) else fail.modify (· + 1)
  let j := Verify.judge 24 2
  -- 1. the rule
  report "exit 0 with the count of every record accepts"
    ((j (some 0) "con-leche: accepted 24 declarations (--verified)\n" "").outcome == .accepted)
  report "exit 0 with a larger count accepts"
    ((j (some 0) "con-leche: accepted 30 declarations (--verified)\n" "").outcome == .accepted)
  report "exit 0 with accepted 0 is no acceptance"
    ((j (some 0) "con-leche: accepted 0 declarations (--verified)\n" "").outcome == .error)
  report "exit 0 with a short count is no acceptance"
    ((j (some 0) "con-leche: accepted 9 declarations (--verified)\n" "").outcome == .error)
  report "exit 0 without the verdict line is no acceptance"
    ((j (some 0) "" "").outcome == .error &&
     (j (some 0) "accepted 24 declarations\n" "").outcome == .error &&
     (j (some 0) "con-leche: accepted many declarations\n" "").outcome == .error)
  report "exit 0 that also rejects, declines or failed is no acceptance"
    ((j (some 0) "con-leche: accepted 24 declarations (--verified)\n"
        "con-leche: invalid: type mismatch [at theorem t, fold position 3]\n").outcome == .error &&
     (j (some 0) "con-leche: accepted 24 declarations\ncon-leche: declined: x\n" "").outcome ==
       .error &&
     (j (some 0) "con-leche: accepted 24 declarations\n" "uncaught exception: x\n").outcome ==
       .error)
  report "the reason of a missing answer is not an acceptance line"
    ((j (some 3) "con-leche: accepted 24 declarations\n" "").reason != "accepted 24 declarations")
  report "exit 1 with the rejection wording rejects, naming the declaration"
    (let v := j (some 1) ""
        "con-leche: invalid: type mismatch in theorem good [at theorem good, fold position 31] \
          (--verified) t=0.0s\n"
     v.outcome == .rejected && v.reason == "type mismatch in theorem good" &&
       v.failingDecl? == some `good)
  report "exit 1 with an uncaught exception is an error, never a rejection"
    (let v := j (some 1) ""
        "uncaught exception: no such file or directory (error code: 2)\n  file: /x.ndjson\n"
     v.outcome == .error && v.reason.startsWith "uncaught exception")
  report "exit 2 declines, with the reason"
    (let v := j (some 2) ""
        "con-leche: not implemented yet: use of the sorryAx axiom in value of s [at theorem s, \
          fold position 302] (--verified) t=0.0s\n"
     v.outcome == .declined && Verify.declinedForSorry v.reason && v.failingDecl? == some `s)
  report "exit 2 with the summary of skipped declarations declines for sorry, naming the first"
    (let line := "con-leche: declined (295 declarations checked, 2 skipped for tolerated \
          axioms) (--verified): 2 via sorryAx; first skipped: bad2, bad1\n"
     let v := j (some 2) "" line
     v.outcome == .declined && Verify.declinedForSorry v.reason && v.failingDecl? == some `bad2 &&
       v.reason == "2 via sorryAx; first skipped: bad2, bad1 (295 declarations checked, 2 skipped \
         for tolerated axioms)" &&
       (j (some 0) "con-leche: accepted 24 declarations\n" line).outcome == .error)
    (j (some 2) "" "con-leche: declined (1 declarations checked, 1 skipped for tolerated axioms) \
      (--verified): 1 via sorryAx; first skipped: s\n").reason
  report "exit 3 is no answer (fuel, usage, parse), never a rejection or an acceptance"
    (let f := j (some 3) ""
        "con-leche: internal error: fuel exhausted: whnfCore [at theorem deep._proof_1_1, fold \
          position 72] (--verified) t=3.6s\n"
     let u := j (some 3) "" "con-leche: --jobs takes a worker count of at least 1\nusage: x\n"
     let p := j (some 3) "" "con-leche: bad.ndjson:1: unknown key (byte 1)\n"
     f.outcome == .noAnswer && f.reason == "fuel exhausted: whnfCore" &&
       u.outcome == .noAnswer && p.outcome == .noAnswer &&
       f.label == "check: no answer: fuel exhausted: whnfCore")
  report "another exit code, a timeout: no acceptance"
    ((j (some 134) "" "failed to create thread\n").outcome == .error &&
     (j none "" "").outcome == .timeout)
  report "a name in the reason is shown with its macro scopes erased, the reason kept"
    (let v := j (some 2) ""
        "con-leche: not implemented yet: non-standard axiom (hid._@.external:file:///tmp/a \
          b/X.lean.1315676114._hygCtx._hyg.3) (--verified) t=0.0s\n"
     v.outcome == .declined && v.reason == "not implemented yet: non-standard axiom (hid)" &&
       Verify.eraseMacroScopesIn "a._@.M._hyg.2.5, b._@.N._hyg.7." == "a, b." &&
       Verify.eraseMacroScopesIn "no scopes ._@. here" == "no scopes ._@. here")
    (j (some 2) "" "con-leche: declined: axiom (x._@.M._hyg.1)\n").reason
  report "an informational line is not taken as the reason"
    (Verify.parseReason 1 ""
        "con-leche: parse done: 40 fold records t=0.0s\ncon-leche: invalid: bad [at def x, fold \
          position 3] (--verified)\n" == "bad")
  -- 2. the export as read back
  let c := Verify.census oneThm
  report "census of a whole export" (c.complete && c.records == 1 && c.declared.contains `t)
    s!"records={c.records}"
  report "an empty file is refused" ((Verify.coverageProblem? (Verify.census "") #[`t]).isSome)
  report "a file with only the metadata line is refused"
    ((Verify.coverageProblem? (Verify.census metaLine) #[`t]).isSome)
  report "a file cut at a line boundary is refused (the record is missing)"
    (let cut := String.intercalate "\n" ((oneThm.splitOn "\n").take 3) ++ "\n"
     (Verify.coverageProblem? (Verify.census cut) #[`t]).isSome)
  report "a file cut inside a line is refused"
    (let cut := (oneThm.take (oneThm.length - 5)).toString
     (Verify.coverageProblem? (Verify.census cut) #[`t]).isSome)
  report "con-leche's count: the quotient package once, Quot.sound and sorryAx not at all"
    (let q (i : Nat) (k : String) :=
        s!"\{\"quot\":\{\"kind\":\"{k}\",\"levelParams\":[],\"name\":{i},\"type\":0}}\n"
     let names := String.join ((List.range 4).map fun i =>
        s!"\{\"in\":{i + 2},\"str\":\{\"pre\":0,\"str\":\"q{i}\"}}\n")
     let withQuot := oneThm ++ names ++ q 2 "type" ++ q 3 "ctor" ++ q 4 "lift" ++ q 5 "ind"
     -- `sorryAx`'s axiom record: a name record and the axiom
     let sorryAx := "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"sorryAx\"}}\n" ++
       "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":6,\"type\":0}}\n"
     let cq := Verify.census withQuot
     cq.complete && cq.records == 5 && cq.quotRecords == 4 && cq.declarations == 2 &&
       c.declarations == 1 && (Verify.census (oneThm ++ names ++ q 2 "type")).declarations == 2 &&
       -- without the record of `Quot` itself the others are dropped uncounted
       (Verify.census (oneThm ++ names ++ q 3 "ctor")).declarations == 1 &&
       (Verify.census (withQuot ++ sorryAx)).declarations == 2)
    s!"records={(Verify.census oneThm).records}"
  report "a whole export covering the judged name passes"
    ((Verify.coverageProblem? c #[`t]).isNone && (Verify.coverageProblem? c #[`u]).isSome)
  -- the export is read in pieces: where a piece ends changes nothing
  let same (a b : Verify.Census) : Bool :=
    a.records == b.records && a.complete == b.complete && a.problem? == b.problem? &&
      a.declarations == b.declarations && a.declared.toArray.qsort Name.lt ==
        b.declared.toArray.qsort Name.lt
  let inPieces (n : Nat) (nd : String) : Verify.Census := Id.run do
    let b := nd.toUTF8
    let mut r : Verify.CensusReader := {}
    for i in [0:(b.size + n - 1) / n] do
      r := r.feed (b.extract (i * n) ((i + 1) * n))
    return r.finish
  let cutLine := (oneThm.take (oneThm.length - 5)).toString
  report "census: pieces of every size give the census of the whole text"
    ([oneThm, metaLine, "", "\n", "{\"in\":x}\n" ++ oneThm, cutLine, oneThm ++ "\n"].all fun nd =>
      [1, 2, 3, 7, 64, 100000].all fun n => same (inPieces n nd) (Verify.census nd))
  report "a declaration record after a line that cannot be read does not count"
    (let c := Verify.census ("{\"in\":x}\n" ++ oneThm)
     c.records == 0 && (Verify.coverageProblem? c #[]).isSome)
  report "the checker gets more time for a large export"
    (Verify.checkerTime 30000 0 == 30000 && Verify.checkerTime 30000 (600 * 1024 * 1024) == 183600)
  -- 3. the worker count and the pin
  report "jobs: half the threads, at most 8, at least 2"
    (Verify.jobsFor 0 == 2 && Verify.jobsFor 3 == 2 && Verify.jobsFor 8 == 4 &&
      Verify.jobsFor 24 == 8 && Verify.jobsFor 64 == 8)
  let pin : CheckerPin :=
    { name := "con-leche", bytes := 3, sha256 := Ideil.Rt.sha256Bytes "abc".toUTF8 }
  report "pin: the same bytes pass, other bytes or another size do not"
    ((Verify.pinMismatch? "con-leche" "/x" "abc".toUTF8 #[pin]).isNone &&
     (Verify.pinMismatch? "con-leche" "/x" "abd".toUTF8 #[pin]).isSome &&
     (Verify.pinMismatch? "con-leche" "/x" "abcd".toUTF8 #[pin]).isSome &&
     (Verify.pinMismatch? "con-leche" "/x" "abc".toUTF8 #[]).isSome)
  -- the private folders of runs: which names are theirs, and which ones a removal takes
  report "check folders: the process of a folder's name"
    (Verify.checkDirPid? "ideil-check-41-1234-0" == some 41 &&
      [ "ideil-41-0", "ideil-check-41", "ideil-check-41-1234", "ideil-check-x-1234-0",
        "ideil-check-41-1234-0-1", "ideil-check-41-x-0", "xideil-check-41-1234-0", "" ].all
        (Verify.checkDirPid? · |>.isNone))
  let base ← Ideil.Rt.IO.createTempDir (mode := 0o700)
  for name in ["ideil-check-41-1-0", "ideil-check-42-1-0", "ideil-41-0", "kept"] do
    IO.FS.createDirAll (base / name)
    IO.FS.writeFile (base / name / "check.ndjson") "x"
  IO.FS.writeFile (base / "ideil-check-41-2-0") "a file"
  discard <| IO.Process.run
    { cmd := "/bin/ln", args := #["-s", "kept", (base / "ideil-check-41-3-0").toString] }
  Verify.removeCheckDirs base fun pid => return pid == 41
  let left := (← Ideil.Rt.IO.listDir base).qsort (· < ·)
  report "check folders: a removal takes the folders of the processes that are gone, nothing else"
    (left == #["ideil-41-0", "ideil-check-41-2-0", "ideil-check-41-3-0", "ideil-check-42-1-0",
        "kept"] && (← System.FilePath.pathExists (base / "kept" / "check.ndjson"))) s!"{left}"
  Ideil.Rt.IO.removeAll base
  -- 4. the program that runs is a private copy of the bytes compared with the pin
  let dir ← Ideil.Rt.IO.createTempDir (mode := 0o700)
  let staged ← Verify.stageChecker "con-leche" dir
  let pinOf := checkerPins.find? (·.name == "con-leche")
  match staged, pinOf with
  | .ok copy, some p =>
    let h ← Ideil.Rt.sha256File copy.toString
    let r ← Ideil.Rt.IO.runUngated { cmd := copy.toString, args := #["--help"] }
    report "the checker that runs is a copy, in the run's private folder, of the pinned bytes"
      (copy == dir / "con-leche" && copy != (← Verify.checkerPath "con-leche") && h == p.sha256 &&
        r.any (·.exitCode == 0)) s!"{copy}"
  | .error why, _ => report "the checker that runs is a copy of the pinned bytes" false why
  | _, none => report "the checker that runs is a copy of the pinned bytes" false "no pin"
  report "a program that is not the pinned one is not staged"
    (match ← Verify.stageChecker "con-leche" dir #[{ pin with name := "con-leche" }] with
      | .error why => (why.splitOn "is not the con-leche this IDEiL was built with").length > 1
      | .ok _ => false)
  try Ideil.Rt.IO.removeAll dir catch _ => pure ()
  -- 5. the real checker on hand-built declarations
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← importModules #[{ module := `Init }] {} (trustLevel := 1024)
  let bad := mkThm `bad (.const ``False []) (.const ``Nat.zero [])
  let v ← Verify.check .conLeche (← addUnchecked env bad)
  report "con-leche rejects a theorem whose proof does not prove it" (v.outcome == .rejected)
    v.line
  let good := mkThm `good (.const ``True []) (.const ``True.intro [])
  let two := mkDefn `two (.const ``Nat [])
      (mkApp (.const ``Nat.succ []) (mkApp (.const ``Nat.succ []) (.const ``Nat.zero [])))
  let v ← Verify.check .conLeche (← addUnchecked (← addUnchecked env good) two)
  report "con-leche accepts well-typed declarations with every record counted"
    (v.outcome == .accepted && v.judged == 2 && v.accepted ≥ v.records && v.records > 0) v.line
  -- a declaration whose closure holds the quotient package (`Quot.mk`): con-leche counts its
  -- `quot` records as one declaration, and the count must still reach what was written
  let nat := Expr.const ``Nat []
  let le := Expr.const ``Nat.le []
  let q := mkDefn `q (mkApp2 (.const ``Quot [Level.one]) nat le)
      (mkApp3 (.const ``Quot.mk [Level.one]) nat le (.const ``Nat.zero []))
  let v ← Verify.check .conLeche (← addUnchecked env q)
  report "con-leche accepts a declaration that uses the quotient package, its count reached"
    (v.outcome == .accepted && v.judged == 1 && v.accepted ≥ v.records && v.records > 0) v.line
  -- the export goes to the file in pieces, and is the text that `exportNdjson` gives
  let env2 ← addUnchecked (← addUnchecked env good) two
  let whole ← Verify.exportNdjson env2 #[`good, `two]
  let dir ← Ideil.Rt.IO.createTempDir (mode := 0o700)
  let file := dir / "x.ndjson"
  let write (names : Array Name) (max : Nat) (over : IO Bool := return false) :
      IO (Option Nat) :=
    Ideil.Rt.IO.withFd (Ideil.Rt.IO.Fd.openPrivate file)
      (Verify.exportTo · env2 names max over)
  let n ← write #[`good, `two] Verify.exportMax
  let back ← Ideil.Rt.IO.readFile file
  let read ← Verify.censusOf file
  report "the export written in pieces is the export"
    (n == some whole.utf8ByteSize && back == whole &&
      read.any fun (c, k) => k == whole.utf8ByteSize && same c (Verify.census whole)) s!"{n}"
  -- (a closure of several pieces)
  let big ← Verify.exportNdjson env2 #[``Array.foldlM_toList, ``String.splitOn, ``ByteArray.hash]
  let n ← write #[``Array.foldlM_toList, ``String.splitOn, ``ByteArray.hash] Verify.exportMax
  report "an export of several pieces is the export, with its census"
    (n == some big.utf8ByteSize && big.utf8ByteSize > 2 * Verify.chunkBytes &&
      (← Ideil.Rt.IO.readFile file) == big &&
      (← Verify.censusOf file).any fun (c, _) => same c (Verify.census big)) s!"{n}"
  let over ← Verify.censusOf file 10
  let small ← write #[`good, `two] (whole.utf8ByteSize - 1)
  let exact ← write #[`good, `two] whole.utf8ByteSize
  report "an export over the limit is given up, and so is the read of one"
    (small.isNone && over.isNone && exact.isSome) s!"{small} {over.isSome} {exact}"
  let gone ← try discard <| write #[``String.splitOn, ``Array.foldlM_toList] Verify.exportMax
                  (return true); pure false catch _ => pure true
  report "an export that nobody waits for stops" gone
  let (said, _) ← IO.FS.withIsolatedStreams (isolateStderr := false) do
    IO.println "before"
    discard <| write #[`good, `two] Verify.exportMax
    discard <| write #[`good, `two] 10
    IO.println "after"
  report "an export, also one that is given up, leaves the thread its standard output"
    (said == "before\nafter\n") said
  Ideil.Rt.IO.removeAll dir
  let stages ← IO.mkRef #[]
  let watch : Verify.Watch := { say := fun s => stages.modify (·.push s) }
  let v ← Verify.check .conLeche env2 (watch := watch) (max := 200)
  report "a file over the limit: no checker runs, no verdict, a plain sentence"
    (v.outcome == .tooLarge && v.code.isNone && v.accepted == 0 && v.exitCode == 3 &&
      v.label == s!"check: too large: {Verify.tooLargeReason 200}" &&
      (← stages.get) == #[.exporting]) v.label
  stages.set #[]
  let v ← Verify.check .conLeche env2 (watch := watch)
  report "the stages of a re-check: the export, then the checker with its size"
    (v.outcome == .accepted && (← stages.get) == #[.exporting, .checking v.exportBytes] &&
      v.exportBytes == whole.utf8ByteSize) s!"{repr (← stages.get)}"
  let v ← Verify.check .conLeche env2 (watch := { over := return true })
  report "a re-check that nobody waits for gives no acceptance" (v.outcome != .accepted) v.line
  let t0 ← IO.monoMsNow
  let r ← Verify.runWithTimeout "/bin/sleep" #["30"] 20000 (return (← IO.monoMsNow) > t0 + 200)
  report "a checker that nobody waits for is ended" (r.isNone && (← IO.monoMsNow) < t0 + 15000)
  let v ← Verify.check .conLeche env
  report "a file that declares nothing is not re-checked" (v.outcome == .unavailable) v.line
  report "the C++ kernel also rejects the bad theorem"
    (match env.toKernelEnv.addDecl {} bad with | .error _ => true | .ok _ => false)
  IO.println s!"kernel unit: {← pass.get} passed, {← fail.get} failed"
  return if (← fail.get) == 0 then 0 else 1
