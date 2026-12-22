/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.Embedded
import Ideil.UI.EngineBridge
import LeanTests.Support.Check
import LeanTests.Support.TempDir
import LeanTests.Support.Events
import LeanTests.Support.Kept

/-!
# The inputs an engine lists for its check

Checks of the pure parts of `Ideil.Engine.Embedded.inputs` and of the stamps of native libraries:

1. a file is the toolchain's by whole path components of its folder (`inToolchainLib`): a folder
   whose name only begins with the name of the toolchain's library is not it (item 10 checks it
   on real files);
2. the files that an import of a module reads (`importParts`): the `.olean` first, the server and
   private parts of a `module` file, the compiled code; for a file that is not a `module` file the
   `.olean` and the compiled code alone;
3. the interval of the periodic question about the inputs (`EngineBridge.inputsIntervalMs`): the
   poll interval while a round is short, else the share's multiple of its measured duration, so a
   round takes at most that part of one core, up to the ceiling of 30 s; the time of a part is the
   shortest of its last four rounds (`EngineBridge.leastCost`);
4. the two parts of the inputs (`Engine.InputsScope`): a file is of the part `packages` by the
   `.lake/packages` folder of the workspace that holds the document (`inPackagesOf`); a question
   about one part looks at that part alone, and a change found in either part stays a change for a
   question about the other (`InputsBase.check`);
5. the bridge's schedule (`askInputs`) with answers of injected durations: the first question of an
   epoch asks every input and its time stretches no interval; the part `own` is asked every 2 s and
   the part `packages` on its own interval; a slow round of the part `packages` stretches that
   part's interval only; a round of every input asked for (a focus, a save) is one round, at once,
   and measures nothing; changed settings ask for one; the projects' settings are compared every
   2 s; the terminal's focus event, the GUI's window focus and a save move the counter the bridge
   reads (`State.inputsWanted`);
6. a native library that this process loaded keeps the stamp it had before the load
   (`noteLoaded`): a later record of the same file does not replace it, so a library rebuilt after
   the load stays a change;
7. the interval of a part under load: one slow round among fast ones does not stretch it, a part
   whose last four rounds were slow is stretched, and never past the ceiling of 30 s;
8. the rounds measured for one followed document do not stretch the interval of the next: after
   four slow rounds of a document, the document that becomes the followed one is asked every 2 s,
   and the first document, followed again after it, starts from 2 s as well;
9. a round that the engine answers after the round stopped waiting (`Config.inputsAnswerMs`)
   counts with its whole time once its answer comes: four such rounds stretch the interval to the
   ceiling, and no round is asked while the question is out;
10. a file is the toolchain's only when its real path is in the real path of the toolchain's
    library too (`ToolchainLib`, `inToolchainLib`): a file of the library and the library itself
    are, also through a link to the whole toolchain; a sibling folder whose name only begins
    like the library's, a project's build product, a path spelled under the library with `..`
    components that leads outside it, a file reached through a link in the library to a folder
    outside it, a file that is not there and every file of a library whose real path cannot be
    resolved are not;
11. an import whose files do not settle (`takeInputs`): an engine that names the same one after each
    restart gets `maxRebuilt` restarts, each later than the one before, and then the reason. An
    answer that confirms the inputs, a build that IDEiL ran and another import start the count
    again.
12. a build that ends between the import and Lake's answer: the engine is asked about its inputs
    after the answer, so the tab is never ready over the files from before;
13. the kept engines of the tabs that a shown result of the Comparator audit rests on
    (`askInputs`, `watched`): they are asked in each periodic round, also while the tab in front has
    no engine, and the other kept engines are not.
-/

namespace LeanTests.EngineInputs

open Ideil.Engine.Embedded
open LeanTests.Support (Check waitUntil withTempDir)

/-- Item 4 of the module docstring: the part of a file, and the answers about one part. -/
def checkParts (check : Check) : IO Unit := do
  let doc : System.FilePath := "/w/P/B.lean"
  check "engine inputs: a file under the packages folder of the workspace that holds the document \
      is of the part packages; the workspace's own and a path dependency's build products are not"
    (inPackagesOf doc "/w/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/A.olean" &&
     !inPackagesOf doc "/w/.lake/build/lib/lean/P/A.olean" &&
     !inPackagesOf doc "/dep/.lake/build/lib/lean/D.olean" &&
     !inPackagesOf doc "/other/.lake/packages/x/X.olean" &&
     -- a document inside a package clone: its own package's products are its own
     !inPackagesOf "/w/.lake/packages/m/M/A.lean" "/w/.lake/packages/m/.lake/build/M/B.olean" &&
     inPackagesOf "/w/.lake/packages/m/M/A.lean" "/w/.lake/packages/m/.lake/packages/b/B.olean" &&
     -- a path that is not absolute is read as the more often asked part
     !inPackagesOf "w/P/B.lean" "w/.lake/packages/x/X.olean" &&
     !inPackagesOf doc ".lake/packages/x/X.olean" &&
     -- whole components only
     !inPackagesOf doc "/w/.lake/packagesx/x/X.olean" &&
     !inPackagesOf doc "/w/x.lake/packages/x/X.olean") ""
  -- a document of a package opened through `A/.lake/packages/dep`, a link to `A/deplocal`
  withTempDir fun tmp0 => do
    let tmp ← IO.FS.realPath tmp0
    IO.FS.createDirAll (tmp / "A" / "deplocal" / "Dep")
    IO.FS.createDirAll (tmp / "A" / ".lake" / "packages")
    IO.FS.writeFile (tmp / "A" / "deplocal" / "Dep" / "Basic.lean") ""
    IO.FS.createDirAll (tmp / "A" / "Src")
    IO.FS.writeFile (tmp / "A" / "Src" / "Main.lean") ""
    let ln ← IO.Process.output
      { cmd := "/bin/ln", args := #["-s", (tmp / "A" / "deplocal").toString,
                                    (tmp / "A" / ".lake" / "packages" / "dep").toString] }
    let viaLink := tmp / "A" / ".lake" / "packages" / "dep"
    let inPkgs ← packagesTest (viaLink / "Dep" / "Basic.lean")
    let lemmas := "/.lake/build/lib/lean/Dep/Lemmas.olean"
    check "engine inputs: a document opened inside the packages folder through a link: its own \
        package's build products are of the part own in either spelling; a sibling package \
        under the same packages folder too; a package of its own packages folder is not"
      (ln.exitCode == 0 &&
       !inPkgs (viaLink.toString ++ lemmas) &&
       !inPkgs ((tmp / "A" / "deplocal").toString ++ lemmas) &&
       !inPkgs (tmp / "A" / ".lake" / "packages" / "other" / "O.olean") &&
       inPkgs (viaLink / ".lake" / "packages" / "b" / "B.olean"))
      s!"{ln.stderr}"
    -- a document of the workspace opened through a link of its folder still finds its packages
    let ln2 ← IO.Process.output
      { cmd := "/bin/ln", args := #["-s", (tmp / "A").toString, (tmp / "Alink").toString] }
    let viaFolder ← packagesTest (tmp / "Alink" / "Src" / "Main.lean")
    check "engine inputs: a document opened through a link of its workspace's folder: the build \
        products under that workspace's packages folder are of the part packages"
      (ln2.exitCode == 0 && viaFolder (tmp / "A" / ".lake" / "packages" / "m" / "M.olean") &&
       !viaFolder (tmp / "A" / ".lake" / "build" / "lib" / "lean" / "Src" / "X.olean"))
      s!"{ln2.stderr}"
  withTempDir fun tmp => do
    let own := tmp / "own.olean"
    let pkg := tmp / "pkg.olean"
    IO.FS.writeFile own "own"
    IO.FS.writeFile pkg "pkg"
    let file (m : String) (p : System.FilePath) (inPackages : Bool) : IO InputFile := do
      let some (mtimeNs, size) ← fileStamp p | throw (IO.userError s!"no stamp of {p}")
      return { module := m, path := p, mtimeNs, size, inPackages }
    let base : InputsBase :=
      { importAt := 0, files := #[← file "Own" own false, ← file "Pkg" pkg true] }
    let (_, before) ← base.check .all
    IO.sleep 20
    IO.FS.writeFile pkg "pkg rebuilt"
    let (b1, ownAnswer) ← base.check .own
    let (b2, pkgAnswer) ← b1.check .packages
    let (_, ownAfter) ← b2.check .own
    let (_, allAnswer) ← base.check .all
    check "engine inputs: a question about the part own does not look at the packages; one about \
        the packages finds their change; a later question about the part own then answers the \
        change too"
      (before.isNone && ownAnswer.isNone && pkgAnswer == some "Pkg" && ownAfter == some "Pkg" &&
       allAnswer == some "Pkg") s!"{before} {ownAnswer} {pkgAnswer} {ownAfter} {allAnswer}"
    let tainted : InputsBase := { base with tainted? := some "T" }
    check "engine inputs: a list made while a file was written answers its change for each part"
      ((← tainted.check .own).2 == some "T" && (← tainted.check .packages).2 == some "T") ""

/-- An engine that states nothing but answers every question about its inputs with `unchanged`,
after `delay scope` ms, and records the parts it was asked about in `asked`. -/
def scopeEngine (asked : IO.Ref (Array Ideil.Engine.InputsScope))
    (delay : IO.Ref (Ideil.Engine.InputsScope → Nat)) : Ideil.Engine.Engine :=
  { openDoc := fun _ _ => pure (), update := fun _ _ => pure (), diagnostics := pure #[],
    status := pure { busy := false, label := "embedded", progressLine := none,
                     lastError := none, finished := some 0 },
    goalsAt := fun _ => pure none, waitIdle := fun _ => pure true, restart := pure (),
    shutdown := pure (),
    inputs := fun scope => do
      asked.modify (·.push scope)
      IO.sleep ((← delay.get) scope).toUInt32
      pure (.unchanged 1) }

open Ideil.UI.EngineBridge in
/-- Item 5 of the module docstring: the bridge's schedule of the two parts. -/
def checkSchedule (check : Check) : IO Unit := do
  let br ← new {} "/w/a.lean"
  let doc := (← br.loc.get).path.toString
  let asked ← IO.mkRef (#[] : Array Ideil.Engine.InputsScope)
  let delay ← IO.mkRef (fun (_ : Ideil.Engine.InputsScope) => (0 : Nat))
  let eng := scopeEngine asked delay
  let settle : IO Unit := do
    for _ in [0:1000] do
      if !(← br.sh.inputsBusy.get) then break
      IO.sleep 2
  let ask (loc : Local) (now : Nat) : IO Local := do
    let l ← askInputs br loc now (some eng)
    settle
    return l
  -- the first question of an epoch: every input, at once; its 60 ms (a listing) stretch nothing
  delay.set fun s => if s == .all then 60 else 0
  let l0 ← ask (← br.loc.get) 1000
  check "engine inputs: the first question of an epoch asks every input, and its time (the list) \
      stretches neither interval"
    ((← asked.get) == #[.all] && (← br.sh.ownCosts.get).costs.isEmpty &&
     (← br.sh.pkgCosts.get).costs.isEmpty &&
     l0.lastOwnMs == 1000 && l0.lastPkgMs == 1000) s!"{repr (← asked.get)}"
  asked.set #[]
  -- confirmed; the packages' last four periodic rounds took 250 ms each (interval 25 s)
  br.sh.pkgCosts.set { doc, costs := #[250, 250, 250, 250] }
  delay.set fun s => if s == .packages then 50 else 0
  let c0 := { l0 with inputsEpoch? := some (← br.sh.opEpoch.get), lastOwnMs := 10000,
                      lastPkgMs := 10000, lastSettingsMs := 10000 }
  let c1 ← ask c0 11000
  let n1 := (← asked.get).size
  let c2 ← ask c1 12000
  let c3 ← ask c2 34000
  let c4 ← ask c3 35000
  check "engine inputs: the part own is asked every 2 s while the packages' interval is 25 s; \
      the packages are asked when it is over, not before"
    (n1 == 0 && (← asked.get) == #[.own, .own, .packages] && c2.lastOwnMs == 12000 &&
     c3.lastPkgMs == 10000 && c4.lastPkgMs == 35000 && c4.lastOwnMs == 34000)
    s!"{n1} {repr (← asked.get)} {c4.lastOwnMs} {c4.lastPkgMs}"
  let ownMs := leastCost 4 ((← br.sh.ownCosts.get).of doc)
  let pkgMs := leastCost 4 ((← br.sh.pkgCosts.get).of doc)
  check "engine inputs: a slow round of the packages (50 ms, after rounds of 250 ms) sets the \
      packages' interval only; the part own keeps its 2 s"
    (pkgMs ≥ 50 && ownMs < 20 &&
     inputsIntervalMs 2000 100 30000 ownMs == 2000 &&
     inputsIntervalMs 2000 100 30000 pkgMs ≥ 5000)
    s!"own {ownMs} packages {pkgMs}"
  asked.set #[]
  -- both parts due at once: the part own first, the packages in the next round
  let d1 ← ask c4 300000
  let _ ← ask d1 300001
  check "engine inputs: with both parts due, the part own goes first and the packages follow"
    ((← asked.get) == #[.own, .packages]) s!"{repr (← asked.get)}"
  asked.set #[]
  -- a round of every input asked for: at once, one round, not measured
  br.sh.ownCosts.set { doc, costs := #[7, 7, 7, 7] }
  br.sh.pkgCosts.set { doc, costs := #[70, 70, 70, 70] }
  let e0 := { c4 with lastOwnMs := 400000, lastPkgMs := 400000, lastSettingsMs := 400000,
                      inputsAllNow := true }
  let e1 ← ask e0 400500
  let e2 ← ask e1 400600
  check "engine inputs: a round of every input asked for comes at once, one round for one \
      request, and changes neither measured time"
    ((← asked.get) == #[.all] && !e1.inputsAllNow && e2.lastOwnMs == 400500 &&
     (← br.sh.ownCosts.get).costs == #[7, 7, 7, 7] &&
     (← br.sh.pkgCosts.get).costs == #[70, 70, 70, 70])
    s!"{repr (← asked.get)}"
  asked.set #[]
  -- asked for while no engine in front states a finished check: dropped (that engine is asked
  -- about every input once it states one)
  let f1 ← askInputs br { e0 with inputsAllNow := true } 400500 none
  settle
  check "engine inputs: a round of every input asked for while no engine in front states a \
      finished check is dropped"
    ((← asked.get).isEmpty && !f1.inputsAllNow) s!"{repr (← asked.get)}"
  -- changed settings ask for a round of every input
  br.sh.settingsChanged.set #[("/w/elsewhere.lean", 1)]
  let st : Ideil.UI.State := {}
  let (g1, _) ← takeInputs br st { e0 with inputsAllNow := false } 400500
  check "engine inputs: changed settings of a project ask for a round of every input"
    g1.inputsAllNow ""
  -- the counter the bridge reads
  let st1 := (Ideil.UI.update st (.focus true)).1
  let st2 := (Ideil.UI.update st1 (.focus false)).1
  check "engine inputs: the terminal's focus event asks for every input once; losing the focus \
      does not"
    (st1.inputsWanted == st.inputsWanted + 1 && st2.inputsWanted == st1.inputsWanted) ""
  check "engine inputs: the GUI window coming back to the front asks for every input; staying in \
      front, the first frame and going to the back do not"
    ((st.noteWindowFocus (some false) true).inputsWanted == st.inputsWanted + 1 &&
     (st.noteWindowFocus (some true) true).inputsWanted == st.inputsWanted &&
     (st.noteWindowFocus none true).inputsWanted == st.inputsWanted &&
     (st.noteWindowFocus (some true) false).inputsWanted == st.inputsWanted) ""
  let (st3, cs) := LeanTests.Support.cmd st .save
  let saves := cs.any fun | .save | .saveAs .. | .saveAll => true | _ => false
  check "engine inputs: a save asks for every input"
    (saves && st3.inputsWanted == st.inputsWanted + 1) s!"{saves} {st3.inputsWanted}"

open Ideil.UI.EngineBridge in
/-- Item 11 of the module docstring: the answers of an engine, each after the restart that the one
before it asked for. -/
def checkRebuiltAgain (check : Check) : IO Unit := do
  let br ← new {} "/w/a.lean"
  let epoch ← br.sh.opEpoch.get
  let answer (loc : Local) (i : Ideil.Engine.InputsState) (afterBuild : Bool := false) :
      IO Local := do
    br.sh.inputsAnswers.set
      #[{ key := "", front := true, epoch, afterBuild, guard? := none, answer := some i }]
    return (← takeInputs br {} { loc with restartAt := none } 1000).1
  let mut l ← br.loc.get
  let mut due := #[]
  for _ in [0:maxRebuilt + 2] do
    l ← answer l (.changed "A")
    due := due.push l.restartAt
  check "engine inputs: an import that is named again after each restart: some restarts, each \
      later than the one before, then none and the reason"
    (due == #[some 1000, some 2000, some 3000, none, none] &&
     l.inputsGap? == some (stillRebuiltWhy "A") && l.inputsEpoch? == some epoch) s!"{due}"
  let other ← answer l (.changed "B")
  let built ← answer l (.changed "A") (afterBuild := true)
  let settled ← answer l (.unchanged 1)
  let after ← answer settled (.changed "A")
  check "engine inputs: another import, a build of IDEiL and a confirmed check start the count \
      again"
    (other.restartAt == some 1000 && built.restartAt == some 1000 && settled.inputsGap?.isNone &&
     after.restartAt == some 1000) s!"{other.restartAt} {built.restartAt} {after.restartAt}"

open Ideil.UI Ideil.UI.EngineBridge in
/-- Item 12 of the module docstring: the engine states its check, its inputs are unchanged, and
Lake's answer is still out. With `built`, a build then writes an import again, and Lake's answer is
that all is up to date. -/
def checkBuildBeforeAnswer (check : Check) (built : Bool) : IO Unit := do
  let path : System.FilePath := "/w/a.lean"
  let asked ← IO.mkRef 0
  let changed ← IO.mkRef false
  let status : Ideil.Engine.EngineStatus :=
    { busy := false, label := "embedded", progressLine := none, lastError := none,
      finished := some 0 }
  let eng : Ideil.Engine.Engine :=
    { scopeEngine (← IO.mkRef #[]) (← IO.mkRef fun _ => 0) with
      status := pure status
      inputs := fun _ => do
        asked.modify (· + 1)
        return if ← changed.get then .changed "A" else .unchanged 1 }
  let br ← new { checker := .off } path
  let answer ← IO.Promise.new (α := Except IO.Error Ideil.Project.SetupResult)
  let account ← IO.Promise.new (α := Except IO.Error Ideil.Project.Account)
  br.sh.engine.set (some eng)
  br.sh.engineDoc.set (some path)
  br.sh.project.set (some
    { setup? := some {}, checkFile? := some path, check? := some answer.result!,
      account? := some account.result! })
  let doc : Ideil.Core.Document := { path, existed := true }
  let s : Ideil.UI.State :=
    { docs := #[{ buf := Ideil.Core.Buffer.ofString "def a := 1\n", doc }] }
  br.loc.modify fun l =>
    { l with sentGen := some s.cur.editGen, lakeFor? := some (status.run, status.imported?) }
  let ready ← IO.mkRef false
  let step : IO Unit := do
    for u in ← (hooks br).poll s do
      if u.engineRun == some .ready then ready.set true
    IO.sleep 5
  waitUntil (do step; return (← asked.get) > 0 && !(← br.sh.inputsBusy.get)) 20000
  for _ in [0:5] do step
  let before ← ready.get
  let n ← asked.get
  changed.set built
  answer.resolve (.ok {})
  account.resolve (.ok (.all 1))
  waitUntil (do step; return (← asked.get) > n && !(← br.sh.inputsBusy.get)) 1000
  for _ in [0:20] do step
  check s!"engine inputs: Lake's answer {if built then "after a build" else "without a build"}: \
      the inputs are asked about once more before the tab is ready"
    (n == 1 && !before && (← asked.get) > n && (← ready.get) == !built)
    s!"{n} {before} {← asked.get} {← ready.get}"

open Ideil.UI.EngineBridge in
/-- Item 7 of the module docstring: the interval of the part `own` under rounds of injected
durations. The part `packages` is never due here, so every round asked is one of the part `own`. -/
def checkOwnStretch (check : Check) : IO Unit := do
  let br ← new {} "/w/a.lean"
  let asked ← IO.mkRef (#[] : Array Ideil.Engine.InputsScope)
  let delay ← IO.mkRef (fun (_ : Ideil.Engine.InputsScope) => (0 : Nat))
  let eng := scopeEngine asked delay
  let settle : IO Unit := do
    for _ in [0:1000] do
      if !(← br.sh.inputsBusy.get) then break
      IO.sleep 2
  -- one call at `now`: whether the part `own` was asked, and the new state
  let ask (loc : Local) (now : Nat) : IO (Bool × Local) := do
    asked.set #[]
    let l ← askInputs br loc now (some eng)
    settle
    return ((← asked.get) == #[.own], l)
  let (_, l0) ← ask (← br.loc.get) 1000
  let mut l := { l0 with inputsEpoch? := some (← br.sh.opEpoch.get), lastOwnMs := 10000,
                         lastPkgMs := 1000000000, lastSettingsMs := 10000 }
  -- four fast rounds, every 2 s
  let mut fast := true
  for i in [1:5] do
    let (a, l') ← ask l (10000 + 2000 * i)
    fast := fast && a
    l := l'
  -- one slow round (50 ms, as when the machine is busy for a moment), then a fast one 2 s later
  delay.set fun s => if s == .own then 50 else 0
  let (slowAsked, l1) ← ask l 20000
  delay.set fun _ => 0
  let (nextAsked, l2) ← ask l1 22000
  check "engine inputs: one slow round of the part own among fast ones does not stretch its \
      interval: the next round comes 2 s later"
    (fast && slowAsked && nextAsked) s!"{fast} {slowAsked} {nextAsked}"
  -- a part that stays slow: 310 ms a round (100 times that is 31 s, over the ceiling)
  delay.set fun s => if s == .own then 310 else 0
  let mut l3 := l2
  let mut slowRounds := true
  for i in [1:5] do
    let (a, l') ← ask l3 (22000 + 2000 * i)
    slowRounds := slowRounds && a
    l3 := l'
  -- the window now holds four slow rounds: the interval is the ceiling, 30 s after 30000
  let (early, l4) ← ask l3 32000
  let (beforeCeiling, l5) ← ask l4 59999
  let (atCeiling, l6) ← ask l5 60000
  let (again, _) ← ask l6 90000
  check "engine inputs: a part own that stays slow is asked every 2 s until four rounds were slow, \
      then its interval stretches, and to the ceiling of 30 s, never further"
    (slowRounds && !early && !beforeCeiling && atCeiling && again)
    s!"{slowRounds} {early} {beforeCeiling} {atCeiling} {again}"

open Ideil.UI.EngineBridge in
/-- Item 8 of the module docstring: the measured rounds of one followed document against the
interval of the next one. -/
def checkCostsFollowDoc (check : Check) : IO Unit := do
  let br ← new {} "/w/a.lean"
  let asked ← IO.mkRef (#[] : Array Ideil.Engine.InputsScope)
  let delay ← IO.mkRef (fun (_ : Ideil.Engine.InputsScope) => (0 : Nat))
  let eng := scopeEngine asked delay
  let settle : IO Unit := do
    for _ in [0:1000] do
      if !(← br.sh.inputsBusy.get) then break
      IO.sleep 2
  let ask (loc : Local) (now : Nat) : IO (Bool × Local) := do
    asked.set #[]
    let l ← askInputs br loc now (some eng)
    settle
    return ((← asked.get) == #[.own], l)
  let (_, l0) ← ask (← br.loc.get) 1000
  let mut l := { l0 with path := "/w/a.lean", inputsEpoch? := some (← br.sh.opEpoch.get),
                         lastOwnMs := 10000, lastPkgMs := 1000000000, lastSettingsMs := 10000 }
  -- four slow rounds of the document `a` (310 ms: 100 times that is over the ceiling)
  delay.set fun s => if s == .own then 310 else 0
  let mut slow := true
  for i in [1:5] do
    let (a, l') ← ask l (10000 + 2000 * i)
    slow := slow && a
    l := l'
  delay.set fun _ => 0
  let (aEarly, _) ← ask l 20000
  -- a new epoch of the same document (an edit that removed a large import restarts its engine):
  -- the four slow rounds count for nothing, so the part is asked 2 s after the last round
  br.sh.opEpoch.modify (· + 1)
  let epoch ← br.sh.opEpoch.get
  let (newEpoch, _) ← ask { l with inputsEpoch? := some epoch } 20000
  check "engine inputs: a new op epoch of the same followed document starts a fresh window: the \
      part is asked 2 s after its last round, not after the interval its slow rounds gave"
    newEpoch s!"{newEpoch}"
  -- the followed document becomes `b` (its epoch confirmed, so only the periodic rounds are asked)
  let (bAsked, lb) ← ask { l with path := "/w/b.lean", inputsEpoch? := some epoch } 20000
  let (bNext, lb2) ← ask lb 22000
  -- back to `a`: its own rounds are gone with the switch, so it is not stretched either
  let (aBack, _) ← ask { lb2 with path := "/w/a.lean" } 24000
  check "engine inputs: four slow rounds of one followed document stretch its interval only: the \
      document that becomes the followed one is asked 2 s after the last round, and every 2 s"
    (slow && !aEarly && bAsked && bNext && aBack)
    s!"{slow} {aEarly} {bAsked} {bNext} {aBack}"

open Ideil.UI.EngineBridge in
/-- Item 9 of the module docstring: rounds that the engine answers after the round stopped waiting.
-/
def checkOverrunCounts (check : Check) : IO Unit := do
  -- the round waits 40 ms; the engine answers each question of the part `own` after 300 ms
  let br ← new { inputsAnswerMs := 40 } "/w/a.lean"
  let asked ← IO.mkRef (#[] : Array Ideil.Engine.InputsScope)
  let delay ← IO.mkRef (fun (_ : Ideil.Engine.InputsScope) => (0 : Nat))
  let eng := scopeEngine asked delay
  -- the round has ended and the question that ran past it has returned
  let settle : IO Unit := do
    for _ in [0:1000] do
      if !(← br.sh.inputsBusy.get) && (← br.sh.inputsSilent.get).isEmpty then break
      IO.sleep 2
  let ask (loc : Local) (now : Nat) : IO (Bool × Local) := do
    asked.set #[]
    let l ← askInputs br loc now (some eng)
    settle
    return ((← asked.get) == #[.own], l)
  let (_, l0) ← ask (← br.loc.get) 1000
  let mut l := { l0 with inputsEpoch? := some (← br.sh.opEpoch.get), lastOwnMs := 10000,
                         lastPkgMs := 1000000000, lastSettingsMs := 10000 }
  delay.set fun s => if s == .own then 300 else 0
  let mut over := true
  for i in [1:5] do
    let (a, l') ← ask l (10000 + 2000 * i)
    over := over && a
    l := l'
  let costs := (← br.sh.ownCosts.get).costs
  -- 100 times 300 ms is the ceiling: the next question comes 30 s after the last (18000)
  let (early, l1) ← ask l 20000
  let (before, l2) ← ask l1 47999
  let (atCeiling, _) ← ask l2 48000
  check "engine inputs: a round answered after the round stopped waiting counts with its whole \
      time; four of them stretch the interval of the part to the ceiling of 30 s"
    (over && costs.size == 4 && costs.all (· ≥ 300) && !early && !before && atCeiling)
    s!"{over} {costs} {early} {before} {atCeiling}"
  -- while a question of the engine in front is out, no other is asked
  delay.set fun s => if s == .own then 200 else 0
  asked.set #[]
  let _ ← askInputs br { l with lastOwnMs := 0 } 100000 (some eng)
  for _ in [0:1000] do
    if !(← br.sh.inputsBusy.get) then break
    IO.sleep 2
  let _ ← askInputs br { l with lastOwnMs := 0 } 200000 (some eng)
  let n := (← asked.get).size
  settle
  check "engine inputs: no round asks the engine in front while its question that ran past the \
      last round is still out"
    (n == 1) s!"{n}"

open Ideil.UI.EngineBridge in
/-- Item 13 of the module docstring: the kept engines of the tabs that the result of a Comparator
audit rests on. -/
def checkWatched (check : Check) : IO Unit := do
  let br ← new {} "/w/a.diff"
  let engines ← ["Challenge", "Solution", "Other"].toArray.mapIdxM fun i name => do
    let asked ← IO.mkRef (#[] : Array Ideil.Engine.InputsScope)
    let delay ← IO.mkRef (fun (_ : Ideil.Engine.InputsScope) => (0 : Nat))
    let path := s!"/w/{name}.lean"
    LeanTests.Support.keptEngine br path (scopeEngine asked delay) (some path) fun guard =>
      { kind := .supervised, root := none, shown := path, uid := i + 1, guard }
    let some m := (← br.sh.pool.get).members.find? (·.key == path) | return asked
    let said ← Guard.say m.state.guard (← docIdentity path) (← Guard.serialOf m.state.guard)
      { uid := i + 1, verdict := { engine := some (.ready, 0) }, run := 0, version := some 0,
        lines := #[] }
    check s!"engine inputs: the kept engine of {name} has a finished check" said ""
    return asked
  let ask (loc : Local) (now : Nat) (watched : Array Nat) : IO (String × Local) := do
    for e in engines do e.set #[]
    let l ← askInputs br loc now none watched
    for _ in [0:1000] do
      if !(← br.sh.inputsBusy.get) then break
      IO.sleep 2
    return (toString (repr (← engines.mapM (·.get))), l)
  let said (scopes : Array (Array Ideil.Engine.InputsScope)) : String := toString (repr scopes)
  let l := { ← br.loc.get with inputsEpoch? := some (← br.sh.opEpoch.get), lastOwnMs := 10000,
                               lastPkgMs := 10000, lastSettingsMs := 10000 }
  let (early, l) ← ask l 11000 #[1, 2]
  let (own, l) ← ask l 12000 #[1, 2]
  let (packages, l) ← ask l 12100 #[1, 2]
  let (nobody, _) ← ask l 14000 #[]
  check "engine inputs: the engines of the two tabs that a result of the audit rests on are asked \
      in each periodic round while no tab with an engine is followed, and no other kept engine is"
    (early == said #[#[], #[], #[]] && own == said #[#[.own], #[.own], #[]] &&
     packages == said #[#[.packages], #[.packages], #[]] && nobody == said #[#[], #[], #[]])
    s!"{early} {own} {packages} {nobody}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  let parts := importParts "/w/.lake/build/lib/lean/A/B.olean"
  check "engine inputs: an import of a module reads its .olean, its server and private parts and \
      its compiled code, the .olean first"
    (parts.map toString == #["/w/.lake/build/lib/lean/A/B.olean",
      "/w/.lake/build/lib/lean/A/B.olean.server", "/w/.lake/build/lib/lean/A/B.olean.private",
      "/w/.lake/build/lib/lean/A/B.ir.sig", "/w/.lake/build/lib/lean/A/B.ir"])
    s!"{parts}"
  let plain := importParts "/w/.lake/build/lib/lean/A/B.olean" (isModule := false)
  check "engine inputs: an import of a file that is not a module file reads its .olean and its \
      compiled code, not the parts of the other levels"
    (plain.map toString == #["/w/.lake/build/lib/lean/A/B.olean",
      "/w/.lake/build/lib/lean/A/B.ir.sig", "/w/.lake/build/lib/lean/A/B.ir"]) s!"{plain}"
  let iv := Ideil.UI.EngineBridge.inputsIntervalMs
  let cfg : Ideil.UI.EngineBridge.Config := {}
  check "engine inputs: the periodic question comes every 2 s while a round takes at most 20 ms, \
      then 100 times the duration of a round (at most 1 % of one core), never more than 30 s; \
      share 0 keeps 2 s"
    (cfg.inputsPollMs == 2000 && cfg.inputsCoreShare == 100 && cfg.inputsCeilingMs == 30000 &&
     iv 2000 100 30000 0 == 2000 && iv 2000 100 30000 20 == 2000 &&
     iv 2000 100 30000 21 == 2100 && iv 2000 100 30000 150 == 15000 &&
     iv 2000 100 30000 300 == 30000 && iv 2000 100 30000 301 == 30000 &&
     iv 2000 100 30000 1500 == 30000 && iv 2000 0 30000 150 == 2000 &&
     iv 2000 100 1000 150 == 2000 &&
     -- the share bound: a round of `c` ms in an interval of `iv … c` ms is at most 1 % up to the
     -- ceiling, and the interval is never longer than the ceiling
     (List.range 2000).all fun c =>
       (100 * c > 30000 || 100 * c ≤ iv 2000 100 30000 c) && iv 2000 100 30000 c ≤ 30000)
    s!"{iv 2000 100 30000 150}"
  let least := Ideil.UI.EngineBridge.leastCost
  let push := Ideil.UI.EngineBridge.pushCost
  check "engine inputs: the time of a part is the shortest of its last four rounds, and 0 until \
      there are four: one slow round among fast ones does not count"
    (cfg.inputsCostWindow == 4 &&
     least 4 #[] == 0 && least 4 #[400, 400, 400] == 0 && least 4 #[5, 5, 5, 400] == 5 &&
     least 4 #[400, 400, 400, 400] == 400 && least 4 (push 4 #[400, 400, 400, 400] 5) == 5 &&
     least 4 #[1, 400, 400, 400, 400] == 400 &&
     push 4 #[1, 2, 3, 4] 5 == #[2, 3, 4, 5] && push 4 #[] 7 == #[7] &&
     least 0 #[9] == 9 && push 0 #[1] 2 == #[2])
    s!"{least 4 #[5, 5, 5, 400]}"
  checkParts check
  checkSchedule check
  checkRebuiltAgain check
  for built in [false, true] do checkBuildBeforeAnswer check built
  checkOwnStretch check
  checkCostsFollowDoc check
  checkOverrunCounts check
  checkWatched check
  withTempDir fun tmp => do
    let p := tmp / "libprobe.dylib"
    IO.FS.writeFile p "first"
    let before ← fileStamp p
    noteLoaded p before
    IO.sleep 20
    IO.FS.writeFile p "second build"
    noteLoaded p (← fileStamp p)
    let kept := (← loadedLibs.get).find? (·.1 == p) |>.map (·.2)
    check "engine inputs: a library keeps the stamp it had when this process loaded it; a later \
        record does not replace it"
      (before.isSome && kept == some before && (← fileStamp p) != before) s!"{kept} {before}"
    check "engine inputs: the reason of a library changed after its load names the file"
      (libChangedWhy p == "libprobe.dylib changed after its engine loaded it") (libChangedWhy p)

/-- Item 10 of the module docstring: a file is the toolchain's by its real path. -/
def toolchainRealPaths (check : Check) : IO Unit := withTempDir fun tmp0 => do
  let tmp ← IO.FS.realPath tmp0
  let libDir := tmp / "sys" / "lib" / "lean"
  let olean (d : System.FilePath) (rel : String) : IO System.FilePath := do
    let f := d / rel
    if let some p := f.parent then IO.FS.createDirAll p
    IO.FS.writeFile f ""
    return f
  let prelude ← olean libDir "Init/Prelude.olean"
  let sibling ← olean (tmp / "sys" / "lib" / "lean-x") "Lean/Foo.olean"
  let ownBuild ← olean (tmp / "w" / ".lake" / "build" / "lib" / "lean") "Lean/Foo.olean"
  let _ ← olean (tmp / "x" / "build") "M.olean"
  let ln (target link : System.FilePath) : IO Bool := do
    let o ← IO.Process.output { cmd := "/bin/ln", args := #["-s", target.toString, link.toString] }
    return o.exitCode == 0
  let linkedOut ← ln (tmp / "x") (libDir / "ext")
  let linkedSys ← ln (tmp / "sys") (tmp / "syslink")
  let lib ← ToolchainLib.of libDir.toString
  let viaLink ← ToolchainLib.of (tmp / "syslink" / "lib" / "lean").toString
  let gone ← ToolchainLib.of (tmp / "nowhere" / "lib" / "lean").toString
  let dotted := libDir / ".." / ".." / ".." / "x" / "build" / "M.olean"
  check "engine inputs: a file of the toolchain's library and the library itself are the \
      toolchain's, also through a link to the whole toolchain"
    (linkedSys && (← inToolchainLib lib prelude) && (← inToolchainLib lib libDir) &&
      (← inToolchainLib viaLink (tmp / "syslink" / "lib" / "lean" / "Init" / "Prelude.olean")))
    s!"{lib.real?} {viaLink.real?}"
  check "engine inputs: a file of the toolchain is the toolchain's by its real path, when a link \
      leads to the toolchain"
    (← inToolchainLib viaLink prelude) s!"{viaLink.spellings}"
  -- links the other way: from a project or a package into the toolchain
  let ownFile := tmp / "w" / ".lake" / "build" / "lib" / "lean" / "Own.olean"
  let depDir := tmp / "w" / ".lake" / "packages" / "dep" / "lib"
  IO.FS.createDirAll (depDir.parent.getD "")
  let into := (← ln prelude ownFile) && (← ln libDir depDir)
  for (how, l) in [("directly", lib), ("through a link", viaLink)] do
    check s!"engine inputs: a link in a project or a package into the toolchain, which is reached \
        {how}, makes no file the toolchain's"
      (into && (← (depDir / "Init" / "Prelude.olean").pathExists) &&
        !(← inToolchainLib l ownFile) &&
        !(← inToolchainLib l (depDir / "Init" / "Prelude.olean")) &&
        !(← inToolchainLib l depDir)) s!"{l.spellings}"
    check s!"engine inputs: a link in the toolchain, which is reached {how}, to a file of a \
        project makes no file the toolchain's"
      (!(← inToolchainLib l (libDir / "ext" / "build" / "M.olean")) &&
        !(← inToolchainLib l (tmp / "syslink" / "lib" / "lean" / "ext" / "build" / "M.olean")))
      s!"{l.spellings}"
  check "engine inputs: a sibling folder named like the library and a project's build product \
      are not the toolchain's"
    (!(← inToolchainLib lib sibling) && !(← inToolchainLib lib ownBuild)) ""
  check "engine inputs: a path spelled under the toolchain's library with .. components, whose \
      file is outside it, is not the toolchain's"
    (!(← inToolchainLib lib dotted)) dotted.toString
  check "engine inputs: a file reached through a link in the library to a folder outside it is \
      not the toolchain's"
    (linkedOut && !(← inToolchainLib lib (libDir / "ext" / "build" / "M.olean"))) ""
  check "engine inputs: a file that is not there and every file of a library whose real path \
      cannot be resolved are not the toolchain's"
    (!(← inToolchainLib lib (libDir / "Init" / "Gone.olean")) && gone.real?.isNone &&
      !(← inToolchainLib gone (tmp / "nowhere" / "lib" / "lean" / "Init" / "Prelude.olean")))
    ""

end LeanTests.EngineInputs
