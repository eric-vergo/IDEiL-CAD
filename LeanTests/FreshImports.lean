/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.CadScene
import Ideil.Project.CadWorker
import LeanTests.DocumentIdentity
import LeanTests.Support.Timing

/-!
# Lake is asked before each import of the CAD library

Run from `LeanTests/Engine.lean`'s `main` (`ideil-engine-test`, alone with `--fresh-imports`).
A number of the CAD library depends on every module behind the header. These modules can change at
any time, in the editor and outside it, so each engine asks Lake before it imports the library
(`Ideil.Project.confirmImport`). The checks use the real `lake`, real builds and the numbers that a
user sees. They run in the embedded engine and in the supervised one:

1. **Old modules** (`old`): a source changes, one of two modules is built again, or a module
   imports one more. A restart and an edit of the header show the numbers of the build that Lake
   takes as current, or no number. So does the engine after its worker died (`died`).
2. **Changes meanwhile** (`meanwhile`, `setups`): a compiled file is written while Lake answers, or
   Lake gives the file another setup than the engine has.
3. **Compiled code** (`compiled`): a module that ran another one while it was compiled is old, and
   only the Lake of the app knows it.
4. **New files** (`typed`): Lake is asked about the header in the editor. The file on disk can have
   another header, or not be there yet.
5. **Files without the library** (`quiet`): they are imported again without a question.
6. **The end of a question** (`limit`, `closed`, `untrusted`): its time limit, the end of the
   engine, the end of trust, and an edit. No `lake` stays behind.
7. **The editor** (`retries`, `editor`): it asks again by itself, once for each change, and it never
   shows an old number beside a new one.
8. **The CAD view** (`view`): its own worker shows no old scene, and gives the reason.
-/

namespace LeanTests.FreshImports

open Ideil.Engine Ideil.Project Ideil.UI
open LeanTests.DocumentIdentity (kinds withEngine settled trusting)
open LeanTests.Support (Check permit waitUntil withTempDir)

/-! ## The project -/

/-- A lakefile with the libraries of `dims`. Lake runs its target `probe` each time that it looks at
`Dimensions`:

* it writes the id of its process to `pids`, so the lines are the questions and builds so far;
* it touches the compiled `Dimensions` when there is a file `touch`, and removes that file;
* it waits as long as there is a file `pause`. -/
def lakefile : String := "import Lake
open Lake DSL

package dims

target probe : Unit := Job.async do
  let h ← IO.FS.Handle.mk \"pids\" .append
  h.putStrLn (toString (← IO.Process.getPID))
  h.flush
  if ← System.FilePath.pathExists \"touch\" then
    IO.FS.removeFile \"touch\"
    discard <| IO.Process.output
      { cmd := \"touch\", args := #[\".lake/build/lib/lean/Dimensions.olean\"] }
  while ← System.FilePath.pathExists \"pause\" do IO.sleep 50

lean_lib Dimensions where
  extraDepTargets := #[`probe]

lean_lib Extra

lean_lib Wrapper

lean_lib Client
"

/-- The module above `Dimensions`. It takes the height that it finds while it is compiled. `more`
stands in its header. -/
def wrapper (more : String := "") : String :=
  s!"import Dimensions\n{more}def builtHeight : Nat := by\n" ++
    "  first\n  | (have : height = 4 := rfl; exact 4)\n  | (have : height = 5 := rfl; exact 5)\n" ++
    "  | exact 6\n"

/-- The document. It has two blocks of the sides 2 and 3. The height of one comes from `Dimensions`,
and that of the other from `Wrapper`. `top` stands above the header, so another `top` makes another
header. -/
def client (top : String := "") : String :=
  top ++ "import CadView\nimport Wrapper\nopen LeanKernel Solid\n" ++
    "#cad block (vec 0 0 0) (vec 2 3 (Surd.ofRat (height : Rat)))\n" ++
    "#cad block (vec 0 0 0) (vec 2 3 (Surd.ofRat (builtHeight : Rat)))\n"

/-- Writes `Dimensions` with the height `n`. -/
def setHeight (root : System.FilePath) (n : Nat) : IO Unit :=
  IO.FS.writeFile (root / "Dimensions.lean") s!"def height : Nat := {n}\n"

/-- The project at `root`, with the height 4. Nothing is built. -/
def dims (root : System.FilePath) : IO Unit := do
  IO.FS.createDirAll root
  for (name, text) in [("lakefile.lean", lakefile), ("lean-toolchain", s!"{ideilToolchain}\n"),
      ("Extra.lean", "def extra : Nat := 1\n"), ("Wrapper.lean", wrapper),
      ("Client.lean", client)] do
    IO.FS.writeFile (root / name) text
  setHeight root 4

/-- Builds `mods` with the Lake of the toolchain, as in a terminal beside the editor. -/
def build (root : System.FilePath) (mods : Array String := #["Wrapper"]) : IO Unit := do
  let some ws ← engineWorkspace? (root / "Client.lean")
    | throw (IO.userError "no workspace found")
  let r ← IO.Process.output
    { cmd := (← lakeFor ws).toString, args := #["build"] ++ mods, cwd := some root }
  unless r.exitCode == 0 do throw (IO.userError s!"lake build {mods}: {r.stdout}{r.stderr}")

/-- The process ids of the runs of Lake so far that looked at `Dimensions`. -/
def runs (root : System.FilePath) : IO (Array Nat) := do
  let file := root / "pids"
  unless ← file.pathExists do return #[]
  return (← IO.FS.lines file).filterMap String.toNat?

/-- A run of Lake after the first `n`, once there is one within a minute. -/
def nextRun (root : System.FilePath) (n : Nat) : IO Nat := do
  waitUntil (return (← runs root).size > n) 60000
  let some pid := (← runs root)[n]? | throw (IO.userError "Lake was not asked within a minute")
  return pid

/-- Whether the process `pid` is gone, or goes within 20 s. -/
def gone (pid : Nat) : IO Bool := do
  waitUntil (return !(← Ideil.Rt.IO.processExists pid)) 20000
  return !(← Ideil.Rt.IO.processExists pid)

/-- `act` for each of the two engines, each with a folder of its own, at the same time. Nearly all
of the time of a check is the time of the imports. -/
def eachFolder (act : String → (System.FilePath → IO (Engine × ProjectInfo))
    → System.FilePath → IO Unit) : IO Unit := do
  let both ← kinds.mapM fun (kind, make) => IO.asTask (prio := .dedicated) do
    withTempDir fun tmp => do act kind make (← IO.FS.realPath tmp)
  -- (both end, also when the first one fails)
  let ends ← both.mapM (IO.wait ·)
  for e in ends do IO.ofExcept e

/-- `eachFolder` with the project of `dims`, built. -/
def eachKind (act : String → (System.FilePath → IO (Engine × ProjectInfo))
    → System.FilePath → IO Unit) : IO Unit := eachFolder fun kind make tmp => do
  let root := tmp / "p"
  dims root
  build root
  act kind make root

/-! ## The messages -/

/-- The volumes that the messages give as exact, in their order. -/
def volumes (ms : Array String) : List String :=
  ms.toList.flatMap fun m => ((m.splitOn "volume ").drop 1).map fun r =>
    ((r.splitOn ": exact, not proved").headD r)

/-- The messages are those of `client` with the height that gives the volume `v`. -/
def shows (v : String) (ms : Array String) : Bool := volumes ms == [v, v]

/-- Lake refused the import, and nothing else of the file is shown. -/
def refused (ms : Array String) : Bool :=
  ms.size == 1 && ms.all (·.startsWith Embedded.cadRefused)

/-! ## 1. Old modules -/

/-- What stands behind the open document changes, with and without a build. -/
def old (check : Check) : IO Unit := eachKind fun kind make root => do
  let file := root / "Client.lean"
  withEngine make file fun eng _ => do
    let edits ← IO.mkRef 0
    -- the two ways to another import in the same engine
    let restart (what : String) (ok : Array String → Bool) : IO Unit := do
      eng.restart
      let ms ← settled eng
      check s!"{kind}: {what}: a restart" (ok ms) s!"{ms}"
    let edit (what : String) (ok : Array String → Bool) : IO Unit := do
      let v ← edits.modifyGet fun v => (v + 1, v + 1)
      eng.update v (client ("".pushn '\n' v))
      let ms ← settled eng
      check s!"{kind}: {what}: an edit of the header" (ok ms) s!"{ms}"
    eng.openDoc file client
    let ms ← settled eng
    check s!"{kind}: the document has the numbers of its project" (shows "24" ms) s!"{ms}"
    setHeight root 5
    for way in [restart, edit] do
      way "only a source changed, and nothing is measured over the old build" refused
    setHeight root 4
    restart "with the old source back, the build is current" (shows "24")
    setHeight root 5
    build root #["Dimensions"]
    for way in [edit, restart] do
      way "the module above the one that was built is old, and nothing is measured" refused
    build root
    edit "everything is built, and the numbers are new" (shows "30")
    IO.FS.writeFile (root / "Wrapper.lean") (wrapper "import Extra\n")
    build root
    restart "a module behind the document imports one more, which Lake knows" (shows "30")

/-- A worker that ended by itself. The one after it has the same arguments, and asks Lake too. -/
def died (check : Check) : IO Unit := withTempDir fun tmp => do
  let root := (← IO.FS.realPath tmp) / "p"
  dims root
  build root
  let file := root / "Client.lean"
  let (eng, worker, _) ← createSupervisedWith (← permit .engine) file (interp := false)
  try
    eng.openDoc file client
    let first ← settled eng
    setHeight root 5
    let some pid ← worker.pid? | throw (IO.userError "no worker")
    discard <| IO.Process.output { cmd := "kill", args := #["-9", toString pid] }
    waitUntil (return (← eng.status).lastError.isSome) 20000
    eng.restart
    let ms ← settled eng
    check "supervised: the worker after one that died measures nothing over an old build"
      (shows "24" first && (← worker.pid?) != some pid && refused ms) s!"{first} {ms}"
  finally eng.shutdown

/-! ## 2. Changes meanwhile -/

/-- The compiled file of a module is written after the engine asked Lake, and before it imports. -/
def meanwhile (check : Check) : IO Unit := eachKind fun kind make root => do
  let file := root / "Client.lean"
  withEngine make file fun eng _ => do
    eng.openDoc file client
    let ms ← settled eng
    check s!"{kind}: the numbers first" (shows "24" ms) s!"{ms}"
    IO.FS.writeFile (root / "touch") ""
    eng.restart
    let ms ← settled eng
    check s!"{kind}: a module that is written while Lake answers leaves no number"
      ((volumes ms).isEmpty && ms.any (·.startsWith Embedded.cadRefused) &&
        !(← (root / "touch").pathExists)) s!"{ms}"
    let inputs ← eng.inputs .all
    check s!"{kind}: that module counts as changed" (inputs == .changed "Dimensions")
      s!"{repr inputs}"
    eng.restart
    let ms ← settled eng
    check s!"{kind}: the next import has the numbers again" (shows "24" ms) s!"{ms}"

/-- Lake gives the file another setup than the engine has, although no settings file changed.
Nothing is measured, and the message says what differs. -/
def setups (check : Check) : IO Unit := withTempDir fun tmp => do
  let file := (← IO.FS.realPath tmp) / "Doc.lean"
  let text := "import CadView\nopen LeanKernel Solid\n#cad block (vec 0 0 0) (vec 2 3 4)\n"
  IO.FS.writeFile file text
  -- (the embedded engine imports a few times only)
  Embedded.importCount.set 0
  let answer ← IO.mkRef ({} : ImportSetup)
  let bundled ← Bundled.offerFor none
  let eng ← Embedded.create (← permit .engine) (searchPath := bundled.searchPathAfter #[])
    (rooted := bundled.plugins) (options := SetupScope.loose.addTo {})
    (confirm := fun _ => return .current (← answer.get))
  try
    eng.openDoc file text
    let ms ← settled eng
    check "setup: with the setup of the engine there is a number" (volumes ms == ["24"]) s!"{ms}"
    let others : List (String × ImportSetup) :=
      [("options", { options := .ofArray #[⟨`autoImplicit, false⟩] }),
        ("shared libraries", { dynlibs := #[file] })]
    for (what, other) in others do
      answer.set other
      eng.restart
      let ms ← settled eng
      check s!"setup: with other {what} there is none"
        (ms == #[s!"{Embedded.cadSetupNeeded}: Lake gives this file other {what} now"]) s!"{ms}"
    answer.set {}
    eng.restart
    let ms ← settled eng
    check "setup: with its own setup the number is there again" (volumes ms == ["24"]) s!"{ms}"
  finally eng.shutdown

/-! ## 3. Compiled code -/

/-- A module of the module system that runs another one while it is compiled, through a
`meta import all`. The Lake of the toolchain does not see that the module is old after a change
below the other one, and builds nothing. -/
def compiled (check : Check) : IO Unit := do
  let height (n : Nat) := s!"module\npublic def height : Nat := {n}\n"
  let doc := "import CadView\nimport Wrapper\nopen LeanKernel Solid\n\
    #cad block (vec 0 0 0) (vec 2 3 (Surd.ofRat (builtHeight : Rat)))\n"
  eachFolder fun kind make tmp => do
    let root := tmp / "p"
    DocumentIdentity.project root
      #[("Dimensions", true), ("Parts", true), ("Wrapper", true), ("Client", true)]
      #[("Dimensions.lean", height 4), ("Client.lean", doc), ("Outside.lean", doc),
        ("Parts.lean", "module\nimport Dimensions\npublic def partHeight : Nat := height\n"),
        ("Wrapper.lean", "module\npublic meta import Lean\nmeta import all Parts\n\
          def pick : Nat := by\n  first\n  | run_tac guard (partHeight == 4)\n    exact 4\n  \
          | exact 5\npublic def builtHeight : Nat := pick\n")]
    build root
    let file := root / "Outside.lean"
    withEngine make file fun eng _ => do
      eng.openDoc file doc
      let first ← settled eng
      IO.FS.writeFile (root / "Dimensions.lean") (height 5)
      build root
      eng.restart
      let ms ← settled eng
      check s!"{kind}: a module that ran old code when it was compiled is not measured over"
        ([[], ["24"]].contains (volumes first) && (volumes ms).isEmpty &&
          ms.any Embedded.isCadRefusal) s!"{first} {ms}"
    withEngine make file fun eng _ => do
      eng.openDoc file doc
      let ms ← settled eng
      check s!"{kind}: nor in a new engine"
        ((volumes ms).isEmpty && ms.any Embedded.isCadRefusal) s!"{ms}"

/-! ## 4. New files -/

/-- A file whose text in the editor is not the one on disk. The engine starts with the text of the
tab, as the editor gives it. -/
def typed (check : Check) : IO Unit := eachKind fun kind _ root => do
  let make (text : String) (f : System.FilePath) : IO (Engine × ProjectInfo) := do
    let permit ← permit .engine
    if kind == "embedded" then createEmbedded permit f (text? := some text)
    else createSupervised permit f (interp := false) (text? := some text)
  -- the header is typed after the engine started
  for (what, name, onDisk?) in [("a file that is not on disk", "New.lean", none),
      ("a file with another header on disk", "Client.lean", some "import Dimensions\n")] do
    let file := root / name
    if let some text := onDisk? then IO.FS.writeFile file text
    withEngine (make (onDisk?.getD "")) file fun eng info => do
      eng.openDoc file (onDisk?.getD "")
      discard <| settled eng
      eng.update 1 client
      let ms ← settled eng
      check s!"{kind}: {what}: the header that is typed has its numbers before a save"
        (shows "24" ms) s!"{info.warning?} {ms}"
  -- the engine starts with a header that is not on disk, and an import is typed that is not built
  let file := root / "Other.lean"
  withEngine (make client) file fun eng info => do
    eng.openDoc file client
    let ms ← settled eng
    check s!"{kind}: a file that is not on disk opens with the setup of the text in the editor"
      (info.warning?.isNone && shows "24" ms) s!"{info.warning?} {ms}"
    eng.update 1 (client "import Extra\n")
    let ms ← settled eng
    check s!"{kind}: a typed import of a module that is not built is refused" (refused ms) s!"{ms}"
    build root #["Extra"]
    eng.restart
    let ms ← settled eng
    check s!"{kind}: built, it has its numbers" (shows "24" ms) s!"{ms}"

/-! ## 5. Files without the library -/

/-- A file without the library: Lake is asked when its engine is made, and not again. -/
def quiet (check : Check) : IO Unit := eachKind fun kind make root => do
  let file := root / "Plain.lean"
  let text := "import Wrapper\n#eval height + 38\n"
  IO.FS.writeFile file text
  withEngine make file fun eng _ => do
    eng.openDoc file text
    let first ← settled eng
    let before ← runs root
    eng.restart
    let again ← settled eng
    eng.update 1 ("\n" ++ text)
    let edited ← settled eng
    check s!"{kind}: a file without the library is imported again without a question"
      ([first, again, edited].all (· == #["42"]) && (← runs root) == before)
      s!"{before} {← runs root} {first} {again} {edited}"

/-! ## 6. The end of a question -/

/-- A question that Lake does not answer in time. -/
def limit (check : Check) : IO Unit := withTempDir fun tmp => do
  let root := (← IO.FS.realPath tmp) / "p"
  dims root
  build root
  let file := root / "Client.lean"
  -- (the first lookup of a project writes its manifest, which is one of its settings)
  let some ws ← engineWorkspace? file | throw (IO.userError "no workspace found")
  discard <| computeSearchPath (← permit .engine) ws file
  let header ← Lean.parseImports' client "Client.lean"
  let ask (over? : IO (Option String)) (ms : Nat) : IO ImportAnswer := do
    confirmImport (← permit .engine)
      { scope := (← scopeAt file).1, path := file, header, over? } ms
  let n := (← runs root).size
  IO.FS.writeFile (root / "pause") ""
  let mut late ← ask (pure none) 3000
  -- (on a busy machine Lake can need longer than that before it looks at the first module)
  for ms in [10000, 30000] do
    if (← runs root).size == n then late ← ask (pure none) ms
  check "limit: a question without an answer in time is refused, with the reason"
    (match late with | .refused why => isLookupTimeout why | _ => false) s!"{repr late}"
  check "limit: its Lake ends" (← gone (← nextRun root n)) ""
  let n := (← runs root).size
  let left ← IO.mkRef (none : Option String)
  let asked ← IO.asTask (prio := .dedicated) (ask left.get 60000)
  let pid ← nextRun root n
  left.set (some "nobody waits")
  let r ← IO.ofExcept (← IO.wait asked)
  check "limit: a question that nobody waits for ends"
    (match r with | .refused why => why.endsWith "nobody waits" | _ => false) s!"{repr r}"
  check "limit: so does its Lake" (← gone pid) ""

/-- The engine closes, or another header replaces the one that was asked about, while Lake is
asked. An edit below the header changes nothing about the question. -/
def closed (check : Check) : IO Unit := eachKind fun kind make root => do
  let file := root / "Client.lean"
  withEngine make file fun eng _ => do
    eng.openDoc file client
    let ms ← settled eng
    check s!"{kind}: the numbers first" (shows "24" ms) s!"{ms}"
    let n := (← runs root).size
    IO.FS.writeFile (root / "pause") ""
    eng.restart
    let first ← nextRun root n
    eng.update 1 (client ++ "#eval 6 * 7\n")
    IO.sleep 1000
    check s!"{kind}: a question goes on when the text below the header is edited"
      ((← runs root).size == n + 1 && (← Ideil.Rt.IO.processExists first)) s!"{← runs root}"
    -- (an import without its name, as while it is typed: Lean imports nothing then)
    eng.update 2 (client "import\n")
    check s!"{kind}: a question ends when the header does not read any more" (← gone first) ""
    let ms ← settled eng
    check s!"{kind}: the error of that header is there, and Lake is not asked about it"
      (ms.size == 1 && !ms.any (·.startsWith Embedded.cadRefused) && (← runs root).size == n + 1)
      s!"{ms}"
    eng.update 3 client
    let second ← nextRun root (n + 1)
    -- (the same imports, one line below)
    eng.update 4 (client "\n" ++ "#eval 6 * 7\n")
    check s!"{kind}: a question about a header that is gone ends, with its Lake" (← gone second) ""
    let third ← nextRun root (n + 2)
    IO.FS.removeFile (root / "pause")
    let ms ← settled eng
    check s!"{kind}: the numbers are those of the newest text"
      (shows "24" ms && ms.contains "42") s!"{ms}"
    IO.FS.writeFile (root / "pause") ""
    eng.restart
    let fourth ← nextRun root (n + 3)
    eng.shutdown
    check s!"{kind}: no Lake is left when the engine closes" ((← gone third) && (← gone fourth))
      ""

/-- The folder loses its trust while Lake is asked. -/
def untrusted (check : Check) : IO Unit := do
  for kind in ["embedded", "supervised"] do
    withTempDir fun tmp => do
      let tmp ← IO.FS.realPath tmp
      let root := tmp / "p"
      dims root
      build root
      let file := root / "Client.lean"
      trusting (tmp / "store") root do
        let ask := Ideil.Rt.Permit.ask .engine file
        let permit ← ask
        let (eng, _) ← if kind == "embedded" then createEmbedded permit file
          else createSupervised permit file (interp := false) (gate := ask)
        try
          eng.openDoc file client
          let ms ← settled eng
          check s!"{kind}: trusted, the file has its numbers" (shows "24" ms) s!"{ms}"
          let n := (← runs root).size
          IO.FS.writeFile (root / "pause") ""
          eng.restart
          let pid ← nextRun root n
          let revoked ← Trust.revoke root
          check s!"{kind}: no Lake is left when the folder is not trusted any more"
            (revoked && (← gone pid)) ""
          check s!"{kind}: and nothing of the file is shown" (← eng.diagnostics).isEmpty
            s!"{(← eng.diagnostics).map (·.message)}"
        finally eng.shutdown

/-! ## 7. The editor -/

/-- When the editor asks again about an import that was refused (`EngineBridge.importRetry`). -/
def retries (check : Check) : IO Unit := do
  let at' (saves : Nat) (header : String) : EngineBridge.ImportState :=
    .of saves #[header, "def x := 1"]
  let one := at' 1 "import A"
  let saved := at' 2 "import A"
  let edited := at' 1 "import B"
  let needs := #["another message", s!"{Embedded.cadSetupNeeded}: why"]
  let no := #[s!"{Embedded.cadRefused}: why"]
  let ask := EngineBridge.importRetry
  check "retry: a file that needs another setup is opened again, once for each state"
    (ask needs one one none false == .reopen && ask needs one one (some one) false == .none &&
      ask needs saved one (some one) false == .reopen &&
      ask needs edited one (some one) false == .reopen) ""
  check "retry: not in the state in which the lookup for its engine failed"
    (ask needs one one none true == .none && ask needs saved one none true == .reopen) ""
  for (what, ms) in [("a refusal", no), ("an import that Lake does not know",
      #[Embedded.cadUntracked `Extra])] do
    check s!"retry: {what} is asked about again after a save, and not before"
      (ask ms one one none false == .none && ask ms edited one none false == .none &&
        ask ms saved one none false == .restart) ""
  check "retry: other messages ask for nothing"
    (ask #["volume 24: exact, not proved"] saved one none false == .none) ""
  check "retry: an edit below the header is the same state"
    ((EngineBridge.ImportState.of 1 #["import A", "def y := 2"]).same one && !edited.same one) ""

/-- What the editor shows of the document while its project changes. -/
def editor (check : Check) : IO Unit := do
  for (kind, name) in [(EngineKind.embedded, "embedded"), (.supervised, "supervised")] do
    withTempDir fun tmp => do
      let root := (← IO.FS.realPath tmp) / "p"
      dims root
      -- (the first run of Lake in a project writes its manifest, which is one of its settings)
      build root #["Extra"]
      let file := root / "Client.lean"
      let state ← IO.mkRef
        ({ docs := #[(← readEditorDoc file).withLang], cols := 120, rows := 30, tree := { root } } :
          State)
      -- (after some imports in one process the editor leaves the embedded engine)
      let fewImports := Embedded.importCount.set 0
      fewImports
      let br ← EngineBridge.new { kind, checker := .off } file
      let hooks := EngineBridge.hooks br
      let mixed ← IO.mkRef (#[] : Array String)
      let shown : IO (Array String) :=
        return (← state.get).diagnostics.map (·.message.trimAscii.toString)
      -- one round of the editor
      let round : IO Unit := do
        fewImports
        for u in ← hooks.poll (← state.get) do state.modify (·.applyEngineUpdate u)
        let ms ← shown
        if (volumes ms).eraseDups.length > 1 then mixed.set ms
      let reach (what : String) (ok : Array String → Bool) : IO Unit := do
        waitUntil (do round; return ok (← shown)) 90000
        let ms ← shown
        check s!"{name}: {what}" (ok ms) s!"{ms} | {(← state.get).message}"
      let refuses (ms : Array String) : Bool :=
        (volumes ms).isEmpty && ms.any Embedded.isCadRefusal
      -- nothing happens, and Lake is not asked again
      let stays (what : String) : IO Unit := do
        let before ← runs root
        for _ in [0:160] do
          round
          IO.sleep 25
        check s!"{name}: {what}: Lake is not asked again before something changes"
          (refuses (← shown) && (← runs root) == before) s!"{before} {← runs root} {← shown}"
      hooks.onOpen (← state.get)
      try
        reach "a project that is not built has no number" refuses
        stays "not built"
        build root
        reach "after a build in a terminal, the numbers come by themselves" (shows "24")
        setHeight root 5
        build root
        reach "after another build, the new numbers come by themselves" (shows "30")
        setHeight root 6
        build root #["Dimensions"]
        reach "after half a build, there is no number" refuses
        stays "half built"
        build root
        reach "after the other half, the numbers come by themselves" (shows "36")
        -- the source alone changes, and the header is edited
        setHeight root 4
        state.modify fun s => (update s (.key .enter)).1
        hooks.onDocChanged (← state.get)
        reach "an edit of the header over a changed source leaves no number" refuses
        stays "a changed source"
        setHeight root 6
        state.modify (·.wantInputs)
        reach "the old source is back: the next save or return to the window shows the numbers"
          (shows "36")
        check s!"{name}: numbers of two builds were never shown together" (← mixed.get).isEmpty
          s!"{← mixed.get}"
      finally hooks.onQuit

/-! ## 8. The CAD view -/

/-- Gives the project at `root` the dependency `more`, a folder beside its files, as Lake records
it. -/
def withDependency (root : System.FilePath) : IO Unit := do
  IO.FS.createDirAll (root / "more")
  IO.FS.writeFile (root / "more" / "lakefile.toml") "name = \"more\"\n"
  IO.FS.writeFile (root / "lakefile.lean") (lakefile ++ "\nrequire more from \"more\"\n")
  IO.FS.writeFile (root / "lake-manifest.json")
    "{\"version\": \"1.1.0\", \"packagesDir\": \".lake/packages\", \"packages\": [{\
      \"type\": \"path\", \"scope\": \"\", \"name\": \"more\", \"dir\": \"more\", \
      \"manifestFile\": \"lake-manifest.json\", \"inherited\": false, \
      \"configFile\": \"lakefile.toml\"}], \"name\": \"dims\", \"lakeDir\": \".lake\"}\n"

/-- The CAD view's own worker, through the session that the view uses. -/
def view (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "p"
  dims root
  build root
  let file := root / "Client.lean"
  discard <| CadWorker.hold (tmp / "scenes")
  let s ← CadWorker.Session.openFor file 0 client (permit .engine)
  -- the scene of the first solid
  let scene : IO (Except String CadWorker.Answer) := do
    match ← s.solids with
    | .error e => return .error e
    | .ok (_, solids) =>
      let some c := solids[0]? | return .error "no solid"
      s.fetch (.scene c.decl CadWorker.sceneDivisions)
  let height (r : Except String CadWorker.Answer) : Except String Float := do
    return (← (← r).scene).box.hi.z
  let said (r : Except String CadWorker.Answer) : String :=
    match height r with
    | .ok z => s!"height {z}"
    | .error e => e
  let shows (r : Except String CadWorker.Answer) (z : Float) : Bool :=
    match height r with
    | .ok z' => z' == z
    | .error _ => false
  let current (r : Except String CadWorker.Answer) : IO Bool :=
    match r with
    | .ok a => s.isCurrent a
    | .error _ => return false
  try
    let first ← scene
    check "view: the scene of the project" (shows first 4 && (← current first)) (said first)
    check "view: with nothing changed, there is no reason to ask again"
      (!(← s.stale? false) && !(← s.stale? true)) ""
    setHeight root 5
    s.update 1 (client "\n")
    let stale ← scene
    check "view: over a changed source it has no scene, and gives the reason"
      (match stale with | .error e => Embedded.isCadRefusal e | .ok _ => false) (said stale)
    check "view: the scene before the change is not current" (!(← current first)) ""
    check "view: after the refusal, a save is a reason to ask again, and time is none"
      (!(← s.stale? false) && (← s.stale? true)) ""
    let again ← scene
    check "view: the next request asks again, and has none" (again matches .error _) (said again)
    build root
    check "view: the build is a reason to ask again" (← s.stale? false) ""
    let new ← scene
    check "view: after the build it has the new scene" (shows new 5 && (← current new)) (said new)
    setHeight root 6
    build root
    check "view: another build is a reason to ask again" (← s.stale? false) ""
    let newer ← scene
    check "view: it has the scene of that build, for the same text" (shows newer 6) (said newer)
    check "view: with that scene there is no reason left"
      (!(← s.stale? false) && !(← s.stale? true)) ""
    setHeight root 4
    let some w ← s.running.get | throw (IO.userError "no worker")
    w.eng.restart
    let stale ← scene
    check "view: a restart in place over a changed source has no scene" (stale matches .error _)
      (said stale)
    check "view: the scene before that restart is not current" (!(← current newer)) ""
    build root
    let last ← scene
    check "view: it is there again after a build" (shows last 4 && (← current last)) (said last)
    withDependency root
    build root
    let whole ← scene
    check "view: the scene of the project with a dependency" (shows whole 4) (said whole)
    IO.FS.rename (root / "more") (tmp / "more")
    check "view: a dependency that is gone is a reason to ask again" (← s.stale? false) ""
    let n ← s.starts.get
    let without ← scene
    check "view: then it has no scene, and the reason names the dependency"
      (match without with
        | .error e => e.startsWith Embedded.cadSetupNeeded && (e.splitOn "(more)").length == 2
        | .ok _ => false) (said without)
    check "view: one worker was started for that answer, and time is no reason for another"
      ((← s.starts.get) == n + 1 && !(← s.stale? false)) s!"{(← s.starts.get) - n}"
    IO.FS.rename (tmp / "more") (root / "more")
    check "view: the dependency is a reason to ask again when it is back" (← s.stale? false) ""
    let back ← scene
    check "view: and the scene is there again" (shows back 4 && (← current back)) (said back)
    IO.FS.writeFile (root / "lean-toolchain") "leanprover/lean4:v4.0.0-none\n"
    let n ← s.starts.get
    let foreign ← scene
    check "view: with a toolchain that is not installed it has none, and one worker was started"
      (foreign matches .error _ && (← s.starts.get) == n + 1)
      s!"{said foreign} ({(← s.starts.get) - n})"
  finally
    s.close
    CadWorker.closeAll

/-- Every check. -/
def run (check : Check) : IO Unit := do
  retries check
  old check
  died check
  meanwhile check
  setups check
  compiled check
  typed check
  quiet check
  limit check
  closed check
  untrusted check
  editor check
  view check

end LeanTests.FreshImports
