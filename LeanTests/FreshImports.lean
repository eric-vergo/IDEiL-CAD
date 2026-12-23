/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.CadScene
import Ideil.Project.CadWorker
import LeanTests.DocumentIdentity
import LeanTests.Support.Parts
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
2. **Changes meanwhile** (`meanwhile`, `compared`, `setups`, `answers`, `rules`, `natives`): a
   compiled file is written while Lake answers, or Lake gives the file another setup than the engine
   has, or an answer that must not serve it.
3. **Compiled code** (`compiled`): a module that ran another one while it was compiled is old, and
   only the Lake of the app knows it.
4. **A copy in the project** (`copies`, `hidden`, `viewCopies`): the project gets its own copy of
   the library while an engine runs, or loses it.
5. **New files** (`typed`, `unsaved`): Lake is asked about the header in the editor. The file on
   disk can have another header, or not be there yet.
6. **Other imports** (`quiet`, `beside`, `outlived`, `undone`): a file without the library is
   imported again without a question. The check of the saved text runs beside the document. It
   imports no library of its own, and what it finds over an earlier import does not reach the
   document.
7. **The end of a question** (`limit`, `slow`, `behind`, `closed`, `untrusted`): its limit, the end
   of the engine, the end of trust, and an edit. No `lake` stays behind.
8. **The editor** (`retries`, `editor`): it asks again by itself, once for each change, and it never
   shows an old number beside a new one.
9. **The CAD view** (`view`): its own worker shows no old scene, and gives the reason.

The checks with an embedded engine run in processes of their own (`LeanTests.Support.runParts`).
`rebuilt` belongs to `old` and `editorUnbuilt` to `editor`, each as a part of its own. `behind` and
`natives` are parts too, so that each can run alone.
-/

namespace LeanTests.FreshImports

open Ideil.Engine Ideil.Project Ideil.UI
open LeanTests.DocumentIdentity (kinds withEngine settled trusting)
open LeanTests.Support (Check permit runParts waitUntil withTempDir)

/-! ## The project -/

/-- A lakefile with the libraries of `dims`. Lake runs its target `probe` each time that it looks at
`Dimensions`:

* it writes the id of its process to `pids`, so the lines are the questions and builds so far;
* it touches the file that the file `touch` names, when there is one, and removes `touch`;
* it waits as long as there is a file `pause`. -/
def lakefile : String := "import Lake
open Lake DSL

package dims

target probe : Unit := Job.async do
  let h ← IO.FS.Handle.mk \"pids\" .append
  h.putStrLn (toString (← IO.Process.getPID))
  h.flush
  if ← System.FilePath.pathExists \"touch\" then
    let file ← IO.FS.readFile \"touch\"
    IO.FS.removeFile \"touch\"
    discard <| IO.Process.output { cmd := \"touch\", args := #[file] }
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

/-- The volumes that the messages give as exact, in their order. (The word stands in the sentence
on the bounds too.) -/
def volumes (ms : Array String) : List String :=
  ms.toList.flatMap fun m => ((m.splitOn "volume ").drop 1).filterMap fun r =>
    match r.splitOn ", exact, not proved" with
    | v :: _ :: _ => some v
    | _ => none

/-- The messages are those of `client` with the height that gives the volume `v`. -/
def shows (v : String) (ms : Array String) : Bool := volumes ms == [v, v]

/-- Lake refused the import, and nothing else of the file is shown. -/
def refused (ms : Array String) : Bool :=
  ms.size == 1 && ms.all (·.startsWith Embedded.cadRefused)

/-! ## 1. Old modules -/

/-- A way to another import in the same engine: it checks the messages after that import. -/
abbrev Way := String → (Array String → Bool) → IO Unit

/-- The two ways in the engine `eng` of the document: a restart, and an edit of the header. -/
def ways (check : Check) (kind : String) (eng : Engine) : IO (Way × Way) := do
  let edits ← IO.mkRef 0
  let restart : Way := fun what ok => do
    eng.restart
    let ms ← settled eng
    check s!"{kind}: {what}: a restart" (ok ms) s!"{ms}"
  let edit : Way := fun what ok => do
    let v ← edits.modifyGet fun v => (v + 1, v + 1)
    eng.update v (client ("".pushn '\n' v))
    let ms ← settled eng
    check s!"{kind}: {what}: an edit of the header" (ok ms) s!"{ms}"
  return (restart, edit)

/-- A source behind the open document changes without a build, and is then as before. -/
def old (check : Check) : IO Unit := eachKind fun kind make root => do
  let file := root / "Client.lean"
  withEngine make file fun eng _ => do
    let (restart, edit) ← ways check kind eng
    eng.openDoc file client
    let ms ← settled eng
    check s!"{kind}: the document has the numbers of its project" (shows "24" ms) s!"{ms}"
    setHeight root 5
    for way in [restart, edit] do
      way "only a source changed, and nothing is measured over the old build" refused
    setHeight root 4
    restart "with the old source back, the build is current" (shows "24")

/-- The modules behind the open document are built again: first one of them, and then all. -/
def rebuilt (check : Check) : IO Unit := eachKind fun kind make root => do
  let file := root / "Client.lean"
  withEngine make file fun eng _ => do
    let (restart, edit) ← ways check kind eng
    eng.openDoc file client
    let ms ← settled eng
    check s!"{kind}: the document has the numbers of the first build" (shows "24" ms) s!"{ms}"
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

/-- Lake touches `file` of the project `root` the next time that it looks at `Dimensions`
(`lakefile`). The setup that Lake gives a file names files of the toolchain too, and a test does not
change them. So this refuses a file that does not lie in the project, also behind a link. -/
def touchNext (root file : System.FilePath) : IO Unit := do
  let real ← IO.FS.realPath (root / file)
  unless real.toString.startsWith s!"{← IO.FS.realPath root}/" do
    throw <| IO.userError s!"{real} is not in the project {root}: the test does not touch it"
  IO.FS.writeFile (root / "touch") real.toString

/-- A part of the compiled module `Dimensions` is written after the engine asked Lake, and before it
imports. A `module` file (`isModule`) has more parts than another file, and each of them counts. The
document has one import after another, as `imports` says. During `some part` that part is written:
there is no number, and the module counts as changed. During `none` nothing is written, and the
numbers are there. -/
def meanwhile (isModule : Bool) (imports : List (Option String)) (check : Check) : IO Unit :=
  eachKind fun kind make root => do
    if isModule then
      IO.FS.writeFile (root / "Dimensions.lean") "module\npublic def height : Nat := 4\n"
      build root
    let file := root / "Client.lean"
    let lib : System.FilePath := ".lake" / "build" / "lib" / "lean"
    withEngine make file fun eng _ => do
      let mut last := "nothing"
      for part? in imports, i in [0:imports.length] do
        let there ← match part? with
          | some part =>
            touchNext root (lib / s!"Dimensions.{part}")
            (root / lib / s!"Dimensions.{part}").pathExists
          | none => pure true
        if i == 0 then eng.openDoc file client else eng.restart
        let ms ← settled eng
        let some part := part?
          | check s!"{kind}: an import after {last} was written has the numbers" (shows "24" ms)
              s!"{ms}"
            continue
        check s!"{kind}: {part} is written while Lake answers, and there is no number"
          (there && (volumes ms).isEmpty && ms.any (·.startsWith Embedded.cadRefused) &&
            !(← (root / "touch").pathExists)) s!"{there} {ms}"
        let inputs ← eng.inputs .all
        check s!"{kind}: {part}: its module counts as changed" (inputs == .changed "Dimensions")
          s!"{repr inputs}"
        last := part

/-- The files behind an import are compared after it ended. A comparison before that is not kept,
because the import can still read them. -/
def compared (check : Check) : IO Unit := withTempDir fun tmp => do
  let file := tmp / "A.olean"
  IO.FS.writeFile file "one"
  let s ← Embedded.CadHost.create (← permit .engine)
  try
    s.expect #[← Embedded.InputFile.at "A" file]
    let early ← s.changedImport?
    IO.FS.writeFile file "another"
    s.importEnded
    check "files: one that is written during the import counts, also after an earlier comparison"
      (early.isNone && (← s.changedImport?) == some "A" && (← s.foundChange?) == some "A") ""
    s.expect #[← Embedded.InputFile.at "A" file]
    s.importEnded
    check "files: the next import has a comparison of its own"
      ((← s.foundChange?).isNone && (← s.changedImport?).isNone) ""
  finally s.close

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

/-- Native code of the project, which only a worker with the shared runtime loads. The document has
another setup with it, and a library that is written while Lake answers counts as changed. The next
worker loads the library as it is then. Lake lists its own library, a file of the toolchain, before
those of the project: the test writes only to a file of its project. -/
def natives (check : Check) : IO Unit := withTempDir fun tmp => do
  let root := (← IO.FS.realPath tmp) / "p"
  dims root
  IO.FS.writeFile (root / "lakefile.lean")
    (lakefile.replace "lean_lib Dimensions where" "lean_lib Dimensions where
  precompileModules := true")
  build root
  let file := root / "Client.lean"
  let make (f : System.FilePath) : IO (Engine × ProjectInfo) := do
    createSupervised (← permit .engine) f (interp := false)
  withEngine make file fun eng info => do
    let some lib := (info.setup?.map (·.plugins)).bind
        (·.find? (·.toString.startsWith s!"{root}/"))
      | throw (IO.userError "Lake gives the document no library of its project")
    eng.openDoc file client
    let ms ← settled eng
    check "native code: the numbers over a precompiled module" (shows "24" ms) s!"{ms}"
    touchNext root lib
    eng.restart
    let ms ← settled eng
    check "native code: a library that is written while Lake answers leaves no number"
      ((volumes ms).isEmpty && ms.any fun m => m.startsWith Embedded.cadRefused &&
        m.contains (lib.fileName.getD "")) s!"{ms}"
    eng.restart
    let ms ← settled eng
    check "native code: the next worker has the numbers again" (shows "24" ms) s!"{ms}"
  let text := DocumentIdentity.block 1
  IO.FS.writeFile file text
  withEngine make file fun eng _ => do
    eng.openDoc file text
    let first ← settled eng
    eng.update 1 client
    let ms ← settled eng
    check "native code: an import that needs another plugin needs another engine"
      (volumes first == ["6"] &&
        ms == #[s!"{Embedded.cadSetupNeeded}: Lake gives this file other plugins now"])
      s!"{first} {ms}"

/-- The answers that another rule stops as well: each of them alone lets no number through. Lake's
answer is given here in place of the question. -/
def answers (check : Check) : IO Unit := withTempDir fun tmp => do
  let root := (← IO.FS.realPath tmp) / "p"
  dims root
  build root
  let file := root / "Doc.lean"
  let built := root / ".lake" / "build" / "lib" / "lean"
  let sized := "open LeanKernel Solid\n#cad block (vec 0 0 0) (vec 2 3 4)\n"
  let listed : ImportSetup := { pathModules :=
    #[("Wrapper", built / "Wrapper.olean"), ("Dimensions", built / "Dimensions.olean")] }
  let cases : List (String × String × ImportAnswer × Option String) :=
    [("Lake lists each module", "import Wrapper\n", .current listed, none),
     ("an answer for a file of no project", "", .loose, some Embedded.cadSetupNeeded),
     ("a module that Lake does not list", "import Wrapper\n", .current {},
       some (Embedded.cadUntracked `Wrapper)),
     ("a module that is not found", "import Nowhere\n", .current {},
       some (Embedded.cadUntracked `Nowhere))]
  let bundled ← Bundled.offerFor none
  for (what, imports, answer, refusal) in cases do
    -- (the embedded engine imports a few times only)
    Embedded.importCount.set 0
    let text := "import CadView\n" ++ imports ++ sized
    IO.FS.writeFile file text
    let eng ← Embedded.create (← permit .engine) (searchPath := bundled.searchPathAfter #[built])
      (rooted := bundled.plugins) (options := (SetupScope.project "/p" 0 true).addTo {})
      (confirm := fun _ => return answer)
    try
      eng.openDoc file text
      let ms ← settled eng
      check s!"answers: {what}"
        (match refusal with
          | none => volumes ms == ["24"]
          | some why => ms == #[why]) s!"{ms}"
    finally eng.shutdown

/-- What a question before an import rests on: the settings are compared before Lake is asked, an
engine made while Lake refused its file stays without numbers, the records of builds are watched
behind a refused import, and the header in the editor is the one asked about. -/
def rules (check : Check) : IO Unit := eachKind fun kind make root => do
  let file := root / "Client.lean"
  -- other settings since the engine was made: no question to Lake
  let some ws ← engineWorkspace? file | throw (IO.userError "no workspace found")
  discard <| computeSearchPath (← permit .engine) ws file
  let header ← Lean.parseImports' client "Client.lean"
  let request : ImportRequest := { scope := (← scopeAt file).1, path := file, header }
  IO.FS.writeFile (root / "lakefile.lean") (lakefile ++ "\n-- another text\n")
  let n := (← runs root).size
  let answer ← confirmImport (← permit .engine) request
  check s!"{kind}: with other settings Lake is not asked"
    (answer matches .moved _ && (← runs root).size == n) s!"{repr answer}"
  IO.FS.writeFile (root / "lakefile.lean") lakefile
  -- a source changes and is not built: the import is refused, and a record of a build is watched
  build root
  withEngine make file fun eng _ => do
    eng.openDoc file client
    discard <| settled eng
    setHeight root 5
    eng.restart
    let ms ← settled eng
    let before ← eng.inputs .all
    let record := root / ".lake" / "build" / "lib" / "lean" / "Dimensions.trace"
    IO.FS.writeFile record ((← IO.FS.readFile record) ++ "\n")
    let after ← eng.inputs .all
    check s!"{kind}: behind a refused import the records of the builds are watched"
      (refused ms && before != .changed "Dimensions" && after == .changed "Dimensions")
      s!"{ms} {repr before} {repr after}"
  -- an engine made over a file that Lake refuses: a build does not give it numbers
  withEngine make file fun eng _ => do
    eng.openDoc file client
    discard <| settled eng
    build root
    eng.restart
    let ms ← settled eng
    check s!"{kind}: an engine made while Lake refused its file measures nothing after a build"
      (ms.size == 1 && ms.all (·.startsWith Embedded.cadSetupNeeded)) s!"{ms}"
  -- the file on disk imports a module that is not built, and the text in the editor does not
  setHeight root 4
  build root
  IO.FS.writeFile file "import Extra\n"
  let permit ← permit .engine
  let edited (f : System.FilePath) : IO (Engine × ProjectInfo) := do
    if kind == "embedded" then createEmbedded permit f (text? := some client)
    else createSupervised permit f (interp := false) (text? := some client)
  withEngine edited file fun eng _ => do
    eng.openDoc file client
    let ms ← settled eng
    check s!"{kind}: the header in the editor is the one that Lake is asked about"
      (shows "24" ms) s!"{ms}"

/-! ## 3. Compiled code -/

/-- The document of `computed`. The height of its block comes from `Wrapper`. -/
def outside : String := "import CadView\nimport Wrapper\nopen LeanKernel Solid\n\
  #cad block (vec 0 0 0) (vec 2 3 (Surd.ofRat (builtHeight : Rat)))\n"

/-- Gives `Dimensions` in the project of `computed` the height `n`, and builds the project. -/
def computeWith (root : System.FilePath) (n : Nat) : IO Unit := do
  IO.FS.writeFile (root / "Dimensions.lean") s!"module\npublic def height : Nat := {n}\n"
  build root

/-- A project at `root`, built with the height 4. Its `Wrapper` is a module of the module system
that runs another one while it is compiled, through a `meta import all`. After a change below the
other one, the Lake of the toolchain does not see that `Wrapper` is old, and keeps it. -/
def computed (root : System.FilePath) : IO Unit := do
  DocumentIdentity.project root
    #[("Dimensions", true), ("Parts", true), ("Wrapper", true), ("Client", true)]
    #[("Client.lean", outside), ("Outside.lean", outside),
      ("Parts.lean", "module\nimport Dimensions\npublic def partHeight : Nat := height\n"),
      ("Wrapper.lean", "module\npublic meta import Lean\nmeta import all Parts\n\
        def pick : Nat := by\n  first\n  | run_tac guard (partHeight == 4)\n    exact 4\n  \
        | exact 5\npublic def builtHeight : Nat := pick\n")]
  computeWith root 4

/-- The numbers over an old `Wrapper` are not shown: after a restart, in a new engine, and in one
that measured something else before. -/
def compiled (check : Check) : IO Unit := eachFolder fun kind make tmp => do
  let root := tmp / "p"
  computed root
  let file := root / "Outside.lean"
  withEngine make file fun eng _ => do
    eng.openDoc file outside
    let first ← settled eng
    computeWith root 5
    eng.restart
    let ms ← settled eng
    check s!"{kind}: a module that ran old code when it was compiled is not measured over"
      ([[], ["24"]].contains (volumes first) && (volumes ms).isEmpty &&
        ms.any Embedded.isCadRefusal) s!"{first} {ms}"
  withEngine make file fun eng _ => do
    eng.openDoc file outside
    let ms ← settled eng
    check s!"{kind}: nor in a new engine"
      ((volumes ms).isEmpty && ms.any Embedded.isCadRefusal) s!"{ms}"
  let text := DocumentIdentity.block 1
  IO.FS.writeFile file text
  withEngine make file fun eng _ => do
    eng.openDoc file text
    let first ← settled eng
    eng.update 1 outside
    let ms ← settled eng
    check s!"{kind}: nor when its import is typed in an engine that measured before"
      (volumes first == ["6"] && refused ms) s!"{first} {ms}"

/-! ## 4. A copy in the project -/

/-- A folder with the name of the library and a module in it is enough for a copy of the project's
own, and then the project does not get the library of the app. An engine keeps what it got when it
was made. When that is not what the project would get now, it measures nothing and the file needs a
new engine. The module behind the document is old all the time, and only the Lake of the app knows
it. -/
def copies (check : Check) : IO Unit := eachFolder fun kind make tmp => do
  let root := tmp / "p"
  computed root
  computeWith root 5
  let file := root / "Outside.lean"
  let own := root / "cadview"
  let engine (text : String) (act : Engine → Array String → IO Unit) : IO Unit := do
    IO.FS.writeFile file text
    withEngine make file fun eng _ => do
      eng.openDoc file text
      act eng (← settled eng)
  let needs (what : String) (ms : Array String) : Bool :=
    ms == #[s!"{Embedded.cadSetupNeeded}: the project {root} has {what} copy of \
      the CAD library now"]
  engine (DocumentIdentity.block 1) fun eng first => do
    IO.FS.createDir own
    eng.restart
    let empty ← settled eng
    check s!"{kind}: an empty folder with the library's name is no copy, and the engine measures"
      (volumes first == ["6"] && volumes empty == ["6"]) s!"{first} {empty}"
    IO.FS.writeFile (own / "Basic.lean") ""
    eng.update 1 outside
    let ms ← settled eng
    check s!"{kind}: an engine with the library measures nothing when the project has its own copy"
      (needs "its own" ms) s!"{ms}"
  engine outside fun eng first => do
    Ideil.Rt.IO.removeAll own
    eng.restart
    let ms ← settled eng
    check s!"{kind}: an engine without it does not get it when that copy is gone"
      ((volumes first).isEmpty && first.any (·.contains "unknown module prefix 'CadView'") &&
        needs "no" ms) s!"{first} {ms}"
  engine outside fun _ ms =>
    check s!"{kind}: the next engine has it, and the old module is not measured over"
      ((volumes ms).isEmpty && ms.any Embedded.isCadRefusal) s!"{ms}"

/-- A copy of the project's own that only the answer of Lake leads to: a dependency with folders of
its own for the sources and for the build. It is the one that the file imports, each time. -/
def hidden (check : Check) : IO Unit := eachFolder fun kind make tmp => do
  let root := tmp / "p"
  let text := "import CadView\n#eval own * 6\n"
  DocumentIdentity.project root #[("Doc", true)] #[("Doc.lean", text)]
  let config := root / "lakefile.toml"
  IO.FS.writeFile config
    ((← IO.FS.readFile config) ++ "[[require]]\nname = \"more\"\npath = \"more\"\n")
  IO.FS.createDirAll (root / "more" / "src")
  IO.FS.writeFile (root / "more" / "lakefile.toml")
    "name = \"more\"\nsrcDir = \"src\"\nbuildDir = \"out\"\n[[lean_lib]]\nname = \"CadView\"\n"
  IO.FS.writeFile (root / "more" / "src" / "CadView.lean") "def own : Nat := 7\n"
  build root #["more/CadView"]
  let file := root / "Doc.lean"
  withEngine make file fun eng _ => do
    eng.openDoc file text
    let first ← settled eng
    eng.restart
    let ms ← settled eng
    check s!"{kind}: a copy of the library that only Lake finds is the one that is imported"
      (first == #["42"] && ms == #["42"]) s!"{first} {ms}"

/-! ## 5. New files -/

/-- An engine of the kind `kind` for a file whose text in the editor is `text`, and not the one on
disk. The engine starts with the text of the tab, as the editor gives it. -/
def makeFor (kind text : String) (file : System.FilePath) : IO (Engine × ProjectInfo) := do
  let permit ← permit .engine
  if kind == "embedded" then createEmbedded permit file (text? := some text)
  else createSupervised permit file (interp := false) (text? := some text)

/-- The header is typed after the engine started. -/
def typed (check : Check) : IO Unit := eachKind fun kind _ root => do
  for (what, name, onDisk?) in [("a file that is not on disk", "New.lean", none),
      ("a file with another header on disk", "Client.lean", some "import Dimensions\n")] do
    let file := root / name
    if let some text := onDisk? then IO.FS.writeFile file text
    withEngine (makeFor kind (onDisk?.getD "")) file fun eng info => do
      eng.openDoc file (onDisk?.getD "")
      discard <| settled eng
      eng.update 1 client
      let ms ← settled eng
      check s!"{kind}: {what}: the header that is typed has its numbers before a save"
        (shows "24" ms) s!"{info.warning?} {ms}"

/-- The engine starts with a header that is not on disk, and an import is typed that is not
built. -/
def unsaved (check : Check) : IO Unit := eachKind fun kind _ root => do
  let file := root / "Other.lean"
  withEngine (makeFor kind client) file fun eng info => do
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

/-! ## 6. Other imports -/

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

/-- The check of a saved text runs beside the document (`Engine.verify`). With another header than
the document has, it would need an import of the library whose files nobody compares. It makes none,
and the document has its own numbers when it gets that text. -/
def beside (check : Check) : IO Unit := eachKind fun kind make root => do
  let file := root / "Client.lean"
  withEngine make file fun eng _ => do
    let text := DocumentIdentity.block 1
    eng.openDoc file text
    let first ← settled eng
    let before ← runs root
    let v ← eng.verify client .conLeche 60000
    check s!"{kind}: the check of a text with another header is no acceptance, and asks nothing"
      (volumes first == ["6"] && (← runs root) == before &&
        v.any fun v => v.outcome == .error && v.reason == Embedded.supersededReason)
      s!"{first} {repr (v.map fun v => (v.outcome, v.reason))} {before} {← runs root}"
    eng.update 1 client
    let ms ← settled eng
    check s!"{kind}: that text in the document has its own numbers, for which Lake was asked"
      (shows "24" ms && (← runs root) != before) s!"{ms} {before} {← runs root}"

/-- Lines of a `do` block that write the file `at` in `root`, and then wait until there is a file
`open`. -/
def gate (root : System.FilePath) : String :=
  let file (name : String) := (toString (root / name)).quote
  s!"  IO.FS.writeFile {file "at"} \"\"\n" ++
    s!"  while !(← System.FilePath.pathExists {file "open"}) do IO.sleep 20\n"

/-- `eng` checks the saved text `text`. The elaboration of that check, or the import before it, is
at the `gate` of `root` while `Dimensions` gets the height 5 and `change` happens. The verdict is no
acceptance, and the messages of the document are those that a restart gives. These have the new
volume, and the errors of a theorem `four` that holds only for the height 4. -/
def overtaken (check : Check) (what : String) (eng : Engine) (root : System.FilePath)
    (text : String) (change : IO Unit) : IO Unit := do
  let verdict ← IO.asTask (prio := .dedicated) (eng.verify text .conLeche 60000)
  waitUntil (root / "at").pathExists 60000
  setHeight root 5
  build root
  change
  IO.FS.writeFile (root / "open") ""
  -- (a worker that ends at the restart gives an error, which is no acceptance either)
  let v := (← IO.wait verdict).toOption.join
  let ms ← settled eng
  check s!"the check of a saved text over the import before accepts nothing: {what}"
    (!v.any (·.outcome == .accepted)) s!"{repr (v.map fun v => (v.outcome, v.reason))}"
  eng.restart
  let new ← settled eng
  check s!"the document has the messages of its own import: {what}"
    (ms == new && shows "30" new && 2 < new.size) s!"{ms} {new}"

/-- The engine starts anew while the check of the saved text goes on over the import before. -/
def outlived (check : Check) : IO Unit := eachKind fun kind make root => do
  let file := root / "Client.lean"
  let text := client ++ "theorem four : height = 4 := rfl\n" ++
    "#eval show IO Unit from do\n" ++ gate root
  let saved := text ++ "-- saved\n"
  IO.FS.writeFile (root / "open") ""
  withEngine make file fun eng _ => do
    eng.openDoc file text
    let first ← settled eng
    check s!"{kind}: the volume first, and no error" (shows "24" first && first.size == 2)
      s!"{first}"
    -- (an edit, so the check of the saved text does not take the run of the document)
    eng.update 1 saved
    discard <| settled eng
    for name in ["open", "at"] do IO.FS.removeFile (root / name)
    overtaken check s!"{kind}, a restart" eng root saved eng.restart

/-- The header is typed, saved, edited and set back while the first import of the library goes on.
The check of the saved text is over that import, and the document over a later one. -/
def undone (check : Check) : IO Unit := eachKind fun kind make root => do
  let file := root / "Client.lean"
  -- (a process runs the initializers of a module one time, so only the first import waits)
  IO.FS.writeFile (root / "lakefile.lean") (lakefile ++ "\nlean_lib Gate\n")
  IO.FS.writeFile (root / "Gate.lean") ("initialize\n" ++ gate root)
  build root #["Wrapper", "Gate"]
  let text (top : String) := client top ++ "theorem four : height = 4 := rfl\n"
  let saved := text "import Gate\n"
  withEngine make file fun eng _ => do
    eng.openDoc file "def small : Nat := 1\n"
    discard <| settled eng
    eng.update 1 saved
    waitUntil (root / "at").pathExists 60000
    overtaken check s!"{kind}, an edit of the header and its undo" eng root saved do
      eng.update 2 (text "")
      eng.update 3 saved

/-! ## 7. The end of a question -/

section Limits

variable {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e) (ws : Workspace)
  (file : System.FilePath)

/-! Each lookup of a file that a CAD result waits for has the limit `lookupLimitMs`: the lookup
before an engine starts, the one behind it, and the question before an import. The two sides are
compared as written, so that another default is told at once. -/

example : computeFull p ws file = computeFull p ws file lookupLimitMs := by with_reducible rfl
example : computeSearchPath p ws file = computeSearchPath p ws file lookupLimitMs := by
  with_reducible rfl
example : searchPath p ws file = searchPath p ws file lookupLimitMs := by with_reducible rfl
example : startSetup p ws file = startSetup p ws file lookupLimitMs := by with_reducible rfl
example : checkFile p ws file = checkFile p ws file lookupLimitMs := by with_reducible rfl
example : behindLimitMs true = lookupLimitMs := rfl
example (engine : Ideil.Rt.Permit .engine) (req : ImportRequest) :
    confirmImport engine req = confirmImport engine req lookupLimitMs := by with_reducible rfl

end Limits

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
  check "limit: a question without an answer in time is refused, with the reason and a way on"
    (match late with
      | .refused why => isLookupTimeout why && why.endsWith "Restart Engine asks Lake again"
      | _ => false) s!"{repr late}"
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

/-- Holds the run of Lake after the first `n` for more than half a minute, as with all of Mathlib on
a busy machine. Then it lets Lake answer. -/
def holdLake (root : System.FilePath) (n : Nat) : IO Unit := do
  discard <| nextRun root n
  IO.sleep 31000
  IO.FS.removeFile (root / "pause")

/-- Two answers of Lake take long: the one that the engine is made with, and the one before an
import. -/
def slow (check : Check) : IO Unit := eachKind fun kind make root => do
  let file := root / "Client.lean"
  let n := (← runs root).size
  IO.FS.writeFile (root / "pause") ""
  let held ← IO.asTask (prio := .dedicated) (holdLake root n)
  withEngine make file fun eng _ => do
    IO.ofExcept (← IO.wait held)
    eng.openDoc file client
    let ms ← settled eng
    check s!"slow: {kind}: the numbers, when the first answer of Lake takes long" (shows "24" ms)
      s!"{ms}"
    let n := (← runs root).size
    IO.FS.writeFile (root / "pause") ""
    eng.restart
    holdLake root n
    let ms ← settled eng
    check s!"slow: {kind}: the numbers, when the answer before an import takes long" (shows "24" ms)
      s!"{ms}"

/-- The answer that the marks of a file with the CAD library wait for takes long. Lake is asked for
it behind the engine (`ProjectInfo.recheck`), so the check needs no engine. -/
def behind (check : Check) : IO Unit := withTempDir fun tmp => do
  let root := (← IO.FS.realPath tmp) / "p"
  dims root
  build root
  let file := root / "Client.lean"
  let some ws ← engineWorkspace? file | throw (IO.userError "no workspace found")
  let permit ← permit .engine
  let setup ← searchPath permit ws file (cad := true)
  check "behind: Lake answers for the file" setup.warning?.isNone s!"{setup.warning?}"
  let n := (← runs root).size
  IO.FS.writeFile (root / "pause") ""
  let info ← ({ ws? := some ws, setup? := some setup } : ProjectInfo).recheck permit file
  let some answer := info.check? | throw (IO.userError "Lake was not asked")
  holdLake root n
  let late ← IO.ofExcept (← IO.wait answer)
  check "behind: the marks have Lake's answer, when it takes long"
    (late.warning?.isNone && late.source == "setup-file") s!"{late.source}: {late.warning?}"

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
          -- (an import that went on would show its numbers later, when the engine is idle again)
          discard <| eng.waitIdle 10000
          let ms := (← eng.diagnostics).map (·.message)
          check s!"{kind}: and nothing of the file is measured" (volumes ms == []) s!"{ms}"
        finally eng.shutdown

/-! ## 8. The editor -/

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
    (ask #["volume 24, exact, not proved"] saved one none false == .none) ""
  check "retry: an edit below the header is the same state"
    ((EngineBridge.ImportState.of 1 #["import A", "def y := 2"]).same one && !edited.same one) ""

/-- An editor with the document of a project. The checks run it round by round. -/
structure Editing where
  /-- The project. -/
  root : System.FilePath
  /-- The state of the editor. -/
  state : IO.Ref State
  /-- The functions that the editor calls for its engine. -/
  hooks : Hooks
  /-- Rounds until the messages are right, and a check of them. -/
  reach : Way
  /-- Rounds in which nothing happens, and a check that Lake is not asked again. -/
  stays : String → IO Unit

/-- Lake refused an import, and there is no number. -/
def refuses (ms : Array String) : Bool := (volumes ms).isEmpty && ms.any Embedded.isCadRefusal

/-- `act` in the editor with the document of a new project, for each engine. The modules `mods` are
built before. -/
def editing (check : Check) (mods : Array String) (act : Editing → IO Unit) : IO Unit := do
  for (kind, name) in [(EngineKind.embedded, "embedded"), (.supervised, "supervised")] do
    withTempDir fun tmp => do
      let root := (← IO.FS.realPath tmp) / "p"
      dims root
      build root mods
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
      let reach : Way := fun what ok => do
        waitUntil (do round; return ok (← shown)) 90000
        let ms ← shown
        check s!"{name}: {what}" (ok ms) s!"{ms} | {(← state.get).message}"
      let stays (what : String) : IO Unit := do
        let idle : IO Bool := return (← state.get).engineLabel.contains EngineBridge.idleMark
        -- (the file's own question to Lake runs behind the engine and can end after the messages)
        waitUntil (do round; idle) 90000
        let before ← runs root
        for _ in [0:160] do
          round
          IO.sleep 25
        check s!"{name}: {what}: Lake is not asked again before something changes"
          ((← idle) && refuses (← shown) && (← runs root) == before)
          s!"{before} {← runs root} {← shown} | {(← state.get).engineLabel}"
      hooks.onOpen (← state.get)
      try
        act { root, state, hooks, reach, stays }
        check s!"{name}: numbers of two builds were never shown together" (← mixed.get).isEmpty
          s!"{← mixed.get}"
      finally hooks.onQuit

/-- What the editor shows of the document while its project is built, in one step and in two. -/
def editor (check : Check) : IO Unit :=
  -- (the first run of Lake in a project writes its manifest, which is one of its settings)
  editing check #["Extra"] fun { root, reach, stays, .. } => do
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

/-- What the editor shows while a source alone changes and the header is edited, and when the source
is as before. -/
def editorUnbuilt (check : Check) : IO Unit :=
  editing check #["Wrapper"] fun { root, state, hooks, reach, stays } => do
    reach "a project that is built has its numbers" (shows "24")
    setHeight root 5
    state.modify fun s => (update s (.key .enter)).1
    hooks.onDocChanged (← state.get)
    reach "an edit of the header over a changed source leaves no number" refuses
    stays "a changed source"
    setHeight root 4
    state.modify (·.wantInputs)
    reach "the old source is back: the next save or return to the window shows the numbers"
      (shows "24")

/-! ## 9. The CAD view -/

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

/-- The answer for the scene of the first solid of `s`. -/
def sceneOf (s : CadWorker.Session) : IO (Except String CadWorker.Answer) := do
  match ← s.solids with
  | .error e => return .error e
  | .ok (_, solids) =>
    let some c := solids[0]? | return .error "no solid"
    s.fetch (.scene c.decl CadWorker.sceneDivisions)

/-- The height of the scene `r`, or the reason why there is none. -/
def heightOf (r : Except String CadWorker.Answer) : Except String Float := do
  return (← (← r).scene).box.hi.z

/-- `heightOf` as the detail of a check. -/
def said (r : Except String CadWorker.Answer) : String :=
  match heightOf r with
  | .ok z => s!"height {z}"
  | .error e => e

/-- The reason why there is no scene has the text `why`. -/
def without (why : String) (r : Except String CadWorker.Answer) : Bool :=
  match r with
  | .ok _ => false
  | .error e => e.contains why

/-- `act` with the session of the CAD view for `text` as the text of `file`. -/
def withSession (tmp file : System.FilePath) (text : String) (act : CadWorker.Session → IO Unit) :
    IO Unit := do
  discard <| CadWorker.hold (tmp / "scenes")
  let s ← CadWorker.Session.openFor file 0 text none fun _ => permit .engine
  try act s
  finally
    s.close
    CadWorker.closeAll

/-- A copy of the library in the project (`copies`), while the worker of the CAD view runs. -/
def viewCopies (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "p"
  computed root
  computeWith root 5
  let file := root / "Outside.lean"
  let own := root / "cadview"
  withSession tmp file (DocumentIdentity.block 1) fun s => do
    let first ← sceneOf s
    IO.FS.createDir own
    s.update 1 (DocumentIdentity.block 2) none
    let empty ← sceneOf s
    check "view: an empty folder with the library's name is no copy, and the scene is there"
      ((heightOf empty).toOption == some 2) (said empty)
    IO.FS.writeFile (own / "Basic.lean") ""
    s.update 2 outside none
    let copy ← sceneOf s
    check "view: it has no scene when the project has its own copy of the library, and says so"
      ((heightOf first).toOption == some 1 && without "this project has its own CadView" copy)
      s!"{said first}; {said copy}"
    Ideil.Rt.IO.removeAll own
    check "view: a save is a reason to ask again when that copy is gone" (← s.stale? true) ""
    let old ← sceneOf s
    check "view: then the old module behind the document is refused"
      ((heightOf old).toOption.isNone && !without "its own CadView" old) (said old)

/-- The CAD view's own worker, through the session that the view uses. -/
def view (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "p"
  dims root
  build root
  let file := root / "Client.lean"
  withSession tmp file client fun s => do
    let scene := sceneOf s
    let shows (r : Except String CadWorker.Answer) (z : Float) : Bool :=
      (heightOf r).toOption == some z
    let current (r : Except String CadWorker.Answer) : IO Bool :=
      match r with
      | .ok a => s.isCurrent a
      | .error _ => return false
    let first ← scene
    check "view: the scene of the project" (shows first 4 && (← current first)) (said first)
    check "view: with nothing changed, there is no reason to ask again"
      (!(← s.stale? false) && !(← s.stale? true)) ""
    setHeight root 5
    s.update 1 (client "\n") none
    let stale ← scene
    check "view: over a changed source it has no scene, and gives the reason"
      (match stale with | .error e => Embedded.isCadRefusal e | .ok _ => false) (said stale)
    check "view: the scene before the change is not current" (!(← current first)) ""
    check "view: after the refusal, a save is a reason to ask again, and time is none"
      (!(← s.stale? false) && (← s.stale? true)) ""
    let n := (← runs root).size
    let again ← scene
    check "view: the next request asks Lake again, and has none"
      (again matches .error _ && (← runs root).size > n) (said again)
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
    let gone ← scene
    check "view: then it has no scene, and the reason names the dependency"
      (match gone with
        | .error e => e.startsWith Embedded.cadSetupNeeded && (e.splitOn "(more)").length == 2
        | .ok _ => false) (said gone)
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

/-- Every check. -/
def run (check : Check) : IO Unit := do
  runParts decl_name% check [
    ("old", old), ("rebuilt", rebuilt),
    ("meanwhile", meanwhile false [none, some "olean", none]),
    ("meanwhile, module 1", meanwhile true [some "olean.server", some "olean.private", none]),
    ("meanwhile, module 2", meanwhile true [some "ir.sig", some "ir", none]),
    ("setups", setups), ("answers", answers), ("rules", rules), ("natives", natives),
    ("slow", slow), ("behind", behind), ("compiled", compiled), ("copies", copies),
    ("hidden", hidden), ("typed", typed), ("unsaved", unsaved), ("quiet", quiet),
    ("beside", beside), ("outlived", outlived), ("undone", undone), ("closed", closed),
    ("untrusted", untrusted), ("editor", editor), ("editor, unbuilt", editorUnbuilt)]
  died check
  compared check
  limit check
  retries check
  view check
  viewCopies check

end LeanTests.FreshImports
