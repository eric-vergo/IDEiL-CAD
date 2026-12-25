/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Project.Document
import Ideil.Project.Engines
import Ideil.Project.Trust
import Ideil.UI.EngineBridge
import LeanTests.Support.Check
import LeanTests.Support.TempDir
import LeanTests.Support.Permits
import Ideil.UI.Panel

/-!
# The Lake lookup reused across the files of a project

Run from `LeanTests/Engine.lean`'s `main` (`ideil-engine-test`):

1. **The record** (`record`): its key (the workspace root), its invalidation by each watched
   file (`lakefile.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`: created,
   changed or removed), a file outside the project or a precompiled project not served from it,
   the merge of a late per-file answer, `lateVerdict`, `parseEnvDump`, `lakefilePrecompiles`;
   a project whose files Lake answers with build products in its artifact cache (or whose
   lakefile turns that cache on, `lakefileCaches`) serves no file from its record, and the second
   file of such a project starts from its own lookup (`cacheSecond`). An answer that names files of
   that cache, or whose files are gone, is not used a second time (`keptAnswers`).
2. **The fast start** (`fastStart`), with a logging stand-in `lake` (`Setup.lakeOverride`, the
   seam the product's own toolchain lookup leaves for tests) whose `setup-file` waits for a
   release file: the first file of a project pays the lookup and fills the record; a second
   file's supervised engine is created while its `setup-file` is still held, and that
   `setup-file` still runs (behind, at utility class) and its answer is cached; a running
   engine pointed at a third file judges that file's own answer (`ProjectInfo.recheck`).
3. **The restart** (`restart`, `restartCheck`): a second file that imports a module only its own
   answer names; the bridge starts its engine from the record, the diagnostics first say the module
   is missing, and once the held `setup-file` answers the engine is restarted once, the message
   line says why, and the diagnostics end clean. With the on-save checker on, the check made before
   the restart is not left shown (`check: -` again) and a new one runs on the new engine.
4. **An edited header** (`headerEdited`): the question for the header before an edit ends when the
   text of the edit goes to the engine. The file is not reported as checked before Lake answered for
   the new header. **An answer from before the import** (`askedAfterImport`): Lake is asked again
   after each import, and only that answer counts.
5. **The number of an import** (`importNumbers`), to which that question is bound. **The list of its
   files** (`listedLate`) is made one time, by the import, also when the check is over first.
6. **Trust** (`trust`): in restricted mode the bridge runs no `lake` and leaves no record.
7. **The number of questions** (`Project.LakeTurns`): which question has the next turn (`turns`); an
   engine that takes long to list its imports makes no new question (`slowList`); a header without
   imports and a tab that is opened again get their answer (`brokenHeader`, `openedAgain`); under
   edits, saves, restarts and tab changes over a slow Lake, a document has one Lake and the app two,
   as the table of processes shows, and none is left after the tabs are closed or a question
   reached its limit (`manyQuestions`, `questionLimit`). A question before the start of an engine
   ends with **Restart Engine**, and when another tab is shown (`silentLake`).
-/

namespace LeanTests.LakeReuse

open LeanTests.Support (Check withTempDir)
open Ideil.Project Ideil.UI

/-- `ws` for a project rooted at `root` with a TOML lakefile and IDEiL's toolchain. -/
def wsAt (root : System.FilePath) : Workspace :=
  { root, lakefile := root / "lakefile.toml", name := "p", toolchain? := some ideilToolchain }

/-- A project at `root`: `lakefile.toml`, `lean-toolchain`, and `files` (name, text). -/
def project (root : System.FilePath) (files : Array (String × String)) : IO Unit := do
  IO.FS.createDirAll root
  IO.FS.writeFile (root / "lakefile.toml") "name = \"p\"\n"
  IO.FS.writeFile (root / "lean-toolchain") s!"{ideilToolchain}\n"
  for (n, t) in files do IO.FS.writeFile (root / n) t

/-- Paths from strings. -/
def fps (ss : Array String) : Array System.FilePath := ss.map (⟨·⟩)

/-- A record for `ws` with the current stamps. -/
def recordFor (ws : Workspace) (precompiled := false) : IO ProjectRecord := do
  return { root := ws.root, realRoot := ws.realRoot, stamp := ← stampOf ws.root,
           leanPath := fps #["/l/a"], srcPath := #[], precompiled }

/-! ## 1. The record -/

/-- Key, invalidation, serving, merge, verdicts and the parsers. -/
def record (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let a := tmp / "a"
  let b := tmp / "b"
  project a #[]
  project b #[]
  let wa := wsAt a
  let wb := wsAt b
  putRecord (← recordFor wa)
  check "record: kept per workspace root, not given to another root"
    ((← record? wa).isSome && (← record? wb).isNone) ""
  -- each watched file, changed, created or removed, invalidates
  let changes : Array (String × (System.FilePath → IO Unit)) := #[
    ("lakefile.toml changed", fun r => IO.FS.writeFile (r / "lakefile.toml") "name = \"q\"\n"),
    ("lakefile.lean created", fun r => IO.FS.writeFile (r / "lakefile.lean") "import Lake\n"),
    ("lake-manifest.json created", fun r => IO.FS.writeFile (r / "lake-manifest.json") "{}"),
    ("lake-manifest.json changed", fun r =>
      IO.FS.writeFile (r / "lake-manifest.json") "{\"packages\": []}"),
    ("package-overrides.json created", fun r => do
      IO.FS.createDirAll (r / ".lake")
      IO.FS.writeFile (overridesFile r) "{}"),
    ("package-overrides.json changed", fun r =>
      IO.FS.writeFile (overridesFile r) "{\"packages\": []}"),
    ("package-overrides.json removed", fun r => IO.FS.removeFile (overridesFile r)),
    ("lean-toolchain changed", fun r =>
      IO.FS.writeFile (r / "lean-toolchain") s!"{ideilToolchain}\n\n"),
    ("lean-toolchain removed", fun r => IO.FS.removeFile (r / "lean-toolchain"))]
  for (what, act) in changes do
    putRecord (← recordFor wa)
    let before := (← record? wa).isSome
    act a
    check s!"record: invalidated when {what}" (before && (← record? wa).isNone) ""
  check "record: watched files are the root's lakefiles, manifest and toolchain file"
    ((watchedFiles a).map (·.fileName.getD "") ==
      #["lakefile.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"]) ""
  -- serving
  let r ← recordFor wb
  check "record: serves a file of its project"
    (r.serves wb.root r.stamp (b / "Sub" / "F.lean")) ""
  check "record: a file outside the project is not served"
    (!r.serves wb.root r.stamp (tmp / "elsewhere" / "F.lean") &&
     !r.serves wa.root r.stamp (a / "F.lean")) ""
  check "record: a precompiled project serves no file"
    (!({ r with precompiled := true }).serves wb.root r.stamp (b / "F.lean")) ""
  check "record: another stamp serves no file"
    (!r.serves wb.root #[{ path := "x", stamp := none, text := 0 }] (b / "F.lean")) ""
  check "record: the fast setup is the project-wide path, no libraries"
    (r.setup.searchPath == fps #["/l/a"] && r.setup.dynlibs.isEmpty &&
      r.setup.source == "project") ""
  -- the merge of a late per-file answer
  let late : SetupResult := { searchPath := (fps #["/l/a", "/l/b"]) }
  let m := r.merge late
  check "merge: new roots are added once, no libraries keeps it fast"
    (m.leanPath == (fps #["/l/a", "/l/b"]) && !m.precompiled) s!"{m.leanPath}"
  check "merge: an answer with libraries marks the project precompiled"
    ((r.merge { late with dynlibs := (fps #["/l/x.dylib"]) }).precompiled) ""
  check "merge: an answer with plugins marks the project precompiled"
    ((r.merge { late with plugins := fps #["/l/p.dylib"] }).precompiled) ""
  check "merge: an answer with a warning changes nothing"
    (r.merge { late with warning? := some notBuiltWarning } == r) ""
  -- Lake's artifact cache: a later file cannot start from a setup that names none of its files
  let arts : SetupResult :=
    { late with importArts := #[("A", #[fps #["/cache/artifacts/a1.olean"]])] }
  let rc := r.merge arts
  check "merge: an answer with build products in Lake's artifact cache marks the project; a \
      record so marked serves no file, for any engine"
    (rc.cacheArts && !r.cacheArts &&
     !rc.serves wb.root r.stamp (b / "F.lean") &&
     !rc.serves wb.root r.stamp (b / "F.lean") (servePrecompiled := true)) ""
  check "record: a lakefile that turns the artifact cache on marks the project"
    (lakefileCaches "name = \"p\"\nenableArtifactCache = true\n" &&
     lakefileCaches "package p where\n  enableArtifactCache := true\n" &&
     !lakefileCaches "name = \"p\"\n# enableArtifactCache = true\n" &&
     !lakefileCaches "enableArtifactCache = false\n" &&
     !lakefileCaches "name = \"p\"\n") ""
  check "record: the values that turn the artifact cache on are those of Lake"
    (["1", "true", "TRUE", "yes", "Y", "on", "t"].all envOn &&
     !["", "0", "false", "no", "off", "2"].any envOn) ""
  -- verdicts
  let started : SetupResult := { searchPath := (fps #["/l/a", "/l/b"]) }
  check "verdict: the same roots, no library: nothing"
    (lateVerdict started { searchPath := (fps #["/l/b"]) } == .same) ""
  check "verdict: imports not built: the warning"
    (lateVerdict started { warning? := some notBuiltWarning } == .warn notBuiltWarning) ""
  check "verdict: another root: restart"
    (lateVerdict started { searchPath := (fps #["/l/c"]) } == .restart (restartReason 1 0)) ""
  check "verdict: a precompiled library: restart"
    (lateVerdict started { searchPath := (fps #["/l/a"]), dynlibs := (fps #["/l/x.dylib"]) } ==
      .restart (restartReason 0 1)) ""
  check "verdict: the reason names what was missing"
    (restartReason 2 1 ==
      "engine restarted: this file needs 2 .olean folders, 1 precompiled library its quick \
        start did not have") (restartReason 2 1)
  -- parsers
  let sf := "{\"dynlibs\": [], \"plugins\": [{\"path\": \"/p/lib/libV.dylib\"}], \
    \"importArts\": {\"A.B\": [[\"/p/lib/lean/A/B.olean\"]]}}"
  check "parseSetupFile: Lake 5's plugins, and the roots"
    ((parseSetupFile sf).toOption.map (fun r => (r.plugins, r.searchPath)) ==
      some (fps #["/p/lib/libV.dylib"], fps #["/p/lib/lean"])) ""
  -- Lake's artifact cache: a module whose `.olean` is not at its module's path gives no root and
  -- is kept with its files; a setup with other files of the cache is another build
  let sfc := "{\"importArts\": {\"A.B\": [[\"/p/lib/lean/A/B.olean\"]], \
    \"C\": [[\"/k/artifacts/0123.olean\", \"/k/artifacts/4567.olean.server\"], \
    [\"/k/artifacts/89ab.ir.sig\"]]}}"
  let cached := parseSetupFile sfc
  check "parseSetupFile: a module of Lake's artifact cache gives no root and is kept with its files"
    ((cached.toOption.map (fun r => (r.searchPath, r.importArts))) ==
      some (fps #["/p/lib/lean"], #[("C", #[fps #["/k/artifacts/0123.olean",
        "/k/artifacts/4567.olean.server"], fps #["/k/artifacts/89ab.ir.sig"]])])) s!"{repr cached}"
  check "parseSetupFile: a module whose olean is at its path under a root is not kept"
    (Ideil.Engine.SrcPath.atModulePath `A.B "/p/lib/lean/A/B.olean" &&
     !Ideil.Engine.SrcPath.atModulePath `A.B "/p/lib/lean/XA/B.olean" &&
     !Ideil.Engine.SrcPath.atModulePath `C "/k/artifacts/0123.olean") ""
  let artsOf (h : String) : SetupResult :=
    { searchPath := fps #["/l/a"], importArts := #[("C", #[fps #[s!"/k/{h}.olean"]])] }
  check "verdict: other files of Lake's artifact cache: restart, and the reason says so"
    (lateVerdict (artsOf "01") (artsOf "01") == .same &&
     lateVerdict (artsOf "01") (artsOf "02") == .restart (restartReason 0 0 (arts := true)) &&
     restartReason 0 0 (arts := true) ==
       "engine restarted: this file's compiled files differ from its quick start's")
    (restartReason 0 0 (arts := true))
  let lines := Ideil.Engine.Worker.importArtsLines
    ((List.range 300).toArray.map fun i => (s!"M{i}", #[fps #[s!"/k/{i}.olean"]]))
  let back := Ideil.Engine.Worker.readImportArts lines
  check "worker: the build products of the artifact cache go in lines of 256 modules and come \
      back whole"
    (lines.size == 2 && (back.toOption.map (·.size)) == some 300 &&
     ((back.toOption.bind (·.find? `M299)).bind (·.olean?)) == some "/k/299.olean") ""
  let sys : System.FilePath := "/tc/lib/lean"
  check "parseEnvDump: LEAN_PATH without the toolchain's, and LEAN_SRC_PATH"
    ((← parseEnvDump "HOME=/h\nLEAN_PATH=/p/a:/tc/lib/lean:/p/b\nLEAN_SRC_PATH=/p/s\n" sys) ==
      some ((fps #["/p/a", "/p/b"]), (fps #["/p/s"]))) ""
  check "parseEnvDump: LEAN_PATH without the library of the toolchain that Lake is of"
    ((← parseEnvDump "LEAN_SYSROOT=/rc\nLEAN_PATH=/p/a:/rc/lib/lean:/tc/lib/lean\n" sys) ==
      some ((fps #["/p/a"]), #[])) ""
  -- a link leads to the toolchain, and Lake names the library by its physical path
  withTempDir fun tmp => do
    let tmp ← IO.FS.realPath tmp
    IO.FS.createDirAll (tmp / "disk" / "tc" / "lib" / "lean")
    let r ← IO.Process.output { cmd := "/bin/ln", args := #["-s", (tmp / "disk" / "tc").toString,
      (tmp / "tc").toString] }
    -- a build folder that is itself a link into the toolchain stays a folder of the project
    let own := tmp / "own"
    let r2 ← IO.Process.output { cmd := "/bin/ln", args := #["-s",
      (tmp / "disk" / "tc" / "lib" / "lean").toString, own.toString] }
    let got ← parseEnvDump
      s!"LEAN_SYSROOT={tmp}/tc\nLEAN_PATH=/p/a:{own}:{tmp}/disk/tc/lib/lean:{tmp}/tc/lib/lean\n"
      (tmp / "tc" / "lib" / "lean")
    check "parseEnvDump: LEAN_PATH without the toolchain's, when a link leads to the toolchain, \
        and with a folder of the project that is a link into it"
      (r.exitCode == 0 && r2.exitCode == 0 && got == some (fps #["/p/a", own.toString], #[]))
      s!"{repr got}"
  check "parseEnvDump: no LEAN_PATH: none" ((← parseEnvDump "HOME=/h\n" sys) == none) ""
  check "lakefilePrecompiles: on, off, commented, extern_lib"
    (lakefilePrecompiles "package x where\n  precompileModules := true\n" &&
     !lakefilePrecompiles "precompileModules = false # We would like true\n" &&
     !lakefilePrecompiles "-- precompileModules := true\n# precompileModules = true\n" &&
     lakefilePrecompiles "extern_lib libfoo pkg := do\n") ""
  invalidate wa.root
  invalidate wb.root

/-! ## The stand-in `lake` -/

/-- A logging stand-in `lake` in `dir`. With `dir/publish`, an `env` run without a manifest writes
one, logs `publish` and returns different paths. Other runs append `start …` and `end …` lines to
`dir/lake.log`; `env printenv` prints `LEAN_PATH` (`leanPath` and the toolchain's `lib/lean`) and
`LEAN_SRC_PATH`, and turns each `dir/hold-<name>` into `dir/release-<name>` after its `start env`
line (a file held until a `lake env` has started); `setup-file F` waits (at most 20 s) for
`dir/release-<name of F>`, then prints
`dir/answer-<name>` (else an answer with no imports), or, when `dir/unbuilt-<name>` exists, prints
that file to its error output and exits 3 as Lake does for imports that are not built. A question
with a header of its own (`setup-file F HEADER`) has the name `F-header` in all of this when
`dir/name-headers` exists. Returns its path. -/
def standIn (dir : System.FilePath) (leanPath : Array System.FilePath) : IO System.FilePath := do
  let sysLib := (← Ideil.Rt.sysroot) / "lib" / "lean"
  let lp := ":".intercalate ((leanPath.push sysLib).map (·.toString)).toList
  let log := dir / "lake.log"
  let lake := dir / "lake"
  IO.FS.writeFile lake s!"#!/bin/sh
case \"$1 $2\" in
  'env printenv')
    if [ -f '{dir}/publish' ] && [ ! -e lake-manifest.json ]; then
      echo 'publish' >> '{log}'
      echo '\{\"packages\":[]}' > lake-manifest.json
      printf 'LEAN_PATH={dir}/early\\nLEAN_SRC_PATH={dir}/early\\n'
      exit 0
    fi
    echo 'start env' >> '{log}'
    for h in '{dir}'/hold-*; do [ -e \"$h\" ] && mv \"$h\" \"{dir}/release-$\{h##*/hold-}\"; done
    printf 'HOME=/h\\nLEAN_PATH={lp}\\nLEAN_SRC_PATH={dir}\\n'
    echo 'end env' >> '{log}' ;;
  '--no-build setup-file')
    f=$(basename \"$3\")
    [ -n \"$4\" ] && [ -e '{dir}/name-headers' ] && f=\"$f-header\"
    echo \"start setup-file $f\" >> '{log}'
    i=0
    while [ ! -e \"{dir}/release-$f\" ] && [ $i -lt 400 ]; do sleep 0.05; i=$((i+1)); done
    if [ -e \"{dir}/unbuilt-$f\" ]; then
      cat \"{dir}/unbuilt-$f\" >&2
      echo \"end setup-file $f\" >> '{log}'
      exit 3
    fi
    if [ -e \"{dir}/answer-$f\" ]; then cat \"{dir}/answer-$f\"
    else echo '\{\"importArts\": \{}, \"dynlibs\": []}'; fi
    echo \"end setup-file $f\" >> '{log}' ;;
  *) echo \"other $*\" >> '{log}'; exit 1 ;;
esac
"
  discard <| Ideil.Rt.IO.runUngated { cmd := "chmod", args := #["+x", lake.toString] }
  IO.FS.writeFile log ""
  return lake

/-- The stand-in's log lines. -/
def logLines (dir : System.FilePath) : IO (Array String) := do
  let t ← try IO.FS.readFile (dir / "lake.log") catch _ => pure ""
  return ((t.splitOn "\n").filter (!·.isEmpty)).toArray

/-- Append `line` to the stand-in's log (the test's own events, between Lake's). -/
def logEvent (dir : System.FilePath) (line : String) : IO Unit := do
  let h ← IO.FS.Handle.mk (dir / "lake.log") .append
  h.putStrLn line

/-- Wait (at most `ms`) until `p` holds; the caller reads the state afterwards. -/
def waitUntil (p : IO Bool) (ms : Nat := 20000) : IO Unit :=
  LeanTests.Support.waitUntil p ms (stepMs := 25)

/-- Run `f` with the stand-in as `lake`, restoring the seam afterwards. -/
def withLake {α : Type} (lake : System.FilePath) (f : IO α) : IO α := do
  lakeOverride.set (some lake)
  try f finally lakeOverride.set none

/-- The index of the first line equal to `l` (the log's size when there is none). -/
def idx (ls : Array String) (l : String) : Nat := (ls.findIdx? (· == l)).getD ls.size

/-! ## 2. The fast start -/

/-- The command that writes the first manifest reports other paths. Neither the cache nor
the project record may use them. A second open of the file starts no command. -/
private def publishedPaths (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let ws := wsAt (tmp / "proj")
  let file := ws.root / "A.lean"
  let lib := tmp / "lib"
  IO.FS.createDirAll lib
  project ws.root #[("A.lean", "def a := 1\n")]
  let lake ← standIn tmp #[lib]
  withLake lake do
    IO.FS.writeFile (tmp / "publish") ""
    IO.FS.writeFile (tmp / "release-A.lean") ""
    let p ← LeanTests.Support.permit .engine
    let first ← searchPath p ws file
    let calls ← logLines tmp
    let (again, quick) ← startSetup p ws file
    let rec? ← record? ws
    check "first manifest: one writer, then both lookups and no launch before the next engine"
      (calls.size == 5 && calls[0]? == some "publish" && calls.contains "start env" &&
       calls.contains "start setup-file A.lean" && (← logLines tmp) == calls) s!"{calls}"
    check "first manifest: the file and the project record use the confirmed environment"
      (first.warning?.isNone && { first with source := "cached" } == again && quick &&
       first.srcPath == #[tmp] &&
       rec?.any (fun r => r.leanPath == #[lib] && r.srcPath == #[tmp] && r.stamp == first.stamp))
      s!"{repr first} {repr rec?}"
  invalidate ws.root

/-- First file: the full lookup fills the record; second file: its engine before its
`setup-file` returns, which still runs; third file through `recheck`. -/
def fastStart (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "proj"
  let lib := tmp / "lib"
  IO.FS.createDirAll lib
  project root #[("A.lean", "def a := 1\n"), ("B.lean", "def b := 2\n"), ("C.lean", "def c := 3\n")]
  let lake ← standIn tmp #[lib]
  let ws := wsAt root
  withLake lake do
    -- A complete manifest permits parallel lookups even on the first file the editor opens.
    IO.FS.writeFile ws.manifest "{\"packages\": []}"
    -- A's setup-file is held until a `lake env` has started: the two run side by side only when
    -- the lookup starts them so, whatever the scheduling
    IO.FS.writeFile (tmp / "hold-A.lean") ""
    let (ea, ia) ← createSupervised (← LeanTests.Support.permit .engine) (root / "A.lean")
    ea.shutdown
    let ls ← logLines tmp
    let rec? ← record? ws
    check "first file: the full lookup (setup-file and one lake env, side by side)"
      (ls.contains "start setup-file A.lean" && ls.contains "start env" &&
       idx ls "start env" < idx ls "end setup-file A.lean" &&
       ia.check?.isNone && (ia.setup?.map (·.source)) == some "setup-file") s!"{ls}"
    check "first file: the record holds the project-wide path"
      ((rec?.map (·.leanPath)) == some #[lib] && (rec?.map (·.precompiled)) == some false)
      s!"{repr rec?}"
    -- the second file: B's setup-file is held until the engine exists
    let (eb, ib) ← createSupervised (← LeanTests.Support.permit .engine) (root / "B.lean")
    logEvent tmp "engine started B.lean"
    waitUntil (return (← logLines tmp).contains "start setup-file B.lean")
    let started := (← logLines tmp).contains "start setup-file B.lean"
    IO.FS.writeFile (tmp / "release-B.lean") ""
    if let some t := ib.check? then waitUntil (IO.hasFinished t)
    let done ← match ib.check? with
      | some t => IO.hasFinished t
      | none => pure false
    let ls ← logLines tmp
    check "second file: the engine starts before its setup-file returns"
      (idx ls "engine started B.lean" < idx ls "end setup-file B.lean" &&
       (ib.setup?.map (·.source)) == some "project") s!"{ls}"
    check "second file: its setup-file still runs behind the engine"
      (started && done && ls.contains "end setup-file B.lean") s!"{ls}"
    let v ← ib.lateVerdict? (some (root / "B.lean"))
    check "second file: the same roots: nothing visible (verdict same)" (v == some .same)
      s!"{repr v}"
    check "second file: its own answer is cached for its next start"
      ((← cached? ws (root / "B.lean")).isSome) ""
    -- the running engine pointed at a third file: judged behind it
    IO.FS.writeFile (tmp / "release-C.lean") ""
    let ic ← ib.recheck (← LeanTests.Support.permit .engine) (root / "C.lean")
    if let some t := ic.check? then waitUntil (IO.hasFinished t)
    let doneC ← match ic.check? with
      | some t => IO.hasFinished t
      | none => pure false
    let vc ← ic.lateVerdict? (some (root / "C.lean"))
    check "switch to a third file: its own setup-file runs and is judged"
      (doneC && (← logLines tmp).contains "end setup-file C.lean" && vc == some .same)
      s!"{repr vc}"
    check "a verdict for a file the engine has left is dropped"
      ((← ic.lateVerdict? (some (root / "A.lean"))).isNone) ""
    eb.shutdown
  invalidate root

/-- A project whose first file Lake answers with build products in its artifact cache: its record
says so, and the second file starts from its own lookup, not from the record (no quick start, so
no late answer restarts its engine). Without such products the second file starts from the record.
-/
def cacheSecond (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let lib := tmp / "lib"
  IO.FS.createDirAll lib
  for (name, arts) in [("plain", false), ("cached", true)] do
    let root := tmp / name
    project root #[("A.lean", "def a := 1\n"), ("B.lean", "def b := 1\n")]
    if arts then
      IO.FS.writeFile (tmp / "answer-A.lean")
        s!"\{\"importArts\": \{\"Dep\": [[\"{tmp / "cache" / "x.olean"}\"]]}, \"dynlibs\": []}\n"
    let lake ← standIn tmp #[lib]
    let ws := wsAt root
    withLake lake do
      IO.FS.writeFile (tmp / "release-A.lean") ""
      IO.FS.writeFile (tmp / "release-B.lean") ""
      discard <| searchPath (← LeanTests.Support.permit .engine) ws (root / "A.lean")
      let rec? ← record? ws
      let (setup, quick) ← startSetup (← LeanTests.Support.permit .engine) ws (root / "B.lean")
      if arts then
        check "second file of a project with Lake's artifact cache: its own lookup, not the \
            record's setup"
          ((rec?.map (·.cacheArts)) == some true && !quick && setup.source == "setup-file")
          s!"{quick} {setup.source}"
      else
        check "second file of a project without it: the record's setup (the quick start)"
          ((rec?.map (·.cacheArts)) == some false && quick && setup.source == "project")
          s!"{quick} {setup.source}"
    invalidate root

/-- What Lake answered for a file is asked again when the answer names files of its artifact cache:
they are the files of one build, and only Lake knows the next one. So it is when an `.olean` that
the answer leads to is gone. In each case the start of an engine (`startSetup`), the lookup
(`searchPath`) and the judgement of an engine that moved to the file (`ProjectInfo.recheck`) give
the second answer. Any other answer is kept, and only an engine starts from it: a lookup and the
judgement of a running engine ask Lake. -/
def keptAnswers (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let lib := tmp / "lib"
  IO.FS.createDirAll lib
  let root := tmp / "proj"
  project root #[("A.lean", "import Dep\n")]
  let file := root / "A.lean"
  let lake ← standIn tmp #[lib]
  let ws := wsAt root
  let answer (olean : System.FilePath) : IO Unit := IO.FS.writeFile (tmp / "answer-A.lean")
    s!"\{\"importArts\": \{\"Dep\": [[\"{olean}\"]]}, \"dynlibs\": []}\n"
  let asked : IO Nat := return ((← logLines tmp).filter (· == "start setup-file A.lean")).size
  withLake lake do
    IO.FS.writeFile (tmp / "release-A.lean") ""
    let permit ← LeanTests.Support.permit .engine
    let art (n : Nat) : System.FilePath := tmp / "cache" / s!"{n}.olean"
    let named (r : SetupResult) : Array System.FilePath := r.importArts.flatMap (·.2.flatten)
    answer (art 1)
    let first ← searchPath permit ws file
    check "kept answers: the first answer names a file of the cache" (named first == #[art 1]) ""
    answer (art 2)
    let (setup, quick) ← startSetup permit ws file
    check "kept answers: an engine starts with the files that Lake names now"
      (named setup == #[art 2] && !quick && setup.source == "setup-file")
      s!"{setup.source} {named setup}"
    answer (art 3)
    let again ← searchPath permit ws file
    check "kept answers: a lookup gives the files that Lake names now" (named again == #[art 3])
      s!"{again.source} {named again}"
    answer (art 4)
    let info ← ({ ws? := some ws, setup? := some again } : ProjectInfo).recheck permit file
    let late ← match info.check? with
      | some t => pure (← IO.wait t).toOption
      | none => pure none
    check "kept answers: an engine that moved to the file is judged by what Lake names now"
      (late.map named == some #[art 4]) s!"{late.map named}"
    -- a file of the build folder: kept while it is there
    IO.FS.writeFile (lib / "Dep.olean") ""
    answer (lib / "Dep.olean")
    invalidate root
    discard <| searchPath permit ws file
    let n ← asked
    let (setup, quick) ← startSetup permit ws file
    check "kept answers: an answer without files of the cache starts an engine, and Lake is still \
        to be asked"
      (setup.source == "cached" && quick && (← asked) == n) s!"{setup.source} {quick}"
    let info ← ({ ws? := some ws, setup? := some setup } : ProjectInfo).recheck permit file
    if let some t := info.check? then discard <| IO.wait t
    discard <| searchPath permit ws file
    check "kept answers: a running engine is judged, and a lookup answered, by Lake alone"
      ((← asked) == n + 2) s!"{← asked} after {n}"
    let n ← asked
    IO.FS.removeFile (lib / "Dep.olean")
    let (setup, _) ← startSetup permit ws file
    check "kept answers: Lake is asked again when a file that the answer leads to is gone"
      (setup.source == "setup-file" && (← asked) == n + 1) s!"{setup.source}"
  invalidate root

/-! ## 3. The restart -/

/-- The bridge on a second file whose import only its own answer names: wrong first, then one
restart with the right setup, the reason on the message line, clean diagnostics. -/
def restart (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "proj"
  let libA := tmp / "libA"
  let libB := tmp / "libB"
  IO.FS.createDirAll libA
  IO.FS.createDirAll libB
  IO.FS.createDirAll (tmp / "src")
  IO.FS.writeFile (tmp / "src" / "Dep.lean") "def Dep.v : Nat := 1\n"
  let lean := (← Ideil.Rt.sysroot) / "bin" / "lean"
  let c ← Ideil.Rt.IO.runUngated
    { cmd := lean.toString, args := #["Dep.lean", "-o",
    (libB / "Dep.olean").toString], cwd := some (tmp / "src") }
  project root #[("A.lean", "def a := 1\n"),
    ("B.lean", "import Dep\nexample : Dep.v = 1 := rfl\n")]
  IO.FS.writeFile (tmp / "answer-B.lean")
    s!"\{\"importArts\": \{\"Dep\": [[\"{libB / "Dep.olean"}\"]]}, \"dynlibs\": []}\n"
  let lake ← standIn tmp #[libA]
  let ws := wsAt root
  withLake lake do
    IO.FS.writeFile (tmp / "release-A.lean") ""
    discard <| searchPath (← LeanTests.Support.permit .engine) ws (root / "A.lean")
    let file := root / "B.lean"
    let (doc, buf) ← Ideil.Core.Document.load file
    let s : State := { docs := #[({ doc, buf } : EditorDoc).withLang], cols := 120, rows := 30,
                       tree := { root } }
    let br ← EngineBridge.new { kind := .supervised, checker := .off } file
    let hk := EngineBridge.hooks br
    hk.onOpen s
    let diags ← IO.mkRef (none : Option (Array Diag))
    let msgs ← IO.mkRef (#[] : Array String)
    let step : IO Unit := do
      for u in ← hk.poll s do
        if let some d := u.diagnostics then diags.set (some d)
        if let some m := u.message then msgs.modify (·.push m)
    let errShown (p : Diag → Bool) : IO Bool := do
      return ((← diags.get).getD #[]).any fun d => d.severity == Ideil.UI.Severity.error && p d
    let prefixErr (d : Diag) : Bool := d.message.startsWith "unknown module prefix"
    waitUntil (do step; errShown prefixErr) 60000
    let wrong ← errShown prefixErr
    let wrongShown := (← diags.get).getD #[]
    IO.FS.writeFile (tmp / "release-B.lean") ""
    waitUntil (do step; return (← msgs.get).any (·.contains "engine restarted")) 60000
    let restarted := (← msgs.get).any (·.contains "engine restarted")
    diags.set none
    let isClean : IO Bool := do
      let some ds ← diags.get | return false
      return !ds.any (·.severity == Ideil.UI.Severity.error) && !(← br.sh.opBusy.get)
    waitUntil (do step; isClean) 60000
    let clean ← isClean
    let ms ← msgs.get
    check "restart: the fast start first shows the import as missing"
      (c.isSome && wrong) s!"{repr wrongShown}"
    check "restart: the engine is restarted once and the message line says why"
      (restarted && (ms.filter (·.contains "engine restarted")).size == 1 &&
       ms.contains s!"project: {restartReason 1 0}") s!"{ms}"
    check "restart: no wrong diagnostics are left standing"
      clean s!"{repr (← diags.get)}"
    hk.onQuit
  invalidate root

/-- What a bridge without a re-check said of a file, step by step (`watchFile`). -/
structure Watched where
  /-- The state behind `hk`. -/
  br : EngineBridge.Bridge
  /-- The bridge. -/
  hk : Hooks
  /-- The last label of the engine item. -/
  label : IO.Ref String
  /-- Each engine item that was reported, in order. -/
  items : IO.Ref (Array EngineRun)

/-- One poll of the editor with the state `s`. -/
def Watched.step (w : Watched) (s : State) : IO Unit := do
  for u in ← w.hk.poll s do
    if let some l := u.engineLabel then w.label.set l
    if let some r := u.engineRun then w.items.modify (·.push r)

/-- True when the engine finished the text and only the answer of Lake is missing. -/
def Watched.waits (w : Watched) : IO Bool :=
  return (← w.label.get).contains EngineBridge.awaitingLakeTag

/-- An engine of `kind` on `file` of the project at `root`, whose tab is the only one. -/
def watchFile (root file : System.FilePath) (kind : EngineKind := .supervised) :
    IO (State × Watched) := do
  let (doc, buf) ← Ideil.Core.Document.load file
  let s : State := { docs := #[({ doc, buf } : EditorDoc).withLang], cols := 120, rows := 30,
                     tree := { root } }
  let br ← EngineBridge.new { kind, checker := .off } file
  let hk := EngineBridge.hooks br
  hk.onOpen s
  return (s, { br, hk, label := ← IO.mkRef "", items := ← IO.mkRef #[] })

/-- The header of a file is edited while Lake is still asked about it. The answers for the old
header do not count for the text: Lake is asked about the new one, and only its answer makes the
engine item `ready`. -/
def headerEdited (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "proj"
  project root #[("A.lean", "def a := 1\n"), ("B.lean", "def b := 1\n")]
  -- (without a manifest, a question to Lake waits until the one before it ends)
  IO.FS.writeFile (root / "lake-manifest.json") "{\"packages\": []}\n"
  let lake ← standIn tmp #[]
  withLake lake do
    IO.FS.writeFile (tmp / "name-headers") ""
    IO.FS.writeFile (tmp / "release-A.lean") ""
    discard <| searchPath (← LeanTests.Support.permit .engine) (wsAt root) (root / "A.lean")
    let (s, w) ← watchFile root (root / "B.lean")
    let count (l : String) : IO Nat := return ((← logLines tmp).filter (· == l)).size
    let ready : IO Bool := return (← w.items.get).contains .ready
    waitUntil (do w.step s; w.waits) 60000
    let first ← w.waits
    w.label.set ""
    let edited := s.modifyDoc fun d =>
      { d with buf := Ideil.Core.Buffer.ofString "import Std.Data.HashMap\n\ndef b := 1\n" }
    w.hk.onDocChanged edited
    waitUntil (do w.step edited; return (← count "start setup-file B.lean-header") > 0) 60000
    check "edited header: the finished text waits for Lake, before and after the edit"
      (first && (← count "start setup-file B.lean-header") == 1 && !(← ready))
      s!"{first} {← logLines tmp} {repr (← w.items.get)}"
    IO.FS.writeFile (tmp / "release-B.lean") ""
    for _ in [0:80] do w.step edited; IO.sleep 25
    check "edited header: the question for the old header ended, and the file waits for the new one"
      (!(← ready) && (← w.waits) && (← count "end setup-file B.lean") == 0)
      s!"{← logLines tmp} {repr (← w.items.get)}"
    IO.FS.writeFile (tmp / "release-B.lean-header") ""
    waitUntil (do w.step edited; ready) 60000
    check "edited header: with the answer for the new header the file is checked"
      (← ready) s!"{← logLines tmp} {repr (← w.items.get)}"
    w.hk.onQuit
  invalidate root

/-- A build runs between an answer of Lake and the import of the engine that it is for. The answer
says nothing about the files that were imported, so Lake is asked again after the import, and its
last answer counts: with `built` the import was not built before and is now, and without it the
other way round. -/
def askedAfterImport (check : Check) (built : Bool) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "proj"
  project root #[("A.lean", "def a := 1\n")]
  let lake ← standIn tmp #[]
  let notBuilt := tmp / "unbuilt-A.lean"
  let write := IO.FS.writeFile notBuilt "error: target is out-of-date and needs to be rebuilt\n"
  withLake lake do
    IO.FS.writeFile (tmp / "release-A.lean") ""
    if built then write
    let answers : IO Nat := return ((← logLines tmp).filter (· == "end setup-file A.lean")).size
    let (s, w) ← watchFile root (root / "A.lean")
    waitUntil (do w.step s; return (← answers) > 0) 60000
    let n ← answers
    if built then IO.FS.removeFile notBuilt else write
    let settled : IO Bool := return (← w.items.get).any fun
      | .ready | .noProject _ => true
      | _ => false
    waitUntil (do w.step s; settled) 60000
    for _ in [0:120] do w.step s; IO.sleep 25
    let items ← w.items.get
    let last := items.back?
    if built then
      check "asked after the import: a build that ends after Lake's first answer is seen"
        (n == 1 && last == some .ready) s!"{n} {← logLines tmp} {repr items}"
    else
      check "asked after the import: an answer from before the import gives no finished check"
        (n == 1 && !items.contains .ready && last matches some (.noProject _))
        s!"{n} {← logLines tmp} {repr items}"
    w.hk.onQuit
  invalidate root

/-- The number of an import (`EngineStatus.imported?`). The question to Lake is bound to it, so it
is another one after each import and the same without one. A comment or an empty line above the
imports makes the engine import again; an edit below them and a refresh do not. -/
def importNumbers (check : Check) (kind : String) : IO Unit := withTempDir fun tmp => do
  let file := (← IO.FS.realPath tmp) / "N.lean"
  let base := "import Std.Data.HashMap\n\ndef n := 1\n"
  IO.FS.writeFile file base
  let permit ← LeanTests.Support.permit .engine
  let (eng, _) ← if kind == "embedded" then createEmbedded permit file
    else createSupervised permit file (interp := false)
  let number (version : Nat) : IO (Option (Nat × Nat)) := do
    waitUntil (return (← eng.status).finished == some version) 60000
    let st ← eng.status
    return if st.finished == some version then st.imported?.map (st.run, ·) else none
  try
    eng.openDoc file base
    let opened ← number 0
    eng.update 1 (base ++ "def m := 2\n")
    let below ← number 1
    check s!"number of an import: an edit below the imports keeps it ({kind})"
      (opened.isSome && below == opened) s!"{opened} {below}"
    let above := "-- above\n" ++ base
    eng.update 2 above
    let comment ← number 2
    eng.update 3 ("\n" ++ above)
    let line ← number 3
    check s!"number of an import: a comment or an empty line above the imports gives another \
        ({kind})"
      (comment.isSome && line.isSome && comment != below && line != comment)
      s!"{below} {comment} {line}"
    eng.refresh 4 ("\n" ++ above)
    let fresh ← number 4
    check s!"number of an import: a refresh keeps it ({kind})" (fresh == line) s!"{line} {fresh}"
    eng.restart
    waitUntil (return (← eng.status).finished.isNone) 5000
    let again ← number 4
    check s!"number of an import: a restart gives another ({kind})"
      (again.isSome && again != fresh) s!"{fresh} {again}"
  finally eng.shutdown

/-- An engine whose import lists the files that it read only after `meanwhile`, which runs when the
check of `text` (`dir/A.lean`) is over. The result: whether that check finished; whether there was a
list or an answer before `meanwhile` ended; the answer about the files, asked before it; and the
modules. -/
def heldList (dir : System.FilePath) (text : String) (meanwhile : IO Unit) :
    IO (Bool × Bool × Ideil.Engine.InputsState × Ideil.Engine.LoadedModules) := do
  let importAt ← IO.mkRef 0
  let st : Ideil.Engine.Embedded.State := {
    processor := ← IO.mkRef (← Ideil.Engine.Embedded.mkProcessor `A {
      onImport := fun _ => do importAt.set (← Ideil.Engine.Embedded.nowNs) })
    doc := ← IO.mkRef none
    report := ← IO.mkRef {}
    genCounter := ← IO.mkRef 0
    lastRun := ← IO.mkRef (.pure ())
    lastImport := ← IO.mkRef (.pure ())
    lastError := ← IO.mkRef none
    goalTimeoutMs := 5000
    inflight := ← IO.mkRef {}
    nextReq := ← IO.mkRef 0
    statusCache := ← IO.mkRef {}
    headerDiags := ← IO.mkRef ("", #[], #[])
    importAt
    epoch := ← IO.mkRef 0
    inputsBase := ← IO.mkRef none
    reached := ← IO.mkRef #[]
    folders := ← IO.mkRef #[] }
  let listNow ← IO.Promise.new (α := Unit)
  Ideil.Engine.Embedded.startRun st (dir / "A.lean") 1 text (noteInputs := fun d => do
    IO.wait listNow.result!
    Ideil.Engine.Embedded.noteInputs st d)
  waitUntil (return (← st.report.get).finished) 60000
  let finished := (← st.report.get).finished
  let answer ← IO.asTask (prio := .dedicated) (Ideil.Engine.Embedded.inputs st .all)
  IO.sleep 500
  let early := (← st.inputsBase.get).isSome || (← IO.hasFinished answer)
  try meanwhile finally listNow.resolve ()
  return (finished, early, ← IO.ofExcept (← IO.wait answer),
    ← Ideil.Engine.Embedded.loadedModules st)

/-- A check can be over before its import listed the files that it read. A question about them waits
for that list, and it makes no list of its own: one made later can have other files, and it has no
number, so a passed audit would lose its tick until the next import. A file that took the place of
the one that was read, before the list was made, is a change. -/
def listedLate (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  Ideil.Engine.Embedded.initProcess
  let lean := (← Ideil.Rt.sysroot) / "bin" / "lean"
  let mut built := true
  for (d, proof) in [("now", "rfl"), ("next", "sorry")] do
    IO.FS.createDirAll (tmp / d)
    IO.FS.writeFile (tmp / d / "Dep.lean") s!"theorem dep : 1 = 1 := {proof}\n"
    let o ← IO.Process.output {
      cmd := lean.toString, cwd := some (tmp / d), args := #["-o", "Dep.olean", "Dep.lean"] }
    built := built && o.exitCode == 0
  let text := "import Dep\ntheorem a : 1 = 1 := dep\n"
  IO.FS.writeFile (tmp / "A.lean") text
  let before ← Lean.searchPathRef.get
  Lean.searchPathRef.set ((tmp / "now") :: before)
  try
    let (finished, early, said, loaded) ← heldList tmp text (pure ())
    check "the list of an import: a question about the files of a finished check waits for the list"
      (built && finished && !early && said matches .unchanged _)
      s!"{built} {finished} {early} {repr said}"
    check "the list of an import: it keeps the number that a passed audit rests on"
      (loaded.stamp != 0 && loaded.importAt != 0) s!"{loaded.stamp} {loaded.importAt}"
    let (finished, early, said, loaded) ← heldList tmp text
      (IO.FS.rename (tmp / "next" / "Dep.olean") (tmp / "now" / "Dep.olean"))
    check "the list of an import: a file that another one replaced before the list was made is a \
        change, and the import has no number"
      (finished && !early && said matches .changed "Dep" && loaded.stamp == 0)
      s!"{finished} {early} {repr said} {loaded.stamp}"
  finally Lean.searchPathRef.set before

/-- Whether `c` is a check verdict (not `check: -`, `pending` or `running`). -/
def isVerdict (c : String) : Bool :=
  c.startsWith "check: " && !["check: -", "check: pending"].contains c &&
    !c.startsWith "check: running"

/-- The restart after a late answer with other options, with the on-save checker on: the check of
the engine started from the record finishes first; after the restart nothing of it stays shown as
current (`check: -` is sent again) and a new check runs once the new engine is idle and clean. -/
def restartCheck (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "proj"
  project root #[("A.lean", "def a := 1\n"), ("B.lean", "def b (x : Nat) : Nat := 1\n")]
  -- B's own answer names an option the record's has not: the engine is restarted
  IO.FS.writeFile (tmp / "answer-B.lean")
    "{\"importArts\": {}, \"dynlibs\": [], \"options\": {\"linter.unusedVariables\": false}}\n"
  let lake ← standIn tmp #[tmp]
  let ws := wsAt root
  withLake lake do
    IO.FS.writeFile (tmp / "release-A.lean") ""
    discard <| searchPath (← LeanTests.Support.permit .engine) ws (root / "A.lean")
    let file := root / "B.lean"
    -- the tab as the product opens it: the checker runs only for the acknowledged bytes of a file
    let s : State := { docs := #[(← Ideil.UI.readEditorDoc file).withLang], cols := 120, rows := 30,
                       tree := { root } }
    let br ← EngineBridge.new { kind := .supervised } file
    let hk := EngineBridge.hooks br
    -- the messages and check labels in the order sent (a message before the label of its update)
    let events ← IO.mkRef (#[] : Array String)
    let step : IO Unit := do
      for u in ← hk.poll s do
        if let some m := u.message then events.modify (·.push s!"message {m}")
        if let some c := u.checkLabel then events.modify (·.push c)
    let restartAt (es : Array String) : Option Nat :=
      es.findIdx? fun e => e.startsWith "message" && (e.splitOn "engine restarted").length > 1
    let labelsAfter (es : Array String) : Array String :=
      match restartAt es with
      | some i => (es.extract (i + 1) es.size).filter (·.startsWith "check: ")
      | none => #[]
    try
      hk.onOpen s
      waitUntil (do step; return (← events.get).any isVerdict) 60000
      let first := (← events.get).any isVerdict
      IO.FS.writeFile (tmp / "release-B.lean") ""
      let checkedAgain : IO Bool := do
        let after := labelsAfter (← events.get)
        return after[0]? == some "check: -" && after.any isVerdict
      waitUntil (do step; checkedAgain) 90000
      let again ← checkedAgain
      let es ← events.get
      check "restart with the checker on: the old check is not left shown, a new one runs"
        (first && (restartAt es).isSome && again) s!"first check {first}; {es}"
    finally hk.onQuit
  invalidate root

/-! ## 4. Trust -/

/-- Restricted mode: the bridge runs no `lake` at all and leaves no record. -/
def trust (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "proj"
  project root #[("A.lean", "def a := 1\n"), ("B.lean", "def b := 1\n")]
  IO.FS.writeFile (tmp / "release-A.lean") ""
  IO.FS.writeFile (tmp / "release-B.lean") ""
  let lake ← standIn tmp #[tmp]
  let f := tmp / "trust"
  IO.FS.writeFile f ""
  let old ← Trust.override.get
  Trust.override.set (some (.store (some f)))
  try
    withLake lake do
      let file := root / "B.lean"
      let (doc, buf) ← Ideil.Core.Document.load file
      let s : State := { docs := #[({ doc, buf } : EditorDoc).withLang], cols := 120, rows := 30,
                         tree := { root } }
      let br ← EngineBridge.new { kind := .supervised, checker := .off } file
      let hk := EngineBridge.hooks br
      hk.onOpen s
      for _ in [0:5] do
        discard <| hk.poll s
        IO.sleep 50
      hk.onRestart s
      for _ in [0:5] do
        discard <| hk.poll s
        IO.sleep 50
      let thrown ← try
          discard <| EngineBridge.createEngine br.cfg .supervised file
          pure ""
        catch e => pure (toString e)
      hk.onQuit
      check "restricted: no lake process, no record"
        ((← logLines tmp).isEmpty && (← record? (wsAt root)).isNone &&
         thrown.contains "Restricted mode") s!"{← logLines tmp} {thrown}"
  finally
    Trust.override.set old

/-! ## 7. The number of questions -/

/-- Which question has the next turn (`LakeTurns.Turns.turn?`). -/
def turns (check : Check) : IO Unit := do
  let q (id : Nat) (document : String) (running := false) (ended := false) :
      LakeTurns.Question := { id, document, running, ended }
  let next (questions : Array LakeTurns.Question) (front := "F") : Option Nat :=
    ({ questions, front } : LakeTurns.Turns).turn?.map (·.id)
  check "turns: the document in front has the next one, and else the newest question"
    (next #[q 1 "A", q 2 "F", q 3 "B"] == some 2 && next #[q 1 "A", q 3 "B"] == some 3) ""
  check "turns: a document has one question at a time"
    (next #[q 1 "F" (running := true), q 2 "F", q 3 "B"] == some 3 &&
      next #[q 1 "F" (running := true), q 2 "F"] == none) ""
  check "turns: two questions run at a time"
    (next #[q 1 "A" (running := true), q 2 "B" (running := true), q 3 "F"] == none) ""
  check "turns: a question that nobody waits for has none"
    (next #[q 1 "A", q 2 "F" (ended := true)] == some 1) ""

/-- The stand-ins of `dir` that run now and are asked about a file, as the name of each file. (A
shell that starts a program is two processes of the same command for a moment, so a child of another
one does not count.) -/
def lakesOf (dir : System.FilePath) : IO (Array String) := do
  let out ← Ideil.Rt.IO.runUngated { cmd := "/bin/ps", args := #["-axwwo", "pid=,ppid=,command="] }
  let some out := out | return #[]
  let rows := ((out.stdout.splitOn "\n").filter fun l =>
    (l.splitOn s!"{dir}/lake --no-build setup-file ").length > 1).map fun l =>
      ((l.splitOn " ").filter (!·.isEmpty)).toArray
  let pids := rows.filterMap (·[0]?)
  return (rows.filter fun r => !pids.contains (r[1]?.getD "")).toArray.filterMap fun r => do
    let i ← r.findIdx? (· == "setup-file")
    System.FilePath.fileName ⟨← r[i + 1]?⟩

/-- The most processes that `lakesOf` found at a time, for one file and for all, until `stop`. -/
partial def countLakes (dir : System.FilePath) (stop : IO.Ref Bool) (most : IO.Ref (Nat × Nat)) :
    IO Unit := do
  if ← stop.get then return
  let now ← lakesOf dir
  let one := now.foldl (init := 0) fun n f => max n (now.filter (· == f)).size
  most.modify fun (a, b) => (max a one, max b now.size)
  IO.sleep 20
  countLakes dir stop most

/-- An engine that takes long to list the modules of its import says for that time that it has none.
Lake is asked one time about that import all the same. -/
def slowList (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "proj"
  project root #[("A.lean", "def a := 1\n")]
  IO.FS.writeFile (root / "lake-manifest.json") "{\"packages\": []}\n"
  let lake ← standIn tmp #[]
  withLake lake do
    IO.FS.writeFile (tmp / "release-A.lean") ""
    let (s, w) ← watchFile root (root / "A.lean")
    waitUntil (return (← w.br.sh.engine.get).isSome) 60000
    let before := (← logLines tmp).filter (· == "start setup-file A.lean")
    let rounds ← IO.mkRef 0
    w.br.sh.engine.modify fun e? => e?.map fun e => { e with
      loadedModules := do
        rounds.modify (· + 1)
        if (← rounds.get) ≤ 8 then return some { importAt := 0 }
        e.loadedModules }
    waitUntil (do w.step s; return (← w.items.get).contains .ready) 60000
    let after := (← logLines tmp).filter (· == "start setup-file A.lean")
    check "questions: a slow list of the imports makes no new question"
      ((← w.items.get).contains .ready && (← rounds.get) > 8 && after.size == before.size + 1)
      s!"{before.size} {after.size} {← rounds.get} {repr (← w.items.get)}"
    w.hk.onQuit
  invalidate root

/-- A header that Lean cannot read has no import, so the engine lists none. That is its answer, and
the file does not wait for another one: it says that its header was not read. -/
def brokenHeader (check : Check) (kind : EngineKind) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "proj"
  project root #[("A.lean", "import\n\ndef a := 1\n")]
  IO.FS.writeFile (root / "lake-manifest.json") "{\"packages\": []}\n"
  let lake ← standIn tmp #[]
  let how := if kind == .embedded then "embedded" else "supervised"
  withLake lake do
    IO.FS.writeFile (tmp / "release-A.lean") ""
    Ideil.Engine.Embedded.importCount.set 0
    let (s, w) ← watchFile root (root / "A.lean") kind
    let over : EngineRun := .uncovered Ideil.Engine.Embedded.headerNotReadWhy
    waitUntil (do w.step s; return (← w.items.get).contains over) 60000
    check s!"questions: a header that Lean cannot read does not keep the file waiting ({how})"
      ((← w.items.get).contains over) s!"{← w.label.get} {repr (← w.items.get)}"
    w.hk.onQuit
  invalidate root

/-- A tab is closed while Lake is asked about its file, and is open again before its engine was
closed. The question of the closed tab ended. Lake is asked once more, and the file gets its
answer. -/
def openedAgain (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "proj"
  let other := tmp / "other"
  project root #[("A.lean", "def a := 1\n")]
  project other #[("B.lean", "def b := 1\n")]
  for r in [root, other] do IO.FS.writeFile (r / "lake-manifest.json") "{\"packages\": []}\n"
  let lake ← standIn tmp #[]
  withLake lake do
    -- (the engine of `A.lean` starts from a kept answer, and the question after its import is held)
    IO.FS.writeFile (tmp / "release-A.lean") ""
    discard <| searchPath (← LeanTests.Support.permit .engine) (wsAt root) (root / "A.lean")
    IO.FS.removeFile (tmp / "release-A.lean")
    let (a, w) ← watchFile root (root / "A.lean")
    let count (l : String) : IO Nat := return ((← logLines tmp).filter (· == l)).size
    waitUntil (do w.step a; return (← w.waits) && (← count "start setup-file A.lean") == 2) 60000
    let first := (← w.waits) && (← count "start setup-file A.lean") == 2
    -- `B.lean` comes to the front. The first lookup of its project is held, so the pool closes
    -- nothing
    let (doc, buf) ← Ideil.Core.Document.load (other / "B.lean")
    let b := { a with docs := #[({ doc, buf } : EditorDoc).withLang], tree := { root := other } }
    w.hk.onDocSwitched b
    waitUntil (do w.step b; return (← count "start setup-file B.lean") > 0) 60000
    w.items.set #[]
    let (doc, buf) ← Ideil.Core.Document.load (root / "A.lean")
    let again := { b with docs := b.docs.push ({ doc, buf } : EditorDoc).withLang, active := 1 }
    w.hk.onDocSwitched again
    w.step again
    IO.FS.writeFile (tmp / "release-B.lean") ""
    IO.FS.writeFile (tmp / "release-A.lean") ""
    waitUntil (do w.step again; return (← w.items.get).contains .ready) 60000
    check "questions: a tab that is open again before its engine was closed gets its answer"
      (first && (← w.items.get).contains .ready && (← count "start setup-file A.lean") == 3)
      s!"{first} {← logLines tmp} {repr (← w.items.get)}"
    w.hk.onQuit
  invalidate root
  invalidate other

/-- Three files over a Lake that does not answer: the header of the first is edited five times, with
a save and a restart, then the other two are shown. Counted are the processes that run. -/
def manyQuestions (check : Check) (kind : EngineKind) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "proj"
  let text := "import Std.Data.HashMap\n\ndef x := 1\n"
  project root #[("A.lean", text), ("B.lean", text), ("C.lean", text)]
  IO.FS.writeFile (root / "lake-manifest.json") "{\"packages\": []}\n"
  let lake ← standIn tmp #[]
  let how := if kind == .embedded then "embedded" else "supervised"
  withLake lake do
    IO.FS.writeFile (tmp / "release-A.lean") ""
    discard <| searchPath (← LeanTests.Support.permit .engine) (wsAt root) (root / "A.lean")
    IO.FS.removeFile (tmp / "release-A.lean")
    let stop ← IO.mkRef false
    let most ← IO.mkRef (0, 0)
    let counter ← IO.asTask (prio := .dedicated) (countLakes tmp stop most)
    let (s, w) ← watchFile root (root / "A.lean") kind
    let settle (s : State) : IO Bool := do
      -- (the embedded engine gives a tab to the external one after some imports)
      Ideil.Engine.Embedded.importCount.set 0
      w.label.set ""
      waitUntil (do w.step s; w.waits) 60000
      w.waits
    let mut s := s
    let mut waited := ← settle s
    for i in [0:5] do
      s := s.modifyDoc fun d =>
        { d with buf := Ideil.Core.Buffer.ofString s!"import Std.Data.TreeMap\nimport \
            Std.Data.HashMap\n{"\n".pushn '\n' i}def x := {i}\n" }
      w.hk.onDocChanged s
      -- (the third and the fourth edit come before the engine is ready with the one before)
      if i == 2 || i == 3 then for _ in [0:10] do w.step s; IO.sleep 25
      else waited := (← settle s) && waited
      s := { s with inputsWanted := s.inputsWanted + 1 }
    w.hk.onRestart s
    waited := (← settle s) && waited
    for name in ["B.lean", "C.lean"] do
      let (doc, buf) ← Ideil.Core.Document.load (root / name)
      s := { s with docs := s.docs.push ({ doc, buf } : EditorDoc).withLang, active := s.docs.size }
      w.hk.onDocSwitched s
      waited := (← settle s) && waited
    for _ in [0:40] do w.step s; IO.sleep 25
    let (one, all) ← most.get
    let started := (← logLines tmp).filter (·.startsWith "start setup-file")
    check s!"questions: a document has one Lake at a time, and the app two ({how})"
      (waited && one == 1 && all ≤ 2 && started.size > 4) s!"{waited} {one} {all} {started}"
    -- the tabs are closed, one after the other
    for n in [2, 1, 0] do
      s := { s with docs := s.docs.extract 0 n, active := n - 1 }
      if n == 0 then s := { s with docs := #[{}], active := 0 }
      w.hk.onDocSwitched s
      for _ in [0:20] do w.step s; IO.sleep 25
    waitUntil (do w.step s; return (← lakesOf tmp).isEmpty) 20000
    let left ← lakesOf tmp
    check s!"questions: no Lake is left when the tabs are closed ({how})" left.isEmpty s!"{left}"
    stop.set true
    discard <| IO.wait counter
    w.hk.onQuit
  invalidate root

/-- Lake does not answer about the file of an engine that is being created. **Restart Engine** ends
the question and asks again. When another tab is shown, the question ends too, and that tab gets its
engine. The stand-in writes `end …` only for a question that nobody ended. -/
def silentLake (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "proj"
  let other := tmp / "other"
  project root #[("A.lean", "def a := 1\n")]
  project other #[("B.lean", "def b := 1\n")]
  for r in [root, other] do IO.FS.writeFile (r / "lake-manifest.json") "{\"packages\": []}\n"
  let lake ← standIn tmp #[]
  withLake lake do
    IO.FS.writeFile (tmp / "release-B.lean") ""
    let (a, w) ← watchFile root (root / "A.lean")
    let count (l : String) : IO Nat := return ((← logLines tmp).filter (· == l)).size
    let asked (n : Nat) : IO Bool := return (← count "start setup-file A.lean") == n
    waitUntil (do w.step a; asked 1) 60000
    w.hk.onRestart a
    waitUntil (do w.step a; asked 2) 60000
    check "questions: Restart Engine ends a question that Lake does not answer, and asks again"
      ((← asked 2) && (← count "end setup-file A.lean") == 0) s!"{← logLines tmp}"
    let (doc, buf) ← Ideil.Core.Document.load (other / "B.lean")
    let b := { a with docs := a.docs.push ({ doc, buf } : EditorDoc).withLang, active := 1 }
    let ended ← count "end setup-file A.lean"
    w.items.set #[]
    w.hk.onDocSwitched b
    waitUntil (do w.step b; return (← w.items.get).contains .ready) 60000
    check "questions: another tab gets its engine while Lake does not answer about the first"
      ((← w.items.get).contains .ready && (← count "end setup-file A.lean") == ended)
      s!"{← logLines tmp} {repr (← w.items.get)}"
    w.hk.onQuit
  invalidate root
  invalidate other

/-- A question that reaches its limit ends its Lake, and the next one has its turn. -/
def questionLimit (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "proj"
  project root #[("A.lean", "def a := 1\n")]
  IO.FS.writeFile (root / "lake-manifest.json") "{\"packages\": []}\n"
  let lake ← standIn tmp #[]
  withLake lake do
    let permit ← LeanTests.Support.permit .engine
    let late ← searchPath permit (wsAt root) (root / "A.lean") (timeoutMs := 1500)
    let left ← lakesOf tmp
    IO.FS.writeFile (tmp / "release-A.lean") ""
    let next ← searchPath permit (wsAt root) (root / "A.lean")
    check "questions: at its limit a question ends its Lake, and the next one is asked"
      (late.warning?.isSome && left.isEmpty && next.warning?.isNone)
      s!"{late.warning?} {left} {next.warning?}"
  invalidate root

/-- Every check of the module. -/
def run (check : Check) : IO Unit := do
  record check
  cacheSecond check
  keptAnswers check
  publishedPaths check
  fastStart check
  restart check
  restartCheck check
  importNumbers check "supervised"
  importNumbers check "embedded"
  listedLate check
  headerEdited check
  askedAfterImport check (built := true)
  askedAfterImport check (built := false)
  trust check
  turns check
  slowList check
  brokenHeader check .supervised
  brokenHeader check .embedded
  openedAgain check
  manyQuestions check .supervised
  manyQuestions check .embedded
  silentLake check
  questionLimit check

end LeanTests.LakeReuse
