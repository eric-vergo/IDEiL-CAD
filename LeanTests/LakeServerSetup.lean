/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.Embedded.Plugins
import Ideil.Engine.Worker
import Ideil.Project.Engines
import LeanTests.LakeReuse
import LeanTests.NotBuiltImports
import LeanTests.PrivateLake
import LeanTests.Support.Check
import LeanTests.Support.TempDir
import LeanTests.Support.Permits

/-!
# What Lake's file setup gives the engines

Run from `LeanTests/Engine.lean`'s `main` (`ideil-engine-test`). Lean's file worker elaborates a
file with what `lake setup-file` reports for it; these checks hold IDEiL's engines to the same:

1. **Options** (`options`): `parseSetupFile` keeps Lake's `options` object, the worker's
   `--options` carries it, a quick start takes the record's, and a late answer with other
   options restarts the engine; end to end, a stand-in `lake` whose answer sets `warn.sorry` and
   `autoImplicit` changes what the supervised engine reports for a file, and a file whose answer
   sets nothing keeps Lean's defaults.
2. **Plugins** (`plugins`): the worker's `--plugin`, the Mach-O check that decides whether a
   process can load them (the toolchain's `lean` can, this static test executable cannot), and a
   file whose answer lists a plugin is elaborated without it, cleanly, by a static worker.
3. **The lookup's threads** (`threads`): Lake's lookups run with `LEAN_NUM_THREADS` at
   `lookupThreads` unless it is set.
4. **Imports not built** (`LeanTests.NotBuiltImports`): the warning names the first unbuilt module
   and the command that builds it, early and late.
5. **The app's private Lake** (`LeanTests.PrivateLake`): the builds that need it, the advice that
   names it, and its folder in the cache.
-/

namespace LeanTests.LakeServerSetup

open LeanTests.Support (Check withTempDir)
open LeanTests.LakeReuse (wsAt project standIn withLake fps)
open Ideil.Project

/-! ## 1. Options -/

/-- The diagnostics of `file` from a supervised engine created as the editor creates it, once the
engine is idle; it throws when the engine was not idle within 120 s, so no check reads the
diagnostics of a check that did not end. -/
def diagsOf (file : System.FilePath) : IO (Array Ideil.Engine.Diagnostic) := do
  let (eng, _) ← createSupervised (← LeanTests.Support.permit .engine) file (interp := false)
  try
    eng.openDoc file (← IO.FS.readFile file)
    unless ← eng.waitIdle 120000 do
      throw (IO.userError s!"{file}: the engine was not idle within 120 s")
    eng.diagnostics
  finally eng.shutdown

/-- Whether some diagnostic's message contains `s`. -/
def mentions (ds : Array Ideil.Engine.Diagnostic) (s : String) : Bool :=
  ds.any fun d => (d.message.splitOn s).length > 1

/-- The parser, the worker's argument, the record and the verdict; then the engine end to end. -/
def options (check : Check) : IO Unit := do
  let sf := "{\"dynlibs\": [], \"importArts\": {}, \"options\": {\"autoImplicit\": false, \
    \"maxSynthPendingDepth\": 3, \"weak.linter.x\": true}, \"plugins\": []}"
  let r := parseSetupFile sf
  check "parseSetupFile: Lake's options are kept as a JSON object"
    ((r.toOption.map (·.options)) ==
      some "{\"autoImplicit\":false,\"maxSynthPendingDepth\":3,\"weak.linter.x\":true}")
    s!"{repr (r.toOption.map (·.options))}"
  check "parseSetupFile: an answer without options has none"
    (((parseSetupFile "{\"importArts\": {}}").toOption.map (·.options)) == some "{}") ""
  let a : Ideil.Engine.Worker.Args :=
    { options := "{\"autoImplicit\":false}", plugins := fps #["/p/libA.dylib"] }
  let back := Ideil.Engine.Worker.parseArgs {} (a.toList.toList.drop 1)
  check "worker arguments: --options and --plugin round-trip"
    ((back.toOption.map fun b => (b.options, b.plugins)) == some (a.options, a.plugins) &&
     (back.toOption.map fun b => (b.leanOptions.values.toList.map (·.1))) ==
       some [`autoImplicit]) s!"{a.toList}"
  check "worker arguments: malformed --options is refused"
    ((Ideil.Engine.Worker.parseArgs {} ["--options", "{not json"]) matches .error _) ""
  let started : SetupResult := { searchPath := fps #["/l/a"], options := "{}" }
  check "late answer: other options restart the engine and say so"
    (lateVerdict started { started with options := "{\"autoImplicit\":false}" } ==
      .restart "engine restarted: this file's Lake options differ from its quick start's") ""
  check "late answer: a plugin the engine lacks restarts it"
    (lateVerdict started { started with plugins := fps #["/p/libA.dylib"] } ==
      .restart (restartReason 0 1)) ""
  check "late answer: the same options and libraries change nothing"
    (lateVerdict started started == .same) ""
  let rec_ : ProjectRecord := { root := "/w", realRoot := "/w", stamp := #[], leanPath := #[],
                                srcPath := #[], precompiled := false,
                                options := "{\"autoImplicit\":false}" }
  check "quick start: a later file starts with the record's options"
    (rec_.setup.options == rec_.options) ""
  -- end to end: the answers of A and B differ only in their options
  withTempDir fun tmp => do
    let tmp ← IO.FS.realPath tmp
    let root := tmp / "proj"
    let src := "theorem t : True := sorry\ndef f (x : α) : α := x\n"
    project root #[("A.lean", src), ("B.lean", src)]
    IO.FS.writeFile (tmp / "answer-A.lean") "{\"importArts\": {}, \"dynlibs\": [], \
      \"options\": {\"warn.sorry\": false, \"autoImplicit\": false}}\n"
    for f in ["A.lean", "B.lean"] do IO.FS.writeFile (tmp / s!"release-{f}") ""
    let lake ← standIn tmp #[]
    withLake lake do
      let da ← diagsOf (root / "A.lean")
      invalidate root
      let db ← diagsOf (root / "B.lean")
      check "engine: the lakefile's options apply (no sorry warning, no auto-bound α)"
        (!mentions da "declaration uses `sorry`" && mentions da "Unknown identifier `α`")
        s!"{repr (da.map (·.message))}"
      check "engine: without Lake options, Lean's defaults"
        (mentions db "declaration uses `sorry`" && !mentions db "Unknown identifier")
        s!"{repr (db.map (·.message))}"
    invalidate root

/-! ## 2. Plugins -/

/-- A Mach-O header with one load command for the library `name`. -/
def fakeMachO (name : String) (cmd : Nat := 0xc) : ByteArray := Id.run do
  let le (n : Nat) : List UInt8 := [n, n >>> 8, n >>> 16, n >>> 24].map (·.toUInt8)
  let nameBytes := name.toUTF8.toList ++ [0]
  let size := 24 + nameBytes.length
  let lc := le cmd ++ le size ++ le 24 ++ le 0 ++ le 0 ++ le 0 ++ nameBytes
  let hdr := le 0xfeedfacf ++ le 0x0100000c ++ le 0 ++ le 2 ++ le 1 ++ le size ++ le 0 ++ le 0
  return ⟨(hdr ++ lc).toArray⟩

/-- The argument, the Mach-O check and a static worker given a plugin. -/
def plugins (check : Check) : IO Unit := do
  let lean := (← Ideil.Rt.sysroot) / "bin" / "lean"
  check "Mach-O: the toolchain's lean links the shared Lean runtime"
    (← Ideil.Engine.Embedded.linksSharedLean lean) lean.toString
  check "Mach-O: this static test executable does not, so it hosts no plugin"
    (!(← Ideil.Engine.Embedded.linksSharedLean (← IO.appPath)) &&
     !(← Ideil.Engine.Embedded.hostsPlugins)) ""
  check "Mach-O: a header naming @rpath/libleanshared.dylib, weak or not"
    (Ideil.Engine.Embedded.machOLinksSharedLean (fakeMachO "@rpath/libleanshared.dylib") &&
     Ideil.Engine.Embedded.machOLinksSharedLean
       (fakeMachO "@rpath/libleanshared.dylib" 0x80000018)) ""
  check "Mach-O: another library, another format, a short header"
    (!Ideil.Engine.Embedded.machOLinksSharedLean (fakeMachO "@rpath/libleanshared_1.dylib") &&
     !Ideil.Engine.Embedded.machOLinksSharedLean "#!/bin/sh\n".toUTF8 &&
     !Ideil.Engine.Embedded.machOLinksSharedLean ((fakeMachO "x").extract 0 20)) ""
  let left ← Ideil.Engine.Embedded.takePlugins (fps #["/p/libA.dylib", "/p/libB.dylib"])
  check "takePlugins: a process that cannot host plugins gives the import none"
    (left.isEmpty && (← Ideil.Engine.Embedded.pluginsLeftOut.get) == 2) ""
  let preRec : ProjectRecord :=
    { root := "/w", realRoot := "/w", stamp := #[], leanPath := #[], srcPath := #[],
      precompiled := true }
  check "quick start: a precompiled project is served to an engine that cannot load plugins"
    (preRec.serves "/w" #[] "/w/A.lean" (servePrecompiled := true) &&
     !preRec.serves "/w" #[] "/w/A.lean") ""
  let started : SetupResult := { searchPath := fps #["/w/lib"] }
  let late : SetupResult := { started with plugins := fps #["/p/libA.dylib"] }
  let info (hosts : Bool) : ProjectInfo :=
    { setup? := some started, check? := some (Task.pure (.ok late)),
      checkFile? := some "/w/A.lean", hostsPlugins := hosts }
  let vStatic ← (info false).lateVerdict? (some "/w/A.lean")
  let vShared ← (info true).lateVerdict? (some "/w/A.lean")
  check "late answer: plugins count only for an engine that can load them"
    (vStatic == some .same && vShared == some (.restart (restartReason 0 1)))
    s!"{repr vStatic} {repr vShared}"
  -- a static worker given the toolchain's own plugin library elaborates without it
  withTempDir fun tmp => do
    let tmp ← IO.FS.realPath tmp
    let root := tmp / "proj"
    project root #[("A.lean", "example : 1 + 1 = 2 := rfl\n")]
    let lib := (← Ideil.Rt.sysroot) / "lib" / "lean" / "libLake_shared.dylib"
    IO.FS.writeFile (tmp / "answer-A.lean")
      s!"\{\"importArts\": \{}, \"dynlibs\": [], \"plugins\": [\{\"path\": \"{lib}\"}]}\n"
    IO.FS.writeFile (tmp / "release-A.lean") ""
    let lake ← standIn tmp #[]
    withLake lake do
      -- the built-in engine, whatever `workerCommand` would choose
      let static : Ideil.Engine.SharedRuntime.WorkerCmd :=
        { exe := ← Ideil.Engine.Supervised.findWorker }
      let (eng, info) ← createSupervised (← LeanTests.Support.permit .engine)
        (root / "A.lean") (interp := false) (worker? := static)
      try
        eng.openDoc (root / "A.lean") (← IO.FS.readFile (root / "A.lean"))
        let idle ← eng.waitIdle 120000
        let ds ← eng.diagnostics
        check "static worker: a file whose setup lists a plugin is checked without it"
          (idle && ds.isEmpty && (info.setup?.map (·.plugins.size)) == some 1)
          s!"{repr (ds.map (·.message))}"
      finally eng.shutdown
    invalidate root

/-! ## 3. The lookup's threads -/

/-- `lookupEnv`, and the value a stand-in `lake` sees. -/
def threads (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let set? ← IO.getEnv "LEAN_NUM_THREADS"
  let want := set?.getD (toString lookupThreads)
  check "lookup: LEAN_NUM_THREADS for Lake unless the user set it"
    ((← lookupEnv) == (if set?.isSome then #[] else #[("LEAN_NUM_THREADS", some want)])) ""
  let root := tmp / "proj"
  project root #[("A.lean", "def a := 1\n")]
  let log := tmp / "threads.log"
  let lake := tmp / "lake"
  IO.FS.writeFile lake s!"#!/bin/sh
echo \"$1 $2 threads=$LEAN_NUM_THREADS\" >> '{log}'
case \"$1 $2\" in
  'env printenv') printf 'LEAN_PATH=\\nLEAN_SRC_PATH=\\n' ;;
  *) echo '\{\"importArts\": \{}, \"dynlibs\": []}' ;;
esac
"
  discard <| Ideil.Rt.IO.runUngated { cmd := "chmod", args := #["+x", lake.toString] }
  withLake lake do
    discard <| computeFull (← LeanTests.Support.permit .engine) (wsAt root) (root / "A.lean")
  let ls := ((← IO.FS.readFile log).splitOn "\n").filter (!·.isEmpty)
  check s!"lookup: setup-file and lake env run with {want} threads"
    (ls.length == 2 && ls.all (·.endsWith s!"threads={want}")) s!"{ls}"
  invalidate root

/-- Every check of the module. -/
def run (check : Check) : IO Unit := do
  options check
  plugins check
  threads check
  -- the "imports not built" warning: the module and the command (LeanTests/NotBuiltImports.lean)
  LeanTests.NotBuiltImports.run check
  -- the builds that need the app's private Lake, and its cache folder (LeanTests/PrivateLake.lean)
  LeanTests.PrivateLake.run check

end LeanTests.LakeServerSetup
