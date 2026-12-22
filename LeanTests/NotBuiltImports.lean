/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.Engines
import Ideil.Project.DefaultTarget
import Ideil.UI.EngineBridge
import LeanTests.LakeReuse
import LeanTests.Support.Check
import LeanTests.Support.TempDir
import LeanTests.Support.Permits
import Ideil.UI.Panel

/-!
# The "imports not built" warning names the module and the command that builds it

Run from `LeanTests/LakeServerSetup.lean`'s `run` (`ideil-engine-test`). The reader of the default
targets has its own checks in the stub suite (`LeanTests.LakefileDefaults`).

1. **The message** (`message`): Lake's out-of-date modules read from its `✖ … Building M` lines;
   the three forms of the warning.
2. **A project** (`project`): a fixture whose default target imports one module and not another;
   the first unbuilt import of a file is named, with Build (F7) for the first and
   `lake build <Module>` for the second; a dependency's module gets the explicit command.
3. **Early and late** (`paths`), with the stand-in `lake` exiting 3: the first file's own lookup
   shows the named warning; a later file whose engine started from the project record gets it
   late, from its `setup-file` behind the engine, and the editor's message line shows it.
4. **Facets** (`facets`), with the toolchain's `lake`: after a build of a precompiled library alone,
   the advised commands bring its shared libraries, and each of them is one that Lake runs.
-/

namespace LeanTests.NotBuiltImports

open LeanTests.Support (Check withTempDir)
open LeanTests.LakeReuse (wsAt standIn withLake waitUntil)
open Ideil.Project Ideil.Project.DefaultTarget Ideil.UI

/-! ## 1. The message -/

/-- Lake's out-of-date lines and the three forms of the warning. -/
def message (check : Check) : IO Unit := do
  let out := "✖ [3843/3940] Building PrimeNumberTheoremAnd.IEANTN.KLN\n\
    error: target is out-of-date and needs to be rebuilt\n\
    ⚠ [3938/4034] Replayed LeanCert.Core.Expr\nwarning: LeanCert/Core/Expr.lean: imports\n\
    ✖ [4297/4298] Building PrimeNumberTheoremAnd.IEANTN.FKS2Cor24TrustedNumerics\n\
    error: target is out-of-date and needs to be rebuilt\n\
    Some required targets logged failures:\n- PrimeNumberTheoremAnd.IEANTN.KLN\n"
  check "lakeUnbuilt: the modules of Lake's ✖ Building lines, in order"
    (lakeUnbuilt out == #["PrimeNumberTheoremAnd.IEANTN.KLN",
      "PrimeNumberTheoremAnd.IEANTN.FKS2Cor24TrustedNumerics"]) s!"{lakeUnbuilt out}"
  check "notBuiltMessage: F7 inside the default target, lake build outside or unknown"
    (notBuiltMessage (some "A.B") (some true) == "imports not built: A.B; run build (F7)" &&
     notBuiltMessage (some "A.C") (some false) ==
       "imports not built: A.C is outside the default target; run lake build A.C" &&
     notBuiltMessage (some "D.E") none == "imports not built: D.E; run lake build D.E" &&
     notBuiltMessage none (some true) == notBuiltWarning) ""
  check "notBuiltMessage: a job of one facet of a module is asked for as such"
    ([some true, some false, none].all fun d =>
      notBuiltMessage (some "A.B:c.o") d ==
        "imports not built: A.B:c.o; run lake build +A.B:c.o") ""
  check "notBuiltMessage: a job of a facet of a library is asked for as it is named"
    (notBuiltMessage (some "Ab:shared") none ==
      "imports not built: Ab:shared; run lake build Ab:shared") ""
  check "notBuiltMessage: what the stock Lake cannot do gets the private command, or why not"
    (notBuiltMessage (some "A.B") (some true) (some (.ok "cmd")) ==
       "imports not built: A.B; run in a terminal: cmd" &&
     notBuiltMessage none none (some (.ok "cmd")) == "imports not built: run in a terminal: cmd" &&
     notBuiltMessage (some "A.C") (some false) (some (.error "why")) ==
       "imports not built: A.C; why") ""
  let command (bin : System.FilePath) :=
    privateCommand bin "/t c" "/p's $x" "/p's $x/F.lean"
  check "privateCommand: an installed app, with every path quoted for the shell"
    ((command "/A b.app/Contents/MacOS").toOption ==
      some "cd '/p'\\''s $x' && '/A b.app/Contents/MacOS/cad-entry' --lake '/t c' lean \
        '/p'\\''s $x/F.lean'") s!"{(command "/A b.app/Contents/MacOS").toOption}"
  check "privateCommand: none without an installed app"
    ((command "/src/.lake/build/bin").toOption == none) ""

/-! ## 2. A project -/

/-- A project at `root` whose default target `P` (root `P`) imports `P.In` and not `P.Out`; files
`F.lean` (imports `P.Out`), `G.lean` (imports `P.In`), `H.lean` (imports `Dep.X`, a dependency's
module), `K.lean` (imports `Init` and `P.In`). Nothing is built. -/
def fixture (root : System.FilePath) : IO Unit := do
  IO.FS.createDirAll (root / "P")
  IO.FS.createDirAll (root / ".lake" / "build" / "lib" / "lean")
  IO.FS.writeFile (root / "lakefile.toml")
    "name = \"p\"\ndefaultTargets = [\"P\"]\n\n[[lean_lib]]\nname = \"P\"\n"
  IO.FS.writeFile (root / "lean-toolchain") s!"{ideilToolchain}\n"
  IO.FS.writeFile (root / "P.lean") "import P.In\n"
  IO.FS.writeFile (root / "P" / "In.lean") "def P.i := 1\n"
  IO.FS.writeFile (root / "P" / "Out.lean") "def P.o := 1\n"
  IO.FS.writeFile (root / "F.lean") "import P.Out\n\n/-! the file -/\ndef f := P.o\n"
  IO.FS.writeFile (root / "G.lean") "import P.In\ndef g := P.i\n"
  IO.FS.writeFile (root / "H.lean") "import Dep.X\n"
  IO.FS.writeFile (root / "K.lean") "import Init\nimport P.In\n"

/-- The named module and the command, from the files' headers and the build folders. -/
def project (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "proj"
  fixture root
  let ws := wsAt root
  check "closure: the default target's root and what it imports, not the rest"
    ((← closure root #[.one "P"]).toList.length == 2 &&
     (← inDefault? ws "P.In") == some true && (← inDefault? ws "P.Out") == some false) ""
  let f ← notBuiltFor ws (root / "F.lean") ""
  check "not built, outside the default target: the module and lake build <Module>"
    (f == "imports not built: P.Out is outside the default target; run lake build P.Out") f
  let g ← notBuiltFor ws (root / "G.lean") ""
  check "not built, inside the default target: the module and Build (F7)"
    (g == "imports not built: P.In; run build (F7)") g
  let h ← notBuiltFor ws (root / "H.lean") ""
  check "not built, a dependency's module: the explicit command"
    (h == "imports not built: Dep.X; run lake build Dep.X") h
  let k ← notBuiltFor ws (root / "K.lean") ""
  check "not built: the toolchain's own modules count as built" (k.contains "P.In") k
  -- built: the olean is there; Lake's own report names the next one
  IO.FS.createDirAll (root / ".lake" / "build" / "lib" / "lean" / "P")
  IO.FS.writeFile (root / ".lake" / "build" / "lib" / "lean" / "P" / "In.olean") ""
  let g2 ← notBuiltFor ws (root / "G.lean")
    "✖ [3/4] Building P.Deep\nerror: target is out-of-date"
  check "not built: imports all have .olean files: the module Lake reports"
    (g2 == "imports not built: P.Deep; run lake build P.Deep") g2
  -- the app's CadView is on no folder of the project: it is not the module that is out of date
  IO.FS.writeFile (root / "L.lean") "import CadView\nimport P.In\nimport P.Out\n"
  let stale (m : String) := s!"✖ [3/4] Building {m}\nerror: target is out-of-date"
  let named (report : String) := firstUnbuilt? ws (root / "L.lean") report
  check "after CadView: the direct import that Lake reports"
    ((← named (stale "P.Out")) == some "P.Out") s!"{← named (stale "P.Out")}"
  check "after CadView: a module below the direct imports that Lake reports"
    ((← named (stale "P.Deep")) == some "P.Deep") s!"{← named (stale "P.Deep")}"
  check "no report: the first import with no .olean, CadView left out"
    ((← named "") == some "P.Out") s!"{← named ""}"
  IO.FS.writeFile (root / "M.lean") "import CadView\nimport LeanKernel.Surf\n"
  let none ← notBuiltFor ws (root / "M.lean") ""
  check "no report, only the app's libraries: no module is named" (none == notBuiltWarning) none
  IO.FS.writeFile (root / "CadView.lean") "def own := 1\n"
  let own ← firstUnbuilt? ws (root / "M.lean") ""
  check "a project with its own module CadView has it named" (own == some "CadView") s!"{own}"

/-! ## 3. Early and late -/

/-- The warning from the first file's own lookup, and late for a file started from the record. -/
def paths (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "proj"
  fixture root
  IO.FS.writeFile (root / "A.lean") "def a := 1\n"
  let lake ← standIn tmp #[root / ".lake" / "build" / "lib" / "lean"]
  let ws := wsAt root
  let lakeErr := "✖ [2/3] Building P.Out\nerror: target is out-of-date and needs to be rebuilt\n"
  let outside := "imports not built: P.Out is outside the default target; run lake build P.Out"
  withLake lake do
    -- early: the file's own lookup
    IO.FS.writeFile (tmp / "release-F.lean") ""
    IO.FS.writeFile (tmp / "unbuilt-F.lean") lakeErr
    let r ← computeSearchPath (← LeanTests.Support.permit .engine) ws (root / "F.lean")
    check "early: the first file's own lookup names the module and the command"
      (r.warning? == some outside) s!"{r.warning?}"
    invalidate root
    -- the record from a clean first file
    IO.FS.writeFile (tmp / "release-A.lean") ""
    let (ea, _) ← createSupervised (← LeanTests.Support.permit .engine) (root / "A.lean")
    ea.shutdown
    -- late: F starts from the record, its setup-file behind it answers "not built"
    try IO.FS.removeFile (tmp / "release-F.lean") catch _ => pure ()
    let (ef, inf) ← createSupervised (← LeanTests.Support.permit .engine) (root / "F.lean")
    let fromRecord := (inf.setup?.map (·.source)) == some "project"
    IO.FS.writeFile (tmp / "release-F.lean") ""
    if let some t := inf.check? then waitUntil (IO.hasFinished t)
    let done ← match inf.check? with
      | some t => IO.hasFinished t
      | none => pure false
    let v ← inf.lateVerdict? (some (root / "F.lean"))
    ef.shutdown
    check "late: a file started from the record gets the named warning from its check"
      (fromRecord && done && v == some (.warn outside)) s!"{fromRecord} {done} {repr v}"
    -- late, in the editor: the message line
    try IO.FS.removeFile (tmp / "release-F.lean") catch _ => pure ()
    let file := root / "F.lean"
    let (doc, buf) ← Ideil.Core.Document.load file
    let s : State := { docs := #[({ doc, buf } : EditorDoc).withLang], cols := 120, rows := 30,
                       tree := { root } }
    let br ← EngineBridge.new { kind := .supervised, checker := .off } file
    let hk := EngineBridge.hooks br
    hk.onOpen s
    let msgs ← IO.mkRef (#[] : Array String)
    let step : IO Unit := do
      for u in ← hk.poll s do
        if let some m := u.message then msgs.modify (·.push m)
    for _ in [0:5] do
      step
      IO.sleep 20
    IO.FS.writeFile (tmp / "release-F.lean") ""
    waitUntil (do step; return (← msgs.get).contains s!"project: {outside}") 60000
    let shown := (← msgs.get).contains s!"project: {outside}"
    hk.onQuit
    check "late, in the editor: the message line shows the named warning"
      shown s!"{← msgs.get}"
  invalidate root

/-! ## 4. Facets -/

/-- A precompiled library that is built without its shared libraries. -/
def facets (check : Check) : IO Unit := withTempDir fun tmp => do
  let root := (← IO.FS.realPath tmp) / "p"
  IO.FS.createDirAll root
  IO.FS.writeFile (root / "lakefile.toml")
    "name = \"p\"\n\n[[lean_lib]]\nname = \"Dimensions\"\nprecompileModules = true\n"
  IO.FS.writeFile (root / "lean-toolchain") s!"{ideilToolchain}\n"
  IO.FS.writeFile (root / "Dimensions.lean") "def height : Nat := 4\n"
  IO.FS.writeFile (root / "A.lean") "import Dimensions\n"
  let some ws ← engineWorkspace? (root / "A.lean") | throw (IO.userError "no workspace found")
  let lake := (← lakeFor ws).toString
  let run (args : Array String) : IO UInt32 := do
    return (← IO.Process.output { cmd := lake, args, cwd := some root }).exitCode
  unless (← run #["build", "Dimensions"]) == 0 do throw (IO.userError "lake build Dimensions")
  let mut advised : Array String := #[]
  let mut warning := none
  for _ in [:4] do
    invalidate root
    let r ← computeSearchPath (← LeanTests.Support.permit .engine) ws (root / "A.lean")
    warning := r.warning?
    let some w := warning | break
    let [_, target] := w.splitOn "; run lake build " | break
    advised := advised.push target
    unless (← run #["build", target]) == 0 do break
  check "facets: each advised command is one that Lake runs, and the last one leaves no warning"
    (warning.isNone && advised.any (·.startsWith "+Dimensions:")) s!"{advised} {warning}"

/-- Every check of the module. -/
def run (check : Check) : IO Unit := do
  message check
  project check
  paths check
  facets check

end LeanTests.NotBuiltImports
