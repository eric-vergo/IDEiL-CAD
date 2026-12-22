/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.CadPrepared
import Ideil.Project.Build
import LeanTests.LakeReuse
import LeanTests.Support.Check
import LeanTests.Support.TempDir

/-!
# The app's private Lake: the builds that need it, and its folder in the cache

Run from `LeanTests/LakeServerSetup.lean`'s `run` (`ideil-engine-test`).

1. **The need** (`needs`): from the sources of a project, which build compiles a module over a
   library of the app, and what imports it: the default targets, a named module, a package, a
   lakefile that cannot be read whole, and a project with its own copy.
2. **The advice** (`advice`): the warning about imports that are not built names Build (F7) when
   Build runs the private Lake and brings them up to date, else the command for a terminal.
3. **The cache folder** (`folder`): which folders a preparation removes there, with small stand-ins
   for the private Lakes: names, links, launchers, holds and running programs.

Build itself with an application folder is in `tests/pty/test_project_settings.py`, and the folder
of a real private Lake in `tests/engine/cad_hosts.py`.
-/

namespace LeanTests.PrivateLake

open LeanTests.Support (Check withTempDir)
open LeanTests.LakeReuse (wsAt)
open Ideil.Project Ideil.Engine

/-! ## 1. The need -/

/-- The libraries of the app, as its list gives them. -/
def libraries : Array Bundled.Library :=
  #[{ package := "leancad", roots := #["LeanKernel"] },
    { package := "cadview", roots := #["CadView"], needs := #["leancad"] }]

/-- Write each file (path, text) below `root`, with its folders. -/
def write (root : System.FilePath) (files : Array (String × String)) : IO Unit := do
  for (name, text) in files do
    let file := root / name
    if let some dir := file.parent then IO.FS.createDirAll dir
    IO.FS.writeFile file text

/-- Make the symbolic link `link` to `target`. -/
def makeLink (target link : System.FilePath) : IO Unit := do
  let made ← IO.Process.output { cmd := "ln", args := #["-s", target.toString, link.toString] }
  unless made.exitCode == 0 do throw (IO.userError s!"ln: {made.stderr}")

/-- What a build of `targets` needs of the app's libraries. -/
def needs (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "proj"
  let lakefile (more : String) := "name = \"p\"\ndefaultTargets = [\"Parts\"]\n\n[[lean_lib]]\n\
    name = \"Parts\"\n" ++ more
  write root #[("lakefile.toml", lakefile ""), ("lean-toolchain", s!"{ideilToolchain}\n"),
    ("Parts.lean", "import Parts.Plain\nimport Parts.Deep\n"),
    ("Parts/Plain.lean", "import Std\ndef Parts.a := 1\n"),
    ("Parts/Deep.lean", "import Parts.Plain\n"),
    ("Alone.lean", "import CadView\n"), ("Over.lean", "import LeanKernel.Solid\n")]
  let ws := wsAt root
  let need (targets : Array String := #[]) := overLibrary? ws libraries targets
  let expect (name : String) (want : Option (String × String)) (targets : Array String := #[]) :
      IO Unit := do
    let got ← need targets
    check s!"private Lake: {name}" (got == want) s!"{got}"
  expect "a build whose modules import no library of the app does not need it" none
  expect "a named module is asked for, and not the default targets" (some ("CadView", "Alone"))
    #["Alone"]
  expect "each library of the app counts" (some ("LeanKernel.Solid", "Over")) #["Over"]
  write root #[("Parts/Deep.lean", "/- a -/\nimport Parts.Plain -- b\nimport CadView.Cad\n")]
  expect "a default module that leads to a library needs it, and is named"
    (some ("CadView.Cad", "Parts.Deep"))
  -- through a package of the project
  write root #[("Parts/Deep.lean", "import Gears.Wheel\n"),
    ("lake-manifest.json", "{\"version\": \"1.1.0\", \"packagesDir\": \".lake/packages\",\n\
      \"packages\": [{\"type\": \"git\", \"name\": \"gears\", \"url\": \"u\", \"rev\": \"r\"}],\n\
      \"name\": \"p\", \"lakeDir\": \".lake\"}\n"),
    (".lake/packages/gears/Gears/Wheel.lean", "import Gears.Tooth\n"),
    (".lake/packages/gears/Gears/Tooth.lean", "module\npublic meta import CadView\n")]
  expect "a module of a package that leads to a library counts" (some ("CadView", "Gears.Tooth"))
  -- a source that is a link
  write root #[(".lake/packages/gears/Gears/Tooth.lean", ""), ("Parts/Deep.lean", "")]
  write tmp #[("elsewhere/Tooth.lean", "import CadView\n")]
  IO.FS.removeFile (root / "Parts" / "Deep.lean")
  makeLink (tmp / "elsewhere" / "Tooth.lean") (root / "Parts" / "Deep.lean")
  expect "a linked source is read through its link" (some ("CadView", "Parts.Deep"))
  IO.FS.removeFile (root / "Parts" / "Deep.lean")
  write root #[("Parts/Deep.lean", "import Parts.Plain\n")]
  expect "it is not needed after the import is gone" none
  -- default targets that the text of the lakefile does not show whole: every source counts
  write root #[("lakefile.toml", lakefile "srcDir = \".\"\n"), ("Over.lean", "")]
  let all ← need
  check "private Lake: with default targets that cannot be read, every file of the project counts"
    (all == some ("CadView", "Alone.lean")) s!"{all}"
  -- the project's own copy of a library
  write root #[("lakefile.toml", lakefile ""), ("CadView.lean", "def own := 1\n"),
    ("Parts/Deep.lean", "import CadView\n")]
  expect "a project with its own copy of a library does not need it" none
  check "private Lake: a program outside an application folder leaves each build to the \
      toolchain's Lake"
    (!(← canPrepareLake) && (← buildLake ws "/t/bin/lake" #["Alone"]) == .toolchain) ""
  let lines := #["$ lake build --no-ansi", s!"Parts.Deep imports CadView, {appLakeNote}",
    "$ /A.app/Contents/MacOS/cad-entry --lake /t build --no-ansi"]
  check "private Lake: the reason for it is not the error of a build that says nothing"
    (lastErrorLine? lines == none &&
      lastErrorLine? (lines.push "it broke") == some "it broke") s!"{lastErrorLine? lines}"

/-! ## 2. The advice -/

/-- When the warning about an import that is not built names Build (F7). -/
def advice (check : Check) : IO Unit := do
  let app : System.FilePath := "/A.app/Contents/MacOS"
  let said (lines : List String) (inDefault? : Option Bool)
      (bin? : Option System.FilePath := some app) : String :=
    let private? := privateAdvice? ("\n".intercalate lines) inDefault? bin? "/t" "/p" "/p/F.lean"
    notBuiltMessage (some "A") inDefault? private?
  let hint := CadInstall.privateLakeHint
  let command := "imports not built: A; run in a terminal: cd '/p' && \
    '/A.app/Contents/MacOS/cad-entry' --lake '/t' lean '/p/F.lean'"
  let f7 := "imports not built: A; run build (F7)"
  let expect (name got want : String) : IO Unit :=
    check s!"private Lake: {name}" (got == want) got
  expect "Build (F7) for a module of the default targets over a library" (said [hint] (some true))
    f7
  expect "the command for a module outside the default targets" (said [hint] (some false)) command
  expect "the command when the default targets are not known" (said [hint] none) command
  expect "the command when only the file's own run repeats the import"
    (said [hint, CadInstall.privateFileHint] (some true)) command
  expect "no command from a program outside an application folder"
    (said [hint] (some true) (some "/src/.lake/build/bin"))
    "imports not built: A; only the private Lake of an installed IDEiL builds it"
  expect "the usual words when the private Lake says nothing" (said ["✖ A"] (some false))
    "imports not built: A is outside the default target; run lake build A"

/-! ## 3. The cache folder -/

/-- The folders that a preparation removes from the cache folder, and those that it leaves. -/
def folder (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let cache := tmp / "cad-lake"
  let a := CadPrepared.folderName "launcher one" "/t"
  check "private Lake: another launcher, and another toolchain, have folders of their own"
    (a != CadPrepared.folderName "launcher two" "/t" &&
      a != CadPrepared.folderName "launcher one" "/u" &&
      a == CadPrepared.folderName "launcher one" "/t") a
  let entries := #["0123456789abcdef-0123456789abcdef", "0123456789abcdef-0123456789abcdef.12",
    "0123456789abcdef-0123456789abcdeF", "0123456789abcdef-0123456789abcde",
    "0123456789abcdef-0123456789abcdef.x", "0123456789abcdef-0123456789abcdef.1.2",
    "0123456789abcdef", "notes", ".", ""].map CadPrepared.entry?
  check "private Lake: only names of the app's own form are read"
    (CadPrepared.entry? a == some .lake &&
      entries == #[some .lake, some (.part 12)] ++ Array.replicate 8 none) s!"{repr entries}"
  -- Two launchers: one that is still in its place, and one that an update replaced.
  write tmp #[("app/cad-entry", "present"), ("old/cad-entry", "after the update")]
  let hash (text : String) := Ideil.Rt.sha256Bytes text.toUTF8
  let name (c : Char) := String.ofList (List.replicate 16 c ++ '-' :: List.replicate 16 c)
  let lake (c : Char) (launcher : String) (origin? : Option System.FilePath) : IO Unit := do
    write (cache / name c) #[("bin/lake", "a program"), ("launcher.sha256", hash launcher)]
    if let some origin := origin? then
      IO.FS.writeFile (cache / name c / CadPrepared.originName) origin.toString
  lake '0' "new" (tmp / "new" / "cad-entry")
  lake '1' "before the update" (tmp / "old" / "cad-entry")
  lake '2' "gone" (tmp / "gone" / "cad-entry")
  lake '3' "present" (tmp / "app" / "cad-entry")
  lake '4' "names no launcher" none
  lake '5' "held" none
  lake '6' "runs" none
  write (cache / name '7') #[("bin/lake", "a program")]
  -- not the app's: another name, a link out of the cache folder, a file
  write tmp #[("cad-lake/notes/bin/lake", "a program"), ("outside/launcher.sha256", hash "x"),
    ("outside/bin/lake", "a program")]
  makeLink (tmp / "outside") (cache / name '8')
  IO.FS.writeFile (cache / name '9') "a file"
  let me ← IO.Process.getPID
  write (cache / s!"{name 'a'}.{me}") #[("bin/lean", "half made")]
  write (cache / s!"{name 'b'}.{Ideil.Rt.IO.maxPid}") #[("bin/lean", "half made")]
  let some held ← CadPrepared.hold? (cache / name '5')
    | check "private Lake: a run holds its folder" false ""
  check "private Lake: a run gets no hold of a folder that is not there, or has no program"
    ((← CadPrepared.hold? (cache / name 'c')).isNone &&
      (← CadPrepared.hold? (tmp / "app")).isNone) ""
  let programs := #["/usr/bin/other", (cache / name '6' / "bin" / "lake").toString]
  let gone ← CadPrepared.clean cache (name '0') programs
  let want := #[name '1', name '2', name '4', s!"{name 'b'}.{Ideil.Rt.IO.maxPid}"]
  check "private Lake: a preparation removes what no installation, run or process uses"
    (gone == want) s!"{gone}"
  let left ← Ideil.Rt.IO.listDir cache
  let keep := #[name '0', name '3', name '5', name '6', name '7', name '8', name '9',
    s!"{name 'a'}.{me}", "notes"]
  check "private Lake: it leaves the rest, and nothing of its own" (left == keep) s!"{left}"
  check "private Lake: nothing outside the folder is touched"
    ((← IO.FS.readFile (tmp / "outside" / "bin" / "lake")) == "a program" &&
      (← Ideil.Rt.IO.isLink (cache / name '8'))) ""
  held.unlock
  let later ← CadPrepared.clean cache (name '0') #[]
  check "private Lake: a folder goes after its run has ended" (later == #[name '5', name '6'])
    s!"{later}"

/-- Every check of the module. -/
def run (check : Check) : IO Unit := do
  needs check
  advice check
  folder check

end LeanTests.PrivateLake
