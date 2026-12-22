/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.Bundled
import Ideil.Engine.Embedded.Plugins
import Ideil.Engine.Worker
import LeanTests.Support.Check
import LeanTests.Support.TempDir

/-!
# The libraries that come with the app: the rules

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.BundledLibs.run`). The
rules of `Ideil.Project.Bundled` on made-up lists and folders: the list that the app reads, where
the app has its libraries, which libraries a file gets and why not, the note on a failed import,
and the refusal of a second copy of a plugin. The engine suite's lane `bundled` opens files that
import the libraries, with the real build (`tests/engine/run.sh`).
-/

namespace LeanTests.BundledLibs

open LeanTests.Support (Check withTempDir)
open Ideil.Project.Bundled

/-- The kernel of the list, and a library that needs it. -/
def kernel : Library :=
  { package := "leancad", plugin? := some "libk.dylib", roots := #["LeanKernel"] }

/-- A library that needs `kernel`. -/
def viewer : Library :=
  { package := "cadview", plugin? := none, roots := #["CadView"], needs := #["leancad"] }

/-- The checks of the list and of `decide`. -/
def rules (check : Check) : IO Unit := do
  let text := "# the libraries\nleancad libk.dylib LeanKernel -\n\ncadview - CadView leancad\n"
  check "bundled: the list gives each library with its plugin, roots and needs"
    (parseList text == #[kernel, viewer]) s!"{repr (parseList text)}"
  check "bundled: a line with a name that is not one path component is skipped"
    ((parseList "a ../x R -\nb x/y R -\nc - .. -\nd - R,S e,..\nok - R -\n").map (·.package) ==
      #["ok"]) ""
  check "bundled: a line with too few or too many parts is skipped"
    ((parseList "a b c\na b c d e\na - - -\n").isEmpty) ""
  let offered (ds : Array (Library × Option Refusal)) := ds.filterMap fun (l, r) =>
    if r.isNone then some l.package else none
  check "bundled: a file with no copy of its own gets every library"
    (offered (decide #[kernel, viewer] (fun _ => false)) == #["leancad", "cadview"]) ""
  let own := decide #[kernel, viewer] (· == "leancad")
  check "bundled: a project with its own kernel gets neither the kernel nor what needs it"
    (own.map (·.2) == #[some .ownCopy, some (.needs "leancad")]) s!"{repr own}"
  let missing := decide #[viewer] (fun _ => false)
  check "bundled: a library whose need is not in the list is not offered"
    (missing.map (·.2) == #[some (.needs "leancad")]) s!"{repr missing}"
  let chain : Library := { package := "c", roots := #["C"], needs := #["cadview"] }
  let deep := decide #[chain, viewer, kernel] (· == "leancad")
  check "bundled: a refusal goes through every step of the needs"
    (deep.map (·.2) == #[some (.needs "cadview"), some (.needs "leancad"), some .ownCopy])
    s!"{repr deep}"
  let other := decide #[kernel, viewer] (fun _ => false) (some (.toolchain "v4.36.0-rc2"))
  check "bundled: another toolchain gets none of them"
    (other.all (·.2 == some (.toolchain "v4.36.0-rc2"))) ""
  check "bundled: a plugin is loaded for the roots of its library and of each library that needs it"
    (triggerRoots #[kernel, viewer] kernel == #["LeanKernel", "CadView"] &&
     triggerRoots #[kernel] kernel == #["LeanKernel"] &&
     triggerRoots #[{ package := "c", roots := #["C"], needs := #["cadview"] }, viewer, kernel]
       kernel == #["LeanKernel", "CadView", "C"]) ""

/-- The checks of the order of the project's entries and the offer's. -/
def order (check : Check) : IO Unit := do
  let o : Offer := { searchPath := #["/app/lean-libs/leancad", "/p/b"] }
  check "bundled: the offer goes after the project's search path, and an entry in both stays once"
    (o.searchPathAfter #["/p/a", "/p/b"] ==
      #[("/p/a" : System.FilePath), "/p/b", "/app/lean-libs/leancad"]) ""
  check "bundled: a loose file's search path is the offer"
    (o.searchPathAfter #[] == o.searchPath) ""
  let k : Ideil.Engine.Embedded.RootedPlugin :=
    { path := "/app/Frameworks/libk.dylib", roots := #["LeanKernel", "CadView"] }
  let own : Ideil.Engine.Embedded.RootedPlugin := { path := "/p/libx.dylib", roots := #["X"] }
  let pluginsFor := Ideil.Engine.Embedded.pluginsFor
  check "bundled: a header that imports the library gets its plugin after the project's"
    (pluginsFor #["/p/libx.dylib"] #[k, own] #[`Init, `LeanKernel.Solid] ==
      #[("/p/libx.dylib" : System.FilePath), "/app/Frameworks/libk.dylib"]) ""
  check "bundled: a header that imports a library that needs it gets the plugin too"
    (pluginsFor #[] #[k] #[`CadView] == #[("/app/Frameworks/libk.dylib" : System.FilePath)]) ""
  check "bundled: a header that does not import the library does not get its plugin"
    (pluginsFor #["/p/libx.dylib"] #[k] #[`Init, `Mathlib.Data, `LeanKernelX] ==
      #[("/p/libx.dylib" : System.FilePath)] && (pluginsFor #[] #[k] #[]).isEmpty) ""
  let wa : Ideil.Engine.Worker.Args := { plugins := #["/p/libx.dylib"], rooted := #[k] }
  let back := Ideil.Engine.Worker.parseArgs {} (wa.toList.toList.drop 1)
  check "bundled: the worker's rooted plugins round-trip apart from Lake's plugins"
    ((back.toOption.map fun b => (b.plugins, b.rooted)) == some (wa.plugins, wa.rooted))
    s!"{wa.toList}"
  check "bundled: a rooted plugin without roots is refused"
    ((Ideil.Engine.Worker.parseArgs {} ["--rooted-plugin", ",", "/x"]) matches .error _) ""

/-- The checks of the note on a failed import. -/
def notes (check : Check) : IO Unit := do
  let r : Ideil.Engine.Range := { start := ⟨0, 0⟩, stop := ⟨0, 17⟩ }
  let err (m : String) : Ideil.Engine.Diagnostic := { range := r, severity := .error, message := m }
  let lean := "unknown module prefix 'LeanKernel'\n\nNo directory 'LeanKernel' or file"
  check "bundled: Lean's message for a missing root names it"
    (mentions lean "LeanKernel" && !mentions lean "Lean" &&
     mentions "object file /x/K.olean of module LeanKernel.Solid does not exist" "LeanKernel" &&
     !mentions "object file of module LeanKernelX does not exist" "LeanKernel") ""
  let ns := notesFor #[(kernel, .toolchain "leanprover/lean4:v4.36.0-rc2")]
    #[err "unrelated", err lean, err lean]
  check "bundled: one note at the failed import, with the reason and what to do"
    (ns.size == 1 && ns.all (fun d => d.range == r && d.severity == .info &&
      (d.message.splitOn "this project uses leanprover/lean4:v4.36.0-rc2").length > 1 &&
      (d.message.splitOn "add leancad to the project's lakefile").length > 1))
    s!"{repr ns}"
  let blank := (Refusal.toolchain "").note kernel
  check "bundled: a toolchain that IDEiL cannot read is said so, not named as empty"
    ((blank.splitOn "IDEiL cannot read the toolchain of this project").length > 1 &&
     (blank.splitOn "uses :").length == 1) blank
  check "bundled: no note when the import of the library did not fail"
    (notesFor #[(kernel, .ownCopy)] #[err "unknown module prefix 'Other'"]).isEmpty ""
  let eng : Ideil.Engine.Engine :=
    { openDoc := fun _ _ => pure (), update := fun _ _ => pure (),
      status := pure { busy := false, progressLine := none, lastError := none, label := "stub" },
      diagnostics := pure #[err lean], goalsAt := fun _ => pure none,
      waitIdle := fun _ => pure true, restart := pure (), shutdown := pure () }
  let ds ← (withNotes #[(kernel, .external)] eng).diagnostics
  check "bundled: the engine's diagnostics end with the note"
    (ds.size == 2 && ds[1]!.message.startsWith "LeanKernel (package leancad) comes with IDEiL") ""

/-- The checks of where the app has its libraries, and of a project's own copy. -/
def folders (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let list := "leancad libk.dylib LeanKernel -\n"
  -- the app bundle: Contents/MacOS, Contents/Resources/lean-libs, Contents/Frameworks
  let app := tmp / "A.app" / "Contents"
  IO.FS.createDirAll (app / "MacOS")
  IO.FS.createDirAll (app / "Resources" / "lean-libs" / "leancad")
  IO.FS.writeFile (app / "Resources" / "lean-libs" / listName) list
  let h ← locateIn (app / "MacOS")
  check "bundled: in the app bundle, the modules are in Resources and the plugins in Frameworks"
    (h.any fun h => h.dir == app / "Resources" / "lean-libs" &&
      h.natives == app / "Frameworks" && h.libs == #[kernel] &&
      h.oleans kernel == app / "Resources" / "lean-libs" / "leancad" &&
      h.pluginOf? kernel == some (app / "Frameworks" / "libk.dylib")) s!"{repr h}"
  -- Lake's build folder: bin, lean-libs, lib
  let build := tmp / "build"
  IO.FS.createDirAll (build / "bin")
  IO.FS.createDirAll (build / "lean-libs")
  IO.FS.writeFile (build / "lean-libs" / listName) list
  let hb ← locateIn (build / "bin")
  check "bundled: in Lake's build folder, the plugins are in lib"
    (hb.any fun h => h.dir == build / "lean-libs" && h.natives == build / "lib") s!"{repr hb}"
  -- a list that is a link is not read, and nothing else is tried in its place
  let bad := tmp / "bad"
  IO.FS.createDirAll (bad / "bin")
  IO.FS.createDirAll (bad / "lean-libs")
  discard <| IO.Process.output
    { cmd := "ln", args := #["-s", (build / "lean-libs" / listName).toString,
                             (bad / "lean-libs" / listName).toString] }
  check "bundled: a list that is a symbolic link is not read"
    (← locateIn (bad / "bin")).isNone ""
  check "bundled: a program with no libraries beside it gets none"
    (← locateIn tmp).isNone ""
  check "bundled: the folder above a program is read only for a program in MacOS or bin"
    (candidates "/p/q/tool" == #[("/p/q/tool/lean-libs" : System.FilePath)] &&
     candidates "/A.app/Contents/MacOS" ==
       #[("/A.app/Contents/Resources/lean-libs" : System.FilePath),
         "/A.app/Contents/MacOS/lean-libs"]) ""
  -- the terminal editor beside the bundle: a link to the bundle's folder, the plugins in the bundle
  let out := tmp / "dist"
  IO.FS.createDirAll out
  discard <| IO.Process.output
    { cmd := "ln",
      args := #["-s", "../A.app/Contents/Resources/lean-libs", (out / "lean-libs").toString] }
  let he ← locateIn out
  check "bundled: the terminal editor beside the bundle finds the bundle's libraries and plugins"
    (he.any fun h => h.dir == app / "Resources" / "lean-libs" && h.natives == app / "Frameworks")
    s!"{repr he}"
  -- a project's own copy: by package name, by a built root, by a source root
  let proj (name : String) : IO Ideil.Project.Workspace := do
    let root := tmp / name
    IO.FS.createDirAll root
    IO.FS.writeFile (root / "lakefile.toml") s!"name = \"{name}\"\n"
    return { root, lakefile := root / "lakefile.toml", name, toolchain? := none }
  let bare ← proj "bare"
  check "bundled: a loose file and a project without the library do not provide it"
    (!(← provides none #[] kernel) && !(← provides (some bare) #[] kernel)) ""
  let named ← proj "leancad"
  check "bundled: the library's own package provides it" (← provides (some named) #[] kernel) ""
  let src ← proj "src"
  IO.FS.writeFile (src.root / "LeanKernel.lean") "def x := 1\n"
  check "bundled: a project with the source of a root provides it, built or not"
    (← provides (some src) #[] kernel) ""
  -- a folder with the name of a root that holds nothing is no copy of the library
  let empty ← proj "empty"
  IO.FS.createDirAll (empty.root / "LeanKernel")
  check "bundled: an empty folder with the name of a root provides nothing"
    (!(← provides (some empty) #[] kernel)) ""
  IO.FS.writeFile (empty.root / "LeanKernel" / ".DS_Store") ""
  check "bundled: nor does one with only the Finder's own file"
    (!(← provides (some empty) #[] kernel)) ""
  IO.FS.writeFile (empty.root / "LeanKernel" / "Surf.lean") "def x := 1\n"
  check "bundled: a folder of a root with a module in it provides the library"
    (← provides (some empty) #[] kernel) ""
  let dep ← proj "dep"
  IO.FS.createDirAll (tmp / "olean" / "LeanKernel")
  check "bundled: a folder of the project's search path with a root provides it"
    (← provides (some dep) #[tmp / "olean"] kernel) ""
  let man ← proj "man"
  IO.FS.writeFile man.manifest
    "{\"version\": \"1.1.0\", \"packagesDir\": \".lake/packages\", \"packages\": \
      [{\"type\": \"git\", \"name\": \"leancad\", \"rev\": \"0\"}], \"name\": \"man\"}"
  check "bundled: a project whose manifest names the library's package provides it"
    (← provides (some man) #[] kernel) ""
  let broken ← proj "broken"
  IO.FS.writeFile broken.manifest "{\"packages\": [{\"name\": "
  check "bundled: a malformed manifest provides nothing and throws nothing"
    (!(← provides (some broken) #[] kernel)) ""
  let reqToml ← proj "reqtoml"
  IO.FS.writeFile reqToml.lakefile
    "name = \"reqtoml\"\n\n[[require]]\nname = \"leancad\"\ngit = \"https://example.com/x\"\n"
  let reqLean ← proj "reqlean"
  let reqLeanFile := reqLean.root / "lakefile.lean"
  IO.FS.writeFile reqLeanFile
    "import Lake\nopen Lake DSL\npackage reqlean\n\
      require \"netrondev\" / \"leancad\" @ git \"main\"\n"
  check "bundled: a project whose lakefile requires the package provides it, before Lake's manifest"
    ((← provides (some reqToml) #[] kernel) &&
     (← provides (some { reqLean with lakefile := reqLeanFile }) #[] kernel)) ""
  let srcd ← proj "srcd"
  IO.FS.writeFile srcd.lakefile "name = \"srcd\"\n\n[[lean_lib]]\nname = \"K\"\nsrcDir = \"src\"\n"
  IO.FS.createDirAll (srcd.root / "src")
  IO.FS.writeFile (srcd.root / "src" / "LeanKernel.lean") "def x := 1\n"
  check "bundled: a project with the source of a root in a source folder it names provides it"
    (← provides (some srcd) #[] kernel) ""

/-- The checks of what a lakefile requires and the source folders it names. -/
def lakefiles (check : Check) : IO Unit := do
  let lean := "import Lake\nopen Lake DSL\npackage p where\n  srcDir := \"src\"\n\
    require leancad from git \"https://example.com/l\" @ \"main\"\n\
    require «other» from \"../o\"\nrequire \"scope\" / \"third\" @ git \"v1\"\n\
    lean_lib A where\n  srcDir := \"../out\"\n"
  let (names, dirs) := lakefileDecls "lakefile.lean" lean
  check "bundled: the requires and source folders of a lakefile.lean"
    (names == #["leancad", "other", "third"] && dirs == #[("src" : System.FilePath)])
    s!"{names} {dirs}"
  let toml := "name = \"p\"\nsrcDir = \"./lib/src\"\n\n[[require]]\nname = \"leancad\"\n\n\
    [[lean_lib]]\nname = \"A\"\nsrcDir = \"/abs\"\n"
  let (tn, td) := lakefileDecls "lakefile.toml" toml
  check "bundled: the requires and source folders of a lakefile.toml, none outside the package"
    (tn == #["leancad"] && td == #[("lib/src" : System.FilePath)]) s!"{tn} {td}"
  check "bundled: a lakefile.toml that the reader refuses names nothing"
    (lakefileDecls "lakefile.toml" "[[require]\nname = " == (#[], #[])) ""

/-- The check of a second copy of a plugin. -/
def clash (check : Check) : IO Unit := do
  let before ← Ideil.Engine.Embedded.loadedPlugins.get
  Ideil.Engine.Embedded.loadedPlugins.set #["/app/Frameworks/libk.dylib"]
  try
    let again ← Ideil.Engine.Embedded.pluginClash? #["/app/Frameworks/libk.dylib"]
    let other ← Ideil.Engine.Embedded.pluginClash? #["/proj/.lake/build/lib/libk.dylib"]
    let twice ← Ideil.Engine.Embedded.pluginClash? #["/a/libz.dylib", "/b/libz.dylib"]
    check "bundled: a second copy of a loaded plugin, or two copies at once, are refused"
      (again.isNone && other.any (·.startsWith "libk.dylib is already loaded") && twice.isSome)
      s!"{again} {other} {twice}"
  finally
    Ideil.Engine.Embedded.loadedPlugins.set before

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  rules check
  order check
  notes check
  lakefiles check
  folders check
  clash check

end LeanTests.BundledLibs
