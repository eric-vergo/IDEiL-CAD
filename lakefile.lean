/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lake

/-!
# The IDEiL build

The Lake build of IDEiL: the Lean libraries, the C and Objective-C objects under `c/`, the
executables, and the test libraries. `lake build` builds the default targets: the `Ideil` library,
the terminal editor `ideil` and the engine `ideil-engine`. Each other target is built by name, for
example `lake build ideil-gui ideil-test ideil-gui-test`.

## Targets

* `Ideil` (library): the editor, the runtime layer, the kernel and engine, projects. Its C shims
  (`c/ideil_term.c`, `c/ideil_pty.c`, `c/ideil_net.c`, `c/ideil_sys.c`, `c/ideil_signal.c`,
  `c/ideil_errlog.c`, `c/ideil_flush.c`, `c/ideil_rmtree.c`, `c/ideil_recdir.c`) make the static
  library `libideil_c`.
  Lake links it into each executable of the package.
* `ideil`: the terminal editor and command line (`Main.lean`), the test build.
* `ideil-engine`: the elaboration engine. The editor also starts it as a supervised worker
  (`--serve`).
* `IdeilGui` (library) and `ideil-gui`: the macOS GUI shell, the test build. The library is Lean
  only, and builds on all platforms. The executable links the C and Objective-C objects of the GUI
  and the macOS frameworks (AppKit, Metal, WebKit), and is not a default target.
* `ideil-product`, `ideil-gui-product`: the same two programs as the product, which
  `scripts/bundle-app.sh` includes. They obey none of the test hooks (`Ideil.Rt.TestHooks`). The
  GUI links none of the C test objects (`ideil_gui_hooks_a`), but links `c/ideil_gui_nohooks.c`.
* `ideil-test`, `ideil-gui-test`, `ideil-engine-test`, `ideil-kernel-test`, `ideil-rt-test`,
  `ideil-interp-test`: the test executables (`ideil-gui-test` runs the GUI over the stub backend,
  with no window). `ideil-features` and `ideil-doc-check` are report tools that the QA scripts run.
* `LeanTests`: a library that only exists so that Lake builds the test modules that the test
  executables import (each module under `LeanTests/`).

## C and Objective-C objects

Each object is one row of a `c_objects` table. `| <target> "<file>"` compiles `c/<file>` to
`<buildDir>/c/<file stem>.o` through `cObj`, with the system C compiler (`cc`). The `leanc` of the
toolchain has no libc headers on Linux. The flags are `-O2 -fPIC -Werror` first (a warning fails
the build), then the flags of the group of the table from the `CFlags` namespace.
`scripts/purity-check.sh` checks that each row goes through `cObj`. A new C file is one row in the
table of its flag group. For the GUI, it is also one entry in the `moreLinkObjs` of `ideil-gui`, or
in the archive `ideil_gui_extra_a`. Each C file stays under 100 lines (`docs/PURITY.md`).

Lake tracks a source file, but not the headers that it includes, so `cObj` adds them itself.
`localHeaders` follows the `#include "…"` lines of the source and of its headers. The hashes of the
contents of those headers join the trace of the object. An edit of `c/ideil_gui.h` rebuilds exactly
the objects that include it. A touch of a file without a change rebuilds nothing.

## Two builds of one tree

The executables that the suites run (`ideil`, `ideil-gui`) are the **test build**. Their roots
(`Main.lean`, `IdeilGui/Main.lean`) install the test hooks before anything else
(`Ideil.Rt.TestBuild`). `ideil-gui` links the C test objects (`ideil_gui_hooks_a`: injected input,
background and watched instances, the page queries of scripts).

The **product** (`ideil-product`, `ideil-gui-product`) has roots that run the same entry points
without them (`ProductMain.lean`, `IdeilGui/ProductMain.lean`). It links `c/ideil_gui_nohooks.c`
instead of the test objects. Both share each other module and object, so the second build costs
two links. `scripts/product-check.sh static` checks a product binary for the names of the hooks
and the symbols of the test objects. See `docs/design/product-build.md`.

## The GUI link

`ideil-gui` starts at a C trampoline instead of the `main` of Lean (`-e _ideil_gui_entry`). Cocoa
must have the main thread of the process, and the runtime of Lean runs the Lean `main` on a
different thread. The window, its input and its drawing are AppKit and Metal (the native view and
the Metal backend, `docs/design/native-view.md`), with no library outside the macOS SDK. The macOS
SDK comes from `macSdk`: the newest installed SDK that the linker of the toolchain can read, from
the Command Line Tools or from Xcode in the Applications folder. The developer directory that is
selected and `SDKROOT` do not change it.

## Git dependencies

LeAnTeX, PILean and leancad are git dependencies, each set to one full commit in its `require`
line and in `lake-manifest.json`. The manifests of `manual/` and `proofs/` list the same commits
as inherited entries, and `scripts/toolchain-suites-check.py` compares them with the root's. Lake
clones a package only when its folder under `.lake/packages` is missing or the folder's `origin` is
not the URL of the manifest. Thus the folders are made from local clones at the pinned commit, with
`origin` set to that URL, and a build needs no network. `scripts/dependency-pins.txt` pins the
configuration files of each package by SHA-256. The app carries leancad's `LeanKernel` library as
compiled modules and a plugin for the user's files (`bundledLibs` below). The separate
`cad-measure` program links the kernel. `scripts/product-check.sh static` checks that link
and rejects it in the editor and engine programs.

## References

* `docs/PURITY.md`: each C and Objective-C file and the function that each one exports.
* `docs/design/frame-pacing.md`: the main-thread trampoline.
* `docs/design/mac-bundle.md`: the SDK choice in `macSdk`.
-/

open Lake DSL

/-- `-ffile-prefix-map=<toolchain>=/lean` for the C that Lean generates, as `prefixMap` is for the
shims. The folder is the toolchain folder of the Lake that runs (`IO.appPath` is
`<toolchain>/bin/lake`). Thus a path that the compiler records under it never names the account
of the builder (SECURITY S-13). It is given as `weakLeancArgs`, outside the trace. The objects of
now carry no such path, so the flag changes no byte, and must not force a new compile of each
object. -/
def leancPrefixMap : IO (Array String) := do
  let tc := ((← IO.appPath).parent.bind (·.parent)).getD "."
  return #[s!"-ffile-prefix-map={tc}=/lean"]

package ideil where
  -- Every implicit argument is declared: an unknown identifier in a signature is an error, not a
  -- new variable.
  leanOptions := #[⟨`autoImplicit, false⟩]
  weakLeancArgs := run_io leancPrefixMap

/-- LeAnTeX, the TeX math renderer in pure Lean (its parser, layout and display list). The math
preview lays formulas out with it. It is a git dependency, set to one revision of its repository.
Lake clones it into `.lake/packages/leantex` one time, and after that it builds with no network. -/
require leantex from git "https://github.com/eric-vergo/LeAnTeX.git" @ "dc3e47008bddeac29c3dcaf9d9ecf6baccf9189f"

/-- PILean, the image library in pure Lean (the role of Pillow). `ideil-art` draws the pictures of
IDEiL with it at build time: the app icon, the Welcome mark, the disk-image background and the file
icons. The GUI writes its shots as PNG files with its PNG codec (`IdeilGui.Shot`). It is a git
dependency, set to one revision of its repository.
Lake clones it into `.lake/packages/pilean` one time, and after that it builds with no network. -/
require pilean from git "https://github.com/eric-vergo/PILean.git" @ "ce7b010e00b746fcee68bb8623e7dde001fd7726"

/-- The CAD view library (`cadview/`): the command `#cad`, which reports leancad's values for a
solid with their labels (`docs/design/cad-command.md`), and the neutral scene format that carries
the geometry of a solid from the CAD worker to the viewport, with its encoder and its bounded
decoder (`docs/design/cad-scene-format.md`). It is a package of this repository that depends on
leancad only, and it builds alone (`lake build` in `cadview/`); the modules of the scene format
import Lean's core library only. The editor's programs link those modules for the CAD view
(`docs/design/cad-view.md`), and `scripts/product-check.sh static` admits exactly them in the
editor's programs and no module of the package in the engine's programs. The app carries its
`CadView` library for the imports of the user's files (`bundledLibs`). -/
require cadview from "cadview"

/-- leancad, the CAD kernel in Lean by Rouan van der Ende (MIT or Apache 2.0, at the user's
option; used here under the Apache License 2.0, `docs/THIRD-PARTY.md`). Its `LeanKernel` library
computes solids from CSG recipes, with exact volumes and areas where a closed form exists. It is a
git dependency, set to one commit: the upstream repository `netrondev/leancad` with the changes
that `docs/THIRD-PARTY.md` lists. These include warning cleanup, the program root moved out
of `Main`, checks of surfaces, outlines, edits and boundedness, structured refusals, repairs to
corners, faces, boxes, cavities, measures and angles, algebraic arithmetic, torus curves, a cache
of intersections, recipe marks and face and edge names. The URL below is that of the
public fork (branch `ideil-cad`). The sketcher, tests and CAD tools import the kernel.
The app carries `LeanKernel` for imports in the user's files (`bundledLibs`). The shipped
`cad-measure` program links the kernel separately from the editors and engines to compute
the values for `#cad`. The package folder
`.lake/packages/leancad` is a git clone at that commit whose `origin` is the URL below, and Lake
then builds it with no network. Its `BrepBench` library, its programs and
its `proofs/` package are not built. -/
require leancad from git "https://github.com/eric-vergo/leancad.git" @ "de18e7f7e511366be5fbe318376d45c61574073f"

/-- The sketcher (`sketch/`, `docs/design/sketcher.md`): 2D sketches as Lean values, the planner
that turns a sketch into ruler-and-compass construction steps, and the exact solver that runs
them in leancad's exact numbers. It is a package of this repository that depends on leancad only,
and it builds alone (`lake build` in `sketch/`). The app carries it, with the command `#sketch`
(`SketchView`), for imports in the user's files (`bundledLibs`). Only the test modules import it
here (`LeanTests/Sketch*.lean`); no program of the app links it. -/
require sketch from "sketch"

/-! ## The macOS SDK of the GUI link

The GUI links frameworks of a macOS SDK with the `ld64.lld` of the Lean toolchain. That linker reads
the library stubs of an SDK (TAPI `.tbd` files) only when it knows each target that they name. Thus
the SDK is chosen from those that are installed in the SDK folders of the system
(`macSdkFolders`). The choice does not follow the developer directory that is selected
(`xcode-select`, `DEVELOPER_DIR`), and it does not read `SDKROOT`, which the tools of Apple set
for each program that they start. Only `IDEIL_MACOS_SDK`, a variable of IDEiL, changes it, and no
program is started to make it. `tests/build/sdk_choice.sh` runs the definitions from this heading
to the next one on stand-in SDK folders, and `tests/build/sdk_linker.sh` compares them with the
linker of the toolchain. See `docs/design/mac-bundle.md`. -/

/-- The oldest macOS that the GUI runs on, as major and minor version. The GUI link passes it as
`-mmacosx-version-min`, and an SDK of an earlier macOS is not usable. It is
`LSMinimumSystemVersion` in `mac/Info.plist`. -/
def macMinVersion : Nat × Nat := (26, 0)

/-- The frameworks that the GUI links, in link order. Each one is a framework of the macOS SDK. -/
def guiFrameworks : Array String :=
  #["Cocoa", "Metal", "QuartzCore", "IOSurface", "ImageIO", "CoreGraphics", "CoreText",
    "CoreServices", "Foundation", "AppKit", "UniformTypeIdentifiers", "WebKit", "IOKit"]

/-- The architecture names of a stub target that the `ld64.lld` of Lean 4.36 reads. -/
def stubArchs : List String :=
  ["i386", "x86_64", "x86_64h", "armv4t", "armv5", "armv6", "armv6m", "armv7", "armv7em", "armv7k",
    "armv7m", "armv7s", "arm64", "arm64e", "arm64_32", "riscv32"]

/-- The platform names of a stub target that the `ld64.lld` of Lean 4.36 reads. -/
def stubPlatforms : List String :=
  ["macos", "ios", "tvos", "watchos", "bridgeos", "maccatalyst", "ios-simulator", "tvos-simulator",
    "watchos-simulator", "driverkit", "xros", "xros-simulator"]

/-- The targets that the text of a stub names, at each place where a stub names a target: the
entries of each `targets:` list (in brackets, or as a block of lines that start with `-`), and the
value of each `target:` key (the entries of `uuids`). Quotation marks do not count. A `targets:`
or `target:` key that no entry follows gives the entry `?`, which is no known target. -/
def stubTargets (text : String) : List String :=
  let text := (text.replace "\"" "").replace "'" ""
  let entry (t : String) : Option String :=
    let t := t.trimAscii.toString
    if t.isEmpty then none else some t
  let lists := ((text.splitOn "targets:").drop 1).flatMap fun rest =>
    -- a list of targets is short: the start of the text after the key holds all of it
    let rest := (rest.take 4096).toString.trimAsciiStart.toString
    if rest.startsWith "[" then
      match rest.splitOn "]" with
      | list :: _ :: _ => ((list.drop 1).toString.splitOn ",").filterMap entry
      | _ => ["?"]
    else
      -- a block: the lines that start with `-`, up to the first line that does not
      let items := (rest.splitOn "\n").map (·.trimAscii.toString) |>.takeWhile (·.startsWith "-")
      if items.isEmpty then ["?"] else items.map fun i => (entry (i.drop 1).toString).getD "?"
  let single := ((text.splitOn "target:").drop 1).map fun rest =>
    let value := ((rest.take 256).toString.trimAsciiStart.toString.takeWhile fun c =>
      !c.isWhitespace && c != ',' && c != '}' && c != ']').toString
    if value.isEmpty then "?" else value
  lists ++ single

/-- If the linker knows a stub target: it is `<architecture>-<platform>` with the architecture in
`stubArchs` and the platform in `stubPlatforms`. -/
def stubTargetKnown (entry : String) : Bool :=
  match entry.splitOn "-" with
  | arch :: platform@(_ :: _) =>
    stubArchs.contains arch && stubPlatforms.contains ("-".intercalate platform)
  | _ => false

/-- If the linker reads a stub with this text for an Apple silicon macOS program: it knows each
target (`stubTargetKnown`), and one target is `arm64-macos` or `arm64e-macos`. A stub with one
unknown target is not read at all. -/
def stubReadable (text : String) : Bool :=
  let targets := stubTargets text
  targets.all stubTargetKnown && (targets.contains "arm64-macos" || targets.contains "arm64e-macos")

/-- An SDK that the GUI can link against. -/
structure MacSdk where
  /-- The folder of the SDK, with symbolic links resolved. -/
  path : String
  /-- The `Version` of its `SDKSettings.json`, as major and minor version. -/
  version : Nat × Nat
  /-- The position of the folder that lists it in the search order (`macSdkChoice`). -/
  rank : Nat

/-- The stubs that the GUI link opens in an SDK, as paths in the SDK: those of the frameworks of
`guiFrameworks` and of the Objective-C runtime, `usr/lib/libSystem.tbd`, and the stubs of the
libraries that these export again. It is the list that the linker prints (`-Wl,-t`) for the link
of the GUI against the macOS 26.5 SDK, with symbolic links resolved.
`tests/build/sdk_linker.sh` makes that link again against the chosen SDK and compares. -/
def macSdkStubs : Array String :=
  #["System/Library/Frameworks/AppKit.framework/Versions/C/AppKit.tbd",
    "System/Library/Frameworks/ApplicationServices.framework/Versions/A/ApplicationServices.tbd",
    "System/Library/Frameworks/CFNetwork.framework/Versions/A/CFNetwork.tbd",
    "System/Library/Frameworks/Cocoa.framework/Cocoa.tbd",
    "System/Library/Frameworks/ColorSync.framework/Versions/A/ColorSync.tbd",
    "System/Library/Frameworks/CoreData.framework/Versions/A/CoreData.tbd",
    "System/Library/Frameworks/CoreFoundation.framework/Versions/A/CoreFoundation.tbd",
    "System/Library/Frameworks/CoreGraphics.framework/Versions/A/CoreGraphics.tbd",
    "System/Library/Frameworks/CoreImage.framework/Versions/A/CoreImage.tbd",
    "System/Library/Frameworks/CoreServices.framework/Versions/A/CoreServices.tbd",
    "System/Library/Frameworks/CoreText.framework/Versions/A/CoreText.tbd",
    "System/Library/Frameworks/CoreVideo.framework/Versions/A/CoreVideo.tbd",
    "System/Library/Frameworks/Foundation.framework/Versions/C/Foundation.tbd",
    "System/Library/Frameworks/IOKit.framework/IOKit.tbd",
    "System/Library/Frameworks/IOSurface.framework/IOSurface.tbd",
    "System/Library/Frameworks/ImageIO.framework/Versions/A/ImageIO.tbd",
    "System/Library/Frameworks/Metal.framework/Metal.tbd",
    "System/Library/Frameworks/QuartzCore.framework/QuartzCore.tbd",
    "System/Library/Frameworks/UniformTypeIdentifiers.framework/UniformTypeIdentifiers.tbd",
    "System/Library/Frameworks/WebKit.framework/WebKit.tbd",
    "usr/lib/libSystem.tbd",
    "usr/lib/libobjc.A.tbd"]

/-- The version of the SDK in the folder `sdk`, or why the GUI cannot link against it. The SDK is
usable when its `SDKSettings.json` gives a `Version` of `macMinVersion` or later, and each stub of
`macSdkStubs` is there and is readable (`stubReadable`). -/
def macSdkVersion (sdk : System.FilePath) : IO (Except String (Nat × Nat)) := do
  let read (file : System.FilePath) : IO (Option String) := do
    try return some (← IO.FS.readFile file) catch _ => return none
  let some settings ← read (sdk / "SDKSettings.json") | return .error "no SDKSettings.json"
  let version := (Lean.Json.parse settings).bind (·.getObjValAs? String "Version")
  let some version := version.toOption | return .error "no Version in SDKSettings.json"
  let version ←
    match (version.splitOn ".").map String.toNat? with
    | [some major] => pure (major, 0)
    | some major :: some minor :: _ => pure (major, minor)
    | _ => return .error s!"the Version {version} is not a version number"
  if version.1 < macMinVersion.1
      || (version.1 == macMinVersion.1 && version.2 < macMinVersion.2) then
    return .error s!"version {version.1}.{version.2} is before macOS \
      {macMinVersion.1}.{macMinVersion.2}"
  for stub in macSdkStubs do
    let some text ← read (sdk / stub) | return .error s!"no {stub}"
    unless stubReadable text do
      let unknown := (stubTargets text).eraseDups.filter (!stubTargetKnown ·)
      return .error <| s!"the linker of the toolchain cannot read {stub} " ++
        (if unknown.isEmpty then "(no target for Apple silicon macOS)"
          else s!"(targets that it does not know: {", ".intercalate unknown})")
  return .ok version

/-- The SDK that the GUI links against, from a set of usable ones: the SDK of the newest version.
Of two with one version it is the one of the lower `rank`, then the one whose path is first in
string order. Thus one set always gives one answer. -/
def macSdkBest (usable : Array MacSdk) : Option MacSdk :=
  let better (a b : MacSdk) : Bool :=
    if a.version != b.version then
      a.version.1 > b.version.1 || (a.version.1 == b.version.1 && a.version.2 > b.version.2)
    else if a.rank != b.rank then a.rank < b.rank
    else a.path < b.path
  usable.foldl (init := none) fun
    | none, s => some s
    | some b, s => some (if better s b then s else b)

/-- The SDK that the GUI links against, or what was tried when no SDK is usable.

With an `override` (the value of `IDEIL_MACOS_SDK`), that folder is the only candidate: it is the
choice when it is usable (`macSdkVersion`), and an error when it is not. No other folder is
searched for it.

Without one, the candidates are the `MacOSX*.sdk` entries of each folder of `folders`. A folder of
an SDK that has two or more names (symbolic links) is one candidate, named by its resolved path.
Its `rank` is the position of the first folder that lists it. `macSdkVersion` says which
candidates are usable, and `macSdkBest` chooses one of them. -/
def macSdkChoice (folders : Array String) (override : Option String) :
    IO (Except String MacSdk) := do
  let real (path : String) : IO String := do
    try return (← IO.FS.realPath path).toString catch _ => return path
  let need := s!"It must be an SDK of macOS {macMinVersion.1}.{macMinVersion.2} or later whose \
    library stubs the linker of the Lean toolchain reads."
  if let some sdk := override then
    let path ← real sdk
    match ← macSdkVersion path with
    | .ok version => return .ok { path, version, rank := 0 }
    | .error why =>
      return .error s!"IDEIL_MACOS_SDK names {sdk}, which the GUI cannot link against: {why}. \
        {need} Without the variable, the build chooses an installed SDK."
  let folders := folders.toList.eraseDups.toArray
  let mut found : Array (String × Nat) := #[]
  let mut rank := 0
  for folder in folders do
    let entries ← try (System.FilePath.mk folder).readDir catch _ => pure #[]
    for entry in entries.qsort (·.fileName < ·.fileName) do
      if entry.fileName.startsWith "MacOSX" && entry.fileName.endsWith ".sdk" then
        found := found.push (← real entry.path.toString, rank)
    rank := rank + 1
  let mut usable : Array MacSdk := #[]
  let mut tried : Array String := #[]
  let mut seen : Array String := #[]
  for (path, order) in found do
    unless seen.contains path do
      seen := seen.push path
      match ← macSdkVersion path with
      | .ok version => usable := usable.push { path, version, rank := order }
      | .error why => tried := tried.push s!"{path}: {why}"
  match macSdkBest usable with
  | some sdk => return .ok sdk
  | none =>
    return .error <| s!"no macOS SDK that the GUI can link against. {need} Folders searched: \
      {", ".intercalate folders.toList}. "
      ++ (if tried.isEmpty then "No SDK is there."
        else s!"SDKs found: {"; ".intercalate tried.toList}.")
      ++ " To use an SDK in another folder, set IDEIL_MACOS_SDK to its path."

/-- The folders of installed SDKs, in search order: that of the Command Line Tools, then that of
Xcode in the Applications folder. -/
def macSdkFolders : Array String :=
  #["/Library/Developer/CommandLineTools/SDKs",
    "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs"]

/-- `macSdkChoice` on this machine: the folders of `macSdkFolders`, and `IDEIL_MACOS_SDK` when it
is set and not empty. Nothing else of the environment is read (not `SDKROOT`, not
`DEVELOPER_DIR`), and no program is started. -/
def macSdk : IO (Except String MacSdk) := do
  macSdkChoice macSdkFolders ((← IO.getEnv "IDEIL_MACOS_SDK").filter (!·.isEmpty))

/-- Why a GUI program cannot be built with the SDK that the package was configured with
(`configured`: its path, or `none` when no SDK was usable then), from the choice that the same
definitions make `now`; `none` when it can. A configured SDK whose `SDKSettings.json` is gone, and
a package that was configured without an SDK, each need a new configuration. The text names
`lake -R`. -/
def macSdkProblem (configured : Option String) (now : Except String MacSdk) :
    IO (Option String) := do
  let again := "Configure the package again: give Lake the option -R one time \
    (`lake -R build <target>`)."
  match configured, now with
  | some path, _ =>
    if ← (System.FilePath.mk path / "SDKSettings.json").pathExists then return none
    return some s!"the macOS SDK that this package was configured with is not there: {path}. \
      {again}"
  | none, .error why => return some s!"{why} After a usable SDK is installed: {again}"
  | none, .ok sdk =>
    return some s!"this package was configured when no macOS SDK was usable for the GUI link. \
      {sdk.path} is usable now. {again}"

/-! ### The choice when Lake configures the package -/

/-- The folder of the SDK that the GUI links against (`macSdk`), or `none` when no SDK is usable.
Lake computes it when it configures the package, and keeps it until it configures again
(`lake -R`). -/
def guiSdk : Option String := run_io do
  match ← macSdk with
  | .ok sdk => return some sdk.path
  | .error _ => return none

/-- The search paths of the GUI link in the configured SDK (`guiSdk`): its frameworks and its
`usr/lib`. It is empty when no SDK was usable, and then `CFlags.leanSdk` stops the build of each
GUI program with what was tried. -/
def guiSdkArgs : Array String :=
  match guiSdk with
  | some sdk => #["-F" ++ sdk ++ "/System/Library/Frameworks", "-L" ++ sdk ++ "/usr/lib"]
  | none => #[]

/-! ## C and Objective-C objects -/

/-- The headers that `file` includes with `#include "…"`, transitively. Each name is resolved as the
compiler does for quotes: against the directory of the file that includes it, then against that
of `file`. Names found in neither (system headers) are skipped. Lake does not track headers
itself, so `cObj` adds the hashes of these to the trace of the object. -/
partial def localHeaders (file : System.FilePath) : IO (Array System.FilePath) :=
  go #[file] #[]
where
  go (todo seen : Array System.FilePath) : IO (Array System.FilePath) := do
    let some f := todo.back? | return seen
    let mut todo := todo.pop
    let mut seen := seen
    for l in (← IO.FS.readFile f).splitOn "\n" do
      if l.startsWith "#include \"" then
        let name := ((l.drop 10).takeWhile (· != '"')).toString
        let near := (f.parent.getD ".") / name
        let h := if ← near.pathExists then near else (file.parent.getD ".") / name
        if !seen.contains h && (← h.pathExists) then
          seen := seen.push h
          todo := todo.push h
    go todo seen

/-- `-ffile-prefix-map=<toolchain>=/lean`. The folder of the toolchain (under the home of the
builder, for example `~/.elan/toolchains/…`) is spelled `/lean` in what the compiler records of a
path. An example is the `__FILE__` of an assertion in `lean/lean.h`. Thus no object names the
account of the builder. -/
def prefixMap : FetchM String := return s!"-ffile-prefix-map={← getLeanSysroot}=/lean"

/-- `c/<src>` compiled to `<buildDir>/c/<src stem>.o` with `-O2 -fPIC -Werror`, `prefixMap` and then
`flags`. It is rebuilt when the contents of `src`, or of a local header that it includes, change. -/
def cObj (pkg : Package) (src : String) (flags : Array String) : FetchM (Job System.FilePath) := do
  let oFile := pkg.buildDir / "c" / (System.FilePath.mk src).withExtension "o"
  let srcFile := pkg.dir / "c" / src
  let srcJob ← inputTextFile srcFile
  let headers : JobM BuildTrace := do
    (← localHeaders srcFile).foldlM
      (fun t h => return t.mix (← computeTrace (TextFilePath.mk h))) BuildTrace.nil
  buildO oFile srcJob #[] (#["-O2", "-fPIC", "-Werror", ← prefixMap] ++ flags) "cc" headers

/-! ### Flag groups

What follows `-O2 -fPIC -Werror` for each `c_objects` table. There is no `-x objective-c` for the
`.m` files. `buildO` puts the flags after the input file, where clang ignores `-x`, and the `.m`
suffix already selects Objective-C. -/
namespace CFlags
/-- Lean's C headers (`lean/lean.h`), for files that take or return Lean objects. -/
def leanInc : FetchM (Array String) := return #["-I", (← getLeanIncludeDir).toString]
/-- Lean's headers, for the process entry that each GUI program links (`c/ideil_gui_main.c`). It
stops the build when the GUI cannot link with the SDK that the package was configured with
(`macSdkProblem`): no SDK was usable then (the text says what was tried, or that one is usable
now), or the configured SDK is not there. Each text names `lake -R`. Thus a GUI program fails with
the cause before its link, and no other target is stopped. -/
def leanSdk : FetchM (Array String) := do
  let now ← if guiSdk.isSome then pure (.error "") else macSdk
  if let some why ← macSdkProblem guiSdk now then error why
  leanInc
/-- Lean's headers, deprecation warnings off: macOS 26 deprecates
`posix_spawn_file_actions_addchdir_np`, which is the portable spelling. -/
def leanDepr : FetchM (Array String) := return #["-Wno-deprecated-declarations"] ++ (← leanInc)
/-- Objective-C with automatic reference counting. -/
def objc : FetchM (Array String) := return #["-fobjc-arc"]
/-- Objective-C with ARC and Lean's headers. -/
def objcLean : FetchM (Array String) := return (← objc) ++ (← leanInc)
/-- Objective-C with ARC, with deprecation warnings off. The menu bar, the open panel and the
start-up call `activateIgnoringOtherApps:`, which the SDK marks `API_TO_BE_DEPRECATED`. That does
not warn with the SDK 27 command line tools (the web-view files make the same call under
`objcLean`). The flag stops the deprecation of a later SDK from a failure of the `-Werror` build of
these files. -/
def objcDepr : FetchM (Array String) := return (← objc) ++ #["-Wno-deprecated-declarations"]
/-- Objective-C with ARC and Lean's headers, deprecation warnings off. -/
def objcDeprLean : FetchM (Array String) := return (← objcDepr) ++ (← leanInc)
/-- `objcDepr` and the elan directory name of the toolchain IDEiL is built with
(`IDEIL_TOOLCHAIN_DIR`, e.g. `leanprover--lean4---v4.36.0`): the app's start-up puts that
toolchain on `PATH` and starts no program in the opened document's folder. -/
def objcDeprToolchain : FetchM (Array String) :=
  let dir := s!"leanprover--lean4---v{Lean.versionStringCore}"
  return (← objcDepr) ++ #[s!"-DIDEIL_TOOLCHAIN_DIR=\"{dir}\""]
end CFlags

/-- One row of a `c_objects` table: the target's name and its source file under `c/`. -/
syntax cObjRow := "| " ident str

open Lean in
/-- `c_objects <flag group>` and rows `| <target> "<file>"`: one Lake `target` per row, the object
`cObj pkg "<file>" (← CFlags.<flag group>)`. -/
macro "c_objects " group:ident rows:cObjRow* : command => do
  let flags := mkIdentFrom group (`CFlags ++ group.getId)
  let cmds ← rows.mapM fun
    | `(cObjRow| | $name:ident $src:str) =>
      `(target $name:ident pkg : System.FilePath := do cObj pkg $src (← $flags:ident))
    | _ => Macro.throwUnsupported
  return ⟨mkNullNode cmds⟩

-- The runtime layer's shims (`Ideil.Rt.*`).
c_objects leanInc
  | ideil_term_o "ideil_term.c"  -- termios / raw mode, signals
  | ideil_pty_o "ideil_pty.c"  -- pseudo-terminal spawn and resize, poll(2) (`Ideil.Rt.Pty`)
  | ideil_net_o "ideil_net.c"  -- loopback TCP listen / accept (`Ideil.Rt.Net`)
  | ideil_signal_o "ideil_signal.c"  -- quit signals, the children to end (`Ideil.Rt.Signal`)
  -- the stderr log files of the GUI and of the terminal UI (the per-user temporary folder)
  | ideil_errlog_o "ideil_errlog.c"
  -- a file's data, or a folder's entries, flushed to the disk itself (the recovery copies)
  | ideil_flush_o "ideil_flush.c"
  -- rm -r relative to open folder descriptors (`Ideil.Rt.IO.removeAll`)
  | ideil_rmtree_o "ideil_rmtree.c"
  -- the calls of a checked save: exclusive create, swap, in place (`Ideil.Rt.IO.writeChecked`)
  | ideil_save_o "ideil_save.c"
  -- a process's resident memory and CPU time, read in this process (`Ideil.Rt.Proc.sample`)
  | ideil_procinfo_o "ideil_procinfo.c"
  -- the recovery folder held open: copies made relative to it, a process's start time
  | ideil_recdir_o "ideil_recdir.c"

c_objects leanDepr
  | ideil_sys_o "ideil_sys.c"  -- POSIX file, process and clock wrappers (`Ideil.Rt.IO`)
  -- posix_spawnp with the child's class and crash ports (`Ideil.Rt.IO.spawnUngated`)
  | ideil_spawn_o "ideil_spawn.c"

-- the threads' scheduling classes and the worker's park signals (`Ideil.Rt.Qos`)
c_objects leanInc
  | ideil_qos_o "ideil_qos.c"

-- the shared-runtime worker's check: a file's sha256, the image holding the Lean runtime
c_objects leanInc
  | ideil_rtcheck_o "ideil_rtcheck.c"
  -- the engine library's exported entry (`libideil_engine.dylib` only)
  | ideil_engine_entry_o "ideil_engine_entry.c"
  -- the shared-runtime worker's launcher (`ideil-engine-rt`, no Lean in it)
  | ideil_engine_rt_o "ideil_engine_rt.c"

/-- The C shims of the runtime layer as one static library. Lake links an `extern_lib` into each
executable of the package. -/
extern_lib libideil_c pkg := do
  let name := nameToStaticLib "ideil_c"
  let o ← ideil_term_o.fetch
  let o2 ← ideil_sys_o.fetch
  let o3 ← ideil_pty_o.fetch
  let o4 ← ideil_net_o.fetch
  let o5 ← ideil_signal_o.fetch
  let o6 ← ideil_errlog_o.fetch
  let o7 ← ideil_spawn_o.fetch
  let o8 ← ideil_qos_o.fetch
  let o9 ← ideil_rtcheck_o.fetch
  let o10 ← ideil_flush_o.fetch
  let o11 ← ideil_rmtree_o.fetch
  let o12 ← ideil_procinfo_o.fetch
  let o13 ← ideil_save_o.fetch
  let o14 ← ideil_recdir_o.fetch
  buildStaticLib (pkg.staticLibDir / name)
    #[o, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14]

/-! ## Lean libraries and executables -/

/-- The manifest of the generator as a build input. `Ideil/Project/Scaffold.lean` embeds its text
(`include_str`), which Lake does not see as a dependency of the module. The `Ideil` library
`needs` it. Thus its content hash is part of the trace of each module, and a change of a pin
rebuilds the library (`tests/build/manifest_dep.sh` checks that). -/
input_file generatorManifest where
  path := "generator" / "lake-manifest.json"
  text := true

@[default_target]
lean_lib Ideil where
  roots := #[`Ideil]
  needs := #[generatorManifest]
  -- every public declaration documented (`linter.missingDocs` has `ideil-doc-check`'s exemptions)
  leanOptions := #[⟨`linter.missingDocs, true⟩]

/-- The terminal editor, the test build: the test hooks are honoured (`Ideil.Rt.TestBuild`). -/
@[default_target]
lean_exe ideil where
  root := `Main
  supportInterpreter := true

/-- The terminal editor, the product (`scripts/bundle-app.sh` includes it as `ideil`), with no test
hooks. -/
lean_exe «ideil-product» where
  root := `ProductMain
  supportInterpreter := true

/-- The module of the engine program (`EngineMain.lean`: `engineMain` and its commands). The two
roots of the program import it: `EngineProductMain.lean` and `EngineTestMain.lean`. -/
lean_lib EngineMain where
  roots := #[`EngineMain]

/-- The elaboration engine. It is also the supervised worker (`--serve`) that the CLI and the editor
start. -/
@[default_target]
lean_exe «ideil-engine» where
  root := `EngineProductMain
  supportInterpreter := true

/-- The engine program with the test hooks installed (`EngineTestMain.lean`). The suites run it when
the engine itself must obey a hook. Examples are a fault of a worker and the memory of a worker read
from a file. It is never bundled, and is not a default target. -/
lean_exe «ideil-engine-hooks» where
  root := `EngineTestMain
  supportInterpreter := true

/-- The link arguments of the engine library, after those of Lake for a library against the shared
runtime. That runtime finds each Lean symbol at load time. They have these parts:

* the runtime libraries of the toolchain by name. Thus the library binds to them, and through
  them to the copies that the launcher loaded, by their install names (`@rpath/…`). It fails at
  load when one does not have a symbol.
* its own install name;
* dead code stripped. -/
def sharedRuntimeLinkArgs : Array String :=
  #["-lleanshared", "-lleanshared_1", "-lleanshared_2", "-lInit_shared", "-lLake_shared",
    "-Wl,-install_name,@rpath/libideil_engine.dylib", "-Wl,-dead_strip"]

/-- The engine library. It has the objects of `ideil-engine` (the same modules and extern libraries)
and `c/ideil_engine_entry.c`. It is linked against the shared runtime of the Lean toolchain
(`libleanshared.dylib` and its companions, `libInit_shared.dylib`, `libLake_shared.dylib`), as Lake
links a plugin. It does not carry the runtime as `ideil-engine` does. Its install name is
`@rpath/libideil_engine.dylib`, and it has no rpath, so no path of the builder is in it. Only
`ideil-engine-rt` loads it, and that program loads those libraries first. -/
@[default_target]
target «ideil-engine-lib» pkg : System.FilePath := do
  let some exe := pkg.findLeanExe? `«ideil-engine» | error "no `ideil-engine` executable"
  let info ← exe.root.linkInfoExport.fetch
  let entry ← ideil_engine_entry_o.fetch
  let file := pkg.sharedLibDir / nameToSharedLib "ideil_engine"
  info.bindM (sync := true) fun info => entry.mapM fun e => do
    addPureTrace sharedRuntimeLinkArgs "sharedRuntimeLinkArgs"
    addPureTrace info.args "linkArgs"
    let lib ← buildLeanSharedLibSync "ideil_engine" file (info.objs.push e) #[]
      (info.args ++ sharedRuntimeLinkArgs)
    return lib.path

/-- The launcher of the shared-runtime worker (`c/ideil_engine_rt.c`). It is a plain C program,
linked against the libraries of the system only. It loads the runtime libraries of the toolchain,
and then `libideil_engine.dylib`, by the absolute paths that its supervisor gives. -/
@[default_target]
target «ideil-engine-rt» pkg : System.FilePath := do
  let o ← ideil_engine_rt_o.fetch
  let file := pkg.binDir / "ideil-engine-rt"
  buildFileAfterDep file o fun o =>
    compileExe file #[o.toString, "-mmacosx-version-min=26.0"] "cc"

/-! ## Libraries that come with the app

A file can import a library that the app carries, with no project set-up and no network
(`Ideil.Project.Bundled`, `docs/design/bundled-libraries.md`). `bundledLibs` names each one by its
`lean_lib`, one line each; the package that holds it is a `require` of this file. The target
`lean-libs` builds them for the app: the compiled modules of each library in
`.lake/build/lean-libs/<package>/`, its plugin in `.lake/build/lib/` (none for a library of
`bundledInterpreted`), and the list that the app
reads, `.lake/build/lean-libs/libraries.txt`. `scripts/release-build.sh` puts the folder into
`Contents/Resources/lean-libs` and each plugin into `Contents/Frameworks`. No program of this file
links a library of the list. -/

/-- The libraries that come with the app, by the name of their `lean_lib`. IDEiL's own engines
offer each one to the imports of a file on IDEiL's toolchain, after the file's own search path.
`SketchView` brings the modules of `Sketch` and `SketchNumeric` too. -/
def bundledLibs : Array Lean.Name := #[
  `LeanKernel,
  `CadView,
  `SketchView
]

/-- The libraries of `bundledLibs` that come without a plugin: their code runs interpreted. A plugin
would put the symbols of its package into the process that evaluates `#cad`, where Lean's
interpreter looks a constant's code up by its symbol (`CadView.Cad.appPackages`). -/
def bundledInterpreted : Array Lean.Name := #[`SketchView]

/-- The link arguments of the plugin `file` of a library that comes with the app: on macOS, its
install name `@rpath/<file>` (no path of the builder in it, as for the engine library). -/
def bundledLinkArgs (file : String) : Array String :=
  if System.Platform.isOSX then #[s!"-Wl,-install_name,@rpath/{file}"] else #[]

/-- The line of `libraries.txt` for one library: its package, the file name of its plugin, the first
components of its modules, and the packages of the other listed libraries that it needs, with `-`
for none. -/
def bundledLine (pkgName pluginFile : String) (roots deps : Array String) : String :=
  let field : Array String → String := fun xs =>
    if xs.isEmpty then "-" else String.intercalate "," xs.toList
  s!"{pkgName} {pluginFile} {field roots} {field deps}"

/-- The libraries of `bundledLibs` built for the app (see the heading above). The compiled modules
are copied, so that the folder holds the modules of the listed libraries only (a module that an
earlier build copied and this one does not is removed, and a copy that is missing or has another
contents than its module is made again); the plugin of each is linked from the same objects as
Lake's own `shared` facet, with `bundledLinkArgs`. The result is the path of `libraries.txt`. -/
target «lean-libs» pkg : System.FilePath := do
  let ws ← getWorkspace
  let stage := pkg.buildDir / "lean-libs"
  let mut libs : Array LeanLib := #[]
  for n in bundledLibs do
    let some lib := ws.findLeanLib? n | error s!"lean-libs: no lean_lib {n} in the workspace"
    libs := libs.push lib
  let mut lines : Array String := #[]
  let mut copies : Array (System.FilePath × System.FilePath) := #[]
  let mut oleans : Array (Job System.FilePath) := #[]
  let mut plugins : Array (Job Dynlib) := #[]
  for lib in libs do
    let mut mods ← (← lib.modules.fetch).await
    if lib.name == `CadView then
      let some pin := ws.findLeanLib? `MeasurePin | error "missing measurement identity"
      for m in ← (← pin.modules.fetch).await do
        unless mods.any (·.name == m.name) do mods := mods.push m
    if lib.name == `SketchView then
      for n in [`Sketch, `SketchNumeric] do
        let some part := ws.findLeanLib? n | error s!"lean-libs: no lean_lib {n} in the workspace"
        mods := mods ++ (← (← part.modules.fetch).await)
    let dir := stage / lib.pkg.prettyName
    for m in mods do
      oleans := oleans.push (← m.olean.fetch)
      copies := copies.push (m.oleanFile, Lean.modToFilePath dir m.name "olean")
    let mut native := mods
    if lib.name == `CadView then
      let some startup := ws.findLeanLib? `CadStartup | error "missing compiler initializer"
      native := native ++ (← (← startup.modules.fetch).await)
    let file := nameToSharedLib lib.libName
    let linked := !bundledInterpreted.contains lib.name
    if linked then
      let objs ← native.flatMapM fun m => m.nativeFacets true |>.mapM (·.fetch m)
      let output := pkg.sharedLibDir / file
      if System.Platform.isOSX then
        let tool ← getLeanInstall
        let flags := #["-fuse-ld=lld", "-nostdlib", "-target", System.Platform.target,
          s!"-L{tool.sysroot}/lib/libc", s!"--sysroot={tool.sysroot}", s!"-L{tool.sysroot}/lib",
          s!"-L{tool.leanLibDir}", s!"-Wl,-map,{output}.map"]
        let args := bundledLinkArgs file ++ #["-Wl,-undefined,error", "-Wl,-dead_strip",
          "-lleanshared", "-lSystem"]
        let links := if lib.name == `CadView then plugins else #[]
        plugins := plugins.push (← buildSharedLib lib.libName output objs links flags args
          (← getLeanCc).toString (plugin := true) (linkDeps := true))
      else
        plugins := plugins.push (← buildLeanSharedLib lib.libName output objs #[]
          (traceArgs := bundledLinkArgs file) (plugin := true))
    let deps ← (← lib.pkg.transDeps.fetch).await
    let needed := libs.filter (fun o => deps.any (·.baseName == o.pkg.baseName))
    let roots := mods.foldl (init := #[]) fun rs m =>
      let r := m.name.getRoot.toString (escape := false)
      if rs.contains r then rs else rs.push r
    lines := lines.push <| bundledLine lib.pkg.prettyName (if linked then file else "-") roots
      (needed.map (·.pkg.prettyName))
  let text := "\n".intercalate lines.toList ++ "\n"
  let list := stage / "libraries.txt"
  let some helper := ws.findLeanExe? `«cad-measure» | error "missing measurement program"
  let tc ← getLeanInstall
  let built := (Job.collectArray oleans).mix (Job.collectArray plugins)
  (built.mix (← helper.exe.fetch)).mapM fun _ => do
    let tool := pkg.binDir / "cad-measure"
    let receipt := helper.pkg.dir / "CadView" / "Cad" / "helper.receipt"
    let signed ← receipt.pathExists
    let program ← IO.FS.readBinFile (if signed then
      helper.pkg.buildDir / "cad-final" / "cad-measure" else helper.file)
    IO.FS.createDirAll pkg.binDir
    let copy ← if ← tool.pathExists then IO.FS.readBinFile tool else pure ByteArray.empty
    if copy != program then
      IO.FS.writeBinFile tool program
      IO.setAccessRights tool { user := { read := true, execution := true, write := true } }
    -- Derive module and plugin paths from the graph, including the measurement pin.
    let modules := copies.map fun (_, dst) =>
      (dst.toString.drop (pkg.buildDir.toString.length + 1)).toString
    let images := (libs.filter (!bundledInterpreted.contains ·.name)).map fun lib =>
      "lib/" ++ nameToSharedLib lib.libName
    let paths := "\n".intercalate (modules ++ images ++ #["lean-libs/libraries.txt"]).toList
    let manifest := pkg.buildDir / "cad-inputs.txt"
    let previous ← if ← manifest.pathExists then IO.FS.readFile manifest else pure ""
    unless previous == paths do
      IO.FS.writeFile manifest paths
    addPureTrace paths "protected modules"
    -- A missing or changed copy is made again with the rest.
    let stale ← copies.anyM fun (src, dst) => do
      if !(← dst.pathExists) then return true
      return (← IO.FS.readBinFile dst) != (← IO.FS.readBinFile src)
    if stale && (← list.pathExists) then IO.FS.removeFile list
    addPureTrace text "libraries"
    let inputs ← getTrace
    buildFileUnlessUpToDate' list (text := true) do
      -- the modules of an earlier build that this one does not make (a library taken off the list)
      let keep := copies.map (·.2)
      if ← stage.isDir then
        for f in ← stage.walkDir do
          if f.extension == some "olean" && !keep.contains f then IO.FS.removeFile f
      IO.FS.createDirAll stage
      for (src, dst) in copies do
        if let some d := dst.parent then IO.FS.createDirAll d
        -- A new file takes the place of the old one. A worker that runs has the old one mapped as
        -- long as it lives, and would read other bytes there if this wrote into the same file.
        let fresh := dst.addExtension "new"
        IO.FS.writeBinFile fresh (← IO.FS.readBinFile src)
        IO.FS.rename fresh dst
      IO.FS.writeFile list text
    addTrace inputs
    -- Measure the actual inputs here. A cached sidecar of the link cannot identify a signed copy.
    let final := pkg.buildDir / "cad-final"
    let sealedPlugins ← (final / "plugins.receipt").pathExists
    let mut files := #[list, tool, tc.sysroot / "bin" / "lean", tc.sysroot / "bin" / "lake"]
    if signed then files := files.push receipt
    if sealedPlugins then files := files.push (final / "plugins.receipt")
    for lib in libs.filter (!bundledInterpreted.contains ·.name) do
      files := files.push ((if sealedPlugins then final else pkg.sharedLibDir) /
        nameToSharedLib lib.libName)
    for name in #["libleanshared", "libleanshared_1", "libleanshared_2", "libInit_shared",
        "libLake_shared"] do
      let f := tc.leanLibDir / (name ++ ".dylib")
      if ← f.pathExists then files := files.push f
    for file in files ++ copies.map (·.2) do
      addTrace (.ofHash (← computeBinFileHash file) file.toString)
    return list

/-- Record the manifest as a direct input after the library job has written it.
Lake omits the children of the library job's trace in the trace of the module. -/
target cadManifest pkg : System.FilePath := do
  (← «lean-libs».fetch).mapM fun _ => do
    let file := pkg.buildDir / "cad-inputs.txt"
    setTrace (← BuildTrace.compute file)
    return file

/-- Only the host identity depends on the final programs and compiled CAD module files. -/
lean_lib CadPins where
  roots := #[`Ideil.Engine.CadPins, `Ideil.Engine.RuntimePins]
  needs := #[«lean-libs», cadManifest]

/-- The adapter for the pinned Lake command parser and build workspace, with the lookup of the
imports that Lake does not record. -/
lean_lib CadLake where
  roots := #[`CadEntry.Driver, `CadEntry.Imports]

/-- The private entry point of the compiler and Lake distribution. -/
lean_exe «cad-entry» where
  root := `CadEntry
  supportInterpreter := true

/-- The unit tests of the pure editor, UI, terminal and project modules. -/
lean_exe «ideil-test» where
  root := `LeanTests.Unit

/-- The tests of the engine. Among them are the embedded-engine helpers that use `Lean.*`
(`classify`, `declsOfStx`, `tagOf`), and the engine client. -/
lean_exe «ideil-engine-test» where
  root := `LeanTests.Engine
  supportInterpreter := true

/-- The rule of the re-check (`Ideil.Kernel.Verify.judge`), and con-leche on hand-built
declarations. See `tests/kernel/run.sh`. -/
lean_exe «ideil-kernel-test» where
  root := `LeanTests.Kernel
  supportInterpreter := true

/-- `Ideil.Rt.IO` checks. -/
lean_exe «ideil-rt-test» where
  root := `LeanTests.Rt

/-- Random inputs for the parsers and pure helpers, with oracles, shrinking and stored regression
cases (`LeanTests/Fuzz/`). This is the `fuzz` stage of `scripts/qa.sh`. -/
lean_exe «ideil-fuzz» where
  root := `LeanTests.FuzzMain

/-- The Lean IR interpreter, tested differentially against `Environment.evalConst`. -/
lean_exe «ideil-interp-test» where
  root := `LeanTests.Interp
  supportInterpreter := true

/-! ## The GUI

The `Screen` cells and pixel chrome of the editor, drawn through a backend interface. `IdeilGui` is
Lean only. It and the stub-backend test `ideil-gui-test` build on all platforms. `ideil-gui` links
the macOS frameworks (AppKit, Metal, WebKit), and is not a default target. The C files are wrapped
in `#ifdef __APPLE__`, so their objects are empty on other platforms. -/
lean_lib IdeilGui where
  roots := #[`IdeilGui]
  globs := #[.andSubmodules `IdeilGui]
  leanOptions := #[⟨`linter.missingDocs, true⟩]

-- The GUI's C objects with Lean's headers.
c_objects leanInc
  -- the frame: the cell canvas, the composition, the DPI scale, the unload
  | ideil_gui_frame_o "ideil_gui_frame.c"
  -- the words of one pointer record of IdeilGui.Mouse
  | ideil_gui_words_o "ideil_gui_words.c"
  -- cell size, grid size, the shots' pixels; owns the globals declared in `c/ideil_gui.h`
  | ideil_gui_win_o "ideil_gui_win.c"
  | ideil_gui_image_o "ideil_gui_image.c"  -- pictures decoded for Lean's picture store
  -- the textures that Lean's caches name, and the executor of their commands
  | ideil_gui_imgmem_o "ideil_gui_imgmem.c"
  -- the reader of the commands of the 3D pass (meshes, draws into a 3D target)
  | ideil_gui_pass3d_o "ideil_gui_pass3d.c"
  -- a test probe of `ideil-pass3d-test`: the backend without a window, a frame read back
  | ideil_gpu_probe_o "ideil_gpu_probe.c"
  -- the frame's primitives (lowered by Lean) replayed into the frame
  | ideil_gui_pxplay_o "ideil_gui_pxplay.c"
  | ideil_gui_icons_o "ideil_gui_icons.c"
  -- a test hook: `IDEIL_GUI_SCALE=2`, a 2x offscreen frame on a 1x display
  | ideil_gui_scale_o "ideil_gui_scale.c"
  -- the canvas's cell runs, queued for the main thread
  | ideil_gui_runq_o "ideil_gui_runq.c"
  -- glyphs and text metrics from CoreText (`c/ideil_gui_ct.m`) for Lean's atlas
  | ideil_gui_raster_o "ideil_gui_raster.c"
  -- the editor font's em, line box and design numbers
  | ideil_gui_monotext_o "ideil_gui_monotext.c"
  -- the frame's end (the flush, the present, the pace) and the frame trace's timestamps
  | ideil_gui_trace_o "ideil_gui_trace.c"
  -- the web tabs' event queue (a page's own navigations take at most 48 of its 64 places)
  | ideil_gui_webq_o "ideil_gui_webq.c"
  -- a test hook: wheel lines of `IDEIL_GUI_INJECT` through the window's scroll input
  | ideil_gui_wheelinj_o "ideil_gui_wheelinj.c"
  -- the frame's pace at the display's refresh rate
  | ideil_gui_pace_o "ideil_gui_pace.c"
  -- the display link's refreshes: its ticks, whether it goes on, the wait for a refresh
  | ideil_gui_refresh_o "ideil_gui_refresh.c"
  -- the system's light or dark appearance, for a theme that follows it (read only)
  | ideil_gui_appear_o "ideil_gui_appear.c"
  -- a test hook: whether a step script drives the run (the test build only)
  | ideil_gui_testhooks_o "ideil_gui_testhooks.c"
  -- a test hook: the display link's refreshes driven without a link (`ideil-native-test`)
  | ideil_gui_refreshtest_o "ideil_gui_refreshtest.c"
  -- the product's inert stand-ins for the test objects of `ideil_gui_hooks_a`
  | ideil_gui_nohooks_o "ideil_gui_nohooks.c"
  -- Only the product may open a multi-axis device.
  | ideil_gui_ndof_o "ideil_gui_ndof.c"

-- The drawing interface `c/ideil_r.h` over Metal (`docs/design/native-view.md`, "The Metal
-- backend"):
-- the calls recorded as vertices and passes in C, encoded into one command buffer at each flush.
c_objects leanInc
  -- the clip stack, the passes, the frame's vertex array
  | ideil_r_metal_rec_o "ideil_r_metal_rec.c"
  -- the primitives as vertices: quads, lines and rounded boxes
  | ideil_r_metal_prim_o "ideil_r_metal_prim.c"
  -- the shaders' source, compiled when the backend starts (no Metal compiler at build time)
  | ideil_r_metal_msl_o "ideil_r_metal_msl.c"
  -- the 3D pass's shaders' source, compiled at the pass's first use
  | ideil_r_metal_msl_3d_o "ideil_r_metal_msl_3d.c"

c_objects objcLean
  -- the device, the layer, the window's size, frame and present
  | ideil_r_metal_o "ideil_r_metal.m"
  -- the pipelines, the samplers, the flush
  | ideil_r_metal_enc_o "ideil_r_metal_enc.m"
  -- the readbacks of a target, of the window, into an IOSurface
  | ideil_r_metal_read_o "ideil_r_metal_read.m"
  -- textures, targets, mipmaps, the image decoder (ImageIO)
  | ideil_r_metal_tex_o "ideil_r_metal_tex.m"
  -- the 3D pass's meshes held on the GPU, their indices checked
  | ideil_r_metal_mesh_o "ideil_r_metal_mesh.m"
  -- the 3D pass's pipelines and depth states, made at its first use
  | ideil_r_metal_pipe3d_o "ideil_r_metal_pipe3d.m"
  -- the 3D pass's draws, a command buffer each
  | ideil_r_metal_3d_o "ideil_r_metal_3d.m"

/-- The drawing backend in one static archive, linked into both GUI builds: `c/ideil_r.h` over
Metal. Every other C and Objective-C file of the GUI draws through that header only (the reach
gate's `drawSymbols`). -/
target ideil_r_metal_a pkg : System.FilePath := do
  let os := #[← ideil_r_metal_rec_o.fetch, ← ideil_r_metal_prim_o.fetch,
    ← ideil_r_metal_msl_o.fetch,
    ← ideil_r_metal_o.fetch, ← ideil_r_metal_enc_o.fetch, ← ideil_r_metal_read_o.fetch,
    ← ideil_r_metal_tex_o.fetch, ← ideil_r_metal_msl_3d_o.fetch, ← ideil_r_metal_mesh_o.fetch,
    ← ideil_r_metal_pipe3d_o.fetch, ← ideil_r_metal_3d_o.fetch]
  buildStaticLib (pkg.buildDir / "c" / "libideil_r_metal.a") os

-- The process entry and the main-thread job queue (Cocoa needs the main thread, and Lean's runtime
-- runs the Lean `main` on another one), and the stderr log of a Finder launch.
c_objects leanSdk
  | ideil_gui_main_o "ideil_gui_main.c"

-- Objective-C with ARC.
c_objects objc
  -- in-process test input; the point of the event being dispatched
  | ideil_gui_inject_o "ideil_gui_inject.m"
  -- a test hook: `blur`, another window of the process made key
  | ideil_gui_inject2_o "ideil_gui_inject2.m"
  -- resize test hooks (`drag`, `anim`, `zoom`, `fullscreen`)
  | ideil_gui_inject3_o "ideil_gui_inject3.m"
  -- web tabs: the host view of each page, its keys
  | ideil_gui_webview3_o "ideil_gui_webview3.m"
  -- find in page (Cmd-F on a focused web page)
  | ideil_gui_webfind_o "ideil_gui_webfind.m"
  -- the web tabs' navigation delegate (external links, history flags)
  | ideil_gui_webview5_o "ideil_gui_webview5.m"
  | ideil_gui_ct_o "ideil_gui_ct.m"  -- one glyph at a time through CoreText

c_objects objcLean
  -- live frames during a window resize
  | ideil_gui_live_o "ideil_gui_live.m"
  | ideil_gui_livelayer_o "ideil_gui_livelayer.m"
  -- the idle wait for a Cocoa event, without taking it from the queue
  | ideil_gui_idle_o "ideil_gui_idle.m"
  -- the display link: the refresh clock of the frame's pace, on a thread of its own
  | ideil_gui_link_o "ideil_gui_link.m"
  -- a WKWebView per web tab: show, hide, the event queue, snapshots
  | ideil_gui_webview_o "ideil_gui_webview.m"
  -- web tabs in their own windows (detach, dock), the viewer mode
  | ideil_gui_webview2_o "ideil_gui_webview2.m"
  -- the web views' data store, the failed-load page, bringing the main window to the front
  | ideil_gui_webview4_o "ideil_gui_webview4.m"
  -- a script in a web tab's page (the freshness banner, the reload)
  | ideil_gui_webeval_o "ideil_gui_webeval.m"
  -- a test hook: the scripted GUI's page queries
  | ideil_gui_webtest_o "ideil_gui_webtest.m"
  -- a test hook: `IDEIL_GUI_BACKGROUND=1`, a never-active, off-screen instance
  | ideil_gui_bg_o "ideil_gui_bg.m"
  -- a test hook: `IDEIL_GUI_BACKGROUND=watch`, that instance shown on the display, captioned
  | ideil_gui_watch_o "ideil_gui_watch.m"
  -- the unified title bar
  | ideil_gui_titlebar_o "ideil_gui_titlebar.m"

c_objects objcDeprLean
  -- the macOS menu bar, activation, the menu command queue
  | ideil_gui_menu_o "ideil_gui_menu.m"
  -- the Open Folder / Open File panel (NSOpenPanel), documents sent to the running app
  | ideil_gui_open_o "ideil_gui_open.m"

c_objects objcDeprToolchain
  -- IDEiL.app's start-up before the Lean thread: the document Apple Event, the toolchain on PATH
  | ideil_gui_cocoa_o "ideil_gui_cocoa.m"

/-- Fifteen objects of the GUI in one static archive, linked into every GUI build. They are these:

* the in-memory masks of the paths of the formulas;
* the web navigation delegate, and the event queue of the web tabs;
* the live resize, and the cell run queue;
* the end of the frame with the frame trace, and the pace of the frame with its display link and
  its refreshes;
* the appearance of the system, and the replay of the frame's primitives;
* the frame, and the mouse words of the native view's input;
* the reader of the commands of the 3D pass.

`moreLinkObjs` takes a `#[…]` literal of targets, which stops elaboration after 32 entries. The
literals of the executables hold 32, so more objects go in here. -/
target ideil_gui_extra_a pkg : System.FilePath := do
  let os := #[← ideil_gui_imgmem_o.fetch, ← ideil_gui_webview5_o.fetch,
    ← ideil_gui_live_o.fetch, ← ideil_gui_livelayer_o.fetch, ← ideil_gui_runq_o.fetch,
    ← ideil_gui_trace_o.fetch,
    ← ideil_gui_webq_o.fetch, ← ideil_gui_pace_o.fetch, ← ideil_gui_link_o.fetch,
    ← ideil_gui_refresh_o.fetch,
    ← ideil_gui_appear_o.fetch, ← ideil_gui_pxplay_o.fetch, ← ideil_gui_frame_o.fetch,
    ← ideil_gui_words_o.fetch, ← ideil_gui_pass3d_o.fetch]
  buildStaticLib (pkg.buildDir / "c" / "libideil_gui_extra.a") os

/-- The C test objects of the GUI, linked into the test build `ideil-gui` only (the product links
`c/ideil_gui_nohooks.c` instead). They have these parts:

* in-process input (`tap` lines, `blur`, the resize hooks, the wheel lines of
  `IDEIL_GUI_INJECT`);
* the background and watched instances (`IDEIL_GUI_BACKGROUND`);
* the page queries of the scripted GUI, and if a step script runs;
* the armed wait inside a tick of the display link. -/
target ideil_gui_hooks_a pkg : System.FilePath := do
  let os := #[← ideil_gui_inject_o.fetch, ← ideil_gui_inject2_o.fetch,
    ← ideil_gui_inject3_o.fetch, ← ideil_gui_wheelinj_o.fetch, ← ideil_gui_bg_o.fetch,
    ← ideil_gui_watch_o.fetch, ← ideil_gui_webtest_o.fetch, ← ideil_gui_testhooks_o.fetch,
    ← ideil_gui_refreshtest_o.fetch]
  buildStaticLib (pkg.buildDir / "c" / "libideil_gui_hooks.a") os

-- The native view: AppKit's window, view and input (`IdeilGui.NativeView`,
-- `docs/design/native-view.md`). Both GUI builds and `ideil-native-test` link these objects.
c_objects leanInc
  -- the view's keys packed into the key words; the arrival stamps of all its events
  | ideil_native_queue_o "ideil_native_queue.c"
  -- the pointer's events in the system's order, as the records of IdeilGui.Mouse
  | ideil_native_pointer_o "ideil_native_pointer.c"
  -- committed text and the input method's erase message, held while a key is with it
  | ideil_native_text_o "ideil_native_text.c"
  -- the uptime clock of AppKit's events and the display link turned into the frame trace's clock
  | ideil_native_clock_o "ideil_native_clock.c"
  -- the test program's stand-ins for the GUI's drawing parts
  | ideil_native_alone_o "ideil_native_alone.c"

c_objects objcLean
  | ideil_native_window_o "ideil_native_window.m"  -- the window, its delegate, the event poll
  | ideil_native_view_o "ideil_native_view.m"  -- the view: its layer, size, mouse and wheel
  | ideil_native_keys_o "ideil_native_keys.m"  -- keys and modifier keys
  -- committed and marked text, the candidate window's place (NSTextInputClient)
  | ideil_native_mark_o "ideil_native_mark.m"
  -- committed text: converted, its erase, its breaks, or refused with a beep
  | ideil_native_commit_o "ideil_native_commit.m"
  -- the text before the caret, the count rule and the rectangle the input method asks for
  | ideil_native_doc_o "ideil_native_doc.m"
  -- the input method's questions, answered from that text and the marked text
  | ideil_native_answers_o "ideil_native_answers.m"
  | ideil_native_lean_o "ideil_native_lean.m"  -- the calls from Lean
  | ideil_native_image_o "ideil_native_image.m"  -- images decoded by ImageIO
  -- a test hook: real NSEvents posted to the native window
  | ideil_native_inject_o "ideil_native_inject.m"
  -- a test hook: an input method's calls on the native view
  | ideil_native_inject_ime_o "ideil_native_inject_ime.m"
  -- a test hook: the document the input method sees and the refused commits, read back
  | ideil_native_inject_doc_o "ideil_native_inject_doc.m"
  -- a test hook: the test program's watch for its app coming in front
  | ideil_native_activewatch_o "ideil_native_activewatch.m"
  -- the GUI's window, keys, poll and close on the native view
  | ideil_gui_nwin_o "ideil_gui_nwin.m"
  -- the GUI's mouse, clipboard, pointer shape and wheel injection on the native view
  | ideil_gui_ninput_o "ideil_gui_ninput.m"

/-- The native view's window, view, keys, text input, queue, clock and image decoder in one
static archive, linked into both GUI builds. -/
target ideil_native_a pkg : System.FilePath := do
  let os := #[← ideil_native_queue_o.fetch, ← ideil_native_pointer_o.fetch,
    ← ideil_native_clock_o.fetch,
    ← ideil_native_window_o.fetch, ← ideil_native_view_o.fetch, ← ideil_native_keys_o.fetch,
    ← ideil_native_mark_o.fetch, ← ideil_native_text_o.fetch, ← ideil_native_doc_o.fetch,
    ← ideil_native_answers_o.fetch, ← ideil_native_image_o.fetch, ← ideil_native_commit_o.fetch]
  buildStaticLib (pkg.buildDir / "c" / "libideil_native.a") os

/-- The link arguments of both GUI builds. `-e` starts at the trampoline in `c/ideil_gui_main.c`,
which keeps the main thread for Cocoa. Every library is a framework of the macOS SDK
(`guiFrameworks`: AppKit, Metal, Core Animation, IOSurface, ImageIO, CoreText, WebKit and those
that they need). The clang and the linker of the Lean toolchain have no search path for the
frameworks of an SDK, so `guiSdkArgs` gives the paths of the chosen one. -/
def guiLinkArgs : Array String :=
  guiSdkArgs ++ guiFrameworks.flatMap (#["-framework", ·]) ++
    #["-lobjc", "-Wl,-e,_ideil_gui_entry",
      -- The GUI is the bundle's executable, and Lean's linker otherwise stamps minos 99.0, which
      -- LaunchServices refuses (-10825). The toolchain's libuv.a is built for 15.0.
      s!"-mmacosx-version-min={macMinVersion.1}.{macMinVersion.2}"]

/-- The macOS GUI, the test build (the executable of `IDEiL.app` in `bundle-app.sh --flavour test`).
It obeys the test hooks, and links the C test objects. It is not a default target, because it
must have macOS. -/
lean_exe «ideil-gui» where
  root := `IdeilGui.Main
  supportInterpreter := true
  -- the same options as the `IdeilGui` library, which also builds this root module (its globs):
  -- Lake keys a module's build on the options of the target that asked for it, so differing
  -- options would make each target rebuild the module the other left behind
  leanOptions := #[⟨`linter.missingDocs, true⟩]
  -- At most 32 entries (see `ideil_gui_extra_a`); the order is the link order.
  moreLinkObjs := #[ideil_gui_main_o, ideil_gui_nwin_o, ideil_gui_ninput_o,
    ideil_gui_win_o, ideil_gui_menu_o,
    ideil_gui_cocoa_o, ideil_gui_idle_o,
    ideil_gui_image_o, ideil_gui_open_o,
    ideil_gui_webview_o, ideil_gui_webview2_o, ideil_gui_webview3_o,
    ideil_gui_webfind_o,
    ideil_gui_webeval_o,
    ideil_gui_webview4_o,
    ideil_gui_icons_o,
    ideil_gui_scale_o,
    ideil_gui_raster_o, ideil_gui_monotext_o, ideil_gui_ct_o,
    ideil_gui_titlebar_o,
    ideil_gui_extra_a, ideil_gui_hooks_a, ideil_native_a, ideil_r_metal_a]
  moreLinkArgs := guiLinkArgs

/-- The macOS GUI, the product (the executable of `IDEiL.app` in `bundle-app.sh`). It has no test
hooks, and has `c/ideil_gui_nohooks.c` instead of the C test objects. -/
lean_exe «ideil-gui-product» where
  root := `IdeilGui.ProductMain
  supportInterpreter := true
  leanOptions := #[⟨`linter.missingDocs, true⟩]
  -- `ideil-gui`'s objects, with `ideil_gui_nohooks_o` for `ideil_gui_hooks_a`
  moreLinkObjs := #[ideil_gui_main_o, ideil_gui_nwin_o, ideil_gui_ninput_o,
    ideil_gui_win_o, ideil_gui_menu_o,
    ideil_gui_cocoa_o, ideil_gui_idle_o,
    ideil_gui_image_o, ideil_gui_open_o,
    ideil_gui_webview_o, ideil_gui_webview2_o, ideil_gui_webview3_o,
    ideil_gui_webfind_o,
    ideil_gui_webeval_o,
    ideil_gui_webview4_o,
    ideil_gui_icons_o,
    ideil_gui_scale_o,
    ideil_gui_raster_o, ideil_gui_monotext_o, ideil_gui_ct_o,
    ideil_gui_titlebar_o,
    ideil_gui_ndof_o,
    ideil_gui_extra_a, ideil_gui_nohooks_o, ideil_native_a, ideil_r_metal_a]
  moreLinkArgs := guiLinkArgs

/-- The GUI's renderer, key map, loop and features over the stub backend (no window). Some units
elaborate the text of a user's file (`LeanTests/Support/Header.lean`), so the program has Lean's
interpreter. -/
lean_exe «ideil-gui-test» where
  root := `LeanTests.Gui
  supportInterpreter := true

/-- The link arguments of `ideil-native-test`: the GUI's, and Carbon (the keyboard layout's
name). -/
def nativeLinkArgs : Array String := guiLinkArgs ++ #["-framework", "Carbon"]

/-- The native view driven through AppKit: a hidden window, real posted events, the packed words
checked against the key map of Lean; ImageIO's decoder checked against recorded fingerprints. It
links the GUI's main-thread loop (`c/ideil_gui_main.c`) and idle wait, and none of its drawing. It
is not a default target, because it must have macOS. -/
lean_exe «ideil-native-test» where
  root := `LeanTests.NativeView
  moreLinkObjs := #[ideil_gui_main_o, ideil_gui_cocoa_o, ideil_gui_idle_o,
    ideil_native_queue_o, ideil_native_pointer_o, ideil_native_clock_o, ideil_native_window_o,
    ideil_native_view_o,
    ideil_native_keys_o, ideil_native_mark_o, ideil_native_commit_o, ideil_native_text_o,
    ideil_native_doc_o, ideil_native_answers_o, ideil_native_lean_o, ideil_native_image_o,
    ideil_native_inject_o, ideil_native_inject_ime_o, ideil_native_inject_doc_o,
    ideil_native_activewatch_o, ideil_native_alone_o,
    ideil_gui_words_o, ideil_gui_bg_o, ideil_gui_watch_o, ideil_gui_refresh_o,
    ideil_gui_refreshtest_o,
    -- the font files that stay open (`LeanTests/FontFiles.lean`)
    ideil_gui_icons_o, ideil_gui_raster_o, ideil_gui_ct_o]
  moreLinkArgs := nativeLinkArgs

/-- The 3D pass drawn on the GPU (`LeanTests/Pass3DGpu.lean`): meshes uploaded and drawn into a 3D
target, the frame that shows it read back and its pixels checked; hostile commands refused; with
`--measure`, the upload and frame times of large meshes. No window is opened and no input is sent:
the backend draws offscreen (`c/ideil_gpu_probe.c`). It is not a default target, because it must
have macOS and a Metal device. -/
lean_exe «ideil-pass3d-test» where
  root := `LeanTests.Pass3DGpu
  moreLinkObjs := #[ideil_gui_main_o, ideil_gui_cocoa_o, ideil_gui_idle_o, ideil_native_alone_o,
    ideil_native_image_o, ideil_gui_imgmem_o, ideil_gui_pass3d_o,
    ideil_gpu_probe_o, ideil_r_metal_a]
  moreLinkArgs := guiLinkArgs

/-- The feature registry dump (commands, menu entries, key bindings, config keys) that
`scripts/feature-coverage.sh` checks `docs/FEATURES.md` against. Not a default target. -/
lean_exe «ideil-features» where
  root := `LeanTests.FeatureDump

/-- The docstring coverage check (`docs/STYLE.md` "Docstrings"): every public declaration without
a docstring, per module, read from the built environment. Not a default target. -/
lean_exe «ideil-doc-check» where
  root := `LeanTests.DocCheck
  supportInterpreter := true

/-- The reach gate (`LeanTests/Reach.lean`). It finds which declarations of the built environment
can get to a process start or a code load. It also finds those that can get to an elaboration, a
file open or a folder listing. It holds them against its lists, and also checks the symbols that the
C objects import. It is not a default target. -/
lean_exe «ideil-reach» where
  root := `LeanTests.Reach
  supportInterpreter := true

/-! ## Build-time art

The pictures of IDEiL are Lean values that PILean draws when the app is built
(`docs/design/images-and-figures.md`). `ideil-art` writes the macOS iconset, the disk-image
background and the comparison sheets on request (`scripts/bundle-app.sh`, `scripts/dmg-build.sh`).
The two targets below draw what a build from source shows into `.lake/build/art/`. -/

/-- The drawing of the pictures of IDEiL (`IdeilArt/`): a build tool over PILean, never linked into
the app. -/
lean_lib IdeilArt where
  globs := #[.submodules `IdeilArt]
  leanOptions := #[⟨`linter.missingDocs, true⟩]

/-- Draws IDEiL's pictures (`ideil-art --help`). -/
lean_exe «ideil-art» where
  root := `IdeilArt.Main
  leanOptions := #[⟨`linter.missingDocs, true⟩]

/-- `.lake/build/art/<file>`, drawn by `ideil-art <cmd> <path>` and drawn again when the program
changes. -/
def artFile (pkg : Package) (file cmd : String) : FetchM (Job System.FilePath) := do
  let some exe := pkg.findLeanExe? `«ideil-art» | error "no `ideil-art` executable"
  let bin ← exe.exe.fetch
  let out := pkg.buildDir / "art" / file
  buildFileAfterDep out bin fun bin => do
    IO.FS.createDirAll (pkg.buildDir / "art")
    proc { cmd := bin.toString, args := #[cmd, out.toString] }

/-- The Welcome page's mark (`.lake/build/art/logo.png`, `IdeilGui.Native.logoPath`), also the
manual's logo. -/
@[default_target]
target «ideil-art-logo» pkg : System.FilePath := artFile pkg "logo.png" "logo"

/-- The drawn file icons (`.lake/build/art/file-icons.bin`, `IdeilGui.FileIconStore`). -/
@[default_target]
target «ideil-art-icons» pkg : System.FilePath := artFile pkg "file-icons.bin" "icons"

/-! ## Test modules

`LeanTests` has no root module. The library below only makes Lake find and build the test modules
that the test executables import. Thus a new test module does not have an entry in this file. -/

/-- Every module under `LeanTests/`: the test support, the fuzz targets and the test modules the
test executables import. Not a default target. -/
lean_lib LeanTests where
  roots := #[]
  globs := #[.submodules `LeanTests]
