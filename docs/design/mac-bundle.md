# The macOS app bundle and its disk image

`IDEiL-CAD.app` is the GUI as a double-clickable macOS application, and `IDEiL-<version>-arm64.dmg` the disk
image IDEiL ships in (refused in this repository, below). This note covers how the bundle is laid out, how the GUI binary starts inside it and
receives documents, how the GUI is linked, and how the designed disk image is written without Finder.

Where it lives: `scripts/bundle-app.sh` (the bundle), `mac/Info.plist`, `mac/Credits.html`,
`mac/library/catalogue.txt`; the start-up Cocoa code `c/ideil_gui_cocoa.m`, the process entry
`c/ideil_gui_main.c`, documents sent to the running app `c/ideil_gui_open.m`, activation and the menu bar
`c/ideil_gui_menu.m` (the menus themselves are in `keys-and-menus.md`); the GUI's link in `lakefile.lean`
(`guiLinkArgs`, `macSdk`); the disk image in `scripts/dmg-build.sh`, `scripts/dmg-layout.py`,
`scripts/dmg-layout-read.py`, and its background in `IdeilArt/Dmg.lean`. The operator's description, with
the full table of the bundle's contents, is `docs/MAC-APP.md`. The product and test flavours of one tree
are in `product-build.md`; the bundle's input and output manifests (`BUILD-INPUTS.json`,
`BUILD-OUTPUTS.json`) and Verify This Build in `build-manifests.md`.

## The problem

1. Finder starts an application with no arguments and delivers the document to open as an Apple Event,
   which neither the Lean `main` nor the graphics library sees. The app must open what the user opened:
   a file, a folder, or nothing (the Welcome tab), at launch and later.
2. The app must start no program in an opened folder before the folder is trusted.
3. The bundle must be self-contained apart from the Lean toolchain, which is the user's (through elan),
   and must hold no path of the build machine.
4. The disk image should show a designed window (a background picture, two large icons, the app's icon on
   the volume) and be made by the build alone: no scripting of Finder, no window opened, nothing mounted
   where the user would see it.

## The design

### The bundle's layout

`bash scripts/bundle-app.sh [--flavour product|test] [--test] [--dmg] [--install] [--no-docs]
[--no-books] [--no-generator]` builds `dist/IDEiL-CAD.app` (the product) or `dist/test/IDEiL-CAD.app` (the
test build); the bundle's name comes from the app's identity (below). Nothing is downloaded: the manual, the bundled book and the blueprint generator are built from what
is on the machine, and a missing piece stops the build with its name. In outline:

| Path | What |
|---|---|
| `Contents/MacOS/cad-entry`, `Contents/MacOS/cad-measure` | the CAD launcher and the separate measuring program |
| `Contents/Frameworks/libleancad_LeanKernel.dylib`, `Contents/Frameworks/libcadview_CadView.dylib` | kernel and command plugins |
| `Contents/Resources/lean-libs/`, `Contents/Resources/cad-inventory.json` | compiled modules, the library list and the verified CAD file identities |
| `Contents/MacOS/IDEiL` | the GUI (`lake build ideil-gui-product`, renamed), the bundle's only `CFBundleExecutable`; system frameworks only |
| `Contents/MacOS/ideil-engine` | the built-in engine worker, statically linked: the supervised engine's fallback |
| `Contents/MacOS/ideil-engine-rt` | the shared-runtime launcher (`c/ideil_engine_rt.c`, plain C, system libraries only, no rpath) |
| `Contents/Frameworks/libideil_engine.dylib` | the engine library the launcher runs on the installed toolchain's checked shared runtime (`engine-worker.md`) |
| `Contents/Frameworks/libideil_vbp.dylib` | the blueprint site generator, run the same way (`blueprint.md`) |
| `Contents/Resources/` | the icon set, logo and file icons drawn by `ideil-art` at build time; the Codicons font; KaTeX's fonts; `licenses/`; `Credits.html`; `docs/html-multi` (the manual); `books/reference`; `library/catalogue.txt`; `fonts/newcomputermodern/` (the generator's math fonts); `src/` (the shipped source with its `MANIFEST`, opened read-only by the manual's source links); `BUILD-INPUTS.json`, `BUILD-OUTPUTS.json` |
| `Contents/Info.plist` | `mac/Info.plist` with the version and build identity filled in |

`Info.plist` declares the name and the bundle id (the app's identity, below), `LSMinimumSystemVersion` 26.0, `LSArchitecturePriority` `arm64`,
`NSHighResolutionCapable`, the `.lean` document type (`org.leanprover.lean-source`, exported) and folders as
documents with `LSHandlerRank` `Alternate` (so the app appears under Open With without taking over `.lean`
files), and `NSAllowsLocalNetworking` for the loopback site server. The bundle is signed ad hoc
(named signing overrides are refused). The Lean toolchain is not inside: the
app needs elan with Lean 4.36.0, as the terminal `ideil` does, and runs project toolchains by full path in
elan's toolchain folder, never through `PATH`. `bundle-app.sh` refuses a binary that holds a `/Users/` path
other than the Lean toolchain's own.

### The app's identity

This app is installed beside IDEiL, so the names under which it meets macOS and the home folder are its
own, kept in one Lean module, `Ideil/Core/AppIdentity.lean`: the name `IDEiL-CAD` (`CFBundleName`,
`CFBundleDisplayName`), the bundle `IDEiL-CAD.app`, the identifier `io.github.eric-vergo.ideil-cad`, the
executable `IDEiL`, the folder name `ideil-cad` and the About line. Every place that names a folder of the
app or a bundle reads it from there: the settings folder (`Ideil.Project.ConfigDir.configHome`), the cache
folders (`Ideil.Project.CacheDir.platformDir`, which the blueprint, auto-blueprint, Library and host-id
caches use), the recovery folder in the temporary folder (`Ideil.Project.Recovery.tempDirIn`), the app
bundles in which the manual, the Library's catalogue, the viewer and Verify This Build look
(`Ideil.Project.Docs`, `Library`, `Viewer`, `BuildVerify`), and the About message. macOS keys the
preferences domain, the saved window state, WebKit's website data and the privacy permissions by the
identifier, so a separate identifier keeps those apart with no code of ours.

The scripts cannot import a Lean module before anything is built, so `scripts/app_identity.py` reads its
literals by exact patterns and prints them (`get name|bundle|id|executable|folder|about`); `bundle-app.sh`,
`release-build.sh` (through `release-data.py bundle-name`), `accept.sh`, `mac-smoke.sh`, `mac-menu-check.sh`,
`tree-stamp.sh` and the test fixtures take the bundle's name from there. `mac/Info.plist` and
`release-data.py`'s `INFO_PLIST` repeat the name, identifier and executable, because the release compares
the bundle's `Info.plist` with that fixed key set; `app_identity.py check-source` fails when the three
disagree or when one of them is IDEiL's (`IDEiL.app`, `io.github.eric-vergo.ideil`, `ideil`), and
`check-bundle` checks a built bundle (its folder name, the four keys, the executable, the About line in
`Credits.html`, no value equal to IDEiL's identifier) after every assembly. `check-source` also scans the
code for IDEiL's settings and cache folders and its identifier, so that a change merged from IDEiL cannot
bring them back unseen. Shared on purpose: elan's toolchains, the projects'
build folders, the per-process files in the temporary folder and the `IDEIL_*` variables, which are not the
app's own. The names of the code (programs, menu items, the window title) stay IDEiL's.

### Starting inside the bundle

The GUI binary is linked with `-e _ideil_gui_entry` (`c/ideil_gui_main.c`): Cocoa, and so the window,
needs the process's main thread, while Lean's runtime runs the Lean `main` on a new thread. The entry
starts Lean's C `main` on a second thread and serves its jobs on the main one (`ideil_gui_on_main`). Before
that, on the main thread, it calls `ideil_gui_cocoa_prelaunch` (`c/ideil_gui_cocoa.m`), which does nothing
outside a `.app` (so test runs of `.lake/build/bin/ideil-gui` are unaffected). Inside a bundle:

1. **The elan check.** If `$ELAN_HOME/bin/lean` (else `~/.elan/bin/lean`) is not executable, the install
   hint goes to standard error and, for a Finder launch, into an alert; the process exits 1.
2. **The document.** With arguments (`open IDEiL-CAD.app --args f.lean`, or the executable run from a shell)
   Cocoa is not started here. Without, `NSApplication` runs until launching finishes: an open-documents
   event arrives through `application:openFiles:` before `applicationDidFinishLaunching:`, and either ends
   the run loop (`[NSApp stop:]` plus a posted event, so the stop is seen at once). All documents of the
   event are kept; a second firing is ignored.
3. **The working directory**: the first folder among the documents, else the last file's folder.
4. **`PATH`** (`setupPath`): IDEiL's own toolchain's `bin` when elan holds it, elan's `bin`, Homebrew's and
   `/usr/local`'s `bin`, then the inherited `PATH`, for the terminal panel's shell and the tools IDEiL itself
   runs. Nothing is run to compute it, so the start-up starts no program in the document's folder; a
   project's own toolchain runs by full path once the folder is trusted (`workspace-trust.md`).
5. The Lean `main` gets the documents as arguments, or none. The native window later finds
   `NSApplication` already launched and keeps it.

In Lean, no argument opens the **Welcome** tab; the workspace root is the working directory except `/` (a
Finder launch), which means no folder until one is opened. A folder argument is the workspace root (its Lake
workspace when it is inside one).

**Documents sent to the running app** (`open -a IDEiL x`, a Dock or Finder drop, Open With): the first frame's poll
installs IDEiL's own `kAEOpenDocuments` handler (`c/ideil_gui_open.m`), which only queues the paths; Lean reads them each
frame (`Backend.pollOpen` → `AppMsg.openPaths`): a folder becomes the workspace, a file opens as a tab.
The same file holds the Open Folder / Open File panel (`NSOpenPanel`, run modally on the main thread while
the Lean thread waits). One window per process; `open -n` starts a second copy.

**Activation.** After the window opens the app sets the regular activation policy and activates itself, then
builds the menu bar (`keys-and-menus.md`). A background test instance (`IDEIL_GUI_BACKGROUND=1`, test build)
never activates.

**Standard error.** With `IDEIL_GUI_STDERR=log` standard error goes, before any Lean code runs, to a new
`ideil-gui-stderr-<pid>.log` in the per-user temporary folder, removed at exit when nothing was written;
otherwise the inherited standard error stays. `IDEIL_GUI_TRACE=1` logs the launch's phases as
`gui-launch <monotonic ms> <phase>` (`IdeilGui.Loop.launchTrace`: `main`, `engine`, `run`, `state`, `window`,
`menu`, `open`, `first frame`, `glyphs warmed`).

### The GUI link

`guiLinkArgs` (`lakefile.lean`): the GUI links the system's frameworks only: Cocoa, Metal, QuartzCore,
IOSurface, ImageIO, CoreGraphics, CoreText, CoreServices, Foundation, AppKit, UniformTypeIdentifiers and
WebKit. No library outside the SDK is linked (`tests/build/provenance.sh` checks the built binaries). The
GUI links with
`-mmacosx-version-min=26.0`, which `LSMinimumSystemVersion` matches.

**The SDK** (`macSdk` and the definitions before it in `lakefile.lean`). The GUI is linked by the Lean
toolchain's own `ld64.lld`, which reads an SDK's library stubs (TAPI `.tbd` files) only when it knows every
target they name. So the lakefile chooses the SDK from the ones installed in the system's SDK folders, and the
choice does not depend on how the build is started: not on the selected developer directory (`xcode-select
-p`, `DEVELOPER_DIR`), and not on `SDKROOT`, which Apple's tool shims (`/usr/bin/python3`, `/usr/bin/git`,
`/usr/bin/make`) set for every program they start. A Mac with the Command Line Tools, with Xcode, or with both
builds the same way whichever of the two is selected and whatever started Lake. No program is run to make the
choice.

- **Candidates**: every `MacOSX*.sdk` entry of `/Library/Developer/CommandLineTools/SDKs` and of
  `/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs` (`macSdkFolders`), and
  nothing else. Names that resolve to one folder (`MacOSX.sdk`, `MacOSX27.sdk`, `MacOSX27.0.sdk`) are one
  candidate, named by its resolved path.
- **Usable** (`macSdkVersion`): its `SDKSettings.json` gives a `Version` of 26.0 or later (the deployment
  target, `macMinVersion`), and each stub the link opens is present and readable. The stubs are the table
  `macSdkStubs`: the 21 files that the linker lists (`-Wl,-t`) for the GUI's link against the macOS 26.5 SDK,
  which are the stubs of the twelve frameworks of `guiFrameworks`, of the libraries those export again (AppKit,
  Foundation, CoreFoundation, ApplicationServices and others), `usr/lib/libobjc.A.tbd` and
  `usr/lib/libSystem.tbd`. A stub is readable (`stubReadable`) when every target it names, at every place a stub
  names one, is `<architecture>-<platform>` with an architecture and a platform from the lists the linker knows
  (`stubArchs`, `stubPlatforms`), and one of them is `arm64-macos` or `arm64e-macos`. The places are the entries
  of each `targets:` list, in brackets or as a block of `-` lines, and the value of each `target:` key (the
  `uuids` entries); quotation marks do not count; a key with no entry makes the stub unreadable. A stub with one
  unknown target is not readable: the linker refuses the whole file. The stubs of the macOS 27 SDKs name
  `arm64e.x1-macos`, which that linker does not know, so those SDKs are not usable; the macOS 26 SDKs are.
- **The choice** (`macSdkBest`): the usable SDK with the newest version; of two with the same version the one
  from the earlier folder in the order above (the Command Line Tools first), then the one whose path sorts
  first. The same set of installed SDKs always gives the same answer.
- **The override**: `IDEIL_MACOS_SDK=<SDK folder>` makes that folder the only candidate (an SDK in another
  place, such as an Xcode that is not `/Applications/Xcode.app`). When it is usable it is the choice, by its
  resolved path; when it is not, or is not there, configuration has no SDK and the error names the variable.
  The folders beside it are not searched, and there is no fall-back to the installed SDKs: a variable that is
  set decides or fails.
- **Whose environment counts**: an ordinary build trusts the builder's environment for this one variable of
  IDEiL's own and for nothing else; the sealed build, and so every bundle and release, takes none of the
  builder's environment (`sealed_env` is `env -i`: no `IDEIL_MACOS_SDK`, no `SDKROOT`, no `DEVELOPER_DIR`), and
  it refuses a GUI link whose SDK is outside the two system folders.
- **None usable**: the non-GUI targets build as before; a GUI program's build stops at its first object
  (`CFlags.leanSdk`, the flags of `c/ideil_gui_main.c`, which every GUI program links) with the folders
  searched and, for each SDK found, why it is not usable.
- **When**: Lake evaluates the choice when it configures the package (`guiSdk`, from which `guiSdkArgs` gives
  the link's search paths) and keeps it until it configures again. A configuration can be stale: SDKs were
  installed or removed, or the variable changed. `CFlags.leanSdk` checks it at every build of a GUI program
  (`macSdkProblem`) and stops with a text that names `lake -R build <target>`: when the configured SDK's
  `SDKSettings.json` is not there, and when the package was configured without an SDK (the text then says
  which SDK is usable now, or what was tried). So a stale configuration never reaches the linker's own error.
  A sealed build configures in its new directory.

C objects are compiled by `/usr/bin/cc`, the compiler of the selected developer directory, against that
directory's SDK headers; the GUI uses no API newer than its deployment target, so the headers of a newer SDK
and the stubs of the chosen one fit. Both are recorded: `BUILD-INPUTS.json` has the link SDK (`sdk`: path,
version, the hash of its `SDKSettings.json`, read from the GUI's link response file) and the compiler with its
SDK (`compiler.cc`; `compiler.sdk`, `compiler.sdk_version` and `compiler.sdk_settings_sha256`: the resolved
folder that `xcrun --show-sdk-path` names, the `Version` of its `SDKSettings.json` and that file's hash;
`compiler.sdk_found` is false, and the three are empty, when `xcrun` names no folder), and among its settings
`IDEIL_MACOS_SDK` (empty in a bundle; `SDKROOT` is not recorded: the system's `python3` that writes the file
gets one from the shim that starts it, which is not the builder's setting). The sealed build's `SEAL` has
`cc`, `sdk` and `link-sdk` lines, the last two each with the SDK's folder, the `Version` of its
`SDKSettings.json` and that file's SHA-256 (`sdk none …` when `xcrun` names no folder); it refuses a GUI link
that names an SDK outside the system's SDK folders, an input outside that one SDK, the toolchain and the
sealed sources, and any input written with a `.` or `..` component (such a path starts in an accepted folder
and can name another one). The bytes of the built programs depend on the
compiler and on both SDKs (a link records each library's version from the SDK's stubs and binds each symbol to
the library the stubs name; a program the system compiler links, `ideil-engine-rt`, records its SDK's
version), so they are the same only for the same compiler and SDKs; nothing of the proved chapter depends on
them.

The product executable and `ideil-engine` each link the Lean runtime, elaborator and kernel statically. The
bundle is Apple silicon only.

### The designed disk image

In this repository `bundle-app.sh --dmg` is refused: the image stages the app as `IDEiL.app`, the installed
IDEiL's name, and dragging it onto `Applications` would replace that app. For IDEiL, `--dmg` (the product
only) runs `scripts/dmg-build.sh build APP IMG` after the bundle is complete and signed,
and `dmg-build.sh check IMG` on the result. The image step is a script of its own so that its test
(`tests/build/dmg_build_test.py`) runs exactly the code path of `--dmg` on a small stand-in app, and so that
its `EXIT` trap (detach everything attached, remove the scratch) covers the image step alone. The same test
checks the refusal here: `bundle-app.sh --dmg` exits 2 with its reason in both builds and builds nothing.

**Build**, without Finder and without opening the image:

1. the background drawn for this version and architecture (`ideil-art dmg`, PILean, at 640 × 400 points
   once at 1 and once at 2 pixels per point, lettered by the program in single-stroke drafting letters, so no
   font is involved), joined into one Retina TIFF (`tiffutil -cathidpicheck`);
2. a stage: the app as `IDEiL.app`, an `Applications` link to `/Applications`, the picture as
   `.background/background.tiff`, the app's own `IDEiL.icns` as `.VolumeIcon.icns`;
3. a blank read-write HFS+ image of volume `IDEiL`, sized from the stage with room to spare (the layout is
   written after the image is attached, because the background's alias records the mounted volume's folder
   and file ids), created without attaching, then attached under a fresh scratch folder in `/tmp`
   (`IDEIL_DMG_SCRATCH` may move it only to another folder under `/tmp`) with `-nobrowse -noautoopen`, so
   nothing is mounted under `/Volumes`;
4. the stage copied in (`ditto`), the two dotted items hidden (`chflags`), the volume's custom-icon bit
   (0x0400 in the root folder's `com.apple.FinderInfo` Finder flags) set with `xattr` keeping the other
   bytes, the window layout written (`dmg-layout.py`), the system folders a read-write mount may get removed,
   the volume flushed and detached without force;
5. conversion to the compressed read-only image that ships, UDZO at zlib level 9;
6. `check`, and `IMG.sha256` beside the image in `shasum -a 256`'s own form, so `shasum -a 256 -c` in that
   folder checks a copy.

**Check**, on the image as shipped (a check of the read-write image before conversion would miss a loss in
the conversion): UDZO with an HFS+ volume named `IDEiL`; attached read-only, with its checksums checked as a user's attach checks them, it
holds exactly `.DS_Store`, `.VolumeIcon.icns`, `.background`, `Applications` and `IDEiL.app`; the link points
to `/Applications`; the app's signature verifies (`codesign --verify --deep --strict`); the picture is a hidden
two-image TIFF of 640 × 400 and 1280 × 800 pixels equal to the build's; the volume icon is hidden, equal to the
app's icon, with the custom-icon bit set; the layout reads back with the design's arguments through the
independent reader, which checks the alias's folder and file ids against the mounted files. Every problem is
printed as `FAIL: …`, and a failed check removes the image.

**The layout writer** (`dmg-layout.py`, Python's standard library only) writes the volume's `.DS_Store`
from arguments: the items' icon positions, the window's bounds with every bar off, the icon view's options and
the background picture's alias. The geometry is all arguments (the design's are in `LAYOUT` of
`dmg-build.sh`: window 640 × 400 points, icons 128, labels 14, `IDEiL.app` at (170, 168), `Applications` at
(470, 168)); the writer holds nothing of the design. Its choices:

- The background is referenced by a classic version-2 alias record, written field for field and tag for tag
  as macOS's own Alias Manager writes it; the test compares the two records on a scratch HFS+ image whenever
  `hdiutil` exists. Where the format's descriptions leave a detail open (the disk type, the volume
  attributes, local time in the header's dates and UTC in the high-resolution ones, a NUL before the file name
  in the Carbon path), the writer follows what macOS writes.
- The Alias Manager's alias of the image file itself is left out: it would record where the read-write image
  lay on the build machine.
- The mount path recorded is `/Volumes/IDEiL`, where the image mounts on the user's machine, not the build's
  scratch mount point (`--alias-mount` overrides). The writer refuses to write a file that contains `/Users/`.
- One B-tree leaf only: the layout's records fit in one 4096-byte leaf, and the writer refuses a layout that
  would not, rather than writing internal nodes.

**The reader** (`dmg-layout-read.py`) shares no code with the writer, so a mistake in the writer's
understanding of the format is not repeated by the check. It bounds-checks every read, rejects files over
1 MiB, guards the B-tree against cycles and depth, reads trees of any depth, and raises only its own error on
hostile input.

**Reproducibility.** The layout file is the same for the same sources and folder ids, and the picture's bytes
are the same for the same sources (`ideil-art check` compares their SHA-256 with `tests/art/hashes.txt`). The
image as a whole is not byte-reproducible: HFS+ records the build's clock in the volume header and in every
file's dates, the alias carries the volume's and the picture's creation dates, and the compressed chunks and
checksums follow from those bytes. The recorded SHA-256 identifies one build's image, not the sources.
`BUILD-OUTPUTS.json` describes the bundle inside the image, not the image, since the image is made from the
finished, signed bundle.

## Alternatives considered

- **A separate launcher executable that `exec`s the GUI**: for a document launch the launcher has to run Cocoa
  itself to receive the Apple Event, and a second process image then has to take over the application that
  Cocoa registered. Handling the event inside the GUI binary, before the Lean thread starts, keeps one process
  image and one registration.
- **Handling the Apple Event in the GUI's main loop**: `NSApplication` installs its own event handlers when it
  finishes launching, inside the graphics library's window creation, which runs late from Lean, and the file
  would arrive after the Lean `main` has decided what to open. After launch, a handler of IDEiL's own does
  receive later documents.
- **A shell-script executable**: it receives no document (Apple Events, not arguments).
- **Running the toolchain at start-up to find its prefix for `PATH`**: it would start a program before any
  folder is trusted, and its time would be part of every launch.
- **Exporting `SDKROOT` in the environment scripts**: every caller would have to set the variable, and the
  sealed build cleans its environment; the lakefile's choice needs no variable and is recorded.
- **Taking `SDKROOT` first when it names a usable SDK**: Apple's tool shims export `SDKROOT=<the selected
  SDK>` to their children, so a `lake build` started beneath `python3`, `git` or `make` would follow the
  selected developer directory while one started from a shell would not. A variable that tools set on their
  own cannot carry the builder's intent; `IDEIL_MACOS_SDK` is set by nobody but the builder.
- **Following the selected developer directory** (`xcrun --show-sdk-path`, with a fallback to the SDKs beside
  it), or adding its SDK and that SDK's folder to the candidates: selecting Xcode, whose folder holds one SDK,
  then leaves no SDK the linker reads, although the Command Line Tools' usable SDK is still installed; the
  same sources would link against different SDKs on one Mac from one day to the next; a path that does not
  exist would still add the SDKs beside it; and `xcrun`, run at every configuration, can wait without a
  limit. The two system folders and the one variable need no program.
- **Checking only the stubs the link line names** (the twelve frameworks and `libobjc`): the link also opens
  `libSystem.tbd` and the stubs of the libraries the frameworks export again, and fails on an unreadable one
  of those just the same. The table is the linker's own list, and `tests/build/sdk_linker.sh` makes the link
  again and compares.
- **Reading only bracketed `targets:` lists**: a stub also names targets in block lists and in `uuids`
  entries, and the linker refuses a stub for an unknown target at any of them.
- **Linking the GUI with the system's linker** (`/usr/bin/ld`, which reads every installed SDK): the product
  would then be linked by a tool that follows the selected developer directory and is not pinned, in place of
  the toolchain's linker, whose every file `scripts/toolchain-pins.txt` pins; and the build would need the
  newest SDK's linker rather than any macOS 26 SDK.
- **Asking the linker itself whether it reads an SDK** (a trial link per candidate): a process start per
  candidate at every configuration, where reading the stubs' target lists gives the same answer; the rule's
  lists are checked against the linker on stand-in stubs.
- **The oldest usable SDK** in place of the newest: closest to the deployment target, but it would pick an SDK
  that an update is about to remove, and a partial old SDK folder would need more checks to rule out.
- **Passing the chosen SDK to the C compiler too** (`-isysroot`): the non-GUI programs, which need no SDK
  choice today, would then fail to build on a Mac without a usable link SDK.
- **The disk image's steps inline in `bundle-app.sh`**: a test would have to build a real bundle, and a trap
  there would cover the whole bundle build.
- **Scripting Finder to arrange the window**: IDEiL's tools never script Finder or open the image; the layout
  is written as a file. **Taking another project's writer**: the format is the one the MIT-licensed `ds_store`
  and `mac_alias` projects read and write, and no code of theirs is copied or ported.
- **LZFSE compression**: smaller and faster, but not the UDZO format chosen.

## Measurements

None recorded with a method for the start-up or the image step.

## What is tested and what is proved

Tested:

- the SDK choice: `tests/build/sdk_choice.sh` (the lakefile's own definitions on stand-in SDK folders: the
  Command Line Tools only, Xcode only, both in either order, none usable, equal versions, two major versions,
  an SDK under several names, a missing stub of the table, the override usable, unusable and absent; the stub
  rule on texts; the texts of a stale configuration), in the gates' `local-headers` stage;
  `tests/build/sdk_linker.sh` (the pinned toolchain's `ld64.lld` on stand-in stubs: the link passes exactly
  for the architecture and platform names of `stubArchs` and `stubPlatforms` and for the stub forms that
  `stubReadable` accepts, so a toolchain whose linker knows other targets fails it; and the table `macSdkStubs`
  against the stubs a real link of the GUI's frameworks opens in the chosen SDK) and
  `tests/build/sdk_configure.sh` (the toolchain's Lake configuring a scratch package with the SDK section:
  the same SDK when started directly and beneath a stand-in tool that exports `SDKROOT` and `DEVELOPER_DIR`;
  the override; a removed SDK and a configuration without one each named with `lake -R`), in the gates'
  `sdk-link` stage; the sealed build's rules for the linked SDK and for the link's inputs (the place, `..`
  and `.` components, the environment without the builder's variables, the SDK's version and digest) in
  `scripts/sealed-build.sh rules-selftest`;
- the app's identity: `python3 -I scripts/app_identity.py check-source` and `selftest` (planted faults in
  fake checkouts and bundles; the gates' `app-identity` step), `check-bundle` after every assembly of
  `bundle-app.sh`; `LeanTests/AppIdentity.lean` (the values, and every folder and bundle path derived from
  them under the app's names, the viewer's installed app included);
  `tests/pty/test_app_identity.py` (a terminal session in a fresh home: trust, save, a setting, close, quit,
  and every file it made is under `~/.config/ideil-cad`, none under IDEiL's names); the home guard watches
  both apps' folders (`scripts/home_guard.py`);
- the bundle: `scripts/bundle-app.sh --test` (the test build opened twice on a copy of
  `tests/fixtures/ok.lean`, as a document and with arguments, under the GUI lock, each run checked to draw a
  canvas), `scripts/mac-smoke.sh`, `scripts/product-check.sh` (the product's static checks);
- the menu bar and activation on the real app: `scripts/mac-menu-check.sh`; the bar's data: `LeanTests/MacMenuBar.lean`;
- the disk image: `tests/build/dmg_layout_test.py` (the writer against the reader, the alias against the Alias
  Manager's on a scratch image, the reader on every truncation, crafted counts and seeded mutations),
  `tests/build/dmg_build_test.py` (the image step on a stand-in app); the background's hashes and contrast by
  `ideil-art check` (`scripts/qa.sh` stage `art-sync`).

Proved: nothing in this note.

## Known limits

- The app is signed ad hoc and not notarized: a copy built on another Mac is refused at its first launch until
  the user allows it in System Settings. Each ad hoc build has a new code signature, so macOS asks again for
  access to protected folders after a reinstall (`docs/MAC-APP.md` "Privacy prompts and the terminal").
- One window per process.
- macOS 26 or later, Apple silicon only.
- The Lean toolchain is not bundled; without elan and Lean 4.36.0 the app says so and exits.
- `WindowBounds` holds the window's content size (640 × 400), as widely used disk-image tools pass it. Finder's
  own rendering of the window (the picture's fit, the label colours in light and dark appearance, whether the
  content is the full 640 × 400 points) is checked by eye, since no tool or test opens a Finder window; if Finder
  takes the bounds as the frame, the fix is one argument (`--window 640x428` in `LAYOUT`).
- The disk image is not byte-reproducible (above).
