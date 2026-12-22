/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# Test hooks, which only the test build obeys

The IDEiL suites drive the real app through environment variables. The variables set these items:

* a step script for the GUI, and a file of injected input;
* a program that receives the URLs that IDEiL opens;
* the shell of the terminal panel;
* a screenshot and a timed close;
* the programs that IDEiL runs as its engine worker, its viewer window, its blueprint site generator
  and its kernel checkers;
* the checkers of the kernel replay of a generated site;
* the trust store (a file that can trust all folders, or trust switched off);
* the native file dialogs;
* the test page of the web tab, its handling of other sites, and the documentation site that Open in
  Docs links to;
* a delay of the goals answer of the infoview.

In a shipped app, a process of the user can set the environment of a later launch
(`launchctl setenv`). With those variables, that process can then run a program that it selects when
IDEiL opens a link or a Lean file. They also let it drive the UI from a file. Thus, IDEiL is built
in two flavors from one tree:

* The **product** (`ideil-product`, `ideil-gui-product`, and `ideil-engine`, the engine program that
  each build starts as its worker) obeys none of them. This is what `scripts/bundle-app.sh` ships.
  Each `get` below is `none`, and `trustOffAllowed` is false. The trust records are those of the
  settings folder, and the binary does not contain the names of the variables.
* The **test build** has a root module that calls `Ideil.Rt.TestBuild.install` before all other
  code. The test build is `ideil` and `ideil-gui`, the executables that each suite and harness runs.
  It also includes `ideil-engine-hooks`, the engine program for the tests of its own faults. This
  call fills `table` with the reads of the real variables. Its window and terminal titles then say
  "test mode" when one of them is set (`titleMark`).

A hook is a constructor of `Hook`. Only `Ideil.Rt.TestBuild` names the variable that it stands for.
Thus, a new hook is one constructor here and one line there, and it exists in the test build only.
The C side of the same split is the link. The product links `c/ideil_gui_nohooks.c` instead of the
objects for injection, background and page queries (`lakefile.lean`).

## References

* `docs/design/product-build.md`: the two flavors and the alternatives.
* `docs/SECURITY.md`, S-12.
-/

namespace Ideil.Rt.TestHooks

/-- A test hook: an environment variable that only the test build reads. -/
inductive Hook where
  /-- A file of GUI steps (`IdeilGui.Script`). -/
  | guiScript
  /-- The built-in demonstration script (`1`). -/
  | guiDemo
  /-- One window PNG, written after `guiShotMs`. -/
  | guiShot
  /-- The delay of `guiShot` in milliseconds. -/
  | guiShotMs
  /-- The folder for a script's relative `shot` paths. -/
  | guiShotDir
  /-- `1`: shots hold the drawn canvas only. -/
  | guiShotCanvas
  /-- Close the window after this many milliseconds. -/
  | guiQuitMs
  /-- `1`: a scripted run's window is drawn inactive. -/
  | guiUnfocused
  /-- A file of input lines the app replays as its own events (read by the C side). -/
  | guiInject
  /-- `1` or `watch`: a never-active test instance (read by the C side). -/
  | guiBackground
  /-- The program that receives the URLs that IDEiL opens, instead of the opener of the system. -/
  | openUrl
  /-- The terminal panel's program. -/
  | shell
  /-- The terminal panel's arguments. -/
  | shellArgs
  /-- `dx,dy` in hundredths of a point: every canvas tile drawn that far off its place (the
  sub-point golden). -/
  | guiTileShift
  /-- `1`: a sample of the sub-point ops in every frame's chrome (`IdeilGui.subPointSample`). -/
  | guiSubptSample
  /-- A Library catalog file that IDEiL reads instead of the one shipped with IDEiL (its items can
  then name a local `file://` source). -/
  | libraryCatalogue
  /-- The program that runs as the worker of the supervised engine, instead of the one next to
  IDEiL. -/
  | workerExe
  /-- The program of the viewer window of the terminal editor, instead of the one next to it or the
  installed app. -/
  | guiBin
  /-- The blueprint site generator, instead of the one in the app or the project's own generator
  (`off`: none). -/
  | blueprintGenerator
  /-- The program that the kernel replay of a generated site runs as `con-leche`, instead of the one
  in the Lean installation of the project. It is a stand-in checker for the replay flows. -/
  | siteConLeche
  /-- The program a generated site's kernel replay runs as `con-ron`, likewise. -/
  | siteConRon
  /-- The value of the generator's switch of its kernel replay (`off`, or another value, which the
  generator refuses with a reason). -/
  | siteKernelChecker
  /-- The workspace trust store: a file of trust records instead of the records of the settings
  folder, or `off` (trust switched off). -/
  | trust
  /-- A toolchain folder whose `bin/` holds the kernel checkers that IDEiL runs, instead of the
  folder of IDEiL's own toolchain. (The editor shows the answer of a checker as a verified
  check.) -/
  | toolchain
  /-- `1`: no native file dialog. The path prompt is used instead (a scripted run cannot answer a
  native dialog). -/
  | guiNoDialogs
  /-- What the GUI's Open URL in Web View prompt starts with. -/
  | webTestUrl
  /-- `tab`: other sites open in a web tab instead of the browser. -/
  | webExternal
  /-- The documentation site that Open in Docs links to, instead of the online docs of Mathlib. -/
  | docsBase
  /-- The milliseconds that IDEiL holds back the goals answer of the infoview after the engine gave
  it. This makes a slow answer, for the pacing tests of the frame loop. -/
  | goalsDelayMs
  /-- `on` or `off`: the status bar shows when the settings file does not tell. The product hides
  it. The suites keep it on, so their frames keep the bar. -/
  | statusBar
  /-- `1`: the children that this process starts keep a crash handler that they inherit. (This is
  a test's own handler. It answers a crash that the test causes on purpose, with no report and
  no dialog.) If not set, the handler is reset as under the crash reporter of a terminal
  (`Ideil.Rt.IO.spawn`). -/
  | keepCrashPorts
  /-- The name of one trust gate to leave open (`engine`, `lake`, `git`, `blueprint`, `tex`,
  `image`, `symbols`). The trust suites run the hostile project one time for each gate, with only
  that gate open, and their detectors must fire. Thus, the suites find a detector that cannot fire.
  -/
  | trustHole
  /-- A file that gets one line for each process that IDEiL starts (the program as started and its
  working directory), whatever `PATH` holds. It is the record of the trust suites of each start. -/
  | spawnLog
  /-- A fault to inject. These are all the values:

  * `worker-hang-hello`: the worker of the engine sleeps before it starts;
  * `worker-exit-on-goals`: the worker exits on the first goals request;
  * `worker-keep-stdio`: the worker (also a CAD worker) keeps the pipes of its protocol on fd 0
    and fd 1;
  * `cad-file-alter`: one byte of each file of the CAD worker is changed after it is read;
  * `cad-file-vanish`: each file of the CAD worker is removed before it is read;
  * `cad-start-pause`: the session of a CAD worker waits after the worker's process started;
  * `cad-no-metal`: the CAD view of the GUI has no Metal pass;
  * `blueprint-throws`: the blueprint command throws, for the guard of the loop. -/
  | fault
  /-- How long `worker-hang-hello` sleeps and `cad-start-pause` waits, in milliseconds (default
  60000). -/
  | faultHangMs
  /-- A file whose number the supervised engine's watchdog reads as its worker's memory in MB. -/
  | workerRssFake
  /-- 16 lowercase hex digits: the host id of this process's recovery copies
  (`Ideil.Project.Recovery.hostId`) instead of the one made from the machine's hardware UUID, so a
  suite can stage a second computer on one settings folder. -/
  | hostId
  /-- The least time in milliseconds between two periodic rounds of questions about the inputs of
  the part `packages` (`EngineBridge.askInputs`). It stands in for the long interval of a project
  with many packages, for the terminal tests of the two parts with a small project. -/
  | inputsPackagesFloorMs
  /-- `<file name>=<ms>`: each periodic round of questions about the inputs of a followed document
  with this file name counts as at least `ms` milliseconds long (`EngineBridge.startInputs`). It
  stands in for a document whose rounds are slow (a large project), for the terminal test of a
  switch from such a document to a small one. -/
  | inputsCostFloor
  /-- A text that a stand-in for a different program writes at the path of a new file. It writes
  it at the moment between the write of the new file's text beside the path and the step that
  gives the text the path's name (`Ideil.Rt.IO.writeChecked`, the step `"install"`). Thus the
  terminal and GUI tests can show that a save never replaces a file that appears at that moment.
  -/
  | savePlant
deriving BEq, Inhabited

/-- Every hook, in declaration order. -/
def Hook.all : Array Hook :=
  #[.guiScript, .guiDemo, .guiShot, .guiShotMs, .guiShotDir, .guiShotCanvas, .guiQuitMs,
    .guiUnfocused, .guiInject, .guiBackground, .openUrl, .shell, .shellArgs, .guiTileShift,
    .guiSubptSample, .libraryCatalogue, .workerExe, .guiBin, .blueprintGenerator,
    .siteConLeche, .siteConRon, .siteKernelChecker, .trust, .toolchain, .guiNoDialogs,
    .webTestUrl, .webExternal, .docsBase,
    .goalsDelayMs, .statusBar, .keepCrashPorts, .trustHole, .spawnLog, .fault,
    .faultHangMs, .workerRssFake, .hostId, .inputsPackagesFloorMs, .inputsCostFloor,
    .savePlant]

/-- What a build reads its hooks through: the value of each hook and the variable names to keep
out of the terminal panel's environment. -/
structure Table where
  /-- The value of the hook. It is `none` when the hook is not set. -/
  read : Hook → IO (Option String)
  /-- The variables of the hooks, which the terminal panel's shell does not inherit. -/
  names : Array String

/-- The table of this process. It is `none` in the product (no hook is read). The root of the test
build sets it one time, before all other code runs (`Ideil.Rt.TestBuild.install`). -/
initialize table : IO.Ref (Option Table) ← IO.mkRef none

/-- True if this process is the test build (a table is installed). -/
def isTestBuild : IO Bool := return (← table.get).isSome

/-- The value of hook `h`: always `none` in the product. -/
def get (h : Hook) : IO (Option String) := do
  match ← table.get with
  | some t => t.read h
  | none => return none

/-- True if the `trustHole` hook of the test build names `gate`. That one trust gate is then left
open, so the trust suites can show that their detectors fire when a gate is not there. This is
always `false` in the product, which reads no hook. -/
def holeOpen (gate : String) : IO Bool := return (← get .trustHole) == some gate

/-- True if hook `h` is `1`. -/
def flag (h : Hook) : IO Bool := return (← get h) == some "1"

/-- Hook `h` as a number, else `default` (unset, not a number, or the product). -/
def nat (h : Hook) (default : Nat) : IO Nat := return ((← get h).bind String.toNat?).getD default

/-- The stand-in of a unit test for the steps of `Ideil.Rt.IO.writeDurable`. It is called with the
name of the step (`"data"`, `"rename"`, `"dir"`) before the step runs. It can throw to simulate a
failure or a power failure there. Only the unit tests set it (it is not an environment variable). It
is `none` in the apps. -/
initialize durableStandIn : IO.Ref (Option (String → IO Unit)) ← IO.mkRef none

/-- The stand-in of a unit test for a different program at the steps of `Ideil.Rt.IO.writeChecked`.
It is called with the path and the name of the step:

* `"found"`: the path was examined;
* `"install"`: the text of a new file is written next to the path and flushed to the disk, and is
  about to take the free name of the path;
* `"swap"`: the new text is written next to the path and flushed; the last look at the path comes
  next;
* `"exchange"`: the last look found the file that the tab recorded, and the two names are about to
  be exchanged;
* `"inPlace"`: the file is open to be written in place.

It can create, change or remove files to simulate a program that writes at that moment. Only the
unit tests set it (it is not an environment variable). It is `none` in the apps. -/
initialize saveStandIn : IO.Ref (Option (String → System.FilePath → IO Unit)) ← IO.mkRef none

/-- The stand-in of a unit test for the exchange of two names in `Ideil.Rt.IO.writeChecked` (the
system's `renamex_np` with `RENAME_SWAP`), called with the two paths instead of it. A test uses it
to stand for a volume after whose exchange the first name holds nothing, or for an exchange that
fails with a given error. Only the unit tests set it (it is not an environment variable). It is
`none` in the apps. -/
initialize swapCall : IO.Ref (Option (String → String → IO Unit)) ← IO.mkRef none

/-- The stand-in of a unit test for a different program while the site server answers
(`Ideil.Project.Serve`), called with the name of the step and a path:

* `"open"`: the server checked the real path of a file, and is about to open it.

It can change files or links to simulate a program that changes the site at that moment. Only the
unit tests set it (it is not an environment variable). It is `none` in the apps. -/
initialize serveStandIn : IO.Ref (Option (String → System.FilePath → IO Unit)) ← IO.mkRef none

/-- IDEiL obeys the `off` value of the trust hook (workspace trust switched off, and each folder
runs all of its code). This is true in the test build only. The product reads no trust hook at all,
and the records in the settings folder decide. -/
def trustOffAllowed : IO Bool := isTestBuild

/-- The variables the terminal panel's shell must not inherit (none in the product, which reads
none of them). -/
def names : IO (Array String) := return ((← table.get).map (·.names)).getD #[]

/-- True if a test build has a hook set, or trust switched off. That is, the run is a test, not a
run of a user. The trust hook counts only when it is `off` (each suite names a trust file). The hook
of the status bar does not count (each suite sets it). -/
def active : IO Bool := do
  unless ← isTestBuild do return false
  if (← get .trust) == some "off" then return true
  Hook.all.anyM fun h => if h == .trust || h == .statusBar then pure false else
    return (← get h).isSome

/-- The text at the end of the window and terminal titles of a test build when `active` is true:
` — test mode` (or nothing). -/
def titleMark : IO String := return if ← active then " — test mode" else ""

end Ideil.Rt.TestHooks
