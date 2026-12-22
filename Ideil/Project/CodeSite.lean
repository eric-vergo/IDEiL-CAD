/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.AutoBlueprint
import Ideil.Project.CodeSiteStatements
import Ideil.Project.BlueprintCache
import Ideil.Project.SiteGenerator
import Ideil.Project.SiteMarks
import Ideil.Project.Build
import Ideil.Project.Docs
import Ideil.Project.JsonCap
import Ideil.Project.ComparatorLayout
import Ideil.UI.State.Record

/-!
# The generated blueprint site of a project without one

A blueprint site for any built Lake project, generated from its compiled code. The auto-blueprint
reads the declarations from the build (`Ideil.Project.AutoBlueprint`). IDEiL gives them to
`vbp code-site` of the verso-blueprint fork, which writes an ordinary blueprint site. The site has
a chapter for each module, a node for each declaration, the dependency graph, the summary and the
Project Stats page. Nothing is written into the project. The data and the site are in the cache
folder of the auto-blueprint for the project, `<AutoBlueprint.dir>/<projectDir>/`.

* **The data** (`dataJson`): the entries of the auto-blueprint for each module, in the input
  format `verso-blueprint-code-1` of the fork (`code-site.json`). It has these parts:
  * the same fields, with the axioms as names;
  * the constant occurrences of each declaration (from the `.ilean` file);
  * one time for the project, the hover of each constant that they mention (signature and
    docstring). Thus the generated pages show the highlighted source excerpts, with hovers.
  * the informal statement of each declaration, when the project has one
    (`CodeSiteStatements.gather`). The sources are the manifest of a Verso blueprint, the TeX of a
    leanblueprint folder, the attribute docstrings of LeanArchitect, and docstrings with math.
  * the TeX macros that its formulas use (`texPrelude`). Thus the node views show the statement
    next to the Lean side.
* **The generator** (`generator?`, `Ideil.Project.SiteGenerator.locate`) is the first of these:
  * `IDEIL_BLUEPRINT_GENERATOR=<vbp>` of the test build;
  * the generator included in the app (on the checked shared runtime of the toolchain);
  * the `.lake/packages/VersoBlueprint/.lake/build/bin/vbp` of the project.

  It must know `code-site`. IDEiL reports an older generator as such. The generator lays out and
  draws the dependency graph itself when it writes the site. The build message ends with the
  result of its kernel replay (`SiteGenerator.replayNote`). The Project Stats page of the site can
  say that sources changed after the build. Then IDEiL words an acceptance as the site does
  (`SiteGenerator.qualifyReplay`).
* **The project** (`AutoBlueprint.projectRoot`) is the root of the Lake workspace of the folder. A
  path package with its own lakefile in a workspace belongs to that workspace. Generation,
  `folder?`, `existing?` and `check` all answer for this root and for the cache folder named after
  it.
* **Generation** (`generate`) has these steps:
  1. Trust first. The extraction runs the code of the project, so `AutoBlueprint.run` refuses in
     restricted mode.
  2. The check of the Comparator layout by the generator (`layoutProblems?`). A project that does
     not follow the layout stops here. The message line names the rule, with the migration command
     of the fork for the single-challenge layout.
  3. IDEiL builds each Comparator challenge from its current source (`buildChallenges`).
  4. The data.
  5. The generator runs under the root of the project, at utility class, into an empty folder.
     This folder then replaces the earlier site (`nextSite`, `replaceSite`).
  6. The record (`site.json`): the state of the build that the data was read from, and the
     fingerprint of the sources and settings (`inputsOf`).

  The generator gets the Lean installation of the project as `LEAN_SYSROOT` (`sysrootOf?`). If
  Lean is not installed, there is no value, and then no checker is found. On each generation, the
  generator does these steps:
  * it loads the compiled modules of the project in a worker process;
  * it exports the declarations of the site that rest on the standard three axioms of Lean alone,
    with each constant that they depend on;
  * it has the two checkers of that installation, `con-leche` and `con-ron`, each check the
    export from its own built-in prelude.

  This is the kernel replay behind the "proved" and the check marks of the site. Both checkers must
  accept (`replayEnv`, `docs/design/site-kernel-replay.md`). The details are these:
  * the record of accepted exports stays in the cache folder;
  * the worker is the generator itself;
  * the time limit is inside the time limit of the generator;
  * the environment that IDEiL started with names no checker.

  For a project with Comparator challenges, the worker also compares each solution as a Verso
  blueprint site does. The replay also covers the judged theorems. When the build failed for each
  challenge, built, IDEiL tells the generator the reason (`--challenge-not-built`, `Comparison`,
  `comparisonOf`). The generator then does not do the comparisons, and the page gives the reason.
* **Freshness** (`check`) compares these inputs against the record:
  * the state of the build (`keysOf`: the compiled files and build records of the modules and of all
    that they import; no module is loaded);
  * the sources of the project and of its packages by path, the settings and the stats inputs
    (`inputsOf`);
  * the files that the informal statements were read from. These are the manifest, HTML cache
    and front page of a Verso blueprint, or the TeX of a leanblueprint folder.
  * the identity of the generator (`generatorId`).

  The result is fresh, or stale with the reason. A generation for a source that is edited and not
  built calls nothing proved that rests on it (`AutoBlueprint.Entry.unproved`), and the page and
  the message name the modules to build (`leftOut`).
-/

namespace Ideil.Project.CodeSite

open Lean System Ideil.Rt.IO
open Ideil.Project.AutoBlueprint (Entry Summary)

/-- The fork's input format tag. -/
def formatTag : String := "verso-blueprint-code-1"

/-- The format tag of the record (a record of another format counts as no record: the site is
generated again). -/
def recordTag : String := "ideil-code-site-4"

/-- The hovers of `entries`, each constant one time (that of the first module). -/
def hoversOf (entries : Array Entry) : Array AutoBlueprintCore.Hover := Id.run do
  let mut seen : NameSet := {}
  let mut out := #[]
  for e in entries do
    for h in e.data.hovers do
      unless seen.contains h.name do
        seen := seen.insert h.name
        out := out.push h
  return out

/-- The name `n` as the generated pages show it to a reader (`Node.display` in the data). After each
`<` of its components there is a word joiner (U+2060, which shows nothing). Thus no shown name
holds a sequence like a tag. The `name` of the data, which the ids and `lean:` jumps of the site
use, stays the name of the declaration itself. -/
def shownName : Name → Name
  | .anonymous => .anonymous
  | .str p s => .str (shownName p) (s.replace "<" "<\u2060")
  | .num p k => .num (shownName p) k

/-- The modules of `s.outOfDate` with the reason, for the list of the page that names the modules
left out: what is left out of them is each proof. -/
def leftOut (s : Summary) : Array (Name × String) :=
  let command := if s.toBuild.isEmpty || s.toBuild.size > 3 then "lake build" else
    "lake build " ++ " ".intercalate (s.toBuild.map toString).toList
  s.outOfDate.map fun m => (m, match s.unjudged? with
    | some why => s!"its proofs, because Lake did not say if its build is up to date ({why})"
    | none => s!"its proofs, because its build is older than a source; run {command} and generate \
        the site again")

/-- The data of `entries` in the fork's input format, with the informal statements and the TeX
prelude of `g`. Each declaration's `display` is `shownName` of the name it is written with. -/
def dataJson (toolchain : String) (s : Summary) (entries : Array Entry)
    (g : CodeSiteStatements.Gathered := {}) : Json :=
  let node (n : AutoBlueprintCore.Node) : Json :=
    match toJson n with
    | .obj kvs =>
      let kvs := kvs.insert "axioms" (toJson (n.axioms.map (·.name)))
      let kvs := kvs.insert "display" (toJson (shownName n.display))
      .obj <| match g.statements.get? n.name.toString with
        | some st => kvs.insert "statement" st.toJson
        | none => kvs
    | j => j
  Json.mkObj [
    ("hovers", toJson (hoversOf entries)), ("texPrelude", g.prelude),
    ("format", formatTag), ("toolchain", toolchain),
    ("modules", .arr (entries.map fun e => Json.mkObj [
      ("module", toJson e.module), ("source", e.source),
      ("declarations", .arr (e.data.nodes.map node))])),
    ("unbuilt", toJson s.unbuilt),
    ("skipped", toJson ((s.skipped ++ leftOut s).map fun (m, why) =>
      Json.mkObj [("module", toJson m), ("reason", why)]))]

/-- The folder in the cache directory `cache` that belongs to the project of `root`
(`AutoBlueprint.projectRoot`: a path package inside a workspace belongs to the workspace). This
is the folder that `AutoBlueprint.run` and `generate` write into. -/
def folderIn (cache root : FilePath) : IO FilePath := do
  let canon ← ConfigDir.canonical (← AutoBlueprint.projectRoot root).toString
  return AutoBlueprint.projectDir cache canon

/-- The folder of the project in the auto-blueprint cache (`folderIn`), or `none` when there is no
cache directory. -/
def folder? (root : FilePath) : IO (Option FilePath) := do
  match ← AutoBlueprint.dir with
  | some d => return some (← folderIn d root)
  | none => return none

/-- The generated site's pages in a project folder. -/
def siteDir (folder : FilePath) : FilePath := folder / "site" / "html-multi"

/-- The folder into which a generation writes its site, before it replaces the site of `folder`
(`replaceSite`). The generator adds to the contents of an output folder and removes nothing. Thus
each generation starts from an empty folder. -/
def nextSite (folder : FilePath) : FilePath := folder / "site.next"

/-- Puts the generation in `nextSite folder` in the place of the site of `folder`. The earlier site
is moved to the side, the new site is renamed into its place, and the earlier site is removed.
Nothing of an earlier generation stays in the site. Examples are the page of a module that is gone,
a drawing of a graph that changed, and a file that an earlier generator wrote. -/
def replaceSite (folder : FilePath) : IO Unit := do
  let site := folder / "site"
  let old := folder / "site.old"
  if ← isDir old then removeAll old
  if ← isDir site then rename site old
  rename (nextSite folder) site
  if ← isDir old then try removeAll old catch _ => pure ()

/-- What a generation recorded. -/
structure Record where
  /-- `recordTag`. -/
  format : String := recordTag
  /-- The state of the build that the data was read from (`AutoBlueprint.Built.states`), by module
  (`""`: not known). -/
  keys : Array (String × String)
  /-- The fingerprint of the sources and the settings (`inputsOf`). -/
  inputs : String
  /-- The files the informal statements were read from (`CodeSiteStatements.Gathered.read`), each
  with its `stampOf`. -/
  statements : Array (String × String) := #[]
  /-- The generator that wrote the site (`generatorId`). -/
  generator : String := ""
  deriving ToJson, FromJson, Inhabited, BEq

/-- The fingerprint of the files that decide what the site says, except for the compiled ones: path,
size and modification time of each. They are these:

* the files that the Project Stats page reads (`BlueprintCache.statsInputs`), which have the Lean
  sources of the project;
* the same files of each package by path. Its sources are the user's own, thus an edit there can
  put the build out of date as one in the project can;
* the settings of the project and its packages (`Ideil.Project.stampOf`), which Lake's judgement
  rests on.

`root` is the project's root (`AutoBlueprint.projectRoot`). -/
def inputsOf (root : FilePath) : IO String := do
  let mut pairs : Array (String × UInt64) := #[]
  let manifest := (← ConfigDir.readText? (root / "lake-manifest.json")).getD ""
  for p in #[{ name := "", dir := root }] ++ AutoBlueprint.pathPackages root manifest do
    for rel in ← BlueprintCache.statsInputs p.dir do
      let some st ← (try some <$> stat (p.dir / rel) catch _ => pure none) | continue
      let name := if p.name.isEmpty then rel else s!"{p.name}: {rel}"
      pairs := pairs.push (name, hash s!"{st.size}:{st.mtimeSec}.{st.mtimeNsec}")
  for f in ← Ideil.Project.stampOf root do
    pairs := pairs.push (s!"settings: {f.path}", f.text)
  return BlueprintCache.hex (BlueprintCache.combine pairs)

/-- The size and modification time of the file at `p` (`absent` when there is none). -/
def stampOf (p : FilePath) : IO String := do
  match ← (try some <$> stat p catch _ => pure none) with
  | some st => return s!"{st.size}:{st.mtimeSec}.{st.mtimeNsec}"
  | none => return "absent"

/-- The project's toolchain as the auto-blueprint keys its modules. -/
def toolchainOf (root : FilePath) : IO (String × Option FilePath) := do
  AutoBlueprint.toolchainOf (← try find? root catch _ => pure none)

/-- The current state of the build of the project at `root` (`AutoBlueprint.Built.states`). No
module is loaded, and no process starts. `root` is the root of the project
(`AutoBlueprint.projectRoot`). -/
def keysOf (root : FilePath) : IO (Array (String × String)) := do
  let p ← AutoBlueprint.plan root
  return (← AutoBlueprint.builtOf (← toolchainOf root) p).states p

/-- The blueprint generator: `IDEIL_BLUEPRINT_GENERATOR` of the test build, the generator in the
app, else the VersoBlueprint build of the project (`SiteGenerator.locate`). If there is none, the
result is the message. -/
def generator? (root : FilePath) : IO (Except String SiteGenerator.Generator) :=
  SiteGenerator.locate root

/-- The identity of the generator `g`. It is its program and the files given before its own
arguments (the generator library of the app), each with its `stampOf`. Thus an update of the app or
of the VersoBlueprint build of the project makes a different identity. -/
def generatorId (g : SiteGenerator.Generator) : IO String := do
  let parts ← (#[g.cmd.toString] ++ g.pre).mapM fun (p : String) => return s!"{p}@{← stampOf p}"
  return " ".intercalate parts.toList

/-- The identity of the generator that a generation of the project at `root` runs now (`generatorId`
of `generator?`). If there is none, the result is the message. -/
def currentGenerator (root : FilePath) : IO String := do
  match ← generator? root with
  | .ok g => generatorId g
  | .error why => return s!"none: {why}"

/-- What `generate` answers. -/
structure Result where
  /-- True if the site was generated. -/
  ok : Bool
  /-- True if workspace trust refused it. -/
  refused : Bool := false
  /-- One line for the message line. -/
  message : String
  /-- The short form of the message, with its qualification first, when its kernel replay clause has
  one (`SiteGenerator.replayShort?`). Else it is empty. -/
  short : String := ""
  /-- The site's pages when there is a site. -/
  dir? : Option FilePath := none
  /-- How many declarations got an informal statement from each source. -/
  counts : CodeSiteStatements.Counts := {}
  /-- A different generation of the project that runs holds the lock, and this one did not wait
  (`onBusy` of `withGenerationLock`). The value tells who holds it. -/
  busy? : Option String := none
  deriving Inhabited, Repr

/-- The message after a generation, and its short form (`Result.message`, `Result.short`). The
message has these parts:

* the `note` (empty, or with "; " at the end);
* "Blueprint generated from the code: " with `counts` (the declarations, modules and statements);
* the clause `replay` of the kernel replay (that of `qualifyReplay`);
* the `headline` of the comparison.

The short form applies when the replay clause has one (`SiteGenerator.replayShort?`). It is the
note, "Blueprint generated; " and the short form of that clause, which says its qualification
first. -/
def generatedMessage (counts replay headline : String) (note : String := "") : String × String :=
  (s!"{note}Blueprint generated from the code: {counts}{replay}{headline}",
    ((SiteGenerator.replayShort? replay).map (s!"{note}Blueprint generated; " ++ ·)).getD "")

/-- The maximum time that the generator can run (`IDEIL_CODE_SITE_TIMEOUT_MS`). The default is
fifteen minutes. The generator draws each view of the dependency graph and the neighborhoods when
it writes the site. With the kernel replay, this took 497 s on the 2,866 declarations of
PrimeNumberTheoremAnd (`docs/design/blueprint.md`, "Measurements"). -/
def timeoutMs : IO Nat := do
  return ((← IO.getEnv "IDEIL_CODE_SITE_TIMEOUT_MS").bind String.toNat?).getD 900000

/-- The generator's variable for the time limit of its kernel replay, in seconds. -/
def replaySecondsVar : String := "VERSO_BLUEPRINT_KERNEL_REPLAY_SECONDS"

/-- The generator's variable for the file that records the exports a kernel replay accepted. -/
def replayRecordVar : String := Ideil.Project.replayRecordVar

/-- The variable of the generator for the program that loads the compiled modules and writes the
export of the replay in its own process. The value is the program, then each argument that comes
before the arguments of the generator itself, one on each line. -/
def replayWorkerVar : String := "VERSO_BLUEPRINT_KERNEL_REPLAY_WORKER"

/-- The time (seconds) for the kernel replay of the generator, inside a generator limit of
`timeoutMs`. It is two minutes less, so that a replay that does not finish leaves time for the
generator to write the site. The site then says that the replay did not finish. -/
def replaySeconds (timeoutMs : Nat) : Nat := timeoutMs / 1000 - 120

/-- The environment of the kernel replay of the generator. In the replay, the generator does these
steps:

* it exports the judged theorems, and the declarations of the site that rest on the standard
  three axioms of Lean alone. Each constant that they depend on is also in the export.
* it has the `con-leche` and `con-ron` of the toolchain, which it finds in the `bin` of
  `LEAN_SYSROOT`, each check the export;
* it calls nothing proved unless both accept.

The environment has these parts:

* The record of accepted exports is kept in `folder` (`Build.replayRecordName`), next to the
  generated site in the cache folder of IDEiL. Thus a site generation writes nothing into the
  project and nothing into the default cache folder of the generator.
* Its worker, the process that loads the compiled modules and writes the export, is the generator
  `g` itself as IDEiL starts it. For the generator of the app, the two paths of the launcher come
  first.
* Its time limit fits inside that of the generator (`replaySeconds`), unless the environment
  already names one.
* The variables that can name other checkers are those of `Build.replayCheckerEnv` (removed in the
  product). -/
def replayEnv (g : SiteGenerator.Generator) (folder : FilePath) (timeoutMs : Nat) :
    IO (Array (String × Option String)) := do
  let limit := if (← IO.getEnv replaySecondsVar).isSome then #[] else
    #[(replaySecondsVar, some (toString (replaySeconds timeoutMs)))]
  let worker := "\n".intercalate (g.cmd.toString :: g.pre.toList)
  return #[(replayRecordVar, some (folder / Ideil.Project.replayRecordName).toString),
    (replayWorkerVar, some worker)] ++ limit ++ (← Ideil.Project.replayCheckerEnv)

/-- The Lean installation of the project at `root` (its toolchain under elan), when installed. -/
def sysrootOf? (root : FilePath) : IO (Option FilePath) := do
  let ws? : Option Workspace ← (try find? root catch _ => pure none)
  let some ws := ws? | return none
  return (← toolchainBin? ws).bind (·.parent)

/-- The `LEAN_SYSROOT` of the generator for a project whose Lean installation is `sysroot?`. It is
that installation, or no value when Lean is not installed. In that case, IDEiL removes an inherited
value. Thus the replay then finds no checker, instead of those of a different installation. -/
def sysrootEnv (sysroot? : Option FilePath) : Array (String × Option String) :=
  #[("LEAN_SYSROOT", sysroot?.map (·.toString))]

/-- How IDEiL asks the generator for the comparison of the headline:

* made (`compare`);
* not made because the build of the challenge module failed (`notBuilt why`: the page says so,
  with `why`);
* not made (`off`, for a generator that does not know `--challenge-not-built`). -/
inductive Comparison where
  /-- The generator compares the challenge with its solution. -/
  | compare
  /-- The build of the challenge failed (why). Nothing is compared, and the page says so. -/
  | notBuilt (why : String)
  /-- Nothing is compared. -/
  | off
  deriving Inhabited, Repr, BEq

/-- The arguments of the generator after its own first arguments. They run `code-site` for the data
`data` of the project at `root` into `out`, reproducible. The comparison `c` adds
`--challenge-not-built why` (the reason follows as its own argument), `--no-comparator`, or
neither. -/
def generatorArgs (root data out : FilePath) (c : Comparison) : Array String :=
  #["code-site", "--data", data.toString, "--root", root.toString, "--output", out.toString,
    "--reproducible"] ++
  match c with
  | .compare => #[]
  | .notBuilt why => #["--challenge-not-built", why]
  | .off => #["--no-comparator"]

/-- The projects whose generation Build: Cancel stopped (`cancel`), by their roots. -/
initialize cancelled : IO.Ref (Array String) ← IO.mkRef #[]

/-- Stops the generation of the project at `root`. Its generator and the checker processes
of the kernel replay that it started end in 100 ms (`runGenerator`). A generation that still
reads the data of the project stops when its generator is about to start. -/
def cancel (root : FilePath) : IO Unit := do
  let key := (← AutoBlueprint.projectRoot root).toString
  cancelled.modify fun a => if a.contains key then a else a.push key

/-- True if a generation of the project at `root` was canceled after it started. -/
def isCancelled (root : FilePath) : IO Bool := do
  return (← cancelled.get).contains (← AutoBlueprint.projectRoot root).toString

/-- Forget an earlier Cancel of the project at `root` (a new generation starts). -/
def clearCancel (root : FilePath) : IO Unit := do
  let key := (← AutoBlueprint.projectRoot root).toString
  cancelled.modify (·.filter (· != key))

/-- The error text of a generation that Build: Cancel stopped. -/
def cancelledText : String := "cancelled (Build: Cancel)"

/-- Runs the `code-site` of `g` for the data `data` of the project at `root` into `out`
(`generatorArgs` with the comparison `comparison`). The result is the clause of the build message
on the kernel replay (`SiteGenerator.replayNote`, empty when the generator printed none), or the
error text. Each line that the generator prints goes to `onLine` when it comes.

The generator runs in its own process group (`SpawnArgs.ownGroup`), which also holds the checker
processes of the kernel replay. The generator and all the processes that it started end in these
cases: at the time limit, at Build: Cancel (`cancel`) and when IDEiL ends.

A generator that does not know `--challenge-not-built` runs again with `--no-comparator`. The
generator gets the `PATH` of IDEiL. IDEiL tells the generator of the app where the math fonts of
the bundle are (`SiteGenerator.mathFontsDir?`). Thus it typesets the formulas of the statements
when it builds the site. The generator starts without the `DYLD_` variables of the dynamic loader
(`Ideil.Engine.SharedRuntime.loaderEnv`). `permit` is the proof that workspace trust lets the
generator run in the project. -/
partial def runGenerator {e : Ideil.Rt.Permit.For} (permit : Ideil.Rt.Permit e)
    (g : SiteGenerator.Generator) (root data out : FilePath)
    (comparison : Comparison := .compare)
    (onLine : String → IO Unit := fun _ => pure ()) :
    IO (Except String String) := do
  if ← isCancelled root then return .error cancelledText
  let exe := g.cmd
  let sysroot? ← sysrootOf? root
  let fonts? ← SiteGenerator.mathFontsDir? g
  let child ← permit.spawn {
    cmd := exe.toString, cwd := some root, stdin := .null, stdout := .piped, stderr := .piped
    args := g.pre ++ generatorArgs root data out comparison
    -- the app's generator runs under the shared-runtime launcher, which refuses DYLD_ variables
    env := sysrootEnv sysroot? ++
      (fonts?.map fun d => #[(SiteGenerator.mathFontsVar, some d.toString)]).getD #[] ++
      (← replayEnv g (data.parent.getD out) (← timeoutMs)) ++
      (← Ideil.Engine.SharedRuntime.loaderEnv)
    qos := .utility, ownGroup := true }
  let (some stdout, some stderr) := (child.stdout?, child.stderr?)
    | child.kill; return .error "the generator: missing pipe"
  let output ← IO.mkRef ({} : SiteGenerator.Output)
  let o ← IO.asTask (prio := .dedicated) (SiteGenerator.drain stdout output onLine)
  let e ← IO.asTask (prio := .dedicated) (SiteGenerator.drain stderr output onLine)
  let waited ← IO.asTask child.wait
  let deadline := (← IO.monoMsNow) + (← timeoutMs)
  let mut ended : Option (Option UInt32) := none
  while ended.isNone do
    if ← IO.hasFinished waited then
      ended := some (some (← IO.ofExcept waited.get))
    else if ← isCancelled root then
      killTree child.pid.toNat
      discard <| IO.wait waited
      return .error cancelledText
    else if (← IO.monoMsNow) ≥ deadline then
      ended := some none
    else IO.sleep 100
  match ended.getD none with
  | some 0 =>
    discard <| IO.wait o; discard <| IO.wait e
    let out ← output.get
    return .ok (SiteGenerator.replayNote out)
  | some c =>
    discard <| IO.wait o; discard <| IO.wait e
    let lines := (← output.get).tail
    if lines.any (·.startsWith "unknown command 'code-site'") then
      return .error s!"{exe} has no code-site command (verso-blueprint is too old)"
    if comparison matches .notBuilt _ &&
        lines.any (·.startsWith "unknown code-site option '--challenge-not-built'") then
      return ← runGenerator permit g root data out .off onLine
    let last := (lines.filter (!·.trimAscii.isEmpty)).back?.getD ""
    return .error s!"the generator exited with code {c}{if last.isEmpty then "" else ": " ++ last}"
  | none =>
    killTree child.pid.toNat
    return .error s!"the generator did not finish within {(← timeoutMs) / 1000} s"

/-! ### The Comparator challenges

The Project Stats page has a headline for each Comparator challenge (`ComparatorLayout`: one
folder `Comparator/<Name>/` for each). The headline compares the compiled challenge with its
solution. It shows the statement of each theorem as the source of the challenge states it now.
A Lake build of the default targets does not build a challenge library that is not one of them.
Thus, before the generator runs, IDEiL builds each challenge from its current source
(`buildChallenges`).

If the build failed for each challenge, the generator does no comparison. Each headline then
says that it was not compared, and gives the reason (`Comparison.notBuilt`). If some were built,
the generator compares each challenge. It holds each compiled challenge and solution to its source
by the build record of Lake. Thus a challenge that failed to build is reported on its own band as
not compared (out of date, or not built). The others are compared. A verdict never shows
next to a statement that it was not calculated for. One challenge never lends its verdict to a
different challenge. -/

/-- What building one of the project's Comparator challenges gave. -/
inductive Challenge where
  /-- The challenge module was built from its current source. -/
  | built (module : Name)
  /-- Its build failed (why). Its headline is not compared. -/
  | notBuilt (module : Name) (why : String)
  deriving Inhabited, Repr, BEq

/-- The challenge's module. -/
def Challenge.module : Challenge → Name
  | .built m | .notBuilt m _ => m

/-- The Comparator challenges of the project at `root` (`ComparatorLayout.challenges`). -/
def challengesOf (root : FilePath) : IO (Array ComparatorLayout.Challenge) :=
  ComparatorLayout.challenges root

/-- The source files of the Comparator challenges of the project at `root`
(`ComparatorLayout.challenges`). No build of the default targets rebuilds them, so the editor
asks for a check of the generated site when one of them is saved. -/
def challengeSources (root : FilePath) : IO (Array FilePath) :=
  return (← challengesOf root).map (·.challengeFile root)

/-- Builds the Comparator challenge module `m` of the project at `root` with the Lake of the
project, `lake build <m>`, in `timeoutMs`. This occurs only in a trusted folder, because Lake
elaborates the lakefile of the folder. In a restricted folder, the answer is `notBuilt` without a
build. -/
def buildChallenge (root : FilePath) (m : Name) : IO Challenge := do
  let some permit ← (try some <$> Ideil.Rt.Permit.ask .lake root catch _ => pure none)
    | return .notBuilt m (Ideil.UI.Trust.refusal .lake)
  let some ws ← (try find? root catch _ => pure none)
    | return .notBuilt m "no Lake workspace"
  let r ← Ideil.Project.start permit ws #[m.toString (escape := false)]
  let deadline := (← IO.monoMsNow) + (← timeoutMs)
  repeat
    if (← r.exitCode.get).isSome then break
    if (← IO.monoMsNow) ≥ deadline then
      r.cancel
      return .notBuilt m s!"lake build did not finish within {(← timeoutMs) / 1000} s"
    IO.sleep 100
  match ← r.exitCode.get with
  | some 0 => return .built m
  | some c =>
    let why := (Ideil.Project.lastErrorLine? (← r.lines.get)).getD s!"exit {c}"
    return .notBuilt m s!"lake build failed: {why}"
  | none => return .notBuilt m "lake build did not finish"

/-- Build every Comparator challenge of the project at `root` (`challengesOf`), one `lake build`
each (`buildChallenge`), in name order. -/
def buildChallenges (root : FilePath) : IO (Array Challenge) := do
  (← challengesOf root).mapM fun c => buildChallenge root c.challengeModule

/-- How IDEiL asks the generator to compare after the builds `built` of the challenges, and the
clause of the build message on the headlines:

* if at least one challenge was built, each challenge is compared. The generator holds a challenge
  that was not built to its source, and reports it as not compared on its own band.
* if the build failed for each challenge, none is compared, and each headline gives the reason. -/
def comparisonOf (built : Array Challenge) : Comparison × String :=
  let failed := built.filterMap fun
    | .notBuilt m why => some s!"{m.toString (escape := false)}: {why}"
    | .built _ => none
  if failed.isEmpty then (.compare, "")
  else
    let what := "; ".intercalate failed.toList
    if built.all (· matches .notBuilt ..) then
      (.notBuilt what, s!"; the headline was not compared ({what})")
    else (.compare, s!"; not built, so not compared on its band: {what}")

/-- `comparisonOf` for the challenges of the project at `root` with the data `s`. The generator
holds a solution to the sources of the project's own modules. It does not look at those of another
package. Thus nothing is compared when a solution rests on a module of another package that is out
of date. Each headline then says why. -/
def comparisonFor (root : FilePath) (s : Summary) (built : Array Challenge) :
    IO (Comparison × String) := do
  let (comparison, headline) := comparisonOf built
  let some c := (← challengesOf root).find? (s.outOfDateBelow.contains ·.solutionModule)
    | return (comparison, headline)
  if comparison matches .notBuilt _ then return (comparison, headline)
  let m := c.solutionModule
  let why := s!"{m} rests on a package that changed since its build; run lake build {m}"
  return (.notBuilt why, s!"; the headline was not compared ({why})")

/-- The layout check of the Comparator files of the project at `root` by the generator `g`
(`vbp comparator-check`). The check reads the files only, and runs nothing of the project. It
occurs when the project has such files (`ComparatorLayout.present`). The result is `none` when the
files follow the layout (or the generator has no such check). Else it is the lines that the check
printed, and IDEiL also gives each line to `onLine`. -/
def layoutProblems? {e : Ideil.Rt.Permit.For} (permit : Ideil.Rt.Permit e)
    (g : SiteGenerator.Generator) (root : FilePath)
    (onLine : String → IO Unit := fun _ => pure ()) : IO (Option (Array String)) := do
  unless ← ComparatorLayout.present root do return none
  let out? ← permit.run {
    cmd := g.cmd.toString, cwd := some root, stdin := .null
    args := g.pre ++ #["comparator-check"]
    env := ← Ideil.Engine.SharedRuntime.loaderEnv } (some 60000)
  let some out := out? | return some #["vbp comparator-check did not finish within 60 s"]
  if out.exitCode == 0 then return none
  let lines := ((out.stderr ++ out.stdout).splitOn "\n").toArray.filter (!·.trimAscii.isEmpty)
  -- a generator older than the layout knows no such command, and checks nothing
  if lines.any (·.startsWith "unknown command 'comparator-check'") then return none
  for l in lines do onLine l
  return some lines

/-- The most lines of the generator's migration that IDEiL keeps (`migrate`). -/
def migrateLineLimit : Nat := 200

/-- The migration of the single-challenge Comparator layout of the project at `root` by the
generator `g` (`vbp comparator-migrate --name Main`, `ComparatorLayout.migrateCommand`). With
`apply` false, it runs its `--dry-run`, which prints the changes and makes none. With `apply`, it
makes the changes. The answer tells if it ended with exit code 0. It also has its lines that are not
empty (standard output, then standard error), at most `migrateLineLimit` of them. -/
def migrateWith {e : Ideil.Rt.Permit.For} (permit : Ideil.Rt.Permit e)
    (g : SiteGenerator.Generator) (root : FilePath) (apply : Bool) :
    IO (Bool × Array String) := do
  let out? ← permit.run {
    cmd := g.cmd.toString, cwd := some root, stdin := .null
    args := g.pre ++ #["comparator-migrate", "--name", "Main"] ++
      (if apply then #[] else #["--dry-run"])
    env := ← Ideil.Engine.SharedRuntime.loaderEnv } (some 120000)
  let some out := out? | return (false, #["vbp comparator-migrate did not finish within 120 s"])
  let lines := ((out.stdout ++ "\n" ++ out.stderr).splitOn "\n").toArray.filter
    (!·.trimAscii.isEmpty)
  return (out.exitCode == 0, lines.extract 0 migrateLineLimit)

/-- Blueprint: Migrate Comparator Layout… for the project that `root` belongs to
(`AutoBlueprint.projectRoot`). Trust is first, because the generator belongs to the project or
to the app, and its moves change the files of the project. Then, when the project is in the
single-challenge layout (`ComparatorLayout.legacy?`), the migration of the generator runs
(`migrateWith`, its dry run unless `apply`). Without that layout, or without a generator, nothing
runs and the one line gives the reason. -/
def migrate (root : FilePath) (apply : Bool) : IO (Bool × Array String) := do
  let folder := root
  let root ← AutoBlueprint.projectRoot folder
  let some permit ← (try some <$> Ideil.Rt.Permit.ask .blueprint folder catch _ => pure none)
    | return (false, #[Ideil.UI.Trust.refusal .blueprint])
  if (← ComparatorLayout.legacy? root).isNone then
    return (false, #["Blueprint: the project has no single-challenge Comparator layout to migrate \
      (its challenges are in folders Comparator/<Name>/, or it has none)"])
  match ← generator? root with
  | .error why => return (false, #[why])
  | .ok g => migrateWith permit g root apply

/-- The Project Stats page of a generated site written to `out`. -/
def statsPage (out : FilePath) : FilePath := out / "html-multi" / "Project-Stats" / "index.html"

/-- The record of the last generation in `folder`, if any. -/
def loadRecord (folder : FilePath) : IO (Option Record) := do
  let some text ← ConfigDir.readText? (folder / "site.json") | return none
  match (JsonCap.parse text >>= fromJson? : Except String Record) with
  | .ok r => return if r.format == recordTag then some r else none
  | .error _ => return none

/-! ### One generation at a time for each project

A generation holds an exclusive lock on the file `lockName` in the cache folder of its project.
This is a file lock (`flock`), and the system gives it back when the process that holds it ends.
This is true for each type of end: a quit, a kill, a crash, a power cut. The generation also
writes its name next to the lock (`ownerName`: process id, start time and program). Thus a
generation that must wait can say for whom it waits. On a file system without file locks, the
name decides. The lock counts as held when the process that it names runs. -/

/-- The file whose lock a generation holds, in its project's cache folder. -/
def lockName : String := "generation.lock"

/-- The file next to the lock that names the generation that holds it (`Owner`). -/
def ownerName : String := "generation.owner"

/-- The process that holds a generation lock. It has its id, its start time as the system reports
it, and the file name of its program. With the start time, a process id that the system later gave
to a different process does not count. -/
structure Owner where
  /-- The process id. -/
  pid : Nat
  /-- Its start time (`startOf?`). -/
  started : String
  /-- Its program's file name. -/
  program : String := ""
  deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- The start time of the process `pid` as `ps` reports it (`lstart`). The result is `none` when
there is no such process. -/
def startOf? (pid : Nat) : IO (Option String) := do
  let ps : SpawnArgs := { cmd := "/bin/ps", args := #["-o", "lstart=", "-p", toString pid] }
  let o? ← try runUngated ps (some 5000)
    catch _ => pure none
  let some o := o? | return none
  let t := o.stdout.trimAscii.toString
  return if o.exitCode == 0 && !t.isEmpty then some t else none

/-- This process, as the owner of a lock. -/
def selfOwner : IO Owner := do
  let pid := (← IO.Process.getPID).toNat
  let program := ((← IO.appPath).fileName).getD ""
  return { pid, started := (← startOf? pid).getD "", program }

/-- True if the process that `o` names runs: a process with its id that started when it did. -/
def Owner.alive (o : Owner) : IO Bool := do
  match ← startOf? o.pid with
  | some t => return t == o.started
  | none => return false

/-- The owner as the message line names it: `process <pid> (<program>)`. -/
def Owner.describe (o : Owner) : String :=
  s!"process {o.pid}{if o.program.isEmpty then "" else s!" ({o.program})"}"

/-- The generation named as the holder of the lock of the cache folder `folder`, if there is one. -/
def ownerOf? (folder : FilePath) : IO (Option Owner) := do
  let some text ← ConfigDir.readText? (folder / ownerName) | return none
  return (JsonCap.parse text >>= fromJson?).toOption

/-- The maximum time (ms) that a generation waits for the lock. It is the build of the challenge and
the generator, each in `timeoutMs`, and the extraction in `AutoBlueprint.timeoutMs`, with one more
minute. -/
def lockLimitMs : IO Nat := return 2 * (← timeoutMs) + (← AutoBlueprint.timeoutMs) + 60000

/-- Runs `act` and holds the generation lock of the cache folder `folder` (see the docstring of the
section). Thus two generations of one project never write its site at the same time. Examples are
two jobs of this process, a different window, and `ideil-engine --code-site`.

When a different generation that runs holds the lock, IDEiL tells `onBusy` one time, with the owner
when it is named. An answer of `false` stops the wait immediately (the `busy?` of the answer names
the owner). Else this generation waits, at most `limitMs?` (default `lockLimitMs`), and then stops
with a message. A lock whose holder ended is free immediately. -/
def withGenerationLock (folder : FilePath) (act : IO Result) (limitMs? : Option Nat := none)
    (onBusy : Option Owner → IO Bool := fun _ => pure true) : IO Result := do
  let limit ← match limitMs? with | some l => pure l | none => lockLimitMs
  try mkdirAll folder catch _ => pure ()
  -- a lock folder of this older name names no holder: it is left from an earlier generation
  let old := folder / "generating.lock"
  if ← isDir old then try removeAll old catch _ => pure ()
  let h ← try IO.FS.Handle.mk (folder / lockName) .append
    catch e => return { ok := false, message :=
      s!"Blueprint: the generation lock could not be opened ({folder / lockName}): {e}" }
  let me ← selfOwner
  let t0 ← IO.monoMsNow
  let mut told := false
  repeat
    let free ← try h.tryLock catch _ => do
      -- no file locks on this file system: the named holder decides
      match ← ownerOf? folder with
      | some o => pure (o == me || !(← o.alive))
      | none => pure true
    if free then break
    unless told do
      told := true
      let o? ← ownerOf? folder
      unless ← onBusy o? do
        return { ok := false, busy? := some ((o?.map (·.describe)).getD "another process"),
                 message := "Blueprint: another generation of this project's site is running" }
    if (← IO.monoMsNow) - t0 > limit then
      return { ok := false, message :=
        "Blueprint: another generation of this project's site is still running" }
    IO.sleep 250
  discard <| ConfigDir.writeText (folder / ownerName) (toJson me).compress
  -- the name goes before the lock: the next holder writes its own once it has the lock
  try act finally do
    try remove (folder / ownerName) catch _ => pure ()
    try h.unlock catch _ => pure ()

/-- The site of the project that `root` belongs to (`AutoBlueprint.projectRoot`), generated (see the
module docstring). Trust is first. Then IDEiL holds the generation lock of the project
(`withGenerationLock`, whose `onBusy` is `onBusy`). It builds the Comparator challenge
(`buildChallenge`), makes the data, and runs the generator. `gen?` replaces the generator
(`generator?`), and `cache?` replaces the cache directory of the auto-blueprint (the tests). -/
def generate (root : FilePath) (force : Bool := false)
    (gen? : Option SiteGenerator.Generator := none) (cache? : Option FilePath := none)
    (onBusy : Option Owner → IO Bool := fun _ => pure true)
    (onLine : String → IO Unit := fun _ => pure ()) : IO Result := do
  let folder := root
  let root ← AutoBlueprint.projectRoot folder
  -- the challenge's build runs the folder's lakefile: nothing before the trust check
  let some permit ← (try some <$> Ideil.Rt.Permit.ask .blueprint folder catch _ => pure none)
    | return { ok := false, refused := true, message := Ideil.UI.Trust.refusal .blueprint }
  let cache ← match cache? with | some d => pure (some d) | none => AutoBlueprint.dir
  match cache with
  | some d =>
    withGenerationLock (← folderIn d root) (generateHeld permit root force gen? cache?)
      (onBusy := onBusy)
  | none => generateHeld permit root force gen? cache?
where
  /-- `generate` after the lock is held. -/
  generateHeld (permit : Ideil.Rt.Permit .blueprint) (root : FilePath) (force : Bool)
      (gen? : Option SiteGenerator.Generator) (cache? : Option FilePath) : IO Result := do
    let exe? ← match gen? with
      | some e => pure (.ok e)
      | none => generator? root
    -- the generator refuses Comparator files off its layout: say so before anything is built
    if let .ok exe := exe? then
      if let some lines ← layoutProblems? permit exe root onLine then
        return { ok := false,
                 message := Ideil.UI.ComparatorText.layoutMessage lines
                   (← ComparatorLayout.legacy? root) }
    let challenges ← buildChallenges root
    -- before Lake is asked what is up to date: a later edit makes the site stale
    let inputs ← inputsOf root
    let (s, entries) ← AutoBlueprint.run root { force } (cache?.map some)
    if s.refused then return { ok := false, refused := true, message := s.message }
    if entries.isEmpty then return { ok := false, message := s.message }
    let root := s.root
    let some folder := s.dir | return { ok := false, message :=
      "Blueprint: no cache folder for the generated site (IDEIL_AUTOBP is off)" }
    let data := folder / "code-site.json"
    let g ← CodeSiteStatements.gather root entries
    -- the generator must never run on an earlier generation's data
    unless ← ConfigDir.writeText data (dataJson (← toolchainOf root).1 s entries g).compress do
      return { ok := false, counts := g.counts,
               message := s!"Blueprint: the generator's data could not be written to {data}" }
    let exe ← match exe? with
      | .ok e => pure e
      | .error why => return { ok := false, counts := g.counts, message := why }
    -- a headline without a comparison says why: the generator writes it
    let (comparison, headline) ← comparisonFor root s challenges
    let next := nextSite folder
    if ← isDir next then removeAll next
    match ← runGenerator permit exe root data next (comparison := comparison)
        (onLine := onLine) with
    | .error e =>
      try removeAll next catch _ => pure ()
      return { ok := false, counts := g.counts,
               message := s!"Blueprint: generating the site failed: {e}" }
    | .ok replay =>
      try replaceSite folder catch e =>
        return { ok := false, counts := g.counts,
                 message := s!"Blueprint: the new site could not replace the earlier one: {e}" }
      -- an acceptance of a build whose sources changed since is said as the site says it
      let replay := SiteGenerator.qualifyReplay replay (← SiteMarks.sourcesChanged (siteDir folder))
      let statements ← g.read.mapM fun p => return (p.toString, ← stampOf p)
      let rec_ : Record := { keys := s.states, inputs,
                             statements, generator := ← generatorId exe }
      discard <| ConfigDir.writeText (folder / "site.json") (toJson rec_).compress
      let unbuilt := if s.unbuilt.isEmpty then "" else s!", {s.unbuilt.size} modules not built"
      let unproved := if s.unproved.isEmpty then "" else "; " ++ s.unproved
      let note := (s.note?.map (· ++ "; ")).getD ""
      let (message, short) := generatedMessage s!"{s.declarations} declarations in \
        {entries.size} modules{unbuilt}; {g.counts.line}{unproved}" replay headline note
      return { ok := true, dir? := some (siteDir folder), counts := g.counts, message, short }

/-- The freshness of the generated site of the project that `root` belongs to
(`AutoBlueprint.projectRoot`). The result is `none` when the site is up to date. Else it is the
reason, as data (`Ideil.UI.SiteStale`). The reasons are these:

* no site yet, or no record of this format;
* a module built or gone;
* a module without a key: it is not known if it, or something that it imports, changed;
* a module built again, or a module that it imports;
* the files of the stats page;
* the files that the informal statements were read from;
* the generator.

`folder?` replaces the cache folder (`folder?`, the tests). `gen?` replaces the generator found
now (`generator?`, the tests). -/
def check (root : FilePath) (folder? : Option FilePath := none)
    (gen? : Option SiteGenerator.Generator := none) : IO (Option Ideil.UI.SiteStale) := do
  let some folder ← (match folder? with | some f => pure (some f) | none => CodeSite.folder? root)
    | return some .noFolder
  let root ← AutoBlueprint.projectRoot root
  unless ← fileExists (siteDir folder / "index.html") do return some .notGenerated
  let some r ← loadRecord folder | return some .noRecord
  let now ← keysOf root
  if now.map (·.1) != r.keys.map (·.1) then return some .modulesChanged
  let upToThree (ms : Array (String × String)) : String :=
    s!"{", ".intercalate ((ms.extract 0 3).map (·.1)).toList}\
      {if ms.size > 3 then s!" +{ms.size - 3}" else ""}"
  let unknown := now.filter (·.2.isEmpty)
  unless unknown.isEmpty do return some (.unknownImports (upToThree unknown))
  let changed := (now.zip r.keys).filter (fun (a, b) => a.2 != b.2) |>.map (·.1)
  unless changed.isEmpty do return some (.rebuilt (upToThree changed))
  if (← inputsOf root) != r.inputs then return some .inputsChanged
  for (p, s) in r.statements do
    if (← stampOf p) != s then
      return some (.statementsChanged ((p : FilePath).fileName.getD p))
  let now ← match gen? with
    | some g => generatorId g
    | none => currentGenerator root
  if now != r.generator then return some .generatorChanged
  return none

/-- True if the project at `root` has a Verso blueprint (`Ideil.Project.versoMarker?`). That is, it
has a generator file at the root, or `VersoBlueprint` in its Lake manifest. A `blueprint/` folder
alone is not one, because a LaTeX blueprint also has one. -/
def versoBlueprint (root : FilePath) : IO Bool :=
  return (← versoMarker? root).isSome

/-- The generated site of the project `root` belongs to (`folder?`), when one was generated. -/
def existing? (root : FilePath) (folder? : Option FilePath := none) : IO (Option FilePath) := do
  let some folder ← (match folder? with | some f => pure (some f) | none => CodeSite.folder? root)
    | return none
  let d := siteDir folder
  return if ← fileExists (d / "index.html") then some d else none

end Ideil.Project.CodeSite
