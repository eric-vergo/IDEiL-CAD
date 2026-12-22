/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
module
import all Lake.CLI.Main
import Lake.DSL
import Lake.Build.Module
import Lake.Build.Run
import Lake.Build.Target.Fetch
import Lake.CLI.Build
import Lake.CLI.Actions
import Lake.CLI.Samply
import Lake.CLI.Serve
import Lake.CLI.Help
import Lake.Load.Package
import Lake.Load.Workspace
import Lake.Util.MainM
import Lake.Util.Cli
import Lake.Util.IO

/-!
# Private Lake driver

The pinned CLI loads its workspace inside each command. Use its parser and jobs,
installing a wrapper around the workspace's existing module setup job. Keep all
access to the version-specific command machinery here. No new workspace is loaded
on unrelated routes, in particular before the sandbox of `lake check`.

The wrapper decides whether a measurement may use its imports. A module or file can measure when
its imports lead to a module of `CadView`: without that import the command does not exist. Lake
checks the imports that the workspace declares. Any other compiled file of the project, an
untracked import, leaves no mark in a trace, although a tactic above it may have chosen a literal
from it. A build therefore repeats every module between an untracked import and a requested
module that can measure, and `--no-build` refuses. The text of a command plays no part.

A repeated build reads the untracked file itself as it is. A file that a build of Lake left there
(its `.trace` lies beside it) was made from a source that no job of this command checks, so it can
be out of date. A requested module that can measure refuses it, in a build too.

Lake knows nothing of the bundled modules either, which change when the installation does. The trace
of every module whose imports lead to one takes the identity of the installed library, so that a
build repeats the module after a change and `--no-build` refuses it. Other traces stay as they are.

Lake's trace of the imports of a module of the module system can leave out compiled code that runs
while the module is compiled. It does so only behind an `import all`, where it keeps the trace of
the public file alone for each plain import below, and such code runs only through a
`meta import all`. The step that compiles after elaboration (`compiler.postponeCompile`) has its own
trace, which lacks compiled code behind any `import all`. So a module below a requested measurement
takes the complete trace of its direct imports when, in it or anywhere below it, there is a
`meta import all`, or an `import all` while the module's own options postpone compilation. An
unbuilt module counts as having both.
-/

/-
Command adapters for a workspace with a selective module input. Adapted from
Lake/CLI/Main.lean and Lake/CLI/Serve.lean in Lean 4.36.0.
Copyright (c) 2021 Mac Malone. All rights reserved.
Copyright (c) 2022 Mac Malone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/

namespace CadEntry.Driver
open System
open Lake (LakeOptions Workspace getArgs setArgs invalidConfigEnvVar error)

/-- The private input, if any, for a module's actual Lean source and trace file. -/
public abbrev Select := FilePath → FilePath → IO (Option String)

/-- Begin a build after parsing the options and resolving the configuration file.
The flags indicate package overrides and no-build mode.
The finalizer receives the command's exit status. -/
public abbrev Begin := FilePath → FilePath → Bool → Bool → IO (Select × (UInt32 → IO Unit))

/-- What an import without a module job brings into a compilation. -/
public structure Supplied where
  /-- The first untracked file on the way: the import itself, or one that it reads. -/
  gap? : Option Lean.Name := none
  /-- An untracked module and another module, of the project or bundled, that it was compiled
  against. No rebuild can bring the first up to date with the second. -/
  unchecked? : Option (Lean.Name × Lean.Name) := none
  /-- An untracked module that Lake compiled, its compiled file and the traces of that build. -/
  left? : Option (Lean.Name × FilePath × Array FilePath) := none
  /-- A bundled module that the import is, or leads to. -/
  library? : Option Lean.Name := none
  /-- The modules of the workspace that a file of the toolchain or the installation reads. -/
  needs : Array Lean.Name := #[]
  /-- The import leads to the command. -/
  measures : Bool := false

/-- Access to the imports that Lake does not record. -/
public structure Imports where
  /-- The identity of the installed library. It differs when any bundled module does. -/
  library : String
  /-- The line that tells a caller of the settings lookup that the stock Lake cannot bring some
  import up to date. -/
  privateOnly : String
  /-- The line beside it when a build of the import by this Lake can leave it as it is, because
  only a measurement above it asks for the complete trace. -/
  fileOnly : String
  /-- The imports in the header of a source file. -/
  header : FilePath → IO (Array Lean.Name)
  /-- The lookup for a search path of the workspace. The predicate tells which modules the
  workspace declares. One thread at a time may use the lookup. -/
  supplied : SearchPath → (Lean.Name → Bool) → IO (Lean.Name → IO Supplied)

/-- The imports in the header of a module or file, and the lookup on its search path. -/
private structure Header where
  imports : IO (Array Lean.Name)
  supplied : Lean.Name → IO Supplied

/-- What a command asks Lake for. -/
private structure Request where
  modules : Array Lake.Module := #[]
  /-- A file that the command compiles or sets up by itself. -/
  file? : Option Header := none

/-- The state of the imports of one module or file in this command. -/
private structure Row where
  /-- The trace files of the direct imports with a job. -/
  deps : Array FilePath := #[]
  measures : Bool := false
  /-- The imports lead to a bundled module. -/
  library : Bool := false
  /-- An `import all` stands in the module or somewhere below it. -/
  importsAll : Bool := false
  /-- A `meta import all` stands in the module or somewhere below it. -/
  metaAll : Bool := false
  /-- The first import, direct or not, that Lake does not check, and the remedy. -/
  gap? : Option (Lean.Name × String) := none
  /-- Why this command cannot bring the imports up to date. -/
  fault? : Option String := none

/-- The state of the module jobs of a command. -/
private structure Checks where
  rows : Std.HashMap FilePath Row := {}
  /-- The modules under a requested measurement, computed at the first untracked import. -/
  under? : Option (Std.HashSet FilePath) := none
  /-- The refusals on standard error. -/
  said : Array String := #[]
  /-- The command tells a caller when the stock Lake cannot bring the imports up to date. -/
  hint : Bool := false

/-- A workspace whose module jobs check the imports of every measurement. -/
private structure Guarded where
  ws : Workspace
  imports : Imports
  /-- The lookup on the search path of the module jobs. -/
  supplied : Lean.Name → IO Supplied
  /-- What the next build asks for. -/
  request : IO.Ref (BaseIO Request)
  checks : Std.Mutex Checks
  /-- The standard error of the command, outside the logs of the jobs. -/
  err : IO.FS.Stream

private def declareIt := "Declare it in Lake and rebuild."

-- The editors recognize the first words.
private def untracked (name : Lean.Name) (remedy : String) : String :=
  s!"cannot replay CAD output with untracked import {name}. {remedy}"

/-- A module's name as its compiled file is spelled on disk. The path of the file has its links
resolved, which gives the spelling of the folder entries, in the case of its letters and in the form
of its accented letters. -/
private def onDisk (name : Lean.Name) (file : FilePath) : Lean.Name :=
  let parts := (file.withExtension "").components
  (parts.drop (parts.length - name.components.length)).foldl .str .anonymous

/-- What to do about a compiled file that a build of Lake left and that no job of this command
checks. Lake builds the modules of a `lean_lib` for an import, and no others. -/
private def leftRemedy (ws : Workspace) (name : Lean.Name) (file : FilePath)
    (traces : Array FilePath) : String :=
  let written := onDisk name file
  if written != name && (ws.findModule? written).isSome then
    s!"The lakefile declares {written}, spelled with other letters (their case, or the form of an \
      accent). Write `import {written}` and rebuild."
  else if (ws.findTargetModule? written).isSome then
    s!"{written} is the root of an executable, which Lake does not build for an import. \
      Add it to a lean_lib and rebuild."
  else
    let traces := " and ".intercalate (traces.toList.map toString)
    s!"No lean_lib holds it, and no job of this command checks {file}, which a build of Lake left. \
      Declare it in a lean_lib and rebuild, or remove that file and {traces}."

/-- The import that Lake does not check, for an import without a job, and its remedy. -/
private def gapOf (ws : Workspace) (s : Supplied) : Option (Lean.Name × String) :=
  match s.left? with
  | some (name, file, traces) => some (name, leftRemedy ws name file traces)
  | none => s.gap?.map (·, declareIt)

/-- All files that `next` leads to from the files of `start`, themselves included. -/
private def reach (next : FilePath → Array FilePath) (start : Array FilePath) :
    Std.HashSet FilePath := Id.run do
  let mut seen := {}
  let mut todo := start
  while !todo.isEmpty do
    let file := todo.back!
    todo := todo.pop
    unless seen.contains file do
      seen := seen.insert file
      todo := todo ++ next file
  return seen

/-- Combine the direct imports of a module or file, after the jobs of these imports. -/
private def join (ws : Workspace) (rows : Std.HashMap FilePath Row)
    (supplied : Lean.Name → IO Supplied) (imports : Array Lean.Name) : IO Row := do
  let mut row : Row := {}
  let mut needs := #[]
  for name in imports do
    let below ← match ws.findModule? name with
      | some m => do
        row := { row with deps := row.deps.push m.traceFile }
        pure <| rows.getD m.traceFile {
          measures := true, importsAll := true, metaAll := true, gap? := some (name, "Rebuild it.")
          fault? := s!"cannot check import {name}, which this command did not build." }
      | none => do
        let s ← supplied name
        needs := needs ++ s.needs.map (name, ·)
        pure {
          measures := s.measures
          library := s.library?.isSome
          gap? := gapOf ws s
          fault? := (s.left?.map fun (a, file, traces) =>
              untracked a (leftRemedy ws a file traces)) <|>
            s.unchecked?.map fun (a, b) =>
              s!"cannot check untracked import {a}, compiled against {b}. \
                Declare {a} in Lake and rebuild." }
    row := { row with
      measures := row.measures || below.measures || name.getRoot == `CadView
      library := row.library || below.library
      importsAll := row.importsAll || below.importsAll
      metaAll := row.metaAll || below.metaAll
      gap? := row.gap? <|> below.gap?
      fault? := row.fault? <|> below.fault? }
  unless needs.isEmpty do
    let covered := reach (fun file => (rows.getD file {}).deps) row.deps
    for (reader, name) in needs do
      let some m := ws.findModule? name | continue
      unless covered.contains m.traceFile do
        let remedy := s!"Import it beside {reader} and rebuild."
        row := { row with
          gap? := row.gap? <|> some (name, remedy)
          fault? := row.fault? <|>
            some s!"cannot check {name}, which {reader} reads in this project. {remedy}" }
  return row

/-- The modules of a library, unless one of its folders is missing. -/
private def listed (lib : Lake.LeanLib) : BaseIO (Option (Array Lake.Module)) :=
  return (← lib.getModuleArray.toBaseIO).toOption

/-- Every module of the workspace, for a command without a simple list of targets. -/
private def everything (ws : Workspace) : BaseIO Request := do
  let mut modules := #[]
  for pkg in ws.packages do
    for lib in pkg.leanLibs do modules := modules ++ (← listed lib).getD #[]
    modules := modules ++ pkg.leanExes.map (·.root)
  return { modules }

/-- The modules that a build of this target starts from, unless other targets come with it. -/
private def modules? (ws : Workspace) : Lake.BuildKey → BaseIO (Option (Array Lake.Module))
  | .facet target _ => modules? ws target
  | .module name | .packageModule _ name => return (ws.findModule? name).bind alone
  | .package _ => return none
  | .packageTarget pkg name => do
    let some pkg := ws.packages.find? (·.keyName == pkg) | return none
    if let some lib := pkg.findLeanLib? name then
      if plain lib then return ← listed lib else return none
    if let some exe := pkg.findLeanExe? name then return alone exe.root
    return (pkg.findTargetModule? name).bind alone
where
  plain (lib : Lake.LeanLib) : Bool :=
    lib.config.needs.isEmpty && lib.extraDepTargets.isEmpty && lib.pkg.extraDepTargets.isEmpty
  alone (m : Lake.Module) : Option (Array Lake.Module) := if plain m.lib then some #[m] else none

private def Guarded.header (g : Guarded) (m : Lake.Module) : Header :=
  { imports := g.imports.header m.leanFile, supplied := g.supplied }

/-- The modules under a requested module or file that can measure, found from the headers. The
jobs of these modules may still be ahead, whatever the order of the targets. The requested file
has the empty path. -/
private def Guarded.under (g : Guarded) : IO (Std.HashSet FilePath) := do
  let request ← (← g.request.get)
  let node (m : Lake.Module) := (m.traceFile, g.header m)
  let mut todo := request.modules.map node
  if let some file := request.file? then todo := todo.push ("", file)
  let mut deps : Std.HashMap FilePath (Array FilePath) := {}
  let mut users : Std.HashMap FilePath (Array FilePath) := {}
  let mut command := #[]
  while true do
    let some (file, header) := todo.back? | break
    todo := todo.pop
    if deps.contains file then continue
    let names? := (← header.imports.toBaseIO).toOption
    let mut direct := #[]
    -- An unreadable header could import the command.
    let mut measures := names?.isNone
    for name in names?.getD #[] do
      if name.getRoot == `CadView then measures := true
      if let some m := g.ws.findModule? name then
        direct := direct.push m.traceFile
        users := users.insert m.traceFile ((users.getD m.traceFile #[]).push file)
        todo := todo.push (node m)
      else if (← header.supplied name).measures then measures := true
    deps := deps.insert file direct
    if measures then command := command.push file
  return reach (deps.getD · #[]) (reach (users.getD · #[]) command).toArray

/-- Whether something requested can measure with this module or file. -/
private def Guarded.needed (g : Guarded) (file : FilePath) : Std.AtomicT Checks IO Bool := do
  if let some known := (← get).under? then return known.contains file
  let found ← g.under
  modify ({ · with under? := some found })
  return found.contains file

/-- Print a refusal once. -/
private def Guarded.say (g : Guarded) (why : String) : Std.AtomicT Checks IO Unit := do
  unless (← get).said.contains why do
    modify fun s => { s with said := s.said.push why }
    g.err.putStrLn why

/-- Say once, to a caller who asked, that only this Lake brings the imports up to date, and with
`file` that a build of the import can leave it as it is. -/
private def Guarded.tellPrivate (g : Guarded) (file : Bool := false) : IO Unit :=
  g.checks.atomically do
    if (← get).hint then
      g.say g.imports.privateOnly
      if file then g.say g.imports.fileOnly

/-- Whether a header imports a bundled module, or a module that leads to one. -/
private def Guarded.overLibrary (g : Guarded) (header : Header) : IO Bool := do
  let names ← header.imports
  g.checks.atomically do
    for name in names do
      if (g.ws.findModule? name).isSome then continue
      if (← header.supplied name).library?.isSome then return true
    return false

/-- Name the untracked imports in a header. A build that is not allowed can stop at another import
before the check of this module or file. -/
private def Guarded.announce (g : Guarded) (file : FilePath) (header : Header) : IO Unit := do
  let names ← header.imports
  g.checks.atomically do
    for name in names do
      if (g.ws.findModule? name).isSome then continue
      if let some (gap, remedy) := gapOf g.ws (← header.supplied name) then
        if ← g.needed file then g.say (untracked gap remedy)

/-- Check the imports of a module after their jobs. The second result asks for a fresh output, the
third for the complete trace of the direct imports. -/
private def Guarded.check (g : Guarded) (m : Lake.Module) (imports : Array Lean.Import) :
    IO (Row × Bool × Bool) := g.checks.atomically do
  let mut row ← join g.ws (← get).rows g.supplied (imports.map (·.module))
  row := { row with
    importsAll := row.importsAll || imports.any (·.importAll)
    metaAll := row.metaAll || imports.any fun i => i.isMeta && i.importAll }
  let mut complete := false
  if row.metaAll || row.importsAll && m.postponeCompile then
    complete := row.measures || (← g.needed m.traceFile)
  let mut fresh := false
  if let some (name, _) := row.gap? then
    fresh := row.measures || (← g.needed m.traceFile)
    unless fresh do
      let why := s!"cannot check {m.name} against untracked import {name}. \
        Declare the import in Lake and rebuild."
      row := { row with fault? := row.fault? <|> some why }
  modify fun s => { s with rows := s.rows.insert m.traceFile row }
  return (row, fresh, complete)

-- Keep the normal trace for ordinary modules. The private compiler consumes the
-- weak option in the setup it actually receives. No trace or setup file is patched.
private def guarded (ws : Workspace) (select : Select) (imports : Imports) :
    Lake.CliStateM Guarded := do
  let some facet :=
      ws.facetConfigs.get? Lake.Module.presetupFacet >>= (·.toKind? Lake.Module.facetKind)
    | error "missing Lean module setup"
  let supplied ← imports.supplied ws.leanPath fun name => (ws.findModule? name).isSome
  let g : Guarded := {
    ws, imports, supplied, err := ← IO.getStderr
    request := ← IO.mkRef (everything ws), checks := ← Std.Mutex.new {} }
  -- Every output of a module, compiled or replayed, waits for this job. The jobs of the
  -- imports are complete when the continuation runs.
  let wrapped : Lake.ModuleFacetConfig Lake.Module.presetupFacet :=
    Lake.mkFacetJobConfig (buildable := facet.buildable) (memoize := facet.memoize)
      fun (m : Lake.Module) => do
        let job ← facet.run m
        -- The presetup waits for this job, so it is complete when the continuation runs.
        let imported ← m.importInfo.fetch
        let noBuild ← Lake.getNoBuild
        let job ← job.bindTask fun task => BaseIO.mapTask (t := task) (sync := true) fun r => do
          if noBuild && r matches .error .. then
            discard (g.announce m.traceFile (g.header m)).toBaseIO
            -- The check below does not run for a module over an import that is out of date.
            discard (do if ← g.overLibrary (g.header m) then g.tellPrivate : IO Unit).toBaseIO
          return r
        job.mapM fun input => do
          let (row, fresh, complete) ← g.check m (input.directImports.map (·.toImport))
          let key ← if row.measures then select input.srcFile m.traceFile else pure none
          let mut trace := match key with
            | none => input.trace
            | some s => input.trace.mix (.ofHash (Lake.pureHash s) s)
          if row.library then
            let library := imports.library
            trace := trace.mix (.ofHash (Lake.pureHash library) "installed CAD library")
          if row.library then (g.tellPrivate : IO Unit)
          -- A module over the installed library that can measure has this trace in every build
          -- here.
          if complete && input.isModule then
            (g.tellPrivate (file := !(row.library && row.measures)) : IO Unit)
          -- A file without `module` has this trace from Lake already.
          if complete && input.isModule then
            let info ← imported.await
            trace := trace.mix
              (.ofHash info.legacyTransTrace.hash "imports with their compiled code")
          if let (true, some (name, remedy)) := (fresh, row.gap?) then
            if noBuild then
              (g.checks.atomically (g.say (untracked name remedy)) : IO Unit)
              modify ({ · with wantsRebuild := true })
              error "target is out-of-date and needs to be rebuilt"
            if let some why := row.fault? then error why
            let nonce ← IO.getRandomBytes 32
            trace := trace.mix (.ofHash (Lake.pureHash nonce) "untracked import")
          let leanOptions := input.leanOptions ++
            #[(⟨`weak.ideilCadTrace, .ofString (key.getD "")⟩ : Lean.LeanOption),
              ⟨`weak.cad.compilation, .ofBool true⟩]
          return { input with trace, leanOptions }
  return { g with ws := { ws with
    facetConfigs := ws.facetConfigs.insert wrapped.toFacetConfig } }

/-- Record the targets of the next build. -/
private def Guarded.ask (g : Guarded) (targets : Array Lake.BuildKey) : BaseIO Unit :=
  g.request.set do
    let mut modules := #[]
    for target in targets do
      let some more ← modules? g.ws target | return ← everything g.ws
      modules := modules ++ more
    return { modules }

/-- Record a file as the subject of the next build. The result is its header. -/
private def Guarded.askFile (g : Guarded) (imports : IO (Array Lean.Name)) (noBuild : Bool) :
    IO Header := do
  let names ← imports.toBaseIO
  let supplied ← g.imports.supplied g.ws.augmentedLeanPath fun name =>
    (g.ws.findModule? name).isSome
  let file : Header := { imports := ofExcept names, supplied }
  g.request.set (pure { file? := some file })
  if noBuild then discard (g.announce "" file).toBaseIO
  return file

/-- Stop before the result of a build reaches a file whose measurement could be stale. -/
private def Guarded.admit (g : Guarded) (file : Header) (noBuild : Bool) :
    Lake.CliStateM Unit := do
  let rows := (← (g.checks.atomically get : IO Checks)).rows
  let row ← join g.ws rows file.supplied (← file.imports)
  let (true, some (name, remedy)) := (row.measures, row.gap?) | return
  if noBuild then
    (g.checks.atomically (g.say (untracked name remedy)) : IO Unit)
    Lake.exit Lake.noBuildCode
  if let some why := row.fault? then error why

private def targets (g : Guarded) (o : LakeOptions) (cmd : String) : Lake.CliM Unit := do
  let ws := g.ws
  let names ← Lake.takeArgs
  if cmd == "query-kind" then
    let keys ← names.toArray.mapM fun t => IO.ofExcept (Lake.PartialBuildKey.parse t)
    let jobs ← ws.runFetchM (cfg := o.mkBuildConfig) <| keys.mapM fun key => do
      let ⟨_, job⟩ ← key.fetchInCore ws.root
      return (job.kind.name, ← Lake.maybeRegisterJob key.toString job.toOpaque)
    for (kind, _) in jobs do IO.println kind
    for (_, job) in jobs do
      unless (← job.wait?).isSome do error "build failed"
    return
  let specs ← Lake.parseTargetSpecs ws names
  g.ask (specs.map (·.info.key))
  if cmd == "query" then
    for result in ← ws.runBuild (Lake.querySpecs specs o.outFormat) o.mkBuildConfig do
      IO.println result
    return
  if specs.isEmpty && !o.allowEmpty then
    Lake.logWarning "no targets specified and no default targets configured\
      \n  Note: This will be an error in a future version of Lake.\
      \n  Hint: This warning (or error) can be suppressed with '--allow-empty'."
    if o.failLv ≤ .warning then Lake.exit 1
  for spec in specs do
    unless spec.buildable do throw <| .invalidBuildTarget spec.info.key.toSimpleString
  let pkg? ← match o.outputsFile?, o.package? with
    | some _, some pkg => some <$> Lake.parsePackageSpec ws pkg
    | some _, none => pure (some ws.root)
    | none, some _ => error "`--package` requires `-o`"
    | none, none => pure none
  ws.runBuild (Lake.buildSpecs specs) (o.mkBuildConfig .stdout true pkg?)

private def lint (ws : Workspace) (o : LakeOptions) : Lake.CliM Unit := do
  let driver := !ws.root.lintDriver.isEmpty && !o.builtinOnly
  let builtin := o.runBuiltinLint || ws.root.config.builtinLint? == some true
  unless driver || builtin do error "no lint driver configured and builtin linting is disabled"
  let mut rc := 0
  if builtin then rc ← Lake.lake.runBuiltinLint o ws ((← Lake.takeArgs).toArray.map (·.toName))
  if driver then
    let result ← Lake.noArgsRem do
      (ws.root.lint o.subArgs o.mkBuildConfig).run (Lake.mkLakeContext ws)
    if result != 0 then Lake.exit result
  Lake.exit rc

-- Lake can replay an entire failed job even at error-only verbosity.
-- Keep the failure policy and status, with a separate stream for setup jobs.
private def silent : IO.FS.Stream where
  flush := pure ()
  read _ := pure ByteArray.empty
  write _ := pure ()
  getLine := pure ""
  putStr _ := pure ()
  isTty := pure false

private def quoted (word : String) : String := "'" ++ word.replace "'" "'\\''" ++ "'"

/-- The options of a run of Lake that choose what it loads: a configuration file of another name
(`-f`), the settings of the configuration (`-K`) and the files of package overrides (`--packages`,
among the arguments `args`, by their paths from the folder that Lake ran in). Each is a word of a
shell command after a space. -/
private def loadWords (o : LakeOptions) (args : List String) : IO String := do
  let mut words := ""
  unless o.configFile == ({} : LakeOptions).configFile do
    words := words ++ s!" -f {quoted o.configFile.toString}"
  for (key, value) in o.configOpts.toList do
    let setting := key.toString (escape := false)
    let setting := if value.isEmpty then setting else s!"{setting}={value}"
    words := words ++ s!" -K {quoted setting}"
  let rec files : List String → List String
    | "--packages" :: path :: rest => path :: files rest
    | word :: rest =>
      if word.startsWith "--packages=" then (word.drop "--packages=".length).toString :: files rest
      else files rest
    | [] => []
  for path in files args do
    words := words ++ s!" --packages {quoted (← IO.FS.realPath path).toString}"
  return words

/-- One shell command that rebuilds what a file imports, with the Lake of a prepared installation
and the options `words` (`loadWords`). A build of a module alone measures nothing, so it can keep a
trace of Lake over changed code. -/
private def rebuildBy (lake project file : FilePath) (words : String) : String :=
  s!"To rebuild what this file imports: cd {quoted project.toString} && \
    {quoted lake.toString}{words} lean {quoted file.toString}"

/-- A stream that passes on the headers of the jobs that failed, with the remedy after the first
unless a refusal gave a remedy of its own. Lake writes each header alone, and ends a run that may
not build without returning. -/
private def failures (g : Guarded) (remedy? : Option String) (first : IO.Ref Bool) : IO.FS.Stream :=
  { silent with putStr := fun s => do
      unless s.startsWith "✖ [" do return
      g.err.putStr s
      if ← first.modifyGet ((·, false)) then
        if let some remedy := remedy? then
          if (← (g.checks.atomically get : IO Checks)).said.isEmpty then g.err.putStrLn remedy }

-- `lake?` is the Lake of this installation, when it is not the toolchain's own.
private def runBuild (load : Lake.CliStateM Guarded) (imports : Imports) (lake? : Option FilePath)
    (words : String) (cmd : String) (o : LakeOptions) (cfg : Lake.LoadConfig) :
    Lake.CliM PUnit := do
  match cmd with
  | "setup-file" =>
    let file ← Lake.takeArg "file path"
    let hdr? ← Lake.takeArg?
    Lake.noArgsRem do
    let header? ← hdr?.mapM fun raw => do
      let line ← if raw == "-" then IO.getStdin >>= (·.getLine) else pure raw
      match Lean.Json.parse line >>= Lean.fromJson? (α := Lean.ModuleHeader) with
      | .ok h => pure h
      | .error e => error s!"failed to parse header JSON: {e}"
    let path ← Lake.resolvePath file
    let jobConfig := if o.noBuild then o.mkBuildConfig (.stream silent) else o.mkBuildConfig
    let config ← Lake.realConfigFile cfg.configFile
    if config.toString.isEmpty || config == path || (← IO.getEnv invalidConfigEnvVar).isSome then
      Lake.exit (← Lake.setupFile cfg file header? jobConfig)
    let g ← load
    -- `lake?` is absent for the settings lookup, whose caller runs the toolchain's own Lake.
    if lake?.isNone && o.noBuild then g.checks.atomically (modify ({ · with hint := true }))
    let names := match header? with
      | some header => pure (header.imports.map (·.module))
      | none => imports.header path
    let asked ← g.askFile names o.noBuild
    let first ← IO.mkRef true
    let remedy? := lake?.map (rebuildBy · g.ws.root.dir path words)
    let jobConfig := if o.noBuild then o.mkBuildConfig (.stream (failures g remedy? first))
      else jobConfig
    let action := g.ws.runBuild (Lake.setupServerModule file path header?) jobConfig
    let setup ← if o.noBuild then
        match ← action.toBaseIO with
        | .ok setup => pure setup
        | .error e =>
          let level := (Lean.toJson o.failLv).compress
          error s!"setup-file failed for {file} at failure level {level}: {e}"
      else action
    g.admit asked o.noBuild
    IO.println (Lean.toJson setup).compress
  | "build" | "query" | "query-kind" => targets (← load) o cmd
  | "exe" | "exec" | "samply" =>
    let target ← Lake.takeArg "executable target"
    let g ← load
    let ws := g.ws
    let exe ← Lake.parseExeTargetSpec ws target
    g.ask #[.packageTarget exe.pkg.keyName exe.name]
    if cmd == "samply" then
      let path ← ws.runBuild exe.fetch {o.mkBuildConfig with outputsFile? := none}
      discard <| Lake.Samply.run path.toString o.subArgs.toArray (o.outputsFile?.map (·.toString))
        (raw := o.samplyRaw) (serve := !o.samplyNoServe) (env := ws.augmentedEnvVars)
    else
      let path ← ws.runBuild exe.fetch o.mkBuildConfig
      Lake.exit (← (Lake.env path.toString (← Lake.takeArgs).toArray).run (Lake.mkLakeContext ws))
  | "lean" =>
    let file ← Lake.takeArg "Lean file"
    Lake.noArgsRem do
      let g ← load
      let asked ← g.askFile (imports.header file) o.noBuild
      let command ← g.ws.runBuild (Lake.prepareLeanCommand file o.subArgs.toArray) o.mkBuildConfig
      g.admit asked o.noBuild
      Lake.exit (← (← IO.Process.spawn command).wait)
  | "test" =>
    let ws := (← load).ws
    Lake.noArgsRem do
      Lake.exit (← (ws.root.test o.subArgs o.mkBuildConfig).run (Lake.mkLakeContext ws))
  | "lint" => lint (← load).ws o
  | "shake" =>
    let ws := (← load).ws
    let names ← Lake.takeArgs
    let mods := if names.isEmpty then ws.defaultTargetRoots else names.toArray.map (·.toName)
    if mods.isEmpty then error "no modules specified and there are no applicable default targets"
    unless o.shake.force do
      unless ← ws.checkNoBuild (Lake.buildSpecs (← Lake.parseTargetSpecs ws [])) do
        error "there are out of date oleans; run `lake build` or fetch them from a cache first"
    Lean.searchPathRef.set ws.augmentedLeanPath
    Lake.exit (← Lake.Shake.run {o.shake with mods} ws.augmentedLeanSrcPath)
  | _ => error "unsupported Lake build command"

private def dispatch (root tc : FilePath) (begin settings : Begin) (imports : Imports)
    (finish : IO.Ref (UInt32 → IO Unit)) : Lake.CliM PUnit := do
  let stock ← Lake.LeanInstall.get tc (collocated := true)
  let original := Lake.LakeInstall.ofLean stock
  modifyThe LakeOptions fun o => {o with leanInstall? := some stock, lakeInstall? := some original}
  let args ← getArgs
  match args with
  | [] | ["--version"] => return ← Lake.lake
  | _ => pure ()
  Lake.processLeadingOptions Lake.lakeOption
  let some cmd ← Lake.takeArg? | do
    if ← Lake.getWantsHelp then IO.println Lake.usage else throw Lake.CliError.missingCommand
    return
  Lake.processLeadingOptions Lake.lakeOption
  if ← Lake.getWantsHelp then return ← IO.println (Lake.help cmd)
  if cmd == "env" then
    if let name :: tail ← getArgs then
      if name == "lean" || name == "lake" then setArgs ((root / "bin" / name).toString :: tail)
    return ← Lake.lakeCli cmd
  unless #["build", "query", "query-kind", "setup-file", "test", "lint", "shake",
      "exe", "exec", "samply", "lean"].contains cmd do
    if cmd == "check" then
      Lake.processOptions Lake.lakeOption
      modifyThe LakeOptions fun o => {o with oldMode := false}
    return ← Lake.lakeCli cmd
  unless cmd == "exe" || cmd == "exec" do Lake.processOptions Lake.lakeOption
  let lean := { stock with lean := root / "bin" / "lean" }
  let opts := { (← getThe LakeOptions) with leanInstall? := some lean, oldMode := false }
  let lookup := cmd == "setup-file" && opts.noBuild
  let begin := if lookup then settings else begin
  let config ← opts.mkLoadConfig
  let load : Lake.CliStateM Guarded := do
    let (select, close) ← begin config.wsDir (← Lake.realConfigFile config.configFile)
      (!opts.packageOverrides.isEmpty) opts.noBuild
    finish.set close
    guarded (← Lake.loadWorkspace config) select imports
  -- The settings lookup has the toolchain as its root, whose `lake` cannot build over `CadView`.
  let lake? := if root == tc then none else some (root / "bin" / "lake")
  runBuild load imports lake? (← loadWords opts args) cmd opts config

/-- Use the pinned CLI's option grammar and action handlers. Build routes consume
the workspace with the additional input. Other commands keep the original installation. -/
public def run (root tc : FilePath) (args : List String) (begin settings : Begin)
    (imports : Imports) : IO UInt32 := do
  let finish ← IO.mkRef (fun _ : UInt32 => pure () : UInt32 → IO Unit)
  let rc ← (dispatch root tc begin settings imports finish).run args
  (← finish.get) rc
  return rc

end CadEntry.Driver
