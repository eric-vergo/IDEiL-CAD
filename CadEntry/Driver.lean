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
  /-- An untracked module and another module of the project that it was compiled against.
  No rebuild can bring the first up to date with the second. -/
  unchecked? : Option (Lean.Name × Lean.Name) := none
  /-- The modules of the workspace that a file of the toolchain or the installation reads. -/
  needs : Array Lean.Name := #[]
  /-- The import leads to the command. -/
  measures : Bool := false

/-- Access to the imports that Lake does not record. -/
public structure Imports where
  /-- The imports in the header of a source file. -/
  header : FilePath → IO (Array Lean.Name)
  /-- The lookup for a search path of the workspace. The predicate tells which modules the
  workspace declares. One thread at a time may use the lookup. -/
  supplied : SearchPath → (Lean.Name → Bool) → IO (Lean.Name → IO Supplied)

-- Keep the normal trace for ordinary modules. The private compiler consumes the
-- weak option in the setup it actually receives. No trace or setup file is patched.
private def selective (ws : Workspace) (select : Select) (imports : Imports)
    (noBuild explainGaps fileJob : Bool) : Lake.CliStateM Workspace := do
  -- The recursive fetch stack identifies the dependency jobs of a candidate.
  -- A search-path import outside the checked installation has no job of its
  -- own. Rebuild all intervening declarations, since even a tactic choosing
  -- a literal can depend on the import. Unrelated jobs keep their traces.
  let selected ← Std.Mutex.new ({} : Std.HashSet Lake.BuildKey)
  -- A gap and (when present) the first dependency without a fresh job.
  let covered ← Std.Mutex.new
    ({} : Std.HashMap FilePath (Option Lean.Name × Option Lean.Name))
  let supplied ← imports.supplied ws.leanPath fun name => (ws.findModule? name).isSome
  let err ← IO.getStderr
  let some facet :=
      ws.facetConfigs.get? Lake.Module.presetupFacet >>= (·.toKind? Lake.Module.facetKind)
    | error "missing Lean module setup"
  let wrapped : Lake.ModuleFacetConfig Lake.Module.presetupFacet :=
    Lake.mkFacetJobConfig (buildable := facet.buildable) (memoize := facet.memoize)
      fun (m : Lake.Module) => do
        let stack : Lake.CallStack Lake.BuildKey ← Lake.getCallStack
        let hint ← select m.leanFile m.traceFile
        let requested ← selected.atomically do
          if let some parent := stack.head? then
            if hint.isSome then modify (·.insert parent)
          let roots ← get
          return fileJob || stack.any (roots.contains ·)
        let job ← facet.run m
        job.mapM fun input => do
          let key ← if noBuild && input.srcFile == m.leanFile then pure hint
            else select input.srcFile m.traceFile
          let requireFresh := requested || key.isSome
          let (gap, stale) ← covered.atomically do
            let deps ← get
            let mut gap := none
            let mut stale := none
            for imp in input.directImports do
              match imp.module? with
              | some dep =>
                let (unknown, old) := deps.getD dep.traceFile (some imp.module, some imp.module)
                gap := gap <|> unknown
                stale := stale <|> old
              | none => gap := gap <|> (← (supplied imp.module : IO Supplied)).gap?
            -- A shared dependency may already have been fetched by an
            -- ordinary target before the candidate requested it.
            if gap.isSome && !requireFresh then stale := some m.name
            set (deps.insert m.traceFile (gap, stale))
            return (gap, stale)
          let mut trace := match key with
            | none => input.trace
            | some s => input.trace.mix (.ofHash (Lake.pureHash s) s)
          if let some name := gap then
            if noBuild && (requireFresh || explainGaps) then
              err.putStrLn s!"cannot replay CAD output with untracked import {name}. \
                Declare it in Lake and rebuild."
            if requireFresh then
              if !noBuild then
                if let some mod := stale then
                  error s!"cannot check {mod} against untracked import {name}. \
                    Declare the import in Lake and rebuild."
              let nonce ← IO.getRandomBytes 32
              trace := trace.mix (.ofHash (Lake.pureHash nonce) "untracked import")
          let leanOptions := input.leanOptions ++
            #[(⟨`weak.ideilCadTrace, .ofString (key.getD "")⟩ : Lean.LeanOption),
              ⟨`weak.cad.compilation, .ofBool true⟩]
          return { input with trace, leanOptions }
  return { ws with facetConfigs := ws.facetConfigs.insert wrapped.toFacetConfig }

private def targets (ws : Workspace) (o : LakeOptions) (cmd : String) : Lake.CliM Unit := do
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

private def runBuild (load : Lake.CliStateM Workspace) (cmd : String) (o : LakeOptions)
    (cfg : Lake.LoadConfig) : Lake.CliM PUnit := do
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
    let ws ← load
    let action := ws.runBuild (Lake.setupServerModule file path header?) jobConfig
    let setup ← if o.noBuild then
        match ← action.toBaseIO with
        | .ok setup => pure setup
        | .error e =>
          let level := (Lean.toJson o.failLv).compress
          error s!"setup-file failed for {file} at failure level {level}: {e}"
      else action
    IO.println (Lean.toJson setup).compress
  | "build" | "query" | "query-kind" => targets (← load) o cmd
  | "exe" | "exec" | "samply" =>
    let target ← Lake.takeArg "executable target"
    let ws ← load
    let exe ← Lake.parseExeTargetSpec ws target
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
      Lake.exit (← (← load).evalLeanFile file o.subArgs.toArray o.mkBuildConfig)
  | "test" =>
    let ws ← load
    Lake.noArgsRem do
      Lake.exit (← (ws.root.test o.subArgs o.mkBuildConfig).run (Lake.mkLakeContext ws))
  | "lint" => lint (← load) o
  | "shake" =>
    let ws ← load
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
    (candidate : FilePath → IO Bool) (explainGaps : Bool)
    (finish : IO.Ref (UInt32 → IO Unit)) : Lake.CliM PUnit := do
  let stock ← Lake.LeanInstall.get tc (collocated := true)
  let original := Lake.LakeInstall.ofLean stock
  modifyThe LakeOptions fun o => {o with leanInstall? := some stock, lakeInstall? := some original}
  match ← getArgs with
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
  -- A file outside the declared targets can fetch its dependencies without
  -- a module job of its own. Use the file left by the CLI option parser.
  let args ← getArgs
  let file? := if cmd == "lean" || cmd == "setup-file" then args.head? else none
  let config ← opts.mkLoadConfig
  let load : Lake.CliStateM Workspace := do
    let (select, close) ← begin config.wsDir (← Lake.realConfigFile config.configFile)
      (!opts.packageOverrides.isEmpty) opts.noBuild
    finish.set close
    let ws ← Lake.loadWorkspace config
    let fileJob ← match file? with
      | some file => do
        let some path ← Lake.resolvePath? file | pure false
        candidate path
      | none => pure false
    selective ws select imports opts.noBuild explainGaps fileJob
  runBuild load cmd opts config

/-- Use the pinned CLI's option grammar and action handlers. Build routes consume
the workspace with the additional input. Other commands keep the original installation. -/
public def run (root tc : FilePath) (args : List String) (begin settings : Begin)
    (imports : Imports) (candidate : FilePath → IO Bool) (explainGaps := false) : IO UInt32 := do
  let finish ← IO.mkRef (fun _ : UInt32 => pure () : UInt32 → IO Unit)
  let rc ← (dispatch root tc begin settings imports candidate explainGaps finish).run args
  (← finish.get) rc
  return rc

end CadEntry.Driver
