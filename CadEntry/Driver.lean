/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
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
open System Lake

/-- The private input, if any, for a module's actual Lean source and trace file. -/
public abbrev Select := FilePath → FilePath → IO (Option String)

/-- Begin a build after parsing the options and resolving the configuration file.
The finalizer receives the command's exit status. -/
public abbrev Begin := FilePath → FilePath → Bool → IO (Select × (UInt32 → IO Unit))

-- Keep the normal trace for ordinary modules. The private compiler consumes the
-- weak option in the setup it actually receives. No trace or setup file is patched.
private def selective (ws : Workspace) (select : Select) : CliStateM Workspace := do
  let some facet := ws.facetConfigs.get? Module.presetupFacet >>= (·.toKind? Module.facetKind)
    | error "missing Lean module setup"
  let wrapped : ModuleFacetConfig Module.presetupFacet :=
    mkFacetJobConfig (buildable := facet.buildable) (memoize := facet.memoize)
      fun (m : Lake.Module) => do
        let job ← facet.run m
        job.mapM fun input => do
          let key ← select input.srcFile m.traceFile
          let trace := match key with
            | none => input.trace
            | some s => input.trace.mix (.ofHash (pureHash s) s)
          let leanOptions := input.leanOptions ++
            #[(⟨`weak.ideilCadTrace, .ofString (key.getD "")⟩ : Lean.LeanOption)]
          return { input with trace, leanOptions }
  return { ws with facetConfigs := ws.facetConfigs.insert wrapped.toFacetConfig }

private def targets (ws : Workspace) (o : LakeOptions) (cmd : String) : CliM Unit := do
  let names ← takeArgs
  if cmd == "query-kind" then
    let keys ← names.toArray.mapM fun t => IO.ofExcept (PartialBuildKey.parse t)
    let jobs ← ws.runFetchM (cfg := o.mkBuildConfig) <| keys.mapM fun key => do
      let ⟨_, job⟩ ← key.fetchInCore ws.root
      return (job.kind.name, ← maybeRegisterJob key.toString job.toOpaque)
    for (kind, _) in jobs do IO.println kind
    for (_, job) in jobs do
      unless (← job.wait?).isSome do error "build failed"
    return
  let specs ← parseTargetSpecs ws names
  if cmd == "query" then
    for result in ← ws.runBuild (querySpecs specs o.outFormat) o.mkBuildConfig do
      IO.println result
    return
  if specs.isEmpty && !o.allowEmpty then
    logWarning "no targets specified and no default targets configured\
      \n  Note: This will be an error in a future version of Lake.\
      \n  Hint: This warning (or error) can be suppressed with '--allow-empty'."
    if o.failLv ≤ .warning then exit 1
  for spec in specs do
    unless spec.buildable do throw <| .invalidBuildTarget spec.info.key.toSimpleString
  let pkg? ← match o.outputsFile?, o.package? with
    | some _, some pkg => some <$> parsePackageSpec ws pkg
    | some _, none => pure (some ws.root)
    | none, some _ => error "`--package` requires `-o`"
    | none, none => pure none
  ws.runBuild (buildSpecs specs) (o.mkBuildConfig .stdout true pkg?)

private def lint (ws : Workspace) (o : LakeOptions) : CliM Unit := do
  let driver := !ws.root.lintDriver.isEmpty && !o.builtinOnly
  let builtin := o.runBuiltinLint || ws.root.config.builtinLint? == some true
  unless driver || builtin do error "no lint driver configured and builtin linting is disabled"
  let mut rc := 0
  if builtin then rc ← Lake.lake.runBuiltinLint o ws ((← takeArgs).toArray.map (·.toName))
  if driver then
    let result ← noArgsRem do
      (ws.root.lint o.subArgs o.mkBuildConfig).run (mkLakeContext ws)
    if result != 0 then exit result
  exit rc

private def runBuild (load : CliStateM Workspace) (cmd : String) (o : LakeOptions)
    (cfg : LoadConfig) : CliM PUnit := do
  match cmd with
  | "setup-file" =>
    let file ← takeArg "file path"
    let hdr? ← takeArg?
    noArgsRem do
    let header? ← hdr?.mapM fun raw => do
      let line ← if raw == "-" then IO.getStdin >>= (·.getLine) else pure raw
      match Lean.Json.parse line >>= Lean.fromJson? (α := Lean.ModuleHeader) with
      | .ok h => pure h
      | .error e => error s!"failed to parse header JSON: {e}"
    let path ← resolvePath file
    let config ← realConfigFile cfg.configFile
    if config.toString.isEmpty || config == path || (← IO.getEnv invalidConfigEnvVar).isSome then
      exit (← Lake.setupFile cfg file header? o.mkBuildConfig)
    let setup ← (← load).runBuild (setupServerModule file path header?) o.mkBuildConfig
    IO.println (Lean.toJson setup).compress
  | "build" | "query" | "query-kind" => targets (← load) o cmd
  | "exe" | "exec" | "samply" =>
    let target ← takeArg "executable target"
    let ws ← load
    let exe ← parseExeTargetSpec ws target
    if cmd == "samply" then
      let path ← ws.runBuild exe.fetch {o.mkBuildConfig with outputsFile? := none}
      discard <| Samply.run path.toString o.subArgs.toArray (o.outputsFile?.map (·.toString))
        (raw := o.samplyRaw) (serve := !o.samplyNoServe) (env := ws.augmentedEnvVars)
    else
      let path ← ws.runBuild exe.fetch o.mkBuildConfig
      exit (← (Lake.env path.toString (← takeArgs).toArray).run (mkLakeContext ws))
  | "lean" =>
    let file ← takeArg "Lean file"
    noArgsRem do
      exit (← (← load).evalLeanFile file o.subArgs.toArray o.mkBuildConfig)
  | "test" =>
    let ws ← load
    noArgsRem do
      exit (← (ws.root.test o.subArgs o.mkBuildConfig).run (mkLakeContext ws))
  | "lint" => lint (← load) o
  | "shake" =>
    let ws ← load
    let names ← takeArgs
    let mods := if names.isEmpty then ws.defaultTargetRoots else names.toArray.map (·.toName)
    if mods.isEmpty then error "no modules specified and there are no applicable default targets"
    unless o.shake.force do
      unless ← ws.checkNoBuild (buildSpecs (← parseTargetSpecs ws [])) do
        error "there are out of date oleans; run `lake build` or fetch them from a cache first"
    Lean.searchPathRef.set ws.augmentedLeanPath
    exit (← Shake.run {o.shake with mods} ws.augmentedLeanSrcPath)
  | _ => error "unsupported Lake build command"

private def dispatch (root tc : FilePath) (begin settings : Begin)
    (finish : IO.Ref (UInt32 → IO Unit)) : CliM PUnit := do
  let stock ← LeanInstall.get tc (collocated := true)
  let original := LakeInstall.ofLean stock
  modifyThe LakeOptions fun o => {o with leanInstall? := some stock, lakeInstall? := some original}
  match ← getArgs with
  | [] | ["--version"] => return ← Lake.lake
  | _ => pure ()
  processLeadingOptions lakeOption
  let some cmd ← takeArg? | do
    if ← getWantsHelp then IO.println usage else throw CliError.missingCommand
    return
  processLeadingOptions lakeOption
  if ← getWantsHelp then return ← IO.println (help cmd)
  if cmd == "env" then
    if let "lean" :: tail ← getArgs then setArgs ((root / "bin" / "lean").toString :: tail)
    return ← lakeCli cmd
  unless #["build", "query", "query-kind", "setup-file", "test", "lint", "shake",
      "exe", "exec", "samply", "lean"].contains cmd do
    if cmd == "check" then
      processOptions lakeOption
      modifyThe LakeOptions fun o => {o with oldMode := false}
    return ← lakeCli cmd
  unless cmd == "exe" || cmd == "exec" do processOptions lakeOption
  let lean ← LeanInstall.get root (collocated := true)
  let opts := { (← getThe LakeOptions) with leanInstall? := some lean, oldMode := false }
  let lookup := cmd == "setup-file" && opts.noBuild
  -- A lookup can replay no informational output, even with verbose logging.
  let opts := if lookup then { opts with outLv? := some .error } else opts
  let begin := if lookup then settings else begin
  let config ← opts.mkLoadConfig
  let load : CliStateM Workspace := do
    let (select, close) ← begin config.wsDir (← realConfigFile config.configFile)
      (!opts.packageOverrides.isEmpty)
    finish.set close
    selective (← loadWorkspace config) select
  runBuild load cmd opts config

/-- Use the pinned CLI's option grammar and action handlers. Build routes consume
the workspace with the additional input. Other commands keep the original installation. -/
public def run (root tc : FilePath) (args : List String) (begin settings : Begin) : IO UInt32 := do
  let finish ← IO.mkRef (fun _ : UInt32 => pure () : UInt32 → IO Unit)
  let rc ← (dispatch root tc begin settings finish).run args
  (← finish.get) rc
  return rc

end CadEntry.Driver
