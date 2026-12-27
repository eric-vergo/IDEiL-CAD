/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import LeanTests.Reach.CObjects

/-!
# The lists of the reach gate
-/

open Lean

namespace LeanTests.Reach

/-- The classes the gate checks. -/
def classes : Array Class := #[
  { name := "start", what := "starts a process", permit := true
    prims := #[``IO.Process.spawn]
    syms := #["lean_io_process_spawn", "ideil_sys_spawn", "ideil_pty_spawn"]
    allow := #[
      ⟨`CadEntry, `main, .worker,
        "standalone Lake command or no-build setup started under the project permit"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.run, .inner,
        "enter the pinned Lake CLI with the selected workspace adapter"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.dispatch, .inner,
        "invoke the requested tool"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.runBuild, .inner,
        "start build jobs and the selected executable"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.lint, .inner,
        "execute the configured lint driver"⟩,
      ⟨`CadEntry, `invoke, .inner, "the launcher waits for the selected tool"⟩,
      ⟨`CadEntry, `compiler, .user, "the requested Lean invocation under the private launcher"⟩,
      ⟨`CadEntry, `cachedLake, .user, "the requested Lake invocation of the private installation"⟩,
      ⟨`CadEntry, `fill, .own, "/bin/ln for the private toolchain links"⟩,
      ⟨`CadEntry, `checkMode, .own, "/usr/bin/stat for the private prefix"⟩,
      ⟨`CadView.Cad.MeasurePin, .str `CadView.Cad.Measure
        ("_aux_CadView_Cad_MeasurePin___elabRules_CadView_Cad_Measure_" ++
          "termCad_measure_identity%_1"), .build, "shasum for the fixed helper at build time"⟩,
      ⟨`CadView.Cad.MeasureBind, `CadView.Cad.Measure.Budget.watchGrowth, .own,
        "/bin/sh and /bin/ps for the memory of this process, by its number, during one check"⟩,
      ⟨`CadView.Cad.MeasureParent, `CadView.Cad.Measure.memoryOf, .own,
        "/bin/ps for the memory of the staged tool, by the number of that child"⟩,
      ⟨`CadView.Cad.MeasureParent, `CadView.Cad.Measure.exchange, .inner,
        "env -i starts the staged tool only under the live session guard"⟩,
      ⟨`CadView.Cad.MeasureParent, `CadView.Cad.Measure.run, .own,
        "the verified helper from the host lease, on one bound recipe over capped pipes"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.sysSpawn, .primitive,
        "the binding of posix_spawnp (c/ideil_spawn.c)"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.spawnUngated, .primitive,
        "the wrapper every child starts through"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.runUngated, .primitive, "spawn, drain and a time limit"⟩,
      ⟨`Ideil.Rt.Pty, `Ideil.Rt.sysPtySpawn, .primitive,
        "the binding of the pseudo-terminal's fork (c/ideil_pty.c)"⟩,
      ⟨`Ideil.Rt.Pty, `Ideil.Rt.Pty.spawnUngated, .primitive,
        "the terminal panel's child, on a pty"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.startGuard, .own,
        "/bin/sleep, the stopped leader of a build's group"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.descendants, .own, "/usr/bin/pgrep over IDEiL's own children"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.descendants?, .own,
        "/usr/bin/pgrep over IDEiL's own children"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.stopTree, .own, "/usr/bin/pgrep over IDEiL's own children"⟩,
      ⟨`Ideil.Rt.Proc, `Ideil.Rt.Proc.psSample, .own, "/bin/ps of a child's memory"⟩,
      ⟨`Ideil.Engine.CadPrepared, `Ideil.Engine.CadPrepared.runningPrograms?, .own,
        "/bin/ps of the paths of the programs that run"⟩,
      ⟨`Ideil.Engine.External, `Ideil.Engine.External.sampleRss, .own,
        "/bin/ps of the servers' memory"⟩,
      ⟨`Ideil.Engine.Supervised, `Ideil.Engine.Supervised.defaultHardMb, .own,
        "/usr/sbin/sysctl hw.memsize"⟩,
      ⟨`Ideil.Project.CodeSite, `Ideil.Project.CodeSite.startOf?, .own,
        "/bin/ps of the generation lock's holder"⟩,
      ⟨`Ideil.Project.Viewer, `Ideil.Project.Viewer.available, .own, "/bin/launchctl managername"⟩,
      ⟨`Ideil.Project.Viewer, `Ideil.Project.Viewer.launch, .own,
        "IDEiL's own viewer, a served site's URL"⟩,
      ⟨`Ideil.Project.BuildVerify, `Ideil.Project.BuildVerify.verifySignature, .own,
        "/usr/bin/codesign on IDEiL's own bundle"⟩,
      ⟨`Ideil.Project.Library, `Ideil.Project.Library.runGit, .inner,
        "git of a fetch in the folder its caller names"⟩,
      ⟨`Ideil.Project.Library, `Ideil.Project.Library.ownGit, .inner,
        "a short git call in the folder its caller names"⟩,
      ⟨`Ideil.Project.Library, `Ideil.Project.Library.guardedGit, .inner,
        "a git call of a fetch with IDEiL's guards, in the folder its caller names"⟩,
      ⟨`Ideil.Project.Library, `Ideil.Project.Library.fetchInto, .inner,
        "a book's fetch into a partial folder of the Library folder its caller names"⟩,
      ⟨`Ideil.Project.Library, `Ideil.Project.Library.fetch, .own,
        "git on a source of IDEiL's catalogue, in the Library folder of this process (never a \
        folder the user opened)"⟩,
      ⟨`Ideil.Kernel.Verify, `Ideil.Kernel.Verify.runWithTimeout, .inner,
        "a program its caller names, with a time limit; its one caller is runChecker"⟩,
      ⟨`Ideil.Kernel.Verify, `Ideil.Kernel.Verify.runChecker, .own,
        "a private copy of the checker program of IDEiL's toolchain, made from the bytes compared \
        with the ones the build recorded (stageChecker), on an export IDEiL wrote and read back"⟩,
      ⟨`Ideil.UI.App.Terminal, `Ideil.UI.spawnTermPty, .user,
        "the user's shell, started outside a restricted folder (termStart)"⟩,
      ⟨`Ideil.UI.App.Files, `Ideil.UI.openUrl, .user,
        "/usr/bin/open on a URL the scheme policy passed"⟩,
      ⟨`Ideil.Project.Tree, `Ideil.Project.Tree.trashWith, .user,
        "/usr/bin/trash on a path the user deletes"⟩,
      ⟨`Ideil.Kernel.BuildHash, `Ideil.Kernel.BuildHash.sha256Files, .build,
        "shasum of the toolchain's runtime libraries and checker programs while IDEiL itself \
        compiles (readPins, readCheckerPins); never at run time"⟩,
      ⟨`Ideil.Project.AutoBlueprintCore, `Ideil.Project.AutoBlueprintCore.scriptMain, .worker,
        "the extraction worker's entry under a project's own toolchain (`lean --run`): Lean's own \
        `findSysroot`, which asks `lean --print-prefix` when `LEAN_SYSROOT` is unset"⟩] },
  { name := "load", what := "loads native code into this process", permit := true
    prims := #[`Lean.loadDynlib, `Lean.loadPlugin, `Lean.Dynlib.load, `Lean.Plugin.ofFilePath]
    syms := #["lean_dynlib_load", "lean_dynlib_get", "lean_dynlib_symbol_run_as_init",
      "lean_load_dynlib", "lean_load_plugin"]
    allow := #[
      ⟨`CadEntry, `main, .worker,
        "standalone Lake command or no-build setup started under the project permit"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.run, .inner,
        "enter the pinned Lake CLI with the selected workspace adapter"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.dispatch, .inner,
        "load the selected Lake configuration"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.runBuild, .inner,
        "resolve plugins for the module setup"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.lint, .inner,
        "load plugins of modules under lint"⟩,
      ⟨`CadEntry, `prepare, .noEffect,
        "decode plugin paths in the setup snapshot without loading them"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.setupImports, .inner,
        "the plugins handed to Lean's import of a file's header; called by mkProcessor"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.mkProcessor, .inner,
        "the built-in engine's processor; only Embedded.create, which takes the permit, makes one"⟩,
      ⟨`Ideil.Project.AutoBlueprintCore, `Ideil.Project.AutoBlueprintCore.extract, .inner,
        "the extraction's import of a project's modules; in IDEiL only the engine program's \
        handler calls it, which takes the permit"⟩,
      ⟨`Ideil.Project.AutoBlueprintCore, `Ideil.Project.AutoBlueprintCore.scriptMain, .worker,
        "the extraction worker's entry under a project's own toolchain (`lean --run`), started \
        behind a blueprint permit"⟩] },
  { name := "import", what := "imports compiled modules or runs their initializers", permit := true
    prims := #[`Lean.importModules, `Lean.importModulesCore, `Lean.withImportModules,
      `Lean.readModuleData, `Lean.readModuleDataParts, `Lean.enableInitializersExecution,
      `Lean.runInit]
    syms := #["lean_run_mod_init_core", "lean_run_init", "lean_run_init_attrs",
      "lean_read_module_data", "lean_read_module_data_parts"]
    allow := #[
      ⟨`CadEntry, `main, .worker,
        "standalone Lake command or no-build setup started under the project permit"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.run, .inner,
        "enter the pinned Lake CLI with the selected workspace adapter"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.dispatch, .inner,
        "import the Lake configuration"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.runBuild, .inner,
        "load modules of a shake or lint target"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.lint, .inner,
        "import the package to lint"⟩,
      ⟨`CadEntry.Imports, `CadEntry.Imports.compiledImports, .noEffect,
        "reads the import names of one compiled file on the search path; no initializer runs"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.initProcess, .noEffect,
        "switches initializer execution on once per process; it imports nothing"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.moduleImports, .inner,
        "reads the import names of one compiled module under the engine permit"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.pluginImports, .inner,
        "follows compiled imports under the engine permit before header initialization"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.setupImports, .inner,
        "initializers on for the import of a file's header; called by mkProcessor"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.mkProcessor, .inner,
        "the built-in engine's processor; only Embedded.create, which takes the permit, makes one"⟩,
      ⟨`Ideil.Project.AutoBlueprintCore, `Ideil.Project.AutoBlueprintCore.extract, .inner,
        "the extraction's import of a project's modules; in IDEiL only the engine program's \
        handler calls it, which takes the permit"⟩,
      ⟨`Ideil.Project.AutoBlueprintCore, `Ideil.Project.AutoBlueprintCore.scriptMain, .worker,
        "the extraction worker's entry under a project's own toolchain (`lean --run`), started \
        behind a blueprint permit"⟩] },
  { name := "elab", what := "elaborates Lean text", permit := true
    prims := #[`Lean.Elab.runFrontend, `Lean.Elab.IO.processCommands,
      `Lean.Elab.IO.processCommandsIncrementally, `Lean.Elab.Frontend.processCommand,
      `Lean.Elab.Frontend.processCommands, `Lean.Elab.process, `Lean.Language.Lean.process,
      `Lean.Elab.Command.elabCommand, `Lean.Elab.Command.elabCommandTopLevel,
      `Lean.Elab.Command.elabDeclaration, `Lean.Elab.Term.elabTerm,
      `Lean.Elab.Term.elabTermEnsuringType, `Lean.Elab.Term.elabTermAndSynthesize,
      `Lean.Elab.Term.elabType, `Lean.Elab.Term.evalTerm, `Lean.Elab.Term.runTactic,
      `Lean.Elab.runTactic, `Lean.Elab.Tactic.evalTactic, `Lean.Elab.Tactic.evalTacticAt,
      `Lean.Elab.Tactic.run, `Lean.Elab.Tactic.elabTerm, `Lean.Elab.Tactic.runTermElab,
      `Lean.Elab.processHeader, `Lean.Elab.processHeaderCore, `Lean.addAndCompile,
      `Lean.compileDecl, `Lean.compileDecls, `Lean.Server.FileWorker.workerMain,
      `Lean.Server.Watchdog.watchdogMain]
    syms := #[]
    allow := #[
      ⟨`CadEntry, `main, .worker,
        "standalone Lake command or no-build setup started under the project permit"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.run, .inner,
        "enter the pinned Lake CLI with the selected workspace adapter"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.dispatch, .inner,
        "elaborate the project configuration"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.runBuild, .inner,
        "let Lake set up the configuration file"⟩,
      ⟨`CadView.Cad.Link, `CadView.Cad.initFn, .worker,
        "the theorem link attribute in the compiler or a permitted engine"⟩,
      ⟨`CadView.Cad.Dispatch, `CadView.Cad.addSolidDecl, .worker,
        "the compiler or a permitted engine compiles the candidate, part or angle"⟩,
      ⟨`CadView.Cad.Dispatch, `CadView.Cad.runCad, .worker,
        "the compiler or a permitted engine elaborates the argument of #cad"⟩,
      ⟨`CadView.Cad.Write, `CadView.Cad.Write.write, .worker,
        "the entry point that a permitted engine evaluates for the edits of a feature"⟩,
      ⟨`CadView.Cad.Write, `CadView.Cad.Write.answer, .inner,
        "the edits for one request of the editor, tried before they are given"⟩,
      ⟨`CadView.Cad.Write, `CadView.Cad.Write.insert, .inner,
        "the text of a new feature, tried in a copy of the environment"⟩,
      ⟨`CadView.Cad.Write, `CadView.Cad.Write.change, .inner,
        "a feature with other values, tried in a copy of the environment"⟩,
      ⟨`CadView.Cad.Write, `CadView.Cad.Write.rewrite, .inner,
        "a feature written anew for another operation, tried in a copy of the environment"⟩,
      ⟨`CadView.Cad.Write, `CadView.Cad.Write.rename, .inner,
        "the commands of scope above a feature that gets another name"⟩,
      ⟨`CadView.Cad.Write, `CadView.Cad.Write.delete, .inner,
        "the commands of scope above the features that used a deleted one"⟩,
      ⟨`CadView.Cad.Write, `CadView.Cad.Write.suppress, .inner,
        "the commands of scope above a feature that is switched off or on"⟩,
      ⟨`CadView.Cad.Write, `CadView.Cad.Write.insertSketch, .inner,
        "the text of a new sketch, tried in a copy of the environment"⟩,
      ⟨`CadView.Cad.Write, `CadView.Cad.Write.changeSketch, .inner,
        "the plane of a sketch, tried in a copy of the environment"⟩,
      ⟨`CadView.Cad.Write, `CadView.Cad.Write.reconnect, .inner,
        "a feature that gets another input, tried in a copy of the environment"⟩,
      ⟨`CadView.Cad.Write, `CadView.Cad.Write.scopeAt, .inner,
        "the commands of scope of the document above a place (open, namespace, section, end, \
        variable, universe, set_option)"⟩,
      ⟨`CadView.Cad.Write, `CadView.Cad.Write.stateBefore, .inner,
        "the commands of scope of the document above a trial"⟩,
      ⟨`CadView.Cad.Write, `CadView.Cad.Write.trial, .inner,
        "the text that is to be written, in a copy of the environment that is dropped"⟩,
      ⟨`CadView.Cad.Write, `CadView.Cad.Write.tryChanged, .inner,
        "one definition with its changed text, in a copy that is dropped"⟩,
      ⟨`CadView.Cad.Write, `CadView.Cad.Write.tryEdits, .inner,
        "one definition with its changed text, in a copy that is dropped"⟩,
      ⟨`CadView.Cad.Write, `CadView.Cad.Write.step, .inner,
        "one command of the document after a change, in a copy that is dropped"⟩,
      ⟨`CadView.Cad.Write, `CadView.Cad.Write.meansTheSame, .inner,
        "the commands of the document that a change reaches, in a copy that is dropped; `#cad` \
        is left out and `#eval` only has its term looked at"⟩,
      ⟨`CadView.Cad.Source, `CadView.Cad.Source.copyAll, .inner,
        "compiles the noted copies of a solid's definitions, in an environment that is dropped"⟩,
      ⟨`CadView.Cad.Source, `CadView.Cad.Source.linksOf, .inner,
        "the links from the faces of one solid to the source, from its noted copy"⟩,
      ⟨`CadView.Cad.Source, `CadView.Cad.Source.links, .worker,
        "the entry point that a permitted engine evaluates for the links of a scene's faces"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.mkProcessor, .inner,
        "the built-in engine's processor; only Embedded.create, which takes the permit, makes one"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.startRun, .inner,
        "elaborates the document an engine was given; a field of the engine Embedded.create \
        returns"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.elabAux, .inner,
        "the `#eval` display's helper commands, in the state after a command of the document"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.interpEval, .inner,
        "the `#eval` display: one term in the state after a command of the document"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.interpDiags, .inner,
        "the `#eval` display's messages for a finished run"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.docDiagnostics, .inner,
        "the messages of a finished run of the document, with the `#eval` display"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.evalScratch, .inner,
        "the Scratchpad's commands after the document's last command; a field of the engine"⟩,
      ⟨`Ideil.Engine.Embedded.CodeActions, `Ideil.Engine.Embedded.runExactAt, .inner,
        "`exact?` at a goal of a snapshot"⟩,
      ⟨`Ideil.Engine.Embedded.CodeActions, `Ideil.Engine.Embedded.exactActionsAt, .inner,
        "the `exact?` code actions at a position"⟩,
      ⟨`Ideil.Engine.Embedded.CodeActions, `Ideil.Engine.Embedded.codeActionsAt, .inner,
        "the code actions at a position; a field of the engine"⟩] },
  { name := "eval", what := "evaluates a constant of an environment", permit := true
    prims := #[`Lean.Environment.evalConst, `Lean.Environment.evalConstCheck, `Lean.evalConst,
      `Lean.evalConstCheck, `Lean.Meta.evalExpr, `Lean.Meta.evalExpr']
    syms := #["lean_eval_const", "lean_eval_main"]
    allow := #[
      ⟨`CadEntry, `main, .worker,
        "standalone Lake command or no-build setup started under the project permit"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.run, .inner,
        "enter the pinned Lake CLI with the selected workspace adapter"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.dispatch, .inner,
        "evaluate the Lean project configuration"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.runBuild, .inner,
        "run Lake lint on the requested targets"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.lint, .inner,
        "evaluate deferred checks in the package"⟩,
      ⟨`CadView.Cad.Dispatch, `CadView.Cad.elabCadWith, .worker,
        "format Lean diagnostics in the compiler or a permitted engine"⟩,
      ⟨`CadView.Cad.Dispatch, `CadView.Cad.evalBodiesUnsafe, .inner,
        "the compiled body of the evaluator of a part of several bodies"⟩,
      ⟨`CadView.Cad.Dispatch, `CadView.Cad.evalBodies, .worker,
        "a recorded part of several bodies in the compiler or a permitted engine"⟩,
      ⟨`CadView.Cad.Feature, `CadView.Cad.Feature.draft?, .inner,
        "the docstring of a definition, which Lean renders with its own evaluator"⟩,
      ⟨`CadView.Cad.Feature, `CadView.Cad.Feature.read, .inner,
        "the features of the document with their docstrings"⟩,
      ⟨`CadView.Cad.Feature, `CadView.Cad.Feature.list, .worker,
        "the entry point that a permitted engine evaluates for the features of a document"⟩,
      ⟨`CadView.Cad.Shown, `CadView.Cad.showerUnsafe, .inner,
        "the compiled body of the reader of a library's function for terms that are no solids"⟩,
      ⟨`CadView.Cad.Shown, `CadView.Cad.shower, .worker,
        "a library's function for terms that are no solids, in the compiler or a permitted engine"⟩,
      ⟨`CadView.Cad.Dispatch, `CadView.Cad.evalWithUnsafe, .inner,
        "the compiled body of the command's candidate and scene evaluator"⟩,
      ⟨`CadView.Cad.Dispatch, `CadView.Cad.evalWith, .worker,
        "a recorded solid in the compiler or a permitted engine, for a candidate or a scene"⟩,
      ⟨`CadView.Cad.Dispatch, `CadView.Cad.evalLoftUnsafe, .inner,
        "the compiled body of the evaluator of a loft"⟩,
      ⟨`CadView.Cad.Dispatch, `CadView.Cad.evalLoft, .worker,
        "a recorded loft in the compiler or a permitted engine, for its bounds or a scene"⟩,
      ⟨`CadView.Cad.Dispatch, `CadView.Cad.evalBuiltUnsafe, .inner,
        "the compiled body of the evaluator of a loft with solids"⟩,
      ⟨`CadView.Cad.Dispatch, `CadView.Cad.evalBuilt, .worker,
        "a recorded loft with solids in the compiler or a permitted engine"⟩,
      ⟨`CadView.Cad.Dispatch, `CadView.Cad.evalRecipeUnsafe, .inner,
        "the compiled body of the evaluator of a loft's arguments"⟩,
      ⟨`CadView.Cad.Dispatch, `CadView.Cad.evalRecipe, .worker,
        "the arguments of a loft in the compiler or a permitted engine"⟩,
      ⟨`CadView.Cad.Dispatch, `CadView.Cad.evalMarkUnsafe, .inner,
        "the compiled body of the candidate angle evaluator"⟩,
      ⟨`CadView.Cad.Dispatch, `CadView.Cad.evalMark, .worker,
        "a candidate angle in the compiler or a permitted engine"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.goalsAt, .inner,
        "the goals at a position, pretty-printed (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.tacticGoals, .inner,
        "the tactic goals at a position, pretty-printed (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.termGoal, .inner,
        "the term goal at a position, pretty-printed (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.CodeActions, `Ideil.Engine.Embedded.codeActionsAt, .inner,
        "the code actions of Lean's server for a position (reads a snapshot of the built-in \
        engine)"⟩,
      ⟨`Ideil.Engine.Embedded.CodeActions, `Ideil.Engine.Embedded.exactActionsAt, .inner,
        "the `exact?` code actions at a position (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.CodeActions, `Ideil.Engine.Embedded.runExactAt, .inner,
        "`exact?` at a goal of a snapshot (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.Completion, `Ideil.Engine.Embedded.completionsAt, .inner,
        "the completions of Lean's server at a position (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.GoalHover, `Ideil.Engine.Embedded.goalPartHover, .inner,
        "the hover of a part of a goal (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.GoalHover, `Ideil.Engine.Embedded.hoverGoalTerm, .inner,
        "the hover of a term of a goal (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.GoalHover, `Ideil.Engine.Embedded.hoverInExpr, .inner,
        "the docstring and type of a constant in a goal (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.Goals, `Ideil.Engine.Embedded.goalToPlain, .inner,
        "a goal as text (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.Goals, `Ideil.Engine.Embedded.goalsStructuredAt, .inner,
        "the goals at a position with their hypotheses (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.Goals, `Ideil.Engine.Embedded.ppAt, .inner,
        "an expression pretty-printed in a snapshot's context (reads a snapshot of the built-in \
        engine)"⟩,
      ⟨`Ideil.Engine.Embedded.Goals, `Ideil.Engine.Embedded.ppLetValue, .inner,
        "a `let` value pretty-printed (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.Goals, `Ideil.Engine.Embedded.tacticGoalsStructured, .inner,
        "the tactic goals with their hypotheses (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.Goals, `Ideil.Engine.Embedded.termGoalStructured, .inner,
        "the term goal with its hypotheses (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.Requests, `Ideil.Engine.Embedded.hoverAt, .inner,
        "the hover of Lean's server at a position (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.Spans, `Ideil.Engine.Embedded.ppExprSpans, .inner,
        "an expression pretty-printed with its coloured spans (reads a snapshot of the built-in \
        engine)"⟩,
      ⟨`Ideil.Engine.Embedded.Status, `Ideil.Engine.Embedded.auditDecls, .inner,
        "the axioms and types of a finished file's declarations, pretty-printed (reads a snapshot \
        of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.Status, `Ideil.Engine.Embedded.auditOf, .inner,
        "the axioms and types of a finished run's declarations, pretty-printed (reads a snapshot \
        of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.Status, `Ideil.Engine.Embedded.auditOfEnv, .inner,
        "the axioms and types of an environment's own declarations, pretty-printed (an \
        environment of a run of the built-in engine)"⟩,
      ⟨`Ideil.Project.AutoBlueprintCore, `Ideil.Project.AutoBlueprintCore.signatureOf, .inner,
        "a declaration's signature, pretty-printed in the imported environment of the extraction"⟩,
      ⟨`Ideil.Project.AutoBlueprintCore, `Ideil.Project.AutoBlueprintCore.hoversOf, .inner,
        "the docstrings of the constants a statement names, in the extraction's environment"⟩,
      ⟨`Ideil.Project.AutoBlueprintCore, `Ideil.Project.AutoBlueprintCore.nodeOf, .inner,
        "one declaration's node of the extraction"⟩,
      ⟨`Ideil.Project.AutoBlueprintCore, `Ideil.Project.AutoBlueprintCore.extractFrom, .inner,
        "the extraction over an imported environment"⟩,
      ⟨`Ideil.Project.AutoBlueprintCore, `Ideil.Project.AutoBlueprintCore.extract, .inner,
        "the extraction's import of a project's modules; in IDEiL only the engine program's \
        handler calls it, which takes the permit"⟩,
      ⟨`Ideil.Project.AutoBlueprintCore, `Ideil.Project.AutoBlueprintCore.scriptMain, .worker,
        "the extraction worker's entry under a project's own toolchain (`lean --run`), started \
        behind a blueprint permit"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.evalScratch, .inner,
        "the Scratchpad's messages, pretty-printed (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.headerAgain, .inner,
        "a header's messages for a new text, pretty-printed (reads a snapshot of the built-in \
        engine)"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.reportTree, .inner,
        "a run's messages as they arrive, pretty-printed (reads a snapshot of the built-in \
        engine)"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.startRun, .inner,
        "the messages of the document an engine was given, pretty-printed (reads a snapshot of \
        the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.docDiagnostics, .inner,
        "the messages of a finished run of the document, pretty-printed (reads a snapshot of the \
        built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded, `Ideil.Engine.Embedded.judgeDoc, .inner,
        "what the re-check of a finished run judges and leaves out (reads a snapshot of the \
        built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.Status, `Ideil.Engine.Embedded.convertMessages, .inner,
        "Lean's messages as IDEiL's diagnostics, pretty-printed (reads a snapshot of the built-in \
        engine)"⟩,
      ⟨`Ideil.Engine.Embedded.Status, `Ideil.Engine.Embedded.treeDiags, .inner,
        "the diagnostics of a snapshot tree (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.Status, `Ideil.Engine.Embedded.computeCmd, .inner,
        "one command's declarations and diagnostics (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.Status, `Ideil.Engine.Embedded.declsOfDoc, .inner,
        "a document's declarations with their state (reads a snapshot of the built-in engine)"⟩,
      ⟨`Ideil.Engine.Embedded.Status, `Ideil.Engine.Embedded.declStatus, .inner,
        "the state of every declaration of a document (reads a snapshot of the built-in \
        engine)"⟩,
      ⟨`Ideil.Engine.Embedded.Status, `Ideil.Engine.Embedded.scopeOf, .inner,
        "what the re-check judges of a document and what it leaves out (reads a snapshot of the \
        built-in engine)"⟩,
      ⟨`Ideil.Engine.CadAnswer, `Ideil.Engine.CadAnswer.evalEntryUnsafe, .engine,
        "an entry point of CadView.Cad.View, checked to be declared there with the type IDEiL \
        states, in the environment of a CAD worker's document (a worker started behind a \
        permit)"⟩] },
  { name := "read", what := "opens a file", permit := false
    prims := #[``IO.FS.Handle.mk]
    syms := #["lean_io_prim_handle_mk", "ideil_sys_open", "ideil_sys_open_excl",
      "ideil_sys_open_in_place"]
    cuts := #[``IO.FS.writeFile, ``IO.FS.writeBinFile]
    allow := #[
      ⟨`CadEntry, `main, .worker,
        "standalone Lake command or no-build setup started under the project permit"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.run, .inner,
        "enter the pinned Lake CLI with the selected workspace adapter"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.dispatch, .inner,
        "read the workspace of the requested command"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.runBuild, .inner,
        "read the files of the requested build"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.lint, .inner,
        "read lint exceptions of the package"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.targets, .inner,
        "write Lake build output records"⟩,
      ⟨`CadEntry, `compiler, .write, "the private launch record locked through compiler exit"⟩,
      ⟨`CadEntry, `prepare, .ownRules,
        "ModuleSetup.load on the private copy of a setup read by readControl, at most 16 MiB"⟩,
      ⟨`CadStartup, `acquire, .ownRules,
        "at most 256 bytes of the private launch record for the compiler PID"⟩,
      ⟨`Ideil.Engine.CadPrepared, `Ideil.Engine.CadPrepared.hold?, .ownRules,
        "a shared lock on the folder of the app's own private Lake, from which nothing is read"⟩,
      ⟨`Ideil.Engine.CadPrepared, `Ideil.Engine.CadPrepared.removeUnheld, .ownRules,
        "an exclusive lock on the same folder before it is removed; nothing is read"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.sysOpen, .primitive, "the binding of open(2) (c/ideil_sys.c)"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.Fd.openRead, .primitive, "the wrapper of a blocking read open"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.Fd.openNoFollow, .inner, "the open readControl reads through"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.Fd.openUser, .inner, "the open readUser reads through"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.Fd.openWrite, .write,
        "a write open (create, truncate or append)"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.Fd.openPrivate, .write,
        "a write open (mode 0600, never through a link)"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.readControl, .bounded,
        "the bounded reader of small control files: a regular file, never through a link, opened \
        without blocking, a size cap"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.readUser, .bounded,
        "the bounded reader of every file the user opens: a regular file, opened without \
        blocking, a size cap"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.spawnUngated, .own,
        "/dev/null for a child's standard input; the test build's record of starts (appended)"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.sysOpenExcl, .primitive,
        "the binding of an exclusive create (c/ideil_save.c)"⟩,
      ⟨`Ideil.Rt.CheckedWrite, `Ideil.Rt.IO.sysOpenInPlace, .primitive,
        "the binding of an open for writing in place (c/ideil_save.c)"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.writeDurable, .write,
        "a temporary file of its own created exclusively (mode 0600) and written"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.flushDirOf, .write,
        "the folder opened to flush its entries to the disk; nothing is read"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.createExclusive, .write,
        "an empty file created exclusively (the Explorer's New File); nothing is read"⟩,
      ⟨`Ideil.Rt.CheckedWrite, `Ideil.Rt.IO.createAtName, .write,
        "a save's exclusive create of the user's file, on a volume without an exclusive rename; \
        nothing is read"⟩,
      ⟨`Ideil.Kernel.Verify, `Ideil.Kernel.Verify.censusOf, .ownRules,
        "the export IDEiL wrote for the second checker, a regular file by its descriptor, opened \
        without blocking, read in pieces of 1 MiB up to a size cap"⟩,
      ⟨`Ideil.Project.Serve, `Ideil.Project.Serve.readSpan, .ownRules,
        "the site server: a span of a file at the real path that `respond` checked is inside a \
        served root, read in pieces of 64 KiB up to the bytes asked"⟩,
      ⟨`Ideil.Project.Serve, `Ideil.Project.Serve.openInside, .ownRules,
        "the site server: the file of an answer at the real path that `respond` checked is inside \
        a served root, opened once without following a final link, and the path of the open \
        descriptor checked inside a served root; its size, page head and body come from it"⟩,
      ⟨`Ideil.Rt.CheckedWrite, `Ideil.Rt.IO.openBeside, .write,
        "a save's new text beside the file, created exclusively (mode 0600); nothing is read"⟩,
      ⟨`Ideil.Rt.CheckedWrite, `Ideil.Rt.IO.writeInPlace, .write,
        "a save's open of the user's file for writing in place, checked by its descriptor; \
        nothing is read"⟩,
      ⟨`Ideil.Project.Setup, `Ideil.Project.tryLakeStart, .noEffect,
        "the directory or regular lakefile opened only to lock it, nothing read"⟩,
      ⟨`Ideil.Project.CodeSite, `Ideil.Project.CodeSite.withGenerationLock, .write,
        "an append open of IDEiL's own lock file"⟩,
      ⟨`Ideil.Project.Recovery, `Ideil.Project.Recovery.withIdLock, .noEffect,
        "a read open of IDEiL's own lock file beside the computer's id, only to hold its flock: \
        made exclusively first, used only when it is a plain file, nothing read"⟩,
      ⟨`IdeilGui.Native, `IdeilGui.Native.backend, .test,
        "a window shot the same process just wrote (test hook)"⟩,
      ⟨`IdeilGui.Shot, `IdeilGui.Shot.overlay, .test,
        "a window shot and a web page's snapshot the same process just wrote, drawn one into the \
        other (test hook)"⟩,
      ⟨`IdeilGui.Probe, `IdeilGui.Probe.probe, .test,
        "the test build's probe of a file it names (test hook)"⟩,
      ⟨`IdeilGui.Script, `IdeilGui.Script.fromEnv, .test,
        "the test build's script file (test hook)"⟩,
      ⟨`EngineMain, `run, .user, "a file named on ideil-engine's command line"⟩,
      ⟨`EngineMain, `runKernel, .user, "a file named on ideil-engine's command line"⟩,
      ⟨`EngineMain, `watch, .user,
        "the two files named on ideil-engine's command line (a test tool's mode)"⟩,
      ⟨`EngineTestMain, `cadSession, .user,
        "the document named on ideil-engine-hooks' command line (the test mode --cad-session)"⟩,
      ⟨`EngineTestMain, `cadStep, .user,
        "a document named by a step on ideil-engine-hooks' command line (the test mode \
        --cad-session)"⟩,
      ⟨`Ideil.Project.AutoBlueprintCore, `Ideil.Project.AutoBlueprintCore.scriptMain, .worker,
        "the request file IDEiL wrote for its extraction worker, read by that worker"⟩,
      ⟨`LeAnTeX.Backend.Fonts, `LeAnTeX.Backend.FontSet.load, .inner,
        "LeAnTeX: a font set read from files; nothing in IDEiL calls it (its fonts are compiled \
        in)"⟩,
      ⟨`LeAnTeX.TeXMath.Files, `LeAnTeX.TeXMath.readTfmDirs, .inner,
        "LeAnTeX: font metric files; nothing in IDEiL calls it"⟩,
      ⟨`LeAnTeX.Text.NewComputerModern, `LeAnTeX.Text.readFontFiles, .inner,
        "LeAnTeX: its text font read from a file; nothing in IDEiL calls it"⟩,
      ⟨`LeAnTeX.Text.NewComputerModern, `LeAnTeX.Text.loadNewComputerModern, .inner,
        "LeAnTeX: its text font read from a file; nothing in IDEiL calls it"⟩,
      ⟨`LeAnTeX.Backend.Setup, `LeAnTeX.Backend.Fonts.load, .inner,
        "LeAnTeX: the fonts of a backend read from files; nothing in IDEiL calls it"⟩,
      ⟨`LeAnTeX.Backend.Render, `LeAnTeX.Backend.readSource, .inner,
        "LeAnTeX: the source file of its command-line programs, refused past a size before it \
        is read; nothing in IDEiL calls it"⟩,
      ⟨`Ideil.Project.AutoBlueprintCore, `Ideil.Project.AutoBlueprintCore.occurrencesOf, .ownRules,
        "the `.ilean` files beside the modules the extraction imported, read by Lean's own loader \
        in the extraction's process (behind the permit)"⟩,
      ⟨`Ideil.Project.Recovery, `Ideil.Project.Recovery.stampOf, .own,
        "the system's time zone rules (Std.Time reads /etc/localtime), for a recovery copy's time \
        stamp"⟩] },
  { name := "list", what := "lists a folder", permit := false
    prims := #[``System.FilePath.readDir]
    syms := #["lean_io_read_dir", "ideil_sys_list_dir", "ideil_sys_list_dir_max"]
    allow := #[
      ⟨`CadEntry, `main, .worker,
        "standalone Lake command or no-build setup started under the project permit"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.run, .inner,
        "enter the pinned Lake CLI with the selected workspace adapter"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.dispatch, .inner,
        "enumerate files in Lake commands such as clean"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.runBuild, .inner,
        "survey the temporary output of samply"⟩,
      ⟨`CadEntry.Driver, `CadEntry.Driver.listed, .ownRules,
        "the modules of a library as its globs in the Lake configuration name them, by Lake's own \
        listing"⟩,
      ⟨`CadEntry.Imports, `CadEntry.Imports.closedRoots?, .flat,
        "listDirMax on the library folders of the toolchain and the installation"⟩,
      ⟨`CadEntry, `publish, .ownRules,
        "listDirMax on this Lake invocation's private folder, refusing more than 128 records"⟩,
      ⟨`Ideil.Engine.CadInstall, `Ideil.Engine.CadInstall.Layout.verifyModules, .ownRules,
        "listDirMax on each fixed installation folder with the compiled module count as bound"⟩,
      ⟨`Ideil.Engine.CadPrepared, `Ideil.Engine.CadPrepared.clean, .flat,
        "listDirMax on the app's own cache folder of private Lakes: only a real folder with the \
        exact name of one is removed (removeAll)"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.sysListDir, .primitive,
        "the binding of opendir and readdir for one folder (c/ideil_sys.c)"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.sysListDirMax, .primitive,
        "the binding of opendir and readdir for at most a given number of one folder's names \
        (c/ideil_sys.c)"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.listDir, .primitive, "the sorted names of one folder"⟩,
      ⟨`Ideil.Rt.IO, `Ideil.Rt.IO.listDirMax, .primitive,
        "at most a given number of one folder's names, sorted"⟩,
      ⟨`Ideil.Project.Tree, `Ideil.Project.Tree.walkWith, .bounded,
        "the one tree walk: link cycles end, nothing outside the root, no .git, bounded in files, \
        entries looked at and depth"⟩,
      ⟨`Ideil.Project.Tree, `Ideil.Project.Tree.listEntries, .flat,
        "the Explorer's listing of one expanded folder"⟩,
      ⟨`Ideil.Project.Bundled, `Ideil.Project.Bundled.holdsSource, .flat,
        "listDirMax with 2 on the folder of a module root in a package: whether it holds more than \
        the Finder's own file"⟩,
      ⟨`Ideil.UI.Launch, `Ideil.UI.Launch.cleanStale, .flat,
        "stale per-process files in $TMPDIR, removed by name"⟩,
      ⟨`Ideil.Project.Recovery, `Ideil.Project.Recovery.idStepLocked, .flat,
        "the names in the folder of the computer's id, to remove what killed writes of the id \
        left (`isIdLeftover`), under the id's lock"⟩,
      ⟨`Ideil.Project.CadWorker, `Ideil.Project.CadWorker.sweep, .ownRules,
        "one listing of the folder of the CAD files (IDEiL's own cache folder), never recursive: \
        each folder named <pid>-<8 hex digits> whose process is gone is removed (removeAll)"⟩,
      ⟨`Ideil.Kernel.Verify, `Ideil.Kernel.Verify.removeCheckDirs, .ownRules,
        "one listing of the temporary folder, never recursive: each real folder named \
        ideil-check-<pid>-<time>-<count> whose process is gone, or was ended by the quit, is \
        removed (removeAll)"⟩,
      ⟨`Ideil.Project.BlueprintAnchors, `Ideil.Project.BlueprintAnchors.resolveSource, .flat,
        "a source file in the root's folders, then in each .lake/packages folder"⟩,
      ⟨`Ideil.Project.BlueprintCache, `Ideil.Project.BlueprintCache.findGenerator, .flat,
        "the generator among the root's .lean files"⟩,
      ⟨`Ideil.Project.BlueprintCache, `Ideil.Project.BlueprintCache.statsInputs, .flat,
        "the README, licence and comparator.json at the root (the walk itself: walkWith)"⟩,
      ⟨`Ideil.Project.ComparatorLayout, `Ideil.Project.ComparatorLayout.challenges, .flat,
        "the names in the project's real folder Comparator/, at most twice the 64 challenges the \
        generator accepts, links not followed"⟩,
      ⟨`Ideil.Project.Library, `Ideil.Project.Library.sizeOf, .ownRules,
        "a downloaded book's disk use: by lstat, never follows a link, depth 64, and counts its \
        .git on purpose"⟩,
      ⟨`Ideil.Project.Library, `Ideil.Project.Library.sweepPartials, .flat,
        "the Library folder's own partial folders, by their exact name pattern"⟩,
      ⟨`Ideil.Project.Recovery, `Ideil.Project.Recovery.scan, .flat,
        "the recovery copies in IDEiL's own recovery folder"⟩,
      ⟨`Ideil.Project.Recovery, `Ideil.Project.Recovery.loadFor, .flat,
        "the recovery copies' names in IDEiL's own recovery folder and in the folders of its \
        instances that ended, filtered by root"⟩,
      ⟨`Ideil.Project.Recovery, `Ideil.Project.Recovery.copyFolders, .flat,
        "the instances' folders in IDEiL's own recovery folder, real folders by their exact name \
        pattern, links not followed"⟩,
      ⟨`Ideil.Project.Recovery, `Ideil.Project.Recovery.oddFolders, .flat,
        "the folders of IDEiL's own recovery folder whose names are no instance's, one level, for \
        the names of the copies they hold; links not followed"⟩,
      ⟨`Ideil.Project.Recovery, `Ideil.Project.Recovery.releaseOwn, .flat,
        "this instance's own folder in the recovery folder, to remove it when it keeps no copy"⟩,
      ⟨`Ideil.Project.Ilean, `Ideil.Project.Ilean.packages, .flat,
        "the folders of .lake/packages (a package folder may be a link)"⟩,
      ⟨`Ideil.Project.Workspace, `Ideil.Project.texFilesIn, .flat,
        "a LaTeX blueprint's .tex files and one level of folders, links not followed"⟩,
      ⟨`Ideil.Project.ConfigDir, `Ideil.Project.ConfigDir.sweepTemps, .flat,
        "the names beside a settings file, for its writes' temporary files"⟩,
      ⟨`Ideil.Project.ElanToolchain, `Ideil.Project.ElanToolchain.installedIn, .flat,
        "the toolchains installed under elan's home"⟩,
      ⟨`Ideil.Project.BuildVerify, `Ideil.Project.BuildVerify.walk, .ownRules,
        "the app bundle IDEiL built, by lstat: every link and odd entry is reported (not skipped) \
        for Verify This Build, bounded by maxFiles entries looked at and maxWalkDepth"⟩,
      ⟨`Ideil.Engine.SrcPath, `Ideil.Engine.SrcPath.workspaceFallback, .flat,
        "the package folders of .lake/packages"⟩,
      ⟨`LeAnTeX.TeXMath.Files, `LeAnTeX.TeXMath.texLiveTfmDirs, .inner,
        "LeAnTeX: the font folders of a TeX installation; nothing in IDEiL calls it"⟩] },
  { name := "mint", what := "makes or installs a permit outside the trust decision", permit := false
    direct := true
    prims := #[`Ideil.Rt.Permit.ofInvocation, `Ideil.Rt.Permit.installTrustDecision, ``unsafeCast,
      ``sorryAx, ``lcProof, ``lcAny, ``lcUnreachable, `Ideil.Project.Trust.override]
    ctorsOf := #[`Ideil.Rt.Permit]
    syms := #[]
    allow := #[
      ⟨`Ideil.Rt.Permit, `Ideil.Rt.Permit, .own,
        "the structure's generated declarations (recursor, projections): they take a permit \
        apart, none makes one"⟩,
      ⟨`Ideil.Rt.Permit, `Ideil.Rt.Permit.ask, .own,
        "the one way to a permit: it asks the installed trust decision"⟩,
      ⟨`Ideil.Rt.Permit, `Ideil.Rt.Permit.withEnd, .own,
        "takes a permit and gives the same one with a question that can only end it earlier"⟩,
      ⟨`Ideil.Rt.Permit, `Ideil.Rt.Permit.installTrustDecision, .primitive, "its definition"⟩,
      ⟨`Ideil.Rt.Permit, `Ideil.Rt.Permit.ofInvocation, .primitive, "its definition"⟩,
      ⟨`Ideil.Project.Trust, `Ideil.Project.Trust.override, .primitive,
        "the trust mode a unit test sets for its own process; nothing in the product writes it"⟩,
      ⟨`Ideil.Project.Trust, `Ideil.Project.Trust.mode, .noEffect,
        "reads the override before the store"⟩,
      ⟨`Ideil.Project.Trust, `Ideil.Project.Trust.sessionOnly, .noEffect,
        "reads the override"⟩,
      ⟨`Ideil.Project.Trust, `Ideil.Project.Trust.initFn, .own,
        "the one installation: the module's `initialize`, which installs `Trust.decide`"⟩,
      ⟨`EngineMain, `cliPermit, .own, "a file named on ideil-engine's command line"⟩,
      ⟨`EngineMain, `serve, .own, "a worker started by a supervisor that held the permit"⟩] },
  { name := "hole", what := "reads the test build's one-gate-open switch", permit := false
    direct := true
    prims := #[`Ideil.Rt.TestHooks.holeOpen]
    syms := #[]
    allow := #[
      ⟨`Ideil.Rt.TestHooks, `Ideil.Rt.TestHooks.holeOpen, .primitive, "its definition"⟩,
      ⟨`Ideil.Project.Trust, `Ideil.Project.Trust.lets, .test,
        "engine, lake, git, blueprint: the one function every start-deciding check asks"⟩,
      ⟨`Ideil.Project.Ilean, `Ideil.Project.Ilean.insideRoot, .test,
        "symbols: the symbol index stays inside the folder"⟩,
      ⟨`Ideil.Project.CodeSiteStatements, `Ideil.Project.CodeSiteStatements.texFilesRead, .test,
        "tex: TeX files inside the blueprint"⟩,
      ⟨`Ideil.UI.App.Files, `Ideil.UI.imageVerdict, .test,
        "image: the manifest, a regular file in the folder"⟩] },
  { name := "verdict"
    what := "writes what an engine says of a document, or makes the board the tabs' marks are \
      derived from"
    permit := false
    direct := true
    prims := #[`Ideil.UI.Board.ofRows, `Ideil.UI.EngineBridge.Guard.wrap,
      `Ideil.UI.EngineBridge.Guard.say, `Ideil.UI.EngineBridge.Guard.qualify]
    ctorsOf := #[`Ideil.UI.Board, `Ideil.UI.EngineBridge.Guard]
    syms := #[]
    -- (taking a record or a board apart is reading it)
    cuts := #[`Ideil.UI.Board.rec, `Ideil.UI.EngineBridge.Guard.rec]
    allow := #[
      ⟨`Ideil.UI.EngineReport, `Ideil.UI.Board.ofRows, .primitive, "its definition"⟩,
      ⟨`Ideil.UI.EngineReport, `Ideil.UI.Board, .inner,
        "the structure's own auxiliary constructor"⟩,
      ⟨`Ideil.UI.EngineBridge.Guard, `Ideil.UI.EngineBridge.Guard, .inner,
        "the structure's own auxiliary constructor"⟩,
      ⟨`Ideil.UI.EngineReport, `Ideil.UI.Board.empty, .noEffect,
        "the board with no row: nothing is said of any document"⟩,
      ⟨`Ideil.UI.EngineBridge.Guard, `Ideil.UI.EngineBridge.Guard.touch, .inner,
        "a change of a record inside its own module: the serial and the counter move with it"⟩,
      ⟨`Ideil.UI.EngineBridge.Guard, `Ideil.UI.EngineBridge.Guard.wrap, .primitive,
        "its definition"⟩,
      ⟨`Ideil.UI.EngineBridge.Guard, `Ideil.UI.EngineBridge.Guard.say, .primitive,
        "its definition"⟩,
      ⟨`Ideil.UI.EngineBridge.Guard, `Ideil.UI.EngineBridge.Guard.qualify, .primitive,
        "its definition"⟩,
      ⟨`Ideil.UI.EngineBridge.Poll, `Ideil.UI.EngineBridge.publish, .verdict,
        "the one place the editor's board is made: from the engines' records, each held against \
          its engine; a statement its engine no longer stands behind is taken back in the record"⟩,
      ⟨`Ideil.UI.EngineBridge.Poll, `Ideil.UI.EngineBridge.poll, .verdict,
        "the status step: what the followed document's engine says, recorded only while \
          nothing was handed to it since its status was read; another run of the engine, or a \
          path that leads to another file, takes back what it said"⟩,
      ⟨`Ideil.UI.EngineBridge.Poll, `Ideil.UI.EngineBridge.takeInputs, .verdict,
        "takes a statement back: the engine gave no answer, or the inputs or the project's \
          settings behind it changed"⟩,
      ⟨`Ideil.UI.EngineBridge.Ops, `Ideil.UI.EngineBridge.openOp, .verdict,
        "the one place an engine is created: wrapped with its record before it is kept or used"⟩,
      ⟨`Ideil.UI.Scene.Build, `Ideil.UI.Scene.Build.said, .verdict,
        "a scene's sample board (the Color Theme tab's previews, the recorded frames): a state \
          of its own that no engine checks and no open document is in"⟩] }]

/-- The `@[extern]` bindings of symbols no object of `c/` defines: declaration, symbol, why. -/
def externAllow : Array (Name × String × String) := #[]

/-- The `@[export]` declarations: declaration, symbol, why C may call it. -/
def exportAllow : Array (Name × String × String) := #[]

/-- The declarations outside `Ideil.Project.Recovery` that refer to a recovery function and change a
path by themselves (`RecoveryRule`): module, declaration, why the path that they change is not the
recovery code's to change. -/
def recoveryAllow : Array (Name × Name × String) := #[
  (`Ideil.UI.App.Jobs, `Ideil.UI.runJob,
    "the shell's job dispatcher: its changes are the Explorer's (rename, move to the Trash, \
    delete for good) of the files that the user selects, any file, those under the settings \
    folder's `recover/` too when the user opens that folder as a project: the user's own action \
    on files; its recovery functions only read copies (`readRecovery`)")]

/-- The axioms in modules linked into the product: declaration and why it is there. -/
def axiomAllow : Array (Name × String) := #[]

/-- The sensitive imports of the C objects, each with its reason. -/
def cSites : Array CEntry := #[
  ⟨"ideil_spawn.o", "_posix_spawnp",
    "the one start of a child: `ideil_sys_spawn`, with the descriptors named"⟩,
  ⟨"ideil_spawn.o", "_open",
    "`/dev/null`, a fixed path, as descriptor 0 of a CAD worker once its protocol's pipes are \
    moved away from its children (`ideil_sys_protocol_fds`)"⟩,
  ⟨"ideil_pty.o", "_fork", "the terminal panel's child on a pseudo-terminal: `ideil_pty_spawn`"⟩,
  ⟨"ideil_pty.o", "_execve", "the terminal panel's child on a pseudo-terminal: `ideil_pty_spawn`"⟩,
  ⟨"ideil_pty.o", "_open", "the pseudo-terminal's other end"⟩,
  ⟨"ideil_engine_rt.o", "_dlopen",
    "the shared-runtime launcher: the toolchain's runtime and IDEiL's engine library, by the \
    absolute paths its supervisor passes; the launcher's own start is behind a permit"⟩,
  ⟨"ideil_engine_rt.o", "_dlsym",
    "the shared-runtime launcher: the engine library's entry, a fixed name"⟩,
  ⟨"ideil_sys.o", "_open", "`ideil_sys_open`, the C side of `sysOpen`"⟩,
  ⟨"ideil_save.o", "_open",
    "`ideil_sys_open_excl` and `ideil_sys_open_in_place` (the opens of a checked save, for \
    writing); `ideil_fd_copy_meta` reads the old file's ACL and extended attributes, not its text"⟩,
  ⟨"ideil_sys.o", "_opendir", "`ideil_sys_list_dir`: one folder's names"⟩,
  ⟨"ideil_sys.o", "_readdir", "`ideil_sys_list_dir`: one folder's names"⟩,
  ⟨"ideil_rmtree.o", "_open",
    "the folder to remove, opened as a directory and never through a link"⟩,
  ⟨"ideil_rmtree.o", "_openat",
    "a folder below it, opened as a directory and never through a link"⟩,
  ⟨"ideil_rmtree.o", "_fdopendir",
    "`removeAll`: the entries to unlink, relative to open folder descriptors, at most 100 levels"⟩,
  ⟨"ideil_rmtree.o", "_readdir", "`removeAll`: the entries to unlink"⟩,
  ⟨"ideil_recdir.o", "_openat",
    "the recovery folder and this instance's folder in it, opened as directories and never \
    through a link (`ideil_dir_hold`); a copy created exclusively (`ideil_at_open_excl`) and a \
    copy read back (`ideil_at_read`) relative to the held folder, never through a link; the same \
    for the folder of the CAD worker's files, and a file of it read by its hash \
    (`Ideil.Project.CadWorker`)"⟩,
  ⟨"ideil_errlog.o", "_open",
    "a write open of IDEiL's own error log (new file, mode 0600, no link) and its folder for a \
    flush"⟩,
  ⟨"ideil_term.o", "_open", "a write open of the terminal editor's crash text"⟩,
  ⟨"ideil_rtcheck.o", "_open", "the app bundle's and the shared runtime's own files, hashed"⟩,
  ⟨"ideil_gui_image.o", "_open",
    "an image tab's picture: opened without blocking, a regular file, at most 64 MiB"⟩,
  ⟨"ideil_gui_ct.o", "_CTFontManagerCreateFontDescriptorsFromURL",
    "the editor and icon font files IDEiL chose (the system's, the bundle's)"⟩,
  ⟨"ideil_gui_inject.o", "_fopen",
    "the test build's injection file (a test object, not linked into the product)"⟩,
  ⟨"ideil_gui_wheelinj.o", "_fopen",
    "the test build's injection file (a test object, not linked into the product)"⟩,
  ⟨"ideil_gui_bg.o", "_NSSelectorFromString",
    "the test build's never-active instance: two fixed AppKit selectors it replaces (a test \
    object, not linked into the product)"⟩,
  ⟨"ideil_native_inject_ime.o", "_class_getInstanceMethod",
    "the native view's test input: NSResponder's interpretKeyEvents:, inherited by the view, which \
    a scripted key replaces (a test object, linked into ideil-native-test only)"⟩,
  ⟨"ideil_native_inject_ime.o", "_class_addMethod",
    "the native view's test input: a scripted interpretKeyEvents: added to the view's class, over \
    NSResponder's, inherited by the view (a test object, linked into ideil-native-test only)"⟩,
  ⟨"ideil_native_activewatch.o", "_OBJC_CLASS_$_NSWorkspace",
    "the native test program's activation watch: it reads which app is frontmost and observes \
    activations, and starts nothing (a test object, linked into ideil-native-test only)"⟩,
  ⟨"ideil_gui_bg.o", "_class_getInstanceMethod",
    "the test build's never-active instance (a test object, not linked into the product)"⟩,
  ⟨"ideil_gui_bg.o", "_class_getClassMethod",
    "the test build's never-active instance: its private pasteboard (a test object, not linked \
    into the product)"⟩,
  ⟨"ideil_gui_bg.o", "_method_setImplementation",
    "the test build's never-active instance (a test object, not linked into the product)"⟩,
  ⟨"ideil_gui_menu.o", "_NSSelectorFromString",
    "a menu item's standard action, from IDEiL's own menu table (a name ending in a colon, such \
    as `copy:`)"⟩,
  ⟨"ideil_gui_webview3.o", "_NSSelectorFromString",
    "the page's edit keys: one of six fixed selectors (`copy:`, `paste:`, `cut:`, `selectAll:`, \
    `undo:`, `redo:`)"⟩,
  ⟨"ideil_gui_webview4.o", "_objc_msgSend$setValue:forKey:",
    "the web host view's own `holes` property, a fixed key"⟩,
  ⟨"ideil_gui_webview5.o", "_NSSelectorFromString",
    "whether a navigation answers one fixed property name"⟩,
  ⟨"ideil_gui_webview5.o", "_objc_msgSend$valueForKey:",
    "a navigation's user-gesture property, a fixed key; absent means no"⟩]

/-- The flagged texts in the C objects' string constants, each with its reason. -/
def cStrings : Array CEntry := #[]

/-- The IDEiL definitions written to state a property of what runs, which no shipped program
runs itself (`LeanTests/Reach/Theorems.lean`), each with what it states. -/
def specificationDefs : Array (String × String) := #[
  ("Ideil.Edit.Indent.opensBlock",
    "sliceOpensBlock on a whole line: the editor runs sliceOpensBlock; Enter's theorems state \
    their block condition with it"),
  ("Ideil.Edit.Indent.newlineIndent",
    "the indent Enter gives, as indentAfter computes it: Enter's theorems state the new line's \
    indent with it"),
  ("Ideil.Project.Ignore.globNameRef",
    "the plain backtracking matcher globName is proved equal to"),
  ("Ideil.UI.Backup.valid",
    "what a well-formed recovery copy is: the decoder's theorem says what it reads back is one"),
  ("Ideil.UI.RowScroll.pos",
    "a row and an offset as points: the inverse ofPos's theorems are stated with"),
  ("Ideil.UI.SplitView.minimumSize",
    "the sum of the views' minimums: the layout's size theorems are stated with it"),
  ("Ideil.UI.SplitView.maximumSize",
    "the sum of the views' maximums: the layout's size theorems are stated with it"),
  ("Ideil.Core.SaveStep.writes",
    "whether a save step writes: the save decision's theorem states which steps write with it"),
  -- definitions made in `proofs/` (`ProofsCheck.subjectsOf` lists them): predicates, formulas of
  -- what the C layer packs, and reference readers, never a copy of a product function
  ("IdeilProofs.Core.Buffer.Valid",
    "the buffer's invariant (a line at least, the cursor where it was set): the edits' theorems \
    say each keeps it"),
  ("IdeilProofs.Core.LineDiff.Valid",
    "what a correct diff of two line arrays is: the diff's and the undo history's theorems are \
    stated with it"),
  ("IdeilProofs.Core.Undo.Bounded",
    "the undo history's size bound: the history's theorems say each step keeps it"),
  ("IdeilProofs.Gui.Atlas.Overlaps",
    "two rectangles that share a texel: the packer's theorem says the page's rectangles never do"),
  ("IdeilProofs.Gui.Atlas.Inside",
    "a rectangle inside an atlas page: the packer's theorem says each one it places is"),
  ("IdeilProofs.Gui.Atlas.Holds",
    "the packer's invariant (each rectangle above the current shelf or left of its free column): \
    the packer's theorem says each placement keeps it"),
  ("IdeilProofs.Gui.Keys.keyWord",
    "a key event's word as the C layer's on_key packs it, as a formula: the decoder, which runs, \
    is proved to read it back"),
  ("IdeilProofs.Gui.Keys.charWord",
    "a character event's word as the C layer packs it, as a formula: the decoder, which runs, is \
    proved to read it back"),
  ("IdeilProofs.Gui.Mouse.header",
    "a mouse event's header word as the C layer packs it, as a formula: the decoder, which runs, \
    is proved to read it back"),
  ("IdeilProofs.Gui.Ndof.Bits.pack",
    "the reference word with arbitrary bits on both sides of the controller field that bits reads"),
  ("IdeilGui.Compose.eraseWord",
    "the input method's erase message as the native view's text input packs it (bits 31 and 29 \
    and a count), as a formula: the decoder, which runs, is proved to read it back"),
  ("IdeilProofs.Gui.Compose.markMsg",
    "an input method's composition message as the native view's text input packs it, as a \
    formula: the decoder, which runs, is proved to read it back"),
  ("IdeilProofs.Project.Serve.wellEncoded",
    "what a percent-encoded path segment is: encodeSegment's theorem says its output is one"),
  ("IdeilProofs.Project.Serve.servedRoots",
    "the folders a site serves files from: the server's theorem says every read is inside one"),
  ("IdeilProofs.Project.Serve.traceFS",
    "a file system for the proofs that logs every read: the server's own respond runs against \
    it, so its theorems hold for any file system"),
  ("IdeilProofs.UI.Layout.SplitView.InLimits",
    "a view within its minimum and maximum: the layout's theorems say every view is"),
  ("IdeilProofs.UI.Layout.SplitView.Starts",
    "the split views the app starts from: the layout's theorems hold from each"),
  ("IdeilProofs.UI.Layout.SplitView.Proportioned",
    "a proportion saved for every view, not all 0: proportionalOf's theorem says it builds one"),
  ("IdeilProofs.UI.RunBlueprintFresh.jsLit",
    "a JavaScript string literal read as JavaScript reads it: jsStr's theorem says its output \
    reads back as the string"),
  ("IdeilProofs.UI.ThemeRecipe.inkStyle",
    "the style setInk stores, as an expression: setInk_eq proves setInk is setOverride with it"),
  ("IdeilProofs.UI.WebPolicy.Bounded",
    "the web gate's bound on recent opens: the gate's theorems say each step keeps it"),
  ("IdeilProofs.Term.Encode.Clean",
    "a character that is not ESC and not a C1 control: the paste's theorems say every character \
    of its text is one"),
  ("IdeilProofs.Term.Encode.CleanBracketed",
    "a character that is no C0 control but a tab and the line ends, not DEL and not a C1 \
    control: the paste's theorems say every character of a bracketed paste's text is one"),
  ("IdeilProofs.Term.Encode.IsControl",
    "a C0 control, DEL or a C1 control: the paste's theorems say a text without one is sent as \
    it is")]

/-- The theorems of `proofs/` about an IDEiL definition that no shipped program runs
(`LeanTests/Reach/Theorems.lean`), each with why it is kept. -/
def theoremsNotRun : Array (String × String) := #[
  ("IdeilProofs.Core.Document.clean",
    "Baseline.dirty is the comparison written out on the whole text, for the statement; a tab \
    keeps the same answer in FileState.dirty, which FileState.comparison states against the \
    text"),
  ("IdeilProofs.Core.Document.edit",
    "Same is the stated equality of two sequences of line ends, whatever their representation, \
    which no program needs to compute; the edits of line ends that the theorem is about are \
    what an edit, an undo and a redo run"),
  ("IdeilProofs.Core.Document.repair",
    "Layout.repair, the explicit repair of lines that would read back as other lines, which the \
    editor does not offer yet: a save of such lines stops with a message"),
  ("IdeilProofs.Core.Document.saved_baseline",
    "Document.saved, the record of a save with one sequence of line ends: a model that the \
    tests use. The programs save with EditorDoc.publish, which SavedTab.savedText is about"),
  ("IdeilProofs.Core.Document.saved_unsaved",
    "Document.saved, the record of a save with one sequence of line ends: a model that the \
    tests use. The programs save with EditorDoc.publish, which SavedTab.savedText is about"),
  ("IdeilProofs.Core.Document.write",
    "Baseline.afterWrite is the rule of the saved text after a write, written for the \
    statement; a tab follows it in FileState.acknowledge, which FileState.acknowledged is \
    about"),
  ("IdeilProofs.Core.FileState.acknowledged",
    "Valid is the stated invariant of the comparison (its cached fields describe the live \
    layout against a fresh read of the saved bytes), which no program needs to compute; the \
    operation that the theorem is about is what a tab runs"),
  ("IdeilProofs.Core.FileState.comparison",
    "Valid is the stated invariant of the comparison (its cached fields describe the live \
    layout against a fresh read of the saved bytes), which no program needs to compute; the \
    operation that the theorem is about is what a tab runs"),
  ("IdeilProofs.Core.FileState.line",
    "Valid is the stated invariant of the comparison (its cached fields describe the live \
    layout against a fresh read of the saved bytes), which no program needs to compute; the \
    operation that the theorem is about is what a tab runs"),
  ("IdeilProofs.Core.FileState.loadValid",
    "Valid is the stated invariant of the comparison (its cached fields describe the live \
    layout against a fresh read of the saved bytes), which no program needs to compute; the \
    operation that the theorem is about is what a tab runs"),
  ("IdeilProofs.Core.FileState.preference",
    "Valid is the stated invariant of the comparison (its cached fields describe the live \
    layout against a fresh read of the saved bytes), which no program needs to compute; the \
    operation that the theorem is about is what a tab runs"),
  ("IdeilProofs.Core.FileState.rebuildValid",
    "Valid is the stated invariant of the comparison (its cached fields describe the live \
    layout against a fresh read of the saved bytes), which no program needs to compute; the \
    operation that the theorem is about is what a tab runs"),
  ("IdeilProofs.Core.SavedTab.savedText",
    "reference is the independent account of the reads and writes that the statement compares a \
    tab with, and Valid the stated invariant of its comparison; SavedTab.step, which the \
    theorem is about, is what a tab runs"),
  ("IdeilProofs.Core.Separators.transaction",
    "Same is the stated equality of two sequences of line ends, whatever their representation, \
    which no program needs to compute; the edits of line ends that the theorem is about are \
    what an edit, an undo and a redo run"),
  ("IdeilProofs.ExportDecode.zipLaw",
    "The proof reader modelBytes extracts the stored model entry and compares its bytes \
    with the entire model part produced by the CAD writer."),
  ("IdeilProofs.ExportDecode.declared",
    "The proof reader readDeclarations checks the generated model for one-based object \
    identifiers paired with the normalized names in input order."),
  ("IdeilProofs.ExportDecode.threeMfLaw",
    "The proof reader readThreeMf recovers the ordered names after the CAD writer replaces \
    characters excluded by its XML policy."),
  ("IdeilProofs.ExportDecode.threeMf_names",
    "The proof reader readThreeMf recovers names verbatim when no character requires \
    replacement, including names that need XML escaping."),
  ("IdeilProofs.ExportDecode.read_example",
    "The proof reader readThreeMf recovers two distinct names from a successful archive, \
    witnessing the success premise of the name theorem."),
  ("IdeilProofs.ExportDecode.buildLaw",
    "The proof readers readDeclarations and modelBytes tie each declared identifier to \
    the complete ordered build suffix of the generated model."),
  ("IdeilProofs.ExportDecode.stlLaw",
    "The proof reader readStl recovers normal and vertex bits in facet order whenever \
    the count fits in the 32-bit field."),
  ("IdeilProofs.ExportDecode.stl_example",
    "The proof reader readStl checks a nonempty stream of four oriented facets, \
    witnessing the count premise of the binary STL theorem."),
  ("IdeilProofs.ExportReadBack.readBack",
    "Proof readers check the files from the CAD printing command for joined and separate \
    output, recovering 3MF names and references or STL facets when the count fits."),
  ("IdeilProofs.Project.Serve.respond_reads_inside",
    "Reply.file? names, for the statement, the file whose span an answer's body sends; the server \
    reads the same body field by its own match in sendReply. respond and fileAnswer, which the \
    theorem is about, are what the server runs"),
  ("IdeilProofs.Term.Screen.fillDefaults_eq",
    "fillDefaultsPlain, written in proofs/, fills each cell by itself: the statement compares \
    Screen.fillDefaults, which the views run and which shares the objects of equal cells, with it"),
  ("IdeilProofs.Term.Screen.rowDiff_eq",
    "rowDiffPlain, written in proofs/, compares each cell with the cell at its place: the \
    statement compares Screen.rowDiff, which Screen.diff runs for the terminal and the GUI, with \
    it"),
  ("IdeilProofs.UI.State.Layout.rowsWithin_eq",
    "rowsWithinPlain, written in proofs/, looks at every row: the statement compares rowsWithin, \
    which State.outlineFit? runs and which stops at the first row that does not fit, with it"),
  ("IdeilProofs.UI.Wheel.wheelRun_total",
    "a run of wheel events through the reducer's steps (WheelState.accept, then take), folded by \
    wheelRun, a fold written in proofs/: the reducer's loop is not stated. The steps themselves \
    run, and take_total states the per-event account about them"),
  ("IdeilProofs.Gui.Lower.lowerChrome_balanced",
    "balanced is the stated property (the depth of the clip stack after a list), which no program \
    needs to compute; lowerChrome, which the theorem is about, is what Store.frame runs"),
  ("IdeilProofs.Gui.Lower.parts_balanced",
    "parts and Parts.prims state the frame that Store.frame sends: the same lowerChrome, \
    lowerTiles, lowerDecos, lowerImages and lowerCursor in the same order, which Store.frame \
    encodes part by part and joins as bytes so that an unchanged part is taken from its cache \
    (frame_bytes states that the joined bytes are those of parts); balanced is the stated \
    property"),
  ("IdeilProofs.Gui.Lower.valid_empty",
    "Valid is the stated invariant of the store's caches (each kept value is the bytes of the \
    part its key names), which no program needs to compute; the store operations it is about are \
    what the GUI's backend runs"),
  ("IdeilProofs.Gui.Lower.frame_valid",
    "Valid is the stated invariant of the store's caches (each kept value is the bytes of the \
    part its key names), which no program needs to compute; the store operations it is about are \
    what the GUI's backend runs"),
  ("IdeilProofs.Gui.Lower.valid_of_gen_lt",
    "Valid is the stated invariant of the store's caches (each kept value is the bytes of the \
    part its key names), which no program needs to compute; the store operations it is about are \
    what the GUI's backend runs"),
  ("IdeilProofs.Gui.Caches.valid_of_change",
    "Valid is the stated invariant of the store's caches (each kept value is the bytes of the \
    part its key names), which no program needs to compute; the operations of the caches' state \
    it is used with are what the GUI's backend runs"),
  ("IdeilProofs.Gui.Caches.valid_of_run",
    "Valid is the stated invariant of the store's caches (each kept value is the bytes of the \
    part its key names), which no program needs to compute; run, the interpreter of the caches' \
    operations that it is about, is what the GUI's backend runs"),
  ("IdeilProofs.Gui.Caches.valid_of_runGet",
    "Valid is the stated invariant of the store's caches (each kept value is the bytes of the \
    part its key names), which no program needs to compute; runGet, the interpreter of the \
    caches' operations that it is about, is what the GUI's backend runs"),
  ("IdeilProofs.Gui.Lower.push_valid",
    "Valid is the stated invariant of the store's caches (each kept value is the bytes of the \
    part its key names), which no program needs to compute; the store operations it is about are \
    what the GUI's backend runs"),
  ("IdeilProofs.Gui.Lower.chromeClear_valid",
    "Valid is the stated invariant of the store's caches (each kept value is the bytes of the \
    part its key names), which no program needs to compute; the store operations it is about are \
    what the GUI's backend runs"),
  ("IdeilProofs.Gui.Lower.deco_valid",
    "Valid is the stated invariant of the store's caches (each kept value is the bytes of the \
    part its key names), which no program needs to compute; the store operations it is about are \
    what the GUI's backend runs"),
  ("IdeilProofs.Gui.Lower.decoClear_valid",
    "Valid is the stated invariant of the store's caches (each kept value is the bytes of the \
    part its key names), which no program needs to compute; the store operations it is about are \
    what the GUI's backend runs"),
  ("IdeilProofs.Gui.Lower.setImages_valid",
    "Valid is the stated invariant of the store's caches (each kept value is the bytes of the \
    part its key names), which no program needs to compute; the store operations it is about are \
    what the GUI's backend runs"),
  ("IdeilProofs.Gui.Lower.valid_of_layers",
    "Valid is the stated invariant of the store's caches (each kept value is the bytes of the \
    part its key names), which no program needs to compute; the store operations it is about are \
    what the GUI's backend runs"),
  ("IdeilProofs.Gui.Lower.drawn_valid",
    "Valid is the stated invariant of the store's caches (each kept value is the bytes of the \
    part its key names), which no program needs to compute; the store operations it is about are \
    what the GUI's backend runs"),
  ("IdeilProofs.Gui.Lower.frame_bytes",
    "Store.frame is what the GUI's backend sends each frame; Store.parts and Parts.prims state \
    the frame it must equal (the parts lowered from the current layers), and Valid is the stated \
    invariant of the caches it holds"),
  ("IdeilProofs.Gui.Lower.frame_balanced",
    "Store.frame is what the GUI's backend sends; balanced is the stated property and Valid the \
    stated invariant of its caches, which no program needs to compute"),
  ("IdeilProofs.Gui.Prim.balanced_append",
    "a lemma about the stated property balanced (the depth of the clip stack), which no program \
    needs to compute"),
  ("IdeilProofs.Gui.Prim.decode_encode",
    "decode is the Lean reading of the bytes that encode (run by Store.frame) writes; the \
    product's reader is the C bridge, so the Lean decoder runs in the tests only"),
  ("IdeilProofs.Gui.Prim.encode_data",
    "Prim.bytes is the spec of the bytes; encode, which the theorem is about, is what Store.frame \
    runs"),
  ("IdeilProofs.Gui.Pass3D.decode_encode",
    "Pass3D.decode is the Lean reading of the bytes that Pass3D.encode writes for the 3D pass; the \
    product's reader is the C bridge, so the Lean decoder runs in the tests only, and no view of \
    the shipped programs draws through the 3D pass, so the encoder runs in the tests only too"),
  ("IdeilProofs.Gui.Pass3D.encode_data",
    "Pass3D.Cmd.bytes is the spec of the bytes; Pass3D.encode, which the theorem is about, is what \
    the 3D pass's commands are sent as, and no view of the shipped programs draws through the 3D \
    pass, so it runs in the tests only"),
  ("IdeilProofs.Gui.Pass3D.fits_example",
    "Pass3D.Cmd.Fits is the stated hypothesis of decode_encode, which no program needs to compute; \
    the example shows that it can be met"),
  ("IdeilProofs.Gui.Pass3D.run_draw_done",
    "Pass3D.Model is the model of the checks that the C side makes, with which the stub backend of \
    the tests answers; the theorem says that it accepts a well-formed draw"),
  ("IdeilProofs.Gui.Pass3D.span_le_of_run_draw_done",
    "Pass3D.Model is the model of the checks that the C side makes, with which the stub backend of \
    the tests answers; the theorem says that no span of a draw it accepts passes the mesh")]

end LeanTests.Reach
