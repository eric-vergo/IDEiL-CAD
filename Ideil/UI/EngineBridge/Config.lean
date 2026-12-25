/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Project.Engines
import Ideil.Project.BundledReach
import Ideil.Project.Trust
import Ideil.UI.KeyMap

/-!
# Engine kind, configuration and guards

Which engine a tab gets, and how the engine is created:

* `EngineKind` (embedded, external, supervised);
* the `Config` of the bridge;
* the guards that move a file to a different engine (`#eval`, the import limit of the embedded
  engine, a foreign toolchain: `guardEngine`, `kindFor`);
* `createEngine`;
* `realOr`, the path resolution that the build and navigation answers share.

Each engine starts in `createEngine`, so that is where workspace trust is applied to the engine
(`engineAllowed`). In restricted mode, it throws `Trust.refusal .engine` before anything runs. The
document hooks (`onOpen`, `onDocSwitched`) ask the same question first. Thus a restricted tab shows
that it has no engine, and it does not fail.

This is the bottom of the `EngineBridge` modules: it uses none of the others.

## Implementation notes

The guards exist because the embedded engine runs in the process of the editor itself:

* a runaway `#eval` cannot be stopped there;
* imported environments are never freed;
* the process can import only the `.olean`s of its own toolchain.

The supervised engine runs the same code in a worker process that a restart replaces, so only the
toolchain guard applies to it.

## References

* `docs/design/engine-worker.md`, `docs/design/engine-worker.md`, `docs/design/engine-worker.md`:
  the guards.
-/

namespace Ideil.UI

open Ideil.Core

/-- Which engine serves a tab. -/
inductive EngineKind where
  /-- Lean's frontend in the editor's own process (`Engine.Embedded`). -/
  | embedded
  /-- `lean --server` of the project's toolchain, over LSP (`Engine.External`). -/
  | external
  /-- The embedded engine in an `ideil-engine --serve` worker (`Engine.Supervised`), the
  default of both shells. -/
  | supervised
deriving BEq, Inhabited, Repr

namespace EngineKind

/-- The kind's name, as `IDEIL_ENGINE` and the engine label spell it. -/
def name : EngineKind → String
  | .embedded => "embedded"
  | .external => "external"
  | .supervised => "supervised"

/-- The kind named `s` (`EngineKind.name`'s inverse). -/
def parse? : String → Option EngineKind
  | "embedded" => some .embedded
  | "external" => some .external
  | "supervised" => some .supervised
  | _ => none

end EngineKind

namespace EngineBridge

/-! ## Engine guards -/

/-- True if the line `l` runs `#eval`: a word of its code (`Core.codeWords`, outside a `--`
comment) starts with `#eval`, at the start of the line, after `… in` or glued to what comes before
it (`open Nat in#eval 1`). A line without `#` is not split into words. -/
def lineHasEval (l : String) : Bool :=
  l.contains '#' && (Core.codeWords l).any (·.startsWith "#eval")

/-- True if the line `l` runs `#cad`, the command of the library `CadView` that runs leancad while
the file is checked, in a task that cannot be stopped: a word of its code (`Core.codeWords`,
outside a `--` comment) starts with `#cad`, at the start of the line, after `… in`
(`set_option cad.timeout 60000 in #cad …`) or glued to what comes before or after it
(`/- note -/#cad part`, `#cad@part`). A line without `#` is not split into words. -/
def lineHasCad (l : String) : Bool :=
  l.contains '#' && (Core.codeWords l).any (·.startsWith "#cad")

/-- What works for code that nothing can stop inside the editor: the engine that runs the code of a
file in a process of its own. It names the key of Restart Engine in the terminal (`gui` false) or in
the GUI (`KeyMap.keyName`). -/
def supervisedStops (gui : Bool) : String :=
  s!"the supervised engine (IDEIL_ENGINE=supervised, the default) runs it in a process of its own, \
    which {KeyMap.keyName gui .restartEngine} ends"

/-- The `IDEIL_EVAL_GUARD=warn` message (the default). It names the key of Restart Engine in the
terminal (`gui` false) or in the GUI (`KeyMap.keyName`), and what works (`supervisedStops`). -/
def evalWarnMessage (gui : Bool := false) : String :=
  s!"#eval runs inside the editor; a runaway #eval cannot be stopped by \
    {KeyMap.keyName gui .restartEngine}; {supervisedStops gui}"

/-- The `IDEIL_EVAL_GUARD=warn` message for a file with `#cad` and no `#eval`. It names the key
of Restart Engine in the terminal (`gui` false) or in the GUI (`KeyMap.keyName`), and what works
(`supervisedStops`). -/
def cadWarnMessage (gui : Bool := false) : String :=
  s!"#cad runs leancad inside the editor; a slow #cad goes on after its wait and cannot be stopped \
    by {KeyMap.keyName gui .restartEngine}; {supervisedStops gui}"

/-- The message of Restart Engine when leancad computes inside the editor
(`Engine.EngineStatus.computing` of the embedded engine): a restart does not end that. -/
def cadRestartMessage (gui : Bool := false) : String :=
  s!"Restarting engine; leancad's computation goes on inside the editor and cannot be stopped; \
    {supervisedStops gui}"

/-- The embedded engine can import at most this many headers in one process
(`IDEIL_EMBEDDED_MAX_IMPORTS`, default 4, 0 = no limit). Each header change, tab switch to a
different file and restart imports again, and imported environments are never freed. -/
def maxImports : IO Nat :=
  return ((← IO.getEnv "IDEIL_EMBEDDED_MAX_IMPORTS").bind String.toNat?).getD 4

/-- The message when the embedded engine has imported `n` times, past `maxImports`. -/
def importGuardMessage (n : Nat) : String :=
  s!"Imports loaded {n} times (memory is not freed): \
    using the external engine (IDEIL_EMBEDDED_MAX_IMPORTS)"

/-- The reason a tab cannot start its engine. An installed foreign server can run without
the toolchain of IDEiL. A loose file or a fallback outside a project needs that toolchain. -/
def toolchainRefusal? (path : System.FilePath) : IO (Option String) := do
  if let some ws ← Project.engineWorkspace? path then return ← Project.noEngineWhy? ws
  let .error why ← Ideil.Rt.findSysroot | return none
  return some (Ideil.Rt.sysrootMissing why)

/--
Engine guards for the embedded and supervised engines, used by the two mains and on each tab switch.
Returns the engine name to use and a message for the message line. The guards are these:

* A project on a different toolchain gets the external engine, without a message here. The bridge
  tells one time for each project what that means (`Engine.External.Limits.banner`).
* The embedded engine past `maxImports` gets the external engine.
* A file with more than `IDEIL_EMBEDDED_MAX_LINES` lines (default 10000, 0 = no limit) opens with
  the external engine.
* A file with a line that runs `#eval` or `#cad` (which runs leancad in a task that cannot be
  stopped; `lineHasEval`, `lineHasCad`) follows `IDEIL_EVAL_GUARD`. With `warn` (default), it stays
  embedded and says so one time. With `external`, it uses the external engine (a deep recursion
  there stops only a `lean` child, and Ctrl-R stops a runaway loop). With `off`, it says nothing.
* The supervised engine gets no warning.

`lines?` is the text of the file as the tab holds it, one entry for each line (the `Buffer.lines` of
a tab). Without it, the file is read from the disk.
-/
def guardEngine (name : String) (path : System.FilePath) (gui : Bool := false)
    (lines? : Option (Array String) := none) : IO (String × String) := do
  if name != "embedded" && name != "supervised" then return (name, "")
  -- a project on another toolchain has oleans this process (and the supervised worker, built
  -- with the same toolchain) cannot import: only the external engine works there; the
  -- workspace is the one of the file's package
  if let some ws ← Project.engineWorkspace? path then
    if ws.foreignToolchain?.isSome then return ("external", "")
  -- the supervised engine imports in its worker and frees that memory on every respawn,
  -- so the import cap is the embedded engine's only
  if name == "embedded" then
    let maxI ← maxImports
    let n ← Ideil.Engine.Embedded.importCount.get
    if maxI > 0 && n ≥ maxI then return ("external", importGuardMessage n)
  -- the tab's own lines when it has them (the file was read and decoded for it already)
  let text ← if lines?.isSome then pure "" else try Ideil.Rt.IO.readFile path catch _ => pure ""
  let maxLines := ((← IO.getEnv "IDEIL_EMBEDDED_MAX_LINES").bind String.toNat?).getD 10000
  -- (counted, not split: a large file is not made into a list of its lines here)
  let lines := match lines? with
    | some ls => ls.size
    | none => Ideil.Core.Buffer.newlines text + 1 - (if text.endsWith "\n" then 1 else 0)
  if maxLines > 0 && lines > maxLines then
    return ("external",
      s!"{lines} lines > IDEIL_EMBEDDED_MAX_LINES={maxLines}: using the external engine")
  let guard := (← IO.getEnv "IDEIL_EVAL_GUARD").getD "warn"
  let anyLine (f : String → Bool) : Bool := match lines? with
    | some ls => ls.any f
    | none => (text.splitOn "\n").any f
  -- one pass over the lines for the usual file, which has neither
  let runsCode := anyLine fun l => lineHasEval l || lineHasCad l
  if guard == "off" || !runsCode then return (name, "")
  let eval := anyLine lineHasEval
  let what := if eval then "#eval" else "#cad"
  if guard == "external" then
    return ("external",
      s!"File has {what}: using the external engine (IDEIL_EVAL_GUARD=off keeps {name})")
  -- a runaway `#eval` or `#cad` in the worker dies with it on Ctrl-R: nothing to warn about
  if name == "supervised" then return (name, "")
  return (name, if eval then evalWarnMessage gui else cadWarnMessage gui)

/-- The bridge's configuration, fixed for the run (from the command line and the environment). -/
structure Config where
  /-- The engine asked for (flag / `IDEIL_ENGINE`). The engine of each tab is this engine after the
  guards (`kindFor`). -/
  kind : EngineKind := .embedded
  /-- The time to wait after the last edit before the text is sent. -/
  debounceMs : Nat := 200
  /-- Delay before the one automatic restart after an external engine failure. -/
  autoRestartDelayMs : Nat := 1000
  /-- When elaboration runs longer than this, its partial diagnostics show. -/
  progressiveAfterMs : Nat := 1000
  /-- The poll interval of the diagnostics when the engine is idle (each tick when it is busy). -/
  idlePollMs : Nat := 500
  /-- How often (ms) IDEiL asks the engine of the followed tab about the build products of the
  workspace's own modules and of its dependencies outside `.lake/packages` that its check imported
  (`Engine.InputsScope.own`). The question is if they are still the ones on disk (`Engine.inputs`).
  The interval grows only when the shortest of the last `inputsCostWindow` rounds of that part
  takes more than one part in `inputsCoreShare` of it, and to at most `inputsCeilingMs`. IDEiL
  also asks about every input one time before the document is reported checked, when a build
  ends, when the window comes back to the front, after a save and when the settings of a project
  change. It compares the settings of the projects at this interval too. -/
  inputsPollMs : Nat := 2000
  /-- Each part of the inputs (`Engine.InputsScope`) is asked about in periodic rounds that take at
  most one part in this many of one core (100: 1 %), up to the ceiling `inputsCeilingMs`, once four
  rounds of the followed document were measured (the first four come every `inputsPollMs`) and
  while they take the same time (rounds that vary take more by the difference). A
  periodic round of a part comes `inputsIntervalMs` after the start of the last one, which
  stretches `inputsPollMs` to this many times T, the shortest of the last `inputsCostWindow`
  periodic rounds of that part (`Shared.ownCosts`, `Shared.pkgCosts`, `leastCost`), and to at most
  `inputsCeilingMs`. The reason: the idle budget of the whole app is 3 % of one core
  (`tests/gui/idle_cpu.sh`). The packages of a file that imports all of Mathlib list about 45 600
  files, and their rounds must not take more than a third of that budget. The part `own` of most
  workspaces is a few thousand files at most, and its rounds stay at `inputsPollMs` while a round
  takes at most 20 ms. A larger part `own` (a Mathlib file opened inside Mathlib: all 45 600 files)
  is stretched in the same way. `0` turns the stretch off. -/
  inputsCoreShare : Nat := 100
  /-- How many of the last periodic rounds of a part give its time T (`leastCost`): the shortest
  of them, and `0` until there are this many. The reason: one round that a busy moment of the
  machine made slow (a build, a collection of the memory) does not stretch the next interval; a
  part whose rounds stay slow (four in a row) is stretched. Four rounds of the part `own` take 8 s
  at the 2 s interval. -/
  inputsCostWindow : Nat := 4
  /-- The longest interval (ms) between two periodic rounds of a part, whatever T is. Past it a part
  takes more than one part in `inputsCoreShare` of one core: one round in this interval, 5 % of
  one core for a round of `inputsAnswerMs`, and more for a longer round (it counts with its whole
  time when its answer comes, `startInputs`). A round longer than this interval is followed by the
  next one when it returns. The reason for
  30 s: twice the interval of the packages of a file that imports all of Mathlib on a machine with
  a moderate load (15 to 19 s), so the 1 % rule decides at such a load; under a heavy load a
  change of an import outside IDEiL is found within 30 s and one round, never later. -/
  inputsCeilingMs : Nat := 30000
  /-- How long (ms) a round of questions about the inputs waits for the answer of an engine. An
  engine that did not answer by then (its worker is stopped, or hangs) counts as unable to say. What
  it said is not confirmed, and it does not delay the answers of the other engines. -/
  inputsAnswerMs : Nat := 1500
  /-- How often (ms) the path of the followed tab is resolved again, whatever occurred. This is how
  long the tab can keep its mark after a link on its path was given a different target. The
  statements of the engines of the other tabs are read again every four of these intervals
  (`hiddenHoldMs`). Such a tab shows no positive mark. A change that the bridge makes itself is
  published at the next poll. -/
  holdMs : Nat := 250
  /-- On-save verified re-check. -/
  checker : Kernel.Verify.Checker := .conLeche
  /-- The verified re-check's time bound, in ms. -/
  checkTimeoutMs : Nat := 30000
  /-- The GUI shell (its key names in the bridge's messages, `KeyMap.keyName`). -/
  gui : Bool := false
  /-- What makes an engine of a kind for a path, instead of the starts of `createEngine` itself
  (`none`: the engines of the product). The gates around it are those of `createEngine` in the two
  cases. This is for a caller that drives the bridge over engines of its own. -/
  spawn? : Option (EngineKind → System.FilePath → IO (Engine.Engine × Project.ProjectInfo)) :=
    none

/-- The engine for a tab on `path`: `cfg.kind` after `guardEngine`, plus its message. `lines?` is
the text of the tab (`guardEngine`). -/
def kindFor (cfg : Config) (path : System.FilePath) (lines? : Option (Array String) := none) :
    IO (EngineKind × String) := do
  let (name, msg) ← guardEngine cfg.kind.name path cfg.gui lines?
  return ((EngineKind.parse? name).getD cfg.kind, msg)

/-- Workspace trust at the start path of the engine: an engine can elaborate the text that the tab
of `path` holds, read at `readAt?` (`Document.readAt`). This is true when none of the places whose
code runs is in restricted mode (`Project.Trust.forText`). These are the root of its Lake workspace,
else the loose file, the place behind a symbolic link in `path`, and the place at which the text was
read. -/
def engineAllowed (path : System.FilePath) (readAt? : Option Ideil.Core.TextOrigin) : IO Bool := do
  return (← Project.Trust.refused? .engine path readAt?).isNone

/-- The trust gate of an engine for the text that the tab of `path` holds, read at `readAt?`. It
gives the proof that workspace trust permits an engine there now (`Project.Trust.permitFor`, which
asks the trust decision of the process), or it throws `Trust.refusal .engine`.

It is asked again before each start of the engine process, each restart and each text that the
engine elaborates. Each time, the path is made canonical again. Thus a trusted folder that is
replaced by a link to an untrusted folder runs nothing from then on. A text that was read in an
untrusted folder does not run either when the link that led there is gone. The starts themselves
take the permit that it returns (`Engine.Supervised.State.gate`, `Engine.External.Config.gate`,
`Engine.Embedded.create`). Thus an engine start without this check does not compile. -/
def engineGate (path : System.FilePath) (readAt? : Option Ideil.Core.TextOrigin) :
    IO (Ideil.Rt.Permit .engine) :=
  Project.Trust.permitFor .engine path path readAt?

/-- A document that an engine holds. -/
structure HeldText where
  /-- The path that the document was opened by. -/
  path : System.FilePath
  /-- Its physical path when it was opened, which is the name that `Engine.closeDoc` gets. -/
  key : String
  /-- The place at which its text was read (`Document.readAt`). -/
  readAt? : Option Ideil.Core.TextOrigin

/-- What the trust gate of one engine is asked about: the project, and each text that the engine
holds, because a start of its process elaborates all of them again. -/
structure HeldTexts where
  /-- The project of the engine, or the loose file that it was made for. Its settings count for each
  text. -/
  base : IO.Ref System.FilePath
  /-- The documents that the engine holds. The last one is the current document. -/
  docs : IO.Ref (Array HeldText)
  /-- The place of the next text, when it was stated (`Engine.Engine.textFrom`). -/
  next : IO.Ref (Option (Option Ideil.Core.TextOrigin))

namespace HeldTexts

/-- The physical path of the document `p`, as `Engine.closeDoc` names it. -/
def keyOf (p : System.FilePath) : IO String := do
  Project.ConfigDir.canonicalPath (← Project.absolutize p)

/-- The gate of a start of the engine process: the project and each text (`engineGate`). -/
def gate (h : HeldTexts) : IO (Ideil.Rt.Permit .engine) := do
  let refusal? : IO (Option String) := do
    for d in ← h.docs.get do
      if let some why ← Project.Trust.refused? .engine d.path d.readAt? then return some why
    return none
  let permit ← engineGate (← h.base.get) none
  if let some why ← refusal? then throw (IO.userError why)
  return permit.withEnd refusal?

/-- The gate of a text of the document `p` that was read at `readAt?`, which the engine elaborates
next. -/
def ask (h : HeldTexts) (p : System.FilePath) (readAt? : Option Ideil.Core.TextOrigin) :
    IO Unit := do
  discard <| engineGate (← h.base.get) none
  discard <| engineGate p readAt?

/-- `give` hands the document `p` to the engine, which makes it the current one: after the gate of
its text, whose place was stated. With `single`, the engine lets each other document go. -/
def opening (h : HeldTexts) (single : Bool) (p : System.FilePath) (give : IO Unit) : IO Unit := do
  let readAt? := (← h.next.swap none).getD none
  h.ask p readAt?
  let key ← keyOf p
  h.docs.modify fun ds =>
    (if single then #[] else ds.filter (·.key != key)).push { path := p, key, readAt? }
  give

/-- `give` hands the engine a new text of the current document, or lets it elaborate the present one
again: after the gate of the text. Its place was stated, or it is that of the text before. -/
def giving (h : HeldTexts) (give : IO Unit) : IO Unit := do
  let next? ← h.next.swap none
  let some d := (← h.docs.get).back? | give
  let readAt? := next?.getD d.readAt?
  h.ask d.path readAt?
  h.docs.modify fun ds =>
    if ds.back?.any (·.key == d.key) then ds.pop.push { d with readAt? } else ds
  give

/-- The gate of the current document as it is, for a re-check and an audit of its text. -/
def current (h : HeldTexts) : IO Unit := do
  if let some d := (← h.docs.get).back? then h.ask d.path d.readAt?

/-- True if the gate of a start is open. -/
def allowed (h : HeldTexts) : IO Bool := do
  try discard h.gate; return true catch _ => return false

end HeldTexts

/-- Why the process of the editor itself must not elaborate, with the embedded engine, a file of the
project that `info` describes. Its imports bring precompiled libraries (the plugins of Lake,
`extern_lib`s) that a process without the shared Lean runtime cannot load
(`ProjectInfo.hostsPlugins`). Thus their code is interpreted, and Lean ends the full process when
interpreted code calls a function that only the compiled library defines.

`precompiles` means that the workspace has precompiled libraries (`Project.workspacePrecompiles`).
This counts when the Lake lookup of the file gave no answer (not built yet). The libraries of the
file itself are then unknown. The value is `none` when there is nothing to fear (no such library, or
a process that loads them). The worker of the supervised engine takes the same file safely, because
a stop ends only the worker. -/
def embeddedRefusal? (info : Project.ProjectInfo) (precompiles : Bool := false) :
    Option String :=
  if info.hostsPlugins then none else
  let libs := (info.setup?.map fun r => r.plugins.size + r.dynlibs.size).getD 0
  let unknown := precompiles && info.setup?.all (·.warning?.isSome)
  if libs == 0 && !unknown then none else
  some s!"the built-in engine cannot load this project's precompiled code inside IDEiL, \
    where running it could stop IDEiL; the supervised engine (IDEIL_ENGINE=supervised, the \
    default) checks this file"

/-- The package of the CAD view library, whose scene format the editor's own process links. -/
def cadPackage : String := "cadview"

/-- The project's own copy of the CAD view library, when `Bundled.provides` found one
(`Bundled.Refusal.ownCopy`): the library that a file given to the built-in engine must not reach. -/
def ownCadLibrary? (info : Project.ProjectInfo) : Option Project.Bundled.Library :=
  (info.bundled.refused.find? fun (l, r) => l.package == cadPackage && r == .ownCopy).map (·.1)

/-- One step of `headerLength` at the token `tok`: `some want` when `tok` is part of a header
(`want`: the next token names an imported module), `none` when the header ends before it. `want`
says whether `tok` names a module. The words are those of `BlueprintCache.parseImports`. -/
private def headerStep (want : Bool) (tok : String) : Option Bool :=
  if want then some (tok == "all" || tok == "runtime")
  else if tok == "import" then some true
  else if ["module", "prelude", "public", "private", "meta"].contains tok then some false
  else none

/-- The number of characters of `cs` before the first token that is not part of a Lean header (all
of `cs` when there is none). Comments are read as `BlueprintCache.stripComments` reads them. The
scan stops at that token. -/
private def headerLength (cs : Array Char) : Nat := Id.run do
  let mut depth := 0
  let mut line := false
  let mut tok := ""
  let mut start := 0
  let mut want := false
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    let n := cs[i+1]?.getD ' '
    let mut step := 1
    let mut code := false
    if line then
      if c == '\n' then line := false
    else if c == '/' && n == '-' then
      depth := depth + 1
      step := 2
    else if depth > 0 && c == '-' && n == '/' then
      depth := depth - 1
      step := 2
    else if depth > 0 then pure ()
    else if c == '-' && n == '-' then
      line := true
      step := 2
    else if c == ' ' || c == '\n' || c == '\t' || c == '\r' then pure ()
    else code := true
    if code then
      if tok.isEmpty then start := i
      tok := tok.push c
    else if !tok.isEmpty then
      match headerStep want tok with
      | some w =>
        want := w
        tok := ""
      | none => return start
    i := i + step
  if !tok.isEmpty && (headerStep want tok).isNone then return start
  return cs.size

/-- The header of the Lean text `text` as written: its characters up to the first token that is not
part of the header, with the comments and the space among them, read from at most
`Bundled.headerBytes` characters. Its imports are those of `text`
(`BlueprintCache.parseImports`), and a text with the same header makes the built-in engine import
nothing again. -/
def cadHeader (text : String) : String :=
  let cs := (text.take Project.Bundled.headerBytes).toString.toList.toArray
  String.ofList (cs.extract 0 (headerLength cs)).toList

/-- Why the built-in engine, which runs in the editor's own process, must not elaborate `path` (with
the text `text`) of the project that `info` describes: the project has its own copy of the CAD view
library (`Bundled.provides`, `Bundled.Refusal.ownCopy`), and the file's imports reach it
(`Bundled.reaches`). The editor links that library's scene format, so the interpreter could meet the
editor's compiled declarations under the names of the project's own. `none` when there is nothing to
fear. -/
def embeddedCadRefusal? (info : Project.ProjectInfo) (text : String) : IO (Option String) := do
  let some ws := info.ws? | return none
  let some lib := ownCadLibrary? info | return none
  let dirs ← Project.Bundled.sourceDirs ws
  if ← Project.Bundled.reaches dirs lib.roots (Project.BlueprintCache.parseImports (cadHeader text))
  then
    return some s!"the built-in engine runs inside IDEiL, which holds part of the CAD view library \
      ({cadPackage}); this file imports the project's own copy of it, so the supervised engine \
      (IDEIL_ENGINE=supervised, the default) checks this file"
  return none

/-- The built-in engine `eng` of the project that `info` describes, with each text that it would
elaborate checked first by `embeddedCadRefusal?`: the text of `openDoc`, `update` and `refresh`,
the saved text of `verify` and of `auditDecls`, and for `restart` the last text that passed. A
refused text throws the refusal, as a text of a restricted folder throws its own (`createEngine`),
and nothing of it is elaborated. Only an `update` whose header (`cadHeader`) is that of the last
text that passed is not checked again: for it the engine imports nothing. Every other call imports
again, and is checked each time, so a source of the project that gained an import of the library
since is met. `eng` itself when the project has no copy of the library of its own. -/
def guardEmbeddedCad (info : Project.ProjectInfo) (eng : Engine.Engine) : IO Engine.Engine := do
  if (ownCadLibrary? info).isNone then return eng
  let passed ← IO.mkRef (none : Option String)
  let last ← IO.mkRef ""
  let check (text : String) (again : Bool) : IO Unit := do
    let head := cadHeader text
    if !again && (← passed.get) == some head then return
    passed.set none
    if let some why ← embeddedCadRefusal? info head then throw (IO.userError why)
    passed.set (some head)
  let doc (text : String) (again : Bool) : IO Unit := do
    check text again
    last.set text
  return { eng with
    openDoc := fun p t => do doc t true; eng.openDoc p t
    update := fun v t => do doc t false; eng.update v t
    refresh := fun v t => do doc t true; eng.refresh v t
    restart := do check (← last.get) true; eng.restart
    verify := fun t c ms => do check t true; eng.verify t c ms
    auditDecls := fun t? => do
      if let some t := t? then check t true
      eng.auditDecls t? }

/-- `createEngine` after its first check. The built-in engine and the lookup of the file by Lake
take the permit (`permit`) of that check. The starts of the worker and of the server get their gate
here. -/
private def createUngated (permit : Ideil.Rt.Permit .engine) (kind : EngineKind)
    (path : System.FilePath) (text? : Option String) (held : HeldTexts)
    (ended : IO (Option String)) : IO (Engine.Engine × Project.ProjectInfo) := do
  match kind with
  | .embedded =>
    -- show `#eval` results computed by `Ideil.Rt.Interp` (IDEIL_INTERP=off disables)
    Engine.Embedded.interpDisplay.set true
    let (eng, info) ← Project.createEmbedded permit path (text? := text?) (ended := ended)
    let precompiles ← match info.ws? with
      | some ws => Project.workspacePrecompiles ws
      | none => pure false
    if let some why := embeddedRefusal? info precompiles then
      eng.shutdown
      throw (IO.userError why)
    -- this engine runs in the app's process: the scratchpad refuses `#eval`
    -- (a runaway one would grow the app without a cap; `ideil-engine --engine embedded` keeps it)
    return ({ eng with evalScratch := Engine.guardEmbeddedScratch eng.evalScratch }, info)
  | .external => Project.createExternal permit path (gate := held.gate)
  -- the worker shows `#eval` results the same way (`--interp`; it inherits IDEIL_INTERP)
  | .supervised =>
    Project.createSupervised permit path (interp := true)
      (gate := held.gate) (text? := text?) (ended := ended)

/-- Creates the engine of `kind` for `path`, with knowledge of Lake projects. It throws
`Trust.refusal .engine` before anything runs when `engineAllowed` says no. `text?` is the text that
the engine will be opened with, and `readAt?` is the place at which it was read. Lake is asked about
its header when the file is not there yet, or when it imports the CAD library
(`Project.createEmbedded`). When `ended` gives a reason during that question, the question ends and
the function throws.

The engine keeps the place of each text that it holds (`HeldTexts`, `Engine.Engine.textFrom`). It
asks the gate (`engineGate`) again:

* before each later start of its worker or server, and before each restart, about each text;
* before each text that it must elaborate (`openDoc`, `update`, `refresh`), about this text;
* before a re-check and an audit (`verify`, `auditDecls`), which elaborate the text of the current
  document again, and before a text of the scratchpad (`evalScratch`), which runs after it.

`.supervised` throws when the worker cannot be started (`openOp` then falls back to embedded). The
embedded engine runs in the process of the editor itself. Thus, before anything is elaborated, it
refuses a file whose imports bring precompiled code that it cannot load (`embeddedRefusal?`), and
each text whose imports reach the project's own copy of the CAD view library, at the open and at
each later text (`guardEmbeddedCad`). -/
def createEngine (cfg : Config) (kind : EngineKind) (path : System.FilePath)
    (text? : Option String := none) (readAt? : Option Ideil.Core.TextOrigin := none)
    (ended : IO (Option String) := pure none) :
    IO (Engine.Engine × Project.ProjectInfo) := do
  let permit ← engineGate path readAt?
  let held : HeldTexts :=
    { base := ← IO.mkRef path, next := ← IO.mkRef none,
      docs := ← IO.mkRef #[{ path, key := ← HeldTexts.keyOf path, readAt? }] }
  let (eng, info) ← match cfg.spawn? with
    | some f => f kind path
    | none => createUngated permit kind path text? held ended
  if let some ws := info.ws? then held.base.set ws.root
  -- the built-in engine runs in the editor's process: no text of it reaches a project's own copy
  -- of the CAD view library, whose scene format the editor links
  let eng ← if kind == .embedded then guardEmbeddedCad info eng else pure eng
  -- a text given to an engine is elaborated (in IDEiL's own process for the built-in engine): a
  -- file reloaded after its folder was replaced by a link to an untrusted one is refused too
  return ({ eng with
    textFrom := fun place? => held.next.set (some place?)
    allowed := held.allowed
    openDoc := fun p t => held.opening (kind != .external) p (eng.openDoc p t)
    update := fun v t => held.giving (eng.update v t)
    refresh := fun v t => held.giving (eng.refresh v t)
    closeDoc := fun p => do
      let key ← HeldTexts.keyOf p
      held.docs.modify (·.filter fun d => d.key != key && d.key != p.toString)
      eng.closeDoc p
    verify := fun t c ms => do held.current; eng.verify t c ms
    evalScratch := fun t => do held.current; eng.evalScratch t
    auditDecls := fun t? => do held.current; eng.auditDecls t?
    restart := do discard <| held.gate; eng.restart }, info)

/-- What is different when the embedded engine stands in for the supervised engine, in the words of
the message below. Lean runs in the process of the editor itself. This process follows the shown tab
(no engine is kept for a hidden tab). It refuses `#eval` and `#cad` in the Scratchpad
(`Engine.guardEmbeddedScratch`). It ends with a crash of the code of the file. -/
def embeddedDiffers : String :=
  "Lean runs inside the editor's own process: one file is checked at a time (a hidden tab is \
    checked again when shown), the Scratchpad runs no #eval or #cad, no restart stops a \
    computation that does not end, and a crash in a file's code ends the editor"

/-- The message, said one time, when the supervised engine cannot be started. `e` is the reason. A
terminal editor can have no worker next to it (as the one that `scripts/bundle-app.sh` writes next
to the app). For it, the reason is that `ideil-engine` was not found next to this program. The
message tells which engine is used instead and what is different (`embeddedDiffers`). -/
def supervisedFallbackMessage (e : String) : String :=
  s!"Supervised engine unavailable ({(e.splitOn "\n").headD e}): using the embedded engine. \
    {embeddedDiffers}"

/-- The settings of the project of `path` that an engine reads one time, when it is created, as one
number, and why the scan of them is not complete when it is not (`Project.SettingsScan.gap?`). They
are these:

* the physical path of the Lake workspace of the file (none for a loose file);
* each file of the settings of the workspace (`Project.settingsScan`). These are the
  `lean-toolchain`, `lakefile.lean`, `lakefile.toml` and `lake-manifest.json` of the workspace
  folder. They are also those of each package that Lake has on local disk for it (a path dependency
  or a clone under `.lake/packages`). The package overrides of the workspace folder
  (`Project.overridesFile`) are one more.

Each file comes with its name, a hash of its text, its modification time and its size. A file that
the scan does not read is told apart by the time and size alone. The texts are compared by a 64-bit
hash that is not a cryptographic hash. Two different texts give the same number with a chance of
about one in 2⁶⁴. Nobody is defended against a person who makes such a pair on purpose.

The bridge takes the number before an engine is created. It compares it with the present value on
each round of questions about the inputs. A statement of an engine created for other settings is not
a verdict of the project as it is. The value is `0` for a loose file. -/
def settingsReading (path : System.FilePath) : IO (UInt64 × Option String) := do
  let ws? ← try Project.engineWorkspace? path (toolchain := false) catch _ => pure none
  let some ws := ws? | return (0, none)
  let scan ← Project.settingsScan ws.root
  let mut h : UInt64 := mixHash 7 (hash ws.realRoot.toString)
  for f in scan.files do
    h := mixHash h (hash f.path.toString)
    -- (the text, not the file's time alone: a rewrite that keeps size and time is another text)
    h := mixHash h f.text
    -- (and its time and size, which still tell a file apart that the scan does not read)
    h := mixHash h (match f.stamp with
      | some (sec, nsec, size) => mixHash (hash sec) (mixHash (hash nsec) (hash size))
      | none => 1)
  -- never the loose file's number
  return (if h == 0 then 1 else h, scan.gap?)

/-- The number of `settingsReading`: what the settings of the project of `path` are, as one
number (`0` for a loose file). -/
def settingsToken (path : System.FilePath) : IO UInt64 :=
  return (← settingsReading path).1

/-- The time (ms) from the start of one periodic round of questions about a part of the inputs to
the start of the next round of that part: `pollMs` (`Config.inputsPollMs`), or `share` times
`costMs` (T, the time of that part: `leastCost` of its last periodic rounds) when that is longer,
but not longer than `ceilingMs` (`Config.inputsCeilingMs`). Thus the rounds of a part take at most
one part in `share` of one core (`Config.inputsCoreShare`) while `share * costMs` is at most
`ceilingMs`, and each file of that part is looked at again within this interval plus the duration
of a round. `share = 0` gives `pollMs`; a `ceilingMs` below `pollMs` gives `pollMs`. -/
def inputsIntervalMs (pollMs share ceilingMs costMs : Nat) : Nat :=
  max pollMs (min ceilingMs (share * costMs))

/-- The times (ms) of the periodic rounds of a part with the time `ms` of one more round: the last
`window` of them, the oldest first (`window = 0` keeps one). -/
def pushCost (window : Nat) (costs : Array Nat) (ms : Nat) : Array Nat :=
  let all := costs.push ms
  all.extract (all.size - max window 1) all.size

/-- The time T (ms) of a part, from the times of its last periodic rounds (`pushCost`): the
shortest of the last `window` of them, and `0` while there are fewer than `window` (`window = 0`
reads the last one alone). Thus one slow round among fast ones does not stretch the interval of
the part (`inputsIntervalMs`), and a part stretches only when its last `window` rounds were all
slow (`Config.inputsCostWindow`). -/
def leastCost (window : Nat) (costs : Array Nat) : Nat :=
  let w := max window 1
  if costs.size < w then 0
  else (costs.extract (costs.size - w) costs.size).foldl min (costs.back?.getD 0)

/-- The times (ms) of the last periodic rounds of one part of the inputs, with the followed
document and the op epoch they were measured for (`Shared.ownCosts`, `Shared.pkgCosts`). The time
of a part depends on what the followed document imports, and a new epoch of the same document is a
new engine run with possibly different imports, so the rounds of one document in one epoch never
set the interval of a different one (`PartCosts.of`). -/
structure PartCosts where
  /-- The followed document (its path) that `costs` were measured for. -/
  doc : String := ""
  /-- The op epoch (`Shared.opEpoch`) in which `costs` were measured. -/
  epoch : Nat := 0
  /-- The times of its last periodic rounds, the oldest first (`pushCost`). -/
  costs : Array Nat := #[]
deriving BEq, Repr, Inhabited

/-- The times of the rounds that `pc` holds for the followed document `doc` in the op epoch
`epoch`: none when they were measured for a different document or in a different epoch. Thus the
first rounds of a document that just became the followed one, or whose engine run is new (an edit
that removed a large import), come every `Config.inputsPollMs`, whatever the rounds before took. -/
def PartCosts.of (pc : PartCosts) (doc : String) (epoch : Nat := 0) : Array Nat :=
  if pc.doc == doc && pc.epoch == epoch then pc.costs else #[]

/-- `pc` with the time `ms` of one more round for the followed document `doc` in the op epoch
`epoch` (`pushCost` of the last `window`). The rounds of a different document or epoch that `pc`
held are dropped. -/
def PartCosts.push (window : Nat) (pc : PartCosts) (doc : String) (ms : Nat)
    (epoch : Nat := 0) : PartCosts :=
  { doc, epoch, costs := pushCost window (pc.of doc epoch) ms }

/-- `realPath`, or the path itself when that fails. -/
def realOr (p : System.FilePath) : IO System.FilePath :=
  try IO.FS.realPath p catch _ => pure p

end EngineBridge

end Ideil.UI
