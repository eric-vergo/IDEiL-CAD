/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Std.Sync.Mutex
import Ideil.Engine.Embedded
import Ideil.Engine.Protocol
import Ideil.Engine.CadAnswer
import Ideil.Engine.LinksAnswer
import Ideil.Engine.LoftAnswer
import Ideil.Engine.FeatureAnswer
import Ideil.Engine.WriteAnswer
import Ideil.Engine.PrintAnswer
import Ideil.Engine.StepAnswer
import Ideil.Engine.SketchAnswer
import Ideil.Rt.IO
import Ideil.Rt.TestHooks

/-!
# Engine worker

The worker process of the supervised engine (`ideil-engine --serve`). It runs the embedded engine in
its own process. Thus, the parent (`Ideil.Engine.Supervised`) can get its memory back when it ends
the worker, because a process never frees imported environments.

    ideil-engine --serve [--search-path P]* [--dynlib D]* [--plugin L]* [--rooted-plugin R L]*
                         [--options JSON] [--src-root R]* [--lake-sources] [--interp]
                         [--goal-timeout MS] [--import-arts N]

`--plugin` and `--options` carry what `lake setup-file` reports under `plugins` and `options` (the
plugin libraries of the project and the `leanOptions` of its lakefile). Lean's own file worker
gives these to its import and to its elaboration. `--rooted-plugin R L` is a plugin `L` that the
import loads only when the header imports a module under one of the roots `R` (parted by commas):
the plugin of a library that comes with the app (`Embedded.RootedPlugin`).

`--import-arts N` means that the first `N` lines on stdin name the modules that Lake has in its
artifact cache, each with the files that an import reads (`importArtsLines`). These lines can be far
longer than a command line allows. The search path leads to every other module.

Before an import that leads to the CAD library, the worker itself asks Lake about the header
(`serve`, `Embedded.create`). So a worker that takes the place of another one asks too.

Requests come in on standard input, one `ReqMsg` on each line (`Ideil.Engine.Protocol`). Mutations
(`openDoc`, `update`) run inline on the reader thread, in order. Queries run in dedicated tasks, so
a slow `goalsAt` never blocks an `update`. Each line to standard output is written under one mutex.

The worker first moves the two pipes of the protocol off fd 0 and fd 1, to descriptors that no child
gets (`protocolFds`). Then fd 0 reads `/dev/null` and fd 1 writes to stderr. Thus, a process that
the folder's code starts with the default streams of the toolchain's spawn does not hold the pipes
of the protocol. Such a process cannot keep the output of an ended worker open,
cannot keep a write to a killed worker blocked, and cannot read or write a line of the protocol.

A poller pushes `Notify.status` and `Notify.diagnostics` when they change (every 50 ms, and
diagnostics at most 10 each second when busy). The same push also runs, forced, directly before each
response. Thus, a `waitIdle` answer always comes after the final diagnostics.

EOF on stdin (the parent stopped), a failed write to stdout, and `shutdown` end the process with
exit code 0. Three faults let the tests cause failures when they ask for them. The faults exist in
the test build of the engine program only (`ideil-engine-hooks`). They come from the `fault` hook of
`Ideil.Rt.TestHooks`, which the product does not read:

* `worker-exit-on-goals` exits with code 3 on the first `goalsAt` (a crash);
* `worker-hang-hello` sleeps for the time of the `faultHangMs` hook (default 60 000 ms) before it
  starts and says `hello`. This is a frozen worker, as with a permission prompt of macOS;
* `worker-keep-stdio` keeps the protocol on fd 0 and fd 1. The tests of the
  supervisor use it for the ends that do not depend on the move of the pipes.

## Implementation notes

The process exit and the pid come from the caller (`EngineMain`). Thus, this module does not use the
process API of the toolchain.

## References

* `docs/design/engine-worker.md`: why a process never frees imported environments.
* `docs/PURITY.md`: which modules can use the process API of the toolchain.
-/

namespace Ideil.Engine.Worker

open Ideil.Engine.Protocol Ideil.Rt.IO

/-- The worker's command line (everything after `--serve`). -/
structure Args where
  /-- The `.olean` search path (`--search-path`, repeatable). -/
  searchPath : Array System.FilePath := #[]
  /-- The shared libraries to load before the elaboration (`--dynlib`, repeatable). -/
  dynlibs : Array System.FilePath := #[]
  /-- The plugin libraries that the import loads (`--plugin`, repeatable, the `plugins` of Lake). -/
  plugins : Array System.FilePath := #[]
  /-- The plugins that the import loads only for a header that imports one of their roots
  (`--rooted-plugin`, repeatable, `Embedded.pluginsFor`). -/
  rooted : Array Embedded.RootedPlugin := #[]
  /-- The options of the project, as the JSON object of Lake (`--options`, the `options` of Lake).
  It is `{}` for none. -/
  options : String := "{}"
  /-- The source roots for go to definition (`--src-root`, repeatable, `Ideil.Engine.SrcPath`). -/
  srcRoots : Array System.FilePath := #[]
  /-- The source roots are those of Lake's answer (`--lake-sources`, `Embedded.create`). -/
  lakeSources : Bool := false
  /-- The folders of the libraries that come with the app (`--offered`, repeatable,
  `Embedded.create`). -/
  offered : Array System.FilePath := #[]
  /-- Turns on the `#eval` display through the IR interpreter of IDEiL (`--interp`,
  `Embedded.interpDisplay`). -/
  interp : Bool := false
  /-- The embedded engine's goal timeout, in ms (`--goal-timeout`). -/
  goalTimeoutMs : Nat := 5000
  /-- The number of lines of build products that come first on stdin (`--import-arts`,
  `importArtsLines`). -/
  importArts : Nat := 0
  /-- A CAD worker (`--cad`): `#cad` records its solids without evaluating them, and the worker
  answers the CAD requests (`Ideil.Engine.CadAnswer`). -/
  cad : Bool := false
  deriving Inhabited

/-- `a` updated by the worker arguments. An error names the first argument that is not correct. -/
def parseArgs (a : Args) : List String → Except String Args
  | [] => .ok a
  | "--search-path" :: p :: rest => parseArgs { a with searchPath := a.searchPath.push p } rest
  | "--dynlib" :: p :: rest => parseArgs { a with dynlibs := a.dynlibs.push p } rest
  | "--plugin" :: p :: rest => parseArgs { a with plugins := a.plugins.push p } rest
  | "--rooted-plugin" :: rs :: p :: rest =>
    let roots := (rs.splitOn ",").filter (!·.isEmpty) |>.toArray
    if roots.isEmpty then .error s!"bad --rooted-plugin roots '{rs}'"
    else parseArgs { a with rooted := a.rooted.push { path := p, roots } } rest
  | "--options" :: j :: rest =>
    match Lean.Json.parse j >>= Lean.fromJson? (α := Lean.LeanOptions) with
    | .ok _ => parseArgs { a with options := j } rest
    | .error e => .error s!"bad --options ({e})"
  | "--src-root" :: p :: rest => parseArgs { a with srcRoots := a.srcRoots.push p } rest
  | "--lake-sources" :: rest => parseArgs { a with lakeSources := true } rest
  | "--offered" :: p :: rest => parseArgs { a with offered := a.offered.push p } rest
  | "--interp" :: rest => parseArgs { a with interp := true } rest
  | "--cad" :: rest => parseArgs { a with cad := true } rest
  | "--goal-timeout" :: t :: rest =>
    match t.toNat? with
    | some n => parseArgs { a with goalTimeoutMs := n } rest
    | none => .error s!"bad --goal-timeout '{t}'"
  | "--import-arts" :: n :: rest =>
    match n.toNat? with
    | some k => parseArgs { a with importArts := k } rest
    | none => .error s!"bad --import-arts '{n}'"
  | x :: _ => .error s!"unexpected worker argument '{x}'"

/-- The inverse of `parseArgs` (used by the parent). -/
def Args.toList (a : Args) : Array String := Id.run do
  let mut out := #["--serve"]
  for p in a.searchPath do out := out ++ #["--search-path", p.toString]
  for p in a.dynlibs do out := out ++ #["--dynlib", p.toString]
  for p in a.plugins do out := out ++ #["--plugin", p.toString]
  for p in a.rooted do
    out := out ++ #["--rooted-plugin", ",".intercalate p.roots.toList, p.path.toString]
  if a.options != "{}" then out := out ++ #["--options", a.options]
  for p in a.srcRoots do out := out ++ #["--src-root", p.toString]
  if a.lakeSources then out := out.push "--lake-sources"
  for p in a.offered do out := out ++ #["--offered", p.toString]
  if a.interp then out := out.push "--interp"
  if a.cad then out := out.push "--cad"
  if a.importArts > 0 then out := out ++ #["--import-arts", toString a.importArts]
  out ++ #["--goal-timeout", toString a.goalTimeoutMs]

/-- The modules of one line of `importArtsLines`. -/
def importArtsPerLine : Nat := 256

/-- The build products of `xs` (module, Lake's two groups of files) as lines of JSON objects in the
shape of Lake's `importArts`, `importArtsPerLine` modules to a line: what the worker reads first on
stdin (`--import-arts`). -/
def importArtsLines (xs : Array (String × Array (Array System.FilePath))) : Array String :=
    Id.run do
  let mut out := #[]
  let mut i := 0
  while i < xs.size do
    let chunk := xs.extract i (i + importArtsPerLine)
    let obj := Lean.Json.mkObj (chunk.toList.map fun (m, groups) =>
      (m, Lean.toJson (groups.map (·.map (·.toString)))))
    out := out.push obj.compress
    i := i + importArtsPerLine
  return out

/-- The build products of the lines of `importArtsLines`, as the import takes them; a line that is
not such an object throws. -/
def readImportArts (lines : Array String) : Except String (Lean.NameMap Lean.ImportArtifacts) := do
  let mut out : Lean.NameMap Lean.ImportArtifacts := {}
  for l in lines do
    let m ← Lean.Json.parse l >>= Lean.fromJson? (α := Lean.NameMap Lean.ImportArtifacts)
    out := m.foldl (init := out) fun acc k v => acc.insert k v
  return out

/-- Reads the `n` lines of build products that come first on stdin (`--import-arts`,
`readImportArts`) from `rd`. The error is the message the worker prints before it exits with code 1:
the input ended before `n` lines, a line was longer than the reader takes whole
(`Ideil.Rt.IO.maxLineBytes`), or a line is not such a JSON object. -/
def readPreamble (rd : LineReader) (n : Nat) :
    IO (Except String (Lean.NameMap Lean.ImportArtifacts)) := do
  let mut lines := #[]
  for _ in [0:n] do
    let some line ← rd.next
      | return .error s!"worker: --import-arts {n}: the input ended after {lines.size} lines"
    if line.endsWith (truncationMarker rd.maxLine) then
      return .error s!"worker: --import-arts line {lines.size + 1} is longer than \
        {rd.maxLine} bytes"
    lines := lines.push line
  return match readImportArts lines with
    | .ok m => .ok m
    | .error e => .error s!"worker: bad --import-arts lines ({e})"

/-- The worker's output side, shared by the reader thread, the query tasks and the poller. -/
structure Out where
  /-- The descriptor of the protocol's output (`protocolFds`). -/
  out : Fd
  /-- Held for every line written to the output, so lines never interleave. -/
  lock : Std.Mutex Unit
  /-- Mutations applied so far (`Notify.*.seq`). -/
  seq : IO.Ref Nat
  /-- The last status pushed, with its `seq`. -/
  sentStatus : IO.Ref (Option (Nat × EngineStatus))
  /-- The last diagnostics pushed, with their `seq`. -/
  sentDiags : IO.Ref (Option (Nat × Array Diagnostic))
  /-- When the last diagnostics push went out (`IO.monoMsNow`). -/
  lastDiagMs : IO.Ref Nat
  /-- Ends the process with an exit code (given by the caller). -/
  exit : UInt8 → IO Unit

/-! ### Messages that fit a line

The parent reads each line with a limit (`Ideil.Rt.IO.maxLineBytes`, 16 MiB), and drops a line that
is cut there. Thus, the worker first cuts each message text that it sends. A diagnostics push or a
scratch answer always gets to the parent, and each cut message tells how much of it is not shown. -/

/-- The most UTF-8 bytes of one message's text that are sent whole. -/
def msgMaxBytes : Nat := 256 * 1024

/-- The maximum number of UTF-8 bytes of message text that one push or answer sends in total. JSON
escapes can make one byte into six, so this value stays far below the line limit. Past it, each
message keeps `msgTailBytes`. -/
def pushMaxBytes : Nat := 2 * 1024 * 1024

/-- How much of the text of a message is kept after a push used `pushMaxBytes`. -/
def msgTailBytes : Nat := 256

/-- `text` cut to at most `max` UTF-8 bytes (at a character boundary), with a line that tells how
many bytes are not shown. The text does not change when it fits. -/
def cutText (text : String) (max : Nat) : String :=
  let n := text.utf8ByteSize
  if n ≤ max then text else
  let bs := text.toUTF8
  -- a character starts at a byte that is not a continuation byte (0b10xxxxxx)
  let start := (List.range 4).find? (fun k => k ≤ max && (bs[max - k]?.getD 0) &&& 0xC0 != 0x80)
  let cut := max - start.getD 0
  let kept := (String.fromUTF8? (bs.extract 0 cut)).getD ""
  kept ++ s!"\n… [{n - kept.utf8ByteSize} more bytes of this message not shown: {n} in all]"

/-- `ds` with each message cut so that the push fits a line (see the module section above). Each
message is at most `msgMaxBytes`, and after `pushMaxBytes` were sent, `msgTailBytes`. -/
def capMessages (ds : Array Diagnostic) : Array Diagnostic := Id.run do
  let mut used := 0
  let mut out := #[]
  for d in ds do
    let max := if used ≥ pushMaxBytes then msgTailBytes else msgMaxBytes
    let m := cutText d.message max
    used := used + m.utf8ByteSize
    out := out.push { d with message := m }
  return out

/-- `c/ideil_spawn.c`: moves the two pipes of the protocol off fd 0 and fd 1, to new descriptors
that no child gets (close-on-exec). Then fd 0 reads `/dev/null` and fd 1 writes to stderr. The
result has the new input descriptor in its high 32 bits and the new output descriptor in its low 32
bits. When it throws, fd 0 and fd 1 are still the pipes of the protocol. -/
@[extern "ideil_sys_protocol_fds"] private opaque protocolFdsRaw : IO UInt64

/-- The descriptors of the protocol, input and output. They are moved off fd 0 and fd 1
(`protocolFdsRaw`), so that no process that the elaboration starts holds them. With the test fault
`worker-keep-stdio`, they are fd 0 and fd 1. -/
def protocolFds : IO (Fd × Fd) := do
  if (← Ideil.Rt.TestHooks.get .fault) == some "worker-keep-stdio" then return (⟨0⟩, ⟨1⟩)
  let v ← protocolFdsRaw
  return (⟨v >>> 32⟩, ⟨v &&& 0xffffffff⟩)

/-- Writes one line. A dead parent ends the worker. Call it under `o.lock`. -/
def writeMsg (o : Out) (m : Msg) : IO Unit := do
  try o.out.writeAll (encodeLine m ++ "\n").toUTF8
  catch _ => o.exit 0

/-- Pushes the diagnostics and the status that changed after the last push, in this order. Thus a
parent that reads a finished check already has its diagnostics. Call it under `o.lock`. -/
def pushState (o : Out) (eng : Engine) (force : Bool) : IO Unit := do
  let s1 ← o.seq.get
  let st ← eng.status
  let ds ← eng.diagnostics
  -- a mutation in between: these values may belong to either version, push next time
  if (← o.seq.get) != s1 then return
  if (← o.sentDiags.get) != some (s1, ds) then
    let now ← IO.monoMsNow
    if force || !st.busy || now ≥ (← o.lastDiagMs.get) + 100 then
      writeMsg o (.notify (.diagnostics s1 (capMessages ds)))
      o.sentDiags.set (some (s1, ds))
      o.lastDiagMs.set now
  if (← o.sentStatus.get) != some (s1, st) then
    writeMsg o (.notify (.status s1 st))
    o.sentStatus.set (some (s1, st))

/-- Sends the answer `r` to request `id`, after a forced push of the status and diagnostics. -/
def respond (o : Out) (eng : Engine) (id : Nat) (r : Resp) : IO Unit :=
  o.lock.atomically (m := IO) do
    pushState o eng true
    writeMsg o (.resp id r)

/-- Answers a query. Mutations and `shutdown` are handled in `serve`. -/
def query (eng : Engine) : Req → IO Resp
  | .goalsAt pos => return .goals (← eng.goalsAt pos)
  | .waitIdle t => return .bool (← eng.waitIdle t)
  | .hoverAt pos => return .hover (← eng.hoverAt pos)
  | .definitionAt pos => return .locations (← eng.definitionAt pos)
  | .completionsAt pos m r => return .completions (← eng.completionsAt pos m r)
  | .semanticTokens => return .tokens ((← eng.semanticTokens).map WireTokens.ofTokens)
  | .symbols => return .symbols (← eng.symbols)
  | .referencesAt pos => return .ranges (← eng.referencesAt pos)
  | .renameAt pos n => return .edits (← eng.renameAt pos n)
  | .goalsStructuredAt pos w spans => return .structured (← eng.goalsStructuredAt pos w spans)
  | .declStatus => return .declStatus (← eng.declStatus)
  | .auditDecls text? => return .audit (← eng.auditDecls text?)
  | .verify text checker t => return .verdict (← eng.verify text checker t)
  | .hoverGoalTerm pos g part line col w =>
    return .goalHover (← eng.hoverGoalTerm pos g part line col w)
  | .codeActionsAt r => return .codeActions (← eng.codeActionsAt r)
  | .evalScratch t => return .scratch (capMessages (← eng.evalScratch t))
  | .inputs scope => return .inputs (← eng.inputs scope)
  | .loadedLibs => return .libs ((← eng.loadedLibs).map (·.toString))
  | .loadedModules => return .modules (← eng.loadedModules)
  | r => return .error s!"not a query: {repr r}"

/-- The project's options of `a` (`Args.options`, checked by `parseArgs`). -/
def Args.leanOptions (a : Args) : Lean.LeanOptions :=
  ((Lean.Json.parse a.options >>= Lean.fromJson?).toOption).getD {}

/-- The main loop of the worker. It creates the embedded engine, says `hello` with `pid`, starts the
50 ms poller, and serves requests from stdin until EOF or `shutdown`. Then it calls `exit 0`. A
request that `extra` answers (`some`) runs on its own thread, as a query does. `extra` is the
handler of the caller for the requests that are not `Engine` fields (`Req.autoBlueprint`).
`confirm` is the caller's too (`Embedded.create`), because the modules of the projects are above
this one: it asks Lake about an import that leads to the CAD library, with `permit`, in this
process. A CAD worker (`Args.cad`) elaborates with `CadAnswer.workerOptions` and answers the CAD
requests itself (`CadAnswer.answer`, `LinksAnswer.answer`, `SketchAnswer.answer`,
`LoftAnswer.answer`, `StepAnswer.answer`, `PrintAnswer.answer`), from the document version and
text that it was last given. -/
partial def serve (permit : Ideil.Rt.Permit .engine) (a : Args) (pid : Nat)
    (exit : UInt8 → IO Unit)
    (extra : Req → Option (IO Resp) := fun _ => none)
    (confirm : ImportRequest → IO ImportAnswer := ({} : Embedded.ImportContext).confirm) :
    IO Unit := do
  if (← Ideil.Rt.TestHooks.get .fault) == some "worker-hang-hello" then
    IO.sleep (← Ideil.Rt.TestHooks.nat .faultHangMs 60000).toUInt32
  let (input, output) ← protocolFds
  let rd ← LineReader.new input
  -- the build products in Lake's artifact cache, the first `--import-arts` lines on stdin: lines
  -- that are missing or that do not read end the worker with the reason (the parent shows it as
  -- the worker's exit), before it starts anything
  let importArts ← match ← readPreamble rd a.importArts with
    | .ok m => pure m
    | .error e => do
      IO.eprintln e
      exit 1
      -- (`exit` ends the process; a caller's `exit` that returns gets the error)
      throw (IO.userError e)
  let mine (options : Lean.LeanOptions) : Lean.LeanOptions :=
    if a.cad then CadAnswer.workerOptions options else options
  -- (the engine compares Lake's options with its own, which are not Lake's in a CAD worker)
  let confirm (r : ImportRequest) : IO ImportAnswer := do
    match ← confirm r with
    | .current setup => return .current { setup with options := mine setup.options }
    | answer => return answer
  let eng ← Embedded.create permit a.goalTimeoutMs (searchPath := a.searchPath)
    (dynlibs := a.dynlibs) (srcRoots := a.srcRoots) (lakeSources := a.lakeSources)
    (offered := a.offered) (options := mine a.leanOptions)
    (plugins := a.plugins) (importArts := importArts) (rooted := a.rooted) (confirm := confirm)
  Embedded.interpDisplay.set a.interp
  let o : Out := {
    out := output
    lock := ← Std.Mutex.new ()
    seq := ← IO.mkRef 0
    sentStatus := ← IO.mkRef none
    sentDiags := ← IO.mkRef none
    lastDiagMs := ← IO.mkRef 0
    exit
  }
  let exitOnGoals := (← Ideil.Rt.TestHooks.get .fault) == some "worker-exit-on-goals"
  o.lock.atomically (m := IO) (writeMsg o (.notify (.hello pid)))
  let _ ← IO.asTask (prio := .dedicated) do
    repeat
      IO.sleep 50
      try o.lock.atomically (m := IO) (pushState o eng false)
      catch e => IO.eprintln s!"worker: status poll: {e}"
  -- the version and text of the document, set before the engine gets them (`CadAnswer.envAt`)
  let doc ← IO.mkRef ((0 : Nat), "")
  let scenes ← IO.mkRef none
  let sketches ← SketchAnswer.Kept.new
  let cad (req : Req) : Option (IO Resp) :=
    if !a.cad then none else
    CadAnswer.answer scenes eng doc.get req <|> LinksAnswer.answer scenes eng doc.get req <|>
      SketchAnswer.answer sketches eng doc.get req <|> LoftAnswer.answer eng doc.get req <|>
      FeatureAnswer.answer eng doc.get req <|> WriteAnswer.answer eng doc.get req <|>
      StepAnswer.answer eng doc.get req <|> PrintAnswer.answer eng doc.get req
  let mutation (id : Nat) (k : IO Unit) : IO Unit := do
    let r ← try k; pure Resp.unit catch e => pure (.error (toString e))
    o.seq.modify (· + 1)
    respond o eng id r
  repeat
    let some line ← rd.next | break
    if line.trimAscii.isEmpty then continue
    match decodeLine (α := ReqMsg) line with
    | .error e => IO.eprintln s!"worker: bad request ({e}): {line.take 200}"
    | .ok { id, req } =>
      match req with
      | .openDoc path text => doc.set (0, text); mutation id (eng.openDoc path text)
      | .update v text => doc.set (v, text); mutation id (eng.update v text)
      | .refresh v text => doc.set (v, text); mutation id (eng.refresh v text)
      | .shutdown =>
        respond o eng id .unit
        eng.shutdown
        exit 0
      | .goalsAt _ =>
        if exitOnGoals then
          IO.eprintln "worker: the test fault worker-exit-on-goals"
          exit 3
        let _ ← IO.asTask (prio := .dedicated) do
          let r ← try query eng req catch e => pure (.error (toString e))
          respond o eng id r
      | _ =>
        let _ ← IO.asTask (prio := .dedicated) do
          let r ← try ((cad req).orElse fun _ => extra req).getD (query eng req)
            catch e => pure (.error (toString e))
          respond o eng id r
  exit 0

end Ideil.Engine.Worker
