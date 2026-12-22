/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import Lean.Server.FileWorker.RequestHandling
import Ideil.Engine.Types
import Ideil.Engine.Embedded.Plugins

/-!
# Embedded engine: shared state and request infrastructure

The state of the embedded engine (`DocState`, `State`) is in this module. Thus, the request modules
and the core in `Ideil.Engine.Embedded` share one definition without an import cycle. The request
modules are `Goals`, `GoTo`, `Completion`, `Tokens`, `Status`, `CodeActions` and `GoalHover`. This
module also answers hovers.

Requests run the toolchain's own handlers (`FileWorker.handleHover`, …) in the process.
`mkRequestContext` builds a `RequestContext` on a new `EditableDocument`. `runRequest` runs a
handler with a timeout and records its cancellation token in `State.inflight`. Thus, `startRun` (on
each `update`) can cancel requests that a newer version replaced, with `cancelByEdit`. Answers that
belong to an older generation of the document are dropped.

## References

* `docs/design/engine-worker.md`: why the state is in this module.
-/

namespace Ideil.Engine.Embedded

open Lean Lean.Language Lean.Server

/-- What one run of a processor tells the engine's header callback (`Embedded.setupImports`). -/
structure RunCall where
  /-- Why nobody waits for the run any more, when that is so. The callback then ends a question
  about its import, and it starts no import. -/
  over? : IO (Option String) := pure none
  /-- True for a fresh elaboration beside the current run (`Embedded.sideRun`). -/
  beside : Bool := false
  /-- The number of the document to which the commands over an import of this run belong
  (`CadHost.Session.beginRun`), and `0` when no CAD host numbers it. -/
  document : Nat := 0

/-- An incremental processor of Lean, as `Language.mkIncrementalProcessor` builds it, that keeps the
snapshot of its last run in `old`. Its next run takes from that snapshot what it can. A run from
that snapshot cut back to its header (`Language.Lean.truncateToHeader`, `Embedded.Proc.run`) takes
the header's import when the header is unchanged and elaborates every command afresh. -/
structure Proc where
  /-- `Language.Lean.process` with the engine's header callback (`Embedded.setupImports`). -/
  process : RunCall → Option Lean.InitialSnapshot → ProcessingM Lean.InitialSnapshot
  /-- The snapshot of the last run, `none` before the first. -/
  old : IO.Ref (Option Lean.InitialSnapshot)

/-- Where a command of the text `new` can first differ from the command of `old` at the same place,
as the number of bytes before that place, when a run of `new` takes the header of `old` with its
import. It is `none` when the run imports again. Both texts have the line ends of Lean.

The rule is that of Lean's processor (`Language.Lean.process`). It takes the header when both
headers read and they are the same syntax at the same places. It keeps a command when the commands
before it are kept and it is the same syntax at the same place, with the blanks and comments after
it. So the result is the first byte that differs, and one byte past the end when nothing does. The
blanks and comments between the header and the first command belong to no command. A difference
there counts only when it moves the first command. The blanks and comments at the start of the file
belong to the header, and to the first command of a file without a header. -/
def changedFrom? (fileName old new : String) : IO (Option Nat) := do
  if old == new then return some (old.utf8ByteSize + 1)
  -- the header, and the end of the text before the first command that belongs to no command
  let header? (text : String) : IO (Option (Syntax × String.Pos.Raw)) := do
    let (stx, state, msgs) ← Parser.parseHeader (Parser.mkInputContext text fileName)
    if msgs.hasErrors then return none
    return some (stx.raw.unsetTrailing, if state.hasLeading then 0 else state.pos)
  let (some (a, p), some (b, q)) := (← header? old, ← header? new) | return none
  unless b.eqWithInfo a do return none
  let first := old.firstDiffPos new
  unless p == q && first < p do return some first.byteIdx
  let rest (text : String) : String := String.Pos.Raw.extract text p text.rawEndPos
  return some (p.byteIdx + ((rest old).firstDiffPos (rest new)).byteIdx)

/-- One version of the document as the processor elaborates it. -/
structure DocState where
  /-- The document's path. -/
  path : System.FilePath
  /-- The server's document metadata: URI, module, version and text. -/
  dmeta : DocumentMeta
  /-- The root of the version's snapshot tree. -/
  snap : Lean.InitialSnapshot
  /-- The generation counter. The reporters of older generations stop the publication of results. -/
  gen : Nat
  /-- The processor that made the run (its file's module and options): a fresh elaboration beside
  the run uses it (`Embedded.sideRun`), never the processor of a later open or restart. -/
  proc : Proc

/-- What the reporter of the current generation has found so far. -/
structure ReportState where
  /-- The reported generation. A reporter of a different generation does not write. -/
  gen : Nat := 0
  /-- The visible diagnostics so far. -/
  diags : Array Diagnostic := #[]
  /-- Silent messages that carry a `DiagTag` (`goalsAccomplished`), never shown. -/
  silent : Array Diagnostic := #[]
  /-- True if the reporter walked the whole tree (the version is fully elaborated). -/
  done : Bool := true
  /-- The reporter of this generation walked the whole tree without an engine-level failure:
  the engine's statement that the version is checked (`EngineStatus.finished`). Never set by a
  failed run, by `shutdown`, or before a document. -/
  finished : Bool := false
  /-- The 0-based line that is in elaboration, if known. -/
  progressLine : Option Nat := none
  deriving Inhabited

/-- One build product that the import of the header read: its module and the `.olean` file. Also the
modification time (ns after the Unix epoch) and size of the file when it was listed. -/
structure InputFile where
  /-- The module's name. -/
  module : String
  /-- The file: a part of the module's build product that an import reads
  (`Embedded.importParts`). -/
  path : System.FilePath
  /-- The modification time of the file, in ns after the Unix epoch. -/
  mtimeNs : Nat
  /-- The file's size in bytes. -/
  size : Nat
  /-- True if the file did not exist when the list was made: the import looked for it there and did
  not load it. Its arrival counts as a change (`Embedded.inputs`). -/
  absent : Bool := false
  /-- True if the file is of the part `InputsScope.packages`: it is under the `.lake/packages`
  folder of the workspace (`Embedded.inPackagesOf`), or it is a file of Lake's artifact cache for a
  module whose record of its build is. -/
  inPackages : Bool := false
  deriving Inhabited

/-- The file `path` of the module `module` as it is now, or that it is not there. -/
def InputFile.at (module : String) (path : System.FilePath) (inPackages : Bool := false) :
    IO InputFile := do
  match ← fileStamp path with
  | some (mtimeNs, size) => return { module, path, mtimeNs, size, inPackages }
  | none => return { module, path, mtimeNs := 0, size := 0, absent := true, inPackages }

/-- True if the file is as it was listed: with the same time and size, or still not there. -/
def InputFile.same (f : InputFile) : IO Bool := do
  let now ← fileStamp f.path
  return if f.absent then now.isNone else now == some (f.mtimeNs, f.size)

/-- The build products of one import (`Embedded.inputs`). -/
structure InputsBase where
  /-- The import they were listed for (`State.importAt`). -/
  importAt : Nat
  /-- The parts of the build products outside the toolchain's own library: of each module, every
  file that an import reads (`Embedded.importParts`), present or absent. -/
  files : Array InputFile := #[]
  /-- The module of a file that was written during or after the import, found when the list was
  made. It is not known which version the import read, so the inputs count as changed. -/
  tainted? : Option String := none
  /-- Why the list is not complete, when it is not: a module that the import read whose build
  product the search path does not lead to, or a header that was not read. A change there goes
  unseen, so the inputs are not confirmed as current (`InputsState.incomplete`). -/
  gap? : Option String := none
  /-- The module of a listed file that a question after the list found changed, in either part
  (`InputsScope`). It stays a change for the rest of the import. Thus a question about the other
  part alone still answers `changed`. -/
  changed? : Option String := none
  /-- The modules of the import outside the toolchain's own library, each with its `.olean`. -/
  loaded : LoadedModules := { importAt }
  deriving Inhabited

/-- The number of the files that were read (`LoadedModules.stamp`). -/
def InputsBase.stamp (b : InputsBase) : UInt64 :=
  if b.gap?.isSome || b.tainted?.isSome then 0
  else b.files.foldl (init := 1) fun h f =>
    mixHash h (hash (f.path.toString, f.mtimeNs, f.size, f.absent))

/-- A declaration as written (or as Lean elaborated it), before status. -/
structure RawDecl where
  /-- The name as written (`DeclStatus.name`), macro scopes erased. -/
  name : String
  /-- The original identifier, with macro scopes, for resolving a failed declaration. -/
  id? : Option Name := none
  /-- What kind of command it is. -/
  kind : DeclKind
  /-- The whole declaration command. -/
  range : Range
  /-- The name's syntax (or the instance's type, or the keyword of an `example`). -/
  selection : Range
  deriving BEq, Repr, Inhabited

/-- What `declStatus` derives from one finished command (`Ideil.Engine.Embedded.Status`). -/
structure CmdData where
  /-- The command's own range (`none` for syntax without position). -/
  at? : Option Range := none
  /-- The `example`s that Lean elaborated for the command that are not the command itself or a
  member of its `mutual` block (`Ideil.Engine.Embedded.foundOf`). They are under `#guard_msgs` or a
  command combinator, or a macro or a command elaborator made them. -/
  found : Array RawDecl := #[]
  /-- Constants a declaration elaborated for the command named that did not stay in the
  environment, with the start of the syntax that named them. -/
  discarded : Array (Name × Option Pos) := #[]
  /-- Constants Lean identified at a duplicate declaration identifier. Never export roots. -/
  conflicts : Array Name := #[]
  /-- True if the information tree of Lean for the command is there and records the command itself
  (`Ideil.Engine.Embedded.foundOf`). When it does not, what the command elaborated is not known. -/
  seen : Bool := true
  /-- Visible diagnostics of the command's whole snapshot subtree. -/
  visible : Array Diagnostic := #[]
  /-- Tagged silent diagnostics of the subtree. -/
  silent : Array Diagnostic := #[]
  /-- The new constants that the user sees: the name, the start of its selection range (if Lean
  recorded one), and its axioms (sorted, without duplicates). -/
  consts : Array (Name × Option Pos × Array Name) := #[]
  /-- The declarations of the command with constants the re-check leaves out
  (`Ideil.Kernel.Verify.unjudgedOf`): the declaration's constant, the start of its selection
  range, and why. -/
  unjudged : Array (Name × Option Pos × Kernel.Verify.UnjudgedKind) := #[]
  deriving Inhabited

/-- `declStatus` cache: the generation it belongs to and command index → data. -/
structure StatusCache where
  /-- The generation the data belongs to. -/
  gen : Nat := 0
  /-- The data per command, by its index in the command chain. -/
  cmds : Std.HashMap Nat CmdData := {}
  deriving Inhabited

/-- The requests that run now, with their cancellation tokens. -/
structure Inflight where
  /-- The id (`State.nextReq`) and token of each request that runs. -/
  tokens : Array (Nat × RequestCancellationToken) := #[]

/-- The state of the embedded engine. The thread of the caller, the processor task, the reporter and
the request tasks share it. Each shared write is a set of an `IO.Ref`. -/
structure State where
  /-- The incremental processor. `openDoc` and `restart` replace it with a new one. A run takes the
  processor when it is queued (`Embedded.startRun`), never when it starts. -/
  processor : IO.Ref Proc
  /-- The latest version given to the processor. It is `none` before the first version. -/
  doc : IO.Ref (Option DocState)
  /-- The reporter's results for the current generation. -/
  report : IO.Ref ReportState
  /-- The last generation handed out (one per version run). -/
  genCounter : IO.Ref Nat
  /-- Puts the calls of the processor in sequence (the processor keeps the previous snapshot). -/
  lastRun : IO.Ref (Task Unit)
  /-- Ends when the header of the last run was processed (its import, if it imports). The next run
  of the engine starts after it. (An import also waits for those of other engines in the process:
  `Embedded.takeImportTurn`.) -/
  lastImport : IO.Ref (Task Unit)
  /-- The last engine-level failure (an exception in the processor, reporter or a request). -/
  lastError : IO.Ref (Option String)
  /-- How long a request waits (ms). -/
  goalTimeoutMs : Nat
  /-- The requests that run (`runRequest`). `startRun` cancels them. -/
  inflight : IO.Ref Inflight
  /-- The next request id. -/
  nextReq : IO.Ref Nat
  /-- Source roots for go-to-definition, in search order (`Ideil.Engine.SrcPath.roots`). -/
  srcRoots : Array System.FilePath := #[]
  /-- Per-command `declStatus` data of the current generation. -/
  statusCache : IO.Ref StatusCache
  /-- The messages of the last header that this engine processed (visible, tagged silent), with the
  source text of the header. A version whose header the processor of Lean used again gets them again
  (`Embedded.headerAgain`). -/
  headerDiags : IO.Ref (String × Array Diagnostic × Array Diagnostic)
  /-- The last time when this engine started an import (ns after the Unix epoch, taken when
  `Embedded.setupImports` starts). `0` means never. -/
  importAt : IO.Ref Nat
  /-- A number that changes when nobody waits any more for the import that runs: at an open, at a
  restart, at a version whose header is another one or does not read, and at the end of the engine.
  The question to Lake about an import ends when the number is not that of its run any more
  (`RunCall.over?`). -/
  epoch : IO.Ref Nat
  /-- The build products that the last import read, listed when it was over
  (`Embedded.inputsOf`). -/
  inputsBase : IO.Ref (Option InputsBase)
  /-- The files behind the last header that led to the CAD library, as they were before Lake was
  asked about it (`Embedded.ImportContext.expect`): each `.olean` of the project, and Lake's record
  of its build. They are inputs of a header that was refused (`Embedded.listInputs`). It is empty
  when the last import was not asked about. -/
  reached : IO.Ref (Array InputFile)
  /-- The native libraries of the project that the engine was given (its `dynlibs` and plugins).
  Those that the process loaded are inputs of every check (`Embedded.loadedLibs`). -/
  libs : Array System.FilePath := #[]
  /-- The source folders of the project, when Lake gave them (`Embedded.listInputs`). -/
  sources? : Option (Array System.FilePath) := none
  /-- The folders of the search path when the last import started, each with what it was
  (`Embedded.folderId`). -/
  folders : IO.Ref (Array (System.FilePath × Option (Nat × Nat)))
  /-- The folders of the libraries that come with the app (`Embedded.listInputs`). -/
  offered : Array System.FilePath := #[]
  /-- The build products that Lake names for modules that the search path does not surely lead to
  (its artifact cache, a second file in another build folder): the import reads these files for
  those modules (`Lean.importModules`'s `arts`), and they are the inputs of those modules
  (`Embedded.listInputs`). -/
  importArts : NameMap ImportArtifacts := {}

/-- True if the range `r` contains the position `p`, ends included (messages and declarations). -/
def _root_.Ideil.Engine.Range.containsPos (r : Range) (p : Pos) : Bool :=
  compare r.start p != .gt && compare p r.stop != .gt

/-- The current document as a server `EditableDocument`, so that IDEiL can use the request helpers
of the toolchain without change. -/
def toEditableDocument (d : DocState) : BaseIO FileWorker.EditableDocument := do
  let diagnosticsMutex ← Std.Mutex.new { stickyDiagsRef := ← IO.mkRef {} }
  return { «meta» := d.dmeta, initSnap := d.snap, diagnosticsMutex, reporter := ⟨.pure ()⟩ }

/-- Client capabilities we claim: completion items with insert/replace edits
(so completion answers carry the replaced range). -/
def clientCaps : Lsp.ClientCapabilities :=
  { textDocument? := some { completion? := some { completionItem? := some {
      insertReplaceSupport? := some true } } } }

/-- A request context on `d` (a fresh `EditableDocument`) and its cancellation token. -/
def mkRequestContext (d : DocState) : IO (RequestContext × RequestCancellationToken) := do
  let doc ← toEditableDocument d
  let cancelTk ← RequestCancellationToken.new
  let rc : RequestContext := {
    rpcSessions := ∅
    doc
    hLog := ← IO.getStderr          -- the TUI already redirects stderr to the log file
    initParams := { capabilities := clientCaps }
    cancelTk
    serverRequestEmitter := fun _ _ =>
      return .pure (.failure .internalError "ideil: server requests not supported") }
  return (rc, cancelTk)

/-- Cancel every in-flight request (called by `startRun` on each new version). -/
def cancelInflight (st : State) : IO Unit := do
  for (_, tk) in (← st.inflight.get).tokens do tk.cancelByEdit

/-- True if the error `e` is an expected outcome of cancellation, not an engine failure. -/
def isCancellation (e : RequestError) : Bool :=
  e.code == .requestCancelled || e.code == .contentModified

/-- Waits for the processor hand-off, builds a context on the current document, runs `act`, and
waits for its task with a timeout. A timeout or an edit cancels the request. Returns `none` on a
timeout, an error or an old document. -/
def runRequest {α : Type} (st : State) (act : DocState → RequestM (RequestTask α))
    (timeoutMs : Nat) : IO (Option α) := do
  let _ ← waitTimeout (← st.lastRun.get) timeoutMs      -- same as goalsAt
  let some d ← st.doc.get | return none
  let (rc, tk) ← mkRequestContext d
  let id ← st.nextReq.modifyGet fun n => (n, n + 1)
  st.inflight.modify fun i => { tokens := i.tokens.push (id, tk) }
  try
    let task ← match ← ((act d).run rc).toBaseIO with
      | .ok t => pure t
      | .error e =>
        unless isCancellation e do st.lastError.set (some s!"request: {e.message}")
        return none
    match ← waitTimeout task.task timeoutMs with
    | some (.ok v) =>
      if (← st.doc.get).any (·.gen == d.gen) then return some v else return none
    | some (.error e) =>
      unless isCancellation e do st.lastError.set (some s!"request: {e.message}")
      return none
    | none => tk.cancelByCancelRequest; return none
  finally
    st.inflight.modify fun i => { tokens := i.tokens.filter (·.1 != id) }

/-! ### Hover -/

/-- Splits the hover markdown of the server. The first fenced `lean` block is the signature. The
text after the first `***` line is the docstring (which can end with the `*import M*` line that the
server adds). -/
def splitHover (md : String) : String × String :=
  let fence := "```"
  match md.splitOn "\n" with
  | first :: rest =>
    if first == fence ++ "lean" then
      let sig := rest.takeWhile (· != fence)
      let after := (rest.dropWhile (· != fence)).drop 1
      let doc := match after with
        | "***" :: d => d
        | d => d
      ("\n".intercalate sig, ("\n".intercalate doc).trimAscii.toString)
    else ("", md.trimAscii.toString)
  | [] => ("", "")

/-- `Engine.hoverAt`: the hover handler of the toolchain, split into signature and docstring. It
waits up to the goal timeout. -/
def hoverAt (st : State) (pos : Pos) : IO (Option HoverInfo) := do
  let r ← runRequest st (timeoutMs := st.goalTimeoutMs) fun d =>
    FileWorker.handleHover {
      textDocument := ⟨d.dmeta.uri⟩, position := pos.toLsp d.dmeta.text }
  let some (some h) := r | return none
  let some d ← st.doc.get | return none
  let text := d.dmeta.text
  let (signature, doc) := splitHover h.contents.value
  let range := match h.range? with
    | some r => Range.ofLsp text r
    | none => ⟨pos, pos⟩
  return some { signature, doc, range }

end Ideil.Engine.Embedded
