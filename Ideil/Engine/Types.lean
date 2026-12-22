/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean.Data.Lsp
import Lean.Server.Utils
import Ideil.Kernel.Types
import Ideil.Rt.CheckedWrite

/-!
# Engine interface

An `Engine` elaborates one Lean document and answers questions about it. The questions are about
diagnostics, goals, hovers, definitions, completions, semantic tokens, the outline, and references
and renames. They are also about the declaration status, code actions, kernel checks and the
scratchpad. There are three implementations:

* `Ideil.Engine.Embedded`: elaborates in this process through `Lean.Language.Lean.process`.
* `Ideil.Engine.Supervised`: runs the embedded engine in a child process (`ideil-engine --serve`,
  `Ideil.Engine.Worker`), and replaces that process when it must import again. It answers each field
  that the embedded engine answers.
* `Ideil.Engine.External`: drives Lean's own language server (`lean --server`, with the plugin
  of lean-beam on 4.36 and newer) over LSP. It answers each field for which the server has a request
  (`Ideil.Engine.External.Nav`, `Ideil.Engine.Beam`). The features that only IDEiL's own engine
  has tell this (`Ideil.Engine.External.Limits`).

Each field after the first eight has a default that answers "unsupported" (`none`, `#[]`). Thus, an
engine does what it can, and the editor shows less without a failure.

## Main definitions

* `Engine`: the interface, a structure of `IO` functions (closures over the state of the engine).
* `Pos`, `Range`: positions in codepoints, and their conversions to UTF-8 offsets and LSP positions
  (`Pos.toUtf8`, `Pos.ofLsp`, …).
* The answer types: `Diagnostic`, `Goals`, `StructuredGoals`, `HoverInfo`, `Location`,
  `Completions`, `Tokens`, `Symbol`, `DeclStatuses`, `AuditDecl`, `GoalTermHover`, `CodeAction`.
  They are plain data with JSON instances. Thus, the supervised engine sends them over its pipe
  without change.
* The fixed answers of the scratchpad (`scratchNotReadyMsg`, `scratchTimeoutMsg`, …). Also
  `guardEmbeddedScratch`, which refuses commands that run code in the editor's own process.

## Thread contract

It is safe to call each field of `Engine` from a single UI thread. Calls never give out internal
mutable state, and elaboration occurs in background tasks.

* `openDoc`, `update`, `status` and `diagnostics` never block on elaboration.
* `goalsAt` and `waitIdle` block at most for their timeout.
* `restart` and `shutdown` can block for a short time (the process teardown, at most a few seconds).

More than one background task can call the *query* fields at the same time. These are `goalsAt`,
`hoverAt`, `definitionAt`, `completionsAt`, `semanticTokens`, `symbols`, `referencesAt`, `renameAt`,
`goalsStructuredAt`, `declStatus`, `auditDecls`, `hoverGoalTerm` and `codeActionsAt`. *Mutations*
(`openDoc`, `update`, `restart`, `shutdown`) are single-threaded: call them from one thread only.

For the embedded engine, this is true for three reasons. The snapshot tree is immutable. Each
request gets a new `EditableDocument` and new Meta state. The only shared writes are sets of an
`IO.Ref`. An `update` cancels the requests in progress of the embedded engine (they then answer
`none`).

## Positions

`Pos` is a 0-based line and a 0-based *codepoint* column (not UTF-8 bytes, not UTF-16 units). Lines
are split on `\n`. The engines normalize `\r\n` to `\n` before the elaboration, which keeps the
logical line and column numbers.
-/

namespace Ideil.Engine

/-- 0-based line, 0-based Unicode codepoint column. -/
structure Pos where
  /-- The 0-based line. -/
  line : Nat
  /-- The 0-based column, in codepoints. -/
  col : Nat
  deriving BEq, Repr, Inhabited, Ord, DecidableEq, Lean.ToJson, Lean.FromJson

instance : ToString Pos := ⟨fun p => s!"{p.line}:{p.col}"⟩

/-- Half-open range `[start, stop)`. -/
structure Range where
  /-- The first position inside the range. -/
  start : Pos
  /-- The first position after the range. -/
  stop : Pos
  deriving BEq, Repr, Inhabited, Ord, Lean.ToJson, Lean.FromJson

/-- The severity of a diagnostic. The `information` and `hint` of LSP both map to `info`. -/
inductive Severity where
  /-- An error (also a message without a severity). -/
  | error
  /-- A warning. -/
  | warning
  /-- Information or a hint. -/
  | info
  deriving BEq, Repr, Inhabited, Ord, Lean.ToJson, Lean.FromJson

instance : ToString Severity where
  toString
    | .error => "error"
    | .warning => "warning"
    | .info => "info"

/-- What Lean tagged a message with (read from the `Lean.Message` before conversion).
`goalsAccomplished` messages are silent: they are never in `Engine.diagnostics`. -/
inductive DiagTag where
  /-- The silent message Lean logs on a declaration whose proof is complete. -/
  | goalsAccomplished
  /-- A declaration uses `sorry`. -/
  | hasSorry
  /-- Unsolved goals (`Tactic.unsolvedGoals`). -/
  | unsolvedGoals
  /-- The unused-variables linter's warning. -/
  | unusedVariable
  /-- A deprecation warning. -/
  | deprecated
  deriving BEq, Repr, Inhabited, Ord, Lean.ToJson, Lean.FromJson

/-- One message of the elaborator, in this document's codepoint positions. -/
structure Diagnostic where
  /-- Full semantic range of the message (not truncated to one line). -/
  range : Range
  /-- The message's severity. -/
  severity : Severity
  /-- A plain-text message. It can contain newlines. -/
  message : String
  /-- Lean's tag on the message, if it is one IDEiL cares about. -/
  tag? : Option DiagTag := none
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/--
Goals at a position. `goals = #[]` means "no goals" (proof finished there).
Each entry is the usual pretty-printed `h : t ⊢ goal` text.
-/
structure Goals where
  /-- The goals, each pretty-printed with its hypotheses. -/
  goals : Array String
  /-- True when no tactic goal was found and this is the expected type of the
  term under the cursor instead (one entry). -/
  isTermGoal : Bool := false
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- An engine's state as the status bar shows it (`Engine.status`). -/
structure EngineStatus where
  /-- The elaboration of the current version is not finished. -/
  busy : Bool
  /-- The 0-based line that is in elaboration now, if known. -/
  progressLine : Option Nat
  /-- Last engine-level failure (crashed server, exception in elaboration driver). -/
  lastError : Option String
  /-- The engine name for people, for example `embedded` or `lean --server (pid 123)`. -/
  label : String
  /-- A one-time note for the message line (`worker restarted at N MB`). It is cleared after it is
  read. -/
  note? : Option String := none
  /-- The worker of the current document stopped, and answers nothing until the document is edited.
  (In the external engine, the cause is imports that do not build, or a crash each time that the
  worker starts.) Its diagnostics are final, and the document is not checked. -/
  stopped : Bool := false
  /-- The document version whose check this engine states as finished.

  * The running engine says this about the version that it was last given. For a child process, the
    value comes from the live child for that version. It is never inferred from `busy = false`.
  * It is `none` during the elaboration, before the first document, and after a failure at the
    engine level. It is also `none` whenever the engine does not run. That is, its worker ended, or
    was replaced and did not answer yet, or the engine was shut down.

  A document is shown as checked only on this value. -/
  finished : Option Nat := none
  /-- The number of the engine run that this status is from (`Engine.runs`). `finished` is the
  statement of the process of that run, and of no other process. A reader can keep the number of an
  earlier status and then find a different number. The reader then knows that all that the engine
  said before came from a process that is gone (the imports were loaded again after it). -/
  run : Nat := 0
  /-- The import that the check in `finished` rests on: the time (ns) at which the engine started
  it. Each import of the document has another number, also one for the same modules: an engine
  imports again when a comment or an empty line above an import moves it. An edit below the header
  and a refresh keep the import. It is `none` without a finished check, and for an engine that does
  not know its imports (the external one). -/
  imported? : Option Nat := none
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The state that tells if the build products that the current check of an engine was calculated
against are still the files on disk (`Engine.inputs`). These are the `.olean` files of each module
that the header of the document imported, outside the toolchain's own library. They are
compared by path, modification time and size, as they were when the header was imported. -/
inductive InputsState where
  /-- The engine does not track its inputs (the external engine), or has no finished header. -/
  | untracked
  /-- All `count` tracked files are as they were when the header was imported. -/
  | unchanged (count : Nat)
  /-- A tracked file changed or went away, or was written when the header was imported (`what` is
  the name of its module). The check describes inputs that are no longer the files on disk. -/
  | changed (what : String)
  /-- Every listed file is as it was, but the engine could not list every build product that the
  check imported (`why`). An example is a module whose build product it cannot find on the search
  path. A change of such a product goes unseen, so the check is not confirmed as current. -/
  | incomplete (why : String)
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- Which of the listed inputs a question about them (`Engine.inputs`) looks at again. The list of
an engine has two parts, by the folder of each file:

* **own**: the build products of the workspace's own modules and of its dependencies outside
  `.lake/packages`, Lake's records of their builds and the files of Lake's artifact cache for them:
  every listed file that is not under the `.lake/packages` folder of the workspace, and every file
  when the document itself is under that folder (`Embedded.packagesTest`);
* **packages**: the build products under the `.lake/packages` folder of the workspace (the packages
  that Lake cloned or downloaded), with their records and their files in Lake's artifact cache.

The native libraries of the project that the process loaded are looked at in every question. An
answer `unchanged` states that the files of the part asked are as they were now, and that the other
part was so the last time it was looked at. A change found in either part stays a change for the
rest of that import. -/
inductive InputsScope where
  /-- Both parts: every listed file. -/
  | all
  /-- The files that are not under the `.lake/packages` folder of the workspace. -/
  | own
  /-- The files under the `.lake/packages` folder of the workspace. -/
  | packages
  deriving BEq, DecidableEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The modules that an import loaded, direct and transitive, each with its `.olean`
(`Engine.loadedModules`). Those of the toolchain are not in it, and those of the libraries that come
with the app are named apart. A file counts as one of theirs only by its real path. -/
structure LoadedModules where
  /-- The number of the import (`EngineStatus.imported?`), or `0` when the import that the engine
  has is not over. -/
  importAt : Nat
  /-- True when the import loaded: each module that is in none of the lists came from the library of
  the toolchain then. After a header that did not load, the document has the error. -/
  imported : Bool := false
  /-- The modules whose `.olean` is at the module's path under a folder, for each such folder. -/
  folders : Array (System.FilePath × Array String) := #[]
  /-- Each other module, and its `.olean`. The path is empty when the search path does not lead to
  one. -/
  files : Array (String × System.FilePath) := #[]
  /-- The modules that came from the libraries of the app, each with its `.olean`. -/
  app : Array (String × System.FilePath) := #[]
  /-- A number made from the files outside the toolchain that the import read, in the order in which
  Lean lists the modules, each with its modification time and size. Two imports with different
  files, or with the same files in another order, have different numbers. It is `0` when the files
  are not known. -/
  stamp : UInt64 := 0
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-! ### Editor-feature data -/

/-- The hover at a position: what the language server shows (the signature and the docstring). -/
structure HoverInfo where
  /-- The Lean-code part (type signature or term type), as plain text, with lines that Lean already
  laid out at 120 columns. It can be empty when only a docstring exists. -/
  signature : String
  /-- The docstring (the markdown source as written). The UI decides how to render it. -/
  doc : String
  /-- Source range of the hovered syntax. -/
  range : Range
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- A definition target (`Engine.definitionAt`, `GoalTermHover.defOf?`). -/
structure Location where
  /-- The source file of the target. For this file and for binders, this is the path of the open
  document. If not, it is the `.lean` file of the module, found by `Ideil.Engine.SrcPath`. It is
  empty (`""`) when the source of the module was not found. `module?` then still names the module,
  so the UI can say "definition is in module M (source not found)". -/
  path : System.FilePath
  /-- Whole declaration. -/
  range : Range
  /-- The name itself (where the cursor goes). -/
  selection : Range
  /-- `none` for the current file and for binders. -/
  module? : Option Lean.Name := none
  /-- True if the elaborator/parser fallback (`locationLinksDefault`) produced the link, not the
  term. -/
  isFallback : Bool := false
  /-- When the source of `module?` was not found: the `.olean` file that the search path leads to
  for it (`Lean.findOLean`), if any. Its folder tells where the module comes from: the project's
  own build, a package of the project, or the toolchain (`Ideil.UI.DocsUrl.moduleOfBuildProduct?`).
  -/
  buildProduct? : Option System.FilePath := none
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- A declaration a workspace symbol search found (`Engine.workspaceSymbols`). -/
structure WorkspaceSymbol where
  /-- Its name, as the language server shows it. -/
  name : String
  /-- Its source file. -/
  path : System.FilePath
  /-- The 0-based line its name starts on. -/
  line : Nat
  /-- The column its name starts at, in UTF-16 code units (LSP's): converted with the line's text
  when the declaration is opened. -/
  character : Nat
  deriving BEq, Repr, Inhabited

/-- What a completion item is, as the icon of the completion list shows it. It is mapped from the
LSP item kind. -/
inductive CompletionKind where
  /-- A keyword. -/
  | keyword
  /-- A function, method or constructor. -/
  | function
  /-- A variable. -/
  | variable
  /-- A structure field or property. -/
  | field
  /-- A namespace (LSP's `module`). -/
  | namespace
  /-- A type: class, structure, interface, enumeration or type parameter. -/
  | type
  /-- A tactic (a keyword item that carries documentation). -/
  | tactic
  /-- Anything else. -/
  | other
  /-- A theorem (Lean sends theorems with LSP's `event` kind). -/
  | theorem
  /-- A constant. -/
  | constant
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The kind's name as the UI shows it (`theorem` and `constant` included). -/
def CompletionKind.name : CompletionKind → String
  | .keyword => "keyword" | .function => "function" | .variable => "variable" | .field => "field"
  | .namespace => "namespace" | .type => "type" | .tactic => "tactic" | .other => "other"
  | .theorem => "theorem" | .constant => "constant"

/-- One completion candidate. -/
structure CompletionItem where
  /-- The text shown in the list (the identifier or keyword). -/
  label : String
  /-- What the item is. -/
  kind : CompletionKind
  /-- The type signature. Only the first `resolveTop` items have it. -/
  detail? : Option String := none
  /-- Text to insert when it differs from `label`. -/
  insertText? : Option String := none
  /-- Range of the partial identifier this item replaces (from Lean's `textEdit?`). -/
  replace? : Option Range := none
  /-- The sort key Lean sent, if any. -/
  sortText? : Option String := none
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The answer to `Engine.completionsAt`. -/
structure Completions where
  /-- The candidates, already sorted (`sortText?`, then `label`) and truncated to `maxItems`. -/
  items : Array CompletionItem
  /-- The flag of Lean: the list is not complete, and more typed text can bring other items. -/
  isIncomplete : Bool
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- What a semantic token is, from the LSP token type (`leanSorryLike` is `sorryLike`). -/
inductive TokenKind where
  /-- A keyword. -/
  | keyword
  /-- A variable. -/
  | variable
  /-- A property (structure field). -/
  | property
  /-- A function. -/
  | function
  /-- `sorry` and the like (Lean's `leanSorryLike`). -/
  | sorryLike
  /-- Any other token type. -/
  | other
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The kind's name (the constructor's). -/
def TokenKind.name : TokenKind → String
  | .keyword => "keyword" | .variable => "variable" | .property => "property"
  | .function => "function" | .sorryLike => "sorryLike" | .other => "other"

/-- One semantic token. `col` and `len` are in codepoints, and a token never goes across a newline.
-/
structure Token where
  /-- The 0-based line. -/
  line : Nat
  /-- The 0-based start column, in codepoints. -/
  col : Nat
  /-- The length, in codepoints. -/
  len : Nat
  /-- What the token is. -/
  kind : TokenKind
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The semantic tokens of a document's elaborated prefix (`Engine.semanticTokens`). -/
structure Tokens where
  /-- Sorted by (line, col), with no overlaps. -/
  tokens : Array Token
  /-- Document version the tokens describe. -/
  version : Nat
  /-- The tokens cover the file up to this line (not included). Later lines are not elaborated yet.
  -/
  coveredThroughLine : Nat
  /-- True if the whole file is elaborated, so `tokens` covers all of it. -/
  complete : Bool
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- What an outline entry is. -/
inductive SymbolKind where
  /-- A `namespace … end` block. -/
  | namespace
  /-- A `section … end` block. -/
  | section
  /-- A declaration. -/
  | declaration
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The kind's name (the constructor's). -/
def SymbolKind.name : SymbolKind → String
  | .namespace => "namespace" | .section => "section" | .declaration => "declaration"

/-- An outline entry, in preorder with its nesting depth. The list is flat, and the UI draws an
indented list. -/
structure Symbol where
  /-- The name as the outline shows it. -/
  name : String
  /-- What the entry is. -/
  kind : SymbolKind
  /-- The whole block or declaration. -/
  range : Range
  /-- The name itself (where Go to Symbol puts the cursor). -/
  selection : Range
  /-- Nesting depth, 0 at the top level. -/
  depth : Nat
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- What a span of printed goal text is: the innermost delaborator tag's expression
(`Embedded.kindOfInfo`), or `keyword` for one of `Embedded.spanKeywords`. -/
inductive SpanKind where
  /-- A constant (also the head constant of an application, and a projection's field). -/
  | const (name : Lean.Name)
  /-- A local hypothesis or variable (a free variable). -/
  | «local»
  /-- A keyword of the printed syntax. -/
  | keyword
  /-- A sort (`Prop`, `Type u`). -/
  | sort
  /-- A literal, also a numeral `OfNat.ofNat _ n _`. -/
  | literal
  /-- A metavariable. -/
  | mvar
  /-- Any other tagged term. -/
  | other
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- `[start, stop)` in codepoints on one printed line. The spans of a line are sorted, do not
overlap, and never cover leading or trailing blanks. Text that no span covers has no kind. -/
structure Span where
  /-- The first codepoint column of the span. -/
  start : Nat
  /-- The first codepoint column after the span. -/
  stop : Nat
  /-- What the span's text is. -/
  kind : SpanKind
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- One hypothesis bundle of a structured goal (more than one name with one shared type). -/
structure Hyp where
  /-- The hypotheses' user names. -/
  names : Array String
  /-- The type, laid out at the requested width. -/
  type : String
  /-- The value of a `let` hypothesis, laid out like `type`. -/
  value? : Option String := none
  /-- True if the type is a class (an instance hypothesis). -/
  isInstance : Bool := false
  /-- Not in the tactic state before the tactic (shown when the cursor is after it). -/
  isInserted : Bool := false
  /-- Gone in the tactic state after the tactic (shown when the cursor is before it). -/
  isRemoved : Bool := false
  /-- The spans of `type`, one array for each line of `type.splitOn "\n"`. It is `#[]` unless the
  caller asks for spans (`goalsStructuredAt … (spans := true)`). -/
  typeSpans : Array (Array Span) := #[]
  /-- Spans of `value?`, aligned like `typeSpans`. -/
  valueSpans : Array (Array Span) := #[]
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- One goal of a structured tactic state, as the infoview shows it. -/
structure Goal where
  /-- The goal's case name (`case foo`), if it has one. -/
  userName? : Option String := none
  /-- The hypotheses, in context order. -/
  hyps : Array Hyp
  /-- The target, laid out at the requested width. -/
  type : String
  /-- The marker printed before the target: `⊢ `, or `∣ ` for a `conv` goal. -/
  goalPrefix : String := "⊢ "
  /-- Not among the goals before the tactic (shown when the cursor is after it). -/
  isInserted : Bool := false
  /-- Gone after the tactic (shown when the cursor is before it). -/
  isRemoved : Bool := false
  /-- Spans of `type`, one array per line of `type.splitOn "\n"` (`#[]` unless asked for). -/
  typeSpans : Array (Array Span) := #[]
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The goals at a position, structured for the infoview (`Engine.goalsStructuredAt`). -/
structure StructuredGoals where
  /-- The goals. The array is empty when no goals are left. -/
  goals : Array Goal
  /-- True if no tactic goal was found: the one entry is the expected type of the term at the
  position. -/
  isTermGoal : Bool := false
  /-- For term goals: the term's range (the infoview highlights it). -/
  termRange? : Option Range := none
  /-- True if `goals` is empty, and the declaration around the position carries the (silent)
  `goalsAccomplished` message of Lean. -/
  accomplished : Bool := false
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- One text replacement. The replacements do not overlap and are sorted by range. -/
structure TextEdit where
  /-- The text replaced. -/
  range : Range
  /-- The replacement. -/
  newText : String
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- What kind of command a declaration is. -/
inductive DeclKind where
  /-- A `theorem`. -/
  | theorem
  /-- A `def`. -/
  | definition
  /-- An `abbrev`. -/
  | abbrev
  /-- An `example`. -/
  | example
  /-- An `instance`. -/
  | instance
  /-- An `inductive`. -/
  | inductive
  /-- A `structure` or `class`. -/
  | structure
  /-- An `axiom`. -/
  | axiom
  /-- An `opaque`. -/
  | opaque
  /-- Any other declaration command. -/
  | other
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- A declaration's state, worst first: `Embedded.classify` picks the first that applies. -/
inductive DeclState where
  /-- Not elaborated yet. -/
  | pending
  /-- An error inside the declaration. -/
  | error
  /-- It uses `sorry` (a `sorry` message, or `sorryAx` among its axioms). -/
  | sorry
  /-- A warning inside the declaration. -/
  | warning
  /-- The proof is complete (Lean's silent `goalsAccomplished` message). -/
  | accomplished
  /-- Elaborated without a message. -/
  | ok
  deriving BEq, Repr, Inhabited, Ord, Lean.ToJson, Lean.FromJson

/-- The verdict of the kernel on a declaration. The engines answer `notRun`. The editor fills in the
result of a kernel check. -/
inductive KernelState where
  /-- No kernel check ran. -/
  | notRun
  /-- A check is in progress. -/
  | pending
  /-- The kernel accepted the declaration. -/
  | verified
  /-- The kernel rejected it. -/
  | failed
  /-- The verified re-check rejected the file without a name of a constant of this declaration. It
  is not known if the declaration depends on what was rejected, so the declaration is not shown as
  proved. -/
  | fileRejected
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The status of one declaration of the document (an entry of `DeclStatuses`). -/
structure DeclStatus where
  /-- As written, never qualified with a namespace. Mutual members are separate entries. Anonymous
  instances get the name `instance : C α`. -/
  name : String
  /-- The constants that the declaration added, fully qualified (`#[]` for `example`, when pending,
  or on error). -/
  constants : Array Lean.Name := #[]
  /-- What kind of command it is. -/
  kind : DeclKind
  /-- The whole declaration. -/
  range : Range
  /-- Its name (where the cursor goes). -/
  selection : Range
  /-- The elaboration state. -/
  status : DeclState
  /-- The kernel's verdict. -/
  kernel : KernelState := .notRun
  /-- `collectAxioms` over `constants`, sorted, deduplicated. -/
  axioms : Array Lean.Name := #[]
  /-- The reasons why the re-check does not judge all of the declaration. A reason is an `unsafe`
  constant or a `partial` body among the constants that it introduced. A different reason is an
  `example`, which introduces none. It is empty when each constant that it introduced goes into the
  export. -/
  unjudged : Array Kernel.Verify.UnjudgedKind := #[]
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The declaration status of a document version (`Engine.declStatus`). -/
structure DeclStatuses where
  /-- Sorted by `range.start`. -/
  decls : Array DeclStatus
  /-- The document version described. -/
  version : Nat
  /-- 0-based. Declarations that start at or after this line are `pending`. -/
  coveredThroughLine : Nat
  /-- True if the whole version is elaborated. -/
  complete : Bool
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- A declaration that can supply roots for a separate export. The declaration must have
elaborated, introduce constants, and depend on no axiom. -/
def DeclStatus.canCheckPart (d : DeclStatus) : Bool :=
  (d.status == .ok || d.status == .accomplished || d.status == .warning) &&
    d.axioms.isEmpty && d.unjudged.isEmpty && !d.constants.isEmpty

/-- Whether the separate check covers this declaration of the fresh status table. The original
decline stays on record. The separate check must have accepted the export, with a census covering
the submitted roots and all constants of the declaration among them. -/
def recoveryVerified (whole subset : Kernel.Verify.Verdict) (ds : DeclStatuses)
    (roots : Std.HashSet Lean.Name) (d : DeclStatus) : Bool :=
  whole.canCheckPart && subset.checker == .conLeche && subset.outcome == .accepted &&
    subset.code == some 0 && subset.judged == roots.size && 0 < subset.judged &&
    subset.judged ≤ subset.records && subset.records ≤ subset.accepted && ds.complete &&
    d.canCheckPart && d.constants.all roots.contains

/-- A checker verdict and the declaration statuses of the elaboration it judged.
The statuses are absent when the elaboration did not finish. -/
structure Checked extends Ideil.Kernel.Verify.Verdict where
  /-- The source ranges and constants from the same snapshots as the export. -/
  statuses? : Option DeclStatuses := none
  /-- A separate run on the named roots from this same elaboration, after a decline for
  placeholders. It never changes the outcome of the check of the whole export. -/
  part? : Option (Kernel.Verify.Verdict × Array Lean.Name) := none
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- One constant of the file for the Comparator audit (`Engine.auditDecls`). -/
structure AuditDecl where
  /-- Fully qualified. -/
  name : Lean.Name
  /-- What kind of command declared it. -/
  kind : DeclKind
  /-- 0-based line of the declaration (`findDeclarationRanges?`). -/
  line : Nat
  /-- `ppExpr` of the type at width 120 in the final environment, root namespace, no `open`s. -/
  typeText : String
  /-- `axioms.contains ``sorryAx`. -/
  hasSorry : Bool
  /-- `collectAxioms`, sorted, deduplicated. -/
  axioms : Array Lean.Name := #[]
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The printed part of a goal that a position refers to. It is the target, the type of hypothesis
`i`, or the `let` value of hypothesis `i`. (`i` is an index into `Goal.hyps`, that is, a bundle.) -/
inductive GoalPart where
  /-- The goal's target. -/
  | target
  /-- The type of hypothesis bundle `i`. -/
  | hyp (i : Nat)
  /-- The `let` value of hypothesis bundle `i`. -/
  | value (i : Nat)
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- What `Engine.hoverGoalTerm` reports for one span of printed goal text. -/
structure GoalTermHover where
  /-- `const`, `local`, `sort`, `literal` or `mvar` (the span's `SpanKind`). -/
  kind : String
  /-- The constant's full name (`const`) or the local's user name (`local`). -/
  name? : Option String := none
  /-- The term's type, `ppExpr` at the requested width. -/
  typeText : String
  /-- The constant's docstring, if it has one. -/
  doc? : Option String := none
  /-- `const`: where the constant is defined (resolved like `definitionAt`). -/
  defOf? : Option Location := none
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- A code action on the current document (`Engine.codeActionsAt`). These are the providers of Lean
(`Try this`, `#guard_msgs`, …) normalized to the edits of this document. Also IDEiL's own
unused-variable fix. -/
structure CodeAction where
  /-- The title the menu shows. -/
  title : String
  /-- LSP kind (`quickfix`, `refactor`, …). -/
  kind? : Option String := none
  /-- True if the provider marked it as the preferred fix. -/
  isPreferred : Bool := false
  /-- This document only, in codepoints, with no overlaps, sorted in decreasing order by start. -/
  edits : Array TextEdit := #[]
  /-- The reason why the action cannot be applied (`overlapping edits`, `edits another file`, or the
  provider's own `disabled` reason). `edits` is then `#[]`. -/
  unavailable? : Option String := none
  /-- An IDEiL action with no edit of its own (`Try exact? here`). When you select it, it asks for
  the code actions at this position, where the engine runs the search. -/
  runAt? : Option Pos := none
  deriving BEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The limit on one `exact?` run of the `Try exact? here` action, in ms. The first search in a
worker builds the library-search tree (about 10 s for Mathlib). Thus, the limit is six goal timeouts
(30 s by default), not one. -/
def exactTimeoutMs (goalTimeoutMs : Nat) : Nat := 6 * goalTimeoutMs

/-- One Lean engine for one document. See the module docstring for the thread contract. The first
eight fields are required, and each later field has "unsupported" as its default. -/
structure Engine where
  /-- Opens the document and makes it the current one (version 0). Most engines hold one document
  and replace it. The external engine keeps the documents opened before until `closeDoc` (the server
  of Lean keeps a worker for each open file). It makes a document that it already holds the current
  one again, without an elaboration. It does not block. -/
  openDoc : System.FilePath → String → IO Unit
  /-- Replaces the full text. `version` must increase. It does not block. -/
  update : (version : Nat) → (text : String) → IO Unit
  /-- Replaces the full text as `update` does, and elaborates every command of it afresh: nothing is
  taken from an earlier run of a command (the header's import is kept when the header is unchanged).
  The editor sends a text that came from the disk (a file reloaded) this way, as an open does. An
  engine without the feature updates. It does not block. -/
  refresh : (version : Nat) → (text : String) → IO Unit := update
  /-- The current status (busy, progress, last error, label, one-time note). It does not block,
  because it only reads state. -/
  status : IO EngineStatus
  /-- The latest known diagnostics for the newest version that has diagnostics, sorted by range and
  then by message. It does not block. When `busy`, the list can be partial. When the engine has
  finished a fresh elaboration of exactly the current version's text (`verify`), they are that
  elaboration's. -/
  diagnostics : IO (Array Diagnostic)
  /-- The goals at `pos` in the current version. It blocks up to the goal timeout of the engine
  (default 5 s). The result is `none` when nothing is there or the timeout occurred. -/
  goalsAt : Pos → IO (Option Goals)
  /-- Wait until the current version is fully elaborated. True on success. -/
  waitIdle : (timeoutMs : Nat) → IO Bool
  /-- Throw away all state (and the child process) and re-elaborate. -/
  restart : IO Unit
  /-- End the engine: an orderly shutdown of its child process, if it has one, with bounded
  waits and a kill last. The engine is not used afterwards. -/
  shutdown : IO Unit
  /-- The environments of the current version after it is fully elaborated. The result is `none`
  when the engine is busy, and always for engines that do not elaborate in this process. It does not
  block. -/
  elabResult : IO (Option Kernel.ElabResult) := pure none
  /-- Embedded and supervised. The signature and the doc under the cursor. The result is `none` for
  nothing there, a timeout, or an engine without the feature. It blocks for at most the goal
  timeout. -/
  hoverAt : Pos → IO (Option HoverInfo) := fun _ => pure none
  /-- Embedded and supervised. The definition targets, `#[]` when not known. Targets in the
  toolchain, Mathlib and packages are resolved to source files through `Ideil.Engine.SrcPath`. (The
  `documentUriFromModule?` of Lean cannot see the sysroot from this binary.) -/
  definitionAt : Pos → IO (Array Location) := fun _ => pure #[]
  /-- Embedded and supervised. `maxItems` items after the sort. The first `resolveTop` items get
  `detail?`. -/
  completionsAt : Pos → (maxItems : Nat := 200) → (resolveTop : Nat := 20) →
    IO (Option Completions) := fun _ _ _ => pure none
  /-- Embedded and supervised. The semantic tokens of the finished prefix of the current version. It
  does not block, except for the processor hand-off. -/
  semanticTokens : IO (Option Tokens) := pure none
  /-- All three engines. Outline of the finished prefix (the external engine: the server's
  `textDocument/documentSymbol`). -/
  symbols : IO (Array Symbol) := pure #[]
  /-- Embedded and supervised. Definition + usages of the identifier under the cursor, this
  file only. -/
  referencesAt : Pos → IO (Array Range) := fun _ => pure #[]
  /-- External. Each use of the identifier under the cursor in each file that the language server
  knows, the declaration included. The server knows its index of the built modules and the open
  documents. The result is `none` for the engines that answer for this file only (`referencesAt`).
  The editor then reads the uses in the other files from their `.ilean`. -/
  projectReferencesAt : Pos → IO (Option (Array Location)) := fun _ => pure none
  /-- External. The declarations of the whole workspace that match a query, from the language
  server's own index (`workspace/symbol`), best first. The result is `none` for the engines without
  such an index. The editor then reads the `.ilean` files of the built modules
  (`Ideil.Project.WorkspaceSymbols`). -/
  workspaceSymbols : (query : String) → IO (Option (Array WorkspaceSymbol)) := fun _ => pure none
  /-- Embedded and supervised. The rename edits in the file. The result is `none` when the
  identifier is not defined in this file (an imported constant) or nothing is under the cursor. -/
  renameAt : Pos → (newName : String) → IO (Option (Array TextEdit)) := fun _ _ => pure none
  /-- Embedded and supervised. The structured goals printed at `width`, with the same lookup as
  `goalsAt`. With `spans`, each type and value also carries its `Span`s. -/
  goalsStructuredAt : Pos → (width : Nat := 120) → (spans : Bool := false) →
    IO (Option StructuredGoals) := fun _ _ _ => pure none
  /-- Embedded and supervised. The status of each declaration of the current version. It never waits
  for the elaboration (commands that are not finished are `pending`). -/
  declStatus : IO (Option DeclStatuses) := pure none
  /-- Embedded and supervised. The file's constants and error count for the audit. With `text`, they
  are those of a fresh elaboration of exactly `text` as the current document's file (as `verify`
  elaborates it); without, those of the current version. It waits up to the goal timeout for the
  current version, and the result is `none` if that elaboration does not finish. -/
  auditDecls : (text : Option String) →
    IO (Option (Array AuditDecl × Nat)) := fun _ => pure none
  /-- The re-check of `text`, the saved text of the current document's file: an elaboration of
  exactly `text` that takes nothing from an earlier run of a command, then its constants exported
  and `checker` run on them (`Ideil.Kernel.Verify.check`). When the current version's run is such
  an elaboration of `text` (an open or a restart, not edited since) and has finished, that run is
  judged. Else the engine elaborates `text` beside its current run, with the header's import shared
  when the header is unchanged; the current run goes on serving the editor meanwhile. A later
  `verify`, or a version of another text, supersedes a re-check in progress: its verdict is then an
  error that says so, never an acceptance. The result is `none` for the external engine. It runs
  for a long time. -/
  verify : (text : String) → Ideil.Kernel.Verify.Checker → (timeoutMs : Nat) →
    IO (Option Checked) := fun _ _ _ => pure none
  /-- The hover for the term printed at codepoint `(line, col)` of `part` of goal `goalIdx` of
  `goalsStructuredAt pos width` (with the same `width` and the same goal order). The result is
  `none` for blank, `other` or keyword text, an old index, or an engine without the feature
  (external). It is lazy: one request for each hover. -/
  hoverGoalTerm : Pos → (goalIdx : Nat) → GoalPart → (line col : Nat) → (width : Nat := 120) →
    IO (Option GoalTermHover) := fun _ _ _ _ _ _ => pure none
  /-- The code actions whose range intersects `range` (embedded and supervised, and `#[]` for the
  external engine). It blocks for at most the goal timeout (`exact?` can take seconds). -/
  codeActionsAt : Range → IO (Array CodeAction) := fun _ => pure #[]
  /-- The scratchpad. It elaborates `text` (commands such as `#eval` and `#check`) in the command
  state after the last command of the current document. When the file has no command, it uses the
  header state. It returns the messages of Lean as diagnostics, with positions in `text`. Embedded
  and supervised, and `#[]` for the external engine.

  It waits up to the goal timeout for the elaboration of the file to finish, and then answers
  `scratchNotReadyMsg` (an error at 0:0). It blocks when the commands run. `#eval` runs in the
  process (in the worker when supervised). Two goal timeouts limit a runaway `#eval`, which is
  reported (`scratchTimeoutMsg`). Its task continues to run until the engine is restarted (Ctrl-R)
  or the stuck rule of the supervised worker replaces the worker. -/
  evalScratch : (text : String) → IO (Array Diagnostic) := fun _ => pure #[]
  /-- Supervised. `true` parks the worker of the engine when its document is not the active one (its
  threads go to the priority of utility, `Ideil.Rt.Qos`). `false` makes it active again (the
  priority of user-initiated, which is how a worker starts). It does not block, and does nothing for
  the other engines. -/
  setParked : Bool → IO Unit := fun _ => pure ()
  /-- The resident memory (MB) of the process in which this engine runs its document, as last
  sampled. (The watchdog of the supervised engine samples its worker every few seconds.) The result
  is `none` before the first sample. It is also `none` for the engines without their own process. It
  does not block, because it only reads state. -/
  memoryMb : IO (Option Nat) := pure none
  /-- External. Closes a document opened before (`openDoc`) that no tab holds now. The server ends
  its worker. It does nothing for the engines that hold one document. It does not block. -/
  closeDoc : System.FilePath → IO Unit := fun _ => pure ()
  /-- Embedded and supervised. The build products that the current check imported are still the
  files on disk (`InputsState`). It does one `stat` for each listed file of the part `scope` asks
  for (`InputsScope`), and for each native library that the process loaded. This occurs in the
  process of the engine (the worker when supervised), never on the frame of the caller. The result
  is `untracked` for the external engine and without a finished header. It throws when a supervised
  worker gives no answer (it ended, is stopped, or hangs). -/
  inputs : InputsScope → IO InputsState := fun _ => pure .untracked
  /-- Embedded and supervised. The native libraries that the process of this engine loaded (Lake's
  `dynlibs`) or gave to an import to load (the plugins), in that order: the record that `inputs`
  checks (`Embedded.loadedLibs`). A plugin whose load failed stays in the record, and the header
  has the error of the load. The result is empty for the external engine. It throws when a
  supervised worker gives no answer. -/
  loadedLibs : IO (Array System.FilePath) := pure #[]
  /-- Embedded and supervised. The modules that the import of the current document loaded, with
  their files (`LoadedModules`). A mark needs an answer of Lake that names each of them. The result
  is `none` for the external engine. It throws when a supervised worker gives no answer. -/
  loadedModules : IO (Option LoadedModules) := pure none
  /-- The number of processes that this engine started for its document up to now. This is the
  number of its present run (`EngineStatus.run` is this number as of that status). The supervised
  engine counts its workers. Each of these starts a new run, whose process imports the modules of
  the header again:

  * a restart;
  * an open that starts a new worker;
  * an edit of the header;
  * a worker that the engine replaced by itself (its memory limit, a loop that did not stop).

  The result is `0` for the engines that never start a process again unless they are told to
  (`restart`, `openDoc`). It does not block, only reads state, and takes nothing from the engine
  (different from `status`, which gives its note one time). -/
  runs : IO Nat := pure 0

/-! ### Scratchpad answers -/

/-- The start of both scratch timeout answers (`isScratchTimeout`). -/
def scratchTimeoutPrefix : String := "scratch evaluation did not finish in"

/-- The scratch answer when the elaboration of the current version is not finished. -/
def scratchNotReadyMsg : String := "file still elaborating, try again"

/-- The scratch answer when the commands did not finish in `ms`. (In the embedded engine, the task
continues to run until Ctrl-R.) -/
def scratchTimeoutMsg (ms : Nat) : String :=
  s!"{scratchTimeoutPrefix} {ms} ms (a runaway #eval? Ctrl-R restarts the engine)"

/-- The supervised engine's timeout answer: the worker that ran the runaway was replaced. -/
def scratchTimeoutRestartedMsg (ms : Nat) : String :=
  s!"{scratchTimeoutPrefix} {ms} ms (a runaway #eval?); the worker was restarted"

/-- True if `d` is a scratch timeout answer (in one of its two texts). -/
def isScratchTimeout (d : Diagnostic) : Bool := d.message.startsWith scratchTimeoutPrefix

/-- The answer of the supervised engine when the memory of the worker grew by more than `cap` MB
(`IDEIL_SCRATCH_RSS_MB`) during a scratch evaluation. The worker was replaced at `rss` MB. -/
def scratchRssRestartedMsg (rss cap : Nat) : String :=
  s!"scratch evaluation stopped: the worker exceeded {cap} MB of growth (RSS {rss} MB) \
    and was restarted"

/-- True if `d` is a memory-cap answer (`scratchRssRestartedMsg`). -/
def isScratchRssRestart (d : Diagnostic) : Bool :=
  d.message.startsWith "scratch evaluation stopped: the worker exceeded"

/-- The in-process (embedded) engine's answer to a scratch text that runs code
(`scratchRunsCode`). -/
def embeddedEvalRefusedMsg : String :=
  "commands and tactics that run code do not run in the embedded engine (use the default \
   supervised engine); #check/#print/#reduce work"

/-- The line `l` without its `--` comment. The first `--` of the line starts the comment only when
it begins the line or follows white space (no token begins with `--`, so a `--` glued to the text
before it can be part of a token that the text declares, such as `<--`), no `"` comes before it or
after it (a string of this line, or one that began on an earlier line and closes on this one), no
`«` comes before it and no `»` after it (a name in guillemets), no block comment or doc comment
opens before it or with it (a slash and a dash), and no block comment closes after it (a dash and a
slash): in a token, a string, a name or a block comment, `--` starts no comment. Where it cannot
tell, the whole line is kept, so that a test of its words errs on the side of finding a command. -/
def codeOfLine (l : String) : String :=
  let has (s p : String) : Bool := (s.splitOn p).length > 1
  match l.splitOn "--" with
  | before :: after :: rest =>
    let tail := "--".intercalate (after :: rest)
    if before.toList.getLast?.any (!·.isWhitespace) || before.contains '"' || tail.contains '"' ||
        before.contains '«' || tail.contains '»' || has (before ++ "-") "/-" || has tail "-/" then l
    else before
  | _ => l

/-- True if `c` can continue a name: a letter, a digit, `_`, `'`, `!`, `?`, a subscript or
the `.` between the parts of a name (`Lean.isIdRest`). -/
def continuesName (c : Char) : Bool :=
  Lean.isIdRest c || c == '.'

/-- The code of `text` (each line without its `--` comment, `codeOfLine`), with every character
that cannot continue a name (`continuesName`) but `#` made a space, and a space before each `#`. -/
def codeSpaced (text : String) : String :=
  let code := "\n".intercalate (text.splitOn "\n" |>.map codeOfLine)
  code.foldl (init := "") fun acc c =>
    if c == '#' then acc ++ " #" else acc.push (if continuesName c then c else ' ')

/-- The words of `text` outside its `--` comments (`codeOfLine`): a word ends at every character
that cannot continue a name (`continuesName`), and a `#` always begins one. So
`set_option maxRecDepth 600 in#cad part`, `/- note -/#cad part` and `#cad«part»` each have the
word `#cad`. A word inside a string literal or a block comment is a word too, so a test of the
words for a command errs on the side of finding it. -/
def codeWords (text : String) : List String :=
  (codeSpaced text).splitOn " " |>.filter (!·.isEmpty)

/-- `code` with each block comment and doc comment (from a slash and a dash to the dash and slash
that close it, nested ones too, or to the end) made one space. A slash and a dash inside a string
are taken as the start of a comment too, which can hide text, so a test reads `code` as it is as
well. -/
def withoutBlockComments (code : String) : String := Id.run do
  let mut out : Array Char := #[]
  let mut depth := 0
  let mut prev : Option Char := none
  for c in code.toList do
    if depth == 0 then
      if prev == some '/' && c == '-' then
        out := out.pop.push ' '
        depth := 1
        prev := none
        continue
      out := out.push c
    else if prev == some '/' && c == '-' then
      depth := depth + 1
      prev := none
      continue
    else if prev == some '-' && c == '/' then
      depth := depth - 1
      prev := none
      continue
    prev := some c
  return String.ofList out.toList

/-- True if `text` passes the option `native` to a tactic, as `decide +native` or
`(config := { native := true })` do, which run compiled code of the text: `+native` or
`native :=` in its code (`codeOfLine`), not followed by more of a name; or holds the word
`decide` (not as a field before `:=`) and gives options as a whole anywhere (`(config := …)`),
whose `native` field need not be named (`⟨false, true, true, false⟩`, or a definition of the
text), also after other options (`decide -kernel (config := cfg)`). The code is read as it is and
without its block comments (`withoutBlockComments`), and each of the two without guillemets, so
that `«native»`, `+«native»`, `«config»` and a comment before the options are seen. -/
def passesNative (text : String) : Bool :=
  let code := "\n".intercalate (text.splitOn "\n" |>.map codeOfLine)
  let unquoted (s : String) : String := (s.replace "«" "").replace "»" ""
  let plain := withoutBlockComments code
  [code, unquoted code, plain, unquoted plain].any fun code =>
    -- the text after each occurrence of `word` that no more of a name comes before or after
    let after (word : String) : List (List Char) :=
      let parts := code.splitOn word
      (List.range (parts.length - 1)).filterMap fun i =>
        let rest := (parts[i + 1]!).toList
        if (parts[i]!).toList.getLast?.any continuesName || rest.head?.any continuesName then none
        else some rest
    let parts := code.splitOn "native"
    let native := (List.range (parts.length - 1)).any fun i =>
      let before := (parts[i]!).toList.reverse.dropWhile Char.isWhitespace
      let rest := (parts[i + 1]!).toList
      rest.head?.all (!continuesName ·) &&
        (before.head? == some '+' ||
          (before.head?.all (!continuesName ·) &&
            (rest.dropWhile Char.isWhitespace).take 2 == [':', '=']))
    -- options as a whole: `config` after an opening parenthesis, not followed by more of a name
    let parts := code.splitOn "config"
    let config := (List.range (parts.length - 1)).any fun i =>
      let before := (parts[i]!).toList.reverse.dropWhile Char.isWhitespace
      before.head? == some '(' && (parts[i + 1]!).toList.head?.all (!continuesName ·)
    -- `decide` as a tactic: not a field name before `:=`
    let tactic := (after "decide").any fun rest =>
      (rest.dropWhile Char.isWhitespace).head? != some ':'
    native || (config && tactic)

/-- True if `text` holds a command, a term or a tactic that runs compiled or interpreted code of the
text in the process of the engine while the text is elaborated. The test goes by the words of the
text (`codeWords`) that it lists: a word that starts with `#eval` (`#eval`, `#eval!`) or with
`#cad` (the command of the library `CadView`, which runs leancad in a task that cannot be
stopped); `run_cmd`, `run_elab`, `run_meta`, `run_tac`, `by_elab` or `#guard` (the same
evaluation with a different name, as a command, a tactic or a term); `native_decide`, a word that
starts with `bv_decide` or `bv_check` (which run the compiled code of their check and a solver, or
read a proof from a file), a word that starts with `#widget` and `show_panel_widgets` (which
evaluate the widget, a term of the text, and its props), the attribute `widget_module` (which
evaluates the module it is given), `include_str` (which evaluates the term of its path), and the
option `native` of `decide`, also inside options given as a whole (`passesNative`). A word anywhere
counts, also after `… in` or glued to the word before it; a string literal or a block comment that
holds such a word counts too (it is refused, which does no harm). The macros and elaborators that a
text defines or imports also run while it is elaborated: the trust rules cover them, not this
test. -/
def scratchRunsCode (text : String) : Bool :=
  let words := codeWords text
  passesNative text || words.any fun w =>
    w.startsWith "#eval" || w.startsWith "#cad" || w == "run_cmd" || w == "run_elab" ||
      w == "run_meta" || w == "run_tac" || w == "by_elab" || w == "#guard" ||
      w == "native_decide" || w.startsWith "bv_decide" || w.startsWith "bv_check" ||
      w.startsWith "#widget" || w == "show_panel_widgets" || w == "widget_module" ||
      w == "include_str"

/-- An error diagnostic at the start of the scratch text (`scratchNotReadyMsg` and friends). -/
def scratchError (msg : String) : Diagnostic :=
  { range := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, severity := .error, message := msg }

/-- The scratchpad of the embedded engine in the app. A command that runs code is refused before it
runs (`embeddedEvalRefusedMsg`), and the other commands go to `eval`. A runaway `#eval` in the app's
own process cannot be stopped (there is no thread kill, and Ctrl-R does not stop its growth). It
makes the app grow by about 5 GB/s. A slow `#cad` goes on in the app's process after its wait in
the same way. -/
def guardEmbeddedScratch (eval : String → IO (Array Diagnostic)) (text : String) :
    IO (Array Diagnostic) :=
  if scratchRunsCode text then return #[scratchError embeddedEvalRefusedMsg] else eval text

/-! ### Position conversions and shared helpers -/

open Lean

/-- Codepoint `Pos` to a UTF-8 offset into `text`. -/
def Pos.toUtf8 (text : FileMap) (p : Pos) : String.Pos.Raw :=
  text.ofPosition ⟨p.line + 1, p.col⟩

/-- A UTF-8 offset into `text` to a codepoint `Pos`. -/
def Pos.ofUtf8 (text : FileMap) (b : String.Pos.Raw) : Pos :=
  let p := text.toPosition b
  ⟨p.line - 1, p.column⟩

/-- Codepoint `Pos` to an LSP position (UTF-16 units) in `text`. -/
def Pos.toLsp (text : FileMap) (p : Pos) : Lsp.Position :=
  text.leanPosToLspPos ⟨p.line + 1, p.col⟩

/-- An LSP position (UTF-16 units) in `text` to a codepoint `Pos`. -/
def Pos.ofLsp (text : FileMap) (p : Lsp.Position) : Pos :=
  Pos.ofUtf8 text (text.lspPosToUtf8Pos p)

/-- An LSP range in `text` to a codepoint `Range`. -/
def Range.ofLsp (text : FileMap) (r : Lsp.Range) : Range :=
  ⟨Pos.ofLsp text r.start, Pos.ofLsp text r.end⟩

/-- Converts an LSP diagnostic (UTF-16 positions in `text`) to ours.
Uses `fullRange?` (untruncated) when present. Silent diagnostics are dropped
unless `keepSilent`. -/
def Diagnostic.ofLsp? (text : FileMap) (d : Lsp.Diagnostic) (tag? : Option DiagTag := none)
    (keepSilent := false) : Option Diagnostic :=
  if !keepSilent && d.isSilent?.getD false then none else
  let severity := match d.severity? with
    | some .error | none => Severity.error
    | some .warning => .warning
    | some .information | some .hint => .info
  some { range := Range.ofLsp text (d.fullRange?.getD d.range), severity, message := d.message,
         tag? }

/-- `ds` sorted by range, then by message. -/
def sortDiagnostics (ds : Array Diagnostic) : Array Diagnostic :=
  ds.qsort fun a b =>
    match compare a.range b.range with
    | .lt => true
    | .gt => false
    | .eq => a.message < b.message

/-- Polls `t` until it finishes or `timeoutMs` elapses. -/
def waitTimeout {α : Type} (t : Task α) (timeoutMs : Nat) : IO (Option α) := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  let mut sleep : UInt32 := 1
  repeat
    if ← IO.hasFinished t then return some t.get
    if (← IO.monoMsNow) ≥ deadline then return none
    IO.sleep sleep
    sleep := min 20 (sleep * 2)
  return none

/-- The `file://` URI of the document at `path`: that of its physical path
(`Ideil.Rt.IO.physicalPath`). Thus a document has one URI for each spelling of its path, and keeps
it when the first save makes its file. -/
def pathToUri (path : System.FilePath) : IO Lsp.DocumentUri :=
  return System.Uri.pathToUri (← Ideil.Rt.IO.physicalPath path)

/-! ### Where a setup holds, and the question about an import -/

/-- Where the Lake settings of an engine hold. An engine keeps the options, the search path and the
libraries of the app that it was created with, and it can be asked to elaborate again later, or to
move to another file. An import of the CAD library compares this with the project of the document
that is open then, and asks Lake about the document itself (`ImportRequest`,
`Embedded.setupImports`). -/
inductive SetupScope where
  /-- For the files outside each project. They have no Lake settings. -/
  | loose
  /-- For no file: Lake did not confirm them. `why` is its reason, as the user gets it. -/
  | unconfirmed (why : String)
  /-- For the files of the project whose folder has the physical path `root`
  (`Ideil.Rt.IO.physicalPath`), so that each spelling of the folder gives the same value.
  `settings` is a hash of the project's settings files as Lake read them. `cad` is true if the
  engine has the CAD library that comes with the app. A project with a copy of its own does not get
  that one. -/
  | project (root : String) (settings : UInt64) (cad : Bool)
  deriving BEq, Repr, Inhabited, ToJson, FromJson

namespace SetupScope

/-- The option that takes the scope to the import, beside the project's own options. The import
removes it before it runs anything of the file or of the project. -/
def key : Name := `weak.ideilCadSetup

/-- `opts` with the scope `s`, in place of any value that a lakefile gives `key`. -/
def addTo (s : SetupScope) (opts : LeanOptions) : LeanOptions :=
  ⟨opts.values.insert key (.ofString (toJson s).compress)⟩

/-- The scope that `opts` carries (`addTo`). The result is `none` without one, for an engine that no
lookup of a project made, and `unconfirmed` for a value that is not a scope. -/
def of? (opts : Options) : Option SetupScope :=
  if opts.contains key then
    some <| (Json.parse (opts.get key "") >>= fromJson?).toOption.getD <|
      .unconfirmed "the engine's own record of them does not read"
  else none

end SetupScope

/-- The question that an engine asks before an import that reaches the CAD library, about the header
that it is about to import. -/
structure ImportRequest where
  /-- Where the settings of the engine hold. -/
  scope : SetupScope
  /-- The path that the document was opened at. -/
  path : System.FilePath
  /-- The header of the text, which need not be the one on disk. -/
  header : ModuleHeader
  /-- Why nobody waits for the answer any more, when that is so. The question ends then. -/
  over? : IO (Option String) := pure none

/-- What Lake gives a file, in the form in which an engine gets it when it is created. -/
structure ImportSetup where
  /-- The options of the file, without the scope (`SetupScope.key`). -/
  options : LeanOptions := {}
  /-- The plugin libraries of the file's imports. -/
  plugins : Array System.FilePath := #[]
  /-- The other shared libraries of the file's imports. -/
  dynlibs : Array System.FilePath := #[]
  /-- The modules that Lake checked for the file and has in its artifact cache, each with Lake's two
  groups of files (`Ideil.Project.SetupResult.importArts`). -/
  importArts : Array (String × Array (Array System.FilePath)) := #[]
  /-- The other modules that Lake checked for the file, each with its `.olean` at the place where a
  search path leads to it. -/
  pathModules : Array (String × System.FilePath) := #[]
  deriving Repr, Inhabited

/-- The answer to an `ImportRequest`. -/
inductive ImportAnswer where
  /-- The document is outside each project, as the engine is: there is no answer of Lake. -/
  | loose
  /-- Lake takes every import of the header as up to date, and gives this setup. -/
  | current (setup : ImportSetup)
  /-- Lake does not, or it gave no answer. `why` is the reason, as the user gets it. -/
  | refused (why : String)
  /-- The settings of the engine are not those of the document. `why` is what differs. An engine
  that is made afresh for the document can have them. -/
  | moved (why : String)
  deriving Repr, Inhabited

end Ideil.Engine
