/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Engine
import Ideil.Project.Engines
import Ideil.Kernel.Verify
import Ideil.Engine.Embedded.Status
import Ideil.Core.Version
import Ideil.Rt.Qos
import Ideil.Project.AutoBlueprint
import Ideil.Project.CodeSite
import Ideil.Project.Scaffold

/-!
# The `ideil-engine` tool

The `ideil-engine` executable. With `--serve`, it is the worker of the supervised engine
(`Ideil.Engine.Worker`: newline-delimited JSON on stdin and stdout, see `Ideil.Engine.Protocol`).
Else it runs one query against a file through an `Ideil.Engine.Engine`, without a UI. It prints the
answer in a stable text form, which `tests/engine/run.sh` compares against expected output.

    ideil-engine [--engine E] [--timeout MS] [--verbose] [--loaded-libs] --diags FILE
    ideil-engine [--engine E] [--timeout MS] --inputs FILE
    ideil-engine [--engine E] [--timeout MS] --goals L:C FILE
    ideil-engine [--engine E] [--timeout MS] --hover L:C FILE
    ideil-engine [--engine E] [--timeout MS] --goals-structured L:C FILE [--width W] [--spans]
    ideil-engine [--engine E] [--timeout MS] --def L:C FILE
    ideil-engine [--engine E] [--timeout MS] --refs L:C FILE
    ideil-engine [--engine E] [--timeout MS] --rename L:C NEW FILE
    ideil-engine [--engine E] [--timeout MS] --symbols FILE
    ideil-engine [--engine E] [--timeout MS] --tokens FILE
    ideil-engine [--engine E] [--timeout MS] --complete L:C FILE [--top N]
    ideil-engine [--engine E] [--timeout MS] --decl-status FILE
    ideil-engine [--engine E] [--timeout MS] --audit FILE
    ideil-engine [--engine E] [--timeout MS] --hover-goal L:C G t|h<i>|v<i> LINE:COL FILE
    ideil-engine [--engine E] [--timeout MS] --code-actions L:C FILE
    ideil-engine [--engine E] [--timeout MS] --scratch TEXT FILE
    ideil-engine [--engine E] [--timeout MS] --scenario FILE
    ideil-engine [--engine embedded|supervised] [--checker con-leche|off] --check FILE
    ideil-engine [--engine E] --header-cycles N FILE
    ideil-engine [--engine supervised] [--timeout MS] --watch N FILE [--then FILE2]
    ideil-engine --export FILE
    ideil-engine --check-export EXPORT NAMES
    ideil-engine --auto-blueprint DIR [--force] [--compat] [--dump FILE]
    ideil-engine --code-site DIR [--force]
    ideil-engine --create-blueprint DIR [--folder NAME]
    ideil-engine --runtime-pins
    ideil-engine --runtime-check [DIR]
    ideil-engine --serve [--search-path P]* [--dynlib D]* [--src-root R]* [--interp]
                         [--goal-timeout MS]

`E` is `embedded` (the default), `supervised` or `external`. `--engine supervised` runs the
embedded engine in a worker process (`Ideil.Engine.Supervised`). This is the shared-runtime worker
`ideil-engine-rt` next to this executable, or `ideil-engine --serve` itself
(`Ideil.Engine.SharedRuntime.workerCommand`). The one-time message of a fallback is printed as
`engine note: …`. Its output is that of the embedded engine.

`--runtime-pins` prints the runtime libraries that IDEiL was built against. `--runtime-check`
checks the installed ones against them. It does the check two times, the second from the kept
verdict, with the time that each took.

`Ideil.Project.Engines` creates the engine, as in the editor. Inside a Lake workspace, the external
server runs in the root with the toolchain of the project. The embedded engine then gets the search
path of Lake. Outside a workspace, the server runs next to the file, and the embedded engine uses
the sysroot.

## Re-check and memory modes

`--check` elaborates FILE, exports the constants of the file itself, and runs con-leche on them. It
prints the verdict line, and exits with one of these codes (`Ideil.Kernel.Verify.Verdict.exitCode`,
with the rule `Ideil.Kernel.Verify.judge`):

* 0: accepted;
* 1: rejected;
* 2: declined;
* 3: no answer, an error, or no checker;
* 4: a timeout.

When Lake gave no answer for FILE, the re-check gives no verdict. The `project:` lines on standard
error give the reason. Then `--check` exits 3, and `--export` exits 2. `--export` prints the NDJSON
that `--check` checks. It always uses the in-process embedded engine, because it uses the
environment in this process. `--check` goes through `Engine.verify`, so `--engine supervised` runs
it in the worker. Any other engine name uses the in-process embedded engine.

`--check-export EXPORT NAMES` judges an export that a different program wrote by the same rule.
An example is the export of the proofs gate, made with the `leanexport` of the toolchain. `NAMES`
lists the constants that the export must hold, one printed name on each line. It prints the
verdict line, and exits as `--check` does (`Ideil.Kernel.Verify.checkExport`).

`--header-cycles N` (the memory check) opens FILE. Then N times, it comments out or restores the
first `import` line of the file and waits for idle. It prints
`cycle i: parentRss=<MB> workerPid=<pid> workerRss=<MB>` (from `ps`, or `-` without a worker).

`--watch N FILE [--then FILE2]` (the watchdog test) does these steps:

1. It opens FILE and waits for idle (at most the timeout, then it continues).
2. If FILE2 is given, it replaces the text by that of FILE2. This occurs after
   `IDEIL_WATCH_THEN_MS` ms (default 0). With `IDEIL_WATCH_THEN_LINE=L`, it occurs after the engine
   is busy at line L or later.
3. It prints every 250 ms for N seconds:
   `t=<ms> pid=<worker pid> busy=<bool> cpu=<worker CPU ms> note=<one-shot note or ->`.

`--then FILE2` with any other query opens FILE, waits for idle, then opens FILE2. The embedded
and supervised engines resolve a new project before opening the second file. Within one
workspace they retain the engine if the settings apply. The query concerns FILE2.
`--scenario` runs a fixed sequence (an
edit, its revert, a header change, its revert, a restart), and prints the state after each step.

## Auto-blueprint

`--auto-blueprint DIR` runs `Ideil.Project.AutoBlueprint.run` on the project at `DIR`. It uses a
worker started for it, or the `lean --run` of the toolchain of the project. Workspace trust
applies, and so does the cache of `IDEIL_AUTOBP`. It prints these lines:

    root: <root>
    route: worker (shared runtime, N plugins) | worker (built-in) | lean --run (<toolchain>) | cache
    modules: N (extracted E, cached C); documents D; skipped S; unbuilt U
    declarations: X; edges: Y (statement A, proof B); sorry-here K; depends-on-sorry L
    data: <cache folder> | memory
    timing: import I ms; extract X ms; total T ms

Then it prints one `skipped: <module> (<reason>)` line and one `unbuilt: <module>` line for each
such module, and one `unproved: <reason>` line when a module is not known to be up to date with its
source. That line names the command that helps. These options apply:

* `--force` reads each module again;
* `--compat` adds `compat: declarations P; edges Q`, the counts of the first research experiment
  over the modules read;
* `--dump FILE` writes the data of each module as one JSON array.

Exit codes: 0 done, 2 failed, 3 refused by workspace trust (`message:` gives the reason).

`--code-site DIR [--force]` generates the blueprint site of the project from its code
(`Ideil.Project.CodeSite.generate`). It uses the auto-blueprint data above, and the informal
statements. It prints these lines:

    message: <the message line>
    statements: blueprint M; tex T; attribute A; docstring D; none N
    site: <the site's pages>

It prints `site:` only when a site was generated. The counts are those of the data, also when no
generator is found. The exit codes are as for `--auto-blueprint`.

`--create-blueprint DIR [--folder NAME]` writes a Verso blueprint for the project at `DIR` into a
new folder next to its library. It uses the data of its generated site
(`Ideil.Project.Scaffold.create`, **Blueprint: Create from Code**). It prints `created: <folder>`
and `message: <the message line>`. When the folder exists, it writes nothing and prints
`exists: <folder>` and `free: <a free name>` (exit 4). The exit code is 0 for created, 3 for
refused by workspace trust, and 2 for refused for a different reason.

## Output of the queries

`--hover` prints the hovered range `L:C-L:C`, the signature lines, a `---` line and the docstring
lines (or `none`).

`--goals-structured` prints these lines for each goal:

* `case name` (if there is one);
* one line for each hypothesis bundle, `names : type` (or `names : type := value`), with an
  ` [inst]` suffix for instances;
* the `⊢ type` line.

A `[+] ` or `[-] ` prefix marks hypotheses and goals that are new in, or gone after, the tactic.
`---` separates goals. Term goals start with an `expected type: L:C-L:C` line. An `accomplished`
line follows when there are no goals and the enclosing declaration carries the `goalsAccomplished`
of Lean. With `--spans`, each hypothesis or target line is followed by indented
` @<k>: s-e kind[(name)] …` lines. There is one such line for each printed line `k` of the type
(`@v<k>:` for a `let` value). `k`, `s` and `e` are 0-based codepoints into the type text, `[s, e)`.

`--hover-goal` prints the kind and name of the term at `LINE:COL` (0-based, as in the `@<k>` lines)
of a part of goal `G`. The part is `t` (the target), `h<i>` (hypothesis bundle `i`) or `v<i>` (its
`let` value). It then prints its type, `---`, its docstring and a `def <location>` line (or `none`).

`--def` prints one line for each target, `<path> L:C-L:C sel L:C-L:C [module] [fallback]`. The
module is there when the target is in a different file, and `fallback` is for the fallback of the
elaborator. In the path, the toolchain directory is `$SYSROOT`, the workspace root is `$ROOT` and
the directory of the file is `$DIR`. This is the order of preference. Thus the output does not
depend on the machine. A module whose source was not found has an empty path.

These queries print `none` when there is nothing:

* `--refs` prints one `L:C-L:C` range on each line;
* `--rename` prints one `L:C-L:C -> text` edit on each line (descending);
* `--symbols` prints one `<2*depth spaces>name kind L:C-L:C` line for each outline entry.

`--tokens` prints one `L:C+len kind` line for each semantic token (length in codepoints). Then it
prints `covered=<line> complete=<bool>` (`covered` is 0-based, as in `Tokens.coveredThroughLine`).

`--complete` prints `incomplete=<bool>`, then `label<TAB>kind<TAB>detail` for the first N items
(`--top N`, default 20). These are also the resolved items.

`--decl-status` prints one line for each declaration:
`L:C-L:C sel L:C-L:C <kind> <name> <status>[ kernel=<state>][ axioms=a,b][ consts=x,y]
[ unjudged=k,…]`. `kernel=` is there only when the kernel ran. `unjudged=` names what the re-check
does not include (`unsafe`, `partial`, `example`). Then it prints
`covered=<line> complete=<bool>`.

`--audit` prints `name<TAB>kind<TAB>line<TAB>sorry=<bool><TAB>axioms=a,b<TAB>type` for each
constant of the file (1-based line, type newlines as `⏎`).

`--code-actions` prints `title<TAB>kind<TAB>preferred=<bool>[<TAB>unavailable: why]` for each
action at the cursor. Then it prints `  L:C-L:C -> text` for each edit (descending), or `none`.

`--scratch TEXT` elaborates TEXT (`#eval`, `#check`, …, with real newlines between the commands)
after the last command of FILE (`Engine.evalScratch`). It prints one `L:C severity: message` line
for each message, or `none`. The positions are 1-based in TEXT, and newlines in the message are
written as `⏎`.

With `--engine external`, the features that only the engines of IDEiL have (`--decl-status`,
`--audit`, `--hover-goal`) print `unavailable` and exit 0. The other queries ask the language
server of the project: hover, definition, references, rename, tokens, completion, code actions,
symbols, and the scratchpad on lean-beam. A query that its server does not answer prints
`unavailable: <why>` and exits 0.

Positions are 1-based (line and codepoint column) on the command line and in the output. Exit
codes:

* 0: success;
* 1: usage error;
* 2: engine failure or timeout;
* 3: answered, but without the settings of the project. Lake gave no answer for the file: its
  lookup failed, took too long, or named imports that are not built. Two `project:` lines on
  standard error say so. `--diags` also gives 3, with one such line and no messages, when the
  settings or the imports changed meanwhile, or when `CadView` cannot measure over the imports.

Every line that the program prints (but the NDJSON of `--export`, which is meant for a file and
whose strings JSON escapes) goes through `printSafe` or `eprintSafe`: the names, messages, goals
and texts of the checked file and its project reach the user's terminal with each control
character as its picture (`Ideil.Term.Screen.safeLines`), and keep their lines and tab-separated
columns.
-/

open Ideil.Engine

/-- Prints `s` and a line break on standard output as `Ideil.Term.Screen.safeLines` shows it. The
names, messages, goals and texts that this program prints come from the checked file and its
project, and the user's terminal reads them: each control character in them reaches that terminal
as its picture, while the lines and the tab-separated columns stay. -/
def printSafe (s : String) : IO Unit := IO.println (Ideil.Term.Screen.safeLines s)

/-- `printSafe` on standard error. -/
def eprintSafe (s : String) : IO Unit := IO.eprintln (Ideil.Term.Screen.safeLines s)

/-- `text` with each DEL and C1 control (U+007F to U+009F) written as its JSON escape `\u00XX`,
for the NDJSON of `--export` on standard output. Lean's JSON writer escapes only the C0 controls,
and the user's terminal can read a C1 control as the start of an escape sequence (U+009B is
`CSI`). JSON reads the escape as the same character, and outside its strings a JSON text holds no
such character, so the text stays the same JSON. -/
def jsonEscapeHigh (text : String) : String :=
  text.foldl (init := "") fun acc c =>
    if 0x7f ≤ c.toNat && c.toNat ≤ 0x9f then acc ++ "\\u00" ++ Ideil.Core.Hex.hexLower c.toNat 2
    else acc.push c

/-- The parsed command line (everything but `--serve`). -/
structure Args where
  /-- `--engine`: `embedded`, `supervised` or `external`. -/
  engine : String := "embedded"
  /-- `--timeout`: the goal timeout and the wait for idle (ms). -/
  timeoutMs : Nat := 60000
  /-- `--diags`: print the diagnostics. -/
  diags : Bool := false
  /-- `--inputs`: print the engine's answer about the build products its check imported
  (`Engine.inputs`, `inputsLine`). -/
  inputs : Bool := false
  /-- `--loaded-libs`: after the diagnostics (`--diags`) or the inputs (`--inputs`), print each
  native library that the engine's process loaded or gave to an import to load
  (`Engine.loadedLibs`) as `loaded: PATH`. -/
  loadedLibs : Bool := false
  /-- `--goals L:C`: print the plain goals there. -/
  goals? : Option Pos := none
  /-- The file the query is about. -/
  file? : Option System.FilePath := none
  /-- `--verbose`: timings and the engine's label on stderr. -/
  verbose : Bool := false
  /-- `--scenario`: run the edit / header change / restart sequence. -/
  scenario : Bool := false
  /-- `--check`: run `checker` on the file's exported constants. -/
  check : Bool := false
  /-- `--checker`: the external checker for `--check`. -/
  checker : Ideil.Kernel.Verify.Checker := .conLeche
  /-- `--export`: print the NDJSON export. -/
  exportOnly : Bool := false
  /-- `--hover L:C`. -/
  hover? : Option Pos := none
  /-- `--goals-structured L:C`. -/
  goals2? : Option Pos := none
  /-- `--width`: the width structured goals are printed at (at least 10). -/
  width : Nat := 120
  /-- `--spans`: print the spans of structured goals. -/
  spans : Bool := false
  /-- `--def L:C`. -/
  def? : Option Pos := none
  /-- `--refs L:C`. -/
  refs? : Option Pos := none
  /-- `--rename L:C NEW`. -/
  rename? : Option (Pos × String) := none
  /-- `--symbols`. -/
  symbols : Bool := false
  /-- `--tokens`. -/
  tokens : Bool := false
  /-- `--complete L:C`. -/
  complete? : Option Pos := none
  /-- `--top`: how many completion items are resolved and printed. -/
  top : Nat := 20
  /-- `--decl-status`. -/
  declStatus : Bool := false
  /-- `--audit`. -/
  audit : Bool := false
  /-- `--header-cycles N`. -/
  headerCycles? : Option Nat := none
  /-- `--watch N`: seconds to watch the worker. -/
  watch? : Option Nat := none
  /-- `--then FILE2`: the second file (see the module docstring). -/
  then? : Option System.FilePath := none
  /-- `--hover-goal L:C G P LINE:COL`: position, goal index, part, line and column. -/
  hoverGoal? : Option (Pos × Nat × GoalPart × Nat × Nat) := none
  /-- `--code-actions L:C`. -/
  codeActions? : Option Pos := none
  /-- `--scratch TEXT`. -/
  scratch? : Option String := none

/-- The usage text printed on a usage error: every mode of the module docstring's list. -/
def usage : String :=
  "usage: ideil-engine [--engine embedded|supervised|external] [--timeout MS] [--verbose] \
   [--loaded-libs] (--diags FILE | --inputs FILE | --goals L:C FILE | --hover L:C FILE | \
   --goals-structured L:C FILE [--width W] [--spans] | --def L:C FILE | --refs L:C FILE | \
   --rename L:C NEW FILE | --symbols FILE | --tokens FILE | --complete L:C FILE [--top N] | \
   --decl-status FILE | --audit FILE | --hover-goal L:C G t|h<i>|v<i> LINE:COL FILE | \
   --code-actions L:C FILE | --scratch TEXT FILE | --scenario FILE | --check FILE | \
   --header-cycles N FILE | --watch N FILE) [--then FILE2] \
   [--checker con-leche|off]\n\
   \x20      ideil-engine --export FILE\n\
   \x20      ideil-engine --check-export EXPORT NAMES\n\
   \x20      ideil-engine --auto-blueprint DIR [--force] [--compat] [--dump FILE]\n\
   \x20      ideil-engine --code-site DIR [--force]\n\
   \x20      ideil-engine --create-blueprint DIR [--folder NAME]\n\
   \x20      ideil-engine --runtime-pins | --runtime-check [DIR]\n\
   \x20      ideil-engine --serve [--search-path P]* [--dynlib D]* [--src-root R]* \
   [--interp] [--goal-timeout MS]"

/-- A 1-based `L:C` as a 0-based `Pos`. The result is `none` unless both are numbers ≥ 1. -/
def parsePos (s : String) : Option Pos := do
  match s.splitOn ":" with
  | [l, c] =>
    let l ← l.toNat?
    let c ← c.toNat?
    guard (l ≥ 1 && c ≥ 1)
    return ⟨l - 1, c - 1⟩
  | _ => none

/-- A goal part: `t` | `h<i>` | `v<i>`. -/
def parseGoalPart? (s : String) : Option GoalPart :=
  if s == "t" then some .target
  else if s.startsWith "h" then (s.drop 1).toString.toNat?.map .hyp
  else if s.startsWith "v" then (s.drop 1).toString.toNat?.map .value
  else none

/-- `LINE:COL`, 0-based codepoints into the part's printed text (the `@<k>: s-e`
coordinates of `--goals-structured --spans`). -/
def parseLineCol? (s : String) : Option (Nat × Nat) := do
  match s.splitOn ":" with
  | [l, c] => return (← l.toNat?, ← c.toNat?)
  | _ => none

/-- `a` updated by the arguments. An error names the first bad argument. -/
partial def parseArgs (a : Args) : List String → Except String Args
  | [] => .ok a
  | "--engine" :: e :: rest =>
    if e == "embedded" || e == "external" || e == "supervised" then
      parseArgs { a with engine := e } rest
    else .error s!"unknown engine '{e}'"
  | "--timeout" :: t :: rest =>
    match t.toNat? with
    | some n => parseArgs { a with timeoutMs := n } rest
    | none => .error s!"bad timeout '{t}'"
  | "--verbose" :: rest => parseArgs { a with verbose := true } rest
  | "--scenario" :: f :: rest => parseArgs { a with scenario := true, file? := some f } rest
  | "--check" :: f :: rest => parseArgs { a with check := true, file? := some f } rest
  | "--export" :: f :: rest => parseArgs { a with exportOnly := true, file? := some f } rest
  | "--checker" :: c :: rest =>
    match Ideil.Kernel.Verify.Checker.parse? c with
    | some ch => parseArgs { a with checker := ch } rest
    | none => .error s!"unknown checker '{c}'"
  | "--diags" :: f :: rest => parseArgs { a with diags := true, file? := some f } rest
  | "--inputs" :: f :: rest => parseArgs { a with inputs := true, file? := some f } rest
  | "--loaded-libs" :: rest => parseArgs { a with loadedLibs := true } rest
  | "--goals" :: p :: f :: rest =>
    match parsePos p with
    | some pos => parseArgs { a with goals? := some pos, file? := some f } rest
    | none => .error s!"bad position '{p}' (expected L:C, 1-based)"
  | "--hover" :: p :: f :: rest =>
    match parsePos p with
    | some pos => parseArgs { a with hover? := some pos, file? := some f } rest
    | none => .error s!"bad position '{p}' (expected L:C, 1-based)"
  | "--goals-structured" :: p :: f :: rest =>
    match parsePos p with
    | some pos => parseArgs { a with goals2? := some pos, file? := some f } rest
    | none => .error s!"bad position '{p}' (expected L:C, 1-based)"
  | "--def" :: p :: f :: rest =>
    match parsePos p with
    | some pos => parseArgs { a with def? := some pos, file? := some f } rest
    | none => .error s!"bad position '{p}' (expected L:C, 1-based)"
  | "--refs" :: p :: f :: rest =>
    match parsePos p with
    | some pos => parseArgs { a with refs? := some pos, file? := some f } rest
    | none => .error s!"bad position '{p}' (expected L:C, 1-based)"
  | "--rename" :: p :: n :: f :: rest =>
    match parsePos p with
    | some pos => parseArgs { a with rename? := some (pos, n), file? := some f } rest
    | none => .error s!"bad position '{p}' (expected L:C, 1-based)"
  | "--symbols" :: f :: rest => parseArgs { a with symbols := true, file? := some f } rest
  | "--tokens" :: f :: rest => parseArgs { a with tokens := true, file? := some f } rest
  | "--decl-status" :: f :: rest =>
    parseArgs { a with declStatus := true, file? := some f } rest
  | "--audit" :: f :: rest => parseArgs { a with audit := true, file? := some f } rest
  | "--watch" :: n :: f :: rest =>
    match n.toNat? with
    | some k => parseArgs { a with watch? := some k, file? := some f } rest
    | none => .error s!"bad --watch '{n}'"
  | "--then" :: f :: rest => parseArgs { a with then? := some f } rest
  | "--header-cycles" :: n :: f :: rest =>
    match n.toNat? with
    | some k => parseArgs { a with headerCycles? := some k, file? := some f } rest
    | none => .error s!"bad --header-cycles '{n}'"
  | "--complete" :: p :: f :: rest =>
    match parsePos p with
    | some pos => parseArgs { a with complete? := some pos, file? := some f } rest
    | none => .error s!"bad position '{p}' (expected L:C, 1-based)"
  | "--top" :: n :: rest =>
    match n.toNat? with
    | some k => parseArgs { a with top := k } rest
    | none => .error s!"bad --top '{n}'"
  | "--hover-goal" :: p :: g :: part :: lc :: f :: rest =>
    match parsePos p, g.toNat?, parseGoalPart? part, parseLineCol? lc with
    | some pos, some gi, some gp, some (l, c) =>
      parseArgs { a with hoverGoal? := some (pos, gi, gp, l, c), file? := some f } rest
    | _, _, _, _ =>
      .error s!"bad --hover-goal arguments (expected L:C G t|h<i>|v<i> LINE:COL FILE)"
  | "--spans" :: rest => parseArgs { a with spans := true } rest
  | "--code-actions" :: p :: f :: rest =>
    match parsePos p with
    | some pos => parseArgs { a with codeActions? := some pos, file? := some f } rest
    | none => .error s!"bad position '{p}' (expected L:C, 1-based)"
  | "--scratch" :: t :: f :: rest => parseArgs { a with scratch? := some t, file? := some f } rest
  | "--width" :: w :: rest =>
    match w.toNat? with
    | some n =>
      if n ≥ 10 then parseArgs { a with width := n } rest else .error s!"bad width '{w}'"
    | none => .error s!"bad width '{w}'"
  | x :: _ => .error s!"unexpected argument '{x}'"

/-- `p` as 1-based `L:C`. -/
def fmtPos (p : Pos) : String := s!"{p.line + 1}:{p.col + 1}"

/-- `L:C-L:C severity: message`, newlines in the message as `⏎`. -/
def fmtDiag (d : Diagnostic) : String :=
  let msg := d.message.replace "\n" "⏎"
  s!"{fmtPos d.range.start}-{fmtPos d.range.stop} {d.severity}: {msg}"

/-- `r` as 1-based `L:C-L:C`. -/
def fmtRange (r : Range) : String := s!"{fmtPos r.start}-{fmtPos r.stop}"

/-- `--hover`'s output (see the module docstring). -/
def fmtHover (h : HoverInfo) : String :=
  "\n".intercalate ([fmtRange h.range] ++ (if h.signature.isEmpty then [] else [h.signature]) ++
    ["---"] ++ (if h.doc.isEmpty then [] else [h.doc]))

/-- The `[+] ` / `[-] ` prefix of an inserted / removed hypothesis or goal. -/
def marks (ins rem : Bool) : String :=
  if ins then "[+] " else if rem then "[-] " else ""

/-- A span kind as `kind[(name)]`. -/
def fmtSpanKind : SpanKind → String
  | .const n => s!"const({n})"
  | .local => "local"
  | .keyword => "keyword"
  | .sort => "sort"
  | .literal => "literal"
  | .mvar => "mvar"
  | .other => "other"

/-- One `  @<k>: s-e kind …` line for each printed line (`pre` = `""` for types, `"v"` for values).
`k`, `s` and `e` are 0-based codepoints into the type or value string, `[s, e)`. -/
def fmtSpans (pre : String) (lines : Array (Array Span)) : Array String :=
  lines.mapIdx fun k sps =>
    s!"  @{pre}{k}:" ++
      String.join (sps.toList.map fun sp => s!" {sp.start}-{sp.stop} {fmtSpanKind sp.kind}")

/-- One structured goal as `--goals-structured` prints it. -/
def fmtGoal (g : Goal) (spans := false) : String := Id.run do
  let mut ls : Array String := #[]
  if let some n := g.userName? then ls := ls.push s!"case {n}"
  for h in g.hyps do
    let names := " ".intercalate (h.names.toList.filter (· != "[anonymous]"))
    let v := match h.value? with | some v => s!" := {v}" | none => ""
    let inst := if h.isInstance then " [inst]" else ""
    ls := ls.push s!"{marks h.isInserted h.isRemoved}{names} : {h.type}{v}{inst}"
    if spans then ls := ls ++ fmtSpans "" h.typeSpans ++ fmtSpans "v" h.valueSpans
  ls := ls.push s!"{marks g.isInserted g.isRemoved}{g.goalPrefix}{g.type}"
  if spans then ls := ls ++ fmtSpans "" g.typeSpans
  return "\n".intercalate ls.toList

/-- `--goals-structured`'s output (see the module docstring). -/
def fmtStructuredGoals (gs : StructuredGoals) (spans := false) : String :=
  let body := if gs.goals.isEmpty then "no goals" else
    "\n---\n".intercalate (gs.goals.map (fmtGoal · spans)).toList
  let body := if gs.accomplished then body ++ "\naccomplished" else body
  if gs.isTermGoal then
    let r := match gs.termRange? with | some r => s!" {fmtRange r}" | none => ""
    s!"expected type:{r}\n{body}"
  else body

/-- `path` with the first matching prefix of `subst` (`(dir, "$NAME")`) replaced. -/
def substPath (subst : List (String × String)) (path : String) : String :=
  match subst.find? fun (dir, _) => path.startsWith (dir ++ "/") with
  | some (dir, name) => name ++ (path.drop dir.length).toString
  | none => path

/-- A definition target as `--def` prints it, paths substituted by `subst`. -/
def fmtLocation (subst : List (String × String)) (l : Location) : String :=
  let m := match l.module? with | some m => s!" {m}" | none => ""
  let fb := if l.isFallback then " fallback" else ""
  s!"{substPath subst l.path.toString} {fmtRange l.range} sel {fmtRange l.selection}{m}{fb}"

/-- An outline entry as `--symbols` prints it. -/
def fmtSymbol (s : Symbol) : String :=
  "".pushn ' ' (2 * s.depth) ++ s!"{s.name} {s.kind.name} {fmtRange s.range}"

/-- A semantic token as `--tokens` prints it. -/
def fmtToken (t : Token) : String :=
  s!"{t.line + 1}:{t.col + 1}+{t.len} {t.kind.name}"

/-- A completion kind as this tool prints it. Lean theorems and constants are their own kinds for
the icons of the UI. The output of this tool (the `tests/engine` goldens) calls them `other`. -/
def completionKindName : CompletionKind → String
  | .theorem | .constant => "other"
  | k => k.name

/-- A completion item as `--complete` prints it. -/
def fmtCompletion (c : CompletionItem) : String :=
  s!"{c.label}\t{completionKindName c.kind}\t{(c.detail?.getD "").replace "\n" "⏎"}"

/-- An unjudged kind as `--decl-status` prints it: `unsafe`, `partial`, `example`, `discarded`,
`unseen`. -/
def unjudgedName : Ideil.Kernel.Verify.UnjudgedKind → String
  | .unsafeDecl => "unsafe" | .partialImpl => "partial" | .exampleCmd => "example"
  | .discardedDecl => "discarded" | .unseenCmd => "unseen"

/-- A declaration's status as `--decl-status` prints it. -/
def fmtDeclStatus (d : DeclStatus) : String :=
  let names (ns : Array Lean.Name) := ",".intercalate (ns.map toString).toList
  let kernel :=
    if d.kernel == .notRun then "" else s!" kernel={Embedded.KernelState.name d.kernel}"
  let axioms := if d.axioms.isEmpty then "" else s!" axioms={names d.axioms}"
  let consts := if d.constants.isEmpty then "" else s!" consts={names d.constants}"
  let unjudged := if d.unjudged.isEmpty then ""
    else s!" unjudged={",".intercalate (d.unjudged.map unjudgedName).toList}"
  s!"{fmtRange d.range} sel {fmtRange d.selection} {Embedded.DeclKind.name d.kind} {d.name} \
    {Embedded.DeclState.name d.status}{kernel}{axioms}{consts}{unjudged}"

/-- An audit entry: `name<TAB>kind<TAB>line<TAB>sorry=<bool><TAB>axioms=a,b<TAB>type` (1-based line,
newlines in the type as `⏎`). -/
def fmtAuditDecl (d : AuditDecl) : String :=
  let axioms := ",".intercalate (d.axioms.map toString).toList
  s!"{d.name}\t{Embedded.DeclKind.name d.kind}\t{d.line + 1}\tsorry={d.hasSorry}\taxioms={axioms}\t\
    {d.typeText.replace "\n" "⏎"}"

/-- Prints each line, or `none` when there are none. -/
def printLines (ls : Array String) : IO Unit :=
  if ls.isEmpty then printSafe "none" else for l in ls do printSafe l

/-- The sequence of edit, header change and restart. It prints lines that do not depend on the
engine. -/
def scenario (eng : Engine) (a : Args) (text : String) : IO Bool := do
  let step (name : String) : IO Bool := do
    let t0 ← IO.monoMsNow
    let idle ← eng.waitIdle a.timeoutMs
    let ds ← eng.diagnostics
    let st ← eng.status
    if a.verbose then eprintSafe s!"[{st.label}] {name}: {(← IO.monoMsNow) - t0}ms"
    printSafe s!"{name}: idle={idle} busy={st.busy} diags={ds.size} error={st.lastError.isSome}"
    for d in ds do printSafe s!"  {fmtDiag d}"
    return idle && st.lastError.isNone
  let mut ok ← step "open"
  eng.update 1 (text ++ "\nexample : 2 + 2 = 5 := by decide\n")
  ok := ok && (← step "edit (v1)")
  eng.update 2 text
  ok := ok && (← step "revert (v2)")
  eng.update 3 ("import Init.Data.List.Basic\n" ++ text)
  ok := ok && (← step "header change (v3)")
  eng.update 4 text
  ok := ok && (← step "header revert (v4)")
  eng.restart
  ok := ok && (← step "restart")
  return ok

/-- The line on standard error when Lake gave no answer for the file (the `project:` line before it
gives the reason). The answers were made without the settings of the project. For the re-check,
no verdict is given. -/
def noProjectNote : String :=
  "project: the project's settings (Lake's options for this file) were not applied"

/-- The exit code of a query that was answered without the project's settings. -/
def noProjectCode : UInt32 := 3

/-- The permit of a file named on the command line of `ideil-engine`. The user asked for the
elaboration of this file, as a run of `lean` on it does (`Ideil.Rt.Permit.ofInvocation`). No folder
that the editor opened is involved. -/
def cliPermit (file : System.FilePath) : IO (Ideil.Rt.Permit .engine) :=
  Ideil.Rt.Permit.ofInvocation .engine s!"{file}, named on the command line"

/-- `--check` and `--export`. They use the in-process embedded engine, unless `--engine supervised`
is given. Then `verify` runs in the worker. `--export` uses the environment here, and stays
embedded. -/
def runKernel (a : Args) (file : System.FilePath) : IO UInt32 := do
  let text ← IO.FS.readFile file
  let t0 ← IO.monoMsNow
  let (eng, info) ← if a.engine == "supervised" && !a.exportOnly then
      Ideil.Project.createSupervised (← cliPermit file) file (goalTimeoutMs := a.timeoutMs)
        (interp := false)
    else
      Ideil.Project.createEmbedded (← cliPermit file) file (goalTimeoutMs := a.timeoutMs)
  let finish (code : UInt32) : IO UInt32 := do
    eng.shutdown
    return code
  -- no verdict about a file whose project settings are not known: a checker's acceptance of
  -- what was elaborated without them would read as the project's
  if let some w := info.warning? then
    eprintSafe s!"project: {w}"
    eprintSafe noProjectNote
    return ← finish (if a.check then 3 else 2)
  eng.openDoc file text
  unless ← eng.waitIdle a.timeoutMs do
    eprintSafe s!"engine timeout after {a.timeoutMs} ms"
    return ← finish 2
  let t1 ← IO.monoMsNow
  if a.verbose then
    let n := match ← eng.elabResult with | some r => s!"{r.commands.size}" | none => "?"
    eprintSafe s!"elaborated in {t1 - t0} ms, {n} commands"
  -- Elaboration and verification can both outlive the settings used at setup.
  let current : IO Bool := do
    if let some why ← info.settingsWarning? file (some eng) then
      eprintSafe s!"project: {why}"
      return false
    return true
  unless ← current do return ← finish (if a.check then 3 else 2)
  if a.exportOnly then
    let some r ← eng.elabResult
      | eprintSafe "engine produced no environment"; return ← finish 2
    let env := r.finalEnv
    let nd ← Ideil.Kernel.Verify.exportNdjson env (Ideil.Kernel.Verify.judgedConstants env)
    -- Export can take long enough for the project settings to change.
    unless ← current do return ← finish 2
    IO.print (jsonEscapeHigh nd)
    return ← finish 0
  let some v ← eng.verify text a.checker 30000
    | eprintSafe "engine produced no environment"; return ← finish 2
  unless ← current do return ← finish 3
  printSafe v.toVerdict.line
  finish v.toVerdict.exitCode

/-- RSS of `pid` in MB (`ps -o rss=`). The result is `none` when `ps` fails or the process is gone.
-/
def rssMb? (pid : Nat) : IO (Option Nat) :=
  return (← Ideil.Rt.Proc.psSample pid 5000).map (·.1 / 1024)

/-- The worker pid in a supervised label (`supervised (pid 123) rss=80M`). -/
def labelPid? (label : String) : Option Nat :=
  match label.splitOn "(pid " with
  | _ :: rest :: _ => (String.ofList (rest.toList.takeWhile Char.isDigit)).toNat?
  | _ => none

/-- `text` with its first `import` line commented out (`-- `), or restored when it already is. -/
def toggleImport (text : String) : String := Id.run do
  let ls := text.splitOn "\n"
  let some i := ls.findIdx? fun l => l.startsWith "import " || l.startsWith "-- import "
    | return text
  let l := ls[i]!
  let l' := if l.startsWith "-- " then (l.drop 3).toString else "-- " ++ l
  return "\n".intercalate (ls.set i l')

/-- `--watch N FILE [--then FILE2]`, the watchdog test of `tests/engine/run.sh`. -/
def watch (eng : Engine) (a : Args) (n : Nat) : IO UInt32 := do
  let _ ← eng.waitIdle a.timeoutMs
  if let some f := a.then? then
    -- `IDEIL_WATCH_THEN_LINE`: the update waits (at most 60 s) until the engine is busy at that
    -- 1-based line of FILE or later, so a test of a runaway command knows the command runs
    if let some l := (← IO.getEnv "IDEIL_WATCH_THEN_LINE").bind String.toNat? then
      let deadline := (← IO.monoMsNow) + 60000
      repeat
        let st ← eng.status
        if (st.busy && st.progressLine.any (· + 1 ≥ l)) || (← IO.monoMsNow) ≥ deadline then break
        IO.sleep 50
    -- `IDEIL_WATCH_THEN_MS` waits before the update, so the watchdog has taken its baseline on
    -- FILE first
    let d := ((← IO.getEnv "IDEIL_WATCH_THEN_MS").bind String.toNat?).getD 0
    if d > 0 then IO.sleep d.toUInt32
    eng.update 1 (← IO.FS.readFile f)
  let t0 ← IO.monoMsNow
  for _ in [0:n * 4] do
    IO.sleep 250
    let st ← eng.status
    let pid := labelPid? st.label
    let cpu ← match pid with
      | some p => do
        pure (((← Ideil.Rt.Proc.psSample p).bind (·.2)).map toString |>.getD "-")
      | none => pure "-"
    let pidText := (pid.map toString).getD "-"
    printSafe
      s!"t={(← IO.monoMsNow) - t0} pid={pidText} busy={st.busy} cpu={cpu} \
        note={st.note?.getD "-"}"
    (← IO.getStdout).flush
  eng.shutdown
  return 0

/-- `--header-cycles N FILE`, the memory check of `tests/engine/run.sh`. Each header change imports
again. The supervised engine does it in a new worker, so the RSS of the parent stays flat. Exit 2
when a cycle does not get to idle. -/
def headerCycles (eng : Engine) (a : Args) (n : Nat) (text : String) : IO UInt32 := do
  let me := (← IO.Process.getPID).toNat
  let mut text := text
  let mut ok := true
  for i in [1:n + 1] do
    text := toggleImport text
    eng.update i text
    let idle ← eng.waitIdle a.timeoutMs
    ok := ok && idle
    let st ← eng.status
    let parent := match ← rssMb? me with | some m => toString m | none => "-"
    let (pid, wrss) ← match labelPid? st.label with
      | some p => pure (toString p, match ← rssMb? p with | some m => toString m | none => "-")
      | none => pure ("-", "-")
    printSafe s!"cycle {i}: parentRss={parent} workerPid={pid} workerRss={wrss}"
  eng.shutdown
  return if ok then 0 else 2

/-- The line `--inputs` prints for the engine's answer `i` about the build products its finished
check imported: `inputs: unchanged N` (`N` files, every one as it was), `inputs: changed M`,
`inputs: incomplete WHY` or `inputs: untracked`. -/
def inputsLine : InputsState → String
  | .unchanged n => s!"inputs: unchanged {n}"
  | .changed m => s!"inputs: changed {m}"
  | .incomplete why => s!"inputs: incomplete {why}"
  | .untracked => "inputs: untracked"

/-- Runs the query `a` against `file` and prints the answer. The result is the exit code. -/
def run (a : Args) (file : System.FilePath) : IO UInt32 := do
  if a.check || a.exportOnly then return ← runKernel a file
  -- the features only IDEiL's own engines have (`Engine.External.Limits.ownEngineOnly`); the
  -- external engine answers the others through its server
  let ownOnly := a.declStatus || a.audit || a.hoverGoal?.isSome
  let feature := a.hover?.isSome || a.goals2?.isSome || a.def?.isSome || a.refs?.isSome ||
    a.rename?.isSome || a.tokens || a.complete?.isSome || ownOnly || a.codeActions?.isSome ||
    a.scratch?.isSome
  if a.engine == "external" && ownOnly then
    printSafe "unavailable"
    return 0
  let text ← IO.FS.readFile file
  let t0 ← IO.monoMsNow
  -- inside a Lake workspace the external server runs in the root with the project's toolchain,
  -- and the embedded engine gets Lake's search path; outside one, the server runs next to the
  -- file and embedded uses the sysroot
  let create (path : System.FilePath) := do
    let permit ← cliPermit path
    if a.engine == "external" then
      Ideil.Project.createExternal permit path (goalTimeoutMs := a.timeoutMs)
    else if a.engine == "supervised" then
      Ideil.Project.createSupervised permit path (goalTimeoutMs := a.timeoutMs) (interp := false)
    else
      Ideil.Project.createEmbedded permit path (goalTimeoutMs := a.timeoutMs)
  let (eng, info) ← create file
  if a.verbose then
    if let some ws := info.ws? then
      eprintSafe s!"[project] {ws.name} at {ws.root} toolchain={ws.toolchain?.getD "-"}"
  if let some w := info.warning? then
    eprintSafe s!"project: {w}"
    eprintSafe noProjectNote
  try
    eng.openDoc file text
    if let some n := a.watch? then return ← watch eng a n
    let idle ← eng.waitIdle a.timeoutMs
    let t1 ← IO.monoMsNow
    let st ← eng.status
    -- the one-shot note (the built-in engine taking over from the shared-runtime worker, ...)
    if let some n := st.note? then eprintSafe s!"engine note: {n}"
    if a.verbose then
      eprintSafe s!"[{st.label}] idle={idle} elapsed={t1 - t0}ms lastError={st.lastError}"
    if let some e := st.lastError then
      eprintSafe s!"engine error: {e}"
      eng.shutdown
      return 2
    unless idle do
      eprintSafe s!"engine timeout after {a.timeoutMs} ms"
      eng.shutdown
      return 2
    -- A tab switch in the same workspace exercises the running engine. Different
    -- workspaces need their own lookup before the second import can start.
    let file := if a.watch?.isNone then a.then?.getD file else file
    let second := a.then?.isSome && a.watch?.isNone
    let text ← if second then IO.FS.readFile file else pure text
    let changed ← if second && a.engine != "external" then
        pure ((← Ideil.Project.engineWorkspace? file) != info.ws?)
      else pure false
    if second && !changed then
      eng.openDoc file text
      unless ← eng.waitIdle a.timeoutMs do
        eprintSafe s!"engine timeout after {a.timeoutMs} ms (second file)"
        eng.shutdown
        return 2
    let retry ← if second && !changed && a.engine != "external" then
        pure ((← eng.diagnostics).any
          (·.message.startsWith Ideil.Engine.Embedded.cadSetupNeeded))
      else pure false
    let (eng, info) ← if changed || retry then do
      eng.shutdown
      if let some ws := info.ws? then Ideil.Project.invalidate ws.root
      let (next, current) ← create file
      if let some why := current.warning? then
        eprintSafe s!"project: {why}"
        eprintSafe noProjectNote
      next.openDoc file text
      unless ← next.waitIdle a.timeoutMs do
        eprintSafe s!"engine timeout after {a.timeoutMs} ms (project lookup)"
        next.shutdown
        return 2
      pure (next, current)
    else pure (eng, info)
    if let some n := a.headerCycles? then return ← headerCycles eng a n text
    if a.scenario then
      let ok ← scenario eng a text
      eng.shutdown
      return if ok then 0 else 2
    if a.diags then
      let ds ← eng.diagnostics
      if info.warning?.isNone && (a.engine != "external" || info.setup?.isSome) then
        let own := if a.engine == "external" then none else some eng
        if let some why ← info.settingsWarning? file own then
          eprintSafe s!"project: {why}"
          eng.shutdown
          return 3
      for d in ds do
        printSafe (fmtDiag d)
    if a.inputs then printSafe (inputsLine (← eng.inputs .all))
    if a.loadedLibs then
      for p in ← eng.loadedLibs do
        printSafe s!"loaded: {p}"
    if let some pos := a.goals? then
      match ← eng.goalsAt pos with
      | none => printSafe "none"
      | some g =>
        if g.goals.isEmpty then printSafe "no goals"
        else printSafe ("\n---\n".intercalate g.goals.toList)
      if let some e := (← eng.status).lastError then
        eprintSafe s!"engine error: {e}"
        eng.shutdown
        return 2
    if let some pos := a.hover? then
      match ← eng.hoverAt pos with
      | none => printSafe "none"
      | some h => printSafe (fmtHover h)
    if let some pos := a.goals2? then
      match ← eng.goalsStructuredAt pos a.width a.spans with
      | none => printSafe "none"
      | some gs => printSafe (fmtStructuredGoals gs a.spans)
    if let some pos := a.def? then
      let sys ← Ideil.Rt.sysroot
      let dir ← Ideil.Project.fileDir file
      let rootSubst := match info.ws? with
        | some ws => [(ws.root.toString, "$ROOT")]
        | none => []
      -- Lake prints real paths (`/private/tmp/…` for `/tmp/…` on macOS): match both spellings
      let withReal (ps : List (String × String)) : IO (List (String × String)) :=
        ps.flatMapM fun (d, n) => do
          let r : System.FilePath ← (IO.FS.realPath d <|> pure d)
          return if r.toString == d then [(d, n)] else [(d, n), (r.toString, n)]
      let subst ← withReal ([(sys.toString, "$SYSROOT")] ++ rootSubst ++ [(dir.toString, "$DIR")])
      let absolute (l : Location) : IO Location := do
        if l.path.toString.isEmpty || l.path.isAbsolute then return l
        return { l with path := ← Ideil.Project.absolutize l.path }
      let locs ← (← eng.definitionAt pos).mapM absolute
      printLines (locs.map (fmtLocation subst))
    if let some pos := a.refs? then
      printLines ((← eng.referencesAt pos).map fmtRange)
    if let some (pos, new) := a.rename? then
      match ← eng.renameAt pos new with
      | none => printSafe "none"
      | some es => printLines (es.map fun e => s!"{fmtRange e.range} -> {e.newText}")
    if a.symbols then
      printLines ((← eng.symbols).map fmtSymbol)
    if a.tokens then
      match ← eng.semanticTokens with
      | none => printSafe "none"
      | some ts =>
        for t in ts.tokens do printSafe (fmtToken t)
        printSafe s!"covered={ts.coveredThroughLine} complete={ts.complete}"
    if let some pos := a.complete? then
      match ← eng.completionsAt pos (resolveTop := a.top) with
      | none => printSafe "none"
      | some cs =>
        printSafe s!"incomplete={cs.isIncomplete}"
        for c in cs.items.extract 0 a.top do printSafe (fmtCompletion c)
    if a.declStatus then
      -- generated names can embed the document URI (outside a package): print it as `$URI`
      let uri := toString (← pathToUri file)
      match ← eng.declStatus with
      | none => printSafe "none"
      | some ds =>
        for d in ds.decls do printSafe ((fmtDeclStatus d).replace uri "$URI")
        printSafe s!"covered={ds.coveredThroughLine} complete={ds.complete}"
    if a.audit then
      let uri := toString (← pathToUri file)
      match ← eng.auditDecls none with
      | none => printSafe "none"
      | some (ds, _) => printLines (ds.map fun d => (fmtAuditDecl d).replace uri "$URI")
    if let some (pos, g, part, l, c) := a.hoverGoal? then
      match ← eng.hoverGoalTerm pos g part l c a.width with
      | none => printSafe "none"
      | some h =>
        let sys ← Ideil.Rt.sysroot
        let dir ← Ideil.Project.fileDir file
        let rootSubst := match info.ws? with
          | some ws => [(ws.root.toString, "$ROOT")]
          | none => []
        let withReal (ps : List (String × String)) : IO (List (String × String)) :=
          ps.flatMapM fun (d, n) => do
            let r : System.FilePath ← (IO.FS.realPath d <|> pure d)
            return if r.toString == d then [(d, n)] else [(d, n), (r.toString, n)]
        let subst ←
          withReal ([(sys.toString, "$SYSROOT")] ++ rootSubst ++ [(dir.toString, "$DIR")])
        printSafe (h.kind ++ (h.name?.map (" " ++ ·)).getD "")
        printSafe h.typeText
        printSafe "---"
        if let some d := h.doc? then printSafe d.trimAscii.toString
        if let some l := h.defOf? then
          let l ← if l.path.toString.isEmpty || l.path.isAbsolute then pure l
            else pure { l with path := ← Ideil.Project.absolutize l.path }
          printSafe s!"def {fmtLocation subst l}"
    if let some pos := a.codeActions? then
      let cas ← eng.codeActionsAt ⟨pos, pos⟩
      if cas.isEmpty then printSafe "none"
      for ca in cas do
        let un := (ca.unavailable?.map (s!"\tunavailable: " ++ ·)).getD ""
        printSafe s!"{ca.title}\t{ca.kind?.getD "-"}\tpreferred={ca.isPreferred}{un}"
        for e in ca.edits do printSafe s!"  {fmtRange e.range} -> {e.newText.replace "\n" "⏎"}"
    if let some t := a.scratch? then
      let ds ← eng.evalScratch t
      printLines (ds.map fun d =>
        s!"{fmtPos d.range.start} {d.severity}: {d.message.replace "\n" "⏎"}")
    if feature then
      if let some e := (← eng.status).lastError then
        eprintSafe s!"engine error: {e}"
        eng.shutdown
        return 2
    eng.shutdown
    return if info.warning?.isSome then noProjectCode else 0
  catch e =>
    -- a feature the project's server does not answer: its message, not a failure
    let some why := Ideil.Engine.External.Limits.unavailableText? e | throw e
    printSafe s!"unavailable: {why}"
    eng.shutdown
    return 0

/-- The answer of the worker to `Req.autoBlueprint` (`Ideil.Project.AutoBlueprintCore.extract`), the
request that `Worker.serve` gives to its caller. The result is `none` for each other request.
`plugins` (the `--plugin` arguments of the worker) are loaded first, as the import of the server of
Lean loads them. This occurs when this process can host them (`Embedded.takePlugins`: the
shared-runtime worker). Thus the initializers and elaborators of the precompiled packages run
natively. -/
def autoBlueprintHandler (permit : Ideil.Rt.Permit .engine)
    (plugins : Array System.FilePath := #[]) : Protocol.Req → Option (IO Protocol.Resp)
  | .autoBlueprint file => some do
    let ps ← Ideil.Engine.Embedded.takePlugins plugins
    unless ps.isEmpty do
      unsafe Lean.enableInitializersExecution
      Lean.withImporting do
        for p in ps do permit.loadPlugin p
    let req : Ideil.Project.AutoBlueprintCore.Request ← IO.ofExcept
      (Ideil.Project.JsonCap.parse (← Ideil.Rt.IO.readFile file) >>= Lean.fromJson?)
    let r ← unsafe Ideil.Project.AutoBlueprintCore.extract req
    let n := r.modules.foldl (· + ·.nodes.size) 0
    return .autoBlueprint r.modules.size n r.importMs r.extractMs
  | _ => none

/-- `--auto-blueprint DIR [--force] [--compat] [--dump FILE]` (see the module docstring). -/
def autoBlueprint (args : List String) : IO UInt32 := do
  let rec parse (dir? : Option String) (o : Ideil.Project.AutoBlueprint.Options)
      (dump? : Option String) : List String →
      Except String (Option String × Ideil.Project.AutoBlueprint.Options × Option String)
    | [] => .ok (dir?, o, dump?)
    | "--force" :: rest => parse dir? { o with force := true } dump? rest
    | "--compat" :: rest => parse dir? { o with compat := true } dump? rest
    | "--dump" :: f :: rest => parse dir? o (some f) rest
    | x :: rest => if dir?.isNone && !x.startsWith "--" then parse (some x) o dump? rest
      else .error s!"unexpected argument '{x}'"
  let parsed := parse none {} none args
  let .ok (some dir, opts, dump?) := parsed
    | if let .error e := parsed then eprintSafe e
      eprintSafe usage
      return 1
  let (s, entries) ← Ideil.Project.AutoBlueprint.run dir opts
  printSafe s!"root: {s.root}"
  if s.refused then
    printSafe s!"message: {s.message}"
    return 3
  printSafe s!"route: {s.route}"
  printSafe s!"modules: {s.extracted + s.cached} (extracted {s.extracted}, cached {s.cached}); \
    documents {s.documents.size}; skipped {s.skipped.size}; unbuilt {s.unbuilt.size}"
  printSafe s!"declarations: {s.declarations}; edges: {s.statementEdges + s.proofEdges} \
    (statement {s.statementEdges}, proof {s.proofEdges}); sorry-here {s.sorryHere}; \
    depends-on-sorry {s.dependsOnSorry}"
  printSafe s!"data: {(s.dir.map toString).getD "memory"}"
  if opts.compat then
    let cs := entries.filterMap (·.data.compat)
    let d := cs.foldl (· + ·.declarations.size) 0
    let e := cs.foldl (· + ·.edges.size) 0
    printSafe s!"compat: declarations {d}; edges {e}"
  printSafe s!"timing: import {s.importMs} ms; extract {s.extractMs} ms; total {s.totalMs} ms"
  for (m, why) in s.skipped do printSafe s!"skipped: {m} ({why})"
  for m in s.unbuilt do printSafe s!"unbuilt: {m}"
  unless s.unproved.isEmpty do printSafe s!"unproved: {s.unproved}"
  if let some f := dump? then
    Ideil.Rt.IO.writeFile f (Lean.toJson entries).compress
  unless s.ok do
    printSafe s!"message: {s.message}"
    return 2
  return 0

/-- `--code-site DIR [--force]`: the generated blueprint site of the project at `DIR`
(`Ideil.Project.CodeSite.generate`). It prints the message line, where the data and the site are,
and how many declarations got an informal statement from each source. When a different generation
of the project runs, a line on standard error says for whom it waits. Exit 0 when the site was
generated, 3 when workspace trust refused it, else 2. -/
def codeSite (args : List String) : IO UInt32 := do
  let (dir?, force) := args.foldl (init := (none, false)) fun (d, f) a =>
    if a == "--force" then (d, true) else if d.isNone && !a.startsWith "--" then (some a, f)
    else (d, f)
  let some dir := dir? | eprintSafe "usage: ideil-engine --code-site DIR [--force]"; return 1
  -- another running generation of the project: say for whom this one waits, then wait
  let r ← Ideil.Project.CodeSite.generate dir force (onBusy := fun o => do
    eprintSafe s!"waiting for another generation of this site \
      ({(o.map (·.describe)).getD "another process"})"
    pure true)
  printSafe s!"message: {r.message}"
  let c := r.counts
  printSafe s!"statements: blueprint {c.manifest}; tex {c.tex}; attribute {c.attr}; \
    docstring {c.docstring}; none {c.missing}"
  if let some d := r.dir? then printSafe s!"site: {d}"
  return if r.refused then 3 else if r.ok then 0 else 2

/-- `--create-blueprint DIR [--folder NAME]`: the blueprint written from the generated site of the
project (`Ideil.Project.Scaffold.create`). See the module docstring for the output and exit codes.
Workspace trust is checked first, as for the command. -/
def createBlueprint (args : List String) : IO UInt32 := do
  let (dir?, folder?) := args.foldl (init := ((none : Option String), (none : Option String)))
    fun (d, f) a => if d.isNone && !a.startsWith "--" then (some a, f) else (d, f)
  let folder? := match args.dropWhile (· != "--folder") with
    | _ :: n :: _ => some n
    | _ => folder?
  let some dir := dir? | eprintSafe "usage: ideil-engine --create-blueprint DIR [--folder NAME]"
                         return 1
  unless (← Ideil.Project.Trust.forWorkspace dir).permits Ideil.UI.Effect.blueprint do
    printSafe s!"message: {Ideil.UI.Trust.refusal .blueprint}"
    return 3
  match ← Ideil.Project.Scaffold.create dir folder? with
  | .created d m => printSafe s!"created: {d}"; printSafe s!"message: {m}"; return 0
  | .ask d free => printSafe s!"exists: {d}"; printSafe s!"free: {free}"; return 4
  | .refused m => printSafe s!"message: {m}"; return 2

/-- `ideil-engine --serve …`, the worker of the supervised engine. It never returns, but ends the
process: exit 0 on `shutdown` or EOF, 1 with the reason on stderr when its start fails (lines of
`--import-arts` that are missing or do not read, an engine that cannot be created), 3 for the
fault `worker-exit-on-goals` of the test build. Its
threads run at the user-initiated priority, or at utility after the parent parks it
(`Ideil.Rt.Qos`). -/
def serve (args : List String) : IO UInt32 := do
  match Ideil.Engine.Worker.parseArgs {} args with
  | .error e =>
    eprintSafe e
    return 1
  | .ok wa =>
    -- before `hello`: the parent sends the park signals only after it
    Ideil.Rt.Qos.keepWorkerClass
    -- a worker's permit is its start: the supervisor that started it held the folder's permit
    -- (`Supervised.State.gate`); the worker reads no trust store of its own
    let permit ← Ideil.Rt.Permit.ofInvocation .engine "a worker started by its supervisor"
    -- an error ends the process at once: a return from `main` would wait for the task that
    -- keeps the priorities, which never ends
    try
      Ideil.Engine.Worker.serve permit wa (← IO.Process.getPID).toNat
        (fun c => IO.Process.exit c) (extra := autoBlueprintHandler permit wa.plugins)
        (confirm := Ideil.Project.confirmImport permit)
    catch e =>
      eprintSafe s!"worker: {e}"
      IO.Process.exit 1
    return 0

/-- `--runtime-pins`: the runtime libraries IDEiL was built against, one `<name> <bytes>
<sha256>` line each (`SharedRuntime.buildPins`). -/
def runtimePins : IO UInt32 := do
  for p in Ideil.Engine.SharedRuntime.buildPins do printSafe s!"{p.name} {p.bytes} {p.sha256}"
  return 0

/-- `--runtime-check [DIR]`: the check by the shared-runtime worker of the runtime libraries of the
toolchain in `DIR` (default: the `lib/lean` of the toolchain of IDEiL). It does the check two times,
as a supervisor does it (the second answered from the kept verdict). It prints
`verdict=<ok|missing|mismatch> hashed=<bool> ms=<elapsed>` for each check, then the reason. Exit 0
when the libraries match, else 1. -/
def runtimeCheck (dir? : Option String) : IO UInt32 := do
  let dir ← match dir? with
    | some d => pure (System.FilePath.mk d)
    | none => pure ((← Ideil.Rt.sysroot) / "lib" / "lean")
  let mut last := Ideil.Engine.SharedRuntime.Verdict.ok
  for _ in [0:2] do
    let t0 ← IO.monoNanosNow
    let (v, hashed) ← Ideil.Engine.SharedRuntime.check dir
    let us := ((← IO.monoNanosNow) - t0) / 1000
    let name := match v with | .ok => "ok" | .missing _ => "missing" | .mismatch .. => "mismatch"
    printSafe s!"verdict={name} hashed={hashed} ms={us / 1000}.{us % 1000 / 100}"
    last := v
  if let some why := last.why? then printSafe why
  return if last == .ok then 0 else 1

/-- `--check-export EXPORT NAMES`: the export `EXPORT` that a different program wrote. It is judged
by the rule of the re-check for the constants that `NAMES` lists (one printed name on each line,
`Ideil.Kernel.Verify.checkExport`). It prints the verdict line, and exits with the exit code of
`--check`. -/
def checkExport (file names : System.FilePath) : IO UInt32 := do
  let want := ((← Ideil.Rt.IO.readFile names).splitOn "\n").toArray.filter (!·.isEmpty)
  let v ← Ideil.Kernel.Verify.checkExport file want
  printSafe v.line
  return v.exitCode

/-- The command of `args`. `--serve` runs the worker, and anything else runs one query (`run`). -/
def engineCommand (args : List String) : IO UInt32 := do
  -- the build identity (`Ideil.versionLine`) and the usage text, on stdout
  if args == ["--version"] then printSafe s!"IDEiL {Ideil.versionLine}"; return 0
  if args == ["--help"] then printSafe usage; return 0
  if let "--serve" :: rest := args then return ← serve rest
  -- a failure of a folder command is reported like a query's: one line, exit status 2
  let guarded (act : IO UInt32) : IO UInt32 := do
    try act
    catch e =>
      eprintSafe s!"engine failure: {e}"
      return 2
  if let "--auto-blueprint" :: rest := args then return ← guarded (autoBlueprint rest)
  if let "--code-site" :: rest := args then return ← guarded (codeSite rest)
  if let "--create-blueprint" :: rest := args then return ← guarded (createBlueprint rest)
  if args == ["--runtime-pins"] then return ← runtimePins
  if let "--runtime-check" :: rest := args then return ← guarded (runtimeCheck rest.head?)
  if let ["--check-export", file, names] := args then return ← guarded (checkExport file names)
  match parseArgs {} args with
  | .error e =>
    eprintSafe e
    eprintSafe usage
    return 1
  | .ok a =>
    let some file := a.file? | eprintSafe usage; return 1
    try
      run a file
    catch e =>
      eprintSafe s!"engine failure: {e}"
      return 2

/-- The entry of the engine program: the command of `args` (`engineCommand`), and then the end of
the process. A return from `main` would first wait for each task that still runs. Nothing stops a
computation of leancad that goes on after the wait of its `#cad` command, or a loop of an `#eval`.
The program would then have its answer and never give it.

The roots call it: `EngineProductMain.lean` (the `ideil-engine` that IDEiL includes) and
`EngineTestMain.lean` (`ideil-engine-hooks`, with the test hooks installed first). -/
def engineMain (args : List String) : IO UInt32 := do
  let code ← engineCommand args
  -- (this writes what the standard streams still hold)
  IO.Process.exit code.toUInt8
