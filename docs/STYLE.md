# IDEiL style guide (Lean)

The rules IDEiL's Lean code follows for formatting, comments and documentation, and how they are
checked. They are Mathlib's conventions ([style](https://mathlib.org/contribute/style.html),
[naming](https://mathlib.org/contribute/naming.html),
[documentation](https://mathlib.org/contribute/doc.html), and the text linters in
`Mathlib/Tactic/Linter/{TextBased,Header,Style}.lean`) and Lean core's (`linter.missingDocs`), adapted
where IDEiL is an application rather than a mathematics library; the last section lists every
difference and why. Non-Lean files have their own rules in `docs/PURITY.md` (the purity gate).

Scope: every tracked `.lean` file except the test inputs under `tests/` (their bytes are what the
tests read) and `vendor/`. That is `Ideil/`, `IdeilGui/`, `LeanTests/`, the roots (`Ideil.lean`,
`IdeilGui.lean`, `Main.lean`, `EngineMain.lean`, `lakefile.lean`) and `manual/`.

## Running the gate

```
bash scripts/style-check.sh                      # report: counts per rule and group
bash scripts/style-check.sh --list Ideil/Core/   # every violation: file:line:col: rule: message
bash scripts/style-check.sh --list --group NAME --doc  # one group of directories, with docstrings
bash scripts/style-check.sh --enforce Ideil/Core/        # exit 1 on any violation there
bash scripts/style-check.sh --fix-safe Ideil/Core/       # the mechanical fixes only
bash scripts/style-check.sh --explain ticket     # a rule, with before/after examples
lake exe ideil-doc-check --list Ideil/Core/      # undocumented public declarations
lake exe ideil-doc-check --naming                # names off the convention (report only)
```

A selector is a file, a directory ending in `/` (everything below it), a glob (`*` stays within
one path segment, `**` crosses them) or `--group NAME` (a fixed group of directories, `manual`
among them; the `GROUPS` table of `scripts/style-check.py` names them). `--doc` runs `lake exe
ideil-doc-check --tsv` and merges its rows, so it needs a build (`lake build`, and for `LeanTests/`
the test executables).

Every violation line has the same shape, which is what a tool reads:

```
Ideil/Core/Buffer.lean:1:1: header: missing header [--fix-safe]
Ideil/UI/State.lean:201:3: ticket: ticket reference `<id>` in a docstring
Ideil/Core/Buffer.lean:25: doc: undocumented public structure `Ideil.Core.Buffer`
```

`[--fix-safe]` marks the ones `--fix-safe` fixes. In `scripts/qa.sh` the stages `style` and
`doc-check` run both self-tests and the reports; they fail only for paths listed in
`scripts/style-enforced.txt` (same selector forms, `#` comments). A path is added there once it is
clean, and from then on a violation there fails QA. The `removal` and `raw-print` rules fail QA in
every checked file.

## The rules at a glance

| Rule | Checked by | `--fix-safe` | In short |
|---|---|---|---|
| `header` | style-check | inserts it when missing | the four-line header (licence and authors, no copyright line), exactly |
| `module-doc` | style-check | no | `/-!` with a `# Title` first after the imports |
| `line-length` | style-check | no | ≤ 100 codepoints (URL and import lines exempt) |
| `ticket` | style-check | no | no work-item ids or iteration numbers in comments, docstrings, Verso text |
| `trailing-ws` | style-check | yes, outside string literals | no space or tab at a line's end |
| `tab` | style-check | yes, in comments | no tab characters |
| `final-newline` | style-check | yes | exactly one newline at the end |
| `crlf` | style-check | yes, outside string literals | LF line endings |
| `blank-lines` | style-check | yes, outside string literals and Verso text | at most one blank line in a row |
| `syntax` | style-check | no | no `$` operator, no `λ`, no `by` alone on a line |
| `removal` | style-check, in every file (not only the enforced ones) | no | a folder tree is removed only with `Ideil.Rt.IO.removeAll`, which follows no link; no shell `rm -r` operand ends in a slash (`docs/SECURITY.md` S-35) |
| `raw-print` | style-check, in every file (not only the enforced ones) | no | the engine program (`EngineMain.lean`) prints to its standard output or error only through `printSafe` or `eprintSafe` (`Screen.safeLines`), or the NDJSON of `--export` through `jsonEscapeHigh` (`docs/SECURITY.md` S-10) |
| `doc` | ideil-doc-check | no | a docstring on every public declaration |
| naming | ideil-doc-check `--naming` (report, never fails) | no | UpperCamelCase types, lowerCamelCase the rest |
| comments, docstring content, module-doc sections, visibility | the checklist below | no | explain why; say what, not how; private helpers |

`--explain <rule>` prints each rule's full text; `--explain all` prints them all, plus
`comments` and `naming`.

## File header (`header`)

Every file starts with a four-line block, then the imports.

```lean
/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.Text
import Ideil.Core.KeyValue
```

Keep the original authors. Credit a model that did substantial work alongside Eric. The
authors line must match one of these lines exactly.

```text
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
```

Check the credits when `--fix-safe` inserts a missing header. It cannot infer who wrote the file.
The same author lines apply to the code that the purity ledger lists, with the comment syntax
of each language. Keep third-party notices unchanged.

A file without imports has a blank line, then the module docstring. A file using the module system
(such as `manual/Manual/Meta.lean` or `CadEntry/Driver.lean`) has `module` on the line after the
header, as in Mathlib. The header is
literal: the gate compares the four lines, so a different name or a stray line is "malformed" and
fixed by hand. There is no copyright line: the header names the licence (the `LICENSE` file) and the
authors (`docs/design/gates.md`). `--fix-safe` inserts the block into a file that has
none and rewrites a header with a copyright line into it. Generated
files (`Ideil/Lang/AbbrevTable.lean`, `Ideil/UI/ThemeVsCode.lean`, `Ideil/UI/Codicon.lean`,
`manual/Manual/NonLean.lean`) are checked too, but `--fix-safe` skips them: their sync stages compare
them with the generator's output, so the generator emits the header (and wraps its lines).

## Module docstring (`module-doc`)

The first thing after the imports is the module docstring. Only blank lines may come between the
last import and `/-!`; `open`, `namespace`, `set_option`, `--` comments and everything else come
after it. Inside, the first non-blank text is a level-1 Markdown title, and a second `/-!` right
after it (only blank lines between) must open with a `##` / `###` heading (a section), not be a
leftover second module docstring. The machine check stops there; the shape, from Mathlib's
documentation guide, is:

```lean
/-!
# Session file text

A project's session (`~/.config/ideil-cad/sessions/<hash of the root>`): the open tabs with their
cursors and scroll, the active tab, and the layout. Read and written by
`Ideil/Project/Session.lean`.

## Main definitions

* `SessionTab`, `Session`: the parsed file.
* `Session.ofText`, `Session.toText`: the text format, `UIConfig`'s `key = value` grammar.

## Implementation notes

A file of another `version`, or without a `root`, reads as nothing (the editor then opens with
no tabs rather than with the wrong project's).

## References

* `docs/design/recovery-and-hot-exit.md`: the design of the session file.
-/
```

* **Title** (required): what the module is, as a noun phrase, no ticket (`# Session file text`, not
  `# Session file text (ABC-12)`).
* **Summary** (required): one paragraph on what the module is for and who uses it.
* **Main definitions** (when the module has more than two or three public entry points): a
  bullet per important declaration, in backticks.
* **Implementation notes** (when there is a design decision a reader needs): the invariants, the
  platform quirks, the reason for an odd choice. Design knowledge a reader of the code needs goes
  here, without a ticket.
* **Notation** (when the module declares `notation`, `syntax` or `macro`).
* **References** (optional): documents a reader may need. Only here may a path name a document
  whose file name carries a ticket id (`docs/design/pixel-chrome.md`); the gate allows a
  `docs/…` path in a module docstring and nowhere else.

Sections inside a file are sectioning comments `/-! ### Heading -/` (level 3, as in Mathlib), not
`/-! ABC-12: … -/` blocks. A Verso document (`manual/`, a file with `#doc`) is exempt from this rule:
its `#doc (Manual) "Title" =>` is the module's title.

Before (a module docstring of `LeanTests/FeatureDump.lean`, with a made-up tag):

```lean
/-! ABC-12: the feature registry as data, for `scripts/feature-coverage.sh` (`lake exe
ideil-features`). One tab-separated line per registered feature, ...
```

After:

```lean
/-!
# Feature registry dump

The feature registry as data, for `scripts/feature-coverage.sh` (`lake exe ideil-features`). One
tab-separated line per registered feature, ...
```

## Line length (`line-length`)

At most 100 characters per line, counted in Unicode codepoints (as Lean counts columns; `⟨`, `→`,
`│` are one each). Exempt, as in Mathlib: a line containing `http://` or `https://`, and an import
line. How to break, in Mathlib's layout:

* after an operator, `:=`, `←` or `,`, never before; the operator ends the line;
* continuation lines of a signature are indented 4 spaces; the body stays at 2;
* a long term argument goes on its own line, 2 more spaces in;
* a long string literal uses a string gap: `\` at the end of a line continues the literal on the
  next line, with that line's leading whitespace dropped (already used in `Main.lean`'s `usage`);
* a long trailing `--` comment moves to its own line above the code;
* a long table row (generated or written) becomes one entry per line.

Before (`lakefile.lean`):

```lean
  let sdk := (← IO.Process.output { cmd := "xcrun", args := #["--show-sdk-path"] }).stdout.trimAscii.toString
```

After:

```lean
  let out ← IO.Process.output { cmd := "xcrun", args := #["--show-sdk-path"] }
  let sdk := out.stdout.trimAscii.toString
```

`--fix-safe` never rewraps: a rewrap is an edit someone reviews, and the build checks.

## Whitespace and syntax (`trailing-ws`, `tab`, `final-newline`, `crlf`, `blank-lines`, `syntax`)

No trailing whitespace, no tabs, LF endings, exactly one final newline, at most one blank line in a
row. `--fix-safe` fixes all of them except where the character is part of a string literal's value
(a trailing space or a tab inside a multi-line string: write `\x20` or `\t`), and it leaves Verso
text's blank lines alone (a code block may hold them). The `syntax` rule keeps out three spellings
both Mathlib and current Lean core avoid: `$` (write `<|`), `λ` (write `fun`) and `by` on a line of
its own (end the line before with `:= by`). None of the three occurs today; the rule keeps it so.

Not machine-checked, but the layout to follow when touching code (Mathlib's): 2-space indentation,
no indentation inside `namespace` / `section`, spaces around `:`, `:=` and infix operators, `by` at
the end of the line, `·` for focusing dots, one blank line between declarations, `where` for
structure instances.

## Comments (`ticket`, and the checklist)

A comment explains the code to a reader who knows Lean but not IDEiL's history: why the code is the
way it is (a constraint, an invariant, a platform quirk, the case a branch handles), not who changed
it or in which piece of work. History belongs in `git log`.

The rule: no comment, docstring, module docstring or Verso text names a work item, a bug number, a
review finding or an iteration of the work (an issue id such as `ABC-12`, "sprint 3", "fix pass 2").
The `ticket` rule of the gate catches the identifier forms it knows, in `--` comments, `/- -/`
comments, docstrings, module docstrings and Verso text (never in string literals): a prefix of
capitals with a number in the forms its `TICKET` pattern lists, "round" followed by a number, and a
bare tag of one capital and a number where it can only be a reference (its `TICKET_BARE` pattern: the
first word of a comment followed by `:`, alone in parentheses, alone at the end of a comment, or a
block marker followed by `begin` or `end`; never `F` with a number, which is a function key). Other
forms are kept out by review.

What remains for the reader of the gate's output, and the checklist for every comment touched:

1. Present tense, about the code: no "now", "new", "used to", "was", "fixed", "no longer".
2. Keep the facts, drop the history: the macOS quirk, the measured number, the reason for an odd
   order stay; the work item, the bug number and the iteration go.
3. A tag-only comment (`-- ABC-12`, `-- sprint 3`) is deleted; it says nothing about the code.
4. Block markers (`-- ABC-12 begin` … `-- ABC-12 end`) are deleted; a heading worth keeping becomes a
   sectioning comment (`/-! ### Scrollbars and gutter -/`) or a plain `--` heading.
5. No commented-out code.
6. A comment that only restates the code is deleted, not rewritten.

Examples (the code is IDEiL's; the tags are made up):

```lean
-- before (Ideil/Engine/Supervised.lean)
      -- ABC-12 (fix pass 2): an empty range may run `exact?` in the worker (its own bound)
-- after
      -- An empty range may run `exact?` in the worker, which has its own time bound.

-- before (Ideil/UI/PxSide.lean)
  -- sprint 3: the rows' heights (headers 28)
-- after
  -- Walk the rows down to `y`: a section header is `headerH` (28) pixels high, an item
  -- `VsM.rowH`.

-- before (lakefile.lean)
  | ideil_gui_webview4_o "ideil_gui_webview4.m"  -- ABC-12: data store, failed-load page, main window to front
-- after
  -- the web views' data store, the failed-load page, bringing the main window to the front
  | ideil_gui_webview4_o "ideil_gui_webview4.m"

-- before (Ideil/UI/EngineBridge.lean)
  /-- fix pass 2: the supervised worker was replaced while a check / re-check ran
  (the request failed): `poll` runs it again on the new worker. -/
-- after
  /-- Set when the supervised worker was replaced while a check or a re-check ran (the
  request failed): `poll` runs it again on the new worker. -/

-- before (Ideil/UI/App.lean)
  | .io (.findReadyPage dir) =>  -- sprint 3: Blueprint: Ready to Prove
-- after
  | .io (.findReadyPage dir) =>  -- the Blueprint: Ready to Prove command
```

Test check names carry no ids either: a name says what is checked (`check "the find bar keeps its
query after the tab is closed" …`). The gate does not read string literals, so this is kept by
review. Comments in tests follow the same rules as production comments.

## Docstrings (`doc`, and the checklist)

Every public declaration has a docstring (`/-- … -/`). `lake exe ideil-doc-check` checks this on
the built environment, so it sees declarations exactly as Lean does.

**What is public** (checked): a declaration written in the source that is not `private`: `def`,
`abbrev`, `opaque`, `partial def`, `axiom`, an `initialize` / `builtin_initialize` ref, `inductive`,
`structure`, `class`, every constructor of an `inductive`, every field of a structure or class.

**Exempt** (the same set as Lean core's `linter.missingDocs`, which the build also switches on, so
the two agree): theorems; instances, named or not; everything
`deriving` generates; recursors, `casesOn` / `recOn` / `below` / `brecOn`, `noConfusion` and other
generated declarations (Lean records no declaration range for them); a structure's constructor `mk`;
`extends` parent projections (`toParent`); `where` and `let rec` helpers (a declaration lying inside
its parent's range); names with a `_`-component, `match_`, `proof_`, `eq_` (internal details).
`@[inherit_doc x]` counts as documented.

**What a docstring says** (checklist):

1. The first sentence says what the declaration *is* or *returns*, not how it is computed: "The
   line under the cursor.", "Whether `p` lies inside `dir`.", "`n` limited to `lo … hi`."
2. Full sentences end with a period; a field or constructor may be a noun phrase ("0-based line.").
3. Lean names in backticks, fully qualified when outside the namespace (they become links in the
   API reference); math in `$…$`, URLs in angle brackets.
4. Continuation lines are not indented (Mathlib).
5. Preconditions, units (cells, pixels, codepoints, ms) and the meaning of `none` belong here.
6. No ticket ids, no history, no "new".
7. A helper used only in its own file becomes `private` instead of getting a docstring; one used
   by tests stays public and is documented.

Before (`Ideil/Core/Buffer.lean`):

```lean
structure Pos where
  line : Nat
  col : Nat

structure Buffer where
  /-- Lines without their terminating newline. Invariant: `lines.size ≥ 1`. -/
  lines : Array String := #[""]
  cursor : Pos := ⟨0, 0⟩

def lineCount (b : Buffer) : Nat := b.lines.size

def moveUp (b : Buffer) (n : Nat := 1) : Buffer :=
  b.setLineKeepGoal (b.cur.line - n)
```

After:

```lean
/-- A position in a buffer: 0-based line and 0-based codepoint column. -/
structure Pos where
  /-- The 0-based line. -/
  line : Nat
  /-- The 0-based column, in codepoints. -/
  col : Nat

/-- A text buffer: its lines (never empty) and the cursor. -/
structure Buffer where
  /-- Lines without their terminating newline. Invariant: `lines.size ≥ 1`. -/
  lines : Array String := #[""]
  /-- The cursor; may be out of range, every operation clamps it first. -/
  cursor : Pos := ⟨0, 0⟩

/-- The number of lines (at least 1). -/
def lineCount (b : Buffer) : Nat := b.lines.size

/-- The cursor `n` lines up, keeping the goal column. -/
def moveUp (b : Buffer) (n : Nat := 1) : Buffer :=
  b.setLineKeepGoal (b.cur.line - n)
```

An enumeration's constructors each get a short docstring; when they are many and self-explanatory
(`ThemeSlot`'s slots), one docstring line each is still required, naming what the slot colours
(`/-- The editor's background. -/`).

## Naming (`ideil-doc-check --naming`, report only)

Lean 4 / Mathlib capitalisation, plus these API rules:

* Types — `inductive`, `structure`, `class`, and a `def` / `abbrev` whose value is a type — are
  `UpperCamelCase`: `EditorDoc`, `ThemeSlot`.
* Everything else (functions, values, fields, constructors) is `lowerCamelCase`: `setCursor`,
  `scrollLine`, `.wheelUp`. Acronyms are cased as a group: `htmlOf`, `UIConfig`, `lspBody`.
* Theorems (rare in IDEiL) are `snake_case`, as in Mathlib.
* `?` suffix: returns an `Option` (`geo?`, `cellAt?`); `!` suffix: panics on absence.
* `is…` / `has…` for `Bool` predicates; `…At` by position, `…Of` by value; no `'` names for
  different functions; one concept, one name across the tree.
* A trailing `_` to avoid a keyword (`theorem_`) is fine.

The report never fails: a rename moves every call site, so a name is changed on purpose, never by
the gate.

## Visibility and namespaces (checklist)

Helpers used in one file are `private`; a helper two files
need moves to its home instead of being made public in place; `protected` for names that would
shadow common ones (`get`, `set`, `end`); one namespace per file, named after it; extensions of
another type (`_root_.…`) only in that type's own module.

## Layers (`scripts/layer-check.sh`, stage `layer`)

A module imports only modules of its own layer and of the layers below it. The table is
`scripts/layers.txt` (decision: `docs/design/view-models.md`); bottom first, with what each
layer may import (transitively):

| Layer | Modules | May import |
|---|---|---|
| Core | `Ideil.Core.*` | — |
| Lang | `Ideil.Lang.*` | Core |
| Term | `Ideil.Term.*` | Core |
| Edit | `Ideil.Edit.*` | Lang, Term |
| UI (the UI core) | `Ideil.UI.*` but the shell | Edit |
| Rt | `Ideil.Rt.*` | Core |
| Kernel | `Ideil.Kernel.*` | Rt |
| Engine | `Ideil.Engine`, `Ideil.Engine.*` | Kernel |
| Project | `Ideil.Project.*` | UI, Engine |
| Shell | `Ideil.UI.App`, `Ideil.UI.EngineBridge`, `Ideil.UI.Launch` | Project |
| Gui | `IdeilGui.*` but `IdeilGui.Main` | Shell |
| App | `Main`, `EngineMain`, `IdeilGui.Main`, `Ideil`, `IdeilGui` | Gui |

The UI core — the UI layer and everything it imports — imports nothing of the `Lean` library
(`Lean`, `Lean.*`, also `Lake`, `LeanExport`) and no runtime, kernel, engine or project
module. A new module gets a row only when the directory's glob does not place it (as for the
shell's three); a type two layers need goes down to the lower one, and an `allow` row (with its
reason) is the last resort. Two names keep a namespace other than their module's: `Ideil.Term.Event`
(in `Ideil/UI/Event.lean`) and `Ideil.Core.Document.load` / `save` (in
`Ideil/Project/Document.lean`).

## Tests (`LeanTests/`)

The same rules as production code: header, module docstring with a title, 100 columns, no ticket
ids in comments, a docstring on every public declaration. Two notes: check names (string
literals) say what is checked and carry no ids; and most test helpers are used in their own file only, so `private`
is the usual fix for an undocumented test helper. Each test module's entry point (`run`, `tests`,
`main`) gets a docstring saying what it covers.

## Pure code

New pure code (everything outside `Ideil/Rt/`, the engine's IO and the shells' loops: buffers,
lexers, parsers, layout, reducers, the request handling of `Ideil/Project/Serve.lean`) is written
so that theorems can be stated and proved about the definition the app runs:

* loops are `for` over a range or a collection, or structural recursion (or well-founded
  recursion with a `termination_by`), which are the easiest to reason about; a `while` or a
  `repeat` can be unfolded in a proof (`Lean.Loop.forIn_eq_of_monadTail`) but costs more there;
* no `partial def`: a partial function is opaque to proofs; give it fuel or a measure instead;
* the IO is passed in rather than called (a record of functions, as `Serve.FS` is), so a model
  can stand in for the disk or the clock.

Code that already uses `while` or `partial` is changed when a proof needs it, not in passing.

## Proofs (`proofs/`)

Theorems about IDEiL's code live in the Lake package `proofs/` (`require ideil from ".."`; IDEiL
never imports it). Its library builds every file under `proofs/IdeilProofs/`, so a new group of
theorems is one new file and nothing else:

* one module per IDEiL module it is about, at the same path under `IdeilProofs/`, its namespace
  the module's name (`IdeilProofs.Core.Undo.undo_record` in `proofs/IdeilProofs/Core/Undo.lean`,
  about `Ideil.Core.Undo`); a theorem about several modules goes with the one it is mainly about;
  the GUI shell's modules map to `Gui/` (`IdeilProofs.Gui.Mouse` is about `IdeilGui.Mouse`);
* a private definition of the product is reached through an equation proved by `rfl` that states
  what the public definition computes (`insertInline_eq` in `Core/Buffer.lean`), not by making it
  public; code packed in C is stated as a Lean model of the C expression, and the docstring says
  the model is read off the source;
* the module docstring opens with a `# Title` (the section title of the manual's chapter "Proved
  Properties"), says what the theorems are about and lists them under `## Main statements`;
* every theorem has a docstring that says in words what the statement proves and where the
  property stops (what it does not cover);
* only Lean's three standard axioms: no `sorry`, no `axiom`, no `native_decide` (it trusts
  compiled code) and no `bv_decide` (kernel-checked on 4.35, but the package's rule asks for proofs
  by hand or by `decide`); widening the allow-list or the rule in `proofs/ProofsCheck.lean` is a
  design change, made with its reason recorded;
* no theorem about a definition the compiler replaces (`implemented_by`, `extern`, `csimp`): the
  proof would be about code that does not run;
* outside the toolchain's own modules (IDEiL's and the packages it requires alike), no `@[csimp]`
  attribute, no declaration of the form of a `csimp` lemma (`@f = @g`, both constants) and no
  `@[export]`: a `csimp` rewrite can replace a core function in compiled code while the kernel keeps
  it, and an exported symbol can stand for a function of the toolchain at link time. The one
  exception is the closed list `ProofsCheck.allowedRewrites`, the six `csimp` lemmas of leancad's
  module `LeanKernel.Quick`. Each replaces a function of that module by Lean's own operation, equal to
  it by a proof that Lean's kernel and the second checker accept, and the check pins the lemma and
  both functions. IDEiL's own modules have none;
* lemmas several modules share live in `IdeilProofs.Support` (built, exported and checked like every
  module, not listed in the chapter); IDEiL's own modules hold no `theorem` (a proof a product
  definition needs is written inside that definition).

`bash scripts/proofs-check.sh` is the gate (the `proofs` stage of `scripts/qa.sh`), with the pinned
toolchain's `lake` and `leanexport` by full path (it fails when the toolchain is missing, and never
calls elan's proxies): it builds the package with warnings as errors, exports every constant the
package declares and judges the export with the second checker's rule (`ideil-engine --check-export`),
runs its self-test on planted faults (`tests/fixtures/proofs/`:
the check must refuse a declaration the kernel never checked and accept a clean one), checks every
declaration's axioms and every theorem's docstring, and scans the sources, examples included, for
what the rule bans (`sorry`, `native_decide`, `bv_decide`, `warn.sorry`, `debug.` options, `addDecl`
and the metaprogram commands). The chapter's theorems are chosen by kind and origin (a theorem
written in the source, not private, not an instance), not by name;
`bash scripts/proofs-check.sh --update` rewrites the chapter (`manual/Manual/ProvedProperties.lean`)
and the index the API pages link from (`manual/proved.tsv`), then `bash scripts/api-coverage.sh
--update` rewrites the API pages. The files follow every rule of this guide; the style gate
enforces them (`scripts/style-enforced.txt`).

## The manual (`manual/`)

Verso documents follow the manual's conventions (`docs/design/manual.md` §8): the header, lines of
at most 100 codepoints (never broken inside `{kbd}[…]`), no ticket ids in the text, and no module
docstring (the `#doc` title stands for it). The manual's ordinary Lean files (`Main.lean`,
`Manual/Meta.lean`, `lakefile.lean`) follow every rule. `ideil-doc-check` does not cover `manual/`
(a separate Lake package, built by `scripts/docs-build.sh`, whose own build fails on a missing
docstring of the markup it defines).

### The language of the manual

The manual's prose is written in ASD-STE100 Simplified Technical English (STE), the controlled
language that the ASD Simplified Technical English Maintenance Group publishes. It keeps sentences
short and the vocabulary small, so the text is easier to read for people whose first language is
not English and easier to translate. It must never make a statement less exact. The main rules:

- At most 25 words in a descriptive sentence and 20 in an instruction. A code span, a role such as
  `{kbd}[…]` or `{ref …}[…]`, a path and a hyphenated word each count as one word. Each item of a
  list counts as its own sentence.
- Instructions in the imperative, one instruction per sentence, a condition first ("If the project
  uses Mathlib, run …"), and the result in a separate sentence after the step.
- Active voice where the actor is known ("IDEiL restarts the engine"), simple tenses only, no
  phrasal verbs ("set up", "point at"), no "should", "would", "could", "may" or "might", no Latin
  abbreviations ("e.g.", "i.e.", "etc.", "via"), and no "-ing" verb forms.
- Articles and "that" are not left out. A semicolon only separates list items; a colon only
  introduces a list, an example or an explanation, at most once in a sentence.
- One topic per paragraph, at most six sentences.
- American spelling ("color", "license", "behavior") in prose.

Technical names are used as they are, without STE approval, and are never reworded: Lean
identifiers, declarations and modules; files, folders, paths and URLs; commands, command lines and
environment variables; UI labels, menu and command names, setting names and the messages IDEiL
shows; keys; mathematical and logical terms (theorem, lemma, proof, axiom, type, goal); Lean and
IDEiL terms (elaborator, kernel, tactic, docstring, toolchain, engine, worker, infoview); format
names; and names of products, projects and people. A label or message keeps the product's spelling
("Dark Theme (16 Colours)"), and so do identifiers and file names (`Licences.lean`).

STE never overrides meaning. A rewrite keeps every fact, number and condition, and the status words
of `docs/proved/VOCABULARY.md` ("proved", "checked", "accepted", "tested") keep their exact sense.
Where the STE form would lose precision, the precise wording stays. Code blocks, generated pages
(edit the generator instead) and licence texts are not rewritten.

## Checklist for bringing one file under the gate

1. `bash scripts/style-check.sh --fix-safe <file>` (header, whitespace); never on a generated file.
2. `bash scripts/style-check.sh --list <file>` and `lake exe ideil-doc-check --list <file>`.
3. Module docstring: title without ticket, summary, sections as above; design knowledge a reader
   needs goes into "Implementation notes".
4. Every `ticket` line: delete tags and markers, rewrite prose comments (checklist above).
5. Every `line-length` line: rewrap per the layout above; no semantic edit mixed in.
6. Every `doc` line: `private` when used in this file only (check with `git grep -w <name>`),
   otherwise a docstring per the checklist.
7. Read the remaining comments of the file once for history words ("now", "new", "used to") and
   restated code.
8. `lake build --wfail` (and the file's tests), then `--enforce <file>` and `ideil-doc-check
   --enforce <file>` both PASS.

## Where IDEiL differs from Mathlib, and why

| Mathlib | IDEiL | Why |
|---|---|---|
| Every file is a `module` with `public import`s | plain `import`; excepted are the manual's metaprogram modules (`manual/Manual/Meta.lean`, `ApiMeta.lean`, `Meta/`) and `CadEntry/Driver.lean`, which needs `import all` to reach private declarations of the pinned Lake CLI | Moving 230 files to the module system means a visibility annotation on every declaration that crosses a file: a refactor with semantic weight, not a style pass. |
| Theorem docstrings expected (`docBlameThm`) | theorems exempt in IDEiL's own code (the `proofs/` package documents every theorem) | IDEiL's own modules hold no theorems; exemptions match Lean core's `linter.missingDocs`, which the build switches on. |
| `fun x ↦` preferred | `fun x =>` (2,500 uses) and `↦` both fine | Lean core writes `=>`; converting is churn with no gain for readers. |
| No empty lines inside declarations (linter) | allowed | IDEiL's long `do` blocks (reducers, effect runners) use blank lines to separate steps. |
| Imports sorted within groups | order not checked | Order has no meaning to Lean; a sort over 300 files is churn. |
| Copyright line lists the authors of each file | no copyright line; one fixed header naming licence and authors | The gate compares each block against the exact permitted forms. |
| `snake_case` theorem names drive most naming | `def`-heavy: lowerCamelCase / UpperCamelCase per Lean 4 | An application names functions and types; the theorem rule applies where there are theorems. |
| Long-file linter (1,500 lines) | not adopted | Module size is a design question for each module, not a style rule. |
| Unicode allow-list linter | not adopted | IDEiL's tables are Unicode data (abbreviations, box drawing, icons, terminal glyphs). |
| Module docstring: "Main results", "Notation", "Tags" | "Main definitions", "Implementation notes", "References" (Notation when there is any) | An application has definitions, not results; search tags serve a library's users. |
| No ticket ids | no ticket ids in comments or in test check names; a `docs/…` path in a module docstring's References may name a document whose file name carries one | A document's file name is its handle. |
| Generated files are not a Mathlib concept | checked like any file, fixed in the generator | Their sync stages (`abbrev-sync`, `casefold-sync`, `codicon-sync`, `theme-sync`) compare them with the generator's output. |
