# Blueprints: building, linking, and sites generated from code

A *blueprint* is the informal companion of a formalisation: definitions, statements and proofs in
mathematical prose, their dependency graph, and for each node a link to the Lean declaration that
formalises it. IDEiL works with blueprints written in Verso with verso-blueprint (it builds and
serves them), and it generates a blueprint site for any built Lake project that has none, from the
project's compiled code. It can also write a Verso blueprint for such a project, for the user to
continue by hand.

Where it lives:

- building and the resident build session: `Ideil/Project/Build.lean`, the reducer side
  `Ideil/UI/RunBlueprint.lean`, the bridge `Ideil/UI/EngineBridge/Build.lean`;
- detection of a Verso or a LaTeX blueprint: `Ideil/Project/Workspace.lean` (`versoMarker?`,
  `Workspace.blueprint?`, `latexBlueprintAt?`);
- links between the code and the site: `Ideil/Project/BlueprintAnchors.lean`,
  `Ideil/Project/BlueprintManifest.lean`, `Ideil/UI/RunWebJump.lean`;
- the extractor that reads a project's build: `Ideil/Project/AutoBlueprintCore.lean`,
  `Ideil/Project/AutoBlueprint.lean`, `Ideil/Project/AutoBlueprintCache.lean`,
  `Ideil/UI/RunAutoBlueprint.lean`;
- the generated site: `Ideil/Project/CodeSite.lean`, `Ideil/Project/CodeSiteStatements.lean`,
  `Ideil/Project/CodeSiteTex.lean`, `Ideil/Project/SiteGenerator.lean`, `Ideil/UI/RunCodeSite.lean`;
- the generator shipped in the app: the Lake package `generator/`, `scripts/generator-build.sh`;
- Create from Code: `Ideil/Project/Scaffold.lean`, `Ideil/UI/RunScaffold.lean`;
- the sorry tracker: `Ideil/UI/Sorries.lean`, `Ideil/UI/RunSorries.lean`, `Ideil/Project/Search.lean`.

How a site is served, its content policy, what a page's links may do and the freshness fingerprint
of a Verso blueprint are in `site-server.md`. What "proved" and the check marks on a site mean is in
`site-kernel-replay.md` and `proved-and-marks.md`; this note does not restate them. The user-facing
description is the manual's chapter "Blueprints and Web Tabs" (`manual/Manual/Guide/Blueprint.lean`)
and the architecture chapter "Blueprints and Sites" (`manual/Manual/Architecture/Sites.lean`).

## The problem

1. Build a project's Verso blueprint from inside the editor, show it beside the code, cancel a
   build, and never leave a process behind.
2. Go from a declaration to its node and from a node to its declaration, using data the site
   carries, not a second reader of the site.
3. Rebuild after a prose edit in seconds, not in the tens of seconds a full `vbp build` takes,
   without changing what the site contains.
4. Give every built Lake project a blueprint site, without writing anything into the project, and
   keep that site in step with the build.
5. Ship the site generator with the app, built from pinned sources without network access.
6. Treat everything that comes from a project (names, docstrings, TeX, HTML) as untrusted text, and
   run a project's code only in a folder the user trusts (`workspace-trust.md`).

## The design

### The site generator and its forks

Blueprint sites are written by verso-blueprint's `vbp`. IDEiL builds and ships `vbp` from the
project's forks of verso-blueprint, Verso and SubVerso, at the revisions `generator/lake-manifest.json`
pins (`bash scripts/generator-build.sh --pins` prints them). The forks are kept generic: nothing in
them names IDEiL, each change is its own branch, and the changes are meant for upstream. What IDEiL
relies on from them:

- **source anchors** on every node (below);
- the **side-by-side layout** (statement on the left, the Lean declarations with their highlighted
  source and hovers on the right; option `sideBySide`, flag `--side-by-side`);
- the **resident build session** (`vbp build --resident`);
- the **Project Stats page** and the **Ready to Prove page** (`{blueprint_work_queue}`);
- the **`code-site` command**, which renders a blueprint site from a JSON description of a project
  (format `verso-blueprint-code-1`, schema in the fork) instead of a Verso document.

A blueprint built with an unmodified verso-blueprint still builds, opens and is kept fresh; the
features that need fork data degrade as stated below (Reveal falls back to the manifest, Ready to
Prove says the site has no such page, builds are one-shot).

### Detection

A workspace has a **Verso blueprint** when its root holds `BlueprintMain.lean` or `VbpMain.lean`, or
its `lake-manifest.json` names `VersoBlueprint` (`versoMarker?`). A `blueprint/` folder alone is not
one: `lake exe vbp` needs VersoBlueprint in the manifest, and leanblueprint uses the same folder name.
A `blueprint/` folder in leanblueprint's layout (`web.tex`, `plastex.cfg` or `content.tex` in
`blueprint/src/`, or in the folder itself when it has no `src/`, else a `\lean{…}` macro in one of its first 64 TeX files of
at most 4 MiB each) is a **LaTeX blueprint** (`latexBlueprintAt?`). IDEiL does not build a LaTeX
blueprint; it reads its TeX as a source of informal statements for the generated site. A project may
have both. Detection only reads files, so it runs in a restricted folder too, and the trust prompt can
say what the folder holds.

### Building, serving and cancelling

`BuildKind.blueprint` is `lake exe vbp build --verbose` (plus `--reproducible` when the project's
VersoBlueprint has it), `.blueprintServe` the same with `--serve`, whose preview server prints
`Preview URL: http://127.0.0.1:<port>/`, kept in `Run.url`. A `Run` is a handle on one background
process; the UI thread reads it through `Run.snapshot` from `Hooks.poll`, which only reads refs. The
reducer only asks (`Cmd.blueprint op`) and hears back through `EngineUpdate.blueprint`. The commands
are Blueprint: Build, Rebuild (force), Build and Serve, Stop Server, Open, Open in Web View, Open in
Browser, Reveal in Blueprint, Ready to Prove, and Build: Cancel (`MenuTree`'s Blueprint menu; the
commands are listed in `Ideil/UI/Commands.lean`). Blueprint: Open serves the built site through
IDEiL's in-process server (`site-server.md`); an open that finds no site builds first and opens when
the build has ended (`SiteState.pending?`, `RunWebJump.siteKick`).

`Run.cancel` ends a run and every descendant (`Ideil.Rt.IO.termTree`: the process tree stopped,
SIGTERM to each member, SIGKILL 300 ms later); exit code 130 and the last line `cancelled` are written
by the waiter task once the output pipes are drained, never from the UI thread. The tree is stopped
before it is listed so that a child forking a grandchild at that moment is not missed.

A finished run's status line quotes the last `error:` line of its output when no diagnostic was
parsed (Lake's closing `error: build failed` only when there is no other), else its last line, cut
at 120 characters (`finishedSummary`, `lastErrorLine?`).

### The resident build session

A project whose VersoBlueprint has `vbp build --resident` (`BlueprintCache.residentAvailable`) builds
through one long-lived `lake exe vbp build --verbose [flags] --resident` per workspace
(`startBlueprint`, `startResidentBuild`). The session builds once when it starts, then once per
request line on its standard input: `build`, or `build --full` for Rebuild (force). Every build it
serves ends with one line

    vbp resident: done exit=<n> mode=<full|chapters|unchanged> ms=<t> chapters=<…>

(`parseResidentDone?`). Inside the session the generator keeps the imported environment, the
evaluated document and the highlighted sources. When only *included chapters* changed (modules the
document root includes, imported by nothing else, with an unchanged header), it elaborates them
in-process, substitutes their parts in the document, rebuilds the blueprint state from them and runs
the generator's `main` again; any other change goes through Lake. A lakefile, manifest or toolchain
change ends the session with `vbp resident: restart`, and IDEiL starts a new one for the pending
request. The fork's resident output is byte-identical to a one-shot `vbp build` (checked by `diff -r`
on the two test projects below).

`startBlueprint` keeps the interface of a one-shot run: it returns a `Run` that collects the lines of
one request and ends at its `done` line, so freshness, page reloads and cancel are the same for both
paths. IDEiL's fingerprint (`site-server.md`) decides *whether* to build; the session decides only *how
much* to rebuild.

The invariants of `ResidentSession`:

- **At most one session** (`residentSession`). A request for another workspace, other arguments, or a
  session that is dead or busy ends the old session first (`stopResident`, which stops its whole
  process tree in a task, so the caller never waits). A build the user started (`byHand`) needs a
  session at the normal scheduling class; a session that an automatic build started at utility class
  is replaced, since a process's class cannot be raised once spawned.
- **Standard input is closed once** (`closeIn`, flag `inClosed`): a second close of the descriptor
  number could hit the next session's pipe, which may reuse it.
- **Prepare hints.** When a `.lean` file of the served blueprint becomes the active document, and
  after each build, the bridge sends `prepare <path>` (`prepareResident`) if the session is idle; the
  session imports that chapter's environment ahead of the first edit. Its reply (`mode=prepare`) is not
  a build's end and is ignored by the request's run.
- **Idle timeout.** A watchdog task per session (`residentWatch`) checks every 10 s (a quarter of the
  timeout when that is shorter) and ends the session once no request has run and none was sent for
  `IDEIL_BLUEPRINT_RESIDENT_IDLE` minutes (default 20; `off`: never). It stops only its own session
  (sessions are numbered, `ResidentSession.id`), so it never touches a newer one. The next build
  starts a new session. The signal is time since last use, not whether a blueprint tab is open: a
  prose edit rebuilds the site in the background whether or not its tab is shown, and the IO layer
  does not see tabs.
- Quitting IDEiL closes the session's standard input, which ends it; the session runs in its own
  process group, which ends with the editor.

### Source anchors: the contract between site and editor

The verso-blueprint fork writes these attributes into every page (`BlueprintAnchors` reads them):

| Where | Attribute or link | Value |
|---|---|---|
| root element of every node facet (statement or proof) with `(lean := …)` references, the element that also has the node's `id` | `data-lean-decls` | the declared names, space-separated, in authoring order, without duplicates; names missing when the site was built are included, so Reveal works for a declaration still being written |
| the element rendering one declaration | `data-lean-decl` | the declaration's name |
| the same element, when the declaration existed at build time | `data-lean-source` | `<path>:<startLine>:<startCol>-<endLine>:<endCol>` |
| the Lean panel's heading, per present declaration | `<a class="bp_lean_jump" href="lean:decl/<Name>">` | jump link |
| (side-by-side layout) | `lean:source/<path>:<line>:<col>` | jump link to a position |

- `<path>` is the declaring module's source path relative to its package's source directory, from
  the module name (`A.B.C` → `A/B/C.lean`): independent of where packages are checked out, and Lean's
  own module-to-file mapping. IDEiL resolves it against the workspace's source roots and package
  directories (`BlueprintAnchors.resolveSource`; the rules are in `site-server.md`).
- Lines are 1-based; columns are 0-based UTF-16 code units, Lean's declaration range as recorded at
  elaboration, which starts at the doc comment or first modifier.
- Names are `Name.toString` (Lean's escaping, `«foo bar»`); in `href`s they are percent-encoded as
  UTF-8 outside `A-Z a-z 0-9 . _ ~ - ' ! / :`, and IDEiL percent-decodes them.
- The jump links are hidden by the site's stylesheet unless the document element has a
  `data-lean-links` attribute, which IDEiL's web view sets on every page at document start: a
  browser has no handler for `lean:`, so on a published site the links would be dead controls.

On the IDEiL side: **Reveal in Blueprint** takes the declaration at the cursor (the innermost outline
declaration with its namespaces, else the identifier) and asks `AppJob.findNode`, which scans the
site's pages for the first element whose `data-lean-decls` names it and returns the page and `id`. A
site without anchors (built with an unmodified verso-blueprint) falls back to the manifest
(`BlueprintManifest`: the `previews[]` statement entries, their declaration names and `href`, read
tolerantly across schema versions, with only the needed members built from the JSON,
`JsonCap.parsePruned`). The web toolbar's **Lean** button lists the declarations of the shown page
(`AppJob.pageDecls`): the node the address's fragment names, else every node of the page; one is a
jump, several a pick. After every successful build or regeneration every web tab of the site forgets
its page declarations and asks again (`State.webDeclsRefresh`), because the graph page's node
declarations come from the manifest, which a rebuild can change on its own.

**Blueprint: Ready to Prove** opens the fork's *Ready to Prove* page (`BlueprintAnchors.readyPage`:
`Ready-to-Prove/index.html` first, else any page whose markup carries the work-queue class). The page
is computed by the fork at render time from the finished project graph. A site without it gets the
message that it has none; an unbuilt one, the message to build first. The menu row is always enabled:
deciding needs a scan of the built site, and the menu is static.

The side-by-side layout, the dependency graph with its node view (a click on a node shows its
statement beside its Lean side), the sidebar and the dark theme are the fork's; the manual's
"Blueprints and Web Tabs" chapter describes what the reader sees.

### The auto-blueprint extractor

`AutoBlueprintCore.extract` reads a built project's own declarations from its `.olean` files: nothing
is elaborated and nothing is written into the project.

- **Which modules** (`AutoBlueprint.plan`): the built modules of the root package and of its `path`
  packages (manifest entries of type `path`). A module that imports a `Verso*` module, directly or
  through another such module, is a document and left out. Of two modules that declare one name (they
  cannot be imported together) the later is skipped with the modules that import it, except that a
  Comparator challenge of the project (`ComparatorLayout.challenges`: a real folder `Comparator/<Name>/` with a
  challenge's name holding `Challenge.lean`; the module `Comparator.<Name>.Challenge`; `comparator.json` is
  never read) is always the one skipped, and it is skipped also when its solution module
  is one of the project's (the challenge's proofs are `sorry` by design; the `.ilean` files list no
  theorem proved by `sorry`, so a name clash cannot always be seen). A built module under `Comparator`
  whose source file is in no source folder of the lakefile (`BlueprintCache.srcDirs`) is left out: a
  challenge moved into its folder leaves the old build's files behind. When the lakefile's folders are not
  known (a `lakefile.toml` that the TOML reader refuses), no module is left out on that ground. Source
  modules of the packages' top-level folders without an `.ilean` are reported as *not built*
  (`Ilean.unbuilt`), never as failed.
- **What a declaration is**: a constant of one of the project's own modules whose name, with a
  private prefix removed, is not an internal detail (`Name.isInternalDetail`), that has a source
  range of its own, and that is not a companion Lean generates for an inductive type (constructor,
  recursor, `casesOn`, `noConfusion`, structure projection) or a matcher. Private declarations
  count, under their private name, with the name as written in `display`.
- **Edges**: statement edges from the type, proof edges from the value (a use in both is a statement
  edge), self edges dropped. An auxiliary constant of one of the project's own modules (`_proof_`,
  `match_`, equation lemmas, companions) is walked through, memoised, to the declarations and
  external constants it mentions; a companion stands for its type.
- **Status**: `axiom` and `opaque` by kind; `unverified` when a theorem's or definition's value is not
  in the imported data or its axioms cannot be collected; `sorry-here` when `sorryAx` occurs in the
  declaration or its own auxiliaries; `depends-on-sorry` when only its axioms (`Lean.collectAxioms`)
  contain `sorryAx`; `proved` otherwise. These are the extractor's labels for the site's data; what a
  site may call proved is decided as `site-kernel-replay.md` describes. Axioms are classified
  (`axiomClass`, `sortAxioms`) exactly as the fork's `Informal.Data.AxiomClass` does (`sorry`,
  `standard`, `compiler-trusted`, `other`, in the fork's display order), so a generated site and a
  written blueprint's stats agree.
- **Occurrences and hovers**: every constant a declaration's source mentions, with its position from
  the module's `.ilean`, and once per module the signature and docstring of each such constant
  (docstrings cut at a paragraph after at most 4,000 characters), so a generated page can show the
  source highlighted with hovers.

**Two routes, one source.** For a project on IDEiL's own toolchain the extraction runs in a worker
started for this request alone (`SharedRuntime.workerCommand`'s, with its runtime check and fallback;
`engine-worker.md`), answering `Req.autoBlueprint` through a handler that `EngineMain` passes to
`Worker.serve` (the extractor sits in the Project layer, which the Engine layer may not import). It
is not a document's worker: an imported environment stays for the life of a process, and importing
the whole project beside a document's environment would keep both. The worker gets Lake's plugins
for the modules (from the answer of Lake below), is bounded by `IDEIL_AUTOBP_TIMEOUT_MS`
(default ten minutes) and is killed after it. For a project on another toolchain, the extractor's own
file, compiled into IDEiL as text (`coreSource`, `include_str`) with a `main` appended
(`scriptMain`), runs under that toolchain's `lean --run` at utility class. So `AutoBlueprintCore`
imports only `Lean` and no IDEiL module, the two routes cannot drift, and the app ships no source tree
for it.

**What is up to date** (`Ideil.Project.BuildState`). A compiled file tells of its source and its imports
as they were at its build. An importer that was not built again keeps the axioms that a theorem of its
import had before, and Lean's `collectAxioms` believes them. So each request asks Lake, without a build:
`lake --no-build setup-file` for a header that imports the modules. Lake compares the sources, the
settings and the imports with its records, in the project and in every package; a package by path is the
user's own source, and an edit there counts as one in the project. When something is out of date Lake
names those modules but not their importers, so `judge` asks again without the ones that rest on them.
The root of an executable, which no import names to Lake, is asked about with `lake --no-build build +M`.
From the answer:

- a module that is not up to date stays in the data, but none of its declarations is `proved`: the
  status is `unverified`, and the site shows no positive mark. The message line names the module and
  the command (`lake build M`), and the site's front page lists it. Without an answer of Lake, this
  holds for every module;
- a module that imports, directly or through others, one that Lake does not name (no library has it any
  more, and its old compiled file is still there) is not up to date either; `lake clean` helps then;
- a `proved` declaration that rests on one with a `sorry` in the data is `depends-on-sorry`
  (`spreadSorry`): Lean's record of the axioms can be stale where Lake sees no reason to build. A
  declaration of a git package or of Lean is not in the data, so its record is taken as it is;
- the import reads the file that Lake names (`Request.arts`), so an old compiled file in another folder
  of the search path, or a module that is only in Lake's artifact cache, is read as Lake reads it;
- a compiled module that the project does not hold any more (its source is gone, or the module is now in
  another package) is not in the data, and the answer says why.

The data in the cache is as it was read; the judgement is made at each request and is not kept.
A build that writes files while a request runs takes `proved` from the modules above them.

**The cache** (`AutoBlueprintCache.dir`): `IDEIL_AUTOBP=<dir>|off`, else `IDEIL_HOME/autobp`, else
beside `IDEIL_CONFIG`, else `~/Library/Caches/ideil-cad/autobp/`; one folder per project named by 16 hex
digits of the hash of the root's real path (`projectDir`). The data of a module holds the status and
the axioms of each theorem, which depend on the proofs in the modules it imports; the files of the
module itself can stay the same when one of those proofs becomes `sorry`. So a module's cache key
(`AutoBlueprint.Built.keys`) covers its whole import closure (`Ideil.Project.ImportKeys`): the state
(inode, size and modification time) of the `.olean`, `.olean.server`, `.olean.private` and `.ilean`, and
of Lake's build record (`.trace`), of the module and of every module it imports, directly or through
others, in the project and in its packages, in each folder that holds the module; the file that Lake names
for each; which of these are the project's own; the toolchain by its name and by the path, size and modification time of
its compiled modules (of the file behind a link; a linked folder there gives no key); and the format tags (`moduleTag`, `AutoBlueprintCore.formatTag`). The imports are
those recorded in the `.ilean` files. Lake's `.hash` files are not used: Lake can put another compiled
file in place, from its artifact cache or from `lake cache unstage`, and leave the `.hash` of the earlier
one beside it. The price is that a build with the same result changes the keys above it. Each file is opened once per process and again only when its inode, size or
modification time changed, and the digests are made from the bottom up, so the cost follows the number of
modules and not the size of each closure. A module has no key when an import is not found, or has an `.ilean` without a
list of imports (the format of an old toolchain): it is read again each time. The keys are taken again
after the extraction, and data whose key changed meanwhile is kept without a key. Only modules whose
key changed are read again; with every key unchanged only Lake's question starts a process.

**The data**, in the cache folder. `index.json` (`format: "ideil-autobp-index-1"`):

```
{ "format", "root" (real path), "toolchain",
  "modules": [{ "module", "package" ("" = root package), "source" (relative to the root, "" when
                not found), "file" ("modules/<Module>.json"), "declarations" }],
  "documents": [module], "skipped": [{ "module", "reason" }], "unbuilt": [module],
  "outOfDate": [module],
  "declarations", "statementEdges", "proofEdges", "sorryHere", "dependsOnSorry" }
```

`modules/<Module>.json` (`format: "ideil-autobp-module-3"`), one `AutoBlueprint.Entry`:

```
{ "format", "key", "module", "package", "source",
  "data": { "module", "nodes": [Node, … by source position], "hovers": [Hover], "compat"? },
  "refs": [{ "name", "range", "parent"? }, … by position] }
Node = { "name", "display", "kind" (theorem | def | instance | structure | class | inductive |
         axiom | opaque), "isPrivate", "range"?, "selection"?, "signature" (pretty-printed at
         width 100), "doc"?, "status" (proved | sorry-here | depends-on-sorry | axiom | opaque |
         unverified), "axioms": [{ "name", "class" }] (display order), "attrs" (simp, instance,
         reducible, irreducible, noncomputable, deprecated, implemented_by, extern),
         "uses": [{ "name", "kind" (statement | proof) }] (sorted by name),
         "external": [name] (constants of other packages, sorted),
         "occurrences": [{ "range", "name", "isDef" }] (by position) }
Hover = { "name", "signature", "doc"? }
```

Ranges are LSP ranges as in the `.ilean` files (0-based lines, UTF-16 columns). `refs` are the uses of
the project's declarations the module's `.ilean` records (`parent`: the declaration the use is in).
Readers check `format` and refuse another. **Blueprint: Extract from Code** (palette only) runs the
extraction and puts the counts on the message line; the data is mainly the generated site's input.

### The generated site

`CodeSite` turns the extractor's data into the fork's `code-site.json` (`dataJson`) and runs
`vbp code-site`, which writes an ordinary blueprint site: a chapter per module, a node per declaration
(theorems numbered as theorems, every other kind as a definition), the dependency graph with its node
view, the summary, the Project Stats page, search and the light and dark themes. The rendering is the
fork's, so a generated site and a written blueprint look and behave the same; nothing in the fork
names IDEiL, and any tool that reads a build can write the input format.

- **Where.** The data, the site (`site/`) and the record (`site.json`, format `recordTag`) live in the
  project's cache folder, never in the project. The project of a folder is decided in one place
  (`AutoBlueprint.projectRoot`: the enclosing Lake workspace's root for a path package).
- **Which commands it takes** (`RunCodeSite`): Blueprint: Open and its variants, Build (regenerate
  from the modules whose build changed), Rebuild (force) (every module), Build and Serve (serve the
  generated site in process), Reveal, only when the workspace has no Verso blueprint (none detected, or
  a LaTeX one, whose commands say first that IDEiL does not build it). **Blueprint: Open Site
  Generated from Code** (palette only) opens it in any project. Opening generates without asking:
  the open already is the user's request for a site, and the message line says it is generated from
  the compiled code.
- **Highlighting from the build.** The token classes come from a lexer over the source text, the
  constants and their hovers from the `.ilean` occurrences and the extractor's hovers, rendered as
  SubVerso highlighted code by the fork's renderer. Re-elaborating each module (what a written
  blueprint's highlighting needs) is not done.
- **Module docstrings** are read from the module's source (`/-! … -/`); docstrings are Markdown,
  rendered by the generator with raw HTML shown as text and link targets other than web, mail and
  site-relative ones dropped.
- **Names** go into the generator's input through `CodeSite.shownName`: a word joiner (U+2060) after
  every `<` of the shown name, so no shown name holds a tag-like sequence; `name`, which ids, labels and
  `lean:` jumps use, is the declaration's own (`docs/SECURITY.md` S-24).
- **The headlines.** The generator accepts a project's Comparator challenges in one layout only, a folder
  `Comparator/<Name>/` with `Challenge.lean`, `Solution.lean` and `comparator.json` per challenge (the fork
  manual's chapter "Comparator challenges" has the rules); IDEiL does not check them again. For a project with
  Comparator files, `generate` first runs the generator's own layout check (`vbp comparator-check`,
  `CodeSite.layoutProblems?`, which reads files only) and stops when it refuses: the message line names the
  first rule broken and the count (`ComparatorText.layoutMessage`), or for the single-challenge layout
  the layout's first rule and the palette command Blueprint: Migrate Comparator Layout… (with the fork's
  command `lake exe vbp comparator-migrate --name Main --dry-run` as text); the generator's lines go to the
  Build panel. The command (`Ideil/UI/RunComparatorMigrate.lean`, `CodeSite.migrate`) runs the fork's own
  migration in two steps: its dry run, whose moves a dialog lists with `[Move Files] [Cancel]` and Cancel
  selected, then, only after Move Files, the moves. Rejected: migrating as part of a generation (it edits the
  project's files, a `lakefile.toml` among them, without being asked), and offering the command as text only
  (the user has to find and run `lake exe` by hand, and a Lake run in a project whose packages are missing may
  fetch them; the command runs the generator IDEiL already runs, which reads and moves files only). A written Verso blueprint whose `vbp build`
  is refused gets the same message line. Then `generate` builds each challenge module with the project's own
  Lake (`buildChallenges`), and the generator compares each solution from the project's build, given the
  project's Lean installation as `LEAN_SYSROOT`, into one headline band per challenge. Which challenges are
  compared when one did not build is the choice of "Several challenges and a challenge that does not build"
  below. A generator that does not know `--challenge-not-built` is run again with `--no-comparator`. The kernel
  replay behind the site's marks is `site-kernel-replay.md`.
- **Informal statements** (`CodeSiteStatements.gather`), first found wins per declaration: a built
  Verso blueprint's manifest (its rendered statement read back from `blueprint-html-cache.json` to
  Markdown with math, `htmlToMarkdown`, keeping paragraphs, lists, emphasis, code, web links and
  formulas, dropping every other element's markup and attribute; its TeX prelude from its front page),
  a leanblueprint folder's TeX (`CodeSiteTex.nodes`, matched by `\lean{…}`; its macros as the prelude,
  `CodeSiteTex.prelude`, written as KaTeX `\def` lines), LeanArchitect's
  `@[blueprint (statement := /-- … -/)]` attribute (read from the source text), and a docstring with a
  formula. TeX prose becomes Markdown with every Markdown-active ASCII character escaped and formulas
  kept as written. The fork renders each formula as its own Blueprint math element with the prelude.
  TeX files are those the detection lists plus what they `\input` or `\include`, only when the real
  path lies inside the blueprint folder. Limits: 4 MiB per TeX, HTML or JSON file, 256 TeX files and
  16 MiB in all, 64 MiB for a manifest or HTML cache, 256 KiB of text from one place, 64 KiB of
  Markdown per statement, braces nested 32 deep, 2,000 macros. `\uses{…}` is read but adds no edge: the
  graph's edges are the compiled code's.
- **Build-time math fonts.** The generator typesets formulas with the New Computer Modern fonts; the
  app's generator gets the bundle's copy (`SiteGenerator.mathFontsDir?`), and without them leaves every
  formula to the page.
- **Freshness** (`CodeSite.check`, no module loaded): the current module keys (the same
  `keysOf`, so a rebuilt import makes the site stale; a module without a key does too), the fingerprint of the files
  the stats page reads (`BlueprintCache.statsInputs`), every file the statements were read from with
  its size and modification time (looked for whether present or not, so a blueprint built later is
  seen) and the generator's identity (`generatorId`). Stamps, not content hashes, because the check
  runs after every Lake build and a manifest can reach tens of megabytes. The site follows the build:
  a Lean edit counts once built; the check also runs when a Lake build ends while the site is shown, and
  two seconds after a save of a non-Lean file of the project or of any of its challenges' `Challenge.lean`
  (`CodeSiteView.challengeSrcs`, `codeSiteKick`, `BpAuto.debounceMs`). A stale shown site gets the blueprint banner, is regenerated in
  the background, and its tabs reload where they were.
- **The generation lock** (`withGenerationLock`): an exclusive file lock (`flock`, through
  `Handle.tryLock`) on `generation.lock` in the project's cache folder, with the holder written beside it
  (`generation.owner`: process id, start time as `ps` reports it, program). The system releases a file
  lock when the holding process ends, however it ends, so no stale lock is left; file handles are not
  inherited by the generator or Lake. On a file system without file locks the named holder decides: the
  lock counts as held while a process with that id and start time runs. In the app a generation that
  finds the lock held answers at once (`Result.busy?`, `AppMsg.codeSiteBusy`); the message line names the
  holder, the reducer asks again every second (`codeSiteRetryMs`), and **Build: Cancel** stops the wait.
  `ideil-engine --code-site` waits and says for whom on standard error. Rejected: a lock folder with the
  holder's id taken over when the holder is gone (two waiters can both see it gone and race), and an age
  limit (a killed generation would block the next for that long).
- **Trust.** Generating imports the project, which runs its `initialize` code, so it is a `blueprint`
  effect; `AutoBlueprint.run` checks `Trust.forWorkspace` itself, the shell's chokepoint checks the
  job, and in a restricted folder the open waits for the trust prompt and resumes after **Trust**
  (`CodeSiteView.afterTrust?`). Serving is a `site` effect whose subject is the project, not the cache
  folder.

**Every generation writes the whole site.** The generator adds to the folder it writes into and
removes nothing, so a site written over an earlier one would keep that one's leftovers: the pages of
a module that is gone, the drawings of a graph that changed, the files of an earlier generator. Each
generation therefore writes into an empty folder (`CodeSite.nextSite`, `site.next` beside `site/`),
and `CodeSite.replaceSite` moves the earlier site aside, renames the new one into its place and
removes the earlier one once the generator succeeded; a failed generation removes its own folder and
leaves the earlier site as it was. Emptying `site/` before the run instead would leave an open web tab
without its pages for the whole generation (minutes on a large project), and the renames take a
moment.

**The dependency graph** is laid out and drawn by the generator while it writes the site
(verso-blueprint's `Informal.GraphLayout` over PILean's layered layout, in Lean): every view in the
four directions and, for a graph of several parts, packed and unpacked, and the neighbourhood views
(one drawing per distinct set of nodes within one to three hops, the sets of at most 150 nodes, up
to 192 MiB of such drawings for a graph), as inert SVG; the first drawing is in the graph page, the
others in the site's data folder, fetched when shown. IDEiL passes the generator nothing for it: no
option, no program on the `PATH`. The alternatives are Graphviz's `dot` run while the site is built
(a program the user must install) and the layout in the page by d3-graphviz, whose Graphviz is
compiled to WebAssembly (a content policy that allows WebAssembly, `'wasm-unsafe-eval'`, a graph
shown only after a script ran, and five more licences in every site, Graphviz's Eclipse Public
License among them). Drawing at generation time needs none of these; it costs generation time and
site size on a large project, measured on PrimeNumberTheoremAnd under "Measurements". The page fits the
drawing again when its canvas changes size and keeps the panels that are open: in IDEiL's web view a node
view that makes the page taller brings a classic scroll bar, which narrows the canvas by 17 points, and a
re-fit that closed the open node view would close it about 0.2 s after the click (the `codesite` flow on the
Rokicki site clicks a node and follows its view's links).

**Which generator runs** (`SiteGenerator.locate`): the test build's `IDEIL_BLUEPRINT_GENERATOR` (the
product reads no test hook, `product-build.md`); else the app's own generator, when the toolchain's
shared runtime passes the check; else a `vbp` beside the executable; else the project's own
`.lake/packages/VersoBlueprint/.lake/build/bin/vbp`. When none runs the message says why, naming what
kept the app's generator from running. The generator runs as a child process at utility class through
the ordinary spawn path, only in trusted folders.

### Several challenges and a challenge that does not build

Project Stats has one headline band per Comparator challenge (schema 11), and a challenge's build can fail
while another's succeeds. `comparisonOf` takes the challenges' builds and chooses what the generator is told:

- **Chosen.** When at least one challenge built, every challenge is compared, and the generator holds each to
  its source by its own check of the build record of the challenge's compiled module: a challenge that did not
  build (its record is missing or does not match the source) is reported "not compared" on its own band. The
  message line says "not built, so not compared on its band: <module>: <why>". Only when none built does IDEiL
  pass `--challenge-not-built` with every reason, and no band is compared.
- **Rejected.** Marking every band "not compared" whenever any challenge fails to build. It is never wrong, but
  it hides the verdicts of the challenges that built, and its reason would name another challenge's failure on
  a band whose own challenge built.

IDEiL computes no verdict in either case: what a band says is the generator's, and the Comparator pages repeat
it.

### The project statistics

The Project Stats page is computed by the fork when the site is built, from the project's files and
the Lean environment the site is generated from; IDEiL computes none of its numbers. The fork appends
it to the document's top-level parts for the HTML outputs only (`statsPage := false` or
`--no-stats-page` turn it off), and it is reached from the site's own table of contents; there is no
IDEiL menu entry. IDEiL's part is freshness: the page's inputs (`BlueprintCache.statsInputs`: the
README, the licence, every `comparator.json`, every `.lean` file under the root and every file under
`Comparator/`, links not followed) are
one more chapter entry of a Verso blueprint's fingerprint (`statsChapter`) unless the generator turns
the page off, and part of a generated site's record. The manual's "Project Stats" section lists what the
page shows and what each figure counts.

### The generator in the app

`generator/` is a Lake package of its own beside `manual/` and `proofs/`. Nothing in IDEiL imports it,
so IDEiL's library and its builds gain no Verso dependency, and its workspace is the fork's, so Lake
builds `vbp` as a project would. Its default target `ideil-vbp-lib` links the objects of `vbp` and
`c/ideil_engine_entry.c` against the Lean toolchain's shared runtime as `libideil_vbp.dylib`
(install name `@rpath/libideil_vbp.dylib`, no rpath). The bundle runs it with the engine worker's
launcher,

    ideil-engine-rt <toolchain>/lib/lean <bundle>/Contents/Frameworks/libideil_vbp.dylib code-site …

after the toolchain's runtime libraries passed the same size and SHA-256 check as the engine worker's
(`Ideil.Engine.SharedRuntime.check`; the verdict is shared). The launcher calls the library's exported
`ideil_engine_main`, which `c/ideil_engine_entry.c` defines as a call of the `main` Lean compiles for an
executable's root, so the launcher and the entry file are reused unchanged. The generator's code is
compiled by IDEiL's toolchain and runs on its runtime; the project's toolchain is passed as
`LEAN_SYSROOT` for the headline's import. A project on another toolchain still gets a site; its
headline says why the comparison could not be read.

`scripts/generator-build.sh` fills `generator/.lake/packages` from checkouts already on the machine, in
order: the folders of `IDEIL_GENERATOR_SOURCES`, the main checkout's `generator/.lake/packages` (in a
git worktree), `manual/.lake/packages`, the checkout's own `.lake/packages` (PILean and LeAnTeX), the
clones beside the repository (the forks and PILean), and the shared test projects' packages. A checkout at the pinned revision with no local change is copied as an APFS clone
(its build comes with it); a repository that holds the revision is cloned locally and checked out; a
partial clone is never a source. Nothing is fetched unless `--fetch` is given; Lake then builds with git
limited to local transports and no build-cache downloads, so a package Lake would fetch stops the build.
A missing pin stops it with a message naming the package, its revision and the ways out
(`IDEIL_GENERATOR_SOURCES`, `--fetch`, `bundle-app.sh --no-generator`).

No shipped binary may hold a path of the build machine (`scripts/build-manifest.py paths`,
`build-manifests.md`), so `generator/lakefile.lean` compiles the entry file and MD4Lean's C wrapper with
`-ffile-prefix-map` and links that wrapper object in place of MD4Lean's own; MD4Lean's sources are not
changed. `scripts/bundle-app.sh` copies the library to `Contents/Frameworks/libideil_vbp.dylib`, refuses
a Homebrew reference or an rpath in it, signs it, and records the generator's pins in
`BUILD-INPUTS.json`; `--no-generator` leaves it out. The third-party notices of what the library and
its sites contain are in `docs/THIRD-PARTY.md`.

### Create from Code

**Blueprint: Create from Code** (palette only) writes a Verso blueprint for the project into a new
folder beside its library, from the generated site's data (`code-site.json`), so the user can continue
it by hand (`Scaffold`). It reads that data and does not start a generation itself: generating runs the
project's code, and this command only writes files. Without the data it says to open the generated site
first.

- **Where**: `blueprint/`, or, when that exists, `blueprint-2/`, `blueprint-3/`, … after a dialog whose
  selection starts on Cancel. An existing folder is never written to. The folder is filled under a
  temporary name in the project root and renamed into place, so a failure leaves nothing; deleting the
  folder undoes the command. After writing, the new `BlueprintMain.lean` opens.
- **What**: one chapter per module, a node per declaration (private ones left out: a `(lean := …)` cannot
  name them) with `(lean := …)` and `(uses := …)`, the statement the generator found, else the
  docstring, else nothing (an empty node counts as having no informal statement, which is true); a proof
  block for each theorem; the graph and summary pages.
- **Its own Lake package** (`lakefile.toml`, `lake-manifest.json`, `lean-toolchain`): it requires the
  project by path and the forks at the revisions of `generator/lake-manifest.json` (compiled into IDEiL,
  so the pins move with the generator's). The manifest is written, not resolved (resolving needs the
  network): the project and each package of the project's own manifest as path entries into the
  project's packages folder, so the build reuses the project's build and writes nothing into the
  project, then the generator's pinned packages the project lacks. The lakefile names the project's root
  (`verso.blueprint.projectRoot`, `projectRootOption`), so the new site's Project Stats page reports on
  the project.
- **Untrusted text** reaches the generated source only through `litOf` (a Lean string literal) and
  `textOf` / `mathOf` (Verso inline text with every ASCII punctuation character escaped, white space
  folded, control characters dropped; a formula as an inline code span, which holds anything but a
  backtick). Labels and file names are made by IDEiL from a fixed alphabet (`labelOf`); module names go
  into `import` lines only as guillemet-quoted components without guillemets or control characters
  (`importOf?`), else the module is left out and named in the README.
- In a restricted folder the command opens the trust prompt and does not run itself after **Trust**.
- The project's TeX prelude is not carried over.

### The sorry tracker

**Lean: Sorry Tracker** lists every `sorry` of the workspace in the panel's Sorries tab. A hit is the
whole word `sorry` (identifier characters of `Ideil.Core.isIdentChar` on both sides, so `sorry_lemma`,
`sorryAx` and `sorry'` are not hits, `.sorry` and `(sorry)` are) outside `--` comments, string and
character literals and nested `/- -/` comments, doc comments included, with the comment state carried
across lines (`Sorries.scanLines`). The disk scan (`Search.sorryHits`) walks `.lean` files under the
root (`.lake`, `.git` and hidden entries skipped), at most 2,000,000 bytes per file and 5,000 hits, on a
job thread. `mergeSorries` puts each open buffer's own hits in place of its file's, so unsaved text wins,
and adds an `(engine)` row for a declaration the engine reports with a sorry that no textual hit covers.
Rows read `? <rel>:<line>:<col>  <decl>` (1-based, the enclosing declaration from `declBefore`); Enter
or a click jumps. Once opened the rows follow every save and F5; the status item `? N sorries` shows the
count after the first scan. The scanner lives on the UI side so the reducer stays free of
`Ideil.Project`; the disk side imports it.

## Alternatives considered

- **A native work queue and blueprint reader in cells.** Replaced by the fork's Ready to Prove page and
  the site in a web tab: the page is computed from the same graph the site draws, and a second reader of
  the site's HTML would duplicate the fork.
- **Anchor paths relative to the workspace** instead of the package's source directory: they depend on
  where packages are checked out.
- **Jump links always visible**: they would be dead controls on a published site.
- **Faster rebuilds by re-emitting changed chapters only** (`--only-chapters`): emission is under a second
  of a build of tens of seconds. **Skipping Lean work on a prose edit**: a Verso chapter is a Lean module,
  so a changed chapter must be elaborated; what a resident session avoids is everything that does not
  depend on the edit (imports, the root module, the generator's start-up, highlighting).
- **An idle timeout keyed on open blueprint tabs**: tab presence is a weaker signal than use, and the IO
  layer does not see tabs.
- **The generated site drawn by IDEiL**, or a program on IDEiL's side using the fork as a library: the
  first would duplicate every page of the fork and drift, the second would make IDEiL's build a Lake
  dependent of verso-blueprint and its dependencies.
- **The fork reading a leanblueprint folder itself**: it would put a TeX reader and a manifest reader into
  a generator whose input is otherwise plain data. **A structured statement form** instead of Markdown
  with math: safer by construction, but IDEiL would have to parse docstrings' Markdown.
- **Extraction in the active document's worker**: it would keep the whole project's environment beside the
  document's for the tab's life. **A field on the `Engine` interface** for the request: every engine
  would gain a request only one answers.
- **Asking Lake for the default targets** when naming a module to build: a Lake run per warning. The
  lakefile is read instead (`DefaultTarget`), and anything not recognised gives the explicit
  `lake build <Module>`, which is right in every case.
- **The generator as a dependency of IDEiL's lakefile or of `manual/`**: IDEiL's (or the manual's)
  workspace would resolve Verso, verso-blueprint and their dependencies on every build. **Copying a test
  project's `vbp`**: not built from pinned sources by IDEiL's build. **A second launcher** or an entry
  name per library: no gain over reusing the engine's.
- **Overwriting or merging into an existing `blueprint/`**, or sharing the project's packages folder for
  the created blueprint (which would write the forks into the project's `.lake`).

## Measurements

**Resident builds** (Apple M2 Ultra, November 2026, APFS clones of the Rokicki and Noperthedron
blueprint projects; other work ran on the machine, about ±20 %). One-shot: wall time of
`lake exe vbp build --output _out/site --reproducible --verbose`; resident: from the `build` request to
the `done` line; three runs each. Prose edit: one chapter's text (Rokicki `PartialSums`, Noperthedron
`Chapters/Prelims`); Lean edit: a parenthesised statement (Rokicki) or an edit in
`Noperthedron/Cayley/Soundness/CayleyMatrix.lean`.

| Case | Rokicki one-shot (s) | Rokicki resident (s) | Noperthedron one-shot (s) | Noperthedron resident (s) |
|---|---|---|---|---|
| nothing changed | 15.6 / 15.0 / 14.8 | 0.67 / 0.67 / 0.66 | 10.2 / 10.2 / 10.0 | 1.41 / 1.41 / 1.40 |
| one chapter's prose | 23.7 / 23.5 / 23.7 | 8.33 (first) / 2.18 / 2.40 | 16.1 / 16.0 / 16.0 | 8.35 (first) / 2.29 / 2.44 |
| one Lean statement | 32.7 / 32.7 / 33.6 | 33.9 / 34.4 / 35.8 | 20.1 / 19.9 / 20.8 | 26.3 / 20.1 / 20.4 |
| session start (full build) | | 14.6 | | 10.7 |

The first prose edit of a chapter pays the import of its environment, once per session and chapter;
a chapter prepared by a hint rebuilds in the warm time. A Lean edit is Lake's rebuild plus a reload in
the session, about as fast as a one-shot build. A session held about 6.5 GB physical footprint on
Rokicki with one chapter environment kept (`vmmap`).

**The generator library** (machine not recorded, November 2026; `ls -l`): verso-blueprint's
statically linked `vbp` is 237,525,104 bytes, the same objects as `libideil_vbp.dylib` on the shared
runtime 53,608,560 bytes; the bundle grew by 53,315,425 bytes. Generating Rokicki's site with
`--no-comparator` (wall time, three runs, load average 9 to 11): library 1.97 / 1.42 / 1.44 s, static
`vbp` 1.69 / 1.37 / 1.40 s; the first run loads the library cold. Filling `generator/.lake/packages` from
local checkouts with the folder removed and building took 90 s without network, and the library wrote a
byte-identical Rokicki site.

**The graph drawn at generation time** (Apple M2 Ultra, 17 November 2026, load average 4 to 7; other
work ran on the machine). The generator library at verso-blueprint `7fa5b31a` and PILean `03a97d84` is
65,797,744 bytes (63,290,816 at `9f7cabb5`, whose sites lay the graph out in the page); a test bundle is
815,140 KiB against 812,584 KiB for one at `9f7cabb5` (`du -sk`). A site generated from
PrimeNumberTheoremAnd's build (2,866 declarations in 104 modules, a copy of `/tmp/pnt7`) through the
bundle's `ideil-engine --code-site` with the kernel replay on: 531 s in all, 34 s reading the build and
497 s in the generator, of which the kernel replay (84,978 constants accepted) ended 144 s after the
generator started and the rest wrote the site and its drawings. The process tree's resident memory peaked
at 4.9 GiB in all (the generator 4.15 GiB, the replay's checker 1.05 GiB, the engine 349 MiB; sampled
every 2 s). The site is 952 MiB in 10,462 files, 260 MiB of them the graph's drawings (10,160 files: 87
views in four directions and the neighbourhoods; of 5,337 neighbourhood sets, 237 are larger than 150
nodes, and 1,075 drawings are left out); a site of the same project from the generator at `9f7cabb5` was
611 MiB. The generator's limit (`CodeSite.timeoutMs`) is fifteen minutes for that reason: ten would leave
a project of this size about 100 s, less on a slower machine. The written blueprints: Rokicki's site
went from 22 to 31 MiB (`lake exe vbp build`, 131 s with the replay), Noperthedron's from 31 to 39 MiB
(107 s).

## What is tested and what is proved

Tested:

- building, serving, cancel: `LeanTests/BlueprintBuild.lean`, `tests/pty/test_blueprint_commands.py` (process trees with a
  fake `lake` from `tests/fixtures/blueprint/`), `tests/gui/blueprint_build_mouse.txt`;
- the resident session and its idle timeout: `LeanTests/ResidentBuilds.lean`;
- detection and build messages: `LeanTests/BlueprintFolders.lean`, `LeanTests/NotBuiltImports.lean`;
- anchors, Reveal, Ready to Prove: `LeanTests/ReadyToProve.lean`, `LeanTests/WebTabLinks.lean`,
  `tests/gui/split_blueprint_mouse.txt`; the fork's own anchor tests are in the fork;
- freshness: `LeanTests/BlueprintFreshness.lean`, `tests/gui/blueprint_fresh_mouse.txt`;
- the extractor: `LeanTests/AutoBlueprint.lean`, `LeanTests/AutoBlueprintUi.lean`, the fixture
  `tests/fixtures/autobp-plugin`;
- the generated site: `LeanTests/CodeSiteUi.lean` (the generation lock among it),
  `LeanTests/CodeSiteStatements.lean`,
  `LeanTests/SiteGenerator.lean`, `tests/gui/web_codesite.txt`, `tests/gui/web_codesite_restricted.txt`,
  `tests/gui/web_stats.txt`, `tests/gui/bundle_codesite.txt` (the app's own generator);
- the generator build: `tests/build/generator_build.sh` (planted trees, offline);
- Create from Code: `LeanTests/Scaffold.lean`, `tests/build/scaffold_build.sh` (hostile text through the
  real Verso parser), `tests/gui/web_scaffold.txt`, `tests/gui/web_scaffold_build.txt`;
- the sorry tracker: `LeanTests/SorryTracker.lean`, `tests/gui/sorry_tracker_mouse.txt`.

Proved: `proofs/IdeilProofs/Project/BlueprintAnchors.lean` `sourceRelOk_join` (an accepted `lean:source`
path, joined to a base as text, is the base, a `/` and the path, which has no `..` component, no leading `/`
or `~`, no backslash and no NUL; that the opened file lies inside the project once links are resolved is
tested, not proved); the server and link-gate theorems listed in `site-server.md`.
Nothing about the extractor, the generated data, the scaffold's escaping or the resident session is
proved.

## Known limits

- A chapter imported by another chapter, a chapter whose header changed, a chapter in the module system,
  and any non-chapter module take the Lake path in a resident session. A session rescans its sources per
  request and holds several gigabytes; the first edit after the idle timeout pays a new session start.
- The generated site's highlighting has no local variables' types, no hovers on notation or tactic
  keywords, and no tactic states or messages.
- The extractor's statuses come from the imported data; they are not a kernel check (see
  `site-kernel-replay.md` for what is checked).
- Of two modules declaring one name, the later is left out of the generated site with its importers.
- Formulas typeset when the site is built (the generator's math fonts) replace the script renderer in the
  informal statements, but not in a declaration's docstring shown in the formal column of a node view: the
  generator leaves those as TeX for the site's own KaTeX script, which renders them in the page. A
  theorem whose docstring is also its informal statement therefore shows its formulas twice in the node
  view, once as the stored pictures and once rendered by KaTeX (from the site's own folder; nothing is
  fetched from elsewhere). The flow `bundle-codesite` pins this as it is.
- Create from Code leaves out private declarations and the project's TeX prelude; formulas using project
  macros need the prelude added by hand.
- The sorry tracker is textual: a `sorry` produced by a macro is found only through the engine's report on
  an open file.
- Freshness has the limits stated in `site-server.md`; **Blueprint: Rebuild (force)** is the remedy.
