# The manual

IDEiL's manual is a Lean program: a Verso document (Verso's Manual genre) in its own Lake package,
`manual/`, that requires IDEiL by path and imports its modules. Whatever a page says about the code can be
checked against the code when the manual is built. The site is built by `scripts/docs-build.sh`, bundled
into the app as `Contents/Resources/docs/html-multi`, and opened from Help ▸ Documentation.

Where it lives: `manual/lakefile.lean`, `manual/Main.lean` (the site's configuration), `manual/Manual.lean`
and the parts under `manual/Manual/` (`Guide/`, `Architecture/`, `Api/`, `NonLean.lean`, `Licences.lean`),
the markup extensions `manual/Manual/Meta.lean`, `manual/Manual/Meta/Roles.lean`,
`manual/Manual/Meta/Excerpt.lean`, `manual/Manual/ApiMeta.lean` (the markup builds its HTML with Lean's
core `Lean.Html`: the constructors `element`, `text` and `raw`, and the literal `html%{…}`; PILean's adapters
read Verso documents through Lean's syntax views, `InlineView` and `BlockView`); the gates `scripts/docs-build.sh`,
`scripts/docs-coverage.sh`, `scripts/api-coverage.sh`, `scripts/docs-reference.sh`, `scripts/docs-ratchet.py`;
the screenshots `scripts/docs-shots.sh`; serving in the app `Ideil/Project/Docs.lean` and
`Ideil/UI/RunHelp.lean`. The chapter for page authors is "The Manual and Its Checks"
(`manual/Manual/Architecture/Docs.lean`); this note gives the design and the reasons.

## The problem

1. A manual of an IDE drifts from the code: renamed declarations, removed files, changed keys. Every name a
   page uses that can be checked should be checked when the site is built.
2. The API reference should cover every module and every public declaration, from their docstrings, with no
   hand-kept list.
3. The manual should work inside IDEiL with no network, and links from a page to IDEiL's own source should
   open that source.
4. Building the manual must not make IDEiL's own build depend on Verso.

## The design

### The package and its linking

`manual/lakefile.lean` requires the project's forks of SubVerso and Verso (pinned in
`manual/lake-manifest.json`; the forks' changes are meant for upstream), `ideil` from `..` (the docstrings of
the API reference are IDEiL's own), `ideil-proofs` from `../proofs` (for the chapter on proved properties),
and PILean's adapter for Verso's Manual genre (the figures, drawn when the site is generated). Its toolchain
is IDEiL's. Targets: `lean_lib Manual`, the default `lean_exe ideil-manual` (`Main.lean`), `ideil-book-links`
(the books' Open in Scratchpad links, `library-and-books.md`) and `ideil-figures-sheet` (every figure on one
contact sheet for review). Nothing in IDEiL requires `manual/`, so the app's `lake build` never builds Verso.
Updating the forks is a deliberate act (`lake update verso subverso` in `manual/`, a rebuild, a look at the
site, the manifest committed); nothing follows a branch by itself.

Because `ideil` comes from `..`, the repository root precedes `manual/` on the source search path, and on
macOS's case-insensitive file system the root's folder `manual` is also a folder `Manual`. SubVerso's
`subverso-extract-mod`, which writes the highlighted source of a module, therefore looks for a module in every
root of the search path and takes the first that holds its file (the fork's `findModuleSource?`); a lookup that
settled on the first root with a folder of the module's first name found no `Manual.*` module, and the figure
pages then showed signatures. `scripts/docs-build.sh` fails on a figure page that shows signatures.

The manual's executable imports every page, and so every IDEiL module a page documents, and links them. Lake
links the `extern_lib`s of every package in the executable's dependency closure, so IDEiL's C library comes
with `require ideil`. The GUI's `@[extern]` functions are not an `extern_lib`: their C is the
`moreLinkObjs` of the GUI's executables and test programs, with the system frameworks. **Link stubs,
generated**: the target `docs_stubs_o` reads every `.lean` file under `IdeilGui/` at build time, writes one
`void name(void) { abort(); }` per `@[extern "name"]`, and the `extern_lib ideil_manual_stubs` links it. The
manual never calls them: it runs no GUI code, and the modules' `initialize` blocks only make refs. Generated
from the sources, so a new extern or a new native module of the GUI needs no edit, and nothing tracked is C
(`docs/PURITY.md`). The `Ideil` library keeps its C in its own `extern_lib` (`libideil_c`), which needs no stub;
a binding of `Ideil` whose C only an executable links would break the manual's link.

A module that defines `main` (the executables' roots: `Main`, `EngineMain`, `IdeilGui.Main`, the product
mains) cannot be imported beside the manual's own `Main.lean`. Their API pages are written from the source
instead (`manual/Manual/Api/Program/`: the usage text, the module docstring and the declarations' docstrings).

### The site's configuration

`manual/Main.lean` runs Verso's `manualMain` with IDEiL's configuration:

- the logo (the Welcome mark drawn by PILean, `.lake/build/art/logo.png`), the stylesheet of
  `Manual.Style`, the screenshots of `manual/static/shots/`, and the licence texts of `vendor/licenses/` as
  `licenses/` (the Licences page links each file; the bundle carries the same folder);
- no Markdown renderer in the page: docstring Markdown is rendered when the site is built, so the site
  carries no `marked.min.js`;
- three levels of pages (`htmlDepth := 3`): the API reference's module pages sit below its layer pages,
  while the User Guide's and the Architecture's chapters keep their sections on one page
  (`htmlSplit := .never`);
- **the build footer** on every page. The Proved Properties renderer writes its own footer
  from the same identity (`scripts/proved-pages.py`). Verso pages use `IDEiL` and the build identity between two HTML comment markers,
  which read "development build" in the source tree and which `scripts/bundle-app.sh` fills in with the
  bundle's identity (`scripts/identity.sh html`), with a link to the "This Build" page;
- **source links**: `IDEIL_MANUAL_SOURCE_URL` is the address of the source in a repository browser. The
  pages name it in a `<meta name="ideil-source-url">` tag, and a small script turns each source location into
  a link `<url>/<path>#L<line>` only when the page is not shown by IDEiL (IDEiL marks its pages
  `data-lean-links` and opens `ideil:` links itself). Empty, a location outside IDEiL is plain text;
- **the figures**: every `:::figure` and `:::annotated` block is drawn by PILean when the site is generated,
  written below `-verso-data/pilean-figures/` with its manifest, and checked after the site is written.

### What a page can refer to

Each of these fails the build when what it names does not exist, so a rename in the code cannot leave a
stale name on a page:

- `{name}` with a declaration in backticks: a Lean constant of the imported modules, linked to the API
  reference;
- `{api}` with a module in backticks: a module with an API page;
- a `lean` code block, elaborated when the manual is built, and a `leanOutput` block that must match its
  output;
- `{declSource N}` and `{declSig N}`: a declaration's defining command or signature, as in the source and
  highlighted with the editor's hovers (`Manual.Meta.Excerpt`);
- `{file}` (a path git tracks), `{env}` (an `IDEIL_*` variable of the registry in `docs/FEATURES.md`),
  `{cfun}` (a C or Objective-C function of the purity ledger, `docs/PURITY.md`) (`Manual.Meta.Roles`).

Plain backticks are for everything else: keys, values, syntax, commands typed in a shell. The markup for the
user's words is `{kbd}[Cmd-Shift-P]` (keys as the macOS menus show them), `{menu}[Help ▸ Documentation]`,
`{cmd}[Help: Documentation]`, and the blocks `:::callout`, `:::cards`, `:::hero`.

**Excerpts stay equal to the code.** The code comes from SubVerso's `highlighted` module facet, which
elaborates a module again and writes each command (range, kind, the names it defines, highlighted code) as
JSON. When the page is built, the element compares the command with the source file's text at the range Lean
records now, exactly; it fails ("run the docs build") when the JSON is older and when Lean records no range.
The docs build runs the facet for every quoted module before it builds the manual, and makes Lake elaborate the
quoting pages again whenever a JSON changed, since Lake tracks a page's source and imports but not the files
its elements read. A page that quotes a module with no JSON yet fails, leaving the module's name for the docs
build, which builds it and the manual once more. The same stamp-and-retouch rule covers what `{file}`, `{env}`
and `{cfun}` read (the registries, the list of tracked paths, the C sources).

**File roles share a module snapshot.** The first file role reads `git ls-files -z`. NUL separators
preserve spaces, tabs and newlines in file names. A hash set holds each name and its parent directories
for literal lookups. A nonpersistent Lean environment extension keeps the set local to the module.
This also works when the editor elaborates a single page. No generated list needs to survive a build
or be kept in sync with Git. A Git failure stops the check.

**The ratchet** (`scripts/docs-ratchet.py`) counts the plain backtick spans of the hand-written pages that
could have been a checked form, and fails when a chapter listed in `manual/ratchet.tsv` has more of a kind
than its committed count; counts only go down.

### The API reference

`scripts/api-coverage.sh` generates it and gates it. Its input is `lake exe ideil-doc-check --tsv` over the
production modules (every public declaration with its kind, line and whether it is documented; "public" as
`docs/STYLE.md` defines it), the layer table `scripts/layers.txt` (pages are grouped by layer), the module
docstrings (each module's `# Title` is its summary on the layer's index page), the Architecture chapters (a
chapter that names a module covers it, and the module's page links back), the allow-list
`manual/api-allow.txt`, the programs' `--help` texts, and `manual/proved.tsv` (the theorems about each module,
written by `scripts/proofs-check.sh --update`). Its output is `manual/Manual/Api.lean`, one index page per
layer, and one page per module: `{apiModule M}` (the module's file as a source location, then its module
docstring) followed by `{apiDecl N}` per public declaration in source order. Every page is generated and says
so; `--update` writes them, the plain run regenerates into a scratch folder and fails on any difference with
the committed pages.

`apiDecl` fails the build on a missing docstring (of a declaration, a structure's own field or a constructor):
the pages never set `verso.docstring.allowMissing`. A declaration of a module still on the allow-list is
written `{apiDecl … +pending}` and shown with a warning naming what is missing; deleting the allow-list line
and regenerating turns a gap into a failure.

**Source locations** are links `ideil:source/<path>:<line>:1`. In IDEiL's web tabs a click opens the file
read-only at that line, from the source the app ships (`Contents/Resources/src`, with its `MANIFEST`) or, run
from a checkout, from the checkout (`Ideil.Project.OwnSource`; which paths such a link may open is in
`site-server.md`). Outside IDEiL the stylesheet hides the link and shows the location as text, which the
source-URL script may turn into a repository link. How the shipped source and the build's manifests relate is
in `build-manifests.md`.

### Generated chapters

- The Key Reference and the Command Reference (`manual/Manual/Guide/KeyReference.lean`,
  `CommandReference.lean`) are written by `scripts/docs-reference.sh` from the key map and the menu tree
  (`keys-and-menus.md`); `--check` fails when they are not current.
- The Non-Lean Surface chapter (`manual/Manual/NonLean.lean`) is generated from `docs/PURITY.md` by
  `python3 -I scripts/purity-doc.py chapter`.
- The User Guide's screenshots are produced by the scripted GUI (`scripts/docs-shots.sh`, in hidden
  instances), never by hand.

### The build and its gates

`scripts/docs-build.sh`:

1. computes a fingerprint of its inputs (every `manual/**/*.lean`, the screenshots, the licence texts, the
   manual's lakefile, manifest and toolchain, the root's manifest, the art's sources, IDEiL's Lean sources,
   whose docstrings and code the pages show, and what the checked roles read); with
   `manual/_out/.fingerprint` equal and the site present it says "fresh" and stops;
2. builds the highlighted source of the quoted modules, re-touches the pages whose external inputs changed,
   and elaborates `manual/tests/RoleChecks.lean`, which must fail exactly where its broken uses expect;
3. builds the manual (`lake build` in `manual/`: any warning fails) and generates the site
   (`lake exe ideil-manual --output _out`); an unresolved `{ref}` or a generator error fails, with no
   fingerprint written;
4. checks the site: the landing page, each part, the logo, the dark theme, that no page
   loads a script or stylesheet from the network, that every screenshot a page shows is there, and that no
   Lean example shows a warning or an error;
5. runs `scripts/docs-coverage.sh`: every row of `docs/FEATURES.md` maps through `manual/coverage.tsv` to a
   section tag that exists, every `IDEIL_*` variable is named in the Environment Variables chapter, the
   generated references are current, every module of `Ideil/` and `IdeilGui/` is named by an Architecture
   chapter, and the ratchet holds.

It is shell, not Lean, because it must run before anything is built and its inputs are plain files.
`scripts/bundle-app.sh` runs it and copies the site; `--no-docs` skips both.

### Publishing the site

`scripts/docs-publish.sh` publishes the site to GitHub Pages at <https://eric-vergo.github.io/IDEiL-CAD/>, from
the branch `gh-pages`. It refuses a working tree with a modified or untracked file, and a HEAD that is not
`origin/main`, so the site always comes from a pushed commit; the commit on `gh-pages` ("Manual built from
<sha>") names it. It runs `scripts/docs-build.sh` with a gate place (the fingerprint covers every input and
the tracked paths, so a fresh site needs no second build; the site checks and the coverage gate always run),
then refuses a page or style sheet with an address from the server's root or out of the site (the
site is served below `/IDEiL-CAD/`), a `file:` address, or this machine's home or repository path. It copies the site into a temporary
worktree of `gh-pages`, adds `.nojekyll` (Jekyll would hide the folders whose names start with `-`, such as
`-verso-search/`), commits and pushes as a fast-forward. `--no-push` keeps the worktree to inspect. After the push it starts the
workflow `.github/workflows/pages.yml` on `main` and waits for it. That workflow is all that GitHub runs: it
checks out `gh-pages`, refuses a site without its first page or its build identity, and deploys it. The build,
the checks and the tests stay on the Mac. The workflow starts by hand only (`workflow_dispatch`), because the
environment `github-pages` takes deployments from `main` alone and a push to `gh-pages` would not run the file.

`scripts/site-browser-check.py` reads a built site in WebKit and in Chromium: every page at the width of a
phone (390 points) is no wider than the window, and the search box is on the page, takes the keys and gives
results. It needs the Python package `playwright` and its two browsers. Neither the build nor the gate needs
them, so the check is a step of a release ([MAC-APP.md](../MAC-APP.md)) and not a stage of the gate. Without
the package it stops with the exit status 2 and says that it did not run.

Long names break inside a word only as the last resort. The titles of the API pages have a place to break after
each dot (`Manual.Titles`, in the markup only: the title's text, the search index and the addresses stay
as they are), and `scripts/proved-pages.py` gives the names of its chapter the same after a dot, an underscore or a
slash. A wide table or code block scrolls in its own box.

The chapter Proved Properties follows the light or dark appearance of the system, and not the reader's choice
in the manual. Only a script can read that choice, and the pages of the chapter have no script.

The front page links the Lean Language Reference and lean-lang.org's page of books by their public
addresses, so the published site has no link out of itself. When IDEiL's server serves the manual (a
loopback address), a script of the manual (`bundledBookJs` in `manual/Main.lean`) points these links at the
bundled Reference (`../reference/`) and the listing of the bundled books (`../`).

### Serving in the app

**Help ▸ Documentation** (`helpDocs`; also the activity bar's Documentation item) asks the shell for the
manual's server (`AppJob.serveDocs`). `Ideil.Project.Docs.locate` finds the built site, in order:
`IDEIL_DOCS` (`off`, or the site directory); next to the running executable in a bundle; in an `IDEiL.app`
beside the executable (the terminal `ideil` the bundle script writes next to the app); in the source tree
(`manual/_out/html-multi`, for a binary run from `.lake/build/bin`); in an installed app
(`/Applications/IDEiL.app`, then `~/Applications/IDEiL.app`). A directory counts only when it holds an
`index.html`. The site is served by IDEiL's in-process server under the key `Serve.docsKey`, so it runs beside
a served blueprint, with the bundled books mounted under the same token (`library-and-books.md`). The answer
(`AppMsg.docsServed`) opens the manual's front page in a web tab, reused when one already shows it; the
terminal UI shows it in the standalone viewer, else the browser. IDEiL's own manual is served in any trust
mode. A stable port per root keeps the site's origin, so its light, dark or auto choice survives a restart
(`site-server.md`).

### Conventions for pages

One Verso file per chapter under `manual/Manual/<Part>/`, included by its part's file; every chapter and
section has a unique kebab-case `tag`, so other pages can `{ref}` it and `manual/coverage.tsv` can point at it.
Each file has the repository's licence and authors header, imports `VersoManual` and `Manual.Meta`, and keeps
lines within 100 code points (`docs/STYLE.md`). Pages describe the current behaviour in the user's words (menu
and palette titles as they are) and prefer a checked reference to plain backticks.

## Alternatives considered

- **Linking the real GUI objects and frameworks into the manual**: it would copy the most fragile part of the
  root lakefile (the SDK selection, `mac-bundle.md`) into a second package for no benefit.
- **Leaving the GUI modules out of the API reference**: the reference is to cover every module.
- **A separate docstring-extraction step writing JSON**: Verso's signature rendering, hovers and links need
  the declarations in the environment.
- **The manual as a target of IDEiL's own package**: every build of the app would resolve Verso.
- **A Lean fingerprint for the docs build** (as the blueprint's): the docs build must run before any IDEiL
  binary exists.
- **Publishing from CI** (a GitHub Actions workflow building the site): the tests and builds of this project
  run locally, and the manual's first build needs the local clones of the pinned packages.
- **Two forms of the books' links, one hidden by the style sheet** (as the source locations do): the hidden
  form would still be a link out of the published site. **A second build for the web**: twice the build, and
  two sites for one commit.
- **A forced rebuild before each publication**: the fingerprint already names every input, and the site checks
  run on a fresh site too, so a rebuild would add a long build and no check.
- **Hand-written API pages**: a new, renamed or removed module or declaration could be missing; generated pages
  with a diff gate cannot.

## What is tested and what is proved

Tested: `bash scripts/docs-build.sh` is the gate (the build, the site checks, the coverage);
`bash scripts/docs-build.sh --selftest` checks its own log and example-message checks and the ratchet on planted
inputs; `manual/tests/RoleChecks.lean` (each checked role fails as expected on a broken use);
`scripts/api-coverage.sh` (the reference matches the code); `scripts/docs-coverage.sh`; in the app,
`LeanTests/HelpMenuDocsServer.lean`, `LeanTests/DocsButton.lean`, `LeanTests/OwnSourceLinks.lean`,
`LeanTests/DocCheck.lean`, `tests/gui/open_docs_mouse.txt`, `tests/gui/docs_button_mouse.txt`,
`tests/gui/served_manual_books.txt`, `tests/gui/served_manual_figures.txt`.

Proved: `proofs/IdeilProofs/Project/OwnSource.lean` `relOk_join` and `resolve_within` (an `ideil:source` link
opens only a file inside IDEiL's own source tree), listed with the server's theorems in `site-server.md`.

## Known limits

- The first build of `manual/` fetches and builds Verso and its dependencies; later builds are offline.
- A checked reference catches a name that disappears, not a sentence that has become untrue; the prose is
  checked by review.
- Pages that only name things in plain backticks are counted by the ratchet but not checked.
- Outside IDEiL, source locations link to a repository only when `IDEIL_MANUAL_SOURCE_URL` names one.
