# The bundled books, the Library, documentation lookup and the Scratchpad

IDEiL carries Lean documentation that works without a network connection, and gives the user a way
to try a book's examples at once. Four parts:

- **Bundled books**: Lean books built offline by IDEiL's own Verso pipeline and served beside the
  manual by Help ▸ Documentation (`scripts/books-build.sh`, `Ideil/Project/BookLinks.lean`,
  `manual/BookLinks.lean`, `Ideil/Project/Docs.lean`). The bundle carries one: the Lean Language
  Reference for Lean 4.36.0.
- **The Library page** (Help ▸ Library): a catalogue of Lean books and games, each either bundled,
  downloadable on request, or a link (`mac/library/catalogue.txt`, `Ideil/UI/LibraryState.lean`,
  `Ideil/UI/Library.lean`, `Ideil/UI/RunLibrary.lean`, `Ideil/UI/PxLibrary.lean`,
  `Ideil/Project/Library.lean`).
- **Documentation lookup** (Go: Open Documentation): the hosted documentation page of the identifier
  at the cursor (`Ideil/UI/DocsUrl.lean`, `Ideil/UI/RunDocs.lean`).
- **The Scratchpad** (Lean: Scratchpad): a panel tab that elaborates `#eval` / `#check` commands in the
  active Lean file's context, and the target of a book's "Open in Scratchpad" links
  (`Ideil/UI/Scratch.lean`, `Ideil/UI/RunScratch.lean`, `Ideil/Project/ScratchFile.lean`).

How the documentation server and web tabs work (one origin, the path token, the content policy, which
pages may put code into the Scratchpad) is in `site-server.md`; how the manual itself is built is in
`manual.md`. The user-facing description is in the manual's chapters on the window and the Lean
features, and in the architecture chapter "Blueprints and Sites" (`manual/Manual/Architecture/Sites.lean`,
sections "The Bundled Books" and "The Library").

## The problem

1. Lean's reference documentation should be readable in the editor with no network, at the Lean
   version IDEiL runs, and its links between pages should stay inside the editor.
2. A reader of a book should be able to run an example in one step, without the page being able to run
   code by itself.
3. Books that IDEiL does not bundle should still be findable, and a user who wants a book's sources
   should get exactly the pinned revision, with no code of it run before the folder is trusted.
4. Builds and tests must not reach the network; downloads happen only on the user's action.
5. Looking up a library declaration's documentation should take one command.

## The design

### Building the books offline

`scripts/books-build.sh [--fetch] [--force] [--fingerprint] [--sizes] [book…]` knows two books:
`reference`, the Lean Language Reference (`leanprover/reference-manual`, tag `v4.36.0`), and `tpil`,
Theorem Proving in Lean 4 (pinned to a commit of its `master`, the first whose generator uses the
document API of Lean 4.36 and Verso's 4.36 line, which the forks follow; its chapters describe Lean 4.33 /
4.34, and its examples are built with an installed Lean 4.34.0 toolchain, a version the text
describes). The bundle carries the Reference only.
Everything lives under `IDEIL_BOOKS_DIR` (default `<repo>/.lake/books`, git-ignored):

- `src/<book>`: the pinned shallow source, fetched by `--fetch` only (the script's one network access);
- `build/<book>`: a copy of it, patched, with its own `.lake`: the verso and subverso requires point at
  the project's forks at the manual's pins (`manual/lake-manifest.json`), and the packages are APFS
  clones of `manual/.lake/packages`, so Lake finds every revision locally and fetches nothing;
- `site/<book>`: the generated multi-page site, with its `.fingerprint`.

A step that fails (a Lake build of the book or of its examples, the generator) ends that book's build
at once, with Lake's output in the log the script names; the site is then left as it was.

The patches are applied to the copy only; nothing changes upstream or in the forks:

- the analytics script each book's page head loads from the network is dropped;
- root-absolute `/static/…` paths become relative, because the books are served under a path prefix;
- remote cross-reference configurations are emptied, and the Reference's links into the separate
  tutorials site (not built) become plain links to the published tutorials, which open in the browser;
- the examples' extraction keeps `ELAN_HOME` and calls `elan run` without `--install`, so the build uses
  an installed toolchain and never downloads one.

After generating, `ideil-book-links` (`manual/BookLinks.lean`, an executable of the manual's package,
which already builds against IDEiL's library) adds the "Open in Scratchpad" links, and the site is
checked: its landing page, its links, no script or stylesheet from the network, no root-absolute asset
path. **Freshness**: the fingerprint is the pinned revision, the script, the forks' pins, the toolchain
and the link writer's sources (`Ideil/Project/BookLinks.lean`, `Ideil/Core/Url.lean`,
`Ideil/UI/Scratch.lean`, `manual/BookLinks.lean`); a site with the same fingerprint is not rebuilt. A new
setup keeps the `.lake` folders, so a rebuild after a pin moves is incremental.

`scripts/bundle-app.sh` copies the Reference into `Contents/Resources/books/reference`; `--no-books`
leaves it out, and the default fails, naming `--no-books`, when it cannot be built offline. The
Reference's files are hashed one by one in `BUILD-OUTPUTS.json` like every other file of the bundle
(`build-manifests.md`). Its licence text and the licences of the fonts its site carries are in
`vendor/licenses/` and named in `docs/THIRD-PARTY.md`.

### Open in Scratchpad links

The links are written at build time by IDEiL, in Lean (`BookLinks.addScratchLinks`), not by a fork
feature or a script in the page: the `lean:` scheme is IDEiL's and does not belong in the forks, which
are kept upstreamable, and a build-time rewrite ships no new JavaScript and is pure, tested Lean.

- Every Lean example gets, right after it, a small link `lean:scratch/<its code, percent-encoded>`
  labelled "Open in Scratchpad". An example is a Verso highlighted block (`<code class="hl lean block"
  …>`) or a run of them with only white space, outputs (`pre.lean-output`) and the edges of hidden setup
  divisions between them; its link carries all of its code, hidden lines included, after its last block
  and output. One link per example, not per block: a book that writes each command of an example as its
  own block would otherwise give links whose code lacks the definitions above it.
- The code of a block is its text with the tags dropped, what Verso nests inside a block that is not code
  left out (`hiddenClasses`: hover boxes with an example's messages, tactic states), and character
  references decoded. Empty code, or code longer than `Scratch.linkMaxBytes` (65,536 bytes), gets no
  link.
- The scan works on the page's UTF-8 bytes; every delimiter it looks for is ASCII, so a match never
  splits a character. Rewriting a page twice changes nothing the second time.
- The links are hidden outside IDEiL: the page's style shows them only under `<html data-lean-links>`,
  which IDEiL's web view sets on every page, so the same site reads normally in a browser.

In a web tab a press on the link puts the code into the Scratchpad's input, newlines kept, and gives the
Scratchpad the focus; nothing runs until the user presses Enter. Only a bundled book may fill the
Scratchpad (`WebSource.allows`, proved in `proofs/IdeilProofs/UI/WebPolicy.lean`, see `site-server.md`),
and one press allows one action. With two editor groups and the web tab focused, the other group's Lean
file becomes active, so Enter runs the code in that file's context; without a Lean file the code is put
in and the message says a Lean file is needed.

### Serving the books with the manual

Help ▸ Documentation serves the manual and the books from one server under one token, as mounts
(`Ideil.Project.Docs.sites`, `Serve.Site.mounts`): `/<token>/` is a listing page (`Docs.indexPage`: the
manual first, then the books under "Lean books (community)" with their authors, licence as their files
state it, licence text and source), `/<token>/manual/` the manual, `/<token>/<id>/` each book. One origin
keeps every link between the listing, the manual and the books inside the tab, while links to other sites
open the browser as on every IDEiL site. Every check of the server applies to each mounted root; an unknown
first segment is 404. Without a book the manual is served alone at `/<token>/`, so a stand-in manual
is served on its own.

`Docs.booksDir` finds the books: `IDEIL_BOOKS` (`off`, or a directory of `<id>/index.html` sites); with
`IDEIL_DOCS` set, none (a stand-in manual comes alone); else beside the manual found
(`Docs.booksBeside`: `Contents/Resources/books` for the bundle, `.lake/books/site` for the source tree).

### The Library

**Help ▸ Library** opens a read-only tab of its own kind, `DocKind.library`, drawn in cells with a pixel
page over it, like the Welcome tab: both front ends get it, each pixel button stands for its cells (one
mouse rule), and the buffer-line idiom gives the keys (Up/Down and PgUp/PgDn select an item, Left/Right
move between its buttons, Enter presses, Esc closes).

**The catalogue** is data, `mac/library/catalogue.txt`: one `[id]` header per item, then
`key = value` lines (`Ideil.Core.KeyValue`), `#` comments, the format of IDEiL's other settings files.
A change of an item is a change of a row, not of code. `Catalogue.parse` is strict: it reports unknown
keys, and it turns a `get` row without a stated licence or without an `https://` (or, for a test,
`file:///`) source into a link. The catalogue is found in the bundle (`Contents/Resources/library/`), in an
`IDEiL.app` beside the executable, or in the source tree (`Library.locateCatalogue`); the test build's
`IDEIL_LIBRARY_CATALOGUE` names another (`Ideil.Rt.TestHooks.Hook.libraryCatalogue`; the product reads
no test hook).

**Kinds** (`LibraryKind`):

- `included`: bundled with IDEiL. **Open** shows its page in the documentation's tab (`State.helpDocsAt`);
  a build without it says so and offers no Open.
- `get`: IDEiL may download it into the Library's folder: **Get**, then **Open Folder**, **Update** and
  **Remove**; **Cancel** while a download runs.
- `link`: opened in the browser only; the row shows its title, its authors and the link (**Open in
  Browser**).

`Library.actions` computes an item's buttons; no item but a `get` one ever offers Get, whatever its other
fields say (proved: `actions_get_only`).

**The folder** (`Library.dir`): `IDEIL_LIBRARY=<dir>|off` (`off`: downloads off, the page still lists the
catalogue and opens links), else the rule of IDEiL's caches (`CacheDir.dirFor`: `IDEIL_HOME/library`,
beside `IDEIL_CONFIG`, else `~/Library/Caches/ideil-cad/library`). Each downloaded item is a folder named by
its id; its record, inside the folder's `.git`, says what was fetched. The test harnesses set
`IDEIL_LIBRARY=off` unless a test names its own folder, and the test executables set `disabled`.

**Get** shows a dialog first (`Library.getDialog`): the licence as the item's files state it, the source
and revision, the size, and where it goes; the selection starts on Cancel, so Enter alone accepts
nothing, and **Cancel** sends nothing. **Accept and Get** (`Command.libraryAccept`) starts the download
(`AppJob.libraryFetch`, `Library.fetch`):

1. `git init -q --template=` in a partial folder beside the item's (no template, so no hook);
2. one `git fetch --depth 1 --progress --no-tags --no-recurse-submodules --end-of-options <source> <ref>`;
3. `git checkout -q --detach FETCH_HEAD`, and a check of the commit when the catalogue pins one;
4. a rename of the partial folder into place.

One path serves a tag, a branch, a commit or the default branch, and nothing appears until the whole
fetch succeeded. Every call has the guarded arguments of IDEiL's own git calls (`Git.guardedArgs`, see
`git-marks.md`), and the fetch more: only the source's protocol allowed (`https`, or `file` for a test),
no hooks (`core.hooksPath=/dev/null`), no submodules, and symbolic links checked out as plain files
(`core.symlinks=false`), so a fetched repository holds no link that a later size walk or removal could
follow. The processes start at utility class, git's progress lines (`--progress`, ending in `\r`) are
parsed (`Progress.parse`) and shown on the item's row, and Cancel ends the process and its descendants.
One download runs at a time. In the trust model the fetch is `Effect.tool`: a program IDEiL chooses, on
the user's action, in IDEiL's own folder, given none of a workspace's code. After a Get the new folder's
own trust is asked for (`AppJob.checkTrust`, then the trust prompt for exactly its subjects): the
downloaded code runs only after the user's answer, like any other folder's (`workspace-trust.md`).

**Update** fetches the catalogue's `update-tag` (`v{lean}`: the tag for IDEiL's Lean version) into a fresh
partial folder by the same path; the old copy, with any changes the user made, goes to the Trash, then the
rename. **Remove** moves the folder to the Trash (`Tree.moveToTrashWith`). Both ask first in a dialog that
names the open tabs of the book with unsaved changes (`State.dirtyUnder`), and both drop the folder's trust
record (`Trust.revoke`): Remove because the folder is gone, Update because the new revision is other code,
so the prompt asks again. Where there is no Trash (`IDEIL_TRASH=off`) the folder is deleted without
following a symbolic link out of it.

**Open Folder** makes the download the workspace (`State.setWorkspace`); **Website** opens the item's page
in the browser.

### Documentation lookup

**Go: Open Documentation** (`Command.openDocs`; the Go menu, the text context menu over an identifier,
the palette; in GUIs other than the macOS app also `Ctrl-Shift-D`) shows the hosted
documentation page of the identifier at the cursor:

1. the command puts a `NavKind.docs` request into `State.navReq?`;
2. the bridge answers with the first definition location and the full name from the hover's signature
   (`DocsUrl.fullNameOfSignature`: the first non-blank line, attributes, modifiers and declaration
   keywords skipped, `«…»` kept); an anonymous declaration falls back to the word at the cursor;
3. `State.docsAnswer` maps the definition's file to its module (`DocsUrl.moduleOfPath`: a Lake
   dependency `<root>/.lake/packages/<pkg>/<Module>/<Path>.lean`, or the toolchain's
   `<sysroot>/src/lean/{Init,Std,Lean}/…` and `…/src/lean/lake/Lake/…`; `moduleOfName?` when the
   source was not found but the engine named the module) and builds
   `<docsBase><Module/Path>.html#<Full.Name>`.

`DocsUrl.docsBase` is the community-hosted Mathlib documentation site; `DocsUrl.hostedRoots` (the one
place the table lives) lists the roots it hosts: `Mathlib`, `Batteries`, `Aesop`, `Plausible`,
`ProofWidgets`, `Qq`, `LeanSearchClient`, `Init`, `Std`, `Lean`, `Lake`. A project-local definition, or
one in a library not listed, gives `No hosted docs for <name> (project-local)`. The GUI opens the page in
a web tab (the documentation tab is reused), the terminal in the browser. The command answers with a
message instead of a request for an external engine, a read-only tab, or no identifier at the cursor.
`State.docsBase` (`IDEIL_DOCS_BASE`, tests) replaces the site, so the scripted check needs no network.

### The Scratchpad

The Scratchpad is a panel tab (`PanelTab.scratch`): under a `[Run] [Clear] [History]` button row, output
rows oldest first (`›` before a command, `✓` before its results, `✗` before an error, following lines of a
message indented; `(no output)`; `evaluating…` while pending), and the input line `λ> …` last. **Lean:
Scratchpad** shows it and gives it the focus; chosen again while it has the keys, it hides the panel.

- **Evaluation.** Enter or `[Run]` sends the input as a `NavKind.scratch` request; the engine elaborates
  the text after the active file's last command (`Engine.evalScratch`) and the messages come back as
  diagnostics. The engine answers its own refusals as an error diagnostic at 0:0 (`Engine.scratchError`),
  so every answer renders the same way: the file still elaborating (`scratchNotReadyMsg`; the engine first
  waits up to one goal timeout for the current version), a run that did not finish within two goal
  timeouts (`scratchTimeoutMsg`), an exception.
- **Runaway code.** With the supervised engine (the default) the evaluation runs in the worker process; a
  timed-out evaluation replaces the worker at once (`scratchTimeoutRestartedMsg`), and the worker's memory
  is sampled every 500 ms during an evaluation and the worker replaced once it grew by more than
  `IDEIL_SCRATCH_RSS_MB` (default 8192; `off`) over its size at the start (`scratchRssRestartedMsg`). The
  embedded engine runs in the app's own process, where IDEiL has no way to stop running code, so a command that
  runs code (`#eval`, `#eval!`, `run_cmd`, `run_elab`, `run_meta`, `run_tac`, `by_elab`, `#guard`, `#cad`, `native_decide`, `bv_decide`, `bv_check`, `decide +native`, `decide (config := …)`, `#widget`, `show_panel_widgets`, `widget_module`, `include_str`: `scratchRunsCode`) is refused
  up front there (`embeddedEvalRefusedMsg`); `#check`, `#print` and `#reduce` work. See `engine-worker.md`.
- **Matching answers.** The answer is matched by the Scratchpad's pending id
  (`ScratchState.pending?`), not by the shared navigation slot, so a hover or outline request made while
  an evaluation runs cannot lose its result. Enter while a run is pending supersedes it (a `✗ superseded`
  row; the old answer is then dropped by its id), so the panel can never wedge.
- **Keys.** While the tab has the focus its keys edit the input (`scratchKey`), with the terminal panel's
  pass-through set plus every Ctrl chord the input does not use, so Ctrl-R (restart the engine, the remedy
  for a runaway), Ctrl-S and the function keys keep working. Up/Down browse the history, Ctrl-L or
  `[Clear]` clears the rows, Esc gives the keys back to the editor, PgUp/PgDn and the wheel scroll. A
  click on an output row runs its command again.
- **Several lines.** Typed and pasted text stays one line. A `lean:scratch/` link puts a whole example in
  with its newlines; the input and command rows draw a newline as `⏎` (one character for one, so the cursor
  stays right), and Enter sends the text as it is (the engine elaborates a multi-command text).
- **History.** `[History]` opens a quick pick of past commands, newest first; a row
  (`Command.scratchFill t`, hidden) fills the input. The file is `~/.config/ideil-cad/scratch`
  (`IDEIL_SCRATCH_HISTORY=<path>|off`): one command per line, oldest first, duplicates dropped (the newer
  wins), the last 200 kept (`histMax`); a newline inside a command is written as U+2028 LINE SEPARATOR and
  read back as a newline, so the one-line-per-command format holds. It is read once, when the tab first
  opens (`AppJob.loadScratchHistory`), since most sessions never open it, and written synchronously after
  every run (`AppJob.saveScratchHistory`), so a quit right after a run loses nothing. The history is
  global, not per project.
- The engine must hold the active file: with no engine or a tab without one the run is refused with a
  message.

## Alternatives considered

- **A fork feature or a page script for Open in Scratchpad**: the scheme is IDEiL's and the forks are kept
  upstreamable; a page script would ship new JavaScript with the books.
- **A link per code block**: blocks often lack the definitions above them.
- **A second server or origin for the books**: links between the manual, the listing and a book would count
  as another site and open the browser, and the toolbar and the Library would each need a second address.
  **A static combined layout written at bundle time**: one more generated HTML file in the bundle, and it
  could not serve the source tree's manual with the books in a development run.
- **The manual at the documentation root with the books under a prefix**: Help ▸ Documentation would have
  no page listing both.
- **The Library as a generated HTML page in a web tab** (GUI only, and through the link gate) or **a side bar
  view** (a new view in the side bar, with the details still needing a page): a tab of its own kind serves
  both front ends with one mouse rule.
- **The catalogue as a Lean table** (a catalogue change would be a code change) or **JSON** (a second
  reader for one file; IDEiL's settings are `key = value`).
- **`git clone --depth 1 --branch`**: cannot take a commit, and writes straight into the target. **An HTTPS
  archive download**: a second downloader to harden, and no update of a working copy.
- **Update by `git fetch` and `git checkout` in the existing folder**: it would run git in a folder the user
  may have changed, and a checkout over local changes can fail half way; the fresh-folder path is
  recoverable (the old copy is in the Trash) and never half-updated.
- **The Scratchpad history in the session file**: the history is global, the session is per project.

## Measurements

**Book links** (machine not recorded, November 2026; counted by the link writer when the sites were
built): Theorem Proving in Lean 4, 565 links for its 565 examples (one link per block would have given
1,837); the Lean Language Reference, 1,684 links.

**Sizes** (machine not recorded, November 2026): the built Reference site is about 163 MB (the
catalogue's figure; about 40 MB of it the fonts, shipped in every format the book's build writes, since a
trimmed copy would be a modified third-party site); the product bundle with the manual and the Reference
was 702,909,431 bytes (sum of all files' bytes).

## What is tested and what is proved

Tested:

- the link writer: `LeanTests/Books.lean`;
- the books in the documentation and the Library: `LeanTests/DocsBooks.lean`,
  `LeanTests/HelpMenuDocsServer.lean`,
  `tests/gui/books_scratchpad.txt`, `tests/gui/books_scratchpad_refused.txt`, `tests/gui/bundle_books.txt`,
  `tests/gui/served_manual_books.txt`;
- the Library (catalogue, page, Get, Update, Remove against a local `file://` repository only):
  `LeanTests/Library.lean`, `LeanTests/LibraryPointer.lean`, `tests/gui/library_local.txt`,
  `tests/gui/docs_library.txt`;
- documentation lookup: `LeanTests/MathlibDocs.lean`, `tests/gui/open_docs_mouse.txt`;
- the Scratchpad: `LeanTests/ScratchpadPanel.lean`, `LeanTests/OutlineHelpScratch.lean`,
  `tests/gui/scratchpad_mouse.txt`.

Proved: `proofs/IdeilProofs/UI/Library.lean` `actions_get_only` (an item that is not a `get` item never
offers Get); `proofs/IdeilProofs/UI/WebPolicy.lean` `allows_scratch_book` (only a bundled book's page may
fill the Scratchpad). That every fetch goes through `Library.fetch` with the guarded arguments runs in `IO`
and is not proved.

## Known limits

- The books are as their pinned revisions wrote them; one bundled book's text may describe a Lean version
  other than IDEiL's.
- The Reference's links into the tutorials open the published tutorials in the browser, so they need the
  network.
- A Get downloads the item's sources only, not its Lake dependencies or its toolchain (the catalogue's
  `needs` says what is missing); building it is the user's next step, after trusting the folder.
- Update's tag (`v{lean}`) must exist in the item's repository; without it the fetch fails and nothing
  changes. The user's changes in an updated copy are in the Trash, not merged.
- Documentation lookup covers only the roots the hosted site serves, and needs the network.
- A runaway evaluation with the embedded engine is refused rather than stopped; with the supervised engine
  it costs a worker restart.
