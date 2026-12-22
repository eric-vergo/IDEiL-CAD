# The site server and web tabs

IDEiL shows HTML sites in its own window: its manual and the books it bundles (Help ▸ Documentation),
a project's Verso blueprint site, and a site generated from a project's compiled code. They are
served by an in-process loopback server (`Ideil/Project/Serve.lean`, sockets in `c/ideil_net.c` and
`Ideil/Rt/Net.lean`) and shown in web tabs: native web views embedded in the editor window
(`c/ideil_gui_webview*.m`, `c/ideil_gui_webq.c`), kept as data by the reducer
(`Ideil/UI/RunWebTab.lean`, `Ideil/UI/RunWebJump.lean`) and reconciled with the native views after
each frame (`IdeilGui/WebSync.lean`). What a page may make IDEiL do is decided in Lean
(`Ideil/UI/WebPolicy.lean`). Whether a blueprint site is up to date with its sources is decided by a
fingerprint (`Ideil/Project/BlueprintCache.lean`, `Ideil/UI/BlueprintFresh.lean`,
`Ideil/UI/RunBlueprintFresh.lean`). The `docs/SECURITY.md` rows are S-2, S-3, S-5, S-6, S-15 and S-24.

## The problem

A page is untrusted content. A blueprint or a generated site shows text from the project and its
dependencies; an internet page reached by a link is anyone's. Such a page can run scripts, navigate,
open windows, and try to reach loopback ports. IDEiL needs:

1. a server that serves exactly the files of one site, only to IDEiL's own pages, on the loopback
   interface, and survives a page or another local process that floods it;
2. a policy on every served page that lets the sites' own scripts run and nothing a page adds later;
3. links that act in the editor (`lean:` and `ideil:`: open a declaration, a source position, the
   Scratchpad) only on the user's click, and only from pages that are built with such links;
4. links to other sites opened in the system browser, after a click, at a bounded rate;
5. sites that work with no network connection;
6. a blueprint that is not rebuilt when nothing it depends on changed, and is rebuilt, in the
   background, when something did.

## The design

### The server

`Serve.listen root port?` serves the files under `root` on `http://127.0.0.1:<port>/<token>/` until
`Server.stop`. There is no child process. Servers are keyed (`Serve.start root key`): `docsKey` for
the manual, and the realpath of a project's root for a blueprint, so a blueprint and the manual are
served side by side. Several sites can share one token as *mounts* (`/<token>/<name>/…`): Help ▸
Documentation serves the manual and the bundled books this way (`Ideil.Project.Docs.sites`), so links
between them stay in one origin, and every check below applies to each mounted site against its own
root. The port is `preferredPort root` (`41000 + hash % 8000`), else a free one: a stable port keeps a
site's origin stable across runs, so what the site stores in the web view (its light or dark choice,
its side bar) survives a restart.

**Who may ask.** A request is admitted only when its `Host` is `127.0.0.1:<port>` or
`localhost:<port>` (a page that reaches the port under another name, by DNS rebinding, is refused),
it carries no foreign `Origin` and no `Sec-Fetch-Site: cross-site`, and its path starts with the
server's token. Anything else is 403. The socket listens on `127.0.0.1` only.

**The path token.** 16 bytes from `IO.getRandomBytes`, as 32 hex digits, drawn per server
(`newToken`), so the URL of a site cannot be guessed from its port and the URL of one site does not
open another. The token is a path prefix, because every consumer already treats `Server.url` as the
site's base; it works unchanged in the system browser and the terminal's viewer, and keeps the
origin, so a site's storage survives. A server is started once per site and kept (`start` reuses
it), so a tab's URL stays valid as long as its server runs; no session file stores web tab URLs.

**What it serves.** The path below the token is percent-decoded (UTF-8), query and fragment dropped;
`.` segments are skipped and any `..` segment, a NUL or a backslash anywhere is refused (403). The
file's real path (links resolved) must lie inside the root's real path, else 403, and the file read is
the real path checked: a symbolic link in the site cannot reach a file or a directory outside it. A
directory serves its `index.html`, after a 301 to its `/`-terminated URL so the page's relative links
resolve. `GET` and `HEAD`.

**The answer of a file.** An answer is a head and a body (`Reply`, `Body`); the body of a file is a
span of it, sent from the file in pieces of 64 KiB (`sendFileSpan`), never its bytes in memory. The
size comes from the file's metadata (`FS.size`), and the head and the span are computed from the size
alone (`fileHead`): a `HEAD`, a 416 and a range read no other byte, the memory of an answer is one
piece, and a file of any size is served. The file is opened once for the answer (`openInside`,
`FS.answer`): without following a link at the end of its path, and with the path of the open file
itself (`fcntl(F_GETPATH)`, `Net.fdPath`) checked to be inside a served root; the size (`fstat`),
a page's head and the body all come from that descriptor. A link put into the path between the
check of `respond` and the open is refused (404), and no byte outside the site is read. Opening by
path for each read, the form rejected, reads whatever the path names at that moment. A page also
reads at most 16 MiB of its start (`pageHeadMax`) to hash the inline scripts of its head for its
policy, one page head at a time in the process (`pageHeadLock`, `FS.pageHead`), so the memory of page
heads is at most one head however many requests ask for pages; a cache of the policy per file was
the alternative, but it bounds nothing for many different pages; the largest head measured is
the manual's search page at 3.6 MB, and a page whose head does not end there gets a policy that names
no script (fail closed). The alternative rejected is to read the whole file (with the bounded
reader's 256 MiB cap) and cut the range from it: measured, a one-byte range on a 200 MiB file takes
the process from 4.7 MB to 214 MB, and a larger file is not served at all.

**Ranges** follow RFC 9110, section 14: one range (`a-b`, `a-`, `-n`) is 206 with `Content-Range`;
one the file cannot satisfy (its first byte at or past the end, a suffix of 0, any range of an empty
file) is 416 with `Content-Range: bytes */<size>`; a header that is not valid (`5-3`, text, three
numbers), several ranges and another unit are ignored, so the whole file (200), which the RFC permits.
Several ranges are not answered as `multipart/byteranges`: no page of the served sites asks for them,
and a single 200 is what the RFC allows. `HEAD` ignores `Range`, since the RFC defines ranges for
`GET` only.

**The stop.** `Server.stop` sets the flag and shuts down (`shutdown(SHUT_RDWR)`, `Net.shutdown`)
every open connection, under one lock (`Server.conns`) that also guards the entry of an accepted
connection (refused after the stop) and the exit of one (removed, then closed). A read or a write
blocked on a connection returns at once, so a stalled or slow client neither keeps the server alive
nor holds up the stop; a request whose head arrives after the stop gets no answer, and a body stops
before its next piece. The lock, rather than closing the descriptors from the stopping thread, means
the stop never acts on a descriptor number that a connection closed and the process reused. The
alternative rejected is a flag that only the accept loop reads every 200 ms: measured, a connection
held open before such a stop is still answered up to the 10 s head deadline, and one made right
after it is accepted and answered.

**How much at once.** One accept loop (a dedicated task polling the listening socket every 200 ms,
and reading the stop flag before each accept, so `stop` ends it) and one dedicated task per connection, at most `maxConns` (32): the next
connection gets 503 and is closed at once. A connection must deliver its request head, at most
64 KiB counting its blank line, within 10 s in all, however slowly it trickles in; one byte more is
431 whether its end arrived or not. The end of a head is found in its bytes, so a head that is not
UTF-8 is answered 400 at once. An error of the accept loop (a process out of descriptors) waits
100 ms and tries again; the loop ends only by `stop`, and a server whose loop ended anyway is replaced
by `start` and not returned by `get?`.

### The content policy

Every response carries, in `Serve.head` so that no answer leaves without them, the policy
`Serve.contentPolicy` and `X-Content-Type-Options: nosniff`:

```
default-src 'self'; script-src 'self' <hashes>; script-src-attr 'none';
style-src 'self' 'unsafe-inline'; object-src 'none'; base-uri 'self'; form-action 'none';
frame-src 'none'; frame-ancestors 'none'
```

`<hashes>` are the `'sha256-…'` sources of the inline script elements in the head of the HTML page
being answered (`Serve.inlineScriptHashes`, computed from the bytes the server sends;
`Ideil.Rt.sha256Bytes`); none for any other file. Each directive, and why:

1. **Hashes, not `'unsafe-inline'`, for inline scripts.** With `'unsafe-inline'` a `javascript:`
   address would run, since a script address is checked as an inline script element, not as an
   attribute. Hashing the page's own inline scripts keeps every one of them running and blocks every
   script address and every inline script added later. Nonces would need the pages rewritten as they
   are served; hashes leave the bytes as they are. Only the head's script elements are hashed, and
   only those a browser would run inline (no `src`; no type, a JavaScript type, `module` or
   `importmap`): the sites' own inline scripts are all in the head. A browser checks a hash against
   an inline script wherever it stands in the document, so a script in a page's body runs exactly
   when its text is that of one of the head's scripts; any other inline script does not. The head is
   written by the site's generator, which IDEiL trusts for the site it serves; a policy with no
   inline script at all would need every site's head scripts moved into files.
2. **`script-src-attr 'none'`.** No inline event-handler attribute runs.
3. **No WebAssembly, no `eval`, no workers from `blob:` addresses.** A blueprint site's dependency
   graph is laid out and drawn when the site is generated, so a page shows it without compiling
   anything; no served site needs `'wasm-unsafe-eval'` or `'unsafe-eval'`, and neither is allowed.
4. **`style-src 'self' 'unsafe-inline'`.** Every site sets styles inline (typeset formulas among
   them); a style loads nothing from elsewhere, since `default-src 'self'` covers images and fonts.
5. **`base-uri 'self'`**, not `'none'`: Verso pages set `<base href>` to the site's root, and
   `'none'` would break every relative link.
6. **No `data:` sources; `frame-src`, `frame-ancestors`, `object-src`, `form-action` all `'none'`.**
   No measured site uses them.
7. **One policy for every site.** The sites differ only in what they use of it.

The names IDEiL writes into a generated site's data hold no tag-like sequence
(`docs/SECURITY.md` S-24).

### Web tabs as native views

A web tab is data: `DocKind.web (w : WebTab)` on the tab, `State.webTabs` (every live tab, docked or
detached), `Screen.webs` (the cell rects of the pages shown this frame: the active web tab of each
visible group, none while an overlay or a non-normal mode is up). After each presented frame
`IdeilGui.webSync` compares with what it last told the backend and calls `webViewClose`,
`webViewDetach`, `webViewDock`, `webViewLoad`, `webViewShow` or `webViewHide`, and the holes where the
pixel overlays lie. So no close path (Cmd-W, `×`, Close Others, a group closing, a reopened tab) needs
its own case. Ids are never reused within a run; the pseudo path is `web:<id>`; sessions keep text
tabs only.

Each native view is a child view of the window's content view (the GUI's own view), above that
view's Metal layer, inside a host view (`IdeilWebHost`, `c/ideil_gui_webview3.m`). The host
swallows the key, scroll and mouse events the page leaves, so they do not travel up the responder chain into the editor; its
`performKeyEquivalent:` runs before the web view's: Cmd-C, V, X, A, Z, Shift-Z and F go to the page,
Cmd-Q, H, M and `,` to the menu bar, and every other Cmd, Ctrl or function key is queued as a `key`
event in IDEiL's own packing and decoded by the GUI loop as if typed in the editor. A detached tab
moves the same host and view into a window of its own. While any web tab lives the idle wait is 16 ms,
because the web view needs the main run loop to turn. Every page gets `<html data-lean-links>` at
document start (a user script), which the generated sites use to show their jump links.

Web tabs keep website data only with the default settings folder; with the folder moved or off they
use a store that keeps nothing (`docs/SECURITY.md` S-15).

### Web tabs fail closed

**The native side only reports.** The navigation delegate (`c/ideil_gui_webview5.m`) pushes events
on one queue (`c/ideil_gui_webq.c`): a `lean:` or `ideil:` navigation is cancelled and pushed as
`jump` when the web view reports it as a link activation marked user-initiated, else as `blocked`
(an unknown answer counts as "not the user's"); a main-frame navigation or a new window to another
http(s) origin is cancelled and pushed as `open`; other main-frame navigations as `nav`; then `commit`, `done`,
`hist`, `title`, `focus`, `fail`, `closed`, `dock`, `key`. Lean decides every one.

**The press record** (`Ideil.UI.WebGate`). The page's host view reports every left press that lands
in the page (`focus`), and Lean records its time on the shell's clock in the tab (`WebGate.press`). A
jump or an external open is acted on only when such a press was recorded in the last
`pressWindowMs` (2 s: a link acts on the release, so the window covers a slow click), and the press
is used up by the action it allows, so one press allows one action (`WebGate.admit`). Everything else
is refused and counted (`WebGate.refused`), silently, so a page cannot fill the message line either.
The web view's own judgement is the second check: both must pass. A tab that is gone has no record:
its jumps are refused. The detached window's `Lean` button is IDEiL's own control, pressed in AppKit,
and needs no press record (`WebGate.pageLink` tells it from a link).

**The limit.** External opens are also limited per tab: at most `openLimit` (3) allowed opens in any
`openWindowMs` (10 s). One over the limit uses the press up and says "This page opened too many links
in a short time; the last one was ignored". Jumps have no limit beyond one per press: they open files
of the project, and a user clicking several links in a row is normal.

**The queue.** The queue holds 64 lines; `nav`, `open` and `blocked` (what a page can cause in bulk)
are dropped when 48 lines wait. The other events, including `commit`, `done` and `title`, can use
the last 16 places. At 64 lines the queue drops any new event. Lean drains it every frame.

**The location shown** (`WebLocation.shown`). A tab opened on one of IDEiL's sites remembers that
site's base, token included (`WebTab.site`); the served blueprint's current base counts too. A page
whose address starts with one of those bases shows the rest of its address, its path and fragment
percent-decoded for display (`WebLocation.forDisplay`); any other page shows its whole address. A
part whose decoding fails, or would show a control character, a direction-changing character or an
invisible formatting character, is shown raw, and the escapes of `/`, `?`, `#` and `%` stay, so the
shown text names the same page. The match is on the whole base, so another server or a look-alike
path does not match. The toolbar, the tab name and the status messages show this form; Open in
Browser, reload and history use the real address.

### Where a page comes from, and what its links may do

`WebSource.of` classifies a page by its address: a bundled book served by the documentation server,
the manual and the documentation's listing, a project's blueprint or generated site, or `elsewhere`
(an internet page, a file, any other address). `WebSource.allows`:

| page | `lean:scratch/` | `lean:decl`, `lean:source`, `ideil:source` |
|---|---|---|
| a bundled book | yes | yes |
| the manual, the listing | no | yes |
| a blueprint site or a site generated from code | no | yes |
| anything else | no | no |

`lean:scratch/` puts code where the Scratchpad's Run runs it, so it acts only from the books, the
only pages built with such links, which IDEiL builds from pinned sources. A blueprint and a generated
site show text from the project and its dependencies, so they may jump but not fill the Scratchpad.
A page whose navigation to another page is under way counts as both pages until the load ends
(`WebTab.navTo`). What a filled Scratchpad does is in `workspace-trust.md`: nothing runs until the
user presses Run.

**What `lean:source/<path>:<line>:<col>` may open** (`BlueprintAnchors.resolveSource`). After
percent-decoding, `rel` must pass `sourceRelOk`: not empty, relative, no `~` at the start, no
backslash, no NUL, no `..` part, and a `.lean` file. It is looked for at `root/rel`, then
`root/<d>/rel` for each top-level folder `<d>` not starting with `.`, then
`root/.lake/packages/<pkg>/rel`. A candidate counts only if it exists and its real path lies inside
its base (`within`): the root for the first two forms, the package's own directory for the third. A
link inside the project to a folder elsewhere is not followed; a package that is itself a link opens
its own files and nothing else. `ideil:source` opens a file of IDEiL's own source tree read-only
(`OwnSource.resolve`).

### Links to other sites, and addresses a page asks for

A tab's *own origin* is the `scheme://host:port` of the last page IDEiL itself loaded in it. What a
page asks for (`WebScheme`):

- a link, form, script, refresh or redirect in the main frame to another http(s) origin, and every
  new window, is cancelled and handed to Lean as `open`. A new window on the page's own origin loads
  in the tab; another http, https or `mailto:` address goes to the system (the browser, the mail
  application) after a press, within the limit (`State.webAskOutside`); any other scheme is refused
  with a message;
- a redirect of IDEiL's own load of an internet page (no press in the page since) is followed in the
  tab, so `http://` to `https://` keeps working; a page of IDEiL's own servers never leaves its site
  this way;
- a page's own navigation (any other navigation of the main frame: the tab's own origin, `file:`,
  `data:`, `blob:`, `about:`, a scheme of a local application) is let start by the native delegate
  and reported as `nav`; Lean allows http, https and `about:` pages, and, from a local file the user
  opened, other local files (`WebScheme.navOk`), and for anything else loads the tab's page again. So
  a refused navigation is undone, not stopped: until Lean's next frame reads the report, the refused
  page can load and run its scripts. A `nav` report that comes while 48 or more events wait in the
  queue (`c/ideil_gui_webq.c`, the share a page's own navigations may fill) is dropped. The
  delegate also reports the commit of each load of the main frame (`commit`, its first content)
  and its end (`done`), which have the queue's last 16 places with the other events Lean needs, and
  Lean holds each to the same rule (`RunWebTab.refusedLoad`), so the tab shows its page again at
  the first of them it reads, and the refused address never becomes the tab's. Only a navigation
  whose report, commit and load's end all find the queue full stays, and so does one whose report
  and commit the full queue dropped while its load never ends (a page that keeps loading), until
  it ends or the tab loads another page. The refused page's title comes after its load's end, when
  the tab already loads its own page again, or even after that load ended: a `title` names the
  page it was read from (`title <url>\t<t>`), and it is taken only for the tab's own page and not
  while the tab loads (`WebTab.loading`). A load that fails after its commit goes to the same error page
  as one that fails before it. The terminal editor's viewer window (`ideil-gui --viewer`) has the
  same delegate and applies the same rule to its events (`RunWebTab.viewerStep`). Weighed and not
  taken: a delegate that cancels such a navigation itself, with the scheme
  rule in C (no time to load or run at all, at the price of a second copy of `navOk` outside Lean,
  and new Objective-C). A `mailto:` link arrives as the page's own navigation; the tab shows its
  page again and the address is asked for as a link to another site is;
- Open in Browser opens http, https and `mailto:` addresses only (`WebScheme.outsideOk`).

The system opener is `/usr/bin/open` with the address as its argument (`openUrl`,
`Ideil/UI/App/Files.lean`). The terminal
UI's viewer window (`ideil-gui --viewer -`, `Ideil/Project/Viewer.lean`) gets the address on its
standard input, sends each event with the page it shows and the page it is going to, and its `Lean`
button acts as a web tab's.

### Sites without the network

The site generator IDEiL pins (its forks of verso and verso-blueprint, `generator/lake-manifest.json`)
writes the scripts the pages need into the site's own `-verso-data/` folder (the Markdown renderer,
Popper, Tippy and KaTeX with their licences, and Verso's and the blueprint's own scripts) and the
dependency graph's drawings into its `blueprint-graph/` folder, so a blueprint page asks the network
for nothing; the
content policy's `default-src 'self'` and `script-src 'self'` would refuse a script from another
origin in any case. The GUI flow `tests/gui/web_noper.txt` checks that the graph draws and that
the flow's pages recorded no resource outside the local server; `tests/gui/web_graph_drawing.txt`
checks that the graph page's first drawing is in the page as served and on screen before any of the
page's scripts runs.

### Site freshness

**The fingerprint** (`BlueprintCache.compute`) covers everything that decides what `lake exe vbp
build` writes:

- *global inputs*: `lean-toolchain`, `lake-manifest.json` (every package revision, so the generator
  packages too), `.lake/package-overrides.json` when present, the root lakefile and the lakefile of
  each `path` package of the manifest, the generator flags IDEiL passes (`flags`: `--reproducible`
  when the project's VersoBlueprint has it), and a format tag (`formatTag`);
- *sources*: the generator file (found as `vbp` finds it: `<Package>Main.lean`, `Main.lean`,
  `BlueprintMain.lean` that mention `blueprintMain` or `PreviewManifest`, else a root `.lean` file
  with `def main` that does; else IDEiL's detected `BlueprintMain.lean` or `VbpMain.lean`), and every
  module of the transitive closure of its imports that resolves to a file inside the workspace (under
  the root, a `srcDir` of the root lakefile, a `path` package directory or one of its `srcDir`s).
  A `lakefile.toml`'s folders are read as Lake reads them (`srcDirs` on `Ideil.Lang.Toml.read?`: the
  package's `srcDir`, and each target's below it); when the reader refuses such a file, its folders are
  not known (`Fingerprint.dirsKnown`), and the verdict is stale, all of it, at every check: a module in
  an unknown folder may be an input that the fingerprint does not hold, so the site is rebuilt rather
  than called fresh. A `lakefile.lean`'s folders are the strings of its lines that start with `srcDir`.
  Modules of git packages are covered by their manifest revision instead of their files. Headers are
  read by a small scanner (`parseImports`);
- *the Project Stats page's inputs* (`statsInputs`: the README, the licence, every `comparator.json`, every file under `Comparator/` and
  every `.lean` file under the root, walked with links left out), when the generator does not turn
  the page off; they form one more chapter entry (`statsChapter`).

Each file contributes `(path, ByteArray.hash of its bytes)`, the 64-bit hash Lake's own traces use.
`total` is the hash of the format tag, the flags and every pair sorted by path; `global` the global
inputs alone; `chapters` one hash per workspace import of the document module (the `X` of the
generator's `%doc X`, else the generator's own imports) over that module's closure. A file whose size
and modification time (seconds and nanoseconds) are those of the last computation is not read; its
hash and imports are reused, so an unchanged project costs one `stat` per input and reads nothing.

Source hashes were chosen over Lake's traces or `.olean` hashes because Lake writes those only when
it builds: after an edit that has not been built yet they still describe the old file, and that is
the case the question is about.

**The record** is the fingerprint the site was built from, taken when the build starts (so edits
made during a build are seen as stale afterwards) and saved when it exits 0, plus the site stamp
(size and modification time of `-verso-data/blueprint-manifest.json`, else `index.html`). The verdict
(`check`, pure part `verdict`): no site, `missing`; same `total` and same stamp, `fresh`; the site
changed since the record (or there is none) and is newer than every input, `fresh (adopted)` and
recorded (a site built outside IDEiL); otherwise `stale` with the chapters whose hash differs, or
`all` when a global input, the generator or the document module changed, or there is no record.

Records are JSON, one file per project keyed on its real path, in `IDEIL_BLUEPRINT_CACHE=<dir>`
(`off`: memory only); unset, under `IDEIL_HOME`'s `blueprint-cache/` (`off`: memory only), else
beside `IDEIL_CONFIG`'s file, else the platform's cache folder (`~/Library/Caches/ideil-cad/blueprint/` on
macOS). Records live in memory as well, so a process with the cache off still knows its own builds.

**Behaviour.** Blueprint: Open serves and shows an up-to-date site at once and runs no `vbp` and no
`lake`; Blueprint: Build on a fresh project says "nothing to build" without starting a process. A
stale site is shown as it is, with a small banner injected into the page and the stale chapters in
the status item and its menu, while `vbp build` runs in the background. When it exits 0 the record
is saved and every blueprint tab whose page bytes changed reloads, keeping its address, anchor and
scroll position (`sessionStorage`, restored on the next `done`); which pages changed is measured by
hashing every `.html` before and after the build (`pageHashes`), not predicted from the chapter map.
A save of a `.lean` or Lake file while the site is served schedules a check `debounceMs` (2 s) later
(each save restarts the wait); a check due while a build runs is queued (one) and run when it ends,
so builds never overlap (`blueprintAutoRebuild`, default on). A failed rebuild keeps the last good
site with a `rebuild failed (exit N)` banner. **Blueprint: Rebuild (force)** builds without the
fingerprint and records fresh hashes.

**A generated site's record** (`Ideil.Project.CodeSite`, `site.json`, format `recordTag`; another
format counts as no record) holds the state of the build that the data was read from
(`AutoBlueprint.Built.states`: the compiled files and Lake's build records, never the `.hash` files), the
fingerprint of the sources of the project and of its packages by path and of the settings (`inputsOf`), each file the informal statements were read from with its size
and modification time (a Verso blueprint's manifest, HTML cache and front page, looked for whether
present or not, so a blueprint built later is seen; a leanblueprint folder's TeX), and the
generator's identity (`generatorId`: its program and libraries with their stamps). Stamps, not
content hashes, because the check runs after every Lake build while the site is shown and the
manifest and HTML cache can reach tens of megabytes. The project of a folder is decided in one place
(`AutoBlueprint.projectRoot`: the enclosing Lake workspace's root for a path package, else the
folder). The generated site's Project Stats headline bands compare each Comparator challenge as compiled,
so `CodeSite.generate` first builds each challenge module with the project's own Lake (only in a
trusted folder); when none builds, the generator is told why and each band says "Not compared" with
the reason; when some build, every challenge is compared and the generator reports an unbuilt one as not
compared on its own band (`docs/design/blueprint.md`, "Several challenges and a challenge that does not build").

**The release-written chapter.** The manual's `Proved-Properties/` is written by a release from
the verdict of its sealed build (`docs/design/proofs-package.md`, "The manual's proved pages and the
verdict"). Help: Documentation names that folder to the server (`Serve.Site.strict`, by its real
path): below it only `index.html`, `<folder>/index.html` and the chapter's one style sheet `chapter.css` are
served, each with `chapterPolicy` (`default-src 'none'; style-src 'self'; base-uri 'none'; form-action 'none';
frame-ancestors 'none'`), and every other file there is refused (403), whatever put it there. The
comparison is on real paths, so another letter case (the volume is case-insensitive) or a link that
reaches the folder gets the same answer. Help: Proved Properties opens the chapter's first page
directly on the manual's server, so a reader reaches it without passing through a page of the manual's
build. It is an ordinary page of the documentation: the web tab draws no mark and no words of its own
about it, in any build. The app's code is product source, outside the trusted base of the proofs check
and the release, so anything it drew about the chapter would be no evidence; what a release guarantees
about the chapter rests on the pages it wrote and the final verification it printed
(`docs/design/proofs-package.md`). Rejected: a check of the pages' content in the server (a page can be
made to look like anything; the release already compares every file of the folder); an app-drawn mark
on the release's pages, on its own origin, from pages whose digest the release stamped into the program
(the code that decides and draws the mark is outside the trusted base, so a hostile commit could draw
it on anything and still get a release that ends DONE).

## Alternatives considered

- **Carrying the token** in a query parameter (relative links and sub-resources do not carry it), a
  cookie (a second mechanism, shared with other loopback sites on the same host, and the first URL
  still needs the token) or a request header (the system browser and the viewer cannot add it).
  A token per process instead of per server (simpler, but a leaked URL of one site opens all).
- **403 or 404 for a missing token.** 403: the server is loopback-only and gives nothing away
  either way, and 403 is what a test or a person reading a trace expects for "not allowed".
- **`'unsafe-hashes'` with the hash of one inline handler** that Verso's theme puts on the backdrop
  behind its contents panel (a click on the backdrop would then close the panel). Not taken: every
  inline handler is blocked; the panel's own toggle closes it.
- **A per-site policy.** No measured site needs one.
- **The press record from a new native event or a mouse monitor.** Both need new Objective-C; the
  host view already reports every press.
- **A longer or shorter press window.** One second can be exceeded by a deliberate click with a
  pause; a shorter window only narrows the time in which a page's script could ride on a press,
  which using the press up already bounds.
- **Evicting queued `nav` lines when the queue is full** instead of a fixed share for them. A fixed
  share is simpler and enough, since Lean drains the queue every frame.
- **The embedded view as a borderless child window glued to the pane.** Not needed: a child view
  over the native view's Metal layer draws above it without flicker, and the host view solves the key routing.
- **The location with a site name before the path, or undecoded.** The path alone, decoded only
  when the decoded text is safe, names the page without the token.
- **Freshness from Lake's traces** (above), or splitting Verso's traversal from its emission
  (`--delay-html-multi`): the expensive parts of a no-op build are Lake's check, elaborating changed
  modules and loading the highlighted sources, which both halves still pay.
- **Predicting the pages to reload from the chapter map.** Coarse where it matters: a module imported
  by every chapter can change one page. The page hashes are exact.
- **A content hash in a generated site's record.** The stamps suffice and avoid reading tens of
  megabytes after every build.

## Measurements

Where a figure below names no machine or no date, it was not recorded.

**The content policy** (machine and date not recorded) was measured in IDEiL's own web view (a
hidden instance), first against a
scratch server that sent each candidate policy, then through IDEiL's server: a probe page that tries
an inline handler attribute, a `javascript:` link, an image and a script from another origin, plug-in
content, a frame, a base address elsewhere and a form post, recording what ran and the
`securitypolicyviolation` events; and the real sites (the Rokicki and Noperthedron blueprint sites, a
site generated from the Rokicki project's code, the manual and the Lean Language Reference), each
page loaded with a violation recorder in front of it and its function checked (the dependency graph
laid out, node views, hovers, formulas typeset, search results). Figures: Verso's pages carry 5 to 11
distinct inline script elements per page, so the header stays under a kilobyte; the graph is drawn
when the site is generated, and every site flow (`codesite`, `nodeview`, `stats`, `policy`,
`staticmath`, `replay`, `noper`, `figures`, `docs`, `bundle-codesite`, `bundle-books`) passes under
the policy without `'wasm-unsafe-eval'`; the inline handler on the contents backdrop is on 26, 17,
363 and 235 pages of the four Verso sites, and `<base href>` on 27, 18, 364 and 236; the Language Reference's
"Live" links are `javascript:` addresses (407 on 235 pages) and do nothing in IDEiL's web view (the
Open in Scratchpad link IDEiL adds beside each example works).

**Sites without the network** (November 2026; machine not recorded): a Playwright (Chromium) run
over the built sites served
from `127.0.0.1`, every request to anything else aborted and logged. Noperthedron (index, Dependency
Graph, The Noperthedron, Ready to Prove, Introduction, Cayley coordinates): 49 to 55 requests per page,
none non-local, the graph's 69 nodes drawn in 188 ms. Rokicki (index, Dependency Graph, The main
theorem, Ready to Prove, Rokicki's constant): 49 to 54 requests per page, none non-local, 58 nodes in
198 ms. A text scan of both sites found no remote script, stylesheet, image or frame source.

**Freshness** (Apple M2 Ultra, November 2026, APFS clones of the two projects; other work ran on the
machine at the same time, about ±30 %). Fingerprint: `ideil --blueprint-status` (files, stats, reads,
compute time); rebuild: wall time of `lake exe vbp build --verbose --reproducible`; pages: `.html`
files whose bytes changed.

| Case | Noperthedron: verdict | fp | rebuild | pages | Rokicki: verdict | fp | rebuild | pages |
|---|---|---|---|---|---|---|---|---|
| unchanged open | fresh, no vbp | 1 ms, 0 read | — | — | fresh, no vbp | 1 ms, 0 read | — | — |
| touch (same bytes) | fresh | 1 ms, 1 read | — | — | fresh | 2 ms | — | — |
| unrelated file (README) | fresh | 1 ms | — | — | fresh | 1 ms | — | — |
| one chapter's text | stale [Cayley] | 2 ms | 27.0 s | 3 | stale [PartialSums] | 2 ms | 41.5 s | 3 |
| one Lean proof body | stale [8 chapters] | 2 ms | 34.7 s | 2 | stale [4 chapters] | 1 ms | 45.9 s | 3 |
| one Lean statement | stale [8 chapters] | 1 ms | 21.0 s | 1 | stale [4 chapters] | 1 ms | 20.3 s | 2 |
| `lake-manifest.json` (whitespace) | stale (all) | 1 ms | 11.9 s | 0 | stale (all) | 1 ms | 15.1 s | 0 |
| no-op `vbp build` (reference) | — | — | 10.6 s | — | — | — | 14.7 s | — |

An unchanged Noperthedron costs 200 `stat` calls (failed module lookups included) and 1 ms; Rokicki
64 and 1 ms. Noperthedron's fingerprint covers 66 files in 12 chapters, Rokicki's 19 files in 7. The
proof-body edit was a comment line inside a `by` block, the statement edit added parentheses around
the statement; the times include Lake re-elaborating the edited module and everything importing it.

## What is tested and what is proved

Tested:

- the server: `LeanTests/ServeHardening.lean` (the checks over a model and against a real server:
  links out of the root, `Host`, `Origin`, the token, the connection cap, the head limits),
  `LeanTests/ServePolicy.lean` (the policy and the hashes), `tests/gui/served_policy_site.txt`,
  `LeanTests/WebTabs.lean`, `LeanTests/HelpMenuDocsServer.lean`;
- the gate and the sources: `LeanTests/WebGate.lean`, `LeanTests/WebLinkSource.lean`,
  `LeanTests/WebTabLinks.lean` (`lean:source` paths: module paths under the root, a top-level
  folder and a package; `..`; absolute paths and `~`; a link out; a package that is a link;
  non-`.lean` files, backslash, NUL, an encoded absolute path), `LeanTests/OwnSourceLinks.lean`,
  `LeanTests/WebJumpTrust.lean`, `LeanTests/WebCommands.lean`, `LeanTests/WebPageRegressions.lean`;
  `tests/gui/app-flows.sh` flows `gate`, `mailto`, `gesture`, `books`, `policy`
  (`tests/gui/web_gate.txt`, `tests/gui/web_mailto.txt`, `tests/gui/web_link_gesture.txt` with
  the page `tests/fixtures/web/gesture.html`, which navigates to three `lean:` addresses from its
  own script: each is blocked and no jump happens);
- sites offline: `tests/gui/app-flows.sh` flow `noper` (`tests/gui/web_noper.txt`);
- freshness: `LeanTests/BlueprintFreshness.lean`, `tests/gui/blueprint_fresh_mouse.txt`,
  `tests/gui/app-flows.sh` flow `fresh`; the generated site: `LeanTests/CodeSiteUi.lean`, `tests/gui/app-flows.sh`
  flow `codesite`.

Proved: `proofs/IdeilProofs/Project/Serve.lean`: `respond_reads_inside` (over every model of the file
system, a read happens only at a real path inside one of the roots the site serves, its own or a mounted
site's; a link swapped between the check and the read is not covered), `respond_unadmitted` (nothing is
read for a request with a foreign `Host` or `Origin`, or sent cross-site), `stripToken_empty`, `resolvePath_no_dotdot`, `resolvePath_segments`,
`resolvePath_nul`, `encodeSegment_wellEncoded`. `proofs/IdeilProofs/UI/WebPolicy.lean`:
`admit_allow_recent`, `admit_uses_press`, `bounded_empty`, `bounded_press`, `admit_opens_bounded`
(a new tab's record is within the limit, and a press and every `admit` keep it so: an invariant of each
step, from which the per-tab limit follows for a clock that never goes back; the induction over a sequence
of steps is not itself stated), `allows_scratch_book` (only a book may fill the Scratchpad),
`allows_elsewhere`, `of_book`, `decodePart_safe`. `proofs/IdeilProofs/Project/BlueprintAnchors.lean`:
`sourceRelOk_join`; `proofs/IdeilProofs/Project/OwnSource.lean`: `relOk_join`, `resolve_within`.
`proofs/IdeilProofs/UI/RunBlueprintFresh.lean`: `jsStr_reads_back`, `jsStr_no_break` (the string
literals of the freshness banner's script hold no line break and no `<`, and a model of ECMAScript's reading
of the escapes they use, `jsLit` in the proofs, reads each back as its text). Not proved: that every jump goes through `admit` (the run loop's).

## Known limits

- Rebinding a host name to the loopback address was not exercised end to end with a real domain and
  browser; the server's refusal of a foreign `Host` and `Origin` is tested.
- Two sites IDEiL serves can end on the same address across runs and then share what they store
  there (a site's theme and side bar state).
- A real click on a real link, end to end, is not exercised by the scripted runs, which run in a
  background window; they stand for the user's hand with a `press` event before a `web <id> click`
  step.
- A navigation by history (◀ ▶) across two origins in one tab is reported as `open` and needs a
  press in the page.
- With inline handlers blocked, the backdrop behind Verso's contents panel does not close the panel,
  and the Language Reference's "Live" links do nothing.
- Freshness: an edit inside a git package checkout under `.lake/packages` without a manifest change,
  environment variables or Lake options given on another command line, non-Lean assets a generator
  reads by path (images, `.bib` files), and a same-size edit whose modification time was restored
  (`cp -p`, `rsync -t`, `touch -r`) are not seen; a file restored with an old time after a site was
  adopted is not seen either. **Blueprint: Rebuild (force)** is the remedy. Touching a file without
  changing it is not a change.
- A detached page's window and the viewer are not in scripted shots (they are not the GL window).
