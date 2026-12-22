/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta
import Ideil.UI.RunWebJump
import Ideil.Project.Scaffold
import Ideil.Project.Build
import Ideil.Project.BlueprintCache
import Ideil.Project.BlueprintAnchors
import Ideil.Project.BlueprintManifest
import Ideil.Project.Serve
import Ideil.Project.SiteMarks
import Ideil.Project.Docs
import Ideil.Project.OwnSource
import Ideil.Project.Viewer
import Ideil.Project.BookLinks
import Ideil.Project.AutoBlueprint
import Ideil.Project.CodeSite
import Ideil.UI.RunAutoBlueprint
import Ideil.Project.Library
import Ideil.UI.RunLibrary
import Ideil.UI.PxLibrary

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open IdeilManual

#doc (Manual) "Blueprints and Sites" =>
%%%
tag := "arch-sites"
htmlSplit := .never
%%%

A *blueprint* is a Verso document, built with the verso-blueprint generator, that presents a
formalization as mathematics. It has chapters of definitions and theorems. Each one is linked to its
Lean declarations, and marked by the progress of its proof. IDEiL does these things with the
blueprint of a project:

* It builds the blueprint.
* It decides, without a build, if the site that it has is still current.
* It serves the site from inside the editor, and shows it next to the code.
* It links a declaration to its node on the site, and the Lean link of a node to the declaration.

IDEiL serves its own manual in the same way. This chapter is about the services behind these
functions. The {ref "blueprint"}[blueprint chapter] of the User Guide gives the view of the user.

```
  sources ─▶ fingerprint ─▶ fresh? ── yes ─▶ serve the site
                              │
                              no
                              ▼
                  build: resident session,
                  or one-shot `vbp build`
                              │
                              ▼
     record the fingerprint ─▶ serve ─▶ reload changed pages
```

# Building a Blueprint
%%%
tag := "arch-sites-build"
%%%

A blueprint build is `lake exe vbp build --verbose` in the workspace root. It runs like any other
`lake` command ({ref "arch-project-build"}[Builds]). IDEiL recognizes the progress lines of its
output and dims them. On a large project, a full build takes tens of seconds. Most of this time goes
to the elaboration again of chapters that did not change.

Some generators offer `vbp build --resident`. The fork of verso-blueprint that IDEiL uses does.
{name}`Ideil.Project.BlueprintCache.residentAvailable` looks for the option in the checkout of the
generator.

IDEiL runs such a generator as a *resident session*. This is one long-lived `vbp build --resident`
for each workspace. It builds one time when it starts. Then it builds one time for each request line
written to its standard input: `build`, or `build --full` for a forced rebuild.

When only chapters changed, the session elaborates only those chapters in its own process. This
takes seconds, not a full Lake rebuild. All other changes go through Lake. The output of the session
is byte-identical to the output of a one-shot build.

For the rest of the editor, a resident build looks exactly like a one-shot build.
{name}`Ideil.Project.startBlueprint` returns a {name}`Ideil.Project.Run` that collects the lines of
that one request. The run ends at the `vbp resident: done exit=… mode=… ms=…` line of the session.
Thus freshness, page reloads and Cancel are the same code for both kinds of build.

The life of a session follows these rules:

* The next request starts a session again after it ends. A session ends when it is cancelled, when
  it crashes, or when it restarts itself after a lakefile change.
* A request for another workspace ends the previous session.
* An idle session ends after twenty minutes ({env}`IDEIL_BLUEPRINT_RESIDENT_IDLE`), because it holds
  the environments of its chapters in memory.
* When IDEiL quits, it closes the input of the session, which ends it.
* While the source of a chapter is the active document, IDEiL asks the session to *prepare* it
  ({name}`Ideil.Project.prepareResident`). Thus the first edit of the chapter is also fast.

A generator without `--resident`, such as an unmodified upstream verso-blueprint, gets one-shot
builds.

# Freshness
%%%
tag := "arch-sites-fresh"
%%%

When IDEiL opens a project whose blueprint is up to date, it must run no `vbp` and no `lake`.
{api}`Ideil.Project.BlueprintCache` makes that decision from a *fingerprint*
({name}`Ideil.Project.BlueprintCache.compute`). The fingerprint covers all that decides what a build
writes:

: Global inputs

  * {file}`lean-toolchain`
  * {file}`lake-manifest.json`, thus each package revision, including the revision of the generator
  * `.lake/package-overrides.json`
  * the root lakefile and the lakefile of each path package
  * the generator flags that IDEiL gives
  * a format tag.

: Sources

  The generator file, found as `vbp` finds it. Also each module in the transitive closure of its
  imports that resolves to a file *in the workspace*. Such a file is under the root, in a source
  directory of the root lakefile, or in a path package. The modules of git packages (Mathlib, Verso
  and other packages) are covered by their revision in the manifest, not by their files.

Each file adds its path and a content hash. The fingerprint has these hashes:

* a total
* a hash of the global inputs alone
* a hash of the generator and the document module
* one hash for each *chapter*, over the closure of that chapter. The chapters are the workspace
  modules that the document imports.

The calculation is cheap in the usual case. IDEiL does not read a file again if its size and
modification time are those of the last calculation. Thus a project in which nothing changed costs
one `stat` for each input.

After a successful build, IDEiL saves the fingerprint taken at the start of the build as the
*record*. The record also has a stamp of the site: the size and modification time of the manifest of
the site. The pure {name}`Ideil.Project.BlueprintCache.verdict` then compares the current
fingerprint and stamp with the record ({name}`Ideil.UI.BlueprintVerdict`):

```lean (name := sitesVerdictEx)
open Ideil.Project.BlueprintCache in
#eval
  let fp : Fingerprint :=
    { total := "t2", global := "g", top := "d",
      files := #[], newest := (100, 0),
      chapters := #[("Intro", "a"), ("Main", "b2")] }
  let r : Record :=
    { total := "t1", global := "g", top := "d",
      site := (9, 50, 0),
      chapters := #[("Intro", "a"), ("Main", "b1")] }
  let built := some (9, 50, 0)
  [verdict fp none (some r),
   verdict fp built (some r),
   verdict { fp with total := "t1" } built (some r),
   verdict fp (some (9, 200, 0)) none].map verdictText
```

```leanOutput sitesVerdictEx (whitespace := Lean.Elab.Tactic.GuardMsgs.WhitespaceMode.lax)
["missing", "stale [Main] (1 chapter changed)", "fresh",
 "fresh (adopted)"]
```

The verdicts are these:

* No site is `missing`.
* The same total and the same stamp is `fresh`.
* A site that changed after the record (or that has no record) and is newer than each input was
  built outside IDEiL. It is `fresh (adopted)`.
* All other sites are `stale`. The verdict gives the chapters whose hash is different, and a few
  words that tell why. If a global input, the generator or the document module changed, it gives all
  chapters.

The records are JSON files in a cache directory, one for each project, keyed on the real path of the
project ({env}`IDEIL_BLUEPRINT_CACHE`). The value `off` keeps them in memory only, and the test
executables use it. {env}`IDEIL_BLUEPRINT_TRACE` adds one line for each check, build start and
commit. The line has the verdict, the time and the number of files read, and the tests and the
real-project checks assert on it. `ideil --blueprint-status <folder>` prints the same verdict from
the command line.

After a rebuild, the editor reloads only the open pages whose content changed
({name}`Ideil.Project.BlueprintCache.pageHashes`,
{name}`Ideil.Project.BlueprintCache.changedPages`). Neither function reads a linked page outside the
site.

# Serving Sites
%%%
tag := "arch-project-serve"
%%%

{api}`Ideil.Project.Serve` is a small static web server in the process of IDEiL. It has no child
process and no dependency, and it listens on loopback only. {name}`Ideil.Project.Serve.listen`
serves the files under a directory on `http://127.0.0.1:<port>/<token>/` until it is stopped
({name}`Ideil.Project.Serve.Server.url`). The server follows these rules.

*Who can ask.* Loopback alone does not keep other web pages out. A page in any browser on the
machine can make its own name resolve to `127.0.0.1` (DNS rebinding). Then it can read the port as
its own site. Thus the server answers a request only when all these conditions are true:

* Its `Host` is `127.0.0.1:<port>` or `localhost:<port>`.
* It carries no foreign `Origin` and no `Sec-Fetch-Site: cross-site`.
* Its path starts with the *token* of the server. The token is 32 random hex digits, new for each
  server ({name}`Ideil.Project.Serve.newToken`). Thus nobody can guess the URL of a site from its
  port.

The answer to all other requests is 403 ({name}`Ideil.Project.Serve.admitted`,
{name}`Ideil.Project.Serve.stripToken`). The token does not change the origin of a page. Thus the
local storage of a page still survives a restart (see the stable port below). The pages of Verso
resolve their links against their `<base href>`, and work without change below the prefix.

*What it serves.* The server answers `GET` and `HEAD`. It decodes the path below the token from
percent encoding as UTF-8. It drops the query and the fragment, and skips `.` segments. It refuses
any `..` segment, NUL or backslash with 403.

Then the *real* path of the file, with each symbolic link resolved, must be in the real path of the
directory served ({name}`Ideil.Project.Serve.locate`, {name}`Ideil.Project.Serve.inside`). If not,
the answer is 403.

Thus a link in a site cannot reach a file or a directory outside it. The file read is the real path
that was checked. A directory serves its `index.html`, after a 301 redirect to its URL that ends in
`/`. Thus the relative links of the page resolve. For each other missing item, the answer is 404.

*The file system is a parameter.* {name}`Ideil.Project.Serve.respond` reads through a record
({name}`Ideil.Project.Serve.FS`: `realPath`, `stat`, `size`, `readRange`), generic in the monad.
The app gives the disk ({name}`Ideil.Project.Serve.FS.disk`). The tests give a model in a state
monad that logs each read. Thus "nothing outside the root is read" is a checked property and a
theorem.

*An answer is a head and a body* ({name}`Ideil.Project.Serve.Reply`). The body of a file is a span
of that file ({name}`Ideil.Project.Serve.Body`), not its bytes. The server gets the size of the file
from its metadata and calculates the head and the span from the size alone
({name}`Ideil.Project.Serve.fileHead`). Then it sends the span from the file in pieces of 64 KiB
({name}`Ideil.Project.Serve.sendFileSpan`). Thus an answer keeps one piece of the file in memory.
A `HEAD`, a 416 and a range read no other byte of the file, and no file is too large to serve.
For a page, the server also reads the start of the page, at most
{name}`Ideil.Project.Serve.pageHeadMax` (16 MiB), to find the inline scripts of its head for the
content policy. The process reads one page head at a time
({name}`Ideil.Project.Serve.pageHeadLock`). Thus page heads use the memory of one head at one time
(16 MiB, and the copy that its hashing makes), for any number of requests. If the head of a page
does not end in the part that the server reads, the policy permits no inline script of the page.

*One open file for each answer* ({name}`Ideil.Project.Serve.openInside`,
{name}`Ideil.Project.Serve.FS.answer`). The server opens the file of an answer one time. It does
not follow a link at the end of the path. Then it gets the path of the open file from the system
({name}`Ideil.Rt.Net.fdPath`) and makes sure that this path is in a served root. The size, the head
of a page and the body come from this one open file. Thus a link that a different program puts into
the path after the check of {name}`Ideil.Project.Serve.respond` cannot make the server read a file
outside the site. The answer is then 404.

*How much at one time.* The server has these limits:

* One accept loop. This is a dedicated task that polls the listening socket every 200 ms. The loop
  examines the stop flag before each accept. The loop closes the listening socket in 200 ms after
  a stop.
* One dedicated task for each connection, at most {name}`Ideil.Project.Serve.maxConns` (32) at a
  time. The next connection gets the answer 503, and is closed immediately.
* The loop continues after an error of one accept. `start` and `get?` replace a server whose loop
  ended.
* A connection has {name}`Ideil.Project.Serve.deadlineMs` (ten seconds) in total to send its request
  head, at any speed. Then it gets an answer, and is closed.
* The server finds the end of the head in its bytes ({name}`Ideil.Project.Serve.answerHead`). A head
  that is not UTF-8 gets the answer 400.
* A head longer than {name}`Ideil.Project.Serve.maxHeadBytes` (64 KiB, with its blank line) gets the
  answer 431, also when its end has not arrived.

*The stop.* {name}`Ideil.Project.Serve.Server.stop` sets the stop flag and shuts down each open
connection at once ({name}`Ideil.Rt.Net.shutdown`). A read or a write that waits on a connection
then returns, and the task of the connection closes it. One lock makes three steps exclusive: the
stop, the entry of a new connection and the exit of a connection. Thus no connection enters after
the stop, and the stop never shuts down a descriptor that a different file uses again. After the
stop, these rules apply:

* The server accepts no connection.
* A connection whose request head arrives after the stop gets no answer.
* A body that the server sends stops before its next piece.
* The server keeps no socket and no task ({name}`Ideil.Project.Serve.Server.stopped`). A slow or
  stopped client cannot keep the server alive or make the stop wait.

Stop Trusting, a replaced site and the quit stop a server in this way.

*Ranges.* The server obeys RFC 9110 ({name}`Ideil.Project.Serve.parseRange`,
{name}`Ideil.Project.Serve.rangeOf`):

* One range (`bytes=a-b`, `a-`, `-n`) gives 206 with `Content-Range`.
* One range that the file cannot satisfy gives 416 with `Content-Range: bytes */<size>`. Examples
  are a first byte at or after the end, a suffix of length 0 and a range of an empty file.
* The server ignores a header that is not valid (`5-3`, text, three numbers), more than one range
  and a unit other than `bytes`. The answer is then the full file (200), as the RFC permits.
* A `HEAD` ignores `Range` (the RFC defines ranges for `GET` only). It gets the head of the full
  file and no body.

Content types come from the file extension.

*The release-written chapter.* Help: Documentation names the folder of the manual's Proved
Properties chapter ({name}`Ideil.Project.Docs.provedDir`) as a release-written folder
({name}`Ideil.Project.Serve.Site.strict`). A release writes each page of that folder from the
verdict of its sealed build. Below this folder, the server serves only `index.html`,
`<folder>/index.html` and the style sheet {name}`Ideil.Project.Serve.chapterSheet`, each with the
policy {name}`Ideil.Project.Serve.chapterPolicy`, which permits no script, no inline style and no
other load than that style sheet. It refuses each other file there with 403
({name}`Ideil.Project.Serve.chapterAnswer`). The server compares real paths, so a request in a
different letter case or through a link gets the same answer. Help: Proved Properties opens the
first page of the chapter directly ({name}`Ideil.UI.RunHelp.provedPage`), on the server of the
manual, as an ordinary page of the documentation. The app makes no claim of its own about these
pages and draws no mark for them. Its code is product source, and the trusted base of the proofs
check does not include it. What a release guarantees about the chapter is in the pages that the
release wrote and in the final verification that the release printed. A reader can do the same
check from the source of the release: the first page of the chapter names the source tree and gives
the commands.

*What a page can do.* Each response carries a content security policy
({name}`Ideil.Project.Serve.contentPolicy`, set in {name}`Ideil.Project.Serve.head`). It is defense
in depth for the manual, the books, blueprint sites and generated sites. The policy permits these
items:

* all content from the site itself
* scripts from the files of the site
* for an HTML page, the inline script elements of its head, by their hashes
  ({name}`Ideil.Project.Serve.inlineScriptHashes`, {name}`Ideil.Project.Serve.policyFor`).

{name}`Ideil.Project.Serve.inlineScriptHashes` finds the end of the head with
{name Ideil.Project.Serve.headEndIn}`Serve.headEndIn` and
{name Ideil.Project.Serve.endsTagName}`Serve.endsTagName`. An inline script in another place runs
only when its text is exactly that of one script in the head. A browser checks the hash of a script
at any position of the script.

The policy refuses these items:

* code compiled from WebAssembly, or evaluated from a string
* scripts in attributes
* plugins
* frames in or around the page
* form submissions
* a base address other than the site.

Each response also carries `X-Content-Type-Options: nosniff`. Thus a file never runs as a type other
than the type that its extension names. The served pages work under these rules. In IDEiL, two
functions of the pages do not work:

* A click on the backdrop behind the contents panel of Verso, in a narrow window, does not close the
  panel. The toggle of the panel closes it.
* The "Live" links of the Language Reference do nothing. Its Open in Scratchpad links stay.

{file}`docs/design/site-server.md` gives the measured choices.

The request parsing and the path resolution are pure. Thus unit tests find their edge cases:

```lean (name := sitesServeEx)
open Ideil.Project.Serve in
#eval do
  for t in ["/Intro/", "/a%20b.html?x=1#top",
      "/../etc/passwd", "/x/%2E%2E/y", "relative"] do
    let r := (reprStr (resolvePath t)).replace
      "Ideil.Project.Serve.Resolved." ""
    IO.println s!"{t}  ↦  {r}"
  IO.println (reprStr (parseRange "bytes=-100" 1000))
  IO.println (reprStr (parseRange "bytes=2000-" 1000))
```

```leanOutput sitesServeEx
/Intro/  ↦  dir ["Intro"] false
/a%20b.html?x=1#top  ↦  file ["a b.html"]
/../etc/passwd  ↦  forbidden
/x/%2E%2E/y  ↦  forbidden
relative  ↦  bad
some (some (900, 999))
some none
```

IDEiL can serve more than one site at a time, one for each *key*:

* {name}`Ideil.Project.Serve.start` returns the running server of a key when it already serves the
  requested directory. If not, it replaces only the server of that key.
* {name}`Ideil.Project.Serve.stop` and `stopAll` end one server or all servers.
* The key of the manual is {name}`Ideil.Project.Serve.docsKey`. The key of a blueprint is the real
  path of its project. Thus a blueprint and the manual are served side by side, and so are the
  blueprints of two projects.

If possible, IDEiL serves each directory on the same port in each run
({name}`Ideil.Project.Serve.preferredPort`). The port is derived from the path, below the range of
ephemeral ports of the system. Thus the origin of a page stays the same, and its local storage
survives a restart of IDEiL. An example is the light or dark choice of a blueprint, or its sidebar.

{api}`Ideil.Project.Docs` finds the manual to serve ({name}`Ideil.Project.Docs.locate`). It looks in
this order ({name}`Ideil.Project.Docs.candidates`):

1. {env}`IDEIL_DOCS` (`off`, or a site directory)
2. the copy in the app bundle
3. the copy in an `IDEiL-CAD.app` ({name}`Ideil.AppIdentity.bundle`) next to the executable (the
   terminal `ideil` that the bundle script writes next to the app)
4. the build output of the source tree, `manual/_out/html-multi`
5. an installed app in `/Applications` or `~/Applications`.

A directory counts only when it holds an `index.html`. When IDEiL finds nothing, the reason
({name}`Ideil.Project.Docs.Missing`) becomes the message that the user sees.

# Between the Code and the Site
%%%
tag := "arch-sites-links"
%%%

*Reveal in Blueprint* goes from a declaration to its node.
{name}`Ideil.Project.BlueprintAnchors.findNode` scans the pages of the site for the first element
whose `data-lean-decls` attribute names the declaration. The fork of verso-blueprint that IDEiL uses
writes this attribute on each node with Lean references. The function returns the page and the `id`
of the element.

The pages of a site built by an upstream verso-blueprint carry no such attribute. For such a site,
the function uses the manifest of the site ({name}`Ideil.Project.BlueprintManifest.findNode`). The
entries of the manifest know their declarations, page and anchor. IDEiL reads the manifest
tolerantly, for both of the schema versions in use.

IDEiL reads the manifest pruned ({name Ideil.Project.JsonCap.parsePruned}`JsonCap.parsePruned`,
{name Ideil.Project.BlueprintManifest.readKeys}`BlueprintManifest.readKeys`). It builds only the
members that the lookups use, and steps over the others. It keeps the node declarations of the graph
on a page for each site
({name Ideil.Project.BlueprintAnchors.graphNodeDeclsOf}`BlueprintAnchors.graphNodeDeclsOf`,
`graphDeclsCache`, from
{name Ideil.Project.BlueprintManifest.graphNodeDeclsIn}`BlueprintManifest.graphNodeDeclsIn`).

```lean (name := sitesAnchorEx)
open Ideil.Project.BlueprintAnchors in
#eval
  let html := "<div class=\"node\" id=\"thm-main\" " ++
    "data-lean-decls=\"Foo.main «my lemma»\">…</div>"
  (idInPage html "Foo.main", idInPage html "my lemma",
   idInPage html "Foo.other")
```

```leanOutput sitesAnchorEx
(some "thm-main", none, none)
```

The attribute lists `«my lemma»` with its guillemets, as Lean writes the name. Thus only that
spelling finds it.

The other direction belongs to the web view. A click on the Lean link of a node (or its *Lean*
button) asks the editor to open the declaration. IDEiL resolves the module path of the declaration
to a file under the root, in a package next to it, or in `.lake/packages`
({name}`Ideil.Project.BlueprintAnchors.resolveSource`). IDEiL finds the "Ready to Prove" page of the
fork for the shortcut of the editor to it ({name}`Ideil.Project.BlueprintAnchors.readyPage`).

The dependency graph of the fork opens the *view* of a node when the user clicks the node. The view
shows the informal statement of the node next to its Lean declarations. When the node has no prose,
the view shows only the Lean side.

The page names the open view in its URL fragment, `#node=<label>`, through a same-document
navigation that the web tab follows. Thus the *Lean* button of the toolbar can use it. On a graph
page, {name}`Ideil.Project.BlueprintAnchors.pageDecls` adds each graph node from the manifest of the
site under the id `node=<label>` ({name}`Ideil.Project.BlueprintManifest.graphNodeDecls`). These
nodes count only while the fragment names one. Thus a graph page without an open view still
documents no declaration.

The manual has links of the same kind into the source of IDEiL. Each module and declaration of its
API reference carries `ideil:source/<path>:<line>:<col>`. The editor opens such a link read-only
({name}`Ideil.Project.OwnSource.locate`). It uses the source that the app includes
(`Contents/Resources/src`), or the checkout in which a binary was built.

The rules are the rules of a blueprint link, with another root and three more file types
({name}`Ideil.Project.OwnSource.relOk`, {name}`Ideil.Project.OwnSource.resolve`):

* a relative path without `..`
* a `.lean`, `.c`, `.m` or `.h` file
* in the source tree, after links are resolved ({ref "own-source"}[Reading IDEiL's Own Source]).

# What the Fork Computes at Build Time
%%%
tag := "arch-sites-stats"
%%%

The fork of verso-blueprint that IDEiL uses calculates two things while it builds the site. These
are the Project Stats page ({ref "blueprint-stats"}[the view of the user]) and the Axioms row of the
node view. IDEiL has no code for them, and only serves the pages. What the fork calculates, and
when, decides what the page can show with confidence, and what it costs a build:

: With the render model

  The fork captures its render model after the generator imported the full blueprint (the
  `blueprint_render_model%` default argument of `blueprintMain`). Next to the nodes, the graph and
  the summary, the model carries the project statistics, `Informal.Stats.ProjectStats`. They are
  saved as the `stats` overview of the traversal, in the form that the
  `doc/schemas/project-stats.schema.json` of the fork describes.

  From the environment come these data:

  * the modules of the project (those whose source is under the root of the project and outside
    `.lake`)
  * their declarations by kind
  * for the declarations of each node, the axioms that `collectAxioms` of Lean finds.

  The axioms are classified: a `sorry`, an extra axiom, an axiom that trusts compiled code, or the
  standard three. They are memoized for each declaration name and environment
  (`Informal.Data.declarationAxioms`). The axioms are cheap, because Lean answers an imported
  declaration from the table of axioms of its module. On the test projects, the walk over the
  declarations of all nodes takes much less than a millisecond.

  From the graph come the nodes by status, in total and for each chapter, and the trust ledger.

: When the generator runs

  The files at the root are read again (`refreshStats`). Thus an edit that no Lean module depends on
  reaches the page without a rebuild of the generator. These files are:

  * the heading and the first paragraph of the README
  * the license file, and its SPDX guess
  * {file}`lean-toolchain`
  * the locked revisions of {file}`lake-manifest.json`
  * each `.lean` file under the root, scanned for its blank, comment and code lines.

  A file is *imported* when its module is in the environment of the generator. It is *compiled* when
  a library directory of the project holds its `.olean`. If not, it is in no build.

: The headline

  `vbp build` builds the challenge libraries before the site. Each challenge is a folder
  `Comparator/<Name>/` in the one layout that the fork accepts. The chapter "Comparator challenges"
  of the manual of the fork describes the layout. The fork checks the layout before it builds
  anything.

  For each challenge, the fork then reads the compiled challenge with `readModuleDataParts`, and
  does not import it. The challenge declares the same names as the solution that the blueprint
  imports. The fork compares each theorem, and the definitions that its type uses, with the solution
  in the environment. It uses the rule of `lake comparator` for the same statement.

  Each challenge has its own band on Project Stats (`ProjectStats.challenges`, schema 11). It also
  has its own page under `Comparator/<Name>/`, and a row on the `Comparator` index page. All of them
  come from the same statistics. A compiled challenge counts as current when each theorem has a name
  range in the challenge that still spells its name in the source. Lake decides the rebuilds.

The statistics hold no version-control data, and only paths relative to the root. Thus an unchanged
project gives byte-identical pages on each `vbp build --reproducible`. This is the flag that
{name}`Ideil.Project.BlueprintCache.generatorFlags` adds when the generator has it.

These times were measured under load on the test projects. They apply to each build that calculates
the model again, which includes the chapter rebuilds of the resident session:

* The statistics take 13 to 14 ms of the capture on Rokicki's constant, and 45 to 51 ms on the
  Noperthedron.
* The Rokicki headline takes 36 to 48 ms more.

This has two consequences for IDEiL. First, the freshness fingerprint
({ref "arch-sites-fresh"}[Freshness]) covers the imports of the generator, not the files that the
generator reads by itself. The README, the license, the `comparator.json` files, the challenge
modules and Lean files that nothing imports can change while the site stays `fresh`. The page shows
the change only after the next build. Second, a site from an upstream verso-blueprint has neither
the page nor the Axioms row, and nothing in IDEiL depends on them.

The status colors of the graph, its legend, the summary and the stats page are one set of tokens.
Each token has a light and a dark value (`--bp-color-status-*`, `Informal.StatusColors`). Thus a
project stylesheet that overrides one token changes it everywhere.

# Blueprints from Code
%%%
tag := "arch-sites-autobp"
%%%

A project without a blueprint still has the data from which a blueprint is drawn: its declarations,
their dependencies, and their proof status. {api}`Ideil.Project.AutoBlueprint` reads these data from
the build of the project. It elaborates nothing, and writes nothing into the project.
{file}`docs/design/blueprint.md`, "The auto-blueprint extractor", gives the choices and the schema
of the data.

*Where it runs.* To read the declarations, IDEiL must import the modules of the project. This runs
the `initialize` code of the project. Thus the read occurs only for a folder that the user trusts
({ref "arch-project-trust"}[Workspace Trust]). {name}`Ideil.Project.AutoBlueprint.run` checks
{name}`Ideil.Project.Trust.forWorkspace` itself. Before that, the chokepoint of the shell refuses
{name Ideil.UI.AppJob.autoBlueprint}`AppJob.autoBlueprint`. The read never occurs in the process of
the editor.

For a project on the toolchain of IDEiL, the read runs in an `ideil-engine --serve` worker. IDEiL
starts this worker for that request only, through the executable of the supervised engine and the
same spawn. The request {name Ideil.Engine.Protocol.Req.autoBlueprint}`Req.autoBlueprint` is the one
worker request that is not an `Engine` field. The handler that `EngineMain` gives to
{name}`Ideil.Engine.Worker.serve` answers it. IDEiL shuts the worker down after the answer. Thus the
imported environment (2–3 GB with Mathlib) never stays in the worker of a document.

The worker is the one that a supervised engine starts
({name}`Ideil.Engine.SharedRuntime.workerCommand`). It runs on the shared runtime of the toolchain,
after its runtime libraries passed the check. Thus the import gets the plugins of Lake, and the
precompiled initializers of the packages run natively, as in the server of Lean.

The plugins, and the exact compiled file of each module
({name}`Ideil.Project.AutoBlueprintCore.Request.arts`), come from the answer that Lake gives about
the modules before the read ({name}`Ideil.Project.BuildState.judge`, "What is up to date" below).

When the check of the runtime libraries fails, the worker is the built-in engine. When the shared
runtime does not load, the worker is also the built-in engine.

For another toolchain, IDEiL uses the extractor's own source, compiled into IDEiL as text
({name}`Ideil.Project.AutoBlueprint.coreSource`). This source runs under the `lean --run` of that
toolchain, at utility class.

*What it reads.* {api}`Ideil.Project.AutoBlueprintCore` imports only `Lean`, so the same file is the
script. For each constant of the project's own modules, it decides if the constant is a
declaration. A declaration is not an internal detail, has its own source range, and is not a
companion that Lean generates for an inductive type. For each declaration, it records these data:

* its kind, ranges, signature and docstring
* its status
* its axioms, classified as the verso-blueprint fork classifies them
* the declarations that its type and value use. It walks through auxiliary lemmas and matchers to
  the next declaration.

{name}`Ideil.Project.AutoBlueprint.plan` chooses the modules by these rules:

* It takes the modules of the root package and of its path packages.
* A module that imports Verso is a document.
* Of two modules that declare one name, it skips the later one.
* But a Comparator challenge of the project is the module that it leaves out of such a clash. This
  is also true when the solution module of the challenge is present.

{name}`Ideil.Project.ComparatorLayout.challenges` finds the challenges as real folders
`Comparator/<Name>/`, with a folder of the name of a challenge that holds a `Challenge.lean`. It
never reads `comparator.json`. The plan also lists the source modules without build output. The
`.ilean` files ({ref "arch-project-ilean"}[Built Modules]) add the uses of each declaration. The
`sorry`s of the challenges are there by design. Thus the front page lists each of them as skipped,
and counts its solution.

*What is up to date.* A compiled file does not tell that its source or an import changed later. Thus
each run asks Lake about the modules, and starts no build
({name}`Ideil.Project.BuildState.judge`, {api}`Ideil.Project.BuildState`).
A package by path is source of the user, the same as the project. The answer of Lake decides these
points:

* No declaration of a module that is not up to date has the status `proved`. The message line gives
  the module and the command that builds it. A module that imports one that Lake does not name is
  not up to date.
* No declaration that rests on one with a `sorry` in the data has the status `proved`.
* The import reads the compiled files that Lake names.
* A compiled module that the project does not hold any more is not in the data.

*The cache.* The cache has one JSON file for each module, under the directory of
{api}`Ideil.Project.AutoBlueprintCache` ({env}`IDEIL_AUTOBP`). The status and the axioms of a
theorem depend on the proofs in the modules that its module imports. Thus the key of a module
({name}`Ideil.Project.AutoBlueprint.Built.keys`, {api}`Ideil.Project.ImportKeys`) covers these
items:

* the state (inode, size, time) of the `.olean`, `.olean.server`, `.olean.private`, `.ilean` and
  `.trace` files of the module, and the file that Lake names for it
* the same files of each module that it imports, directly or through others, in the project and in
  its packages
* the toolchain and its compiled modules.

A run reads only the modules whose key changed. When an import is not found, the module has no key,
and each run reads it again. The `.hash` files of Lake are not in the key, because Lake can put a
different compiled file next to an old one.

`Blueprint: Extract from Code` ({api}`Ideil.UI.RunAutoBlueprint`) runs the extraction from the
editor, and puts the counts on the message line. The generated site reads the cache.

# The Generated Site
%%%
tag := "arch-sites-generated"
%%%

A project without a Verso blueprint gets a site drawn from the data of the auto-blueprint. The
generator is in the verso-blueprint fork (the choice is in {file}`docs/design/blueprint.md`), as
`vbp code-site`. This generator reads a schema of its own (`verso-blueprint-code-1`, the
`doc/schemas/code-site.schema.json` of the fork). It turns the data into the same Blueprint state
and render model that a written blueprint gives its generator. Thus the site has the chapters, node
cards, dependency graph, node views, summary and Project Stats page of the fork. Nothing is drawn
two times.

{api}`Ideil.Project.CodeSite` joins the two. IDEiL decides one time the project to which a folder
belongs ({name}`Ideil.Project.AutoBlueprint.projectRoot`). A path package of a Lake workspace
belongs to the workspace. `run`, `check`, `generate` and the lookups of an existing site all use
this decision.

`generate` holds an exclusive file lock (`generation.lock`) in the cache folder of the project
({name}`Ideil.Project.CodeSite.withGenerationLock`). Thus two generations of one project never run
at the same time. The system gives the lock back when its holder ends, in any way. The holder is
named in `generation.owner` ({name}`Ideil.Project.CodeSite.Owner` with the process id, the start
time and the program, and `selfOwner`, `ownerOf?`,
{name Ideil.Project.CodeSite.Owner.alive}`Owner.alive`). Thus a generation that must wait can tell
for whom it waits.

The `onBusy` of `withGenerationLock` answers a busy lock as
{name Ideil.Project.CodeSite.Result.busy?}`Result.busy?`. In the editor, the answer is
{name Ideil.UI.AppMsg.codeSiteBusy}`AppMsg.codeSiteBusy`. The view waits
({name Ideil.UI.CodeSiteView.waiting?}`CodeSiteView.waiting?`, `retryAt`, and `genForce` kept for a
forced build). Build: Cancel ends the wait.

The generated pages show names with a word joiner after each `<`
({name Ideil.Project.CodeSite.shownName}`CodeSite.shownName`). Thus the name of a declaration can
never read as a tag. Ids and `lean:` targets keep the real name.

A generation does these steps in order:

1. It runs the layout check of the generator on the Comparator files of the project
   ({name}`Ideil.Project.CodeSite.layoutProblems?`: `vbp comparator-check`, which only reads the
   files). A project that does not follow the layout stops there, with a message line.
2. It builds each Comparator challenge ({name}`Ideil.Project.CodeSite.buildChallenges`: `lake build`
   of each challenge module, in trusted folders only).
3. It runs the extraction (trust first).
4. It writes the data in the format of the fork next to the cache of the auto-blueprint
   (`code-site.json`).
5. It runs the generator under the root of the project at utility class, into
   `<cache>/<project>/site/`.
6. It records data in `site.json` (format `ideil-code-site-4`).

{name}`Ideil.UI.ComparatorText.layoutMessage` makes the message line of step 1. The line gives the
first rule broken and the count. For the single-challenge layout rule L1, it names
{cmd}[Blueprint: Migrate Comparator Layout…]. This command runs the `comparator-migrate` of the fork
as a dry run, and lists its moves in a dialog with Cancel selected. It makes the moves only after
Move Files ({name}`Ideil.Project.CodeSite.migrate`, the reducer
{api}`Ideil.UI.RunComparatorMigrate`). The lines of the generator go to the Build panel.

The words come from the pure module {api}`Ideil.UI.ComparatorText`, which also words a refused
`vbp build` of a written blueprint. {api}`Ideil.Project.ComparatorLayout` tells which modules are
challenges from names and kinds only. These are the real folders `Comparator/<Name>/`, with a folder
of the name of a challenge that holds `Challenge.lean`. It reads the content of no file.

In step 5, the generator compares the challenges by these rules
({name}`Ideil.Project.CodeSite.comparisonOf`, {name}`Ideil.Project.CodeSite.Comparison`,
{name}`Ideil.Project.CodeSite.generatorArgs`):

* When a solution rests on a module of another package that is not up to date, IDEiL tells the
  generator why with `--challenge-not-built` ({name}`Ideil.Project.CodeSite.comparisonFor`).
* When no challenge built, IDEiL tells the generator why with `--challenge-not-built`. Each band
  then says that it was not compared.
* When some challenges built, the generator compares each challenge. Its own build-record check
  reports an unbuilt challenge as not compared on its band.
* If a generator does not know `--challenge-not-built`, IDEiL runs it again with `--no-comparator`.

In step 6, `site.json` records these data:

* the state of the build that the generation read
* a fingerprint of the sources of the project and its path packages, and of the settings
* the files from which the informal statements were read, with their stamps
* the identity of the generator ({name}`Ideil.Project.CodeSite.generatorId`).

`check` compares the current state of the build (no module loaded), that fingerprint,
the files of the statements and the generator with the record. It names the first one that changed.

The data carries the informal statement of each declaration when the project has one
({api}`Ideil.Project.CodeSiteStatements`). The statement comes from the first of four sources, in
this order of trust:

1. The manifest of a built Verso blueprint. The HTML of the statement is read back to Markdown with
   its formulas. A formula is typeset when its site was built by its copyable source. A reference to
   a stored formula is read by the source that it carries.
2. The TeX of a leanblueprint folder ({api}`Ideil.Project.CodeSiteTex`). The statement environments
   are found by their `\lean{…}` names, the macros become the KaTeX prelude, and the prose becomes
   Markdown. `\input` is followed only in the blueprint folder, with real paths compared.
3. The `@[blueprint (statement := …)]` docstrings of LeanArchitect, read from the source of the
   declaration.
4. A docstring with math.

All that the readers read is the text of the project. The readers follow these rules (fuzz targets
`tex-statement`, `attr-statement`, `html-statement`):

* They are linear, with bounded nesting and sizes.
* They escape each Markdown-active character of the prose.
* They keep links only to web and mail addresses.
* They never put a `$` in a formula.

The generator reads the Markdown with raw HTML as text. While it builds the site, it typesets the
formulas as Blueprint math after the prelude. On the chapter pages, the formulas become pictures.
For the node views of the graph, the page of the graph has one inert template for each formula. The
script of the page copies the template into the view, in place of the reference that the data of the
view carries. Nothing there is made into markup from a text.

A formula that the generator does not accept stays TeX for the KaTeX of the page. A site whose
formulas were all accepted loads no KaTeX file.

`generator?` finds the generator through {api}`Ideil.Project.SiteGenerator`, in this order:

1. in the test build, {env}`IDEIL_BLUEPRINT_GENERATOR`
2. the generator that the app includes
3. the project's own VersoBlueprint build.

The Lake package {file}`generator/` builds the generator of the app. It is next to {file}`manual/`
and {file}`proofs/`, so that IDEiL's own library depends on no Verso. The package requires
verso-blueprint, verso and subverso from the forks of the project, at the revisions that its
manifest pins. It links the objects of `vbp`, as Lake links a plugin, into `libideil_vbp.dylib`
against the shared runtime of the toolchain.

{file}`scripts/generator-build.sh` fills the packages of the generator from checkouts that are
already on the machine, offline. It leaves out of the copy of verso-slides the reveal.js theme fonts
that only slide decks use (Source Sans Pro stays). {file}`scripts/bundle-app.sh` puts the library in
`Contents/Frameworks`. It fails a bundle in which one of those fonts is present.

The bundle also carries the five New Computer Modern font files with which the generator typesets
formulas (`Contents/Resources/fonts/newcomputermodern`). These are the unmodified files of the
`leantex` package of the generator, with the license and README of the package. IDEiL gives that
folder to the generator of the app in its environment
({name}`Ideil.Project.SiteGenerator.mathFontsDir?`). The project's own generator finds the fonts
in the packages of the project.

The generator runs as the engine worker does ({ref "arch-engine"}[the shared-runtime worker]):
`ideil-engine-rt <toolchain>/lib/lean …/libideil_vbp.dylib code-site …`. Before, the runtime
libraries of the toolchain of IDEiL must pass the same check against the hashes compiled into the
app. If they do not pass, IDEiL uses the project's own generator if there is one. If not, the
message tells why. A project on another toolchain still gets its site. Its headline says "not
compared", with the reason, because the generator (on the toolchain of IDEiL) cannot import the
build of that project.

{cmd}[Blueprint: Create from Code] ({api}`Ideil.Project.Scaffold`, the command
{api}`Ideil.UI.RunScaffold`) writes a Verso blueprint from the data of a generated site. It writes
into a new folder next to the library of the project, and never into a folder that exists. The shell
answers with a free name, which a dialog offers. The new folder has these parts:

* its own Lake package. It requires the project by path, and the forks at the pins of the generator
  ({name}`Ideil.Project.Scaffold.generatorManifest`, the compiled-in manifest of the generator
  package).
* the project's own dependencies as path entries into the packages folder of the project. Thus
  its build uses the build of the project again.

Each text from the project goes into the generated files only in one of these forms:

* a Lean string literal
* Verso inline text with each ASCII punctuation character escaped. A formula or inline code becomes
  a code span, which holds anything but a backtick.

Labels and file names come from a fixed alphabet. A module name goes into an `import` line only as
components quoted with guillemets. IDEiL fills the folder under a temporary name, and renames it
into place. Thus a failure leaves nothing.

The generator lays out and draws each view of the dependency graph while it builds the site. It uses
`Informal.GraphLayout` of verso-blueprint, which is the layered layout of the PILean library, in
Lean. The first drawing is in the graph page. The other drawings are files of the data folder of the
site, which the page gets when it shows them. Thus a served page runs no layout, and IDEiL gives the
generator nothing for the graph.

The build message ends with the outcome of the kernel replay
({name Ideil.Project.SiteGenerator.replayNote}`SiteGenerator.replayNote`). IDEiL shows it after the
site is open, in place of the opening message ({name Ideil.UI.SiteOpen.note?}`SiteOpen.note?`).

The generator adds to the folder that it writes into, and removes nothing. Thus each generation
writes into an empty folder ({name Ideil.Project.CodeSite.nextSite}`CodeSite.nextSite`). After the
generator succeeded, {name Ideil.Project.CodeSite.replaceSite}`CodeSite.replaceSite` renames that
folder into the place of the earlier site. A failed generation leaves the earlier site as it was.

The kernel replay runs in the generator. It checks the declarations of the site with two checkers of
the Lean toolchain of the project, `con-leche` and `con-ron`. It accepts only when both accept
({file}`docs/design/site-kernel-replay.md` is the design). The part of IDEiL is what it gives the
generator.

The generator looks for the checkers in the `bin` of `LEAN_SYSROOT`. For a site from code,
{name Ideil.Project.CodeSite.sysrootOf?}`CodeSite.sysrootOf?` gives the project's own Lean
installation, and {name Ideil.Project.CodeSite.sysrootEnv}`CodeSite.sysrootEnv` sets it. If that
installation is not there, `sysrootEnv` removes an inherited value. Thus the replay finds no
checker, not the checkers of another installation.

With three variables, the generator can take other programs for the checkers, or stop the replay.
IDEiL removes these variables from the environment of each generator that it starts
({name Ideil.Project.replayCheckerEnv}`replayCheckerEnv`).
{name Ideil.Project.CodeSite.replayEnv}`CodeSite.replayEnv` and
{name Ideil.Project.replayRecordEnv}`replayRecordEnv` add this removal. Only the test build takes
these variables from test hooks, which the stand-in checkers of the replay flow use.

The record of the exports that both checkers accepted is a file named
{name Ideil.Project.replayRecordName}`replayRecordName`. It is next to the generated site, or in the
blueprint cache of IDEiL for a written blueprint, never in the project.

{api}`Ideil.UI.RunCodeSite` takes Blueprint: Open, Build, Rebuild (force) and Reveal before the
handlers of the Verso blueprint, when the workspace has no Verso blueprint. This is the case when no
Verso blueprint is detected. It is also the case when the check of the shell found that the detected
blueprint has no Verso generator. It also takes Open Site Generated from Code in any workspace.

The jobs are these:

* {name Ideil.UI.AppJob.codeSite}`AppJob.codeSite`, a `blueprint` effect, because it imports the
  project
* `codeSiteCheck`, in process
* `serveCodeSite`. Its trust subject is the project, not the cache folder that holds the site.

The server is the in-process server of the project. Thus the toolbar of the web tab, its `Lean`
button and the `lean:` links work as on any site.

Freshness follows the build. These events ask for a check:

* the end of a Lake build while the site is shown
* a saved file of the project that is not a Lean file (a TeX statement, the README, the license)
* a saved `Challenge.lean` of a Comparator challenge ({name}`Ideil.UI.CodeSiteView.challengeSrcs`,
  from {name}`Ideil.Project.CodeSite.challengeSources`). No build of the default targets rebuilds
  it, and the verdict of the band comes from it.

A check after a save starts two seconds after the last save. IDEiL generates a stale site again in
the background, under the freshness banner, and its tabs reload in place.

When a blueprint build or a new generation ends, the web tabs of the site also forget the page
declarations that they read. Then they ask again
({name Ideil.UI.State.webDeclsRefresh}`State.webDeclsRefresh` in {api}`Ideil.UI.RunWebJump`). A
rebuild can change only the manifest, from which IDEiL reads the node declarations of a graph page.
Without this refresh, the `Lean` of the toolbar keeps the old answer.

The Verso blueprint's own fingerprint ({ref "arch-sites-fresh"}[Freshness]) can also count the
files that the Project Stats page reads and no chapter imports. It does so when the site has that
page. {name}`Ideil.Project.BlueprintCache.statsInputs` gives these files as one more chapter entry,
`statsChapter`:

* the README and the license
* each `comparator.json`
* each Lean file under the root, and each file under `Comparator/`.

It follows no link, and reads at most 20,000 files and 12 levels.

# The Viewer for the Terminal Editor
%%%
tag := "arch-sites-viewer"
%%%

The terminal editor has no web view of its own. {api}`Ideil.Project.Viewer` starts the GUI binary as
a viewer: `ideil-gui --viewer <url>`. The viewer is one native window with one web view and no
editor. It has a pipe on its standard output. The viewer gives the lines that it prints to the shell
of the terminal editor, one job for each line.

Each line is an event, `kind<TAB>id<TAB>arg`. `jump` is for a Lean link, and the terminal editor
then opens the declaration. `closed` is sent when the window closes.

The viewer uses the navigation delegate of the web tabs, and it applies their rule to the events
of its page ({name}`Ideil.UI.RunWebTab.viewerStep`). A `lean:` link goes out only after a press in
the page. A navigation of the page's own to an address that a web tab refuses
({name}`Ideil.UI.WebScheme.navOk`) loads the page again, at the report of the navigation, of its
first content or of its end. The refused address never becomes the page of the viewer.

{name}`Ideil.Project.Viewer.available` decides if a window can be shown at all. All these conditions
must be true:

* {env}`IDEIL_VIEWER` is not `off`.
* There is no `SSH_CONNECTION`.
* `launchctl managername` reports a GUI login session.
* A binary exists: in the test build {env}`IDEIL_GUI_BIN`, if not next to the running executable,
  and if not the installed app.

If not, the caller uses the system browser. Help ▸ Documentation in the terminal editor takes the
same path.

# Testing
%%%
tag := "arch-sites-tests"
%%%

The server is tested on its pure parts (request heads, paths, ranges, content types). A real server
also runs against a temporary directory ({file}`LeanTests/HelpMenuDocsServer.lean`). This test
includes two keys at a time, and a second key that must not stop the first.

{file}`LeanTests/ServeHardening.lean` tests who can read through the server:

* the checks of `Host`, `Origin` and the token
* {name}`Ideil.Project.Serve.respond` over a model file system. A link out of the root is refused
  and never read.
* a real server with links to a file and to a directory outside its root, and with foreign headers.
  The test also gives missing and wrong tokens, 32 idle connections and a silent connection.
* ranges and `HEAD` on sparse files of 200 MiB and 5 GiB, unusual and hostile `Range` headers, and
  the memory of the process while nine clients read a large file at one time.
* the stop with an idle connection, a request that is half sent, a slow reader of a large file and
  32 connections. The test also counts the descriptors of the process before and after.

The freshness logic ({file}`LeanTests/BlueprintFreshness.lean`) is tested on its pure parts: each
case of the verdict, the stale chapters and the changed pages. It is also tested on projects written
to a temporary directory:

* The fingerprint is stable, and reads nothing the second time.
* Each class of input changes the fingerprint, but unrelated files do not.
* Only the chapter that was edited is stale.
* A site built outside IDEiL is adopted.
* The records survive into a new process.

{file}`LeanTests/ResidentBuilds.lean` drives a resident session through a fake `lake` that speaks
its protocol. It tests requests and their `done` lines, the `prepare` hint, a failing build, a
session that restarts itself, Cancel, and a request for another workspace.

The pty suite runs the blueprint flows from start to end on a fixture project, with a fake `lake`
({file}`tests/fixtures/blueprint/`). The GUI suites open sites in real web views. The flow `stats`
of {file}`tests/gui/app-flows.sh` opens the Project Stats page of each test project in the web view
of IDEiL. It opens the page from the left bar of the site. It checks the numbers of the page, the
headline card or the hint, light and dark, and the link to the summary.

The markup of the page, the statistics and the Comparator comparison are tested in the fork. The
fixtures have a `sorry`, extra axioms and `native_decide`. They also have challenges that match
their solution, or that are different from it in each possible way. {file}`docs/design/blueprint.md`
gives the measurements on real blueprints. An unchanged open is `fresh` in about a millisecond. An
edit of one chapter rebuilds through the resident session in a few seconds.

The auto-blueprint is tested on a fixture project, `tests/fixtures/autobp`. It has these items:

* a `sorry`, and a theorem that depends on it
* an axiom
* `native_decide`
* a private theorem
* an edge only through an auxiliary lemma
* a `module` file
* two modules that declare one name.

`ideil-engine-test --auto-blueprint` builds the fixture in a temporary directory
({file}`LeanTests/AutoBlueprint.lean`). The test checks these properties:

* The restricted mode starts nothing.
* The data of the worker is correct, declaration by declaration.
* A second run reads no module, and a rebuilt module is the only module read again.
* Under 4.34.1 and 4.36.0-rc2, when they are installed, the script route gives the same
  declarations.

{file}`LeanTests/AutoBlueprintUi.lean` checks the command, its trust prompt and the chokepoint of
the shell.

# The Bundled Books
%%%
tag := "arch-sites-books"
%%%

Two Lean books are built with the same pipeline as the manual:

* the Lean Language Reference, at its `v4.36.0` tag
* Theorem Proving in Lean, at its newest revision. That revision is for Lean 4.33 and 4.34. The
  document is built on the 4.36.0 toolchain of IDEiL. Its examples are built on Lean 4.34.0, whose
  definitions match the text.

Both books are Apache-2.0 at repository level. Only the Reference is bundled. Theorem Proving in
Lean has no revision for the Lean version of IDEiL. Thus it stays a link of the Library until such a
revision exists, and no part of it goes into the app.

{file}`scripts/books-build.sh` does these steps:

1. It gets each pinned source one time (a shallow clone, `--fetch`).
2. It builds a patched copy against the forks of verso and subverso that the manual pins. It clones
   their packages from the manual's own build, so that Lake downloads nothing.
3. It generates the site.

The patches make a site work offline and under a path prefix. They remove the analytics script, make
asset paths relative, and remove remote cross-reference data. The few links of the Reference into
the separate tutorials site become plain links. As for the manual, a fingerprint decides if a built
site is still fresh. It covers the pin, the script, the pins of the forks and the link writer.

After the generation, the executable `ideil-book-links` (in the package of the manual) runs
{api}`Ideil.Project.BookLinks` over each page. After each Lean example, it adds a small link,
{name}`Ideil.Project.BookLinks.linkLabel`, to `lean:scratch/<the block's code, percent-encoded>`. A
Lean example is a run of code blocks with only white space, their outputs and hidden setup lines
between them. The code is the text of the block, without what Verso puts in a block that is not
code. Examples are the messages of an example and the tactic states
({name}`Ideil.Project.BookLinks.hiddenClasses`).

The links show only in the web view of IDEiL. The style of the page hides them unless the root
element has `data-lean-links`, which the web view sets.

A press on one of these links puts the code into the input of the Scratchpad, with its newlines
(`RunWebJump`, {name Ideil.UI.RunWebJump.Jump.scratch}`Jump.scratch`,
{name Ideil.UI.State.scratchFillFromPage}`State.scratchFillFromPage`, `showScratchPanel`). The focus
stays where it was, and no window comes to the front. The input is marked as from a page until it is
`edited` ({name Ideil.UI.ScratchState.fromPage}`ScratchState.fromPage`, set by `setPageInput`). The
head row of the panel and the lines of the code show the mark (`pageRows`).

The Run button of the Scratchpad runs the code after the last command of the Lean file in the other
group (`scratchRun`). It also focuses that group. Enter does not run it. The code of a page gets no
recovery copy (`copyPlan` skips it). A page cannot run code by itself.

The links that act depend on where their page comes from ({name}`Ideil.UI.WebSource`). The source
comes from these values:

* the base of the documentation server
* the bundled books that it serves ({name Ideil.UI.SiteState.docsBooks}`SiteState.docsBooks` from
  {name Ideil.UI.AppMsg.docsServed}`AppMsg.docsServed`)
* the server of the blueprint or generated site.

{name Ideil.UI.WebSource.allows}`WebSource.allows` applies these rules:

* `lean:scratch/…` acts only on the pages of the bundled books.
* `lean:decl`, `lean:source` and the source links of IDEiL act only on IDEiL's own pages: the
  manual, the books, blueprint sites and generated sites.
* On an internet page or a file, neither acts
  ({name Ideil.UI.State.webLinkRefusal?}`State.webLinkRefusal?`).

The link of a tab can come from the page shown, or from the page to which a navigation in progress
goes ({name Ideil.UI.WebTab.navTo}`WebTab.navTo`, {name Ideil.UI.WebTab.loading}`WebTab.loading`).

`WebScheme` judges addresses with three functions:

* `outsideOk`: http, https and mailto go to the system.
* `navOk`: what a page can load in the tab itself. This is http, https, `about:`, and from a local
  file, another local file. The native delegate lets every navigation of the main frame to the
  origin of the tab, or to a scheme other than http, https, `lean:` and `ideil:`, start, and
  reports it as `nav`. For an address that `navOk` refuses, Lean loads the page of the tab again.
  Thus the refused page can load and run until the next frame of Lean. If the event queue already
  holds 48 events, the queue drops the report. The delegate also reports when the first content of
  each load arrives (`commit`) and when the load ends (`done`). The queue drops these reports only
  when all 64 places are in use. Lean applies the same rule to each report that it gets
  ({name}`Ideil.UI.RunWebTab.refusedLoad`). It loads the page of the tab again at the first report.
  If no report arrives, the refused page can stay in view. The tab keeps its own address.
  The title of the refused page comes after its load ends, while the tab loads its own page
  again, or later. Each title names the page that it comes from. Lean takes a title only for
  the page of the tab, and not while the tab loads. The delegate reports a load that fails
  after its first content as it reports a load that fails before it.
* `verdict`.

The native delegate reports each navigation to another origin, and each new window, as an `open`.
{name Ideil.UI.State.webAskOutside}`State.webAskOutside` gives the `open` to the press gate and to
{name Ideil.UI.WebScheme.verdict}`WebScheme.verdict`. A `mailto:` navigation goes the same way, and
its `fail` changes nothing. The viewer window of the terminal editor reports a press on a link as
`jump\t1\t<link>\t<page>\t<next>`. It reads its address from standard input with `--viewer -`.

```
  pinned source ─▶ patched copy ─▶ lake build ─▶ generate ─▶ ideil-book-links ─▶ checks ─▶ site
                        ▲
     manual/.lake/packages (forks of verso, subverso)
```

{file}`scripts/bundle-app.sh` runs the script for the Reference. A fresh site is not built again,
and no build uses the network. The script copies the site into the bundle as
`Contents/Resources/books/reference`, and the catalog of the Library as
`Contents/Resources/library/catalogue.txt`.

Help: Documentation serves the manual and the books from one server, the
{name}`Ideil.Project.Docs.sites` of {api}`Ideil.Project.Docs`. The mounts of the server
({name}`Ideil.Project.Serve.Site.mounts`) put the manual at {file}`manual/`, and each book at its
id, below the one path token. The root of the token is a page that lists them
({name}`Ideil.Project.Docs.indexPage`). The page lists the manual first. Then, under "Lean books
(community)", it lists each book with its authors, its license as its files state it, the license
text and its source.

Help: Documentation opens the manual itself ({name}`Ideil.UI.RunHelp.manualPage`). The front page of
the manual links the public Lean Language Reference and lean-lang.org's page of books. When IDEiL's
server serves the manual, a script of the manual points these links at the bundled Reference
(`../reference/`) and the listing (`../`). Each mounted site is
answered from its own root, with each check of the server. The checks are the token, `Host` and
`Origin`, and the refusal of `..` and of a link out of the site. A first segment that names no site
gets 404.

One origin for all these sites keeps the links between the listing, the manual and the books in the
web tab. A link to any other site opens the browser, as on each IDEiL site. Examples are the links
of the Reference into the tutorials, and its source links. Thus no part of a bundled book needs the
network.

IDEiL finds the books next to the manual ({name}`Ideil.Project.Docs.booksBeside`: the `books/` of
the bundle, the `.lake/books/site` of the source tree), or in {env}`IDEIL_BOOKS`. A stand-in manual
({env}`IDEIL_DOCS`) comes alone. Without a book, the manual is served alone, at the root. The scan
of the Library records which books are served ({name}`Ideil.UI.LibraryScan.books`). Thus *Open* on
the Reference shows its page in the tab of the documentation ({name}`Ideil.UI.State.helpDocsAt`),
and a build without the Reference says so.

```
  /<token>/            the listing (Docs.indexPage)
  /<token>/manual/…    Contents/Resources/docs/html-multi
  /<token>/reference/… Contents/Resources/books/reference
```

# The Library
%%%
tag := "arch-sites-library"
%%%

The Library page lists the books and games of a catalog that IDEiL includes
({file}`mac/library/catalogue.txt`). {api}`Ideil.Project.Library` reads it from the resources of the
bundle or from the source tree. The test build can name another file, so that the book of a test is
a local `file://` repository.

The format and rules of the catalog are pure ({api}`Ideil.UI.LibraryState`). There is one `[id]` for
each item, and `key = value` lines with the title, the authors and the web page. An item that IDEiL
downloads or bundles also has these lines:

* the license as the files of the item state it
* the source
* the revision that Get downloads, and the commit at which it must arrive
* the toolchain
* the tag of Update (`v{lean}`)
* the size
* `needs`: what the Lean files of the item need that Get does not download. The dialog of Get and
  the row show it.

The kinds of item are these:

* `get`: downloadable, for example Mathematics in Lean.
* `included`: built and bundled, for example the Reference.
* `link`: opened in the browser only. The page shows the title, authors and address of a link, and
  nothing else of its row ({name}`Ideil.UI.Library.facts`).

The parser turns a `get` row into a link if the row has no stated license, or if its source is not
`https://`. The buttons of a row ({name}`Ideil.UI.Library.actions`) never include Get for any other
kind. The theorem `IdeilProofs.UI.Library.actions_get_only` proves this
({ref "proved-IdeilProofs.UI.Library"}[Proved Properties: the Library]).

IDEiL itself runs git for Get and Update, in IDEiL's own folder. Thus workspace trust
classes these git runs as a program that IDEiL chooses ({name}`Ideil.UI.Effect.tool`). The steps are
these:

1. Make an empty repository with no template (thus no hook) in a partial folder.
2. Do one shallow `git fetch` of the revision.
3. Do a checkout.

Each call has the guarded arguments of IDEiL's own git calls
({name}`Ideil.Project.Git.guardedArgs`), and more ({name}`Ideil.Project.Library.fetchGuards`):

* only the protocol of the source
* no hooks and no submodules
* symbolic links checked out as plain files
* the source and the ref after `--end-of-options`.

The processes start at utility class. Their progress lines go to the row of the item. Cancel ends
git and each process that git started. Each git call goes through
{name Ideil.Project.Git.guardedArgv}`Git.guardedArgv` with the runner of the Library
({name Ideil.Project.Library.guardedGit}`Library.guardedGit`). Thus IDEiL makes the call only after
it read the filter drivers of the repository.

Only a complete fetch replaces anything. The partial folder is renamed into place. Update first
moves the old copy to the Trash. With `IDEIL_TRASH=off`, it deletes the copy, and its dialog says so
(the `trash` of {name Ideil.UI.Library.updateDialog}`Library.updateDialog`). Update drops the trust
record of the copy only after the copy is gone (`trustRecorded`). Remove (`removeDialog`) does the
same with the folder.

A partial folder `.<id>.partial-<digits>` (`partialId?`) holds an owner file
(`.git/ideil-library-owner`, the fetching process). `running` lists the fetches of this process, and
`stopAll` (the quit command) cancels them. `sweepPartials` removes the partial folders that no
running fetch owns. Each scan (`scanDir`) runs it, and so does the start of a fetch.

IDEiL reads the record that a download leaves (`ideil-library`) and the catalog as untrusted text.
{name}`Ideil.Project.Library.recordSafe` keeps only values that obey their rules, when the record is
written and when it is read:

* `recordValueOk`: at most 256 characters, and no control, bidirectional or invisible character. The
  first line of a key counts.
* `commitOk`: 40 lowercase hexadecimal digits.

IDEiL reads {file}`lean-toolchain` and the record with
{name Ideil.Rt.IO.readControlText}`Rt.IO.readControlText`. The errors are these:

* A catalog that cannot be read is an error on the page
  ({name Ideil.Project.Library.unreadableCatalogue}`Library.unreadableCatalogue`).
* A record that cannot be read is a folder error
  ({name Ideil.UI.LibraryScan.folderErrors}`LibraryScan.folderErrors`,
  {name Ideil.Project.Library.installedScan}`Library.installedScan`).
* Update names the open tabs of the book that have unsaved changes
  ({name Ideil.UI.Library.dirtyLine}`Library.dirtyLine`, at most `dirtyShown` names).

The downloaded folder is code of another person. Thus the reducer ({api}`Ideil.UI.RunLibrary`) asks
for its trust when a download ends. It opens the trust prompt for exactly its subjects
({name}`Ideil.UI.State.openTrustPromptFor`). The answer of the user records the trust, or leaves the
folder restricted.

```
  catalogue ─▶ page ─▶ Get ─▶ licence dialog ─▶ git init / fetch / checkout ─▶ rename into place
                                   │ Cancel: nothing                              │
                                   ▼                                              ▼
                              nothing fetched                     trust check ─▶ trust prompt
```

The folder is {env}`IDEIL_LIBRARY`, or if that is not set, the rule of the caches of IDEiL
({api}`Ideil.Project.CacheDir`). The test harnesses set `IDEIL_LIBRARY=off`, and the test
executables stop it. Thus no suite writes the Library of a user.

# Modules
%%%
tag := "arch-sites-modules"
%%%

: {api}`Ideil.Project.BlueprintCache`

  The fingerprint, the records, the verdict, the changed pages and the options of the generator.

: {api}`Ideil.Project.BlueprintAnchors`, {api}`Ideil.Project.BlueprintManifest`

  * the node of a declaration on a site, from the anchors of the pages or the manifest
  * the Ready to Prove page
  * the file of a source anchor.

: {api}`Ideil.Project.Serve`, {api}`Ideil.Project.Docs`

  The keyed in-process static server, and where the manual is.

: {api}`Ideil.Project.SiteMarks`

  The rules that the marks of a served blueprint site follow, for the frame line of the web tab
  ({name}`Ideil.UI.State.siteNote?`). IDEiL reads the Project Stats page of the site when it serves
  the site ({name}`Ideil.UI.SiteMarks.ofStatsPage`). The result is one of these:

  * schema exactly 9, the schema of the included generator
    ({name}`Ideil.UI.SiteMarks.twoCheckerSchema`)
  * not known. A site of an earlier revision of the fork, of schema 10 or less, is not known.

: {api}`Ideil.Project.OwnSource`

  Where IDEiL's own source is, and which of its files a manual link can open.

: {api}`Ideil.Project.Viewer`

  The standalone web viewer for the terminal editor.

: {api}`Ideil.Project.BookLinks`

  The Open in Scratchpad links after the code blocks of the bundled books.

: {api}`Ideil.Project.Library`, {api}`Ideil.Project.CacheDir`, {api}`Ideil.UI.LibraryState`,
  {api}`Ideil.UI.Library`, {api}`Ideil.UI.RunLibrary`, {api}`Ideil.UI.PxLibrary`

  * the Library: the catalog, the folder, Get, Update and Remove
  * the page, its reducer and its pixels.

: {api}`Ideil.Project.AutoBlueprint`, {api}`Ideil.Project.AutoBlueprintCore`,
  {api}`Ideil.Project.AutoBlueprintCache`, {api}`Ideil.UI.RunAutoBlueprint`

  The declarations of a project and their dependencies, from its build:

  * the request and its routes
  * the extractor (also the script for the other toolchains)
  * the cache directory
  * the command.

: {api}`Ideil.Project.CodeSite`, {api}`Ideil.Project.CodeSiteStatements`,
  {api}`Ideil.Project.CodeSiteTex`, {api}`Ideil.UI.RunCodeSite`

  The generated site of a project without a Verso blueprint:

  * the data in the format of the fork
  * the informal statements and their TeX
  * the generator, the record and the freshness check
  * Blueprint: Open and the related commands in the reducer.

The blueprint builds themselves, one-shot and resident, are in {api}`Ideil.Project.Build`
({ref "arch-project-build"}[Builds]).
