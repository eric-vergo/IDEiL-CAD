/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Manual.Figures.Legend
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "Blueprints and Web Tabs" =>
%%%
tag := "blueprint"
htmlSplit := .never
%%%

A *blueprint* is the mathematical companion of a formalization. It is a document with these parts:

* the definitions, statements and proofs in ordinary mathematical language
* their dependency graph
* for each node, a link to the Lean declaration that formalizes it.

IDEiL works with blueprints written in Verso with
[VersoBlueprint](https://github.com/leanprover/verso-blueprint). It builds the site with `lake exe
vbp build` and serves it from the editor itself. It shows the site in a tab next to your code, with
links in the two directions.

A project has a Verso blueprint when it has a `BlueprintMain.lean` or a `VbpMain.lean`, or
VersoBlueprint in its dependencies. A `blueprint/` folder alone is not a Verso blueprint. Some
`blueprint/` folders use the layout of
[leanblueprint](https://github.com/PatrickMassot/leanblueprint): a `src/web.tex`, `src/plastex.cfg`
or `src/content.tex`, or TeX with `\lean{…}` macros. Such a folder is a *LaTeX blueprint*. IDEiL
recognizes it but does not build it. Its Blueprint commands open the site generated from the build
of the project instead ({ref "blueprint-generated-site"}[A Site for Any Project]).

The same web tabs show this manual, documentation pages and all other web pages.

# Opening the Blueprint
%%%
tag := "blueprint-open"
%%%

{cmd}[Blueprint: Open] shows the blueprint of the project in a web tab. {menu}[Blueprint ▸ Open],
the Blueprint button of the activity bar, and a click on `▤ blueprint` in the status bar (when the
bar is shown) do the same. The command does one of these:

* If the site is built and up to date, it opens immediately. Lake and `vbp` do not run at all.
* If the site is built but the sources changed after the build, the existing site opens
  immediately. A small banner on the page says that it is stale, and a rebuild starts in the
  background (see below).
* If the site was never built, IDEiL builds it first, with the output in the Build tab of the
  panel. It opens the site when the build is complete.

IDEiL itself serves the site, only on your machine (`http://127.0.0.1:<port>/<token>/`). The token
is a random string that changes each time IDEiL starts to serve the site, so other web pages cannot
find it. No other program must run. The blueprint and this manual can be open at the same time. When
you open the blueprint again, IDEiL uses the same tab.

:::annotated IdeilManual.Figures.Shots.blueprintTab
A blueprint open in a web tab. The navigation of the site is on the left of the page. The slim row
with the history buttons and Lean is above it.
:::

{cmd}[Blueprint: Build and Serve] runs the preview server of VersoBlueprint itself instead
(`lake exe vbp build --serve`), with its output in the Build tab. {cmd}[Blueprint: Open in Web View]
and {cmd}[Blueprint: Open in Browser] show the served site in a web tab or in your web browser. If
no server runs, they start the server first. {cmd}[Blueprint: Stop Server] ends the server.

In the terminal editor, the blueprint opens in a small viewer window when you work at the Mac.
Otherwise, it opens in your browser (for example, over SSH). See {ref "tui-web"}[Web Pages].

# Keeping the Blueprint Fresh
%%%
tag := "blueprint-freshness"
%%%

IDEiL makes a fingerprint of all that a blueprint build depends on:

* the toolchain and the manifest (the version of each dependency)
* the lakefiles and the generator
* each Lean file of the project that the blueprint imports, with one fingerprint for each chapter.

IDEiL compares the fingerprint with the fingerprint that the site was built from. The result tells
if the site is *fresh* or *stale*, and which chapters changed. For a project that did not change,
the check reads no file at all.

The blueprint item of the status bar shows the result: `fresh`, `stale: Cayley, Main` (the chapters
that changed), or `building`. When the bar is hidden, a stale site puts the number of stale chapters
on the Blueprint button of the activity bar. The hover of the button gives the state. No badge means
that the check found nothing stale.

: Rebuild on save

  While the blueprint is open, a save of a Lean or Lake file starts a new check two seconds later. A
  different save starts the wait again. If the blueprint is stale, IDEiL builds it again.

  IDEiL keeps a save during a build and checks it when the build ends. Builds never overlap.
  {cmd}[Blueprint: Toggle Rebuild on Save] sets this function to off and on. IDEiL saves the choice
  (`blueprintAutoRebuild`).

: After a rebuild

  Each blueprint tab whose page changed reloads and keeps its scroll position. IDEiL does not
  change the pages that did not change. A failed rebuild keeps the old site and says
  `rebuild failed`.

: By hand

  {cmd}[Blueprint: Build] builds when the site is stale, and does nothing when it is fresh.
  {cmd}[Blueprint: Rebuild (force)] always builds. {cmd}[Build: Cancel] stops a build. While the
  site is stale or building, a click on the status item opens a menu. The menu has the stale
  chapters, {menu}[Rebuild Now], {menu}[Rebuild (force)], {menu}[Cancel Build], {menu}[Open] and
  the rebuild-on-save switch.

: Fast rebuilds

  If the VersoBlueprint of the project can do it, IDEiL keeps one *resident* build session for each
  project and sends each rebuild to it. Thus a change to the prose of one chapter builds again in a
  few seconds. A full build can take half a minute. IDEiL prepares the chapter that you edit before
  you build.

  The output is the same as the output of a full build. With a VersoBlueprint that has no resident
  mode, each rebuild runs `vbp build`. A session holds the environments of the blueprint in memory
  (some gigabytes for a large project). Thus it ends after 20 minutes without a build. The next
  build starts a new session.

# From Code to Blueprint and Back
%%%
tag := "blueprint-navigation"
%%%

: Reveal in Blueprint

  {cmd}[Blueprint: Reveal in Blueprint] opens the blueprint at the node of the declaration at the
  cursor. This is the innermost declaration of the outline, with its namespaces, or the name under
  the cursor. The command is also in the context menu of the text.

: From a node to its declaration

  The Lean link of each node opens its declaration in the editor. When the editor is split, it opens
  the declaration in the other editor group, so the blueprint stays visible. A link to a source
  position opens that place.

  A `lean:` link acts only when you click it. A page cannot follow one automatically. Such a link
  acts only on files in the project and its packages. A link to a path outside them does nothing.

: From the dependency graph

  A click on a node of the *Dependency Graph* page opens the view of the node over the graph. The
  view shows the informal statement of the node on the left. It shows its Lean declarations on the
  right, with their source, hovers and status. A node without a statement shows only its Lean side,
  at full width. Its links go to the nodes that it uses and to the nodes that use it.

  The address of the page names the open node. Thus the *Lean* button of the web tab opens the
  declaration of that node, and its *open in editor* link also does this. The border of a node shows
  the status of its statement, and its fill shows the status of its proof. The colors follow the
  light or dark appearance of the page. The legend of the graph and the *Blueprint Summary* page use
  the same colors.

  The generator lays out and draws the graph when it builds the site, not in the page. It draws
  each view in each of the four directions: top to bottom, bottom to top, left to right, and right
  to left. It uses a layered layout written in Lean. Thus the page shows its first drawing when it
  loads, and it needs no layout program, graph library or WebAssembly.

  These controls are available:

  * The wheel zooms about the pointer.
  * A drag pans, and two fingers pinch.
  * A double click zooms in.
  * When the drawing has the focus, `+` and `-` zoom, the arrow keys pan, and `0` goes back to the
    first view. In the first view, `0` shows the whole drawing.
  * *Graph options* changes the direction. It also selects if separate parts of the graph are
    packed side by side.

  A large graph starts at the smallest size at which you can read its labels. The *neighbourhood* of
  a node (the nodes in one to three hops of it) also has its own drawing. The site leaves out the
  neighbourhoods of more than 150 nodes.

  It draws no more of them after they use 192 MiB in total. Thus, on a very large project, some
  neighbourhoods are not drawn. The page then tells you this in a notice under the controls. Or it
  shows the drawing of the other direction, if that drawing exists.

  The design notes of PILean describe the algorithms and their measured comparison with the `dot`
  of Graphviz, in the section "Graph layout"
  (<https://github.com/eric-vergo/PILean/blob/main/docs/DESIGN.md>). The algorithms are cycle
  removal, network-simplex layers, crossing reduction, coordinates, edge routes and packing. The
  manual of the verso-blueprint fork has the table for blueprint graphs, in "How the graph is laid
  out" (<https://github.com/eric-vergo/verso-blueprint/blob/v4.36.0/doc/MANUAL.md>).

: Chapter pages

  On a site built with the side-by-side layout of VersoBlueprint, each node shows its statement on
  the left and its Lean declarations on the right. Each node has its own thin divider between the
  two columns, as tall as the node. There is space between one node and the next.

  In a narrow tab, the columns are stacked instead. *Proof \[show\]* opens the prose proof and the
  Lean proof together. A node with only a Lean proof keeps its own *Lean proof \[show\]*. The node
  that a link brought you to has a tint.

: Figures

  Some sites show pictures from PILean (the `pilean-verso` package of PILean). Such a site draws
  each figure in the light or dark style of the page. While the theme control of the page is on
  *Auto*, this style follows the theme of IDEiL.

  The *Source* and *Theorem* names under a figure open the declaration that made the picture and the
  theorem linked to it. The theorem is a statement about the figure for you to read, not a
  certificate of the picture. An image tab can show one of the generated pictures of the site. Its
  bottom row then shows the same declaration (see the status bar section of the window chapter).

The VersoBlueprint of the project must write these links into its pages. With a site from a
VersoBlueprint that does not write them, Reveal still finds nodes through the manifest of the site.

# Ready to Prove
%%%
tag := "blueprint-ready"
%%%

{cmd}[Blueprint: Ready to Prove] opens the *Ready to Prove* page of the blueprint, if the site has
one. This page lists the nodes whose dependencies are all done, so that you can work on them next.

# Project Stats
%%%
tag := "blueprint-stats"
%%%

In a project that you do not know, read the *Project Stats* page first. This one page tells you what
the project is and gives its headline result. It tells how far along and how large the project is,
if it builds, and what its Lean code depends on. Each sentence on the page says what was examined,
and no more. {ref "marks"}[What IDEiL's Marks Mean and Do Not Mean] explains the words.

Each site that the VersoBlueprint of the project generates has this page when that VersoBlueprint is
the fork of IDEiL. An upstream VersoBlueprint has no such page. The page is the last entry of the
table of contents of the site, after the dependency graph and the summary. The table of contents is
the bar on the left of the page. There is no IDEiL menu entry for it, because it is part of the
site. It ends with a link to the *Blueprint Summary*, which has the detailed breakdown.

The generator calculates the numbers when it builds the site. It uses the files of the project and
the Lean environment that the blueprint is generated from. IDEiL calculates none of them. It builds
and serves the site as it does all other pages.

## What the Page Shows
%%%
tag := "blueprint-stats-sections"
%%%

: Identity

  * The name and description of the project: the first heading and the first paragraph of prose of
    its README. The README can have no heading, or a heading that names no project (such as
    "Readme"). Then the name is the title of the blueprint, or else the name of the Lake package.
  * Its license: the license file at the root of the project. The page names it by its SPDX
    identifier when the generator knows the text (`Apache-2.0` for Rokicki's constant). Otherwise
    it says *No license file*.
  * The Lean version from {file}`lean-toolchain`.
  * The packages that the project needs directly. Each has the revision that its lakefile asks
    for and the commit that {file}`lake-manifest.json` locks (`mathlib v4.36.0 · fc4f59e`).
  * Then the sentence "This page reports on one build, made with Lean v4.36.0 and the package
    revisions above. No other toolchain or revision was checked.". A site made from a port of a
    project reports on the port.
  * The links of the sidebar of the site, such as the repository.

: Headline result

  The main theorems, from the Comparator challenge of the project
  ({ref "blueprint-stats-headline"}[below]). A project without a challenge gets one line instead of
  the card. The line says that a challenge adds one.

: How far along

  Three sentences, then a bar:

  * How many nodes are theorems and how many are definitions (`58 nodes: 46 theorems, 12
    definitions`).
  * How many of each are *Lean complete* (`46 of 46 theorems, 12 of 12 definitions`). This means
    that the Lean declarations of the node, with all that they use, contain no `sorry`. A
    definition is never called proved. The count says nothing about axioms or about a second
    checker.
  * How many nodes have an informal statement, followed by "No tool has checked any of them
    against the Lean statements". A site without statements says "Informal statements: none. Every
    node shows its Lean code alone."

  The bar shows the nodes by the status that the dependency graph fills them with, with the count of
  each. The statuses are *Lean complete, dependencies too*, *Lean complete, a dependency is not*,
  *Lean code incomplete*, *ready to formalize* and *not ready*. Then comes a link to *Ready to
  Prove* with its count, when the site has that page. Last comes a table with one row for each
  chapter, in the order of the chapters.

: How big

  * The Lean files under the root of the project (outside `.lake`) and their lines, split into
    code, comment and blank lines. Docstrings and nested block comments count as comment. A last
    line without a final newline counts, so the total can be one more than `wc -l` gives.
  * The declarations of the modules of the project itself, by kind, without the declarations that
    Lean generates. The kinds are theorems, definitions, instances, structures, classes, inductive
    types, axioms and opaque constants.
  * The nodes of the blueprint by kind, and the chapters that have nodes. The dependencies between
    nodes, split into uses in statements and uses in proofs.

: Does it build

  * How many of the Lean files are compiled. A file is compiled if the site imports it, so that its
    module is in the environment that the blueprint is generated from. A file is also compiled if a
    different target of the project builds it. Lake then wrote its `.olean` into the build folder of
    the project.
  * The Lean declarations of the nodes that have a `sorry` of their own.
  * By name, the Lean files on disk that are in no build. These are often files that the lakefile
    does not include by mistake.

  *Compiled* means that the build output is there, not that it is current.

: What the Lean code rests on

  The nodes whose Lean declarations depend on more than the three standard axioms of Lean:

  * a `sorry` of their own
  * a `sorry` through a declaration that they use
  * an axiom other than `propext`, `Classical.choice` and `Quot.sound`
  * the result of compiled code (`native_decide`).

  Then come the Lean names that nodes refer to but that do not exist, and the references to labels
  that no node has. Each row gives its count and links its nodes. The axioms are the axioms that
  `#print axioms` reports for each declaration. The page puts them into kinds as the node view
  does ({ref "blueprint-navigation"}[From the dependency graph]).

: What this page reports, and what it does not

  Seven short entries:

  1. what *Lean complete* means
  2. what is drawn green
  3. the kernel replay and the check mark on a node
  4. the axioms
  5. the *Lean statement proved* of the headline
  6. the one build that the page is about
  7. what no tool checks: that a Lean statement says what an informal statement, a docstring or a
     manuscript says.

  The notes in other parts of the site link here (*What this means*). In IDEiL, the entry *More in
  the viewer's guide* opens {ref "marks"}[the manual's page on the marks].

The bars use the status colors of the dependency graph. Each status also has its own pattern and
its count in text, so color is never the only signal. The page follows the light or dark appearance
of the site and fits the width of a phone. Its bars, patterns and counts are plain HTML and CSS and
need no script. The page has the common scripts of the site (search, the theme switch), as all
other pages do.

## The Headline and the Comparator Challenge
%%%
tag := "blueprint-stats-headline"
%%%

The Project Stats page has one headline band for each *Comparator challenge* of the project. The
title of each band is the name of its challenge. A challenge is the convention that
`lake comparator` checks. A *challenge module* states each main theorem with `sorry`, together
with each definition that its statement needs. A *solution module* declares the same theorems with
the same statements and proves them. A reader then must read only the few lines of the challenge to
know which Lean statement was proved.

For each theorem, a band shows these items in this order:

1. the verdict
2. the Lean statement as the challenge writes it
3. the axioms of the proof of the solution
4. the docstring of the challenge, under the caption "Docstring in the challenge (not checked
   against the Lean statement)"
5. the claim of the author about a paper, when the project has one
   ({ref "marks-claims"}[Saying Which Result a Declaration Is Meant to State]).

On a written blueprint, a link "This site's Theorem 6.1" goes to the node of the theorem. The number
is the number of the blueprint itself.

Next to "Lean statement proved", the axioms line says "Axioms of the solution's proof", with "no
axioms" or "the standard axioms of Lean's logic only". Next to all other verdicts, it says "Axioms
of the solution's proof, as the build reports them, not confirmed by the kernel checkers", with
"none reported" or "only the standard axioms of Lean's logic reported". Thus nobody reads it as a
finding. The verdicts:

: Lean statement proved

  All of these conditions are true:

  * The solution has the same Lean statement.
  * Its proof uses no `sorry`, directly or through what it uses.
  * It uses no axiom that the challenge does not permit (the `permitted_axioms` of the
    `comparator.json` of the challenge).
  * The kernel replay checked the theorem with each constant that it depends on. These constants are
    in the project, in its dependencies and in the library of Lean itself. The two checkers of the
    replay, `con-leche` and `con-ron`, accepted it.

  A line under the verdict names the two checkers.

: Not accepted: a kernel checker rejected this build

  The three conditions are true, and the kernel replay rejected the build: one checker or the two
  rejected it, and neither accepted. The card shows the messages of the checkers in the error
  color. The messages name the declaration. The card also says that the replay covers the whole
  build. A checker stops at the first declaration that it rejects. Thus the rejection applies to
  each theorem judged on the site, also one whose proof does not use the rejected declaration.

: Not accepted: the two kernel checkers disagree on this build

  One checker accepted the build, and the other rejected it. That counts as a rejection. The card
  tells which checker accepted and which rejected, and it shows the message of the checker that
  rejected.

: Same Lean statement as the challenge; not checked by the kernel replay; it rests on an axiom …

  The three conditions are true as the compiled files report. But the theorem depends on an axiom
  outside the three standard axioms of Lean, which the verdict names. The two checkers decline an
  export that uses such an axiom. Thus the theorem is not exported and not checked, and it is not
  shown as proved. This is also true when the challenge permits the axiom. The replay still checks
  the other parts of the project.

: Same Lean statement as the challenge; no sorry; permitted axioms …

  The full text is one of these:

  * "Same Lean statement as the challenge; no sorry; permitted axioms: as the compiled files
    report, with no verdict of a kernel replay", when a replay started and was stopped (at a limit
    of time or memory, or on an error)
  * "…, not replayed by a kernel", when there was no replay. Possible reasons: the Lean of the
    project includes no `con-leche` or `con-ron`, or the export is over its size limit. Or the
    replay is set to off, the site was built without a replay, or the replay did not cover the
    theorem.

  The line under the verdict gives the reason.

: Not a theorem in the challenge

  The challenge declares a judged name as a definition. Only a theorem is judged as proved.

: Same Lean statement as the challenge; the proof uses sorry

  The statement is the same, but the proof is not complete.

: Same Lean statement as the challenge; the proof rests on an axiom …

  The statement is the same and there is no `sorry`, but the proof uses an axiom that is not
  permitted. The verdict names the axiom.

: Lean statement differs from the challenge

  The theorem of the solution, or a definition of the challenge that its type uses, is not
  declared in the same way. The card names the first declaration that is different.

: Not in the solution

  The solution declares no theorem with that name.

The page lists the definitions that the challenge introduces under the theorems. It marks each as
the same or not. When IDEiL cannot make a comparison, the card gives the reason and lists the
theorems without a verdict. The reasons are these:

* The challenge was not compiled, or was compiled from a different source.
* A module that the proof uses changed after the build, or it is not known if the build matches
  it. This module is the solution module, or a module of the project that the challenge or the
  solution imports, directly or not: "Not compared: a module the proof uses changed since the build
  (Demo.Basic in Demo/Basic.lean); build it again after an edit."
* The environment of the site does not have the solution.
* `comparator.json` is not valid.
* The compiled modules were not loaded for the replay. For example, the compiled file of a module is
  in two folders of the search path. Or a replay stopped at a limit before it loaded them.

Each band judges its own challenge. One challenge can be proved while a different challenge is not
compared.

Under the cards, the page tells you what the comparison is.

 "Compared by this site's generator from
the compiled modules of this build, which it does not rebuild in a sandbox as lake comparator does.
The comparison runs no kernel: a verdict says "proved" only when a kernel replay accepted the
theorem with everything it depends on."

The band *Kernel replay* below the headline gives these items:

* The result of the replay. Next to a source that changed after the build, or that is not known to
  match it, the result is "Accepted for the compiled build, not for the sources shown: …". It has
  the mark ◌, no check mark, and it is not in the success color.
* The answer of each checker (`con-leche` and `con-ron`), each with its Lean version and the first
  digits of the SHA-256 of its program file.
* The message of a checker that rejected the build.
* How many constants were checked and where they come from (the project, each dependency, the
  library of Lean itself).
* The declarations checked, the declarations left out with the reason, and the declarations that
  depend on an axiom and thus were not checked.
* What a replay accepts on trust.

A replay accepts these items on trust:

* the export, which the generator writes from the modules that it loaded
* `con-leche`, a checker written in Lean, with the Lean compiler and runtime that it is built with
* `con-ron`, a checker written in Rust, with the Rust compiler and the memory allocator that it is
  built with
* the elaborator of Lean, for the step from the source to the compiled module.

The two checkers come with the Lean of the project. `con-ron` is a second implementation of the
design of `con-leche`. Thus the pair protects against a fault of one implementation or its tools,
but not against a flaw of the shared design.

The replay runs during the generation of the site, at a low priority. One process loads the compiled
modules. It writes the declarations, with all that they depend on, to a file. Then each checker
checks that file, from its own built-in prelude.

The replay accepts only when the two checkers accept. Together they have a time limit. Each checker
has a memory limit (a quarter of the memory of the Mac), and the file has a size limit. If a replay
stops at a limit, the site tells you this, with the limit. It never says "proved".

A project that uses a large part of Mathlib has tens of thousands of constants to check. For
Rokicki's constant (59,220 constants), the checkers took 14 s and 17 s on an M2 Ultra. The worker
that loads and exports took about half a minute. The replay does not check an unchanged project two
times. The file is written again. When it is byte for byte the file that the two checkers accepted
before, the checkers do not run, and the page tells you this.

IDEiL passes no checker setting from its own environment to the generator. Thus the environment that
IDEiL started with cannot select the programs whose acceptance a site reports. While IDEiL generates
a site from code, the message line tells what the replay does.

Build: Cancel stops the generation with its replay. For a site that IDEiL generates from code, IDEiL
keeps the record of accepted checks with the generated site. For a blueprint that IDEiL builds, it
keeps the record in the cache of IDEiL itself. It never keeps the record in the project, because
then a project can bring a record with it.

`lake comparator` builds the project from its sources in a sandbox. Run it before you rely on a
result. Neither tool compares the Lean statement with the theorem of a paper. A reader must do that
({ref "marks"}[What IDEiL's Marks Mean and Do Not Mean]).

A project gets a band for each challenge that it has in the one layout that the generator accepts.
Each challenge is a folder `Comparator/<Name>/` with three files: `Challenge.lean`, `Solution.lean`
and `comparator.json`. The modules are `Comparator.<Name>.Challenge` and
`Comparator.<Name>.Solution`.

The chapter "Comparator challenges" of the manual of the fork gives the rules of the layout. The
rules are about the name of a challenge, the files and the fields of `comparator.json`. The
generator checks these rules before it builds anything, and refuses a project that breaks one. IDEiL
does not parse `comparator.json` itself.

The generator refuses a project in the single-challenge layout (`Comparator/Challenge.lean`,
`Comparator/Solution.lean` and a `comparator.json` at the root). The message line of IDEiL then
names rule L1 and the palette command {cmd}[Blueprint: Migrate Comparator Layout…]. That command
runs the migration of the generator itself (`lake exe vbp comparator-migrate --name Main`) in two
steps:

1. Its dry run, which changes nothing. A dialog shows its list of moves, with
   `[Move Files] [Cancel]` and Cancel selected.
2. Only after *Move Files*, the moves themselves. They put the challenge into `Comparator/Main/`.
   They put the new module names into the Lean files and the `lakefile.toml` of the project. You
   must change a {file}`lakefile.lean` yourself.

IDEiL moves nothing in a project without that confirmation. The command is off in restricted mode.

A project gets its bands when it has these three things:

* The challenge folders, in that layout.
* A library of its own for each challenge in the lakefile. Nothing imports the challenge (it
  declares the same names as the solution), so no other target builds it. `lake exe vbp build`
  builds it before the site, and thus each blueprint build in IDEiL builds it.
* An import of the solution in the blueprint, so that the environment that the site is generated
  from has its declarations. A chapter that presents the main theorem can import it. The
  generator reads the challenge from its compiled module, without an import.

For example, the Rokicki project has one challenge in `Comparator/Main/`, with these libraries in
its `lakefile.toml`. Its band shows `rho_irrational`, *Lean statement proved*, on the three standard
axioms:

```
[[lean_lib]]
name = "Comparator"
roots = ["Comparator.Main.Solution"]

[[lean_lib]]
name = "ComparatorChallenge"
roots = ["Comparator.Main.Challenge"]
```

Next to Project Stats, the site has a *Comparator* page, which is an index of the challenges. It
also has one page for each challenge (`Comparator/<Name>/`) with these items:

* the band exactly as Project Stats shows it
* the two files in full, and its `comparator.json`
* links to Project Stats and to the neighbourhood of the challenge in the graph
* a section "What this means" and the repository links.

These pages come from the same statistics as Project Stats. A "proved" about a challenge is only
ever the page of the site itself. IDEiL calculates no verdict of its own.

## Turning the Page Off or Moving It
%%%
tag := "blueprint-stats-off"
%%%

If a project does not want the page, it passes `(statsPage := false)` to `blueprintMain` or
`blueprintMainWithPreviewData` in its generator file (`BlueprintMain.lean` or `VbpMain.lean`). The
next build leaves the page out of the site and out of its table of contents. The generator also
accepts the flag `--no-stats-page`, and `lake exe vbp build --no-stats-page` passes it on. The
builds of IDEiL do not add the flag.

Thus, for these builds, use the option in the generator file. To put the page in a different part of
the document, write `{blueprint_stats}` at that position. The generator then does not add a second
page. TeX and PDF output never has the page.

## No Version-Control Data
%%%
tag := "blueprint-stats-nogit"
%%%

The page has no git data at all: no commits, contributors, dates or activity. Its paths are
relative to the root of the project. Thus two builds of the same files give the same page. The
builds of IDEiL depend on this. They run `vbp build --reproducible`, which also leaves the build
time and the git metadata out of the other pages of the site. The revisions in the identity come
from {file}`lake-manifest.json`, a file of the project, not from git.

## When the Numbers Change
%%%
tag := "blueprint-stats-fresh"
%%%

The page shows the project as it was at the last build. Each time the generator runs, it reads the
README, the license file and the Lean files on disk. Thus a rebuild uses the edits to them, also
when no Lean module imports them. When the site has the page, the freshness check of IDEiL
({ref "blueprint-freshness"}[Keeping the Blueprint Fresh]) also counts these files. After an edit to
one of these files, the site is *stale* and the status item names `Project Stats`:

* the README or the license
* a `comparator.json` or a file under `Comparator/`
* a Lean file that nothing imports.

# Blueprints from Code
%%%
tag := "blueprint-from-code"
%%%

A project without a blueprint still has its declarations and their dependencies.
{cmd}[Blueprint: Extract from Code] reads them from the build of the project. It reads each theorem,
definition, structure, class and instance of the modules of the project itself. For each, it reads
these items:

* its signature and docstring
* if it is proved, has a `sorry`, depends on a `sorry` or uses other axioms
* which declarations of the project it uses.

The message line then gives the counts, for example
`Auto-blueprint: 805 declarations, 3679 dependencies in 47 modules`. It also tells you when some
modules of the project are not built yet.

- The command writes nothing into the project and builds nothing. Build the project first
  ({cmd}[Lean: Build Project (lake build)]). The command lists modules without build output as not
  built.
- To read the build, the command loads the modules of the project, which runs the code of the
  project. Thus it works only in a folder that you trust ({ref "workspace-trust"}[Workspace Trust]).
  In restricted mode, the command opens the trust prompt instead, and runs after you select *Trust*.
- For a project on a different Lean version, the command uses the `lean` of that version, which
  must be installed (through elan).
- IDEiL keeps the data in the cache folder ({ref "caches"}[Caches]), with one file for each module.
  Thus a second run reads only the modules that were built again after the first run.
- *Proved* needs a build that is up to date. The command asks Lake about the build, in the project
  and in its packages. If you edited a file and did not build it, the declarations that rest on it
  have no status *proved*. This also applies to a package that the project takes from a folder
  (`path = "…"`). The message line names the modules and the command to use, for example
  `lake build My.Module`.

## A Site for Any Project
%%%
tag := "blueprint-generated-site"
%%%

In a project without a Verso blueprint, {cmd}[Blueprint: Open] opens a blueprint site generated
from the build of the project. The site shows the declarations above, drawn by the verso-blueprint
generator. The first time, the command reads the build and generates the site. The message line
tells you this. While the kernel replay of the generator runs, the message line tells what the
replay does. Later, the command shows the site immediately.

After the generation, the message line ends with the outcome of the replay. Some sources changed
after the build, or are not known to match it. For such a source, the message line gives an
acceptance in the words of the site: "both checkers accepted the compiled build (N constants), not
the sources". It never gives a bare acceptance.

If the message does not fit (a narrow terminal, a short window), it shows "Blueprint generated;
kernel replay: sources changed since the build — only the compiled build was accepted (N
constants)", with the qualification first. {cmd}[Notifications: Show Recent Messages] shows the full
message. {cmd}[Build: Cancel] stops a running generation with its replay. {cmd}[Blueprint: Open Site
Generated from Code] opens the generated site in all projects, also in a project with a Verso
blueprint.

- *Home* tells what the site covers and lists the modules that are not built yet.
- There is one chapter for each module. It starts with the docstrings of the module. IDEiL shows
  HTML-like text in them as written. It typesets `$…$`, `$$…$$` and the `` $`…` `` and
  `` $$`…` `` of Verso.
- There is one node for each declaration. Theorems are theorems, and all other declarations are
  definitions. Nothing has a number. The title of a node is its kind and the name of its
  declaration (`Theorem Project.main_theorem`). A number such as "Theorem 2.28" can be mistaken
  for the number of a result in the paper of the project.
- Each node shows its Lean side: the signature, the docstring (as Markdown), and the source
  (folded). The source is highlighted, with a hover on each constant (its signature and docstring).
  The node also shows a *Neighbourhood* link, its status mark, and where the declaration is defined.
  When the project is a GitHub checkout, that place is a link to GitHub. The status mark tells if
  its Lean code has no `sorry` ({ref "marks-site"}[On a Generated Site]). Local variables have no
  hover, and there are no tactic states, because these need a new elaboration of the file.
- The project can have an *informal statement* for a declaration. The site then shows it next to its
  Lean side, as on a written blueprint. It shows it in its card and in the node view of the graph.
  Its formulas are typeset, its proof is below it, and its title is bold. IDEiL takes it from the
  first place that has one, in this order:
  1. a built Verso blueprint of the project
  2. the TeX of a leanblueprint folder: the environment whose `\lean{…}` names the declaration.
     Each formula uses the `\newcommand` macros of the folder.
  3. a LeanArchitect `@[blueprint (statement := /-- … -/)]` attribute on the declaration
  4. a docstring with math (`$…$`).
- Under the statement, a label names that source (for example "From the docstring"). A statement
  that the author wrote in a Verso blueprint has no label. Nothing compares the informal statement
  with the Lean statement. A
  declaration without an informal statement shows Lean at full width. After the generation, the
  message line counts the statements for each source.
- The generator typesets the formulas of the informal statement when it builds the site. It leaves
  a formula that it does not accept to the KaTeX script of the page. The docstring of a declaration
  in the formal column of the node view stays as TeX for the KaTeX script of the site. This script
  renders it in the page from the folder of the site, and nothing is downloaded from other places.
  Thus a theorem whose docstring is also its informal statement shows its formulas two times in the
  node view. The site shows the text of the project as text. HTML in it does not run, and links go
  only to web and mail addresses.
- *Dependency Graph*: the nodes in one box for each module, colored as on all blueprints, laid out
  and drawn when the site is generated ({ref "blueprint-navigation"}[From the dependency graph]). A
  click opens the node view, with the declarations that it uses and that use it, and the axioms that
  it depends on. With more than 300 declarations, the graph opens on the module view.
  *Neighbourhood* is in the node view and on the card of each declaration. It shows only the
  declaration, what it uses and what uses it, at one to three hops (the *Hops* list).
- The search box finds declarations by name, modules by name, and words of the docstrings.
- *Blueprint Summary* and *Project Stats* ({ref "blueprint-stats"}[Project Stats]), as on a Verso
  blueprint.
- A project with Comparator challenges gets a headline band for each, compared as on a Verso
  blueprint. The generation then takes longer, because the generator loads the solutions from the
  build. Before it generates, IDEiL runs the layout check of the generator on the Comparator files
  of the project. A project that does not obey the layout stops there. The message line names the
  first rule that it breaks and how many problems there are. The lines of the generator are in the
  Build panel. For the single-challenge layout, it names rule L1 and the migration command of the
  fork as text. A written Verso blueprint whose `vbp build` the generator refuses for the same
  reason gets the same message line.
- Then IDEiL builds each challenge module (`lake build` of `Comparator.<Name>.Challenge`). Thus a
  band always compares a challenge built from its current source. When no challenge builds, no band
  is compared. Each band then says "Not compared: the challenge module has not been built
  (<module>: <why>).", and the message line after the generation ends with "; the headline was not
  compared (…)". When some challenges build, each challenge is compared, and the generator holds
  each to its source. A challenge that did not build shows "not compared" on its own band, and the
  message line says "not built, so not compared on its band: …". Without a challenge, there is no
  band. When the comparison cannot be made, the band gives the reason.
- The site leaves the challenge modules out of its chapters and counts, because their `sorry`s are
  there by design. It counts their solutions. The front page lists each challenge module as
  skipped, "a Comparator challenge, sorry by design".
- The `lean:` links open the declaration in the editor. The `Lean` button of the toolbar lists the
  declarations of the page (read again each time that the site is built again).
  {cmd}[Blueprint: Reveal in Blueprint] goes from the cursor to the node.

The site follows the build. When a Lake build ends while the site is shown, IDEiL checks the site. A
module can be built again. Or the README, the license, or a Lean file that the Project Stats page
counts can change. Then these things occur:

* The page gets the *out of date* banner.
* IDEiL generates the site again from the changed modules.
* The open pages reload where they were.

The site is also out of date in these cases:

* You save a source file or a Lake file of the project, or of a package that the project takes from
  a folder (`path = "…"`). A site made before the next build shows no check mark on what rests on
  that file. *Home* then lists the modules to build.
* A file that its informal statements were read from changes. This can be a leanblueprint TeX
  file, as soon as you save it. It can also be the manifest, the HTML cache or the front page of a
  Verso blueprint.
* While the site is shown, IDEiL checks a saved file of the project that is not a Lean file two
  seconds after the last save. Examples are a TeX statement, the README and the license. IDEiL
  also checks the Comparator challenges of the project in this way, because no build of the
  default targets builds them again.
* The generator changes (an update of the app, or the VersoBlueprint of the project built again).

The banner then says "the informal statements' source changed: <file>" or "the site generator
changed". A stale site opened with {cmd}[Blueprint: Open] shows the regenerating banner on its
pages. The exception is a site that a different generator wrote, or a site without a record of its
generation. Its words and marks can obey the rules of a different generator for *proved*. Thus
IDEiL does not show it until it generates it again. The answer of a check generates the site again
in the background only while the site is shown.

{cmd}[Blueprint: Build] generates the site again from the changed modules. {cmd}[Blueprint: Rebuild
(force)] generates it from all modules. {cmd}[Blueprint: Build and Serve] serves it, and generates
it first if there is none.

Two generations of one project never run at the same time. The second waits for the first. A Rebuild
(force) during a generation says "Blueprint: Rebuild (force) runs once the running generation ends".
It then runs forced, also when the running generation failed.

A generation can find a different generation of the same site that runs, in this window or in a
different IDEiL. It then shows "Blueprint: waiting for another generation of this site (process N
(program)); Build: Cancel stops waiting" and starts when the other generation ends. {cmd}[Build:
Cancel] ({menu}[Lean ▸ Cancel Build]) stops the wait ("Blueprint: stopped waiting for the other
generation; this site was not generated").

A generation ended by a kill, a crash or a quit never blocks the next one. `ideil-engine
--code-site` prints the same wait on its error output. A folder can be a path package of a Lake
workspace, such as a library of a project kept in its own folder. Such a folder shows the generated
site of the workspace.

A project with a LaTeX blueprint (leanblueprint) gets the same generated site. Its Blueprint
commands first say `This project has a LaTeX blueprint (leanblueprint); IDEiL does not build it`,
and no `lake exe vbp` runs. In a restricted folder, the trust prompt comes first and says the same.

IDEiL writes nothing into the project. The site is in the cache folder ({ref "caches"}[Caches]),
next to the declarations that it was drawn from. The generation reads the build of the project,
which runs the code of the project. Thus, like the site of a Verso blueprint, IDEiL generates and
shows it only in a folder that you trust ({ref "workspace-trust"}[Workspace Trust]). In restricted
mode, {cmd}[Blueprint: Open] opens the trust prompt first.

The generator is the `vbp` of the verso-blueprint fork (its `code-site` command), and the app
includes one. IDEiL uses the first of these generators that it finds:

1. the generator that {env}`IDEIL_BLUEPRINT_GENERATOR` names
2. its own generator
3. the VersoBlueprint build of the project itself.

Without a generator, the message line tells you this. The generator of the app runs on the Lean
toolchain that IDEiL itself uses (4.36.0). It runs after the runtime of that toolchain passed the
check that the engine worker makes. If it does not pass, the message line tells what is wrong.

The generator lays out and draws the dependency graph itself, so you install nothing else for it.
Each generation writes the site into an empty folder, which then replaces the earlier folder. Thus
nothing of an earlier site stays in it. For example, a page of a module that is gone, or a drawing
of a graph that changed, does not stay.


## Creating a Blueprint from Code
%%%
tag := "blueprint-create-from-code"
%%%

{cmd}[Blueprint: Create from Code] makes the generated site into your own Verso blueprint, which
you can then continue by hand. It writes a new folder `blueprint/` next to the library of the
project. If that name is in use, a dialog asks if it can use `blueprint-2/` instead. Cancel writes
nothing, and the command never replaces anything that exists. The folder has these parts:

- One chapter for each module and one node for each declaration. The Lean side of a node is linked
  (`(lean := …)`), with the declarations that its statement and proof use (`(uses := …)`).
- The text of a node is the informal statement that the generated site found, or else the
  docstring, or else nothing. A node without text stays empty for you to write. Until then, the new
  site counts it as a node without an informal statement ("Informal statements: 19 of 51 nodes have
  one"). Each theorem gets a proof block, with the proof that the site found or "Proof to be
  written.".
- The dependency graph and the summary pages. The command leaves out private declarations. It also
  leaves out a module whose name cannot be written in an `import` line. The README of the folder
  lists such a module.
- Its own Lake package. `lakefile.toml` names the project as a dependency by path. It also names the
  verso-blueprint, verso and subverso forks at the revisions that the generator of IDEiL is built
  from. {file}`lake-manifest.json` takes the dependencies of the project itself (Mathlib and the
  others) from where the project keeps them. Thus a build of the blueprint uses the build of the
  project.
- `BlueprintMain.lean`, which `lake exe vbp build` runs.

The lakefile names the folder of the project as the project that the site reports on
(`weak.verso.blueprint.projectRoot = ".."`). Thus the Project Stats page of the new site shows the
license, sources and Comparator headline of the project, not those of the blueprint folder. If the
project brings its own older VersoBlueprint, that VersoBlueprint ignores the option, and the page
reports on the blueprint folder.

The command writes the text of the project (names, docstrings, statements, TeX) as text. This text
cannot change the structure of the generated files. When the folder is written, its
`BlueprintMain.lean` opens. The Blueprint commands act on the open folder. Thus, to build the new
blueprint, open the new folder ({menu}[File ▸ Open Folder…]). {cmd}[Blueprint: Build] there builds
the new blueprint.

The first build downloads the forks, unless the project already has them. {cmd}[Blueprint: Open]
opens it. The command changes nothing outside the new folder. To undo the command, delete the
folder. The command needs the generated site ({cmd}[Blueprint: Open Site Generated from Code] first)
and a folder that you trust ({ref "workspace-trust"}[Workspace Trust]). `ideil-engine
--create-blueprint DIR [--folder NAME]` does the same from a terminal.

# Web Tabs
%%%
tag := "web-tabs"
%%%

A web tab holds a web page in the app. The page can be a blueprint, this manual
({menu}[Help ▸ Documentation]), a documentation page ({cmd}[Go: Open Documentation]), or an
address that you give to {cmd}[View: Open URL in Web View…]. A path opens as a local file, and a
bare host name gets `https://`.

On the pages of IDEiL itself (this manual, the bundled books, a blueprint, a site generated from
code), the row above the page is slim. It has `◀` `▶` `⟳` on the left and *Lean* on the right, with
no address and no breadcrumbs. *Open in Browser* and *Detach* are then in the {menu}[View] menu
({menu}[Open Web Page in Browser], {menu}[Move Web Page to New Window]), in the palette and in the
right-click menu of the tab. All other pages, and a page of IDEiL's own sites that did not load,
have the full toolbar with the address. Thus you always see where a page from outside comes from.
The full toolbar has these parts:

: `◀` `▶` `⟳`

  Back, forward (dimmed when there is no history) and reload.

: The address

  Where the page is. A page of the sites of IDEiL itself can show the full toolbar when it did not
  load. Such a page shows only its path in the site: `/` for the first page, `/Chapter-One/`,
  `/Dependency-Graph/#node=…`. Its escapes are decoded (`/It's ü dir/`, not
  `/It%27s%20%C3%BC%20dir/`). The query after `?` stays as it is.

  A part that decodes to an invisible control character, or to a character that reverses the
  direction of the text, also stays as it is. The messages (*Opening …*, *Cannot load …*, *Blueprint
  served at /*) name these pages in the same way. All other pages show their whole address
  (`https://…`, `file:///…`). After a failed load, the address has a warning sign, and reload tries
  again. *Open in Browser* always uses the full address of the page.

: Lean

  Opens the Lean declaration that the blueprint page documents. This is the node that the address
  points to (after {cmd}[Blueprint: Reveal in Blueprint] or a link to a node), or else the nodes of
  the page. One declaration opens immediately.

  A pick lists more than one, and {kbd}[Enter] opens the selected one. Some pages document no
  declaration: the dependency graph, the index, a page of a different site. On such a page, the
  button is dimmed and its tooltip tells you this. The Lean link of each node also opens its
  declaration.

: Open in Browser

  Opens the page in your web browser ({cmd}[View: Open Web Page in Browser], also on the menu of
  the tab).

: ⧉ Detach

  Moves the page into its own window ({cmd}[View: Move Web Page to New Window]). The page keeps its
  state. The {menu}[Dock] button of the window ({cmd}[View: Dock Web Page]) puts it back into the
  focused editor group. When you close the window, the tab closes.

A link to a different site opens in your web browser, so the tab stays on its pages. The same is
true for a script or a refresh of a page that goes to a different site. It is also true for a page
that asks for a new window. The `lean:` links of a page and its links to other sites act only when
you click them.

IDEiL acts on such a link only immediately after you press in that page, one link for each press.
From one tab, it opens at most three pages of other sites in ten seconds. After that, a message says
that it ignored the remaining links. The script of a page cannot open your browser or move the
editor itself.

What a link can do depends on where its page comes from:

- *Open in Scratchpad* acts only on the pages of the books that come with IDEiL
  ({ref "scratchpad"}[The Scratchpad]).
- `lean:` links open a declaration or a source file. They act on the pages of IDEiL itself: this
  manual, the bundled books, a blueprint site and a site generated from code.
- On all other pages, an internet page or a local file, neither link acts, and the message tells you
  this: "Only IDEiL's own pages (its manual and books, a blueprint site) can open files: this page's
  link was ignored".

IDEiL opens only `http`, `https` and `mailto` addresses outside IDEiL. It refuses all other
addresses ("Not opened: a vnc: address (only http, https and mailto addresses are opened outside
IDEiL)"). A pressed `mailto:` link, also one with a target, opens in your mail application
("Opening mailto:… in the browser"), and the tab shows its page again. A `mailto:` navigation of a
page script without a press does nothing. If a page tries to load a different kind of address in
the tab, IDEiL refuses it, and the tab shows its page again ("The page tried to load a data: address
in the tab; only http and https pages load there"). IDEiL does this after the load starts: when the
load starts, when the first content of the page arrives, or at the latest when the load ends. Thus
the other page can show for a moment, and its scripts can run in that moment. The title of the
other page does not become the title of the tab.

The pages that IDEiL serves itself (this manual, the books, blueprint sites) run only their own
scripts. These are the scripts in their files and the inline scripts of the head of a page. An
inline script in a different part of the page runs only when its text is that of one of those
scripts. IDEiL follows a redirect of the address that you opened. A local file can link to other
local files. What IDEiL opens outside itself ({menu}[Open in Browser], a link to a different site,
a mail link) is only an `http`, `https` or `mailto` address.

When the page has the focus, {kbd}[Cmd-C], {kbd}[Cmd-V], {kbd}[Cmd-A] and {kbd}[Cmd-F] (find in
the page) work on the page. {kbd}[Cmd-W], {kbd}[Cmd-Q] and the other menu keys still go to IDEiL.
{cmd}[View: Close Web View] (or {kbd}[Cmd-W]) closes the tab.

You can show two web tabs side by side in the two editor groups. Pages follow the light or dark
appearance of the app where they can, as this manual and blueprints do.
