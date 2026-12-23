# The figure audit in a release

A release runs PILean's audit program (`pilean-audit`) itself, in its trusted phase, on the compiled
files of the build that it ships, and compares the audit's result with the commit's records, with the
site's manifest of figures and with the pages of the bundled manual. A release whose audit fails or cannot
run is not assembled. This note states what each part does and why.

Read at: PILean `08e06cebe3dbce66e53e7d205e71c0ab8a106ba8` (the revision that IDEiL's manifests pin;
https://github.com/eric-vergo/PILean), LeAnTeX `dc3e47008bddeac29c3dcaf9d9ecf6baccf9189f`; Lean 4.36.0; macOS
on an M2 Ultra.

## The parts

- `scripts/release-data.py figures`: the comparison of an audit's output with the records, the manifest and
  the pages ("The comparison" below), and of every style sheet, script, font and load of the site with the
  record `scripts/site-assets.txt` of the trusted base (`docs/design/release-site-assets.md`).
- `scripts/release-data.py audit-libs`: the folders of compiled files that the audit reads, put together
  from a sealed build and from the take of phase A's copies ("The folders" below).
- `scripts/release-data.py mark-audited`: the lead and the text of a label that the release's audit gave,
  written into the figures' own pages ("The label of a release" below).
- `scripts/sealed-build.sh`: the audit program built in the sealed directory, its identity in `SEAL`, and
  the run (`figure-audit`); `scripts/release-build.sh`: the step of phase C ("The build step" below).
- `scripts/release-data.py standing-words`, run by `scripts/docs-build.sh`: the words that the comparison
  requires are those that the pinned PILean prints (`pilean-info --standing-words`).
- Their plants: `release-data.py selftest` (`figures_selftest`) and `tests/build/release_figures.sh` on the
  fixture `tests/fixtures/release-figures`.

The gates and the manual's build outside a release run the audit too (`scripts/docs-build.sh`); in the
sandbox of phase A, where the audit cannot start, that build compares the site's manifest and the pages with
the tracked record `manual/figure-audit.txt` (`--audit-record-in-sandbox`). A wrong record stops a release:
its own audit's lines must equal the record.

## The pinned layout

`scripts/release-data.py` holds one value, `AUDIT_LAYOUT`: the layout of figure records that the audit of
the pinned PILean names in its first line (`…and the version of Lean; it reads figure records of layout 2`).
The comparison requires that first line: an output whose first line names no layout, or another one, fails
(PILean's document says that an audit whose first line names no layout establishes nothing). With the value
`None`, for a PILean whose audit names none, `figures` reads no file and ends with status 3, so no output can
pass. `tests/build/release_figures.sh` and `figures_selftest` hold both states.

## The comparison (`figures`)

```
/usr/bin/python3 -I -S scripts/release-data.py figures AUDIT-OUT --exit N --stderr FILE --identity ID \
    --record manual/figure-audit.txt --statements manual/figure-statements.txt --site SITE [--pilean REVISION]
```

`AUDIT-OUT` is the audit's standard output, `N` the exit status of its program, `FILE` its standard error,
`ID` the audit's identity as the sealed build records it (64 hexadecimal digits), `SITE` the manual's
`html-multi` folder. With `--pilean`, the pages are those that a release marked ("The label of a release"),
and `REVISION` is the audit's PILean. The command reads no environment variable and starts no process.

**The audit's output is hostile text.** It comes from a process that read phase A's compiled files, and
the audit's own document says that a crafted file can take control of that process. The command reads at
most 64 MiB, requires UTF-8 and a last line feed, and reads every line by the audit's grammar
(`PILean/Trust/AuditOutput.lean`): a tag of the audit's tag list with its indentation, `:`, and a body of
printable ASCII (and the two curly quotation marks of the audit's fixed words) outside quoted fields, with
quoted fields that end and hold only the audit's escapes. A line of another form fails; no line is
skipped. A tag counts only at the start of a line and a name only inside its quotation marks, so the text
of a statement or of a name cannot stand for a line. A figure's or a theorem's name must be a plain Lean
name (letters, digits, `_`, `.`, `'`); a name that the audit writes with an escape fails the comparison.
The numbers of the summary have no leading zero. No pattern that reads this text repeats a repeated part,
so the time to read it grows with its length and no faster; the plant "a quoted field that does not end"
holds that for the quoted fields.

**The audit ran** only when all of this holds (else status 3, "the audit did not run"):

- there is one line `leantex`, after the line `pilean`: the LeAnTeX of the audit, which PILean trusts as
  its typesetter;
- the standard error is empty; the exit status is 0 or 1;
- the first line, and no other, is the audit's first line, with the sealed identity and the pinned layout;
- the last line, and no other, is a summary; each of its counts is the number of lines of that tag above
  it, `subset` and `self-check` say whether a line `not audited` and a line `self-check` are there, and
  its exit code is the one that its counts give and the program's exit status;
- there is no line `refused` (exit code 2); there is one line `confined`, one line `probes` (what the
  sandbox denied when the confined process tried it) and no line `unconfined`; there is no line `trusted`,
  no line `trusted libraries` and no line `nothing established`; the run is a self-check (`--self-check`:
  the PILean is the one that the commit pins, and the kept output must say so in PILean's words);
- the audit classified a figure; every line `figure` has a standing of the list `linked`,
  `linked-floating`, `partial`, `conditional`, `illustration`, compared as a whole word (another word fails: a later PILean's new standing is added to the list
  with the pin move), no trusted library, and theorems exactly when its standing rests on one; no figure
  has two lines `figure` or two lines `ok`; a line `ok` has the standing of the line `figure` above it;
  a line `established` is that of the line `ok` above it, and a line `axioms` that of a theorem of that
  figure;
- with exit status 0: every figure has its line `ok`, every figure with a theorem its line `established`,
  every theorem its line `axioms`, and the one line `kernel` gives the number of the lines `established`.

**Every figure has its label** only when all of this holds (else status 1, "a figure failed"):

- the audit ended with 0 (with 1, each line `not established`, `difference`, `not registered`, `not
  listed`, `not classified` is a problem), and no line `axioms` names an axiom other than `propext`,
  `Classical.choice`, `Quot.sound`;
- (a) the commit's record: the figures of the `ok` lines are those of `manual/figure-audit.txt`, each with
  the same standing; the figures with a theorem are those of `manual/figure-statements.txt`, each with the
  same theorems (the record's hashes of statements are not read: the audit prints no hash);
- (b) the site's manifest of figures (`-verso-data/pilean-figures/manifest.json`): the same figures, each
  with the same standing and the same theorems. No object of the manifest has a key twice: PILean's reader
  keeps the first value of a key and Python's the last, so a manifest with two standings for one entry
  would be two manifests;
- (c) the figure blocks on the pages: the figure that a block names has a line `ok`; a block with a theorem
  item has that figure's standing as its label and names one of that figure's theorems; every block of the
  chapter Figures of Proved Statements is `linked`, no figure has two blocks there, the chapter has a
  block, and it has one sentence "All N pictures of this chapter", whose N is the number of its figures;
- (d) each figure's own page `Figures/<figure>/index.html`: its element's `data-pilean-standing` and
  `data-pilean-theorems`, and the standing and the theorems that its section Standing shows in words, are
  those of the audit's line `figure`; every figure of the audit has that page, and no other page has such
  an element or such a section;
- (e) the list of figures (the page Figures): every entry shows, for its figure, the audit's standing and
  theorems.

A figure need not have a block on a page or an entry of the list: the renderer gives every figure its own
page, and a page shows a figure only where an author puts it. So a figure that no page shows passes.

A record that is missing, empty or of another form, or that is a symbolic link or a FIFO (the files are
opened without following a link and without waiting); a manifest that is missing, lists no file or records
two standings for one figure; a page that is not UTF-8; a file of the site longer than 32 MiB; more than
100,000 forms; and a site that is not a tree of regular files and folders with plain names end with
status 3 and "the audit's result could not be compared". Nothing is vacuous: zero figures, on any side, is
a failure.

**The pages are hostile HTML, and the comparison reads exact forms.** PILean's renderer shows a figure's
label in three places, each in one form: the source line of a figure block, a figure's own page, and an
entry of the list of figures. The comparison finds each form by its first text and then requires it whole,
character for character, with the values that the audit gives:

- *A figure block.* The opening tag `<figure [id="…"] class="pilean-figure[ pilean-figure-has-dark]"
  data-lean-decl="NAME">`; then a free part (the picture and the caption's text); then the source line,
  from `<span class="pilean-figure-source">` to `</figcaption></figure>`: one Source item whose name is
  the tag's `NAME`, the fingerprint, at most one theorem item whose key has the label's class and the
  label's words as PILean defines them (`PILean.Trust.linkedLabel` and the others), and the link to the
  figure's own page. In the free part every `<` starts a plain tag (small letters, attributes in double
  quotation marks) of the elements `div`, `img`, `figcaption`, `span`, `p`, `code`, `a`, `em`, `strong`,
  `i`, `b`, `sub`, `sup`, `br`, `kbd`, `q`, without the attributes `hidden`, `style`, `srcdoc` and without
  an event handler. So a block holds no comment, no second Source item, no other figure and no end of one
  in another spelling, no frame of another document, and no element that hides or folds what follows.
- *A figure's own page.* The element `<div class="pilean-figure-page…" data-pilean-page="NAME"
  data-pilean-standing="…" data-pilean-theorems[="…"] id="pilean-page-NAME">` and one section `<section
  class="pilean-page-standing pilean-standing-…" id="pilean-page-NAME-standing">` with the words "Claimed
  by the build:", the label's words and the theorems; the section shows what the attributes say.
- *An entry of the list of figures*, `<dl class="pilean-index-facts">` to `</dl>`: the Source name, the
  fingerprint, the files, the standing in the same words, the link to the figure's own page.

Everything else is refused where it could show a label with the renderer's look:

- The class of a label (`pilean-source-linked`, `-linked-floating`, `-partial`, `-conditional`, `-unchecked`), the classes of a
  source line (`pilean-figure-source`, `pilean-source-key`), the class of a visible standing
  (`pilean-standing-linked` and the others) and an attribute of an own page (`data-pilean-page`,
  `-standing`, `-theorems`) may stand only inside those forms: in any letter case, also when written with
  character references, also with references to references (they are read up to three times), and not
  after `.` or `[` (a selector of a style sheet).
- The rule holds for every file of the site, whatever its name: a page is a file whose name ends in
  `.html`, `.htm` or `.xhtml` in any letter case; any other file (`.svg`, `.xml`, `.txt`, a script, a data
  file) may hold none of these tokens, read as bytes and again without its NUL bytes (text in two-byte
  characters).
- A `figure` tag that names a class of the renderer and does not open a whole block; the attribute
  `srcdoc` anywhere on a page; a NUL character on a page; a numeric character reference of more than 8
  digits; a comment, other than the release's two identity markers, on a page that has one of the forms.

So none of these passes: a hidden or commented first Source item, a block whose opening tag stands in a
comment, an end tag in capitals, a document inside the page with a doubly written class, a tag that names
another figure than the Source item, a label in a file that is not a page; and the same for the visible
standing of an own page and of the list. The other side of the rule: a page whose
text names one of these classes (a chapter that describes the renderer), a caption with another element
than those above, and a figure block of another form of the renderer (an animation, an explorer) fail the
comparison; the manual has none of them, and a form that the manual comes to use is added here.

**The style sheets and the scripts.** What a reader sees of that markup is decided by the style sheets
and the scripts that a page loads, and phase A writes those too. The comparison does not evaluate them;
it requires that they are the bytes of a record of the trusted base, `scripts/site-assets.txt`, and that
a page has no other way to get a style or a script (`docs/design/release-site-assets.md` has the rules,
the alternatives and the attacks):

- every file of the site is a page, a file with the record's SHA-256 (a style sheet, a script, a font), a
  data file of the scripts in its form (the search index, the cross-references, the hovers' texts, the
  manifest of figures), or a picture or a text by its suffix; a file of another kind fails;
- every page is read as a sequence of plain tags with the elements and attributes of a fixed list; no
  page has an inline script or style; a tag with an event handler, a `<meta>` and a
  `<link>` that is no style sheet's is a tag of the record; there is one `<base>`, of the page's depth;
  the addresses of scripts, style sheets and pictures are files of the site; a link has no scheme but
  `https`, `http` and `ideil`, and without a scheme it stays in the site; `noscript` is the whole
  recorded element, in the body; the order of a page's loads is a line of the record for the page's path;
- every address in the data that a recorded script goes to or links (the cross-references, the search
  index) has the form of a path of the site and names a page of the site.

So none of these passes: a style sheet that hides a name; a new rule that gives another element the look
of a label; a script that builds or changes elements when the page is opened, in a file or in the page; a
`style` attribute; an inline handler; a frame, an object or an SVG in the page; content from a `data:`
address; a file of an unknown kind (a compressed or encoded document among them).

**The limit that remains.** The comparison holds this: every place where a page uses the renderer's own
markup for a label, in any file of the site, says what the audit gives; and the rules that give that
markup its look are the record's, with no rule added. It does not find: a fault of a recorded script that
turns allowed markup or data into something else; a label that a page says in plain words, in a picture
or with other classes of the recorded style sheets, and one that a text file of the site says; a whole
block that a page hides or covers with the record's own classes; a browser that does not read a page as
the HTML standard says; a page outside the site that a link leads to
(`docs/design/release-site-assets.md`, "The limit that remains", has each with its reason).
`tests/build/release_figures.sh` has the case that passes (a label in plain words), so the limit is
stated by a test and not only here; and the third line of a pass says it in every log.

**Time and memory.** Every file is read once, at most 32 MiB of it. Each form is tried only where its first
text stands, the patterns have bounded parts and no repeated part inside a repeated part, the search for a
block's opening tag starts after the block before it, the figures of the chapter are kept in a set, and of
the chapter's text only the sentence is kept. At most 200 problems and 100,000 forms are kept. The reading
of a page as tags goes once from its start to its end and stops at the first `<` that starts no plain tag;
a data file is read by the JSON reader of the standard library. So the time grows with the size of the
site and no faster; the self-test has pages that a reader without these properties does not finish
(400,000 starts of an own page's element, a reference of 8,000,000 digits, 400,000 figures in the
chapter, 400,000 starts of a tag that is not whole, a tag of long values that does not end, data nested
200,000 deep).

**The exact words.** Every line starts with `figures: `. No line says "proved", "verified" or "checked" of
a figure (`docs/proved/VOCABULARY.md`: a mark says what was looked at, by what, and nothing more); the
tests refuse those words in every line of every case, but in the chapter's name. A line of the audit that
is quoted keeps PILean's words.

Status 0, three lines; the third is printed on every pass, and the numbers are counted from the audit's
lines and from the forms found:

```
figures: by the audit's lines: 25 figures: 7 with a theorem, each given the label linked, with Lean's kernel accepting again what the label rests on; 18 illustrations, which have no theorem
figures: the audit's lines are those of manual/figure-audit.txt <SHA-256>, of the site's manifest of figures, and of the renderer's forms on the pages (25 blocks, 7 in Figures of Proved Statements, 25 figure pages, 25 entries of the list of figures, in 619 pages); the theorems' names are those that manual/figure-statements.txt names; every style sheet, script and font of the site, and the order in which each page loads them, is that of scripts/site-assets.txt <SHA-256>
figures: not looked at: the pictures and the text files of the site; the statements as the pages print them; the hashes of statements in manual/figure-statements.txt; PILean's rules; what the scripts of scripts/site-assets.txt do with the markup and the data of the pages; a label that a page says in plain words, in a picture or with other classes of the recorded style sheets; and a browser that does not read a page as the HTML standard says. A crafted compiled file of phase A can make the audit print a false line
```

The first line says whose statement it is (the audit's lines). The second gives no digest of
`manual/figure-statements.txt`: only its theorem names are compared, and a digest beside the word would
suggest that its hashes were. It gives the digest of `scripts/site-assets.txt`, every line of which is
compared.

Status 1, each problem on its own line (at most 40), then what failed: the number of figures, and apart
from it the number of problems that name no figure (a chapter's sentence, a form that is not whole):

```
figures: FAIL: "IdeilManual.Figures.Proofs.wheelFigure": the page Figures-of-Proved-Statements/The-Mouse-Wheel shows linked; the audit gives no ok line (not established: …)
figures: the audit does not give 1 figure the label that this build shows
```

```
figures: FAIL: the chapter Figures of Proved Statements shows 7 figures and says "All eight pictures of this chapter"
figures: the pages or the records have 1 problem; this build does not show what the audit gives
```

Status 3, the reason, then one of two last lines:

```
figures: FAIL: PILean's audit did not run to its summary (exit 2): refused: <the audit's first refusal, as it quoted it>
figures: the audit did not run; this build says nothing about the figures
```

```
figures: FAIL: the record manual/figure-audit.txt records no figure
figures: the audit's result could not be compared; this build says nothing about the figures
```

The command prints only what it read itself. The lines that name the PILean revision, the sealed file of
the audit program, the kept copy of the output and its digest belong to the release script's step ("The
words of the release's step").

## The label of a release (`mark-audited`)

PILean's renderer writes the lead "Claimed by the build:" in front of every label, because a page that a
build writes holds only that build's claim. In a release the audit ran after the pages were written, on
compiled files that the release chose. So, when the comparison has passed on the pages as the build wrote
them, the release writes PILean's words for this case (`PILean.Trust.auditedLead`,
`PILean.Trust.auditedText`) into the own page of each figure with a theorem: the lead

> Checked by the publisher's audit, if the build's compiled files are well formed:

in the place of "Claimed by the build:", and under the label, with the same weight, the text that names the
audit's identity and PILean's revision, the condition of a malformed compiled file, what the audit does not
check, and that a reader's own audit is the independent one. Then `figures --pilean` runs on the result, and
requires that form on those pages, and the build's form everywhere else. An illustration has no theorem and
keeps "Claimed by the build:"; a figure's block and its entry in the list of figures keep the renderer's
words and link to the own page. The published site and a build of the manual have the build's lead: no
release's audit stands behind them.

## The folders (`audit-libs`)

```
/usr/bin/python3 -I -S scripts/release-data.py audit-libs SEALED TAKEN TAKEN-MANIFEST DEST DEST-MANIFEST
```

`SEALED` is a sealed directory (its `SEAL` and `src/`), `TAKEN` the take of phase A's copies of compiled
files with its manifest, `DEST` a new folder. The caller has verified `SEAL` against the digest that it
holds in memory (`sealed-build.sh verify`) and has made `TAKEN` with `release-data.py take`.

- **From the sealed build:** every compiled file (`.olean`, `.olean.server`, `.olean.private`, `.ir`) that
  `SEAL` lists under `lib/lean` of the root's build folder, of those of the packages of this repository
  that it builds (the CAD view, the proofs; of the sketcher it has only the configuration, so its compiled
  files come from phase A) and of each package's but PILean's and LeAnTeX's (the audit reads those libraries from its own build). Each is opened part by part
  without following a link, must be a regular file with one name, and is compared with `SEAL`'s digest as
  it is copied into `DEST/s<i>/lib/lean` (the root, the CAD view, the proofs
  package, then the packages by name). A
  module that two of these folders hold stays once when its files are the same bytes (the programs' roots
  are all named `Main`); when they differ it is left out of both and printed (`left-out MODULE`), so an
  audit that needs it refuses.
- **From phase A:** `TAKEN` must be exactly what its manifest lists (each file hashed as it is read) and a
  tree of the take's form that holds only `left-out.txt`, `other-lean.txt` and folders `f<i>/lib/lean` of
  compiled files. Every compiled file whose module the sealed build did not compile goes to
  `DEST/a<i>/lib/lean`. A file whose module the sealed build compiled is not used; the command counts
  these, and how many differ in bytes from the sealed file. Refused: a file that is not a compiled file; a
  folder of another name; a module under a root of the libraries that the audit reads from its own folders,
  in any letter case (the top modules of the pinned toolchain's `lib/lean`: `Init`, `Std`, `Lean`, `Lake`,
  `LakeMain`, `Leanc`, `LeanChecker`, `LeanExport`, `LeanIR`; and those of PILean and LeAnTeX, which the
  audit reads from its own packages; the build test
  compares the list with `scripts/toolchain-pins.txt`); a module or a root whose name differs only in
  letter case from one of the sealed build (on the file system of a release the two are one name); a
  module in two of phase A's folders.
- **A module of phase A under a root that the sealed build also has** (`Ideil/…`, `IdeilGui/…`,
  `IdeilProofs/…`), which the sealed build did not compile, is copied, counted apart and named (a line
  `under-sealed-root MODULE`). It is not refused, because an honest phase A has such modules: the product's
  sealed build compiles what the shipped programs import, and phase A's root folder also holds modules of
  the tests and of the test programs (in the probe below, five: one module under `Ideil.UI` and four of
  the GUI program's test build). The line does not call them the manual's,
  and a reader of the log sees each name; a figure's theorem that rested on one would rest on a file of
  phase A.
- **Limits:** the take's (100,000 files, 4 GiB) for the folders together. No file from the sealed build,
  or none from phase A, is a refusal. A `SEAL` that is not a regular file, a manifest with an entry of
  another form, and an existing `DEST` or `DEST-MANIFEST` are refused before a folder is made.

So every module that the sealed build compiled is read from the sealed build: IDEiL's own library and the
proofs package, which the figures' theorems are about, are the files that the shipped programs were built
from. From phase A come the manual's modules, the packages that only the manual uses, and the modules
under the sealed build's roots that the sealed build did not compile, which the command names. The command
writes `DEST-MANIFEST` in the take's form (so `release-data.py check DEST DEST-MANIFEST` compares the
folders again later), one line of counts, the lines `left-out` and `under-sealed-root`, and a line `lib
<folder>` for each folder that the audit is given, the sealed build's first:

```
figures: the folders for the audit: <n> compiled files, <b> bytes: <n1> of the sealed build (IDEiL's library, the proofs package and their packages), <n2> of phase A (manifest <SHA-256>): <m> of the manual and its packages, and <e> of modules under a root of the sealed build that the sealed build did not compile; not used: <u> of phase A's files, which the sealed build also made, <d> of them with other bytes
```

Measured once, on a sealed build of this tree (`bash scripts/proofs-check.sh --keep`) and, standing in for
phase A's copies, the copies that `figure-audit.sh folders` makes of a developer's build folders (so the
root's folder also holds the test modules; no phase A ran): 2,350 compiled files, 2,243,927,472 bytes, 587
of the sealed build and 1,763 of the copies (5 of them modules under the sealed build's roots, named
above); 583 files of the copies not used, 1 of them with other bytes
than the sealed file (`ProofsCheck.olean`, the root module of the proofs check's program, which no figure
imports); 8.4 s. The pinned audit, built in the checkout's package folder and not in the sealed directory,
accepted those folders (`figures=25 ok=25 established=7 … self-check=yes exit=0`), and its lines `figure`,
`ok`, `established`, `statement` and `axioms` were the same bytes as on the copies alone.

## The build step

The three phases keep their order and their rules (`docs/design/proofs-package.md`, "The release in three
phases").

**Phase A** (untrusted, in the sandbox). The manual's step stays as it is: an early stop, before the sealed
build, for a label that the record does not have. In the same step, `bash scripts/figure-audit.sh folders
<phase A>/audit-libs` copies the compiled files that the audit reads. That script need not be trusted: a
file that it leaves out or changes can only make the audit refuse or differ, and phase A's code can write
any compiled file anyway. When phase A has ended, the release takes two trees with the trusted walk:
`<phase A>/out` as today, and `<phase A>/audit-libs` into `<phase C>/audit/a` with a manifest of its own.

**Phase B** (the sealed build). After the product's build, `lake build --wfail pilean/pilean-audit` in the
sealed tree, from the PILean revision of the root's manifest; its link inputs checked as the product's are;
`SEAL` gets the program's digest and the output of `pilean-audit --identity`, which must equal a line of
`scripts/dependency-pins.txt`. The program is built there, and not in phase A, because there is nothing to
verify a binary of phase A against (its identity is a value that it prints about itself), because phase C
would then start, outside the sandbox, a program that untrusted code built, and because the program holds
the folder of its PILean build from its compilation.

**Phase C** (trusted scripts, system tools, the sealed build's own programs). After the proofs stage and
`sealed-build.sh verify`, and before anything is assembled: `audit-libs`; the checks before the run (the
root's and the manual's manifests pin PILean at one revision; the module names of the site's manifest are
plain and at most 64, which `figures` also requires of the manifest); the run, under `/usr/bin/env -i`
with `HOME`, `TMPDIR` and `PATH` only, with `--self-check` and a wall-clock bound, its output a new file;
`figures`; the output copied to the logs folder, its digest printed, kept in memory and written into
`BUILD-INPUTS.json`. In the final verification `figures` runs again on the manual inside the bundle and
inside the attached disk image. A product bundle of a checkout (`--bundle`) runs the same step. A build
without the manual prints `figures: none in this build (no manual)`; the test flavour and `--phase-a-only`
have no step for the audit and print `figures: audit not run in this build; compared with
manual/figure-audit.txt <SHA-256>`.

**A release whose audit fails or cannot run is not assembled.** There is no option that ships it.

**The words of the release's step.** The step's lines around those of the two commands: the heading `==
release-build: phase C: the figures (PILean's audit, built in the sealed directory, on this build's
compiled files)`; before the lines of `figures`, `figures: the audit ran in this build: pilean-audit
<identity> of PILean <revision> (sealed file <SHA-256>); a self-check with the PILean that this commit
pins: the publisher's check, not a reader's`; after them, `figures: the audit's output:
<logs>/figure-audit.txt <SHA-256>`; and after a failure the release's last line, with the last line of
`figures` in it: `release-build: FAIL (figures: the audit does not give 1 figure the label that this build
shows)` or `release-build: FAIL (figures: the audit did not run; this build says nothing about the
figures)`.

**What a release claims**, and no more:

> PILean's audit program, compiled in the sealed directory from the PILean revision that the commit pins, by
> the pinned Lean, ran outside phase A's sandbox on two sets of compiled files: IDEiL's own library and the
> proofs package as the sealed build compiled them (the files that the shipped programs were built from),
> and the manual's modules and the packages that only the manual uses as phase A's sandboxed build wrote
> them. For each figure of the chapter Figures of Proved Statements the audit found a theorem that names the
> figure, gave it the class `linked` by PILean's rules, and had Lean's kernel accept again the figure, the
> theorem with its proof, and every declaration that they depend on outside the libraries of Lean and of
> PILean; the theorem uses no axiom but `propext`, `Classical.choice` and `Quot.sound`. For every figure of
> the manual, the label that the audit gave is the label in the commit's record, in the site's manifest of
> figures and on each page of the bundled manual where the release's script found the figure. This holds if
> no code that ran in phase A wrote a compiled file that is not what Lean writes: such a file can take
> control of the confined process that reads it and make it print a false line. The release does not look
> at whether a picture shows what its theorem states, whether a page prints the statement that the kernel
> accepted, or whether PILean's rules for `linked` are right. The run uses the PILean that the commit chose,
> so it is the publisher's check; a reader's own audit with a PILean of the reader's choice stays the
> independent one.

**What is in the trusted base for this:** PILean's library, with LeAnTeX, its typesetter, at the pinned revisions (the audit's logic is in
`PILean/Trust/`), pinned by the revisions in the manifests and by the audit's identity; the audit program,
by its digest in `SEAL`; `/usr/bin/sandbox-exec` and `/bin/ps`, which the audit starts and which are on the
tool list already. Not trusted, and why that is enough: `scripts/figure-audit.sh` and
`scripts/docs-build.sh` (phase A); `manual/figure-audit.txt` (a wrong record makes the release fail,
because the audit's lines must equal it); the manual's own PILean checkout (the audit does not use it).

## What phase A can and cannot do

Phase A is hostile repository content: the manual's Lean code, the packages that the manual pins, the
scripts of phase A, and every file that they write. It **cannot** change the audit
program, PILean's rules, the Lean that runs them, IDEiL's and the proofs package's compiled files, the
record, the lines that the release prints, or the result for well-formed compiled files. It **can** make a
release fail; write a malformed compiled file that takes control of the audit's confined process, which can
then print any result line (the condition of the claim); write a page that shows a label in a form that the
comparison does not read; put another picture into a file than the figure's value gives; print a statement
on a page through notation that differs from the kernel's term.

The attacks, and what holds each. "Built" names the plant in the tree (`tests/build/release_figures.sh`,
with the same case in `figures_selftest`).

| # | Attack | Refused how | Plant |
|---|---|---|---|
| 1 | A well-formed compiled file with a false theorem, a proof that does not check, an extra axiom, or a made-up link | the audit classifies again and sends the closure to the kernel; `not established` or `difference`, exit 1; `figures` gives status 1, and reads the `axioms` lines itself | built: `figures-not-established`, `figures-extra-axiom`. |
| 2 | A malformed compiled file | the audit refuses a cut file and a file of another Lean, and its first process refuses after a crash of the confined one (measured at the pin); `figures` takes a refusal as "did not run". A file crafted to take control without a crash is not refused: the condition of the claim | built: `figures-refused`. |
| 3 | A swapped audit program | the sealed directory, `SEAL`, the program's own check of its sources, the pinned identity | built: `figures-identity` (an output with another identity).; the sealed build refuses a program whose identity is not that of `scripts/dependency-pins.txt` |
| 4 | Lakefile tricks in the sealed tree | pinned lakefiles; the link inputs of the audit program are checked as the product's are | the plants of `sealed-build.sh rules-selftest` |
| 5 | Links and odd paths among the taken files | the take refuses them; `audit-libs` walks the take again with the same rules and against its manifest, and opens the sealed files without following a link | built: `figures-libs-link`, `figures-libs-hardlink`, `figures-libs-changed`, `figures-libs-added`, `figures-libs-name`, `figures-libs-folder`, `figures-libs-base`, `figures-libs-audit-own`, `figures-libs-two-folders`, `figures-libs-sealed-link`, `figures-libs-sealed-hardlink`, `figures-libs-sealed-folder-link`, `figures-libs-sealed-changed`; `figures-site-link` for the site; `figures-libs-base-…`, `figures-libs-case-root`, `figures-libs-case-module`, `figures-libs-manifest-entry`, `figures-libs-seal-link`, `figures-libs-src-link`, `figures-libs-manifest-exists`; `figures-output-link`, `figures-record-link`, `figures-record-fifo` for the inputs of `figures` |
| 6 | The audit's record written by phase A | the comparison reads the record of the release checkout, which phase A cannot write | `audit_args` of `scripts/release-build.sh` names the paths of the release checkout |
| 7 | Environment variables | `env -i` for the run; `release-data.py` reads no variable | built: `figures-stderr` (a loader that cannot start prints to the standard error), `figures-exit-signal`. |
| 8 | Resource exhaustion | the take's limits, the audit's own bounds; `figures` reads at most 64 MiB of output, 32 MiB a file of the site and 16 MiB a record, keeps at most 200 problems and 100,000 forms, and reads in time that grows with the length ("Time and memory") | built: the limits of `audit-libs` and of the site, and the long pages (self-test).; the run has a wall-clock bound (`figure_audit` of `scripts/sealed-build.sh`) |
| 9 | Stale records and stale results | a record that differs from the audit's lines stops the release | built: `figures-record-label`, `figures-record-missing`, `figures-record-extra`, `figures-record-twice`, `figures-record-empty`, `figures-record-none`, `figures-statements-theorem`, `figures-statements-missing`.; the final verification compares the kept output with the digest in `BUILD-INPUTS.json` |
| 10 | A manifest that names fewer modules, so figures are not audited | the manifest's entries then have no figure in the build: `not registered`, exit 1; a page that shows a figure without an `ok` line fails | built: `figures-fewer-modules`, `figures-page-unknown`, `figures-manifest-extra`, `figures-manifest-standing`, `figures-manifest-empty`, `figures-manifest-none` |
| 11 | The manual built with another PILean than the audit | the two manifests must pin one revision | `release-data.py figure-pins` (self-test); `figures-other-layout` holds the part that an output shows |
| 12 | A forged label on a page | a label of the renderer's markup that the audit does not give fails, in a figure block, on a figure's own page (its attributes and its visible section) and in the list of figures; each of these forms is required whole, and the renderer's classes and attributes of a label are refused in any other place of any file of the site; every style sheet, script and font is the record's, and a page has no other way to a style or a script (`docs/design/release-site-assets.md`, whose table has the attacks on the style sheets and the scripts with their plants `site-…`). Not found: a label in plain words or in a picture, and a fault of a recorded script ("The limit that remains") | built: `figures-page-label`, `figures-page-eighth`, `figures-page-twice`, `figures-page-number`, `figures-page-unlabelled`, `figures-page-unknown`, `figures-page-theorem`, `figures-page-tag-name`, `figures-page-label-words`, `figures-page-hidden-source`, `figures-page-comment-source`, `figures-page-hidden-name`, `figures-page-comment`, `figures-page-end-tag`, `figures-page-hidden`, `figures-page-style`, `figures-page-frame`, `figures-page-nested`, `figures-page-open-tag-in-comment`, `figures-page-srcdoc`, `figures-page-form-quotes`, `figures-page-form-reference`, `figures-page-form-capitals`, `figures-page-not-a-block`, `figures-page-note`, `figures-page-named-…`, `figures-file-…`, `figures-file-wide`, `figures-page-own`, `figures-page-own-visible`, `figures-page-own-both`, `figures-page-own-theorems`, `figures-page-own-missing`, `figures-page-own-second`, `figures-page-own-moved`, `figures-list-label`, `figures-list-words`; the limit: the case "a label in plain words with a class of no rule passes" |
| 13 | Text of the project that reads as a line of the audit | the audit quotes every such text; the comparison takes a tag only at the start of a line and a name only inside its quotation marks | built: `figures-quoted-name`, the case "a quoted field that holds the text of an ok line", `figures-unknown-line`, `figures-bytes-after`, `figures-ok-twice` |
| 14 | A process of phase A that outlives it | the sandbox, the exit check, the final verification | exists (`rl_left_processes`) |

Also built, for an output that is no result: `figures-first-line-missing`, `figures-no-layout`,
`figures-empty-output`, `figures-output-missing`, `figures-no-summary`, `figures-summary-twice`,
`figures-summary-counts`,
`figures-exit-status`, `figures-unconfined`, `figures-no-probes`, `figures-kernel-count`,
`figures-not-self-check`, `figures-zero-figures`, `figures-unknown-standing`.

## Why it is this way: the alternatives

- **The audit in phase A.** It cannot run there: it starts a sandbox of its own, which macOS refuses to a
  process inside one, and it asks `/bin/ps` for its own environment, which phase A's profile denies.
  Opening phase A's profile for it would open it for every untrusted step.
- **Every compiled file from phase A.** Simpler (no `audit-libs`). Then the theorems would be about IDEiL's
  functions as phase A compiled them: from the same sources, but by a process that hostile code controls.
  Taking the sealed build's files costs one copy step and makes the statement about the shipped code.
- **Dropping the record.** The audit alone could decide. The record stays: a change of a label is then a
  difference in a tracked file that a person reads, phase A can stop early on it, and the gates outside a
  release compare the same file.
- **A check written in Lean and built in the sealed directory**, in place of Python in `release-data.py`.
  Phase C runs no repository program but the sealed build's own; a second such program is possible, but
  the comparison is text against text, and the trusted handling of hostile bytes is already in that script
  with its self-test.
- **The layout as an argument of `figures`, or as a line of a pin file.** A caller could then choose the
  layout, and a caller that named none would get a pass from the pinned audit. The value is in the trusted
  script: one line, covered by the trusted-base digest, and tested in both states.
- **Reading only `index.html`**, as the manual's build does. A page of another name with a forged label
  would not be read. Every HTML file is read.
- **A full HTML parser** for the pages. The standard library's parser does not build the tree that a
  browser builds from hostile markup, so it would give a false sense of what is shown. The comparison
  reads the renderer's exact forms and refuses the renderer's class names anywhere else.

## What is tested

1. `/usr/bin/python3 -I -S scripts/release-data.py selftest` (`figures_selftest`): cases on an honest
   output, records, manifest and site that the self-test writes in the renderer's forms, one changed copy for
   each rule of `figures`, `site-assets` and `audit-libs`, each with its status and words (the site has a
   record of its own, which the self-test writes with `site-assets`); the limits with lowered values;
   the long pages of "Time and memory". It runs in `bash scripts/release-build.sh --selftest`, with the tool
   check of the script.
2. `bash tests/build/release_figures.sh`: 250 cases through the command line as a release runs it, on the
   tracked fixture: the pinned state, the one value, the honest fixture's three lines, each plant's status
   and exact line, the stated limit of the page comparison, the chapter that `scripts/proved-pages.py`
   writes, the fixture's record as `site-assets` prints it, `audit-libs` on stand-in folders, the roots of
   the toolchain against `scripts/toolchain-pins.txt`. It runs in the gate's self-tests and in `qa.sh`'s
   `sealed-rules` stage.
3. A mutation check of the commands: 164 changes of the audit's reading, the label forms and `audit-libs`,
   and 116 changes of the rules for the site's style sheets and scripts, that each remove or weaken one
   rule; each makes a case of 1 or 2 fail. It is not a gate stage: the plants that it led to are in 1 and 2.

Not tested by a gate: a run of the audit by a whole release (the gates run the audit on a developer's build
folders, and the release's step runs in a release); a compiled file that was crafted to take control.

## Cost, as measured

At the pin, one machine (M2 Ultra) with other work running.

| What | Measured |
|---|---|
| `lake build pilean-audit` from nothing, `LEAN_NUM_THREADS=8` | 33.0 s wall, 443 Lake jobs |
| The program | 113,127,872 bytes |
| One run of the audit on the manual (25 figures, 7 with a theorem) | 7.3 s to 10.8 s wall; peak memory 4.0 GB |
| `figure-audit.sh folders` (the copies, APFS clones) | 3.00 s for 2,337 headers and 2,939 copied files in a developer build |
| `release-data.py take` of the copies (2,229,613,002 bytes in 2,508 entries) | 5.3 s |
| `release-data.py audit-libs` on a sealed build and them | 8.4 s |
| `release-data.py figures` on the manual's site (619 pages, 1,147 files, 122 MB), with the reading of every page as tags and of the scripts' data | 8.9 s |
| `release-data.py site-assets` on that site | 5.2 s |

For the copies, one process per source folder reads the binary headers. The shell groups the
files by destination folder for `cp -c`. A separate pipeline for each header and a separate
copy command for each file cost 34.13 s on the same build folders, including 8.37 s for the header
pipelines alone. The two runs gave identical files and lists of folders.

## When the PILean pin moves

- `AUDIT_LAYOUT` gets the layout that the new pin's audit prints, and the fixture's first line the new pin's.
- The list of standings and the words of the labels get those of the new PILean (`standing-words` names a
  word that differs).
- The audit's tags and the forms of its lines are read again against the new `PILean/Trust/AuditOutput.lean`;
  the forms of the renderer's figure block and of a figure's own page against the new adapter.
- `manual/figure-audit.txt` and `manual/figure-statements.txt` are written again and read; so are
  `scripts/site-assets.txt` (`bash scripts/docs-build.sh --site-assets`) and the line `audit-identity` of
  `scripts/dependency-pins.txt` (`bash scripts/proofs-check.sh --dependency-pins`).

## Known limits

1. The condition of the claim: a crafted compiled file of phase A can make the audit print a false line.
2. The pages are compared as markup, in the renderer's exact forms, and their style sheets and scripts as
   the bytes of a record. Not found: a fault of a recorded script on allowed markup and data; a label in
   plain words, in a picture, in a text file or with other classes of the recorded sheets; a block hidden
   or covered with the record's own classes; a browser that reads a page otherwise than the standard says
   (`docs/design/release-site-assets.md`, "The limit that remains").
3. The pictures, the text files and the printed statements are not compared with anything.
4. PILean's rules of classification are code that is read, not shown by a theorem; a release takes them as
   given.
5. The publisher chooses the PILean revision, so the run is a self-check in PILean's sense.
6. A figure whose name is not a plain Lean name, and a standing word that the comparison does not know,
   fail the comparison; neither occurs in the manual.
7. The comparison requires an `established` line for every figure whose standing is `partial` or
   `conditional` too. PILean's audit prints that line for every figure with a theorem that it gives an `ok`
   line (`PILean/Trust/Audit.lean`, read at the pin); the manual has no such figure, so this was not run
   against the real audit.
8. `audit-libs` trusts `SEAL` as given: its caller verifies `SEAL`'s digest first.
9. The forms of the pages and the words of the labels are those of the pinned PILean's renderer and of the
   manual's link to a source place. The manual has figures with the labels `linked` and none only, so the
   forms of a `partial` or `conditional` figure, of a figure with several theorems, and of an animated
   figure were read in the renderer's source or not at all, and were not run against a real page; a form
   that does not match fails the comparison. The same holds for the elements and the attributes of a
   page: a page with an element or an attribute that the manual does not use today fails, and the list in
   `release-data.py` (`ELEMENTS`) gets it with a change of the trusted base.
10. A module of phase A under a root of the sealed build that the sealed build did not compile is read from
    phase A. `audit-libs` names each one; nothing compares a figure's dependencies with that list.
