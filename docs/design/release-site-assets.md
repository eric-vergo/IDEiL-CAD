# The style sheets and the scripts of the manual's site in a release

The comparison of the figures' labels (`scripts/release-data.py figures`,
`docs/design/release-figure-audit.md`) reads the pages of the manual's site, which phase A of a release
writes. A page is markup, and what a reader sees of that markup is decided by the style sheets and the
scripts that the page loads; phase A writes those too. This note states where each of them comes from,
which source the comparison trusts for them, what it requires of every file of the site, and what it
still does not look at.

Read at: Verso `9d7378959389dd1c2b5af27c95ba552feba8c36d`, SubVerso
`a8378f20849c32687244f802c72311fc550df371`, PILean `08e06cebe3dbce66e53e7d205e71c0ab8a106ba8` (the
revisions of `manual/lake-manifest.json`); the manual's site as `scripts/docs-build.sh` builds it (619
pages, 1,147 files, 122 MB); Lean 4.36.0; macOS on an M2 Ultra.

## The state

A release runs these rules as a part of `figures`, on the pages that phase A wrote and again on the manual
inside the bundle (`docs/design/release-figure-audit.md`). The gates run them too: `scripts/docs-build.sh`
compares every build of the manual with the record (below), and `tests/build/release_figures.sh` and the
self-test run the plants. No page of the manual has an inline script, an inline style, a `style` attribute or
an event handler: the pinned Verso and PILean write every one as a file, and so does the manual
(`manual/Main.lean`).

## Where every style sheet and script comes from

Measured on the built site (every page read, every tag counted), and each item looked up in the pinned
packages' sources.

| What the site has | Number | Where it comes from |
|---|---|---|
| Style sheet files (`.css`) | 17, all on every page | Verso: files of its `static-web/` and `vendored-js/` (KaTeX, Tippy, highlighted code, tables, the search box, the variables) copied byte for byte, and three that its Lean code puts together from its sources and from the genre's settings (`book.css`, `-verso-data/verso-docstring.css`, `-verso-search/domain-display.css`). PILean: the five files of `verso/manual/static/`, byte for byte. IDEiL's manual: its theme `-verso-data/ideil-manual.css`, written by `manual/Manual/Style.lean`, which every page loads last, so a rule of the theme wins over a rule of a package with the same weight |
| Script files (`.js`) | 23 | Verso's, files of `static-web/` and `vendored-js/` byte for byte, and the manual's two (`manual/static/ideil-source-links.js`, the Source links; `manual/static/ideil-book-links.js`, the links to the books on a local server) |
| Inline `<script>` and `<style>` blocks | 0 | Verso's small script that adds the last `/` to an address is off (`trailingSlashRedirect := false`): the server redirects (`docs/design/site-server.md`), and keeps the query, which the page `find/` reads |
| `style=` attributes | 0 | |
| Event-handler attributes | 0 | |
| `<link>` | the style sheets of every page; 1 `rel="preload"` of `xref.json` on the search page | Verso |
| `<base>` | 1 on every page | Verso: `./` and one `../` for each folder between the page and the site's root, so every relative address of a page is an address from the root |
| `<meta>` | 3 on every page | Verso (`charset`, `viewport`); IDEiL's manual (`ideil-source-url`). No `http-equiv` |
| Fonts | 60 | KaTeX's, from Verso's `vendored-js/katex/fonts/`, loaded by `katex.css` with `url()`. No other style sheet has a `url()`, and none has an `@import` |
| SVG files | 43 | PILean's figures. Their elements: `svg`, `g`, `path`, `text`, `title`, `desc`, `metadata`, `pilean:source`. No `style`, no `script`, no address. No page has an inline `<svg>` |
| `<object>`, `<embed>`, `<iframe>`, `<frame>`, `<template>`, `<form>`, `<math>` | 0 | |
| `data:`, `blob:`, `javascript:` addresses | 0 | The schemes of the pages' addresses: `https` (1,864 links) and `ideil` (9,797 links to a source place); every `src` is relative |
| Service workers, `@import`, `importScripts`, `eval` of text of a page | 0 | No script of the site registers a worker. elasticlunr holds `Function(` in a guard for its own module loader |
| Data that a script reads | 4 kinds | `-verso-docs.json` (the hovers' texts as HTML, read by the hovers' script); `xref.json` (the cross-references, read by the search box and by the page `find/`); the search index (above); the site's manifest of figures is read by no script |
| Other files | 40 PNG, 7 PDF, 70 `.txt`, 2 `.md`, 2 `.map`, 1 `.d.ts`, 263 `.json` (`jsconfig.json`; the search index with its 256 parts and its configuration; the other data files above) | pictures, the figures as PDF, licence texts and the screenshots' lists; the source maps and type files of the search box |

Two builds of different commits of the manual (other chapters, other text) have the same bytes in every
style sheet, every script and every font. They change when a pin moves
(Verso, SubVerso, PILean) or when the manual's own theme or its two scripts change. The search
index, the hovers' data and the cross-references change with every edit of the manual's text.

In the bundle the chapter Proved Properties is written by the release (`scripts/proved-pages.py`): its
pages load one style sheet of that script (`chapter.css`), have no script and no `<base>`, and have a
`<meta http-equiv>` with a content security policy.

## The trusted source: a record in the trusted base

`scripts/site-assets.txt` lists, by SHA-256, every file of the site that is not a page, a picture, a text
or one of the data forms; every `<meta>` and `<link>` tag that is not a
style sheet's; and, for each kind of page, the order in which a page loads all of these. The file is in
`scripts/trusted-base.txt`, so it is covered by the trusted-base digest, a change of it is read in review
as a change of the check, and a release refuses to run when it differs from the release commit's.
`figures` reads it from the folder of the script, never from an argument: a caller cannot name another
record.

Nothing that phase A wrote is trusted: a byte of a style sheet or of a script that
is not the record's fails the comparison. An ordinary edit of the manual changes none of the record's
lines. A move of a pin or a change of the manual's theme does, and so does the first use of a part of
Verso or of the adapter that brings a style or a script of its own, or of an element or an attribute
that no page had (the lists of `release-data.py` then get it, with a change of the trusted base): `bash scripts/docs-build.sh` then fails
with the lines that differ, `/usr/bin/python3 -I -S scripts/release-data.py site-assets
manual/_out/html-multi` prints the new record, and the change of `scripts/site-assets.txt` is read with
the change of the pin (the diff of Verso's `static-web/` and `vendored-js/`, of the adapter's style, of
the manual's theme).

`tests/build/site_asset_sources.sh` is the help for that reading, outside the trusted base: for each
line of the record that stands for a file of the pinned Verso or PILean, it requires the record's digest to be
the digest of that file at the manifest's revision (read from the package's git objects, not from its working
copy); for each of the manual's two scripts, the digest of the tracked file; and it fails on a `file` line that
it does not know. At these pins that covers 100 of the record's 117 lines. The other lines (the four
style sheets that Lean code writes, the pages' orders, the tags, the chapter of the release) are read as text.
`scripts/docs-build.sh` requires this comparison after every build of the manual. Only a standalone
check can skip an absent package. The comparison checks the full commit, reads the exact paths and
modes in one literal tree listing, then requests each blob by object ID from one Git process. Each
path must name an ordinary nonexecutable file (mode `100644`). Bounded reads check the size, object
ID and framing of each reply. This keeps Git starts independent of the number of files.

The record at these pins: 105 files (60 of them fonts), no inline script and no inline style, 7 tags, and 5 orders of a
page's loads, each with the pages that may have it (`*`: every page; `search/index.html`; `find/index.html`;
`Proved-Properties/index.html` and `Proved-Properties/*`, the release's chapter).

### The alternatives, and what each costs

- **Digests computed in the sealed phase from the pinned sources.** The sealed build would export Verso
  and the adapter at the manifest's revisions and hash their files. It covers only what is a file in a
  package: not `book.css`, `verso-docstring.css`, `domain-display.css` and the manual's theme, which Lean code
  writes. It also moves the trust to
  `manual/lake-manifest.json`, which is not in the trusted base today and which phase A's steps read.
- **The assets made again in the sealed phase and compared byte for byte.** The sealed build would
  compile Verso, SubVerso, the adapter and the manual's theme code and run them. That is the complete
  form: nothing recorded by hand. Its cost: Verso and its packages enter the sealed build (today it
  compiles the product and the proofs only; "nothing else runs there"), with their lakefiles and their
  build-time code; and the manual's own code, which is hostile content in this design, would have to be
  split so that only a small reviewed module defines the theme. It is the form to move to if the
  record's reading becomes a burden.
- **A record of digests in the trusted base** (built). It covers every route today, with no change
  outside IDEiL. Its cost: a move of a pin and a change of the theme need the record written again and
  read; the reading of 500 kB of scripts is a person's or a model's, helped by the source check above. It
  leaves no route of this note's list open that the other two close.
- **A content security policy of the manual's server.** The app's server forbids inline scripts and
  other origins (`docs/design/site-server.md`). The app is product source, which a hostile commit changes, and a reader may open the
  site's files with any browser; so the comparison does not rest on it.

## What the comparison requires

Every file of the site is read once and is exactly one of these; a file that is none of them fails.

**A page** (a name that ends in `.html` or `.htm`, in any letter case; a name that ends in `.xhtml`
fails, because a browser reads such a file as XML). The whole page is read as a sequence of plain tags;
it is not parsed into a tree. After `<!DOCTYPE html>` at its start, every
`<` of the page starts

- a tag `<name attr="value" …>` or `</name>` in small letters, one blank before each attribute, each
  value in double quotation marks, whose element is on the list of the comparison (the elements that the
  manual's pages use and a few more that only hold text; no `iframe`, `object`, `embed`, `frame`, `svg`,
  `math`, `template`, `form`, `textarea`, `select`, `video`, `audio`, `source`, `portal`), with only the
  attributes that the list gives that element, none twice. So no page has a `style` attribute, a
  `srcdoc`, an attribute `on…` (but in a tag of the record), or an attribute that a script of the site
  would read and that the manual does not use (`data-tippy-…`, `data-verso-links`). No value holds `</`
  (inside a title or a `noscript` a browser reads text up to the end tag, and the comparison reads tags:
  with this rule both end at the same place);
- or one of the release's two identity markers (`<!--ideil-identity-->`, `<!--/ideil-identity-->`).

By element:

- `script`: with `src`, no text, the attributes `defer="defer"` or `type="module"` or none, and the
  address a file of the record. A script without `src`, and any `style` element, fails.
- `link`: `rel="stylesheet"` with a file of the record, or a tag of the record byte for byte.
- `base`: one in a page, `./` and one `../` for each folder of the page's path; a page of the chapter
  that the release writes has none. Every address of a script, a style sheet and a picture is then read
  from the site's root (or, without a `<base>`, from the page's folder) and must stay inside the site.
- `meta`: a tag of the record byte for byte, or the manual's `ideil-source-url` with an address of the
  form that the release rewrites. So no `http-equiv` but the recorded policy of the release's own pages.
- a tag with an event handler fails, as the attributes of no element name one.
- `a href`: after the character references are read and tabs and line ends are taken out, one of the
  schemes `https`, `http` and `ideil`, or no scheme; without a scheme it does not start with `/` or `\`
  (the server's root, another host), and its `..` parts (also written `%2e`) do not lead above the site's
  root, counted from the site's root after the `<base>` and from the page's folder without one.
  `img src`: a relative path of plain names without `..`.
- `input`: `type="checkbox"`. `button`: `type="button"`.
- `title`: text only.
- `noscript`: a browser that runs scripts reads its content as text, and one that does not reads it as
  markup; so a base or a load inside it would count for the comparison and not for the reader. It may
  stand only after the `body` tag, and the whole element, from its tag to its end tag, is a tag of the
  record byte for byte (the manual has one, on the search page), with no `base`, `link`, `meta`, `script`
  or `style` in it.
- The other elements that a browser reads in a mode of their own (`template`, `noembed`, `noframes`,
  `xmp`, `iframe`, `textarea`, `plaintext`, `listing`, `select`, `svg` and `math`) are on no list, so each
  fails.
- The order of a page's `base`, style sheets, scripts and recorded tags is a line `page`
  of the record whose pattern allows the page's path. The patterns: the order of the page `find/` (with
  `find.js`) only at `find/index.html`; the order of the search page only at `search/index.html`; the order of
  the release's chapter, which has no script and no `<base>`, only under `Proved-Properties/`.

**A file of the record**: its bytes have the record's SHA-256. Every style sheet, every script that is
code, every font, source map and type file is one. Every file of the record must be in the site.

**A data form**, each read as JSON by the standard library, with no key twice in an object:

- `-verso-search/searchIndex.json`: an object with exactly `version` (16 hexadecimal digits), `priorities`
  (from the documents' ids to numbers) and `index` (elasticlunr's index); `-verso-search/searchIndex_<n>.<version>.json`,
  its parts, with the version of the first file;
- `-verso-search/search-config.json`: exactly the search page's path, the priorities, the domains (each with
  exactly `displayName`, `className`, of class characters and no label's, and `searchables`) and
  `customDomains`, which must be `false`: a file of custom mappers would be code;
- `-verso-data/pilean-sources.json`: PILean's list of the figures' files;
- `xref.json`: an object of domains, each with exactly a
  `title`, a `description` and `contents`; the contents are lists of items, each with exactly an
  `address`, an `id` of plain characters and `data`;
- `-verso-docs.json`: an object of strings. Each string is read as markup by the rules of a page, and
  may hold only elements that show text (no `script`, `style`, `link`, `meta`, `base`, no handler);
- the site's manifest of figures (`docs/design/release-figure-audit.md`).

No string of a data form holds a class or an attribute of a figure's label after its JSON escapes are
read (and, for the hovers' texts, after their character references are read).

**The addresses of the data.** A string of the data that a recorded script uses as an address has the
form of a path of the site: `/`, then plain names (letters, digits, `.`, `_`, `-`, `@`, `,`), each with a
`/` after it; for a document of the search index also `#` and a fragment of plain characters. So it has
no scheme (no `:` at all), no `//`, no `\`, no name `.` or `..`, no blank and no control character. The
page that it names (`<path>index.html`) must be a file of the compared site. The fields, as read in every
script of the record at these pins:

| Data | Field | What a script does with it | Held by |
|---|---|---|---|
| cross-references (`xref.json`) | an item's `address` | the page `find/` reads it as an address relative to the base and goes there, or makes it a link; the search box puts it after the site's base address and goes there or makes it a link | the path form, no fragment; the page is in the site |
| | an item's `id` | the fragment of that address | plain characters (letters, digits, `_`, `.`, `:`, `-`) |
| | a domain's name and `title`, a name of the contents, an item's `data` (a search term, a title, a context, a display name) | text of an element; a key that is looked up | the label-class rule; no other rule: it reaches no address, class, attribute or markup |
| search index, first file (with the keys of `priorities`) | the keys of `documentStore.docInfo` and `.docs` | a result's link: after the site's base address | the path form with a fragment; the page is in the site |
| | the keys of each `docs` object inside `index` (the documents that a word gives) | the documents of a search, looked up in the store and in the parts | each is a key of `docInfo` |
| | the version | the name of a part's file | 16 hexadecimal digits |
| search index, a part | each key and its document's `id` | a result's link, as above | the path form with a fragment; the `id` is the key; the page is in the site |
| | `contents`, `header`, `context` | text of an element | the label-class rule |
| hovers (`-verso-docs.json`) | each string | markup of a tooltip | the markup rules of a page, the rules for a link among them |
| `search-config.json` | the search page's path | a link: after the site's base address | the path form |
| | a domain's `className` | the class of a search result | class characters; no class of a label |

No other field of the data reaches a class name or an attribute's name; the other classes that the scripts
set are their own texts.

**A picture or a text, by its suffix**: `.png` (it starts with the PNG signature), `.pdf` (it starts with
`%PDF-`), `.txt`, `.md`; and `.svg`, read as a sequence of plain tags of the eight elements above with
the attributes that PILean writes: no `script`, `style`, `foreignObject`, `a`, `image`, `use`, no
animation element, no handler, no `<!` and no `<?` but the XML declaration at its start.

**The time.** A page is read tag by tag, once; the reading of a page stops at the first `<` that starts
no plain tag. Every pattern has bounded parts and no repeated part inside a repeated part; a value is at
most 8,000 characters and a tag has at most 40 attributes. The JSON reader of the standard library reads
in time that grows with the length, and a value nested deeper than it reads is refused. So the time
grows with the size of the site and no faster; the self-test has the pages and the data that a reader
without these properties does not finish. A file longer than 32 MiB fails the comparison; the search
index's first file is 19 MB at this size of the manual.

## Why a script of the record cannot give an element the look of a label

The look of a label is the rules of the adapter's style sheets for the classes of a label
(`pilean-source-linked` and the others) and of a visible standing. With the record, those rules are the
only ones on a page, and no rule can be added. So an element has the look only when it has one of those
classes. The comparison refuses those classes in every place of every page but the renderer's forms, in
every other file, and in every string of the data forms. What is left is a script that builds the class
name itself:

- No script of the record holds a whole class or attribute name of a label (the rule for files that are
  not pages reads them too), and none holds the text `pilean` (measured). The style sheets hold those
  names only as selectors.
- The scripts take text from three places: the page's markup (attributes that the list allows, text),
  the data forms, and the reader (the search box, the saved theme and width in the browser's storage).
  The places where a script of the record turns such text into elements, as read at these pins:
  the hovers (`verso-highlighted-code.js` reads a string of `-verso-docs.json` with `DOMParser` and puts its nodes
  into a tooltip: the comparison holds those strings to the markup rules, so they hold no label class,
  no script, no style and no handler); Tippy (it takes HTML from `data-tippy-…` attributes, which no
  page may have, and from the hovers above); KaTeX (it typesets the text of elements with the class
  `math`, with its `trust` setting off, so the text cannot name a class, a style, an address or a
  picture); the search box, the search page and the page `find/` (they put the index's and the
  cross-references' strings into elements as text, and make addresses from the fields of the table under
  "The addresses of the data", each of which the comparison holds to the form of a path of the site); the
  manual's Source links (an address made from the
  `ideil-source-url`, whose form the comparison requires, and from two attributes).
- A class name put together from parts (a script that joins two strings of the data) is not found by
  reading the strings. The reading of the scripts above found no place that sets a class from data but
  the search results' class of a domain, which the comparison holds to class characters and to no label's
  class.

This part is a reading of the scripts, not a check by a program, and it is the first of the limits
below.

## The limit that remains

After this comparison, a hostile phase A can still do these things, and no step finds them:

1. **Make a script of the record do something that the reading above did not see.** The scripts are the
   record's bytes; the markup and the data that they work on are phase A's, held to the rules above. A
   fault of one of these scripts that turns allowed markup or a data string into an element with a
   label's class, into a script, or into an address outside the site would not be found; the fields that
   the reading found to reach an address are held to a form, and a field that the reading missed is not.
   An `id` of a page can also stand for a global name that a script reads (the scripts then stop or do
   less).
2. **Say a label without the look.** A page can write the words of a label as plain text, show a picture
   of a label (a PNG, a PDF, an SVG figure: the pictures are not looked at), write it into a text file
   (the content of a `.txt` or `.md` file is held to no rule but that it has no class of a label), or
   typeset text and a coloured box with KaTeX. None of these has the classes of a label, so none has the
   rules that the adapter's style gives a label; how near it comes to the look is not measured.
3. **Arrange the record's own classes.** A page can give its elements any class of the record's style
   sheets but a label's. It can hide a whole figure block or cover it with another element (a closed
   `details`, the attribute `hidden` on the element where the list allows it, a class that a recorded
   sheet positions or hides). It cannot change a part of one of the renderer's forms, which are required
   whole. What a block looks like among such elements is not evaluated.
4. **Rely on a browser that does not read HTML as the standard says.** The rules are written for the
   standard's reading of a document (a tag, an attribute in double quotation marks, the text of `script`,
   `style`, `title` and `noscript`). A file is taken for what its suffix says; a browser that guesses the
   kind of a file from its bytes (a text shown as a page) reads other content.
5. **Leave the site.** A link with the scheme `https` or `http` leads to a page that nobody compared; the
   manual has 1,864 such links on its pages, and more in the hovers' texts. A link without a scheme stays
   in the compared site: one from the server's root, to another host, or above the site's root fails.
6. The limits of the figure comparison that are not this note's subject (`release-figure-audit.md`,
   "Known limits"): a crafted compiled file can make the audit print a false line; the pictures, the text
   files and the printed statements are compared with nothing; PILean's rules are read, not shown by a
   theorem.

## The attacks

Each row has a plant in `release-data.py selftest` (`figures_selftest`) and in
`tests/build/release_figures.sh`, with the name given.

| # | Attack | Refused how | Plant |
|---|---|---|---|
| 1 | A style sheet that hides a name | every style sheet file has the record's digest; no page has an inline style | `site-sheet-changed`, `site-style-block` |
| 2 | The look of a label given to an element without the renderer's classes, by a new rule | the same; no page can add a rule | `site-style-lookalike`, `site-style-attribute` |
| 3 | A script that inserts a label when the page opens | no page has an inline script | `site-script-block` |
| 4 | A script file changed by one byte | the record's digest | `site-script-byte` |
| 5 | A script file that the record does not list, loaded or not; a file of the record that is not there | every file of the site is one of the kinds, and every file of the record is in the site | `site-script-extra`, `site-script-unlisted-loaded` (self-test), `site-file-kind`, `site-file-missing` |
| 6 | `@import` of a `data:` sheet | it is a rule of a style sheet: rows 1 and 2 | `site-style-import-data` |
| 7 | A `style` attribute | the attributes of each element are listed | `site-style-attribute` |
| 8 | An SVG with `<style>` or `<script>`, in a page or as a file | `svg` is no element of a page; an SVG file holds the eight elements only | `site-svg-inline`, `site-svg-file-style`, `site-svg-file-script`, `site-svg-file-handler` |
| 9 | `<base href>` to another place, a second one, none | one `<base>` of the page's depth | `site-base-other`, `site-base-second`, `site-base-missing` |
| 10 | An inline handler | no element's list has an event handler | `site-handler`, `site-handler-changed` |
| 11 | A file of the record replaced by a link | the walk of the site refuses a link | `site-asset-link` |
| 12 | `<meta http-equiv>` (a refresh to another page, a policy) | a `<meta>` is a tag of the record | `site-meta-refresh` |
| 13 | `<link>` of another kind (`rel="import"`, a style sheet from another place, `data:`) | the two forms of `<link>` | `site-link-other`, `site-link-data`, `site-link-network` |
| 14 | `<iframe>`, `<object>`, `<embed>`, `<template>`, `<form>` | no element of the list | `site-frame`, `site-object`, `site-embed` |
| 15 | `javascript:`, `data:`, `blob:` in a link, also with character references, capitals or a tab inside | the schemes of `href` | `site-href-javascript`, `site-href-data`, `site-href-reference`, `site-href-tab` |
| 16 | A script with `src` from the network, from `data:`, or with text | the address is a file of the record; no text | `site-script-network`, `site-script-data`, `site-script-src-text` |
| 17 | A script of another type (an import map, a module that names another file) | no page has an inline script, whatever its type; the types of a script with `src` | `site-script-importmap`, `site-script-type` |
| 18 | The data of the hovers with a script, a style, a handler, a label's class, also behind JSON escapes | each string is read as markup | `site-docs-script`, `site-docs-handler`, `site-docs-label`, `site-docs-escape` |
| 19 | The search index or the cross-references as a script that does more than give its value | the data are JSON files of a fixed form, which the recorded scripts fetch | `site-index-code`, `site-index-tail`, `site-xref-code`, `site-data-label` |
| 20 | A page that loads the record's own files in another order, twice, or not at all (the adapter's style left out, a sheet after another); a base or a load inside `noscript`, which the comparison would count and a browser with scripts would not read | the order of a page's loads is a line of the record; `noscript` only in the body and only as the whole recorded element | `site-order`, `site-load-missing`, `site-load-twice`, `site-noscript-base`, `site-noscript-sheet`, `site-noscript-head`, `site-noscript-other`, `site-noscript-load`, `site-noscript-script` |
| 21 | Markup that a browser reads otherwise than the comparison (a tag in capitals, an attribute without quotation marks, a comment, `<!`, an end tag inside a value, text in a title) | the page is plain tags only | `site-tag-capitals`, `site-attribute-bare`, `site-comment`, `site-value-end-tag`, `site-title-markup`; an element that a browser reads in a mode of its own: `site-mode-template`, `-noembed`, `-noframes`, `-xmp`, `-textarea`, `-plaintext`, `-listing`, `-math`, `-select`, `site-frame`, `site-svg-inline` |
| 22 | A font of the record changed (other glyphs for a label's letters) | the record's digest | `site-font-changed` |
| 23 | A file whose name says a picture and whose bytes are a page | the first bytes of a PNG and of a PDF | `site-png-bytes`, `site-pdf-bytes` |
| 24 | An attribute that a script of the record reads (`data-tippy-content`, `data-verso-links`) | the attributes of each element are listed | `site-attribute-tippy`, `site-attribute-links` |
| 25 | A record that is missing, a link, of another form, or without a line that the site needs | the record is read as the other records are, from the folder of the script | `site-record-missing`, `site-record-link`, `site-record-form`, `site-record-short` |
| 26 | Very long or very many tags, values and data (to hold the release) | the bounds above | the self-test's long pages |
| 27 | An address in the scripts' data that leads out of the site (a scheme, another host, a part that leads up), or names a page that is not there, in `xref.json`, in the search index and its parts | the addresses of the data have the form of a path of the site and name a file of the site; the data have their forms | `site-xref-address`, `site-xref-file-address`, `site-xref-host`, `site-xref-up`, `site-xref-gone`, `site-xref-form`, `site-index-address`, `site-index-word`, `site-index-part` |
| 28 | A page with the load order of another kind of page (the script of `find/` on another page; the release's chapter form, without scripts and base, elsewhere) | a line `page` has the pattern of the paths that may have the order | `site-page-path`, `site-page-chapter` |
| 29 | A link without a scheme that leaves the compared site (`//host/…`, `/…`, `../` above the root) | the rules of `a href` | `site-href-host`, `site-href-root`, `site-href-above` |

## What is tested

1. `release-data.py selftest` (`figures_selftest`): a site in the forms above with a record that the
   self-test writes with `site-assets`, one changed copy for each rule of this
   note, the recorder on changed sites, and the long inputs.
2. `tests/build/release_figures.sh`: cases of the rules of this note through the command line, on the
   tracked fixture `tests/fixtures/release-figures` and its record, each with its exact line; the pages
   that `scripts/proved-pages.py` writes, put into the fixture, pass; `scripts/site-assets.txt` has the
   lines of those pages; `site-assets` prints the fixture's tracked record.
3. `tests/build/site_asset_sources.sh` (with its self-test): the record against the files of the pinned Verso and
   PILean and the manual's scripts.
4. `scripts/docs-build.sh` (with its self-test): every build of the manual, with the release's chapter,
   against `scripts/site-assets.txt` (a build of a scratch copy with one more sentence and one more
   figure had the record's lines, with no change of a file of the trusted base); the record is an input
   of the manual's fingerprint, so a changed record is compared again.
5. A mutation check of the rules (not a gate stage, and not repeated for the rules of the JSON data): 116 changes that each remove or weaken one rule of
   `markup_fault`, `site_file_fault`, `svg_fault`, `href_fault`, `site_address`,
   `xref_fault`, `index_fault`, `address_page`, `page_allowed`, `asset_record`, `site_loads_problems`
   and `site_assets`; each makes a case of 1 or 2 fail.

Measured on the manual's site (619 pages, 1,147 files, 122 MB; one machine with other work running):
`figures` 8.9 s (2.6 s without these rules), `site-assets` 5.2 s.

Not tested by a gate: a run by a whole release; a browser (the rules are about the
files, and the reading of what a browser does with them is this note's).
