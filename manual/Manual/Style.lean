/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# The manual's stylesheet

Each page of the manual links this stylesheet after those of Verso and of PILean (the file
`-verso-data/ideil-manual.css`, `Main.lean`). It styles only these elements:

* the elements of `Manual.Meta` (key caps, menu paths, commands, the landing banner, cards,
  callouts)
* the source locations of the API reference (`Manual.ApiMeta`)
* the build footer and the header logo.

The page itself keeps the look of the Manual genre, with its light and dark themes. Colors are
variables. Their light values are on `:root`. Their dark values are under the two triggers that the
dark theme of Verso uses (`html[data-theme="dark"]`, and `prefers-color-scheme: dark` without
`data-theme="light"`). Thus the Light / Dark / Auto switch at the foot of the table of contents
also controls these colors.

The brand colors come from the logo (`IdeilArt.Brand`, drawn by PILean): a tile from teal to navy
with a solid gold turnstile.

## The manual's language

The prose of the manual uses ASD-STE100 Simplified Technical English, the controlled language of
the ASD Simplified Technical English Maintenance Group. The front page of the manual
(`Manual.lean`, the paragraph *The language of this manual*) tells the reader this.
`docs/STYLE.md`, section "The language of the manual", gives the rules for authors. In short:

* Descriptive sentences have at most 25 words, and instructions have at most 20 words.
* Instructions are in the imperative, with one instruction in each sentence.
* The text uses the active voice, the simple tenses and the approved words in their approved
  meaning. It does not use phrasal verbs, and it does not leave out articles.
* A paragraph has one topic and at most six sentences.
* The text uses American spelling.

These are technical names, which the text can use without approval and which do not change:

* Lean identifiers, declarations, namespaces and modules
* files, folders, paths and URLs
* commands, command lines and environment variables
* UI labels, menu names, command names, setting names, and messages that the product shows
* keys and key combinations
* mathematical and logical terms (theorem, lemma, proof, axiom, type, goal)
* the terms of Lean and of IDEiL (elaborator, kernel, tactic, docstring, toolchain, engine,
  worker, infoview)
* format names and the names of products, projects and people.

A UI label or a message keeps the spelling that the product shows. For example, the menu item
"Dark Theme (16 Colours)" keeps its British spelling.
-/

namespace IdeilManual

/-- The variables of one theme, as declarations (`--ideil-…: …;`). -/
private def vars (pairs : List (String × String)) : String :=
  String.join (pairs.map fun (k, v) => s!"  --ideil-{k}: {v};\n")

/-- Light values. -/
private def light : List (String × String) := [
  ("accent", "#0b6c74"), ("accent-strong", "#13285a"), ("gold", "#d99a12"),
  ("surface", "#f5f7f9"), ("border", "#d5dbe1"), ("muted", "#56606b"),
  ("kbd-bg", "#f7f8fa"), ("kbd-border", "#b9c1ca"), ("kbd-shadow", "#9aa4ae"),
  ("note", "#2f6fbd"), ("tip", "#1f8a5c"), ("warning", "#b7791f")]

/-- Dark values. -/
private def dark : List (String × String) := [
  ("accent", "#5cc4cb"), ("accent-strong", "#9fd8ff"), ("gold", "#f4c25b"),
  ("surface", "#1f242c"), ("border", "#363d47"), ("muted", "#9aa5b1"),
  ("kbd-bg", "#2a3039"), ("kbd-border", "#4a5360"), ("kbd-shadow", "#14171c"),
  ("note", "#6ea8f0"), ("tip", "#54c08e"), ("warning", "#e3a64a")]

/-- The stylesheet. -/
def css : String :=
  ":root {\n" ++ vars light ++ "}\n" ++
  "html[data-theme=\"dark\"] {\n" ++ vars dark ++ "}\n" ++
  "@media (prefers-color-scheme: dark) {\n  html:not([data-theme=\"light\"]) {\n" ++ vars dark ++
    "  }\n}\n" ++ rules

where
  /-- The rules (theme-independent: they read the variables). -/
  rules : String := r#"
#logo img { border-radius: 22%; padding: 4px 0; }

/* Key caps: one group per chord, one cap per key. */
.ideil-kbd { white-space: nowrap; }
.ideil-kbd .ideil-chord + .ideil-chord { margin-left: 0.45em; }
.ideil-kbd .ideil-chord kbd {
  display: inline-block; min-width: 1.1em; padding: 0.05em 0.4em; margin: 0 0.08em;
  font: 600 0.82em/1.4 ui-monospace, SFMono-Regular, Menlo, monospace; text-align: center;
  color: inherit; background: var(--ideil-kbd-bg); border: 1px solid var(--ideil-kbd-border);
  border-radius: 5px; box-shadow: 0 1px 0 var(--ideil-kbd-shadow);
}
.ideil-menu { font-weight: 600; white-space: nowrap; }
.ideil-cmd {
  font: 0.88em ui-monospace, SFMono-Regular, Menlo, monospace; padding: 0.05em 0.35em;
  border-radius: 4px; background: var(--ideil-surface); border: 1px solid var(--ideil-border);
  white-space: nowrap;
}

/* The landing banner: the logo beside the title and the tagline. */
.ideil-hero {
  display: grid; grid-template-columns: auto 1fr; column-gap: 1.6rem; align-items: center;
  margin: 0.5rem 0 2rem; padding: 1.6rem 1.8rem; border-radius: 16px; color: #f4f7fb;
  background: linear-gradient(135deg, #0e7c86 0%, #134a73 55%, #13285a 100%);
  box-shadow: 0 6px 24px rgb(19 40 90 / 0.25);
}
.ideil-hero > * { margin: 0.15rem 0; }
.ideil-hero > :first-child { grid-row: span 3; margin: 0; line-height: 0; }
.ideil-hero > :first-child img {
  width: 112px; height: 112px; filter: drop-shadow(0 4px 10px rgb(0 0 0 / 0.35));
}
.ideil-hero > :nth-child(2) {
  font-size: 2.1rem; font-weight: 700; letter-spacing: -0.01em; color: #fff;
}
.ideil-hero > :nth-child(2) strong { color: #ffd479; }
.ideil-hero > :nth-child(3) { font-size: 1.15rem; opacity: 0.95; }
.ideil-hero > :nth-child(4) { font-size: 0.95rem; opacity: 0.8; }
.ideil-hero a:link, .ideil-hero a:visited { color: #ffd479; }
@media (max-width: 640px) {
  .ideil-hero { grid-template-columns: 1fr; text-align: center; }
  .ideil-hero > :first-child { grid-row: auto; }
  .ideil-hero > :first-child img { width: 84px; height: 84px; }
}

/* Cards. */
.ideil-cards {
  display: grid; grid-template-columns: repeat(auto-fit, minmax(18rem, 1fr)); gap: 1rem;
  margin: 1.2rem 0 1.6rem;
}
.ideil-card {
  padding: 1rem 1.15rem; border-radius: 12px; background: var(--ideil-surface);
  border: 1px solid var(--ideil-border); border-top: 3px solid var(--ideil-accent);
}
.ideil-card > * { margin: 0; }
.ideil-card strong:first-child { display: block; margin-bottom: 0.35rem; font-size: 1.08rem; }
.ideil-card strong:first-child a:link, .ideil-card strong:first-child a:visited {
  color: var(--ideil-accent); text-decoration: none;
}
.ideil-card strong:first-child a:hover { text-decoration: underline; }

/* Callouts. */
.ideil-callout {
  margin: 1.2rem 0; padding: 0.75rem 1rem; border-radius: 8px; background: var(--ideil-surface);
  border-left: 4px solid var(--ideil-note);
}
.ideil-callout > :first-child { margin-top: 0; }
.ideil-callout > :last-child { margin-bottom: 0; }
.ideil-callout-tip { border-left-color: var(--ideil-tip); }
.ideil-callout-warning { border-left-color: var(--ideil-warning); }

/* Screenshots: of a dark / light pair, the one matching the page's theme. */
.ideil-shot { margin: 1.4rem 0; text-align: center; }
.ideil-shot img {
  max-width: 100%; height: auto; border-radius: 10px; border: 1px solid var(--ideil-border);
  box-shadow: 0 4px 18px rgb(0 0 0 / 0.18);
}
/* PILean's figures: a screenshot under its callouts looks as a plain screenshot does; the legend
under it numbers its items with discs like the callouts' (Manual.Figures.Legend). */
.pilean-backdrop-img, .pilean-figure-stack .pilean-figure-over .pilean-figure-img {
  border-radius: 10px;
}
.pilean-backdrop-img { border: 1px solid var(--ideil-border); box-sizing: border-box; }
.pilean-figure-stack { width: 100%; }
.ideil-legend ol {
  counter-reset: legend; list-style: none; padding-left: 0; margin: 0.4rem 0 1.4rem;
}
.ideil-legend li {
  counter-increment: legend; position: relative; padding-left: 2.1em; margin: 0.25rem 0;
}
.ideil-legend li::before {
  content: counter(legend); position: absolute; left: 0; top: 0.05em; width: 1.5em; height: 1.5em;
  border-radius: 50%; background: var(--ideil-gold); color: #1d1a12; font-weight: 700;
  font-size: 0.85em; line-height: 1.5em; text-align: center;
}
.ideil-shot figcaption { margin-top: 0.5rem; font-size: 0.9em; color: var(--ideil-muted); }
.ideil-shot figcaption > p { margin: 0; }
.ideil-shot-dark { display: none; }
html[data-theme="dark"] .ideil-shot-dark { display: inline; }
html[data-theme="dark"] .ideil-shot-light { display: none; }
@media (prefers-color-scheme: dark) {
  html:not([data-theme="light"]) .ideil-shot-dark { display: inline; }
  html:not([data-theme="light"]) .ideil-shot-light { display: none; }
}

/* Tables (Verso's `table` directive): ruled rows, compact cells. A table wider than the text
   column scrolls inside its own box, never the page: the table element is a scrolling block and
   its rows (thead and the implicit tbody) stay one table inside it, so the columns line up. Long
   words in a cell may break; one key chord never does (`.ideil-kbd`). */
table.tabular {
  border-collapse: collapse; border-spacing: 0; margin: 1rem 0; width: 100%; max-width: 100%;
  display: block; overflow-x: auto;
}
table.tabular td { overflow-wrap: break-word; }

/* A word that is longer than the line (an address in a docstring, a file name) breaks instead of
   widening the page. A window as narrow as a phone also breaks the name of a command between its
   words. */
main { overflow-wrap: break-word; }
@media (max-width: 700px) { .ideil-cmd, .ideil-menu { white-space: normal; } }

/* A long dotted name in running text
   (`Lean.Server.locationLinksFromInstanceProjection.extractInstances`) wraps instead of widening
   the page. */
main p code.hl.lean.inline { overflow-wrap: anywhere; }

/* The table of contents: a long dotted module name (`Engine.Embedded.CodeActions`) wraps inside
   the column instead of being cut off by the panel's hidden overflow. */
#toc .split-toc td:not(.num), #toc .split-toc > ol { overflow-wrap: anywhere; }

/* The title of a page that is the name of a module is one long word, with a place to break after
   each dot (`Manual.Titles`). On a phone the title is smaller, so that a part of a name fits. */
@media (max-width: 700px) { main h1 { font-size: 1.6rem; } }

/* The header's title, squeezed between the logo and the search box in a narrow window (a web tab
   in IDEiL), shows only its first letters' strokes: hide it there. */
@container header-title (width < 7rem) { .header-title { visibility: hidden; } }
table.tabular th, table.tabular td {
  padding: 0.35rem 0.6rem; border-bottom: 1px solid var(--ideil-border); font-size: 0.93em;
}
table.tabular th { text-align: left; background: var(--ideil-surface); }

/* Source locations of the API reference (`Manual.ApiMeta`): inside IDEiL (`data-lean-links`) a
   link that opens the file read-only, elsewhere the location as text. */
.ideil-src {
  margin: 1.2rem 0 -0.6rem; text-align: right; font-size: 0.8em; color: var(--ideil-muted);
  font-family: var(--verso-code-font-family, monospace);
}
.ideil-src-app { display: none; }
html[data-lean-links] .ideil-src-app { display: inline; }
html[data-lean-links] .ideil-src-text { display: none; }

/* The build footer of every page; the identity is filled in when the app is bundled. */
footer.ideil-build {
  margin: 2.5rem 0 1rem; padding-top: 0.6rem; border-top: 1px solid var(--ideil-border);
  font-size: 0.8em; color: var(--ideil-muted);
}
"#

end IdeilManual
