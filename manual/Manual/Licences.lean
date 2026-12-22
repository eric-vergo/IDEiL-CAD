/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "Licenses" =>
%%%
tag := "licences"
file := "Licences"
htmlSplit := .never
%%%

IDEiL is released under the Apache License 2.0. The app contains third-party software and data
under their own licenses. The license texts are in the app, in
`IDEiL-CAD.app/Contents/Resources/licenses`, and on this page, with the same files in both
locations.
The About panel ({menu}[IDEiL ▸ About IDEiL]) names each component. {file}`docs/THIRD-PARTY.md` in
the source repository of IDEiL tells where each component comes from and what IDEiL uses it for.

* [`IDEiL-Apache-2.0.txt`](licenses/IDEiL-Apache-2.0.txt): IDEiL.
* [`Lean-4-Apache-2.0.txt`](licenses/Lean-4-Apache-2.0.txt): Lean 4 runtime and libraries.
* [`Lake-adaptations.txt`](licenses/Lake-adaptations.txt) credits the Lake commands used
  by the private compiler entry.
* [`Lean-4-bundled-LICENSES.txt`](licenses/Lean-4-bundled-LICENSES.txt): what the Lean toolchain
  bundles, among it GMP's GNU LGPL v3.
* [`GNU-GPL-3.0.txt`](licenses/GNU-GPL-3.0.txt): the GNU GPL v3, which the LGPL v3 (GMP) refers
  to.
* [`mimalloc-MIT.txt`](licenses/mimalloc-MIT.txt): mimalloc (the Lean runtime's allocator).
* [`libuv-MIT.txt`](licenses/libuv-MIT.txt): libuv (the Lean runtime's event loop).
* [`GLFW-zlib.txt`](licenses/GLFW-zlib.txt): GLFW. The app keeps its key table (the macOS key
  codes and the key numbers) as data.
* [`Codicons-CC-BY-4.0.txt`](licenses/Codicons-CC-BY-4.0.txt): Codicons icon font.
* [`Codicons-code-MIT.txt`](licenses/Codicons-code-MIT.txt): Codicons code and CSS.
* [`IDEiL-Apache-2.0.txt`](licenses/IDEiL-Apache-2.0.txt) also contains the license of LeAnTeX.
  This library lays out formulas in the editor and in the blueprint site generator.
  The editor uses the KaTeX fonts. The generator uses New Computer Modern (see below).
* [`KaTeX-MIT.txt`](licenses/KaTeX-MIT.txt) covers the parts of LeAnTeX that come from
  KaTeX 0.19.1. KaTeX 0.16.22 in this manual has the same MIT license.
* [`KaTeX-fonts-OFL-1.1.txt`](licenses/KaTeX-fonts-OFL-1.1.txt): the KaTeX fonts (both versions),
  under the SIL Open Font License 1.1, with the copyright notice and Reserved Font Names the fonts
  state.
* [`VS-Code-MIT.txt`](licenses/VS-Code-MIT.txt): the theme colors of Visual Studio Code.
* [`vscode-lean4-Apache-2.0.txt`](licenses/vscode-lean4-Apache-2.0.txt): vscode-lean4 (Unicode
  abbreviations, infoview colors, and the Unicode input of the search box of the manual). The
  search box uses `@leanprover/unicode-input` 0.1.9 and its input component. The npm record of
  0.1.9, the `package.json` files of both packages and the license file of vscode-lean4 all
  state the Apache License 2.0.
* [`Verso-Apache-2.0.txt`](licenses/Verso-Apache-2.0.txt): Verso (the manual's generator and page
  assets).
* [`marked-MIT.txt`](licenses/marked-MIT.txt): marked 11.1.1 (the slides of the blueprint
  generator).
* [`Popper-MIT.txt`](licenses/Popper-MIT.txt): Popper (the manual's hovers).
* [`Tippy-MIT.txt`](licenses/Tippy-MIT.txt): Tippy.js (the manual's hovers).
* [`elasticlunr-MIT.txt`](licenses/elasticlunr-MIT.txt): elasticlunr (the manual's search).
* [`Verso-search-box.txt`](licenses/Verso-search-box.txt): fuzzysort and the W3C combobox example
  (the manual's search box).
* [`Lean-Language-Reference-Apache-2.0.txt`](licenses/Lean-Language-Reference-Apache-2.0.txt): The
  Lean Language Reference (4.36.0), bundled in Help ▸ Documentation. This is the Apache License 2.0
  of its repository, `leanprover/reference-manual`. The prose has no separate license.
* [`Source-Sans-3-OFL-1.1.txt`](licenses/Source-Sans-3-OFL-1.1.txt),
  [`Source-Serif-OFL-1.1.txt`](licenses/Source-Serif-OFL-1.1.txt),
  [`Source-Code-Pro-OFL-1.1.txt`](licenses/Source-Code-Pro-OFL-1.1.txt): Adobe's Source Sans 3,
  Source Serif and Source Code Pro (the faces of the Reference). They are under the SIL Open Font
  License 1.1, with the notices and the Reserved Font Name the fonts state.
* [`Noto-Sans-Mono-OFL-1.1.txt`](licenses/Noto-Sans-Mono-OFL-1.1.txt): Noto Sans Mono (the
  Reference's code fallback), under the SIL Open Font License 1.1.
* [`Verso-Blueprint-Apache-2.0.txt`](licenses/Verso-Blueprint-Apache-2.0.txt): verso-blueprint, the
  blueprint site generator in the app: Apache 2.0, as its source files state.
* [`SubVerso-Apache-2.0.txt`](licenses/SubVerso-Apache-2.0.txt),
  [`Verso-Slides-Apache-2.0.txt`](licenses/Verso-Slides-Apache-2.0.txt),
  [`Illuminate-Apache-2.0.txt`](licenses/Illuminate-Apache-2.0.txt): SubVerso, verso-slides and
  Illuminate, in the generator.
* [`New-Computer-Modern-License.txt`](licenses/New-Computer-Modern-License.txt): New Computer
  Modern 8.1.1 by Antonis Tsolomitis, unmodified (GUST Font License): the five font files that the
  blueprint site generator typesets formulas with, and the 15 font files that PILean's library in
  the generator sets the text of figures with.
* [`GUST-FONT-LICENSE.txt`](licenses/GUST-FONT-LICENSE.txt): the GUST Font License, the license of
  these fonts.
* [`LPPL-1.3c.txt`](licenses/LPPL-1.3c.txt): the LaTeX Project Public License 1.3c. The GUST Font
  License is this license, with a request to rename modified fonts.
* [`MD4Lean-MIT.txt`](licenses/MD4Lean-MIT.txt), [`md4c-MIT.txt`](licenses/md4c-MIT.txt): MD4Lean
  and md4c, in the generator.
* [`PILean-Apache-2.0.txt`](licenses/PILean-Apache-2.0.txt): PILean. In the app, its PNG codec
  and image operations write the pictures of a scripted run. In the generator, it lays out and
  draws the dependency graph while a site is generated. PILean also supplies the figure script and
  figure files of this manual. Each Lake workspace specifies its revisions in its manifest.
* [`leancad-Apache-2.0.txt`](licenses/leancad-Apache-2.0.txt),
  [`leancad-MIT.txt`](licenses/leancad-MIT.txt): leancad, the CAD kernel by Rouan van der Ende.
  Its license is MIT or Apache 2.0, at the choice of the user. IDEiL uses it under the Apache
  License 2.0. The MIT text has the copyright line. The app holds the compiled modules of its
  `LeanKernel` library and that library as a plugin. The worker of the engine loads the plugin for
  a file that imports the library. The separate measuring program, `cad-measure`, links leancad.
  A private compiler installation includes both license files.
* [`reveal.js-MIT.txt`](licenses/reveal.js-MIT.txt),
  [`highlight.js-BSD-3-Clause.txt`](licenses/highlight.js-BSD-3-Clause.txt): reveal.js and
  highlight.js styles, which verso-slides compiles into the generator.
* [`Source-Sans-Pro-OFL-1.1.txt`](licenses/Source-Sans-Pro-OFL-1.1.txt): Source Sans Pro, the one
  reveal.js theme font in the generator. The build of the generator of IDEiL does not include the
  other theme fonts of verso-slides. These are League Gothic, Lato, Montserrat, Open Sans, News
  Cycle, Quicksand and Ubuntu. Generated sites do not use them.

The `LICENSES` file covers the full Lean toolchain. IDEiL includes only part of it, such as
the GNU Multiple Precision Arithmetic Library (GMP) under the GNU Lesser General Public License
version 3. That license refers to the GNU General Public License version 3 (the separate file
above). The search box of the manual also has its license notices in `-verso-search/licenses.md`.
The Verso pipeline of IDEiL builds the Reference from the `v4.36.0` tag of its repository. The
Reference uses the same Verso assets as this manual. Its fonts also have their license files in its
own `static/fonts` folders. Theorem Proving in Lean is not bundled (the Library links to it).

Books that the Library downloads (Mathematics in Lean) are not part of the app. Get shows the
license of the book (the Apache License 2.0 for Mathematics in Lean) before it downloads anything.
The license file of the book itself is in its folder.
