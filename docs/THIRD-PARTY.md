# Third-party material

IDEiL's own code is Lean (plus the small non-Lean surface ledgered in `docs/PURITY.md`), released under the
Apache License 2.0 (`LICENSE`). Code and data taken from other projects, and the third-party code the
binaries and the app bundle contain, are listed here with their source and licence. The app's About >
Credits panel (`mac/Credits.html`) names each of them.

What ships, checked against a built `dist/IDEiL-CAD.app` (`otool -L`, `nm`, `find Contents`):

- `Contents/Info.plist`, `Contents/PkgInfo` (IDEiL's);
- `Contents/MacOS/IDEiL` and `Contents/MacOS/ideil-engine`: system frameworks and `libc++` /
  `libSystem` only, no bundled dylib; the Lean runtime and libraries, mimalloc, libuv and GMP are
  compiled in, and `IDEiL` also holds PILean's PNG codec and image operations and GLFW's key table as
  data (sections below);
- `Contents/Resources/`: `IDEiL.icns`, `logo.png` and `file-icons.bin` (IDEiL's own pictures, drawn at build time by PILean), `codicon.ttf` (Codicons),
  `Credits.html` (the About panel, IDEiL's text naming every component), `katex/` (KaTeX's fonts and its
  licence), `licenses/` (the licence texts: `vendor/licenses/`, see its `README.md`),
  `docs/html-multi/` (the manual: IDEiL's text and Verso's assets; it carries `licenses/` too),
  `books/reference/` (the Lean Language Reference, see below), `library/catalogue.txt` (the
  Library's catalogue, IDEiL's data),
  `src/` (IDEiL's own source: the Lean, C and Objective-C files, the lakefile, the toolchain and
  manifest files, `LICENSE` and `src/MANIFEST`; no third-party code);
- `Contents/Frameworks/libideil_vbp.dylib`: the blueprint site generator (verso-blueprint with the
  web assets it writes into sites, and PILean, which lays out and draws their dependency graphs;
  section below), run by `Contents/MacOS/ideil-engine-rt`;
- the terminal editor `dist/ideil` next to the app is the same Lean code without the window.

The sections below cover everything in them that is not IDEiL's. The licence texts themselves are in
`vendor/licenses/` (shipped as `Contents/Resources/licenses/` and in the manual's *Licenses* page);
`scripts/bundle-app.sh --test` checks that both copies are complete and that `Credits.html` names
every component.

## vscode-lean4 unicode abbreviations

- File: `vendor/vscode-lean4-abbreviations.json` (unchanged copy, 1865 entries), converted by
  `scripts/gen-abbrev.py` into `Ideil/Lang/AbbrevTable.lean` (sorted, `$CURSOR` turned into a cursor
  offset, wrapped in Lean array literals). `scripts/qa.sh` stage `abbrev-sync` checks the two agree.
- Source: <https://github.com/leanprover/vscode-lean4>, path
  `lean4-unicode-input/src/abbreviations.json`, downloaded 2026-10-25 from
  <https://raw.githubusercontent.com/leanprover/vscode-lean4/master/lean4-unicode-input/src/abbreviations.json>;
  the last commit touching the file at that time was
  `dead846a035f42dc13beb7619ac779538e6ddf6e` (2026-09-30).
- Copyright: the vscode-lean4 contributors.
- Licence: Apache License, Version 2.0 (text below, as in the repository's `LICENSE`). The
  repository has no `NOTICE` file. Modifications: format conversion only, as described above.

To update: download the file again to the same path, run
`python3 -I scripts/gen-abbrev.py vendor/vscode-lean4-abbreviations.json > Ideil/Lang/AbbrevTable.lean`,
and update the commit and date above.

### Apache License 2.0

```
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

```

## VS Code theme colours

- Files: `vendor/vscode-theme/vscode-1.146.0.json` (the product's) and `vscode-1.145.2.json` (the
  earlier values, rebuilt from the generated Lean file), converted by `scripts/gen-theme-vscode.py` into
  `Ideil/UI/ThemeVsCode.lean`; `scripts/qa.sh` stage `theme-sync` checks the two agree. Each file holds
  about 200 colour values per preset (Dark 2026, Dark Modern, Light 2026, Dark+, Light+) and where each
  came from. `docs/design/theme-designer.md`.
- Source: Code - OSS, <https://github.com/microsoft/vscode> (MIT): the built-in themes
  (`extensions/theme-defaults`, `"license": "MIT"`), the colour registry's defaults
  (`src/vs/platform/theme/common/colors`) and the git extension's colours (`extensions/git`,
  `"license": "MIT"`). The values were read from an installed VS Code 1.146.0 (product.json commit
  `69047191fc427f2f92828279aae1d90d8eeda7ab`, read 2026-11-11, nothing written), which is how
  `scripts/gen-theme-vscode.py --refresh` extracts them. The three `lean4.infoView.*` values are the
  vscode-lean4 extension's (0.0.240; Apache 2.0, text above).
- Test fixture: `tests/fixtures/theme-vscode/` is a miniature written by hand for the extractor's
  self-test (a stand-in bundle in the shapes the extractor reads, two small theme files and three
  manifests); it holds no VS Code file.
- Copyright: Microsoft Corporation. Licence: MIT (text in `vendor/vscode-theme/LICENSE`).
- Modifications: values selected and evaluated (registry references and transforms resolved, alpha
  colours pre-blended for the cell grid), not copied as files.
- Ships in: the compiled theme presets of `ideil` / `ideil-gui` (no file is bundled).

To update: `python3 -I scripts/gen-theme-vscode.py --refresh` (writes `vscode-<version>.json` and prints
the slot changes against the product); moving the product to it is a decision (set `PRODUCT`,
regenerate the Lean file and the goldens); update the version, commit and date here.

## VS Code layout and scrolling logic (ported)

- Modules: `Ideil/UI/Wheel.lean` (the wheel's distance and the notch / trackpad classifier).
- Source: Code-OSS <https://github.com/microsoft/vscode>, commit `ba311972`:
  `src/vs/base/browser/ui/scrollbar/scrollableElement.ts` (`MouseWheelClassifier`,
  `SCROLL_WHEEL_SENSITIVITY`, `_onMouseWheel`: 50 per wheel unit, `fastScrollSensitivity` 5,
  `scrollPredominantAxis`, fractions rounded away from zero) and `src/vs/base/browser/mouseEvent.ts`
  (`StandardWheelEvent`'s units); checked against the shipped VS Code 1.145.3 workbench (the scratch
  copy of the parity harness).
- Copyright: (c) 2015 - present Microsoft Corporation. Licence: MIT (text in
  `vendor/vscode-theme/LICENSE`, the same MIT text).
- Modifications: logic ported, not text; the classifier scored in integer quarters and hundredths of a
  step; its "multiple of the previous delta" rule counts only between whole steps (the verdict picks
  the distance here, not only the animation: `docs/design/scrolling.md`); a remainder carried in
  whole rows until the surfaces scroll by points.
- Ships in: `ideil` / `ideil-gui` (compiled).
- Modules: `Ideil/UI/Layout/SplitView.lean` (the split-view layout: a row or a column of panes on a
  resize, a sash drag, a show or hide; the workbench part table).
- Source: Code-OSS <https://github.com/microsoft/vscode>, commit `ba311972`:
  `src/vs/base/browser/ui/splitview/splitview.ts` (`SplitView.layout`, `resize`, `distributeEmptySpace`,
  `relayout`, `distributeViewSizes`, `saveProportions`, `onSashStart`, `onSashChange`,
  `findFirstSnapIndex`, `ViewItem.setVisible`, `LayoutPriority`),
  `src/vs/base/common/arrays.ts` (`pushToStart`, `pushToEnd`); the part limits and priorities from
  `src/vs/workbench/browser/layout.ts` and `src/vs/workbench/browser/parts/` (`sidebarPart.ts`,
  `editorPart.ts`, `editor.ts`, `panelPart.ts`, `auxiliaryBarPart.ts`).
- Copyright: (c) 2015 - present Microsoft Corporation. Licence: MIT (text in
  `vendor/vscode-theme/LICENSE`, the same MIT text).
- Modifications: logic ported, not text; sizes in whole units with exact rational proportions
  (rounded half up, as `Math.round`) instead of floating point; no DOM, sash enablement or Alt-drag.
- Ships in: `ideil` / `ideil-gui` (compiled).
- Modules: `Ideil/UI/SmoothScroll.lean`, `Ideil/UI/RunSmooth.lean` (smooth scrolling: the ease of a scroll
  to its target, which inputs are eased).
- Source: Code-OSS <https://github.com/microsoft/vscode>, commit `ba311972`:
  `src/vs/base/common/scrollable.ts` (`SmoothScrollingOperation`, `createEaseOutCubic`, `createComposed`,
  `setScrollPositionSmooth`'s combine; 125 ms, a composed ease over 2.5 views, its cut at 0.33) and
  `src/vs/base/browser/ui/scrollbar/scrollableElement.ts` (`mouseWheelSmoothScroll`,
  `isPhysicalMouseWheel`); checked against the shipped VS Code 1.145.3 (session `smoothobs` of the parity
  harness: `docs/design/scrolling.md`).
- Copyright: (c) 2015 - present Microsoft Corporation. Licence: MIT (text in
  `vendor/vscode-theme/LICENSE`, the same MIT text).
- Modifications: logic ported, not text; integer positions (whole points from the start), the ease of the
  surfaces other than the editor posted as wheel events of whole points through each surface's own arm.
- Ships in: `ideil-gui` (compiled).
- Modules: `Ideil/UI/FuzzyScore.lean` (the fuzzy score and the query preparation of Go to Symbol in
  Workspace), `Ideil/UI/QuickPick.lean` `QuickPick.wsRank` (the rows' order).
- Source: Code-OSS <https://github.com/microsoft/vscode>: `src/vs/base/common/filters.ts` (`fuzzyScore`,
  `_doScore`, `isPatternInWord`, `_fillInMaxWordMatchPos`, `isSeparatorAtPos`, `isWhitespaceAtPos`,
  `isUpperCaseAtPos`), `src/vs/base/common/fuzzyScorer.ts` (`prepareQuery`, `normalizeQuery`,
  `scoreFuzzy2`), `src/vs/workbench/contrib/search/browser/symbolsQuickAccess.ts` (`doGetSymbolPicks`,
  `compareSymbols`); checked against the shipped VS Code 1.145.3 (its bundle's `fuzzyScore` gives the
  same score on 22,558 pattern and name pairs: `docs/design/search-and-symbols.md`).
- Copyright: (c) 2015 - present Microsoft Corporation. Licence: MIT (text in
  `vendor/vscode-theme/LICENSE`, the same MIT text).
- Modifications: logic ported, not text; codepoint positions instead of UTF-16 code units; lower case
  for ASCII, Latin-1 and Greek; an emoji is not a separator; tables allocated per call.
- Ships in: `ideil` / `ideil-gui` (compiled).

## Codicons (VS Code icon font)

- Files: `vendor/codicons/codicon.ttf` and `vendor/codicons/codicon.css` (unchanged copies), converted by
  `scripts/gen-codicons.py` into `Ideil/UI/Codicon.lean` (name to code point table).
- Source: npm `@vscode/codicons` 0.0.46-24 (fontVersion 1.15), <https://github.com/microsoft/vscode-codicons>,
  downloaded 2026-11-09. sha256 of `codicon.ttf`:
  `3819e4ae4b87350e7c37a5d8f24e71ada2f1f2ee58f7ce5ebc1f88e3c8c38c80`.
- Copyright: Microsoft Corporation.
- Licence: the icons and the font are CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/>); the code and CSS
  are MIT. The texts are in `vendor/codicons/LICENSE` and `vendor/codicons/LICENSE-CODE`.
- Required attribution: "Codicons © Microsoft Corporation, CC BY 4.0, https://github.com/microsoft/vscode-codicons".
- Modifications: none. The font and CSS are unchanged copies; the Lean table is a format conversion.
- Ships in: the GUI app bundle as `IDEiL.app/Contents/Resources/codicon.ttf`, with the attribution in
  `Contents/Resources/Credits.html` (source `mac/Credits.html`), shown by About IDEiL.

To update: see `vendor/codicons/README.md` (`npm pack @vscode/codicons@<ver>`, copy the `dist` files, run
`python3 -I scripts/gen-codicons.py vendor/codicons/codicon.css > Ideil/UI/Codicon.lean`), and update the version,
date and sha256 above.

## KaTeX (the fonts the GUI draws math in)

- Files: `vendor/katex/fonts/*.woff2` (20 fonts; the `.woff`/`.ttf` copies of the release are not vendored) and
  `vendor/katex/LICENSE`, unchanged copies. The GUI draws the formulas that LeAnTeX lays out in
  these fonts. The editor uses no KaTeX JavaScript. The manual has its own copy (see below).
- Source: KaTeX **v0.19.1** (released 2026-10-23), the release asset
  <https://github.com/KaTeX/KaTeX/releases/download/v0.19.1/katex.tar.gz>, downloaded 2026-11-11; sha256 of the
  archive `751e29ffb0c5bc184f08692a0aa905ff86a59ced07f635a27e72a7b7bc53036c` (= the digest GitHub lists for the
  asset). The licence text from the `v0.19.1` tag (`LICENSE`).
- sha256 of the vendored files:
  - `LICENSE` `766ccc1f306c885aa45542a9846bbd0a505b27a0374f146778171c2254ce18e3`
  - the fonts: `shasum -a 256 vendor/katex/fonts/*.woff2` (e.g. `KaTeX_Main-Regular.woff2`
    `c2342cd8b869e01752a9321dc17213fc40d4d04c79688c1d43f2cf316abd7866`); the full list is in
    `docs/design/math-renderer.md`.
- Copyright and licence, two parts. KaTeX's code: Khan Academy and other contributors, MIT (text in
  `vendor/katex/LICENSE`, identical to the `v0.19.1` tag's `LICENSE`); it covers the KaTeX-derived layout compiled
  into the app. KaTeX's fonts
  (`vendor/katex/fonts/*.woff2`): the licence description in each font's own name table (name ID 13) states the
  SIL Open Font License, Version 1.1, "Copyright (c) 2009-2010, Design Science, Inc. (<www.mathjax.org>)
  Copyright (c) 2014-2018 Khan Academy (<www.khanacademy.org>), with Reserved Font Name KaTeX_<Family>."
  (name ID 14: <http://scripts.sil.org/OFL>). All 20 fonts carry this notice, one Reserved Font Name per family
  (AMS, Caligraphic, Fraktur, Main, Math, SansSerif, Script, Size1 to Size4, Typewriter). The text, with that
  notice as the fonts give it, is `vendor/licenses/KaTeX-fonts-OFL-1.1.txt`.
- How this was verified: the name tables of all 20 vendored woff2 files were decoded (WOFF2 header, Brotli
  stream, `name` table) and agree; the `v0.19.1` tag's `README.md` says "KaTeX is licensed under the MIT
  License" and its `fonts/` folder holds only font files (no separate font licence file), so the OFL statement
  rests on the fonts' own metadata, which is where the OFL lets a notice live. The fonts of KaTeX 0.16.22 that the
  manual ships (Verso's `-verso-data/katex/fonts`) state the same notice (checked on `KaTeX_Main-Regular`).
- Required attribution: the MIT notice for the derived layout; for the fonts the copyright notice and the OFL text with
  the fonts (the notice stays in each font's metadata; the text is in `Contents/Resources/licenses/`). Credits
  names "KaTeX © Khan Academy and other contributors, MIT; KaTeX fonts © Design Science, Inc. and Khan
  Academy, SIL Open Font License 1.1".
- Conditions of the OFL when the fonts are bundled: the fonts may be bundled
  and redistributed with software, also commercial, but not sold by themselves; each copy must carry the
  copyright notice and the licence text (as a file, a header or metadata); the fonts and any modified version
  stay under the OFL; a modified version must not use a Reserved Font Name (`KaTeX_*`) without written
  permission; the licence does not apply to documents made with the fonts. IDEiL ships the fonts unmodified
  (no subsetting, no renaming, no format conversion by IDEiL: the woff2 files are the release's own).
- Modifications: none.
- Ships in: the GUI app bundle as `IDEiL.app/Contents/Resources/katex/` (the fonts with `LICENSE`), the attribution
  in `Contents/Resources/Credits.html`, the font licence text in
  `Contents/Resources/licenses/KaTeX-fonts-OFL-1.1.txt`. Size: about 300 KB (fonts 296 KB).

To update: download the release's `katex.tar.gz`, check its sha256 against the release page, copy `fonts/*.woff2`
and the tag's `LICENSE` into `vendor/katex/`, move LeAnTeX to the same release (its metric tables are generated
from it), run `tests/gui/math_*_mouse.txt` and `tests/gui/math_parity.sh`, and update the version, date and hashes
here.

## LeAnTeX

[LeAnTeX](https://github.com/eric-vergo/LeAnTeX) lays out formulas for the editor and the
blueprint site generator. The `leantex` entries in `lake-manifest.json` and
`generator/lake-manifest.json` give their respective revisions.

- LeAnTeX's own code uses the Apache License 2.0. Its `LICENSE` matches
  [the text in the app](../vendor/licenses/IDEiL-Apache-2.0.txt).
- Its parser, layout algorithms and tables include material from KaTeX 0.19.1.
  LeAnTeX lists the sources by module in its `THIRD-PARTY.md`. Its `LICENSE-KaTeX` matches
  [the MIT notice](../vendor/licenses/KaTeX-MIT.txt). Three tables include data from the KaTeX
  fonts. The [font notice](../vendor/licenses/KaTeX-fonts-OFL-1.1.txt) includes the reserved
  names and the SIL Open Font License 1.1.
- The generator uses [New Computer Modern](../vendor/licenses/New-Computer-Modern-License.txt)
  under the GUST Font License (see the generator section below).

## PILean

- What: the project's image library in pure Lean. `ideil-art` (IdeilArt/) uses it at build time to draw
  IDEiL's own pictures: the app icon, the Welcome mark, the disk-image art and the drawn file icons, and
  only those pictures ship from that use. The GUI (`IDEiL`) links its PNG codec and image operations
  (`PILean.Png`, `PILean.Image`), which write the shots of a scripted run (`IdeilGui.Shot`), with the
  licence text `PILean-Apache-2.0.txt`. The blueprint site generator
  links its graph layout and drawing (`PILean.Graph`, with the parts of the library they use), so that
  code is in `Contents/Frameworks/libideil_vbp.dylib` (section on the generator below), with its licence
  text `PILean-Apache-2.0.txt`.
- Source: <https://github.com/eric-vergo/PILean>. The `pilean` entries in the Lake manifests
  give the revisions for the app, proofs, manual and generator. The manual also pins its
  adapter separately as `pilean-verso-manual` in `manual/lake-manifest.json`.
- Authors named in `PILean.lean` include Eric Vergo (Two-Circle Solutions) and Claude (Anthropic).
  The licence is Apache 2.0.

## leancad (the CAD kernel)

- What: a boundary-representation (B-rep) CAD kernel in Lean 4 by Rouan van der Ende. Its
  `LeanKernel` library computes solids from CSG recipes, with exact volumes and areas where a closed
  form exists. The root package requires it (`lakefile.lean`). The app carries its `LeanKernel`
  library for the imports of the user's files (`docs/design/bundled-libraries.md`): the compiled
  modules in `Contents/Resources/lean-libs/leancad/` and the library compiled as a plugin,
  `Contents/Frameworks/libleancad_LeanKernel.dylib`, which the supervised engine's worker loads for
  a file that imports the library. The separate measuring program links the kernel
  statically. The private compiler copies the compiled modules, plugin, measuring program
  and both leancad licence texts from the application. The stub suite's test program
  `ideil-gui-test` imports and links it (`LeanTests/CadKernel.lean`). Its `BrepBench` library and its
  programs, which carry material from other projects, are not built or shipped.
- Its proofs: the packages `space/` and `sketch-proofs/` build leancad's `proofs/` package on the
  developer's machine. It requires [Mathlib](https://github.com/leanprover-community/mathlib4) and
  [LeanCert](https://github.com/alerad/leancert) (copyright 2025 LeanCert Contributors), both under
  the Apache License 2.0, at the revisions in the manifests of the two packages. This repository
  holds no copy of them, and nothing of the three is in the application or in a library that it
  carries.
- Source: <https://github.com/netrondev/leancad>, with the changes below. The `leancad` entries in
  the Lake manifests give the revision and the URL of the fork that holds it,
  `https://github.com/eric-vergo/leancad.git` (branch `ideil-cad`).
- Copyright: (c) 2026 Rouan van der Ende, as its `LICENSE-MIT` states. Its `LICENSE-APACHE` names
  no holder. leancad has no `NOTICE` file.
- Licence: MIT or Apache License 2.0, at the user's option (the last section of its `README.md`).
  IDEiL uses it under the Apache License 2.0: `vendor/licenses/leancad-Apache-2.0.txt` is leancad's
  `LICENSE-APACHE`, and `vendor/licenses/leancad-MIT.txt` is its `LICENSE-MIT` with the copyright
  line, both byte for byte at the pinned revision (`scripts/docs-build.sh` compares them).
- `cadview/CadView/Cad/Cast.lean` adapts the pixel sampling, shading and palette
  of `LeanKernel/Draw.lean` under the same Apache 2.0 license. It uses explicit camera
  axes, exposes the depth and surface and omits volume accumulation.
- Modifications: the pinned revision, `de18e7f`, is upstream's `3c0eb98` with these changes:
  - five compiler warnings removed (two unused bindings named with a leading underscore, an unused
    binding and an unused pattern variable removed, and one reducibility warning turned off for a
    definition that instance search never uses), with no change of behaviour;
  - the root module of the `kernel` program moved, unchanged, from `Main.lean` to
    `LeanKernel/Main.lean` and named in `lakefile.toml`, so that leancad has no top-level module
    `Main` and a package that requires it can have one of its own;
  - surfaces whose numbers are not those of a surface of their kind refused, and so are blocks,
    quadrics, elliptic cylinders, outlines and sectors of no size along a direction;
  - a cone's face whose loop runs through the cone's apex measured;
  - a sign of a measure that exact numbers and enclosures do not decide refused instead of read as
    decided, and the sign of a number times a power of π decided exactly;
  - a mark on each boundary and report that says how its values were found (`Exactness`: exact,
    rounded or approximate), a function that says whether `degrees` rounds an angle
    (`degreesExactness`), and an exact check where a chamfer or a round ends at a slanted face;
  - a refusal that is a structure (`Refusal`: a kind, the sentence, and the surfaces, numbers,
    points and measures it is about) in the place of a sentence;
  - the exact cosine and sine of every halved angle of a multiple of 3°, negative ones included
    (`rooted`),
  - algebraic sums, products, opposites and reciprocals, and exact curves where a ring torus
    meets a plane or certain surfaces of revolution about parallel axes,
  - a reusable cache for surface intersections, recipe marks on operations and angles,
    names for faces and edges from tags in the recipe, and a mark for each measurement,
  - checks on surface frames, outlines, turned profiles, hulls, bounds, edits, offsets, sweeps,
    turns, Boolean combinations and pictures, with repairs to rolled corners, disconnected
    faces, boxes on parts without end and the placement of cavities in STEP files,
  - a test that a number, a surface and a measure have the form that the arithmetic covers, made
    before a report or a sign rests on them, and a report compared with the bounds that the recipe
    alone gives (`Solid.checkedReport`), with a kind of refusal for a contradiction,
  - corners of a crossing kept apart by their exact numbers, the loops of a face followed through
    cusps, apexes and poles, the parts of a face counted by what each loop bounds, and enclosures
    of integrals that hold at any precision,
  - chamfers and rounds that end at what the faces there keep, offsets of outlines whose arcs
    overlap, walls of shells that end at their opening, and refusals where a change along an edge
    reaches past its faces or an axis, or cuts off a part of the solid,
  - two parts measured that lie apart while their boxes touch, and shells of round faces whose rims
    are split and of corners at an opening,
  - faces in STEP files written in a form that other programs read right, or refused,
  - tight bounds on a volume from the recipe alone (`Solid.volumeWithin`), after a test that the
    solid ends inside the box of its recipe (`Solid.heldBy`),
  - lofts through outlines with a smooth or a straight skin (`Loft.through`), by themselves and
    with solids (`Loft.Built`): bounds on their volume, triangles and STEP files,
  - refusals that say what to change and name the operation, and names of single faces that stay with
    their faces,
  - boxes of parts that are shown to hold them (`Solid.owned`), STEP files read back and compared
    with their solid (`Reread.check`), the counts of a solid that has no exact measure
    (`Solid.account`), and a loft that says how sure its volume is (`Loft.stated`),
  - exact arithmetic in steps that Lean's kernel can follow for chamfers, rounds and shells, with
    proved replacements for compiled code (`LeanKernel.Quick`), and an account and a STEP file from a
    boundary that is there already (`Brep.accountOf`, `Brep.step`),
  - STEP files of lofts, with tilted outlines too, compared with the loft (`LeanKernel/LoftUpon.lean`),
    a round of one straight edge that takes away what no ball in the corner reaches, a word of its own
    for lofts whose outlines are joined at places from a direction, and an outline that goes round its
    circle twice refused,
  - features (`feature do`): names of faces and edges that come from the feature and the side of the
    outline, picks by these names, and refusals that name the feature,
  - parts of several bodies (`Bodies`): splits by a solid, a plane or a revolved or extruded profile,
    by several tools in one feature too, solids added to such a part, and bodies kept or left out,
  - recipes of revolved and extruded profiles over few surfaces, which makes later steps faster,
  - faces set back from their places, holes drilled into a face, copies in patterns and mirrored,
  - pipes, threads and smooth outlines as approximate features, each with that mark,
  - bodies of a part that are not shown to be apart named in pairs (`Bodies.overlaps`), a new body
    that may overlap others, and holes in the bodies that the call names,
  - rounds beside balls, arcs and between two cones, and the mark of a rounded number carried from
    a cutter to all bodies of a split.
  The revision also holds new statements and proofs in its `proofs/` package, changes to its
  bench cases, a test script for running leancad's checks locally, `gate.sh`, and its list of
  expected test failures, `known-failures.txt`; IDEiL neither builds nor ships them. The changes are
  under leancad's own terms (MIT or Apache 2.0).

## Lean 4 runtime and libraries (statically linked)

- What: every Lean executable links the toolchain's runtime and the libraries it uses; `IDEiL` and
  `ideil-engine` contain the Lean 4 v4.36.0 runtime, `Init`, `Std` and `Lean` (the elaborator and the
  embedded engine run in-process), linked statically from `~/.elan/toolchains/leanprover--lean4---v4.36.0/lib`.
  The optional private compiler uses a local copy of the pinned toolchain's unmodified
  `bin/lean`, `LICENSE` and `LICENSES`. The original Lake executable and the shared runtime stay in
  the toolchain. The private entry links the pinned Lake library.
- Source: <https://github.com/leanprover/lean4>, release v4.36.0.
- Copyright: Microsoft Corporation, Lean FRO LLC and contributors. Licence: Apache License 2.0 (text
  above; the toolchain's `LICENSE`).
- Also linked statically (the toolchain's `LICENSES` covers the full Lean distribution):
  - mimalloc (Microsoft Corporation, MIT): the runtime's allocator (`_mi_*` symbols).
  - libuv (libuv contributors, MIT): the runtime's event loop (`_uv_*` symbols).
  - GMP, the GNU Multiple Precision Arithmetic Library (Free Software Foundation, LGPL v3 or GPL v2):
    big numbers (`___gmpz_*` symbols). LGPL code linked statically into a distributed binary carries the
    LGPL's relinking obligations (offer the object files or the means to relink against another GMP);
    the Lean toolchain's own binaries are in the same position, and a binary distribution of the app
    has to meet them (`docs/design/gates.md`). The shared-runtime engine worker
    (`libideil_engine.dylib`) holds no GMP: it runs on the copy inside the user's installed
    toolchain (`libleanshared.dylib`), which IDEiL does not distribute; the other binaries still
    carry it statically (`docs/design/engine-worker.md`, section 7). The LGPL v3 text ships in the
    toolchain's `LICENSES` file (`vendor/licenses/Lean-4-bundled-LICENSES.txt`); the GPL v3 it
    refers to is `vendor/licenses/GNU-GPL-3.0.txt`. The MIT texts of mimalloc and libuv are not in
    the toolchain's files; `vendor/licenses/` has them from the projects' repositories
    (2026-11-12; the exact versions the toolchain links are not pinned there).
- Modifications: none. Ships in: both executables.

## Lake command handlers

`CadEntry/Driver.lean` adapts parts of
[`Lake/CLI/Main.lean`](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Main.lean)
and [`Lake/CLI/Serve.lean`](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Serve.lean)
to supply a workspace with a per-module CAD input. Mac Malone wrote the originals
(© 2021 and 2022 respectively). Both carry the Apache 2.0 licence in Lean v4.36.0.
The application and private compiler include `vendor/licenses/Lake-adaptations.txt`
and `vendor/licenses/Lean-4-Apache-2.0.txt`.

## Lean 4 constructor indices

`CadView.Cad.generatedCtorIdx?` in `cadview/CadView/Cad/Weaker.lean` adapts the construction
of a constructor index and its compiled implementation from Lean 4 v4.36.0,
[`Lean/Meta/Constructions/CtorIdx.lean`](https://github.com/leanprover/lean4/blob/v4.36.0/src/lean/Lean/Meta/Constructions/CtorIdx.lean).
The original is by Leonardo de Moura and Joachim Breitner.
Copyright (c) 2025 Lean FRO, LLC. All rights reserved. Apache License 2.0
(`vendor/licenses/Lean-4-Apache-2.0.txt`, included with the private compiler).
The adaptation constructs the expected types and terms for comparison with existing
declarations. It neither adds declarations to Lean nor installs compiled code.

## GLFW's key table (data)

- What: the macOS virtual key codes and the key numbers that IDEiL's key words carry
  (`IdeilGui.NativeKeys.table`, 111 rows; the fixture `tests/fixtures/keys/glfw-cocoa-keycodes.txt`
  holds the same rows). The numbers are GLFW's key numbering (`GLFW_KEY_*`), and the rows are GLFW's
  map from a macOS key code to that numbering (`src/cocoa_init.c`, `createKeyTables`), recorded from
  GLFW 3.x as raylib 6.2 bundles it (`glfwGetKeyScancode` for every key). IDEiL links no GLFW code:
  the native view (`c/ideil_native_keys.m`) looks each key code up in this table.
- Source: <https://github.com/glfw/glfw>; recorded 2026-12-02 from Homebrew's raylib 6.2
  (`libraylib.a`).
- Copyright: Marcus Geelnard, Camilla Löwy. Licence: zlib/libpng; text in
  `vendor/licenses/GLFW-zlib.txt` (raylib 6.2's `src/external/glfw/LICENSE.md`).
- Modifications: the rows are kept as data in Lean; nothing else of GLFW. Ships in: `IDEiL`.
- The window, input and drawing are the system's AppKit, Metal, Core Animation, IOSurface and ImageIO
  frameworks, with no third-party code. The Metal backend's shaders (`c/ideil_r_metal_msl.c`) are
  IDEiL's own (a rounded box's signed distance, and an approximation of erf for its shadow).

## The manual's web assets (Verso)

- What: the manual (`manual/`, a Verso document built by `scripts/docs-build.sh`) is bundled as
  `Contents/Resources/docs/html-multi`; Verso emits its own JavaScript, CSS and fonts next to the pages.
- Source: [Verso](https://github.com/eric-vergo/verso) at the revision in `manual/lake-manifest.json`,
  Apache License 2.0, Lean FRO LLC. Its `vendored-js/README` lists the
  third-party files it redistributes; those that reach the site (the site carries no `marked.min.js`:
  docstring Markdown is rendered when the site is built):
  - KaTeX 0.16.22 (Khan Academy and contributors; code MIT, fonts SIL OFL 1.1 as above): `-verso-data/katex/`
    (JS, CSS, fonts).
  - Popper 2.11.8 (Federico Zivolo; MIT) and Tippy.js 6.3.7 (atomiks; MIT): the hovers.
  - elasticlunr 0.9.5 (Oliver Nightingale, Wei Song; MIT) and fuzzysort 3.1.0 (Stephen Kamenar; MIT):
    the search box; `-verso-search/licenses.md` carries their texts and the W3C combobox example's
    (W3C software licence), shipped with the site.
  - `@leanprover/unicode-input` 0.1.9 and its input component (`-verso-search/unicode-input.min.js`,
    `unicode-input-component.min.js`): the abbreviation input of the search box. Verso records no
    licence for them and has no licence file beside them. Verso's `static-web/search/README.txt`
    tells where they come from. The first file is the npm package `@leanprover/unicode-input` 0.1.9
    as esm.sh bundles it. The second is compiled from `lean4-unicode-input-component/src/index.ts`
    of vscode-lean4 (<https://github.com/leanprover/vscode-lean4>). The licence is Apache-2.0. Three
    sources state it, checked on 2026-12-01:
    - the npm record of version 0.1.9 (<https://registry.npmjs.org/@leanprover/unicode-input>):
      `"license": "Apache-2.0"`, repository `leanprover/vscode-lean4`, no dependencies;
    - the `license` fields of `lean4-unicode-input/package.json` and
      `lean4-unicode-input-component/package.json` in vscode-lean4: `"Apache-2.0"`;
    - the `LICENSE` of vscode-lean4
      (<https://raw.githubusercontent.com/leanprover/vscode-lean4/master/LICENSE>): the Apache
      License 2.0. Its text is the section "Apache License 2.0" above, and the app carries it as
      `vscode-lean4-Apache-2.0.txt`.
- PILean's manual extension (the pinned `pilean-verso-manual` package, PILean's Apache License 2.0,
  `PILean-Apache-2.0.txt`) adds `-verso-data/pilean-explorer.js` and the figure files under
  `-verso-data/pilean-figures/`.
- Modifications: none by IDEiL (Verso's theme and layout changes are the fork's). Ships in:
  `Contents/Resources/docs/html-multi/`. IDEiL's own pieces of the site (its stylesheet as a Lean string,
  `ideil-logo.png`) are IDEiL's.


## The Lean Language Reference (bundled book)

- What: The Lean Language Reference for Lean 4.36.0, bundled as `Contents/Resources/books/reference/`
  and served with the manual in Help ▸ Documentation (`Ideil.Project.Docs`); the only bundled book
  (Theorem Proving in Lean is a Library link until a revision for IDEiL's Lean version
  exists, and nothing of it ships).
- Source: <https://github.com/leanprover/reference-manual>, tag `v4.36.0` (commit
  `496fa422`), fetched shallow by `scripts/books-build.sh --fetch` and built
  offline by it with Verso and SubVerso at the revisions in `manual/lake-manifest.json`.
- Licence: the repository's `LICENSE` is the Apache License 2.0, at repository level; the prose is not
  licensed separately, so the whole book is treated as Apache-2.0. The
  repository has no `NOTICE` file. Text: `vendor/licenses/Lean-Language-Reference-Apache-2.0.txt`
  (identical to the tag's `LICENSE`).
- What else the site carries:
  - its own page assets (`static/`: theme and print styles and scripts, `lean_logo.svg`, screenshots), from
    the same repository, Apache-2.0;
  - fonts in `static/fonts/`, each folder with its licence file: Source Sans 3, Source Serif and Source Code
    Pro (Adobe, Reserved Font Name "Source") and Noto Sans Mono (the Noto Project Authors), all SIL Open
    Font License 1.1; texts in `vendor/licenses/` (`Source-Sans-3-OFL-1.1.txt`, `Source-Serif-OFL-1.1.txt`,
    `Source-Code-Pro-OFL-1.1.txt`, `Noto-Sans-Mono-OFL-1.1.txt`, identical to the site's files);
  - Verso's assets (KaTeX 0.16.22, Popper, Tippy.js, elasticlunr, fuzzysort, the W3C combobox
    example), the same files as the manual's (section above).
- Modifications (to the build copy only, `scripts/books-build.sh`): the analytics script of the page head
  dropped, root-absolute asset paths made relative, the five references into the separate tutorials site made
  plain links to <https://lean-lang.org/doc/tutorials/4.36.0/> (they open in the browser), remote
  cross-reference configuration emptied, and an "Open in Scratchpad" link added after each example
  (`ideil-book-links`, IDEiL's). The fonts are unmodified. Ships in: `Contents/Resources/books/reference/`.

## Mathematics in Lean (downloaded on request, not bundled)

- What: the book *Mathematics in Lean*, a Library item of kind `get`. IDEiL ships none of it.
- Source: <https://github.com/leanprover-community/mathematics_in_lean.git>, the commit
  `cff01285931648054c4fe6817baed0ccd45c0372` (the default branch `master`; the repository has no tags). Its
  `lean-toolchain` is `leanprover/lean4:v4.34.0`.
- Licence: the Apache License 2.0 at repository level (the repository's `LICENSE`, the standard text).
- Use: the Library downloads exactly that commit with `git` into the user's own Library folder, and only after
  the user has accepted the licence shown in Get's dialog; it checks that the commit arrived. What the book's
  Lean files need beyond that (Lean, Mathlib and its dependencies) is not downloaded by Get. The catalogue row
  in `mac/library/catalogue.txt` records the licence and the pin.

## The blueprint site generator (verso-blueprint's `vbp`)

- What: `Contents/Frameworks/libideil_vbp.dylib`, verso-blueprint's `vbp` built as a library on the
  installed Lean toolchain's shared runtime (`generator/`, `scripts/generator-build.sh`;
  `docs/design/blueprint.md`). IDEiL runs it as a child process to write the
  generated blueprint site of a project without a Verso blueprint; it is not linked into IDEiL.
- Source: the `eric-vergo` forks of verso-blueprint, Verso and SubVerso. The revisions are in
  `generator/lake-manifest.json` and in `BUILD-INPUTS.json` under `generator`. The Lake manifest
  pins LeAnTeX, PILean, verso-slides, Illuminate, MD4Lean and the other workspace dependencies
  (ProofWidgets, lean-vir, plausible and Cli). MD4Lean's C wrapper is compiled again with
  `-ffile-prefix-map` so that no builder's path is recorded, and the objects are linked as a library.
- Linked into the library, with the licence each states:
  - verso-blueprint (Lean FRO LLC): `src/VersoBlueprint.lean` and `src/VersoBlueprintVir.lean`
    state the Apache License 2.0. `Verso-Blueprint-Apache-2.0.txt` summarizes their notices
    and includes the Apache 2.0 text from SubVerso's `LICENSE`.
  - Verso, SubVerso, verso-slides, Illuminate (Lean FRO LLC): Apache 2.0, each repository's `LICENSE`
    (`Verso-Apache-2.0.txt`, `SubVerso-Apache-2.0.txt`, `Verso-Slides-Apache-2.0.txt`,
    `Illuminate-Apache-2.0.txt`).
  - MD4Lean (Jz Pan): MIT (`MD4Lean-MIT.txt`), with md4c (Martin Mitáš): MIT (`md4c-MIT.txt`).
  - LeAnTeX: Apache 2.0, with its KaTeX-derived parts under KaTeX's MIT licence (the notices of the
    LeAnTeX section above, which the app already ships).
  - PILean (Eric Vergo, Claude): Apache 2.0 (`PILean-Apache-2.0.txt`, PILean's `LICENSE`). It lays
    out and draws every view of a site's dependency graph while the site is generated; PILean's own
    `THIRD-PARTY.md` names no code of others in it.
- Written into generated pages: verso-blueprint typesets formulas when a site is built and writes
  them as inline SVG whose glyphs are outlines of New Computer Modern fonts (`NewCMMath-Book`,
  `NewCMMath-Bold`, `NewCM10-Book`, `NewCM10-BookItalic`, `NewCM10-BoldItalic`; GUST Font License,
  the LaTeX Project Public License with a request to rename modified versions). The generator reads
  the font files at run time from the folder named by `VERSO_BLUEPRINT_MATH_FONTS`, else from the
  project's `leantex` package. Without them the formulas are left to KaTeX in the browser, with one
  warning.
- Font files compiled into the library: PILean's library holds the 15 files of New Computer Modern
  8.1.1 that LeAnTeX sets the text of a figure with (`LeAnTeX.Fonts.figureFiles`), byte for byte as
  LeAnTeX's `fonts/newcomputermodern/` holds them, and the license texts that PILean writes beside
  the font files of a site (`LeAnTeX.Fonts.licenseTexts`). All 15 are under the GUST Font License
  (`GUST-FONT-LICENSE.txt`; `New-Computer-Modern-License.txt` names the package's fonts under another
  license, none of which is in the library). The complete package is on CTAN, and the archive that
  LeAnTeX's copies come from is
  <https://github.com/eric-vergo/LeAnTeX/releases/download/fonts-newcm-8.1.1/newcomputermodern.zip>
  (SHA-256 `9cc2e55835ab9adac227ccf1b8ed68bc0f73845489ea3533b88a1f56bd05d79a`). The program that
  builds the manual holds them too; it is not in the app.
- Shipped beside the library for that, in `Contents/Resources/fonts/newcomputermodern/`: those five
  font files of New Computer Modern 8.1.1 (Antonis Tsolomitis; CTAN,
  <https://ctan.org/pkg/newcomputermodern>), byte for byte as LeAnTeX's repository holds them at
  the generator's pin (`fonts/newcomputermodern/`, with `fonts/MANIFEST.tsv` giving each file's
  SHA-256), with the package's `License.txt` and `README`; nothing is renamed, subset or changed.
  All five are under the GUST Font License (`License.txt` names the package's fonts that are not:
  `NewCM10-Regular`, the Uncial and the Devanagari fonts, none of which is shipped). The GUST Font
  License is the LaTeX Project Public License 1.3c with a request, not a requirement, to rename
  modified fonts (`New-Computer-Modern-License.txt`, `GUST-FONT-LICENSE.txt`, `LPPL-1.3c.txt`). The bundle carries a
  selection of the package's files; the complete package is at the CTAN address. IDEiL names the
  folder to its generator (`Ideil.Project.SiteGenerator.mathFontsDir?`); the app's own drawing
  does not use these files. `bundle-app.sh --test` checks each file against the generator's
  `leantex` package.
- Web assets compiled into the library and written into every generated site (`-verso-data/`,
  `-verso-search/`):
  - verso-blueprint's own scripts and styles (Apache 2.0, as above), and the dependency graph's
    drawings, SVG files the generator writes (`-verso-data/blueprint-graph/`; no third-party code);
  - Verso's KaTeX 0.16.22, Popper, Tippy.js, elasticlunr, fuzzysort and the W3C combobox
    example, the same files as the manual's (section above).
- Also compiled into the library (verso-slides' slide decks, which the generated sites do not use):
  reveal.js 5.1.0 (Hakim El Hattab; MIT, `reveal.js-MIT.txt`), highlight.js theme styles (Ivan Sagalaev;
  BSD 3-Clause, `highlight.js-BSD-3-Clause.txt`), marked 11.1.1 (MIT, the same text as `marked-MIT.txt`),
  and one reveal.js theme font, Source Sans Pro (Adobe; SIL OFL 1.1, `Source-Sans-Pro-OFL-1.1.txt`).
  verso-slides' other theme fonts (League Gothic, Lato, Montserrat, Open Sans, News Cycle, Quicksand and
  Ubuntu) are **not shipped** (IDEiL ships a font only together with its licence text): `scripts/generator-build.sh` leaves them out of the
  generator's copy of verso-slides (a sparse checkout; generated sites do not use them), and
  `scripts/bundle-app.sh` (`slide_font_problems`) fails a bundle in which any of their files appears.
- Not shipped: the Lean runtime (the library binds to the user's installed toolchain, checked against the
  hashes compiled into IDEiL, as the engine worker does).
- Test fixture: `tests/fixtures/blueprint/_out/site/html-multi/` holds five small pages and data
  files in the shape of verso-blueprint's output for the fixture's own `A.lean` (generated output
  cut down for the tests that read a built site; no verso-blueprint source).

## Colour-science constants

- File: `Ideil/Core/Color.lean` (IDEiL's own code; the constants below are written into it).
- OKLab: the two conversion matrices between linear sRGB and OKLab, from Björn Ottosson's post
  <https://bottosson.github.io/posts/oklab/> (read 2026-11-13). The post says its code "is available in
  public domain" and also under MIT. No licence text is required; the module docstring names the source.
- CSS Color 4 (<https://www.w3.org/TR/css-color-4/>): the gamut-mapping procedure and its constants (JND
  0.02, ε 0.0001), reimplemented from the specification's prose, no code copied.
- WCAG 2 (<https://www.w3.org/WAI/WCAG22/Understanding/contrast-minimum.html>): the relative-luminance
  coefficients and the contrast-ratio formula.
- Not included: the colour-vision-deficiency matrices of Machado, Oliveira and Fernandes (2009).
  IDEiL carries no copy of them, and `Ideil.Core.Color.cvdMatrix?` answers `none`.
- Ships in: the compiled `ideil` / `ideil-gui` (no file is bundled).
