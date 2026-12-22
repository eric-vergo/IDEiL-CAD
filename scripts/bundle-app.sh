#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# Build dist/IDEiL-CAD.app (macOS, Apple Silicon): the editor's window as a double-clickable app. The
# bundle's folder name is the app's name (scripts/release-data.py bundle-name, the CFBundleName of the
# bundle's description; Ideil/Core/AppIdentity.lean is its home, scripts/app_identity.py check-source
# checks that they agree, and check-bundle checks every bundle this script assembles).
#
#   bash scripts/bundle-app.sh [--flavour product|test] [--test] [--test-only] [--dmg] [--install]
#                              [--no-docs] [--no-books] [--no-generator] [--out DIR]
#                              [--provenance-only]
#
# The assembly is scripts/release-build.sh --bundle, run before this script sources anything: the
# release's three phases on this checkout's tracked files (docs/design/proofs-package.md, "The
# release in three phases"). Phase A runs the repository's untrusted steps in the sandbox of
# scripts/phase-a.sb (the art tool, the manual, the books, the generator, and for the test flavour
# the test build) in phase A's own copy of this checkout (its tracked files as they are, a git index
# of them, and APFS clones of its build folders), writing and reading only that copy, so this
# checkout's own build folders are not updated by a bundle; phase B is
# the sealed build (scripts/sealed-build.sh, its directory kept in <out>/.sealed as `<root> <dir>`;
# the one an earlier bundle kept is removed by the bounded removal); phase C assembles the bundle
# by trusted scripts from the sealed build's five programs and libraries (ideil-gui-product,
# ideil-product, ideil-engine, libideil_engine.dylib, ideil-engine-rt; never this checkout's
# .lake) and from phase A's data, checked against its manifest, and ends with the final
# verification (every program against SEAL's normalised digest, the data, the output manifest,
# and with --dmg the disk image attached read-only). The bundle's other files are data (the
# pictures by ideil-art, the manual, the books, the catalogue, the licences, the source) or the
# blueprint site generator, a library the shared-runtime launcher runs in its own process
# (docs/design/proofs-package.md, "What the release bundles"). The test flavour takes its programs
# from phase A's test build, made in phase A's own copy of the checkout (the checkout's build folder
# is not written), as the suites run them: it is not covered by the claim,
# and is never written into dist/ itself or into a disk image.
#
# Two flavours of one tree (docs/design/product-build.md, lakefile.lean "Two builds of one
# tree"): the product (the default; dist/) is what a user gets: it honours no test hook
# (Ideil.Rt.TestHooks) and links none of the C test objects, which scripts/product-check.sh static
# checks before the bundle is signed; the test build (--flavour test, --test; dist/test/) is the same
# app with the hooks, for the suites and the bundle's own checks (--test). Only the product goes into a
# disk image or /Applications.
#
# Contents/MacOS/IDEiL      lake build ideil-gui-product (test build: ideil-gui), renamed: the
#                           executable that CFBundleExecutable names.
#                           c/ideil_gui_cocoa.m takes the Finder document (Apple Event: a file or
#                           a folder; none: the Welcome tab) before the Lean thread starts
#                           (docs/MAC-APP.md). It links system frameworks only (AppKit, Metal,
#                           WebKit); a build that names a Homebrew path is refused.
# Contents/MacOS/ideil-engine  the built-in engine worker (`ideil-engine --serve`): the supervised
#                           engine's fallback, statically linked
# Contents/MacOS/ideil-engine-rt  the shared-runtime worker's launcher (c/ideil_engine_rt.c, plain C)
# Contents/Frameworks/libideil_engine.dylib  the engine library the launcher runs on the installed
#                           toolchain's shared runtime, after the supervisor checked that runtime
#                           against the hashes compiled into the app (Ideil.Engine.SharedRuntime;
#                           docs/design/engine-worker.md)
# Contents/Frameworks/libideil_vbp.dylib  the blueprint site generator (verso-blueprint's `vbp`, from
#                           the project's forks at the revisions generator/lake-manifest.json pins),
#                           built by scripts/generator-build.sh offline as a library on the toolchain's
#                           shared runtime and run by ideil-engine-rt after the same runtime check
#                           (Ideil.Project.SiteGenerator; docs/design/blueprint.md);
#                           its third-party notices are in licenses/ and Credits.html
# Contents/Resources/fonts/newcomputermodern/  the five New Computer Modern font files the generator
#                           typesets formulas with (GUST Font License), unmodified from the
#                           generator's leantex package, with the package's License.txt and README
#                           (Ideil.Project.SiteGenerator.mathFontsDir?); not with --no-generator;
# Contents/Resources/       IDEiL.icns (ideil-art iconset, packed by iconutil), logo.png (the
#                           Welcome page's mark, found by IdeilGui.Native.logoPath) and
#                           file-icons.bin (the drawn file icons, IdeilGui.FileIconStore); all
#                           drawn by PILean at build time (IdeilArt, lake targets ideil-art-logo
#                           and ideil-art-icons);
#                           codicon.ttf (vendor/codicons, CC BY 4.0; the pixel chrome's icons,
#                           found by IdeilGui.Native.codiconPath) and Credits.html (mac/, the About
#                           panel's credits with the Codicons attribution);
#                           katex/ (vendor/katex: KaTeX 0.19.1's fonts, OFL 1.1, and KaTeX's
#                           MIT licence, which also covers the KaTeX-derived layout LeAnTeX
#                           compiles into the app; LeAnTeX draws the formulas in these fonts,
#                           found by IdeilGui.Native.mathFontsDir);
#                           licenses/ (vendor/licenses: the licence texts of IDEiL and of every
#                           third-party component the bundle contains, with its README index);
#                           docs/html-multi (the IDEiL manual, manual/ built by
#                           scripts/docs-build.sh, which skips the build when manual/_out is
#                           fresh; Help ▸ Documentation serves it, found by
#                           Ideil.Project.Docs.locate);
#                           books/reference (the Lean Language Reference 4.36.0, the one bundled
#                           book: scripts/books-build.sh builds it offline from its
#                           pinned source into IDEIL_BOOKS_DIR, default .lake/books, and skips the
#                           build when the site is fresh; Help ▸ Documentation serves it with the
#                           manual, Ideil.Project.Docs.sites; its licence texts are in licenses/);
#                           library/catalogue.txt (mac/library/catalogue.txt: the Library's rows,
#                           found by Ideil.Project.Library.locateCatalogue);
#                           src/ (the production source: the Lean, C and Objective-C files, the
#                           lakefile, toolchain, manifest and LICENSE, with src/MANIFEST, written by
#                           scripts/identity.sh source; the manual's source links open these files
#                           read-only, found by Ideil.Project.OwnSource.locate);
#                           BUILD-INPUTS.json and BUILD-OUTPUTS.json (scripts/build-manifest.py;
#                           docs/design/build-manifests.md): what went into this build
#                           (its flavour, source, toolchain, compilers, SDK, settings) and
#                           the hash of every file that came out of it
# <out>/ideil               the terminal editor (lake build ideil-product; test build: ideil), stamped
#                           with the same identity (not part of the app; the terminal editor of this
#                           build)
# <out>/ideil-engine, <out>/ideil-engine-rt, <out>/libideil_engine.dylib, <out>/lean-libs  relative
#                           symbolic links into the bundle (scripts/build-manifest.py beside): the
#                           terminal editor runs the app's supervised worker, one binary with one
#                           signature, found beside it (Ideil.Engine.Supervised.findWorker), and offers
#                           the libraries that come with the app (Ideil.Project.Bundled.locate). A copy of <out> keeps them; the
#                           terminal editor moved away from the app finds no worker and uses the
#                           embedded engine, and says so once (`supervisedFallbackMessage`)
# The build identity (scripts/identity.sh): `<version> (commit …, source …, Lean …, <date>)`,
# computed from the shipped source and the input manifest (`inputs …`: the hash of
# BUILD-INPUTS.json); stamped into Contents/MacOS/IDEiL, ideil-engine and <out>/ideil (the links
# beside <out>/ideil lead to the bundle's stamped worker and are not stamped themselves)
# (`--version` prints it), written into Info.plist (IDEiLBuildIdentity), Credits.html (the About
# panel) and every page of the bundled manual (its footer and the "This Build" page), and named by
# src/MANIFEST. The binaries in .lake/build/bin stay unstamped, so a build never depends on the
# commit.
# Provenance (scripts/build-manifest.py): no shipped binary may hold a `/Users/` path but the Lean
# toolchain's own (its release build's source paths in lib/lean/*.a); BUILD-OUTPUTS.json is written
# after the identity is stamped into the pages and before the bundle is signed (the signature seals
# it), with every Mach-O file hashed normalised (signature cut off, identity slot reset), and the
# signed bundle is checked against it. The bundled manual's Source links point at the commit the
# bundle is built from (`blob/<commit>`; `main` for a dirty tree: scripts/identity.sh srclinks);
# the manual in manual/_out keeps `main`.
# Lean is separate. Without Lean 4.36.0, editing and recovery work and the app explains
# which checks are unavailable.
# --flavour product|test   which build to bundle (default product; test: --out defaults to dist/test)
# --test   the test build (--flavour test), then checks the app's identity (scripts/app_identity.py
#          check-bundle: the bundle's name, identifier, executable and About line) and that the
#          binaries, Info.plist, Credits.html (with
#          the Codicons, KaTeX and the SIL Open Font License of KaTeX's fonts), the manual and
#          src/MANIFEST carry one
#          identity and that the manifest matches the shipped files; then
#          opens the app on a copy of tests/fixtures/ok.lean twice (document event, argv), then runs
#          tests/gui/bundle_manual_source.txt on the app's executable (the manual's source link opens the
#          shipped file read-only), and with the Reference bundled checks its site, the catalogue and
#          the notices (books_problems) and runs tests/gui/app-flows.sh bundle-books on the app (the Reference
#          offline, a link inside it, Open in Scratchpad, the tutorials in the browser, the Library),
#          each run closing itself after IDEIL_GUI_QUIT_MS and leaving a canvas PNG; the
#          assembly runs without the GUI lock, the two launches (they activate the app) under it
#          (scripts/gui-lock.sh, re-entrant when the caller holds it)
# --test-only  the --test checks on the existing test bundle in --out (no assembly; scripts/accept.sh
#          assembles in its lock-free phase and tests in its locked tail)
# --dmg    is refused in this checkout (exit 2): scripts/dmg-build.sh puts the app into the image as
#          IDEiL.app, the installed IDEiL's name. Elsewhere it also writes
#          dist/IDEiL-<version>-arm64.dmg and its .sha256 (the product only): the designed
#          window (the Blueprint drafting sheet, two 128-point icons, the app icon on the volume) built
#          from the finished, signed bundle by scripts/dmg-build.sh and checked as shipped; the image
#          is not covered by BUILD-OUTPUTS.json, which describes the bundle inside it
# --install is refused in this checkout (exit 2): nothing is installed into /Applications by a
#          script here; a checked bundle is copied there by hand
# --no-docs leaves the manual out (Help ▸ Documentation then says it is not built), and the books
#          with it (they are served with the manual)
# --no-books leaves the Reference out (the Library then says it is not in this build)
# --no-generator leaves the blueprint site generator out (a project without a Verso blueprint then
#          needs IDEIL_BLUEPRINT_GENERATOR or its own VersoBlueprint build for a generated site); without
#          it a pinned package of the generator missing from this machine stops the build
# --provenance-only  the provenance checks on the existing bundle in --out (both manifests against
#          the bundle, no home path in a binary, the manual's Source links); scripts/accept.sh
# Local ad hoc signing only. A named CODESIGN_IDENTITY or IDEIL_SIGN_IDENTITY is refused.
# Exit status: 0 on success, 1 on a failed step, 2 on a bad option or off macOS.
# Shell, not Lean: it orchestrates lake, install_name_tool, codesign, hdiutil, open and cp to
# assemble a bundle, and must work before any IDEiL binary exists.
set -eu
# unstamped_pages DIR: prints how many HTML files under DIR still carry the unstamped identity
# between its markers (the "This Build" page also quotes the words in its prose; BSD grep takes
# options only before `--`; after it, `--include` would be read as a file name).
unstamped_pages() {
  grep -rlF --include='*.html' -- '<!--ideil-identity-->development build, not stamped' "$1" \
    | wc -l | tr -d ' '
}
# licence_problems APP DOCS: prints what is wrong with the licence texts in bundle APP: a file of
# vendor/licenses missing or different in Contents/Resources/licenses (and, DOCS=1, in the manual's
# licenses/ or unlinked from its Licences page), a vendored copy that differs from its source in
# this repository, a component Credits.html does not name. Nothing when all is well.
licence_problems() {
  local r="$1/Contents/Resources" f n
  for f in vendor/licenses/*; do
    n="$(basename "$f")"
    cmp -s "$f" "$r/licenses/$n" || echo "Contents/Resources/licenses/$n missing or different"
    if [ "$2" = 1 ]; then
      cmp -s "$f" "$r/docs/html-multi/licenses/$n" || echo "docs/html-multi/licenses/$n missing or different"
      [ "$n" = README.md ] || grep -qF -- "licenses/$n" "$r/docs/html-multi/Licences/index.html" 2>/dev/null \
        || echo "the manual's Licences page does not link licenses/$n"
    fi
  done
  while read -r copy src; do
    [ -f "$src" ] || continue
    cmp -s "vendor/licenses/$copy" "$src" || echo "vendor/licenses/$copy differs from $src"
  done <<'COPIES'
IDEiL-Apache-2.0.txt LICENSE
Codicons-CC-BY-4.0.txt vendor/codicons/LICENSE
Codicons-code-MIT.txt vendor/codicons/LICENSE-CODE
KaTeX-MIT.txt vendor/katex/LICENSE
VS-Code-MIT.txt vendor/vscode-theme/LICENSE
COPIES
  # Compare with the installed toolchain even on a build without a manual. A common stale
  # notice in vendor, the bundle and the site would pass the copy checks above.
  cmp -s vendor/licenses/Lean-4-Apache-2.0.txt "$IDEIL_SUITE_TOOLCHAIN_DIR/LICENSE" \
    || echo "Lean-4-Apache-2.0.txt differs from the pinned toolchain's LICENSE"
  cmp -s vendor/licenses/Lean-4-bundled-LICENSES.txt "$IDEIL_SUITE_TOOLCHAIN_DIR/LICENSES" \
    || echo "Lean-4-bundled-LICENSES.txt differs from the pinned toolchain's LICENSES"
  if [ "$2" = 1 ]; then
    python3 -I scripts/notice-check.py manual "$r/docs/html-multi/Licences/index.html" 2>&1 \
      || echo "could not confirm the manual's LeAnTeX credit"
  fi
  python3 -I scripts/notice-check.py credits "$r/Credits.html" 2>&1 \
    || echo "could not confirm the LeAnTeX credit in Credits.html"
  for n in "Lean 4" mimalloc libuv GMP GLFW PILean Codicons \
      KaTeX "Visual Studio Code" vscode-lean4 Verso marked Popper Tippy elasticlunr fuzzysort \
      "Lean Language Reference" "Source Sans 3" "Source Serif" "Source Code Pro" "Noto Sans Mono"; do
    grep -qF -- "$n" "$r/Credits.html" || echo "Credits.html does not name $n"
  done
  grep -qF -- "Contents/Resources/licenses" "$r/Credits.html" || echo "Credits.html does not say where the licence texts are"
}
# books_problems APP: prints what is wrong with the bundled Reference in bundle APP (nothing when all
# is well): the site missing, incomplete or different from the build's (IDEIL_BOOKS_DIR), a script or
# stylesheet from the network, a book other than the Reference, a font licence text that
# differs from the site's own, Credits.html or the catalogue not naming what ships.
books_problems() {
  local r="$1/Contents/Resources" b="$1/Contents/Resources/books" site n f
  site="${IDEIL_BOOKS_DIR:-$root/.lake/books}/site/reference"
  [ -s "$b/reference/index.html" ] || { echo "books/reference/index.html missing"; return; }
  [ "$(ls -A "$b")" = reference ] || echo "books/ holds more than the Reference: $(ls -A "$b" | paste -sd' ' -)"
  n="$(find "$b/reference" -name index.html | wc -l | tr -d ' ')"
  [ "$n" -ge 200 ] || echo "books/reference has $n pages, not the Reference's 235"
  if [ -d "$site" ]; then diff -rq "$site" "$b/reference" >/dev/null || echo "books/reference differs from $site"; fi
  if grep -rlE --include='*.html' -- '<(script|link)[^>]*(src|href)="(https?:)?//' "$b/reference" | grep -q .; then
    echo "books/reference loads a script or stylesheet from the network"
  fi
  for f in source-sans/LICENSE.md=Source-Sans-3-OFL-1.1.txt source-serif/LICENSE.md=Source-Serif-OFL-1.1.txt \
      source-code-pro/LICENSE.md=Source-Code-Pro-OFL-1.1.txt noto-sans-mono/OFL.txt=Noto-Sans-Mono-OFL-1.1.txt; do
    cmp -s "$b/reference/static/fonts/${f%%=*}" "$r/licenses/${f#*=}" || echo "licenses/${f#*=} differs from the Reference's static/fonts/${f%%=*}"
  done
  [ -s "$r/licenses/Lean-Language-Reference-Apache-2.0.txt" ] || echo "licenses/Lean-Language-Reference-Apache-2.0.txt missing"
  grep -qF -- "The Lean Language Reference (4.36.0)" "$r/Credits.html" || echo "Credits.html does not name the Lean Language Reference"
  grep -qF -- "Apache 2.0 at repository level (the prose is not licensed separately)" "$r/Credits.html" \
    || echo "Credits.html does not give the Reference's licence"
  ! grep -qF -- "Theorem Proving" "$r/Credits.html" || echo "Credits.html names Theorem Proving in Lean, which is not bundled"
  cmp -s mac/library/catalogue.txt "$r/library/catalogue.txt" || echo "library/catalogue.txt missing or different"
  python3 -I -c 'import re, sys
t = open(sys.argv[1], encoding="utf-8").read()
kind = lambda i: (re.search(r"^\[" + i + r"\]\n(?:[^\[].*\n)*?kind = (\w+)", t, re.M) or [None, ""])[1]
if kind("reference") != "included": print("the catalogue does not list the Reference as included")
if kind("tpil") != "link": print("the catalogue does not list Theorem Proving in Lean as a link")' "$r/library/catalogue.txt" 2>/dev/null
}
# provenance_check APP OUT DOCS GUI TUI: the bundle's manifests and binaries (see the header): both
# manifests valid and matching the bundle (scripts/build-manifest.py check, the executables against
# the build's own GUI, TUI and engine), no home path in a binary, the terminal editor's worker the
# bundle's own (scripts/build-manifest.py beside), and (DOCS=1) the manual's Source
# links where BUILD-INPUTS.json says, at the commit for a clean tree, while manual/_out links `main`.
# Prints one `provenance:` line; status 1 on a failure.
provenance_check() {
  local app="$1" out="$2" bins want got b=. flavour=test
  [ "$4" != ideil-gui-product ] || flavour=product
  local reference=()
  # the product's binaries are the sealed build's (the one this bundle was made from)
  if [ "$4" = ideil-gui-product ]; then
    b="$(awk '{ print $2 }' "$out/.sealed" 2>/dev/null)/src"
    [ -d "$b/.lake/build/bin" ] || { echo "   provenance: FAIL (the sealed build this product bundle came from is gone: $b)"; return 1; }
    reference=(--reference "$b/.lake/build/cad-inventory.json")
  fi
  python3 -I -S scripts/cad-delivery.py installed "$flavour" "$IDEIL_SUITE_TOOLCHAIN_DIR" \
    --app "$app" --terminal "$out/ideil" ${reference[@]+"${reference[@]}"} \
    || { echo "   provenance: FAIL (CAD inputs)"; return 1; }
  # Test hosts pin signed inputs in the private assembly. Compare with its recorded links.
  local same=()
  if [ "$flavour" = product ]; then
    same=(--same "Contents/MacOS/IDEiL=$b/.lake/build/bin/$4" --same "Contents/MacOS/ideil-engine=$b/.lake/build/bin/ideil-engine"
      --same "Contents/MacOS/cad-entry=$b/.lake/build/bin/cad-entry" --same "Contents/MacOS/cad-measure=$b/.lake/build/bin/cad-measure"
      --same "Contents/Frameworks/libideil_engine.dylib=$b/.lake/build/lib/libideil_engine.dylib" --same "ideil=$b/.lake/build/bin/$5")
  fi
  python3 -I scripts/build-manifest.py check "$app" --current --extra "ideil=$out/ideil" \
    ${same[@]+"${same[@]}"} \
    --same "Contents/MacOS/ideil-engine-rt=$b/.lake/build/bin/ideil-engine-rt" | sed 's/^/   /'
  [ "${PIPESTATUS[0]}" = 0 ] || { echo "   provenance: FAIL (the manifests do not match the bundle)"; return 1; }
  bins=("$app/Contents/MacOS/cad-entry" "$app/Contents/MacOS/cad-measure" "$app/Contents/MacOS/IDEiL" "$app/Contents/MacOS/ideil-engine" "$app/Contents/MacOS/ideil-engine-rt" "$out/ideil")
  if [ -d "$app/Contents/Frameworks" ]; then
    while IFS= read -r f; do bins+=("$f"); done < <(find "$app/Contents/Frameworks" -type f)
  fi
  python3 -I scripts/build-manifest.py paths "${bins[@]}" | sed 's/^/   /'
  [ "${PIPESTATUS[0]}" = 0 ] || { echo "   provenance: FAIL (a binary names a home path)"; return 1; }
  python3 -I scripts/build-manifest.py beside "$out" "$app" | sed 's/^/   /'
  [ "${PIPESTATUS[0]}" = 0 ] || { echo "   provenance: FAIL (the terminal editor's worker is not the bundle's)"; return 1; }
  if [ "$3" = 1 ]; then
    want="$(manifest_field "$app" source.manual_source_links)"
    got="$(bash scripts/identity.sh links "$app/Contents/Resources/docs/html-multi")"
    [ "$got" = "$want" ] || { echo "   provenance: FAIL (the manual links $got, BUILD-INPUTS.json says $want)"; return 1; }
    if [ "$want" != blob/main ] && grep -rqF --include='*.html' -- '/blob/main"' "$app/Contents/Resources/docs/html-multi"; then
      echo "   provenance: FAIL (a page of the bundled manual still links blob/main)"; return 1
    fi
    if [ -f manual/_out/html-multi/index.html ] && [ "$(bash scripts/identity.sh links manual/_out/html-multi)" != blob/main ]; then
      echo "   provenance: FAIL (the local manual, manual/_out, does not link blob/main)"; return 1
    fi
  fi
  echo "   provenance: PASS (the $(manifest_field "$app" flavour) build, $([ "$(manifest_field "$app" source.dirty)" = True ] && echo dirty || echo clean) tree; manifests match; no home path in ${#bins[@]} binaries$([ "$3" = 1 ] && echo "; Source links $got"))"
}
# manifest_field APP KEY: the value at the dotted KEY of APP's BUILD-INPUTS.json (empty if absent)
manifest_field() {
  python3 -I -c 'import json, sys
v = json.load(open(sys.argv[1]))
for k in sys.argv[2].split("."): v = v.get(k, "") if isinstance(v, dict) else ""
print(v)' "$1/Contents/Resources/BUILD-INPUTS.json" "$2" 2>/dev/null || true
}
# The font files the generator typesets formulas with (verso-blueprint's `Informal.StaticMath.fontFiles`).
math_fonts="NewCMMath-Book.otf NewCMMath-Bold.otf NewCM10-Book.otf NewCM10-BookItalic.otf NewCM10-BoldItalic.otf"
# generator_problems APP: prints what is wrong with the blueprint site generator in bundle APP (nothing
# when all is well): the library missing (the release checked it against the phase-A manifest), not runnable
# by the launcher on the installed toolchain's runtime, without code-site; a licence text of its
# components missing or different from its source (when generator/.lake/packages is there); a
# component Credits.html does not name.
generator_problems() {
  local r="$1/Contents/Resources" lib="$1/Contents/Frameworks/libideil_vbp.dylib" p=generator/.lake/packages f n
  [ -s "$lib" ] || { echo "Contents/Frameworks/libideil_vbp.dylib missing"; return; }
  "$1/Contents/MacOS/ideil-engine-rt" "$("$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" --print-prefix)/lib/lean" "$lib" --help 2>&1 | grep -q 'vbp code-site' \
    || echo "ideil-engine-rt does not run libideil_vbp.dylib's code-site on the installed toolchain"
  for f in SubVerso-Apache-2.0.txt=subverso/LICENSE Verso-Slides-Apache-2.0.txt=verso-slides/LICENSE \
      Illuminate-Apache-2.0.txt=illuminate/LICENSE MD4Lean-MIT.txt=MD4Lean/LICENSE md4c-MIT.txt=MD4Lean/md4c/LICENSE.md \
      IDEiL-Apache-2.0.txt=leantex/LICENSE KaTeX-MIT.txt=leantex/LICENSE-KaTeX \
      PILean-Apache-2.0.txt=pilean/LICENSE \
      reveal.js-MIT.txt=verso-slides/vendor/reveal.js/LICENSE highlight.js-BSD-3-Clause.txt=verso-slides/vendor/highlight.js/LICENSE \
      Source-Sans-Pro-OFL-1.1.txt=verso-slides/vendor/reveal.js/dist/theme/fonts/source-sans-pro/LICENSE \
      Verso-Apache-2.0.txt=verso/LICENSE marked-MIT.txt=verso-slides/vendor/marked/LICENSE.md \
      Verso-Blueprint-Apache-2.0.txt=; do
    n="${f%%=*}"
    [ -s "$r/licenses/$n" ] || { echo "licenses/$n missing"; continue; }
    if [ -n "${f#*=}" ] && [ -f "$p/${f#*=}" ]; then cmp -s "$p/${f#*=}" "$r/licenses/$n" || echo "licenses/$n differs from generator/.lake/packages/${f#*=}"; fi
  done
  for n in verso-blueprint SubVerso verso-slides Illuminate MD4Lean md4c PILean reveal.js highlight.js \
      "Source Sans Pro"; do
    grep -qF -- "$n" "$r/Credits.html" || echo "Credits.html does not name $n"
  done
  # the math fonts: each file there and, when the generator's leantex package is, identical to it;
  # nothing else in the folder; the licence texts those of the package
  for f in $math_fonts License.txt README; do
    [ -s "$r/fonts/newcomputermodern/$f" ] || { echo "Contents/Resources/fonts/newcomputermodern/$f missing"; continue; }
    if [ -f "$p/leantex/fonts/newcomputermodern/$f" ]; then
      cmp -s "$p/leantex/fonts/newcomputermodern/$f" "$r/fonts/newcomputermodern/$f" || echo "fonts/newcomputermodern/$f differs from generator/.lake/packages/leantex"
    fi
  done
  for f in "$r/fonts/newcomputermodern"/*; do
    case " $math_fonts License.txt README " in *" $(basename "$f") "*) ;; *) echo "Contents/Resources/fonts/newcomputermodern/$(basename "$f"): not one of the generator's font files" ;; esac
  done
  for f in New-Computer-Modern-License.txt=leantex/fonts/newcomputermodern/License.txt GUST-FONT-LICENSE.txt=leantex/fonts/GUST-FONT-LICENSE.txt LPPL-1.3c.txt=leantex/fonts/LPPL-1.3c.txt; do
    n="${f%%=*}"
    [ -s "$r/licenses/$n" ] || { echo "licenses/$n missing"; continue; }
    if [ -f "$p/${f#*=}" ]; then cmp -s "$p/${f#*=}" "$r/licenses/$n" || echo "licenses/$n differs from generator/.lake/packages/${f#*=}"; fi
  done
  grep -qF -- "New Computer Modern 8.1.1" "$r/Credits.html" || echo "Credits.html does not name New Computer Modern 8.1.1"
  slide_font_problems "$1"
}
# slide_font_problems APP: prints each reveal.js theme font that scripts/generator-build.sh leaves out
# ($slide_fonts there) and that is in bundle APP anyway: a font folder of that name anywhere in the
# bundle, or the start of one of the font files (verso-slides' own, at its pinned revision) in
# libideil_vbp.dylib, where verso-slides compiles its fonts in as Z85 text (VersoUtil.BinFiles).
# Nothing when all is well; a line when the fonts cannot be checked.
slide_font_problems() {
  local lib="$1/Contents/Frameworks/libideil_vbp.dylib" d=generator/.lake/packages/verso-slides slide_fonts f
  eval "$(grep -m1 '^slide_fonts=' scripts/generator-build.sh)"
  for f in $slide_fonts; do
    find "$1" -type d -name "$f" -path '*fonts*' | sed 's/$/: a slide theme font folder in the bundle/'
  done
  [ -s "$lib" ] || return 0
  [ -d "$d" ] || { echo "$d missing: the slide theme fonts in libideil_vbp.dylib cannot be checked"; return; }
  GIT_NO_LAZY_FETCH=1 python3 -I - "$lib" "$d" $slide_fonts <<'PY'
import subprocess, sys
lib, pkg, slugs = sys.argv[1], sys.argv[2], sys.argv[3:]
A = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ.-:+=^!/*?&<>()[]{}@%$#"
def z85(b):
    out = []
    for i in range(0, len(b) - len(b) % 4, 4):
        v, s = int.from_bytes(b[i:i + 4], "big"), ""
        for _ in range(5):
            s, v = A[v % 85] + s, v // 85
        out.append(s)
    return "".join(out).encode()
git = lambda *a: subprocess.run(["git", "-C", pkg, *a], capture_output=True, check=True).stdout
data = open(lib, "rb").read()
seen = 0
for slug in slugs:
    for path in git("ls-tree", "-r", "--name-only", "HEAD", "--",
                    f"vendor/reveal.js/dist/theme/fonts/{slug}").decode().split():
        if not path.endswith((".woff", ".woff2", ".ttf", ".otf")):
            continue
        blob = git("cat-file", "blob", f"HEAD:{path}")
        if len(blob) < 40:
            continue
        seen += 1
        if z85(blob[:40]) in data:
            print(f"libideil_vbp.dylib holds the slide theme font {path} (verso-slides)")
if seen == 0:
    print("no slide theme font file found in verso-slides' history: the check has nothing to compare")
PY
}
args=("$@")  # the command line, for the test paths' re-execution (scripts/crashpad-off.sh)
out=""; test=0; dmg=0; install=0; docs=1; books=1; only=0; flavour=product; prov=0
gen=1  # the blueprint site generator
while [ $# -gt 0 ]; do
  case "$1" in
    --test) test=1; flavour=test ;;
    --dmg) echo "bundle-app: --dmg is refused in this checkout: the disk image holds the app as IDEiL.app, the installed IDEiL's name" >&2; exit 2 ;;
    --install) echo "bundle-app: --install is refused in this checkout: it would replace the installed IDEiL" >&2; exit 2 ;; --no-docs) docs=0 ;;
    --no-books) books=0 ;;
    --no-generator) gen=0 ;;
    --test-only) test=1; only=1; flavour=test ;;
    --provenance-only) prov=1; only=1 ;;
    --flavour) flavour="${2:-}"; shift ;;
    --out) out="$2"; shift ;;
    *) echo "usage: $0 [--flavour product|test] [--test] [--test-only] [--dmg] [--install] [--no-docs] [--no-books] [--no-generator] [--out DIR] [--provenance-only]" >&2; exit 2 ;;
  esac; shift
done
case "$flavour" in
  product) gui_exe=ideil-gui-product; tui_exe=ideil-product; out="${out:-dist}" ;;
  test) gui_exe=ideil-gui; tui_exe=ideil; out="${out:-dist/test}" ;;
  *) echo "bundle-app: --flavour is product or test, not '$flavour'" >&2; exit 2 ;;
esac
if [ "$flavour" = test ] && { [ "$dmg" = 1 ] || [ "$install" = 1 ]; }; then
  echo "bundle-app: the test build honours test hooks; only the product goes into a disk image or /Applications" >&2; exit 2
fi
[ "$(uname -s)" = Darwin ] || { echo "bundle-app: macOS only" >&2; exit 2; }
# The test paths (--test-only, --provenance-only) start test programs: there, and only there, the
# script re-executes itself once under scripts/crashpad-off.sh, with its whole command line, before
# anything else; the assembly (scripts/release-build.sh --bundle) runs in no process of a repository
# script but this trusted one, and --test runs its checks in a second process with --test-only.
if [ "$only" = 1 ]; then
  set -- ${args[@]+"${args[@]}"}
  source "$(dirname "${BASH_SOURCE[0]}")/crashpad-off.sh"  # no crash dumps from test children
fi
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
out="$(mkdir -p "$out" && cd "$out" && pwd -P)"
# the assembly: scripts/release-build.sh --bundle, before this script sources anything (phase A in
# the sandbox, the sealed build, phase C by trusted scripts with the final verification)
if [ "$only" = 0 ]; then
  rb=(--bundle --flavour "$flavour" --out "$out")
  [ "$dmg" = 1 ] && rb+=(--dmg); [ "$docs" = 0 ] && rb+=(--no-docs); [ "$books" = 0 ] && rb+=(--no-books)
  [ "$gen" = 0 ] && rb+=(--no-generator)
  bash scripts/release-build.sh "${rb[@]}" || { echo "bundle-app: the assembly failed (scripts/release-build.sh --bundle)" >&2; exit 1; }
fi
# the bundle: its folder name from the release's key set, as the assembly names it
app="$out/$(/usr/bin/python3 -I -S scripts/release-data.py bundle-name)"; macos="$app/Contents/MacOS"
fw="$app/Contents/Frameworks"
# every bundle this script assembles, in both flavours, has the app's identity and never the
# installed IDEiL's: its name, the four keys of its Info.plist, its executable and its About line
# (scripts/app_identity.py check-bundle; static, it starts nothing)
if [ "$only" = 0 ]; then
  echo "== the app's identity ($app)"
  /usr/bin/python3 -I -S scripts/app_identity.py check-bundle "$app" | sed 's/^/   /'
  [ "${PIPESTATUS[0]}" = 0 ] || { echo "bundle-app: $app does not have the app's identity" >&2; exit 1; }
fi
source "$(dirname "${BASH_SOURCE[0]}")/home-isolate.sh"  # HOME is a scratch directory
# shellcheck disable=SC1091
source scripts/env.sh
if [ "$prov" = 1 ]; then  # --provenance-only
  [ -x "$macos/IDEiL" ] || { echo "bundle-app: no $app to check" >&2; exit 1; }
  if [ "$(manifest_field "$app" flavour)" = test ]; then gui_exe=ideil-gui; tui_exe=ideil; fi
  [ -d "$app/Contents/Resources/docs/html-multi" ] || docs=0
  echo "== provenance ($app)"
  provenance_check "$app" "$out" "$docs" "$gui_exe" "$tui_exe" || exit 1
  echo "bundle-app: OK $app (provenance)"; exit 0
fi
[ -x "$macos/IDEiL" ] || { echo "bundle-app: no $app to test (run without --test-only first)" >&2; exit 1; }
if [ "$test" = 1 ] && [ "$only" = 0 ]; then  # the checks (launches) under the GUI lock
  nd=(); [ "$docs" = 0 ] && nd=(--no-docs); [ "$books" = 0 ] && nd+=(--no-books)
  [ "$gen" = 0 ] && nd+=(--no-generator)
  bash scripts/gui-lock.sh run --why "bundle-app --test ($root)" bash "$0" --test-only --out "$out" ${nd[@]+"${nd[@]}"}
  test=0
fi

if [ "$test" = 1 ]; then
  # one identity everywhere: the manifest (checked against the shipped files), the three binaries,
  # Info.plist, Credits.html and the manual
  echo "== test: build identity"
  id="$(bash scripts/identity.sh verify "$app/Contents/Resources/src")" || { echo "   FAIL: src/MANIFEST"; exit 1; }
  ids=("manifest=$id")
  for b in "$macos/IDEiL" "$macos/ideil-engine" "$out/ideil"; do
    v="$(IDEIL_CONFIG=off "$b" --version 2>/dev/null || true)"
    [ "$v" = "IDEiL $id" ] || { echo "   FAIL: $b --version: '$v', not 'IDEiL $id'"; exit 1; }
    ids+=("$(basename "$b")")
  done
  # the shared-runtime worker on the installed toolchain's runtime
  rtlib="$("$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" --print-prefix)/lib/lean"
  v="$("$macos/ideil-engine-rt" "$rtlib" "$fw/libideil_engine.dylib" --version 2>/dev/null || true)"
  [ "$v" = "IDEiL $id" ] || { echo "   FAIL: ideil-engine-rt + libideil_engine.dylib --version: '$v'"; exit 1; }
  ids+=("libideil_engine.dylib")
  pl="$(/usr/libexec/PlistBuddy -c 'Print :IDEiLBuildIdentity' "$app/Contents/Info.plist")"
  [ "$pl" = "$id" ] || { echo "   FAIL: Info.plist IDEiLBuildIdentity '$pl'"; exit 1; }
  grep -qF -- "<!--ideil-identity-->$id<!--/ideil-identity-->" "$app/Contents/Resources/Credits.html" \
    || { echo "   FAIL: Credits.html (the About panel) does not name the identity"; exit 1; }
  if [ "$docs" = 1 ]; then
    for f in index.html This-Build/index.html API-Reference/index.html; do
      grep -qF -- "<!--ideil-identity-->$id<!--/ideil-identity-->" "$app/Contents/Resources/docs/html-multi/$f" \
        || { echo "   FAIL: docs/html-multi/$f does not carry the identity"; exit 1; }
    done
    # the counter itself first: one unstamped page, one stamped page, one unstamped non-HTML file,
    # one page that quotes the words outside the markers
    probe="$(mktemp -d)"; echo '<!--ideil-identity-->development build, not stamped' >"$probe/a.html"
    echo '<!--ideil-identity-->development build, not stamped' >"$probe/b.txt"; echo stamped >"$probe/c.html"
    echo 'says <strong>development build, not stamped</strong> instead' >"$probe/d.html"
    [ "$(unstamped_pages "$probe" 2>&1)" = 1 ] \
      || { echo "   FAIL: unstamped_pages miscounts ($(unstamped_pages "$probe" 2>&1))"; exit 1; }
    rm -rf "$probe"
    left="$(unstamped_pages "$app/Contents/Resources/docs/html-multi")"
    [ "$left" = 0 ] || { echo "   FAIL: $left manual pages are not stamped"; exit 1; }
    ids+=("manual")
  fi
  echo "   identity: PASS ($id: ${ids[*]}, Info.plist, Credits.html)"
  fl="$(manifest_field "$app" flavour)"
  [ "$fl" = test ] || { echo "   FAIL: BUILD-INPUTS.json says the '$fl' build, not the test build"; exit 1; }
  provenance_check "$app" "$out" "$docs" "$gui_exe" "$tui_exe" || exit 1
  # the icon font and its attribution ship in the bundle
  for f in codicon.ttf Credits.html IDEiL.icns logo.png file-icons.bin; do  # the icon, the Welcome mark, the file icons
    [ -s "$app/Contents/Resources/$f" ] || { echo "   FAIL: Contents/Resources/$f missing"; exit 1; }
  done
  grep -q "Codicons © Microsoft Corporation, CC BY 4.0" "$app/Contents/Resources/Credits.html" || grep -q "Codicons &copy; Microsoft Corporation, CC BY 4.0" "$app/Contents/Resources/Credits.html" \
    || { echo "   FAIL: Credits.html lacks the Codicons attribution"; exit 1; }
  icon="$(/usr/libexec/PlistBuddy -c 'Print :CFBundleIconFile' "$app/Contents/Info.plist")"
  [ "$icon" = IDEiL.icns ] || { echo "   FAIL: CFBundleIconFile is '$icon', not IDEiL.icns"; exit 1; }
  echo "   resources: PASS (codicon.ttf, Credits.html with the Codicons attribution, IDEiL.icns = CFBundleIconFile, logo.png, file-icons.bin)"
  # the app's own identity: the bundle's name, its identifier, executable and About line, never the
  # installed IDEiL's (scripts/app_identity.py check-bundle)
  echo "== test: the app's identity"
  python3 -I scripts/app_identity.py check-bundle "$app" | sed 's/^/   /'
  [ "${PIPESTATUS[0]}" = 0 ] || { echo "   FAIL: the bundle does not have the app's identity"; exit 1; }
  # KaTeX's fonts (LeAnTeX draws the formulas in them), its licence and its attribution; no
  # web-view renderer (LeAnTeX is the only math engine)
  for f in katex/LICENSE katex/fonts/KaTeX_Main-Regular.woff2; do
    [ -s "$app/Contents/Resources/$f" ] || { echo "   FAIL: Contents/Resources/$f missing"; exit 1; }
  done
  for f in katex/page.html katex/katex.min.js katex/katex.min.css; do
    [ ! -e "$app/Contents/Resources/$f" ] || { echo "   FAIL: Contents/Resources/$f is there (the web-view math renderer was removed)"; exit 1; }
  done
  grep -q "KaTeX" "$app/Contents/Resources/Credits.html" || { echo "   FAIL: Credits.html lacks KaTeX"; exit 1; }
  grep -q "SIL Open Font License" "$app/Contents/Resources/Credits.html" \
    || { echo "   FAIL: Credits.html does not name the SIL Open Font License of KaTeX's fonts"; exit 1; }
  echo "   resources: PASS (katex/: KaTeX's fonts with its MIT licence, no web-view renderer; Credits.html names KaTeX and its fonts' SIL Open Font License)"
  lp="$(licence_problems "$app" "$docs")"
  [ -z "$lp" ] || { echo "$lp" | sed 's/^/   FAIL: /'; exit 1; }
  echo "   licences: PASS ($(ls vendor/licenses | wc -l | tr -d ' ') files in Contents/Resources/licenses$([ "$docs" = 1 ] && echo ' and the manual'), every component named in Credits.html)"
  if [ "$docs" = 1 ]; then
    for f in index.html User-Guide/index.html API-Reference/index.html -verso-data/ideil-logo.png; do
      [ -s "$app/Contents/Resources/docs/html-multi/$f" ] || { echo "   FAIL: Contents/Resources/docs/html-multi/$f missing"; exit 1; }
    done
    echo "   resources: PASS (docs/html-multi: the manual, $(du -sh "$app/Contents/Resources/docs" | cut -f1))"
  fi
  # the Reference, the catalogue and the notices
  [ "$docs" = 1 ] || books=0
  if [ "$books" = 1 ]; then
    bp="$(books_problems "$app")"
    [ -z "$bp" ] || { echo "$bp" | sed 's/^/   FAIL: /'; exit 1; }
    echo "   books: PASS (books/reference: $(find "$app/Contents/Resources/books/reference" -name index.html | wc -l | tr -d ' ') pages, nothing from the network; its licence and font notices; library/catalogue.txt: the Reference included, Theorem Proving in Lean a link)"
  else
    cmp -s mac/library/catalogue.txt "$app/Contents/Resources/library/catalogue.txt" || { echo "   FAIL: library/catalogue.txt missing or different"; exit 1; }
    echo "   books: none (--no-books or --no-docs); library/catalogue.txt: PASS"
  fi
  # the blueprint site generator, its runtime and its notices
  if [ "$gen" = 1 ]; then
    gp="$(generator_problems "$app")"
    [ -z "$gp" ] || { echo "$gp" | sed 's/^/   FAIL: /'; exit 1; }
    echo "   generator: PASS (Frameworks/libideil_vbp.dylib = the build's, runs code-site on the installed toolchain's runtime; its licence texts and Credits)"
  else
    [ ! -e "$fw/libideil_vbp.dylib" ] || { echo "   FAIL: --no-generator, but Frameworks/libideil_vbp.dylib is there"; exit 1; }
    echo "   generator: none (--no-generator)"
  fi
  echo "== test: open the app on ok.lean (document event, then argv)"
  work="$(mktemp -d /tmp/ideil-app.XXXXXX)"
  cp tests/fixtures/ok.lean "$work/ok.lean"
  fail=0
  for mode in document argv; do
    shot="$work/$mode.png"; rm -f "$shot"
    envs=(${IDEIL_OPEN_ISOLATE[@]+"${IDEIL_OPEN_ISOLATE[@]}"} --env IDEIL_RECOVERY=off --env IDEIL_CONFIG=off --env IDEIL_SESSION=off --env IDEIL_RECENT=off --env IDEIL_GUI_QUIT_MS="${GUI_SMOKE_QUIT_MS:-8000}" \
          --env IDEIL_GUI_SHOT="$shot" --env IDEIL_GUI_SHOT_MS="${GUI_SMOKE_SHOT_MS:-5000}")
    if [ "$mode" = document ]; then open -W -n "${envs[@]}" -a "$app" "$work/ok.lean"
    else open -W -n "${envs[@]}" "$app" --args "$work/ok.lean"; fi
    if [ -s "$shot" ]; then echo "   $mode: PASS (canvas $shot)"
    else echo "   $mode: FAIL (no canvas PNG; run it with --env IDEIL_GUI_STDERR=log for a stderr log)"; fail=1; fi
  done
  [ "$fail" = 0 ] || exit 1
  if [ "$docs" = 1 ]; then  # the manual's source link opens the shipped file (a background instance, scripted)
    echo "== test: Help ▸ Documentation → an API page → a source link (tests/gui/bundle_manual_source.txt)"
    dw="$work/d4"; mkdir -p "$dw"
    if GUI_DRIVE_BIN="$macos/IDEiL" GUI_DRIVE_OUT="$dw" GUI_DRIVE_WORK="$dw" GUI_DRIVE_TIMEOUT=120 \
         GUI_DRIVE_ENV="IDEIL_CHROME=on IDEIL_ENGINE=off IDEIL_WEB_TRACE=1" \
         bash scripts/gui-drive.sh tests/gui/bundle_manual_source.txt >"$dw/drive.out" 2>&1; then
      echo "   source link: PASS ($(grep -c '^expect ok' "$dw.run/gui.log") expects; shots in $dw)"
    else echo "   source link: FAIL"; tail -15 "$dw/drive.out"; grep 'expect failed' "$dw.run/gui.log" | tail -3; exit 1; fi
  fi
  if [ "$books" = 1 ]; then  # the bundled Reference offline (a background instance, scripted)
    echo "== test: the bundled Reference offline (tests/gui/app-flows.sh bundle-books)"
    if IDEIL_BUNDLE_APP="$app" GUI_SMOKE_TIMEOUT=240 bash tests/gui/app-flows.sh "$work/books" bundle-books >"$work/books.out" 2>&1; then
      echo "   $(tail -1 "$work/books.out") (shots in $work/books)"
    else echo "   books: FAIL"; tail -15 "$work/books.out"; exit 1; fi
  fi
  if [ "$gen" = 1 ]; then  # the generated site of a fixture project, with the app's generator only
    echo "== test: the generated blueprint site from the app's generator (tests/gui/app-flows.sh bundle-codesite)"
    if IDEIL_BUNDLE_APP="$app" GUI_SMOKE_TIMEOUT=600 bash tests/gui/app-flows.sh "$work/codesite" bundle-codesite >"$work/codesite.out" 2>&1; then
      echo "   $(tail -1 "$work/codesite.out") (shots in $work/codesite)"
    else echo "   codesite: FAIL"; tail -15 "$work/codesite.out"; exit 1; fi
  fi
fi

# the bundled worker answers for the supervised engine (found next to itself, no PATH)
[ "$test" = 1 ] && stamp="$(bash scripts/tree-stamp.sh key bundle-test)"  # a pass is stamped (mac-smoke reuses it)
if [ "$test" = 1 ]; then
  echo "== test: bundled ideil-engine (supervised worker)"
  [ -x "$macos/ideil-engine" ] || { echo "   FAIL: $macos/ideil-engine missing"; exit 1; }
  # the runtime pins compiled into the app are the toolchain files BUILD-INPUTS.json records,
  # and the installed toolchain passes the check
  pins="$("$macos/ideil-engine" --runtime-pins)"
  [ "$(printf '%s\n' "$pins" | wc -l | tr -d ' ')" = 5 ] || { echo "   FAIL: --runtime-pins: '$pins'"; exit 1; }
  while read -r name _ sha; do
    rec="$(python3 -I -c 'import json, sys
print(json.load(open(sys.argv[1])).get("toolchain", {}).get("files", {}).get(sys.argv[2], ""))' \
      "$app/Contents/Resources/BUILD-INPUTS.json" "lib/lean/$name" 2>/dev/null)"
    [ "$rec" = "$sha" ] || { echo "   FAIL: the pin of $name ($sha) is not BUILD-INPUTS.json's ($rec)"; exit 1; }
  done <<<"$pins"
  "$macos/ideil-engine" --runtime-check >"$work/rtcheck.out" 2>&1 || { echo "   FAIL: --runtime-check"; sed 's/^/     /' "$work/rtcheck.out"; exit 1; }
  echo "   runtime: PASS (5 pins = BUILD-INPUTS.json; the installed toolchain: $(head -1 "$work/rtcheck.out"))"
  if env -u IDEIL_WORKER_EXE -u IDEIL_WORKER_RUNTIME "$macos/ideil-engine" --engine supervised --timeout 60000 \
       --goals 3:5 "$work/ok.lean" >"$work/worker.out" 2>"$work/worker.err" && grep -q '⊢' "$work/worker.out" \
       && ! grep -q 'engine note' "$work/worker.err"; then
    echo "   worker: PASS (ideil-engine --engine supervised from $macos: the shared-runtime worker, no fallback)"
    [ "$out" = "$root/dist/test" ] && IDEIL_STAMP_KEY="$stamp" bash scripts/tree-stamp.sh write bundle-test "$app"
  else echo "   worker: FAIL"; sed 's/^/     /' "$work/worker.out"; exit 1; fi
fi

if [ "$install" = 1 ]; then
  dest=/Applications; [ -w "$dest" ] || { dest="$HOME/Applications"; mkdir -p "$dest"; }
  rm -rf "${dest:?}/${app##*/}"; cp -R "$app" "$dest/${app##*/}"
  echo "== installed $dest/${app##*/}"
fi
echo "bundle-app: OK $app"
