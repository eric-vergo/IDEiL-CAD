#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# A fake Lake project with a blueprint and a fake elan toolchain for the blueprint tests.
# Usage: bash tests/fixtures/blueprint/mkproj.sh <dir>
#   <dir>/proj: lakefile.toml, lake-manifest.json, lean-toolchain (v4.36.0), BlueprintMain.lean, blueprint/, A.lean, `.slow`
#               (the first `vbp build` sleeps until cancelled; see fake-lake.sh)
#   <dir>/elan/toolchains/leanprover--lean4---v4.36.0/bin/{lean,lake}: `lake` is fake-lake.sh; `lib` and the
#               other programs of `bin` are those of the suite's toolchain (scripts/env.sh); without one, `lib` has
#               only the header of an Init.olean of that Lean: the app takes a toolchain only with the library of its own version
#   <dir>/open.sh: an `IDEIL_OPEN_URL` opener appending its argument to <dir>/opened.txt
# Run the app with ELAN_HOME=<dir>/elan IDEIL_OPEN_URL=<dir>/open.sh (IDEIL_FAKE_SERVER_TAG tags the fake server).
# IDEIL_MKPROJ_RESIDENT=1 gives the project a VersoBlueprint whose `vbp` has `--resident` and no
# `.slow`.
# Output: the project directory, <dir>/proj, on stdout. Exit status: 0, or the failing command's
# (set -e).
# Shell, not Lean: it writes a directory tree of files and executable scripts for other tests to
# point the app at.
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
dir="${1:?usage: mkproj.sh <dir>}"
mkdir -p "$dir/proj/blueprint" "$dir/elan/toolchains/leanprover--lean4---v4.36.0/bin"
printf 'name = "bpproj"\ndefaultTargets = ["Bpproj"]\n\n[[lean_lib]]\nname = "Bpproj"\nroots = ["A"]\n\n[[lean_lib]]\nname = "Book"\nsrcDir = "blueprint"\n' > "$dir/proj/lakefile.toml"
printf 'leanprover/lean4:v4.36.0\n' > "$dir/proj/lean-toolchain"
# the generator's import closure (`Book` → `Chapter` → `A`) is what the freshness fingerprint hashes
printf 'import Book\n-- blueprintMain (%%doc Book)\ndef main : IO Unit := pure ()\n' > "$dir/proj/BlueprintMain.lean"
printf 'import Chapter\n#doc (Manual) "Book" =>\n' > "$dir/proj/blueprint/Book.lean"
printf 'import A\ndef chapter := 1\n' > "$dir/proj/blueprint/Chapter.lean"
cp "$here/A.lean" "$dir/proj/A.lean"
: > "$dir/proj/.slow"
cp "$here/fake-lake.sh" "$dir/elan/toolchains/leanprover--lean4---v4.36.0/bin/lake"
printf '#!/bin/sh\nexit 1\n' > "$dir/elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
tc="$dir/elan/toolchains/leanprover--lean4---v4.36.0"
# Keep the exact workspace that the fake Lake understands outside the project. A built site
# must postdate its inputs, including the manifest. Tests of first lookup remove the latter.
cp "$dir/proj/lakefile.toml" "$tc/fixture.toml"
cat > "$tc/fixture.json" <<'JSON'
{"version": "1.3.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "bpproj",
 "lakeDir": ".lake",
 "fixedToolchain": false}
JSON
cp "$tc/fixture.json" "$dir/proj/lake-manifest.json"
rm -rf "$tc/lib"
if [ -f "${IDEIL_SUITE_TOOLCHAIN_DIR:-/nonexistent}/lib/lean/Init.olean" ]; then
  ln -s "$IDEIL_SUITE_TOOLCHAIN_DIR/lib" "$tc/lib"
  # its other programs too (the second checker), so a check of a file works as with the real one
  for b in "$IDEIL_SUITE_TOOLCHAIN_DIR/bin"/*; do [ -e "$tc/bin/${b##*/}" ] || ln -s "$b" "$tc/bin/${b##*/}"; done
else
  # the magic, a format and a flag byte, the version with zeros after it: the 40 bytes the app reads
  mkdir -p "$tc/lib/lean"; { printf 'olean\002\0014.36.0'; head -c 27 /dev/zero; } > "$tc/lib/lean/Init.olean"
fi
printf '#!/bin/sh\necho "$1" >> "%s/opened.txt"\n' "$dir" > "$dir/open.sh"
chmod +x "$dir/elan/toolchains/leanprover--lean4---v4.36.0/bin/lake" "$dir/elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$dir/open.sh"
# IDEIL_MKPROJ_RESIDENT=1 gives the project a VersoBlueprint whose `vbp` has `--resident`
# (the fake lake then runs a resident session) and no `.slow` first build
if [ -n "${IDEIL_MKPROJ_RESIDENT:-}" ]; then
  mkdir -p "$dir/proj/.lake/packages/VersoBlueprint/src/VersoBlueprint"
  printf '| "--reproducible", args => ...\n| "--resident", args => ...\n' > "$dir/proj/.lake/packages/VersoBlueprint/src/VersoBlueprint/VbpMain.lean"
  rm -f "$dir/proj/.slow"
fi
echo "$dir/proj"
