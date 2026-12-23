#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# scripts/generator-build.sh on planted trees, offline (docs/design/blueprint.md):
# a scratch tree holds the script and a stand-in generator/ package whose manifest pins one git
# package, `fake`, and whose `ideil-vbp-lib` target writes a file (no Verso is built). Checks:
#   1. the pin on no source on the machine: exit 1, the message names the package, its revision,
#      IDEIL_GENERATOR_SOURCES, --fetch and bundle-app.sh --no-generator, and nothing is fetched;
#   2. a git repository in IDEIL_GENERATOR_SOURCES that holds the revision: cloned, checked out at
#      it, its origin set to the manifest's URL, and the library built;
#   3. a package folder at another revision or with local changes is replaced by the pinned one;
#   4. --pins prints the pinned revision;
#   5. the real generator/lake-manifest.json pins verso-blueprint, verso, subverso and PILean at the
#      revisions the shared test projects' manifests name (when /tmp/rok6 is there).
#   bash tests/build/generator_build.sh
# Exit status: 0 when every check passes, 1 otherwise (each failure named).
# Shell, not Lean: it drives a shell script, git and lake on scratch trees.
set -u
root="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$root" || exit 1
source scripts/env.sh
tmp="$(mktemp -d /tmp/ideil-genbuild.XXXXXX)"; trap 'rm -rf "$tmp"' EXIT
fail=0
# ok NAME COND...: run COND; print the result line; remember a failure
ok() { local n="$1"; shift; if "$@"; then echo "  ok   $n"; else echo "  FAIL $n"; fail=1; fi; }
# has FILE TEXT: whether FILE contains TEXT
has() { grep -qF -- "$2" "$1"; }

# the source package: a git repository with two commits
src="$tmp/sources/fake"; mkdir -p "$src"
git -C "$src" init -q && git -C "$src" config user.email t@t && git -C "$src" config user.name t
echo 'import Lake
open Lake DSL
package fake' >"$src/lakefile.lean"
git -C "$src" add -A && git -C "$src" commit -qm one && old="$(git -C "$src" rev-parse HEAD)"
echo '-- two' >>"$src/lakefile.lean"; git -C "$src" commit -qam two; rev="$(git -C "$src" rev-parse HEAD)"
# the tree: the script, its helpers, and a stand-in generator package
t="$tmp/tree"; mkdir -p "$t/scripts" "$t/generator"
cp scripts/generator-build.sh scripts/home-isolate.sh scripts/home_isolate.py scripts/env.sh "$t/scripts/"; cp lean-toolchain "$t/"
cp lean-toolchain "$t/generator/lean-toolchain"
cat >"$t/generator/lakefile.lean" <<'EOF'
import Lake
open Lake DSL
package «ideil-generator»
require fake from git "https://example.invalid/fake.git" @ "main"
target «ideil-vbp-lib» pkg : System.FilePath := do
  let f := pkg.sharedLibDir / "libideil_vbp.dylib"
  IO.FS.createDirAll pkg.sharedLibDir
  IO.FS.writeFile f "stand-in"
  return pure f
EOF
cat >"$t/generator/lake-manifest.json" <<EOF
{"version": "1.3.0", "packagesDir": ".lake/packages", "name": "«ideil-generator»", "lakeDir": ".lake",
 "fixedToolchain": false,
 "packages": [{"url": "https://example.invalid/fake.git", "type": "git", "subDir": null, "scope": "",
   "rev": "$rev", "name": "fake", "manifestFile": "lake-manifest.json", "inputRev": "main",
   "inherited": false, "configFile": "lakefile.lean"}]}
EOF
git -C "$t" init -q

echo "== a pin that is not on this machine"
IDEIL_GENERATOR_SOURCES="$tmp/empty" bash "$t/scripts/generator-build.sh" >"$tmp/1.out" 2>&1; code=$?
ok "exit 1" [ "$code" = 1 ]
ok "the message names the package and its revision" has "$tmp/1.out" "fake at $rev is not on this machine"
ok "the message names the ways out" has "$tmp/1.out" "IDEIL_GENERATOR_SOURCES names folders of checkouts; --fetch clones it from https://example.invalid/fake.git; scripts/bundle-app.sh --no-generator"
ok "nothing was placed" [ ! -e "$t/generator/.lake/packages/fake" ]

echo "== a local repository that holds the revision"
IDEIL_GENERATOR_SOURCES="$tmp/sources" bash "$t/scripts/generator-build.sh" >"$tmp/2.out" 2>&1; code=$?
ok "exit 0" [ "$code" = 0 ]
ok "checked out at the pin" [ "$(git -C "$t/generator/.lake/packages/fake" rev-parse HEAD)" = "$rev" ]
ok "origin is the manifest's URL" [ "$(git -C "$t/generator/.lake/packages/fake" remote get-url origin)" = https://example.invalid/fake.git ]
ok "the library is built" [ -s "$t/generator/.lake/build/lib/libideil_vbp.dylib" ]
ok "PASS is printed" has "$tmp/2.out" "generator-build: PASS"

echo "== a package at another revision, or changed, is replaced"
git -C "$t/generator/.lake/packages/fake" checkout -q --detach "$old"
IDEIL_GENERATOR_SOURCES="$tmp/sources" bash "$t/scripts/generator-build.sh" >"$tmp/3.out" 2>&1
ok "another revision: back at the pin" [ "$(git -C "$t/generator/.lake/packages/fake" rev-parse HEAD)" = "$rev" ]
echo '-- local' >>"$t/generator/.lake/packages/fake/lakefile.lean"
IDEIL_GENERATOR_SOURCES="$tmp/sources" bash "$t/scripts/generator-build.sh" >"$tmp/4.out" 2>&1
ok "a local change: replaced" [ -z "$(git -C "$t/generator/.lake/packages/fake" status --porcelain)" ]

echo "== --pins"
ok "prints the pin" [ "$(bash "$t/scripts/generator-build.sh" --pins)" = "fake $rev" ]

echo "== the real pins are the shared test projects'"
if [ -f /tmp/rok6/lake-manifest.json ]; then
  for n in VersoBlueprint verso subverso pilean; do
    want="$(python3 -I -c 'import json, sys
print(next(p["rev"] for p in json.load(open(sys.argv[1]))["packages"] if p["name"] == sys.argv[2]))' /tmp/rok6/lake-manifest.json "$n")"
    ok "$n $want" [ "$(bash scripts/generator-build.sh --pins | awk -v n="$n" '$1 == n { print $2 }')" = "$want" ]
  done
else echo "  skip (no /tmp/rok6)"; fi

[ "$fail" = 0 ] && echo "generator_build: PASS" || echo "generator_build: FAIL"
exit "$fail"
