#!/bin/bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
# Exercise the two compiled pins and one real host in a private macOS build. No app assembly.
set -euo pipefail

source scripts/crashpad-off.sh
source scripts/home-isolate.sh >/dev/null
export LEAN_NUM_THREADS=4 GIT_ALLOW_PROTOCOL=file
tc=$IDEIL_SUITE_TOOLCHAIN_DIR
t=$(mktemp -d "${TMPDIR:-/tmp}/cad-delivery.XXXXXX")
trap 'rm -rf "$t"; ideil_home_done' EXIT
# Use only local dependencies and the CAD and launcher inputs. Recreate the links in this copy.
mkdir -p "$t/work/.lake" "$t/work/scripts" "$t/work/.lake/build/lib/lean" "$t/work/.lake/build/ir"
cp -cR lakefile.lean lake-manifest.json lean-toolchain "Ideil" Ideil.lean CadEntry.lean CadEntry cadview sketch c "$t/work/"
cp -cR .lake/packages "$t/work/.lake/"
cp -cR ".lake/build/lib/lean/Ideil" "$t/work/.lake/build/lib/lean/"
cp -cR ".lake/build/ir/Ideil" "$t/work/.lake/build/ir/"
mkdir "$t/work/generator"
cp generator/lake-manifest.json "$t/work/generator/"
cp scripts/{cad-delivery.py,CadInventory.lean,toolchain-pins.txt,release-data.py,build-manifest.py} "$t/work/scripts/"
cd "$t/work"
rm -f cadview/.lake/build/lib/lean/MeasureMain.olean* cadview/.lake/build/bin/cad-measure cadview/CadView/Cad/helper.receipt
rm -rf cadview/.lake/build/cad-final
cp cadview/MeasureMain.lean "$t/measure"
cp scripts/cad-delivery.py "$t/policy"

# Run one step of the same verifier as the product.
delivery() {
  /usr/bin/python3 -B -I -S scripts/cad-delivery.py "$1" "${flavour:-product}" "$tc"
}

# Build one target with no package fetch.
build() {
  "$tc/bin/lake" build --wfail "$1" >"$t/build.log" 2>&1 || { tail -40 "$t/build.log"; exit 1; }
}

# Finalize the two dependencies in order and check the whole compiled records.
trial() {
  delivery profile
  build cadview/cad-measure
  delivery helper
  build lean-libs
  delivery plugins
  build cad-entry
  "$tc/bin/lake" env "$tc/bin/lean" --run scripts/CadInventory.lean >.lake/build/cad-records.txt
  delivery pins
  shasum -a 256 cadview/.lake/build/bin/cad-measure .lake/build/bin/cad-measure \
    cadview/.lake/build/lib/lean/CadView/Cad/MeasurePin.olean .lake/build/cad-final/libcadview_CadView.dylib \
    .lake/build/lib/lean/Ideil/Engine/CadPins.olean .lake/build/bin/cad-entry >"$t/$1"
}

# Each bit selects one expected change from the initial hashes.
changes() {
  paste "$t/original" "$t/$1" | awk -v expected="$2" '
    { if (($1 != $3) != substr(expected, NR, 1) + 0) {print "wrong invalidation", $2; bad=1} }
    END {exit bad || NR != length(expected)}'
}

trial original
trial replay
changes replay 000000
! grep -q 'Built .*cad-entry' "$t/build.log" || exit 1
# A worker that runs has the staged modules mapped. A build leaves the bytes of the old file as they
# were (a second name of the file shows them), and puts a new file in its place.
staged=.lake/build/lean-libs/cadview/CadView/Cad/MeasurePin.olean
ln "$staged" "$t/mapped"
cp "$staged" "$t/before"
sed 's/forceExit 40/forceExit 48/' "$t/measure" >cadview/MeasureMain.lean
trial helper
changes helper 111111
cmp "$t/mapped" "$t/before"
! cmp -s "$staged" "$t/before" || exit 1
cp "$t/measure" cadview/MeasureMain.lean
trial restored
changes restored 000000
# Only a local ad hoc identifier changes. No alternative signer or build override.
sed 's/HELPER: "cad-measure"/HELPER: "cad-measure.other"/' "$t/policy" >scripts/cad-delivery.py
trial signing
changes signing 011111
sed 's/PLUGINS\[1\]: "cadview"/PLUGINS[1]: "cadview.other"/' "$t/policy" >scripts/cad-delivery.py
trial plugin
changes plugin 000111
cp "$t/policy" scripts/cad-delivery.py
trial clean
changes clean 000000
flavour=test
trial test
changes test 011111

# Require the refusal specific to each missing or altered input.
refused() {
  if delivery pins >"$t/reason" 2>&1 || ! grep -Fq "$1" "$t/reason"; then
    cat "$t/reason"
    exit 1
  fi
}

list=.lake/build/lean-libs/libraries.txt
cp "$list" "$t/list"
cat "$t/list" >>"$list"
refused 'library order'
cp "$t/list" "$list"
touch .lake/build/lean-libs/extra.olean
refused 'module inventory'
rm .lake/build/lean-libs/extra.olean
lib=.lake/build/lib/libcadview_CadView.dylib
cp "$lib.map" "$t/map"
sed 's/# Arch: arm64/# Arch: wrong/' "$t/map" >"$lib.map"
refused 'map inputs'
cp "$t/map" "$lib.map"
cp "$lib.rsp" "$t/link"
sed 's/-undefined,error/-undefined,dynamic_lookup/' "$t/link" >"$lib.rsp"
refused 'link closure'
cp "$t/link" "$lib.rsp"
# Removal, stale records and a second copy must each fail the independent comparison.
mv .lake/build/cad-final/plugins.receipt "$t/receipt"
refused 'plugins.receipt'
mv "$t/receipt" .lake/build/cad-final/plugins.receipt
cp .lake/build/cad-records.txt "$t/records"
echo stale >>.lake/build/cad-records.txt
refused 'compiled records differ'
cp "$t/records" .lake/build/cad-records.txt
cp cadview/.lake/build/bin/cad-measure .lake/build/bin/
refused 'wrong staged measuring program'
echo "CAD delivery: helper, signing, plugin, replay and stale inputs passed"
