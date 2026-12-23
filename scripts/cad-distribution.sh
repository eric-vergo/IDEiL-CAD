#!/bin/bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
# Stage the private compiler of a local build on macOS. Run from the repository root after
# building cad-entry, ideil-engine and ideil-engine-lib. Only the installed suite toolchain
# stays external. A release must run the checks over its own finalized bytes.
set -euo pipefail
umask 077
export LC_ALL=C
source scripts/env.sh
[[ $# -ge 1 && $# -le 2 && $1 = /* ]] || {
  echo "usage: $0 NEW_ABSOLUTE_DIRECTORY [NEW_SOURCE_DIRECTORY]" >&2
  exit 2
}
dst=$1
if [ "$#" -eq 2 ]; then
  temp=$2
  [[ "$temp" = /* ]]
  mkdir "$temp"
else
  temp=$(mktemp -d /tmp/ideil-cad-source.XXXXXX)
  trap 'rm -rf "$temp"' EXIT
fi
tc=$IDEIL_SUITE_TOOLCHAIN_DIR
b=$PWD/.lake/build
mkdir "$temp/check"
scratch=$temp/check
kernel=libleancad_LeanKernel.dylib
cad=libcadview_CadView.dylib

# Check every linked object and its module, then the complete set of dynamic imports.
check_plugin() {
  local lib=$b/lib/$1 pkg=$2
  sed -n 's/^"\(.*\.c\.o\.export\)"$/\1/p' "$lib.rsp" | sort >"$scratch/objects"
  sed -n 's/^\[.*\] \(.*\.c\.o\.export\)$/\1/p' "$lib.map" | sort >"$scratch/map"
  test -s "$scratch/objects"
  diff -u "$scratch/objects" "$scratch/map"
  sed 's|^.*/\.lake/build/ir/||; s|\.c\.o\.export$|.olean|' "$scratch/map" | sort >"$scratch/names"
  (cd "$b/lean-libs/$pkg" && find . -name '*.olean' -type f | sed 's|^./||') >"$scratch/modules"
  if [ "$1" = "$cad" ]; then echo CadStartup.olean >>"$scratch/modules"; fi
  sort "$scratch/modules" | diff -u "$scratch/names" -
  /usr/bin/otool -L "$lib" | awk 'NR>1 {print $1}' >"$scratch/libs"
  {
    if [ "$1" = "$cad" ]; then echo "@rpath/$cad"; fi
    echo "@rpath/$kernel"
    echo '@rpath/libleanshared.dylib'
    echo /usr/lib/libSystem.B.dylib
  } | diff -u "$scratch/libs" -
  /usr/bin/nm -um "$lib" >"$scratch/imports"
  test -s "$scratch/imports"
  if grep -Ev '\(from (libSystem|libleanshared|libleancad_LeanKernel)\)$' "$scratch/imports"; then
    echo "unresolved dependency of $1" >&2
    exit 1
  fi
  /usr/bin/nm -gjU "$lib" >>"$scratch/exports"
}

check_plugin "$kernel" leancad
check_plugin "$cad" cadview
sort -u "$scratch/exports" >"$scratch/protected"
test -s "$scratch/protected"
# Check the names available to the interpreter, including generated definitions. The static
# engine links only system libraries. Its policy declines all additional native images.
for exe in "$b/bin/ideil-engine" "$b/lib/libideil_engine.dylib" "$tc/bin/lean" \
    "$tc"/lib/lean/libleanshared*.dylib; do
  /usr/bin/nm -gjU "$exe" | sort -u >"$scratch/native"
  case "$exe" in */libleanshared_[12].dylib) ;; *) test -s "$scratch/native" ;; esac
  comm -12 "$scratch/protected" "$scratch/native" >"$scratch/common"
  if test -s "$scratch/common"; then
    echo "CAD definitions already present in $exe" >&2
    exit 1
  fi
done
/usr/bin/otool -L "$b/bin/ideil-engine" | awk 'NR>1 {print $1}' >"$scratch/static"
printf '%s\n' /usr/lib/libc++.dylib /usr/lib/libSystem.B.dylib | diff -u "$scratch/static" -
# Mirror the installed paths from the current development build. The launcher sees
# only the two compiled records and the copies, as in the application.
contents=$temp/Contents
mkdir -p "$contents/MacOS" "$contents/Frameworks" "$contents/Resources/lean-libs"
res=$contents/Resources
cp -c "$b/bin/cad-measure" "$b/bin/cad-entry" "$contents/MacOS/"
cp -c "$b/lib/$kernel" "$b/lib/$cad" "$contents/Frameworks/"
cp -cR "$b/lean-libs/"{cadview,leancad,sketch,libraries.txt} "$res/lean-libs/"
cp -cR vendor/licenses "$res/licenses"
"$tc/bin/lake" env "$tc/bin/lean" --run scripts/CadInventory.lean >"$scratch/pins"
python3 -I - "$scratch/pins" >"$res/cad-inventory.json" <<'PYTHON'
import hashlib
import json
import sys
with open(sys.argv[1]) as f:
    measure, files = f.read().splitlines()
print(json.dumps(dict(files=json.loads(files), measure=json.loads(measure),
                      identity=hashlib.sha256(files.encode()).hexdigest())))
PYTHON
"$contents/MacOS/cad-entry" --prepare "$dst" "$tc"
"$dst/bin/lean" --version
