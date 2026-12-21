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
[ "$#" -eq 1 ] && [[ "$1" = /* ]] || { echo "usage: $0 NEW_ABSOLUTE_DIRECTORY" >&2; exit 2; }
mkdir "$1"
dst=$(cd "$1" && pwd -P)
tc=$IDEIL_SUITE_TOOLCHAIN_DIR
b=$PWD/.lake/build
mkdir "$dst/check"
scratch=$dst/check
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
rm -r "$scratch"
mkdir -p "$dst/bin" "$dst/cad-compiler/bin" "$dst/cad-compiler/launch" "$dst/plugins" "$dst/lean-libs"
ln -s "$tc" "$dst/toolchain"
for dir in include lib; do ln -s "$tc/$dir" "$dst/$dir"; done
ln -s "$tc/lib" "$dst/cad-compiler/lib"
for tool in clang ld64.lld leanc leanir llvm-ar; do ln -s "$tc/bin/$tool" "$dst/bin/$tool"; done
cp "$tc/bin/lean" "$dst/cad-compiler/bin/"
cp "$tc/LICENSE" "$tc/LICENSES" "$dst/cad-compiler/"
cp "$b/lib/$kernel" "$b/lib/$cad" "$dst/plugins/"
cp -R "$b/lean-libs/"{cadview,leancad,libraries.txt} "$dst/lean-libs/"
cp "$b/bin/cad-measure" "$dst/bin/"
for tool in lean lake; do cp "$b/bin/cad-entry" "$dst/bin/$tool"; done
"$dst/bin/lean" --version
