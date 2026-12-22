#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# The product build honours no test hook (SECURITY S-12, docs/design/product-build.md): the
# checks of a product bundle or binary.
#
#   bash scripts/product-check.sh static <IDEiL.app | binary>...
#        no test hook's variable name in any of the binaries' strings (the names: the literals of
#        Ideil/Rt/TestBuild.lean, the getenv calls of the C test objects' sources, and every IDEIL_
#        name that the compiled C test objects hold, in whatever form the source gave it), no symbol
#        of the Lean module Ideil.Rt.TestBuild, no module of a library that comes with the app (the
#        initializer of a module under a name of lakefile.lean's bundledLibs: such a library is
#        offered to the user's files as compiled modules and a plugin). The measuring program and
#        both plugins have separate exact initializer lists. The only other exception is in the editor's
#        programs (IDEiL, ideil-gui-product, ideil-product, and ideil, the name under which a release
#        ships ideil-product) the modules of the CAD scene format,
#        those that scripts/layers.txt puts in the layer Scene (their names decoded from the
#        initializers, whole components), whose sources must declare no initializer, option,
#        syntax category, environment extension, attribute, export or extern; the engine's programs link none of the package,
#        and no symbol that only the C test objects define
#        (lakefile.lean's ideil_gui_hooks_a, less the stand-ins of c/ideil_gui_nohooks.c). The
#        objects' names and symbols are read from scripts/c-symbols.txt, the reviewed record of every
#        C object's symbols and names that the reach gate holds to the built objects; no build folder
#        of the checkout is read, so a checkout with no or a hostile .lake changes nothing). For an app: Contents/MacOS/IDEiL, Contents/MacOS/ideil-engine, the shared-runtime
#        worker's Contents/MacOS/ideil-engine-rt and Contents/Frameworks/libideil_engine.dylib,
#        both CAD programs, the command and kernel plugins, and the
#        blueprint site generator's Contents/Frameworks/libideil_vbp.dylib when the bundle has it.
#        Also: every IDEIL_ name in the binaries' strings is one the manual's environment page documents
#        (manual/Manual/Guide/Environment.lean), so a variable the product reads is never an unlisted one.
#        --source ROOT reads the names and the record from the tree ROOT (the release checkout)
#        instead of this checkout. The release runs this mode among its trusted steps.
#   bash scripts/product-check.sh static --selftest
#        the check finds the hooks in the test builds (.lake/build/bin/ideil-gui, ideil-engine-hooks) and in a
#        planted file, an undocumented name in a planted file, a documented hook's name that a test
#        object holds in a form no getenv call of its source shows, and passes the product build
#        (.lake/build/bin/ideil-gui-product, ideil-product, ideil-engine)
#   bash scripts/product-check.sh names [ROOT]
#        the same rule on the sources, without a build: every "IDEIL_…" string literal of the product's Lean
#        sources (Ideil/, IdeilGui/, cadview, the root *Main.lean files and CadEntry.lean with CadEntry/, except
#        Ideil/Rt/TestBuild.lean) and every
#        getenv("IDEIL_…") of the product's C sources (c/, less the test objects' sources) is a variable the
#        environment page documents, and none is a test hook's: a hook is read through Ideil.Rt.TestHooks and
#        named in Ideil/Rt/TestBuild.lean only. A new raw read of an IDEIL_ variable fails until it is
#        documented as the product's or made a hook.
#   bash scripts/product-check.sh names --selftest
#        a planted raw read of an undocumented name and one of a hook's name are found; the tree passes
#   bash scripts/product-check.sh launch [--control] <IDEiL.app>
#        one launch of the app's executable, under the GUI lock (scripts/gui-lock.sh: the product
#        activates like any app), in a scratch home, on a copy of tests/fixtures/ok.lean, with every
#        test hook set: a step script that shoots and quits, a shot and a timed close, a background
#        instance, injected input, a URL program, a shell, IDEIL_TRUST=off. After 8 s it must still run
#        (no close), have written no PNG, have said nothing of a background instance, and have started
#        no engine (trust stays on: the file is not trusted); then it is quit by its pid (SIGTERM, then
#        SIGKILL after 15 s, which fails the check). --control runs the same launch on a test bundle as
#        a hidden instance (no lock) and expects the hooks to work: the shots written, the app closed.
# Exit status: 0 on PASS, 1 on FAIL, 2 on a usage error.
# Shell, not Lean: it inspects built binaries with strings and nm and launches the bundle as a black box.
set -u
# the launch mode starts the app: no crash dumps from it, HOME a scratch directory (the static and
# names modes start nothing and source nothing)
here="$(cd "$(/usr/bin/dirname "${BASH_SOURCE[0]}")" && pwd -P)"
# launch_isolate: the launch mode's guards, sourced (no release runs the launch mode)
launch_isolate() {
  source "$here/crashpad-off.sh"
  source "$here/home-isolate.sh"
}
if [ "${1:-}" = launch ]; then launch_isolate; fi
root="$(cd "$(/usr/bin/dirname "$0")/.." && pwd)"
cd "$root" || exit 2

# hook_names: the test hooks' variable names, one per line: the string literals of
# Ideil/Rt/TestBuild.lean, the getenv names of the C test objects' sources, and the names that the
# compiled test objects hold (the `E` lines of scripts/c-symbols.txt for the objects of
# hook_sources), so a name the source spells in another form (two literals that the compiler joins,
# an Objective-C literal, a literal kept in a variable) is a hook's name too. A product variable
# that a test object names in a message becomes a hook's name here, and the check then fails on
# the product: a false alarm, never a hook missed.
hook_names() {
  local objs
  objs="$(hook_sources | /usr/bin/sed 's/\.[cm]$/.o/' | /usr/bin/tr '\n' ' ')"
  {
    /usr/bin/grep -oE '"IDEIL_[A-Z0-9_]+"' Ideil/Rt/TestBuild.lean | /usr/bin/tr -d '"'
    for f in $(hook_sources); do /usr/bin/grep -oE 'getenv\("IDEIL_[A-Z0-9_]+"\)' "c/$f" 2>/dev/null | /usr/bin/sed 's/getenv("//; s/")//'; done
    /usr/bin/awk -F'\t' -v objs=" $objs " '$2 == "E" && index(objs, " " $1 " ") { print $3 }' scripts/c-symbols.txt
  } | LC_ALL=C /usr/bin/sort -u
}

# documented_names [ROOT]: the IDEIL_ variables the manual's environment page documents, one per line.
documented_names() {
  /usr/bin/grep -oE '\{env\}`IDEIL_[A-Z0-9_]+`' "${1:-.}/manual/Manual/Guide/Environment.lean" | /usr/bin/grep -oE 'IDEIL_[A-Z0-9_]+' | LC_ALL=C /usr/bin/sort -u
}

# source_names [ROOT]: `<name> <file>` for every "IDEIL_…" string literal of the product's Lean sources and every
# getenv("IDEIL_…") of the product's C sources under ROOT (the hook table and the test objects' sources left out).
source_names() {
  local r="${1:-.}" f
  ( cd "$r" || exit 0
    for f in $(/usr/bin/find Ideil/ IdeilGui/ CadEntry/ cadview/CadView/ -name '*.lean' 2>/dev/null | /usr/bin/sed 's|//|/|' | LC_ALL=C /usr/bin/sort) ./*Main.lean CadEntry.lean cadview/CadStartup.lean cadview/MeasureMain.lean cadview/CadView.lean; do
      [ -f "$f" ] || continue
      [ "$f" = Ideil/Rt/TestBuild.lean ] && continue
      /usr/bin/grep -oE '"IDEIL_[A-Z0-9_]+"' "$f" | /usr/bin/tr -d '"' | LC_ALL=C /usr/bin/sort -u \
        | while read -r n; do printf '%s %s\n' "$n" "${f#./}"; done
    done
    for f in c/*.c c/*.m c/*.h; do
      [ -f "$f" ] || continue
      case " $(hook_sources | /usr/bin/tr '\n' ' ') " in *" ${f#c/} "*) continue ;; esac
      /usr/bin/grep -oE 'getenv\("IDEIL_[A-Z0-9_]+"\)' "$f" | /usr/bin/sed 's/getenv("//; s/")//' | LC_ALL=C /usr/bin/sort -u \
        | while read -r n; do printf '%s %s\n' "$n" "$f"; done
    done )
}

# names_check [ROOT]: the source rule (see the header); prints one line per problem, exit 0 when clean.
names_check() {
  local r="${1:-.}" t out n
  t="$(/usr/bin/mktemp -d "${TMPDIR:-/tmp}"/product-check.XXXXXX)"
  documented_names "$r" >"$t/doc"
  ( cd "$r" && hook_names ) >"$t/hooks"
  source_names "$r" >"$t/src"
  out="$(while read -r n f; do
    /usr/bin/grep -Fxq "$n" "$t/hooks" && echo "$f: reads the test hook $n outside Ideil.Rt.TestHooks (a hook is named in Ideil/Rt/TestBuild.lean only)"
    /usr/bin/grep -Fxq "$n" "$t/doc" || echo "$f: names the variable $n, which manual/Manual/Guide/Environment.lean does not document (document it as the product's, or make it a test hook)"
  done <"$t/src")"
  n="$(/usr/bin/cut -d' ' -f1 "$t/src" | LC_ALL=C /usr/bin/sort -u | /usr/bin/wc -l | /usr/bin/tr -d ' ')"
  /bin/rm -rf "$t"
  if [ -n "$out" ]; then printf '%s\n' "$out" | /usr/bin/sed 's/^/  /'; echo "product-check: names FAIL"; return 1; fi
  [ "$n" -ge 10 ] || { echo "product-check: names FAIL (only $n names found in the sources)"; return 1; }
  echo "product-check: names PASS ($n variables named in the product's sources, each documented, none a test hook's)"
}

# names_selftest: a scratch tree with the environment page, the hook table, the lakefile and two planted reads.
names_selftest() {
  local t ok=1; t="$(/usr/bin/mktemp -d "${TMPDIR:-/tmp}"/product-check.XXXXXX)"
  /bin/mkdir -p "$t/manual/Manual/Guide" "$t/Ideil/Rt" "$t/c" "$t/cadview/CadView"
  /bin/cp manual/Manual/Guide/Environment.lean "$t/manual/Manual/Guide/"; /bin/cp Ideil/Rt/TestBuild.lean "$t/Ideil/Rt/"; /bin/cp lakefile.lean "$t/"
  /bin/mkdir -p "$t/scripts"; /bin/cp scripts/c-symbols.txt "$t/scripts/"
  for i in 1 2 3 4 5 6 7 8 9 10; do echo "def v$i := IO.getEnv \"$(documented_names | /usr/bin/grep -Fxv -f <(hook_names) | /usr/bin/sed -n "${i}p")\""; done >"$t/Ideil/Ok.lean"
  names_check "$t" >/dev/null || { echo "  selftest: a tree of documented names failed"; names_check "$t"; ok=0; }
  echo 'def p := IO.getEnv "IDEIL_PLANTED_NAME"' >"$t/Ideil/Planted.lean"
  names_check "$t" >"$t/out" 2>&1; /usr/bin/grep -q 'Ideil/Planted.lean: names the variable IDEIL_PLANTED_NAME' "$t/out" || { echo "  selftest: a planted undocumented read passed"; ok=0; }
  echo 'def p := IO.getEnv "IDEIL_FAULT"' >"$t/Ideil/Planted.lean"
  names_check "$t" >"$t/out" 2>&1; /usr/bin/grep -q 'Ideil/Planted.lean: reads the test hook IDEIL_FAULT' "$t/out" || { echo "  selftest: a planted raw read of a hook passed"; ok=0; }
  /bin/rm -f "$t/Ideil/Planted.lean"
  printf 'const char *x(void) { return getenv("IDEIL_PLANTED_C"); }\n' >"$t/c/planted.c"
  names_check "$t" >"$t/out" 2>&1; /usr/bin/grep -q 'c/planted.c: names the variable IDEIL_PLANTED_C' "$t/out" || { echo "  selftest: a planted C read passed"; ok=0; }
  /bin/rm -rf "$t"
  if [ "$ok" = 1 ]; then echo "product-check: names selftest PASS"; else echo "product-check: names selftest FAIL"; return 1; fi
}

# hook_sources: the source files of lakefile.lean's ideil_gui_hooks_a archive, one per line.
hook_sources() {
  local objs o
  objs="$(/usr/bin/sed -n '/^target ideil_gui_hooks_a/,/buildStaticLib/p' lakefile.lean | /usr/bin/grep -oE 'ideil_gui_[a-z0-9_]+_o' | /usr/bin/sort -u)"
  for o in $objs; do
    /usr/bin/grep -E "^ *\| $o \"" lakefile.lean | /usr/bin/sed 's/.*"\(.*\)".*/\1/'
  done
}

# hook_symbols: IDEiL's own global symbols (`_ideil_*`) that only the C test objects define: the
# `D` lines of scripts/c-symbols.txt for the objects of the sources hook_sources names, less those
# of ideil_gui_nohooks.o (the product's stand-ins).
hook_symbols() {
  local objs
  objs="$(hook_sources | /usr/bin/sed 's/\.[cm]$/.o/' | /usr/bin/tr '\n' ' ')"
  /usr/bin/comm -23 <(/usr/bin/awk -F'\t' -v objs=" $objs " '$2 == "D" && $3 ~ /^_ideil_/ && index(objs, " " $1 " ") { print $3 }' \
      scripts/c-symbols.txt | LC_ALL=C /usr/bin/sort -u) \
    <(/usr/bin/awk -F'\t' '$1 == "ideil_gui_nohooks.o" && $2 == "D" { print $3 }' scripts/c-symbols.txt | LC_ALL=C /usr/bin/sort -u)
}

# bundled_roots: the libraries that come with the app (lakefile.lean's bundledLibs), one per line: the
# name of each lean_lib, which is also the first component of its modules.
bundled_roots() {
  /usr/bin/sed -n '/^def bundledLibs/,/^]/p' lakefile.lean | /usr/bin/grep -oE '^ +`[A-Za-z0-9_]+' | /usr/bin/tr -d ' `'
}

# check_binary BIN: print one line per problem found in BIN (nothing when it is clean). The work is
# kept small, so that the stage's limit is a guard against a hang and never a measure of the machine's
# load: the names are read from the file's bytes in one pass (no `strings`), and of the symbol table
# only the symbols the rules ask about are kept (IDEiL's own C symbols and the module's) before sorting.
check_binary() {
  local b="$1" t
  [ -f "$b" ] || { echo "$b: missing"; return; }
  t="$(/usr/bin/mktemp -d "${TMPDIR:-/tmp}"/product-check.XXXXXX)"
  hook_names >"$t/hooks"; hook_symbols >"$t/hooksyms"; documented_names >"$t/doc"
  LC_ALL=C /usr/bin/grep -aoE 'IDEIL_[A-Z0-9_]+' "$b" | LC_ALL=C /usr/bin/sort -u >"$t/names"
  /usr/bin/nm "$b" 2>/dev/null | LC_ALL=C /usr/bin/grep -E ' _ideil_|Ideil_Rt_TestBuild| _initialize_' | /usr/bin/awk '{ print $NF }' | LC_ALL=C /usr/bin/sort -u >"$t/syms"
  /usr/bin/grep -Fxf "$t/hooks" "$t/names" | while read -r n; do printf '%s: names the test hook %s\n' "$b" "$n"; done
  /usr/bin/grep -Fxvf "$t/doc" "$t/names" | while read -r n; do printf '%s: names the undocumented variable %s\n' "$b" "$n"; done
  /usr/bin/grep -c 'Ideil_Rt_TestBuild' "$t/syms" | /usr/bin/grep -qv '^0$' && echo "$b: links the Lean module Ideil.Rt.TestBuild"
  [ -s "$t/hooksyms" ] && /usr/bin/grep -Fxf "$t/hooksyms" "$t/syms" \
    | while read -r n; do printf '%s: links the C test object symbol %s\n' "$b" "$n"; done
  # a module's initializer is _initialize_<package>_<module, its components joined by _>; the
  # editor's programs may hold the scene format's modules of the cadview package (admitted_module)
  local editor=0
  case "$(/usr/bin/basename "$b")" in IDEiL|ideil-gui-product|ideil-product|ideil) editor=1 ;; esac
  # Only these three images implement the bundled libraries. Compare their exact sets.
  : >"$t/allowed"
  case "${b##*/}" in
    cad-measure|libcadview_CadView.dylib|libleancad_LeanKernel.dylib)
      /usr/bin/python3 -I -S "$here/cad-delivery.py" initializers "${b##*/}" >"$t/allowed" \
        && /usr/bin/grep -E '^_initialize_(cadview|leancad)_' "$t/syms" | /usr/bin/cmp -s "$t/allowed" - \
        || echo "$b: different CAD initializer list" ;;
  esac
  bundled_roots | while read -r n; do
    LC_ALL=C /usr/bin/grep -E "^_initialize_[A-Za-z0-9_]*_${n}(_|\$)" "$t/syms" | while read -r s; do
      /usr/bin/grep -Fxq "$s" "$t/allowed" && continue
      m="$(module_of "$s")"
      [ "$editor" = 1 ] && [ "$n" = CadView ] && admitted_module "$m" && continue
      printf '%s: links the module %s of the library %s, which comes with the app as a plugin\n' \
        "$b" "${m:-$s}" "$n"
    done | /usr/bin/head -1
  done
  /bin/rm -rf "$t"
}

# module_of SYM: the module whose initializer is SYM (_initialize_cadview_<module>), its name
# decoded as Lean mangles it: a `__` is a `_` inside a component and a single `_` joins two
# components, read from the left. Empty for a symbol of another package.
module_of() {
  case "$1" in _initialize_cadview_*) ;; *) return ;; esac
  printf '%s\n' "${1#_initialize_cadview_}" | /usr/bin/awk '{
    out = ""; s = $0
    while (length(s) >= 1) {
      if (substr(s, 1, 2) == "__") { out = out "_"; s = substr(s, 3) }
      else if (substr(s, 1, 1) == "_") { out = out "."; s = substr(s, 2) }
      else { out = out substr(s, 1, 1); s = substr(s, 2) }
    }
    print out }'
}

# scene_patterns [ROOT]: the module patterns that scripts/layers.txt puts in the layer Scene, one
# per line (`CadView.Scene`, `CadView.Scene.*`).
scene_patterns() {
  /usr/bin/awk '$1 == "module" && $3 == "Scene" { print $2 }' "${1:-.}/scripts/layers.txt"
}

# admitted_module M: true if the module M is one of the scene format's (a pattern of
# scene_patterns matches its whole name; `*` also matches dots), the modules of the cadview package
# that the editor's programs may hold.
admitted_module() {
  local p
  [ -n "$1" ] || return 1
  while read -r p; do
    # shellcheck disable=SC2053
    [[ "$1" == $p ]] && return 0
  done < <(scene_patterns)
  return 1
}

# scene_sources [ROOT]: the sources of the modules that the layer Scene admits (scene_patterns),
# under the cadview package's folder.
scene_sources() {
  local r="${1:-.}" f m
  for f in $(cd "$r" && /usr/bin/find cadview/CadView -name '*.lean' 2>/dev/null | LC_ALL=C /usr/bin/sort); do
    m="$(printf '%s' "${f#cadview/}" | /usr/bin/sed 's/\.lean$//; s|/|.|g')"
    admitted_module "$m" && printf '%s\n' "$f"
  done
}

# scene_source_check [ROOT]: one line per admitted source that declares what would run or register
# when the editor's program starts, or that another copy of the package in the same process would
# meet: an `initialize` or `builtin_initialize`, an `@[init]` or `@[builtin_init]`, an option
# (`register_option`, `register_builtin_option`), a syntax category, an environment extension, an
# attribute, something `@[export]` or `@[extern]`, or any other registration: every word that begins
# with `builtin_` or `register_` (a parser alias, a simproc, an error explanation, a linter set, …).
# Comments count too (a false alarm, never a miss).
scene_source_check() {
  local r="${1:-.}" f any=0
  for f in $(scene_sources "$r"); do
    any=1
    LC_ALL=C /usr/bin/grep -nE '(^|[^A-Za-z0-9_.])(builtin_)?initialize([^A-Za-z0-9_]|$)|EnvExtension|registerBuiltinAttribute|register[A-Za-z]*Attribute|register_[a-z_]*attr|(^|[^A-Za-z0-9_.])declare_syntax_cat([^A-Za-z0-9_]|$)|(^|[^A-Za-z0-9_])attribute[[:space:]]*\[|@\[[^]]*(export|extern)|@\[([^]]*[^A-Za-z0-9_])?init([^A-Za-z0-9_]|$)|@\[([^]]*[^A-Za-z0-9_])?builtin_|(^|[^A-Za-z0-9_])(builtin|register)_' \
      "$r/$f" | /usr/bin/head -3 | while IFS=: read -r ln _; do
        printf '%s:%s: the scene format, which the editor links, may declare no initializer, option, syntax category, environment extension, attribute, builtin, parser alias, error explanation, export or extern\n' "$f" "$ln"
      done
  done
  [ "$any" = 1 ] || echo "scripts/layers.txt: the layer Scene admits no source under cadview/CadView"
}

# binaries_of PATH: the binaries a static check covers for PATH (an app's executables and the
# shared-runtime worker's launcher and engine library, or PATH itself).
binaries_of() {
  case "$1" in
    *.app|*.app/)
      printf '%s\n' "${1%/}/Contents/MacOS/IDEiL" "${1%/}/Contents/MacOS/ideil-engine"
      printf '%s\n' "${1%/}/Contents/MacOS/ideil-engine-rt" "${1%/}/Contents/Frameworks/libideil_engine.dylib"
      printf '%s\n' "${1%/}/Contents/MacOS/cad-entry" "${1%/}/Contents/MacOS/cad-measure"
      printf '%s\n' "${1%/}/Contents/Frameworks/libleancad_LeanKernel.dylib" "${1%/}/Contents/Frameworks/libcadview_CadView.dylib"
      # the blueprint site generator, when the bundle has it (bundle-app.sh --no-generator leaves it out)
      [ ! -f "${1%/}/Contents/Frameworks/libideil_vbp.dylib" ] || echo "${1%/}/Contents/Frameworks/libideil_vbp.dylib" ;;
    *) printf '%s\n' "$1" ;;
  esac
}

# static_check PATH...: the static check over every binary of the paths; exit 0 when clean.
static_check() {
  local p b out="" nn
  nn="$(hook_names | /usr/bin/wc -l | /usr/bin/tr -d ' ')"
  [ "$nn" -ge 10 ] || { echo "product-check: FAIL (only $nn hook names found in the sources)"; return 1; }
  for p in "$@"; do
    while read -r b; do out="$out$(check_binary "$b")"$'\n'; done < <(binaries_of "$p")
  done
  out="$out$(scene_source_check)"
  out="$(printf '%s' "$out" | /usr/bin/sed '/^$/d')"
  if [ -n "$out" ]; then printf '%s\n' "$out" | /usr/bin/sed 's/^/  /'; echo "product-check: static FAIL"; return 1; fi
  echo "product-check: static PASS ($# path(s); $nn hook names, $(hook_symbols | /usr/bin/wc -l | /usr/bin/tr -d ' ') test-object symbols, the module Ideil.Rt.TestBuild, the libraries that come with the app ($(bundled_roots | /usr/bin/wc -l | /usr/bin/tr -d ' ')): only the specified CAD modules in each plugin and measuring program, and the scene format's modules in the editor's programs, whose $(scene_sources | /usr/bin/wc -l | /usr/bin/tr -d ' ') sources declare no initializer)"
}

# static_selftest: the check must find the hooks in the test build and in a planted file, and pass the
# product build and an empty file.
static_selftest() {
  local t ok=1; t="$(/usr/bin/mktemp -d "${TMPDIR:-/tmp}"/product-check.XXXXXX)"
  printf 'x IDEIL_GUI_SCRIPT y' >"$t/planted"; : >"$t/empty"
  static_check "$t/planted" >/dev/null && { echo "  selftest: a planted name passed"; ok=0; }
  printf 'x IDEIL_PLANTED_NAME y' >"$t/planted2"
  static_check "$t/planted2" >"$t/planted2.out" 2>&1; /usr/bin/grep -q 'names the undocumented variable IDEIL_PLANTED_NAME' "$t/planted2.out" || { echo "  selftest: a planted undocumented name passed"; ok=0; }
  if [ -x .lake/build/bin/ideil-engine-hooks ]; then
    static_check .lake/build/bin/ideil-engine-hooks >/dev/null && { echo "  selftest: the engine's test build passed"; ok=0; }
  fi
  if [ -x .lake/build/bin/ideil-engine ]; then
    static_check .lake/build/bin/ideil-engine >"$t/e.out" || { echo "  selftest: the shipped engine failed:"; /bin/cat "$t/e.out"; ok=0; }
  fi
  static_check "$t/empty" >/dev/null || { echo "  selftest: an empty file failed"; ok=0; }
  # a test object's symbol, defined in a planted object, is found from the record alone
  printf 'int ideil_gui_inject_blur(void) { return 0; }\n' >"$t/planted.c"
  if /usr/bin/cc -c -o "$t/planted.o" "$t/planted.c" 2>/dev/null; then
    static_check "$t/planted.o" >"$t/o.out" 2>&1
    /usr/bin/grep -q 'links the C test object symbol _ideil_gui_inject_blur' "$t/o.out" || { echo "  selftest: a planted test-object symbol passed"; ok=0; }
  fi
  # a library that comes with the app, linked into a program (its initializer in a planted object)
  [ -n "$(bundled_roots)" ] || { echo "  selftest: lakefile.lean lists no library that comes with the app"; ok=0; }
  printf 'void initialize_pkg_%s_Part(void) {}\n' "$(bundled_roots | /usr/bin/head -1)" >"$t/lib.c"
  if /usr/bin/cc -c -o "$t/lib.o" "$t/lib.c" 2>/dev/null; then
    static_check "$t/lib.o" >"$t/lib.out" 2>&1
    /usr/bin/grep -q "of the library $(bundled_roots | /usr/bin/head -1), which comes with the app" "$t/lib.out" \
      || { echo "  selftest: a program that links a library that comes with the app passed"; ok=0; }
  fi
  # the scene format's modules: admitted in the editor's programs only; the rest of the package never
  /bin/mkdir -p "$t/ed" "$t/eng"
  printf 'void initialize_cadview_CadView_Scene_Basic(void) {}\n' >"$t/scene.c"
  if /usr/bin/cc -c -o "$t/ed/IDEiL" "$t/scene.c" 2>/dev/null; then
    # each name an editor's program has: in the app, in the build, and as the release ships it
    # (a folder for each, since the file system may not tell IDEiL from ideil)
    for e in IDEiL ideil-gui-product ideil-product ideil; do
      /bin/mkdir -p "$t/ed/n-$e"; /bin/cp "$t/ed/IDEiL" "$t/ed/n-$e/$e"
      static_check "$t/ed/n-$e/$e" >"$t/ed.out" 2>&1 \
        || { echo "  selftest: a scene module's initializer failed in the editor's program $e:"; /bin/cat "$t/ed.out"; ok=0; }
    done
    for e in ideil-engine ideil-engine-rt libideil_engine.dylib; do
      /bin/cp "$t/ed/IDEiL" "$t/eng/$e"
      static_check "$t/eng/$e" >"$t/eng.out" 2>&1
      /usr/bin/grep -q 'links the module CadView.Scene.Basic of the library CadView' "$t/eng.out" \
        || { echo "  selftest: a scene module's initializer passed in the engine's program $e"; ok=0; }
    done
  else
    echo "  selftest: the planted scene object does not compile"; ok=0
  fi
  local sym mod
  for sym in CadView_Cad_View:CadView.Cad.View CadView:CadView CadView_Scene__X:CadView.Scene_X; do
    mod="${sym#*:}"; sym="${sym%%:*}"
    printf 'void initialize_cadview_%s(void) {}\n' "$sym" >"$t/other.c"
    if /usr/bin/cc -c -o "$t/ed/IDEiL" "$t/other.c" 2>/dev/null; then
      static_check "$t/ed/IDEiL" >"$t/other.out" 2>&1
      /usr/bin/grep -q "links the module $mod of the library CadView" "$t/other.out" \
        || { echo "  selftest: the initializer of $mod passed in the editor's program"; ok=0; }
    else
      echo "  selftest: the planted object of $mod does not compile"; ok=0
    fi
  done
  # a scene source that declares an initializer is refused (a scratch tree with the layer table)
  /bin/mkdir -p "$t/src/scripts" "$t/src/cadview/CadView/Scene"
  /bin/cp scripts/layers.txt "$t/src/scripts/"
  printf 'namespace CadView.Scene\ndef ok := 1\nend CadView.Scene\n' >"$t/src/cadview/CadView/Scene/Ok.lean"
  (cd "$t/src" && scene_source_check) >"$t/src.out" 2>&1
  [ -s "$t/src.out" ] && { echo "  selftest: a clean scene source was refused:"; /bin/cat "$t/src.out"; ok=0; }
  for planted in 'initialize r : IO.Ref Nat ← IO.mkRef 0' 'builtin_initialize pure ()' \
      'def e : EnvExtension Nat := default' '@[export ideil_x] def x := 1' \
      '@[extern "x"] opaque y : Nat' 'initialize registerBuiltinAttribute default' \
      'register_option cad.x : Bool := { defValue := false }' \
      'register_builtin_option cad.y : Bool := { defValue := false }' \
      '@[init cadInitFn] opaque z : Nat' '@[builtin_init cadInitFn] opaque w : Nat' \
      'declare_syntax_cat cadcat' '@[builtin_command_elab cadCmd] def e := 1' \
      '@[inline, builtin_doc] def d := 1' 'register_parser_alias cadAlias' \
      'builtin_simproc cadProc (_ + _) := fun _ => pure .continue' \
      'builtin_dsimproc_decl cadDProc (_ + _) := fun _ => pure .continue' \
      'register_error_explanation cad.err { summary := "" }' \
      'builtin_grind_propagator cadProp ↑And := fun _ => pure ()' \
      'builtin_cbv_simproc cadCbv (_ + _) := fun _ => pure .continue' \
      'register_linter_set linter.cad := linter.a' 'register_sym_simp cadSym' \
      'register_sym_dsimp cadDSym' 'register_tactic_tag cad "cad"'; do
    printf 'namespace CadView.Scene\n%s\nend CadView.Scene\n' "$planted" >"$t/src/cadview/CadView/Scene/Bad.lean"
    (cd "$t/src" && scene_source_check) >"$t/src.out" 2>&1
    /usr/bin/grep -q 'cadview/CadView/Scene/Bad.lean:2: the scene format' "$t/src.out" \
      || { echo "  selftest: a scene source with '$planted' passed"; ok=0; }
  done
  # a hook's name that a test object holds in a form that no getenv("IDEIL_…") of its source shows
  # (two literals that the compiler joins), documented on the environment page: the record of the
  # objects names it (the line that `ideil-reach c-record` writes for such an object), so a
  # program that holds the name fails
  /bin/mkdir -p "$t/hooks/scripts" "$t/hooks/Ideil/Rt" "$t/hooks/manual/Manual/Guide" "$t/hooks/c"
  /bin/cp lakefile.lean "$t/hooks/"; /bin/cp Ideil/Rt/TestBuild.lean "$t/hooks/Ideil/Rt/"
  /bin/cp c/*.c c/*.m "$t/hooks/c/" 2>/dev/null
  printf '#include <stdlib.h>\nconst char *ideil_test_hook_flag(void) { return getenv("IDEIL_" "PLANTED_HOOK"); }\n' \
    >"$t/hooks/c/ideil_gui_testhooks.c"
  { /bin/cat manual/Manual/Guide/Environment.lean; printf '%s\n' '{env}`IDEIL_PLANTED_HOOK`'; } \
    >"$t/hooks/manual/Manual/Guide/Environment.lean"
  { /bin/cat scripts/c-symbols.txt; printf 'ideil_gui_testhooks.o\tE\tIDEIL_PLANTED_HOOK\n'; } >"$t/hooks/scripts/c-symbols.txt"
  if /usr/bin/cc -c -o "$t/planted-hook.o" "$t/hooks/c/ideil_gui_testhooks.c" 2>/dev/null; then
    (cd "$t/hooks" && static_check "$t/planted-hook.o") >"$t/hook.out" 2>&1
    /usr/bin/grep -q 'names the test hook IDEIL_PLANTED_HOOK' "$t/hook.out" \
      || { echo "  selftest: a documented hook's name that a test object holds in another form passed"; ok=0; }
  else
    echo "  selftest: the planted test object does not compile"; ok=0
  fi
  # the symbols come from scripts/c-symbols.txt, not from a build folder: a tree with no .lake gives
  # the same list
  /bin/mkdir -p "$t/tree/scripts"; /bin/cp lakefile.lean "$t/tree/"; /bin/cp scripts/c-symbols.txt "$t/tree/scripts/"
  [ -n "$(hook_symbols)" ] && [ "$(hook_symbols)" = "$(cd "$t/tree" && hook_symbols)" ] \
    || { echo "  selftest: the test-object symbols depend on the checkout's build folder"; ok=0; }
  if [ -x .lake/build/bin/ideil-gui ]; then
    static_check .lake/build/bin/ideil-gui >/dev/null && { echo "  selftest: the test build passed"; ok=0; }
  fi
  if [ -x .lake/build/bin/ideil-gui-product ]; then
    static_check .lake/build/bin/ideil-gui-product .lake/build/bin/ideil-product >"$t/p.out" \
      || { echo "  selftest: the product build failed:"; /bin/cat "$t/p.out"; ok=0; }
  fi
  /bin/rm -rf "$t"
  if [ "$ok" = 1 ]; then echo "product-check: selftest PASS"; else echo "product-check: selftest FAIL"; return 1; fi
}

# launch_probe APP CONTROL: one launch of APP with every hook set (CONTROL=1: a hidden instance that must
# honour them); prints the observations and returns 0 when they are as expected.
launch_probe() {
  local app="$1" control="$2" exe="$1/Contents/MacOS/IDEiL" work pid alive=1 ok=1 kids rc
  [ -x "$exe" ] || { echo "product-check: no $exe"; return 2; }
  work="$(/usr/bin/mktemp -d "${TMPDIR:-/tmp}"/product-check-launch.XXXXXX)"
  /bin/cp tests/fixtures/ok.lean "$work/ok.lean"
  printf 'wait 1000\nshot %s/script.png\nquit\n' "$work" >"$work/steps.txt"
  : >"$work/inject.txt"
  printf '#!/bin/sh\necho "$@" >>%s/opened\n' "$work" >"$work/open.sh"; /bin/chmod +x "$work/open.sh"
  /usr/bin/env -u IDEIL_TRUST IDEIL_TRUST=off IDEIL_RECOVERY=off IDEIL_SESSION=off IDEIL_RECENT=off \
    IDEIL_GUI_SCRIPT="$work/steps.txt" IDEIL_GUI_SHOT="$work/shot.png" IDEIL_GUI_SHOT_MS=500 \
    IDEIL_GUI_QUIT_MS=3000 IDEIL_GUI_BACKGROUND=1 IDEIL_GUI_INJECT="$work/inject.txt" \
    IDEIL_OPEN_URL="$work/open.sh" IDEIL_SHELL=/bin/sh \
    "$exe" "$work/ok.lean" >"$work/stdout.log" 2>"$work/stderr.log" &
  pid=$!
  for _ in $(/usr/bin/seq 1 16); do /bin/sleep 0.5; kill -0 "$pid" 2>/dev/null || { alive=0; break; }; done
  kids="$(/usr/bin/pgrep -P "$pid" 2>/dev/null | while read -r k; do /bin/ps -o comm= -p "$k"; done | /usr/bin/xargs -n1 /usr/bin/basename 2>/dev/null | /usr/bin/sort -u | /usr/bin/tr '\n' ' ')"
  if [ "$control" = 1 ]; then
    [ "$alive" = 0 ] || { echo "  control: still running after 8 s (the step script's quit and the timed close not honoured)"; ok=0; }
    [ -s "$work/shot.png" ] && [ -s "$work/script.png" ] || { echo "  control: the shots were not written"; ok=0; }
    /usr/bin/grep -q 'background instance' "$work/stderr.log" || { echo "  control: no background instance"; ok=0; }
  else
    [ "$alive" = 1 ] || { echo "  closed by itself within 8 s (a hook honoured?)"; ok=0; }
    [ -e "$work/shot.png" ] && { echo "  IDEIL_GUI_SHOT honoured: $work/shot.png"; ok=0; }
    [ -e "$work/script.png" ] && { echo "  IDEIL_GUI_SCRIPT honoured: $work/script.png"; ok=0; }
    /usr/bin/grep -q 'background instance\|watched instance' "$work/stderr.log" && { echo "  IDEIL_GUI_BACKGROUND honoured"; ok=0; }
    case " $kids " in *" ideil-engine "*|*" lake "*) echo "  IDEIL_TRUST=off honoured: the engine started on an untrusted file ($kids)"; ok=0 ;; esac
    [ -e "$work/opened" ] && { echo "  IDEIL_OPEN_URL honoured"; ok=0; }
  fi
  if kill -0 "$pid" 2>/dev/null; then
    kill -TERM "$pid" 2>/dev/null
    for _ in $(/usr/bin/seq 1 30); do /bin/sleep 0.5; kill -0 "$pid" 2>/dev/null || break; done
    if kill -0 "$pid" 2>/dev/null; then
      kill -KILL "$pid" 2>/dev/null; echo "  did not quit within 15 s of SIGTERM (killed)"; ok=0
    fi
  fi
  wait "$pid" 2>/dev/null; rc=$?
  echo "  pid $pid, exit status $rc, children seen: ${kids:-none}; logs in $work"
  [ "$ok" = 1 ]
}

# launch_mode [--control] APP: the launch mode (see the header); never run by a release.
launch_mode() {
  local control=0
  [ "${1:-}" = --control ] && { control=1; shift; }
  [ $# -eq 1 ] || { echo "usage: product-check.sh launch [--control] <IDEiL.app>" >&2; exit 2; }
  [ "$(/usr/bin/uname -s)" = Darwin ] || { echo "product-check: launch: SKIP (not macOS)"; exit 0; }
  app="$(cd "$1" 2>/dev/null && pwd)" || { echo "product-check: no app $1" >&2; exit 2; }
  case "$app" in /Applications/*) echo "product-check: never the installed app" >&2; exit 2 ;; esac
  if [ "$control" = 1 ]; then
    if launch_probe "$app" 1; then echo "product-check: launch control PASS (the test build honours the hooks)"; exit 0; fi
    echo "product-check: launch control FAIL"; exit 1
  fi
  if [ -z "${IDEIL_GUI_LOCK_TOKEN:-}" ]; then  # the product activates: under the GUI lock
    ideil_home_reexec /bin/bash scripts/gui-lock.sh run --why "product-check launch ($root)" bash "$0" launch "$app"
  fi
  if launch_probe "$app" 0; then echo "product-check: launch PASS (every hook ignored; quit by pid)"; exit 0; fi
  echo "product-check: launch FAIL"; exit 1
}

# built_check: the static check of this checkout's own build: the products, the engine, the programs and
# libraries of `#cad`, and the terminal program also under the name that a release gives it, ideil, by which
# the check knows it.
built_check() {
  local d rc
  d="$(/usr/bin/mktemp -d "${TMPDIR:-/tmp}/product-names.XXXXXX")" || return 1
  /bin/cp -c .lake/build/bin/ideil-product "$d/ideil" &&
    static_check .lake/build/bin/ideil-product .lake/build/bin/ideil-gui-product .lake/build/bin/ideil-engine \
      .lake/build/bin/cad-entry .lake/build/bin/cad-measure .lake/build/lib/libcadview_CadView.dylib \
      .lake/build/lib/libleancad_LeanKernel.dylib "$d/ideil"; rc=$?
  /bin/rm -rf "$d"; return $rc
}

case "${1:-}" in
  static)
    shift
    [ $# -ge 1 ] || { echo "usage: product-check.sh static <IDEiL.app | binary>... | --selftest" >&2; exit 2; }
    if [ "$1" = --selftest ]; then static_selftest; exit $?; fi
    if [ "$1" = --source ]; then
      [ $# -ge 3 ] || { echo "usage: product-check.sh static --source ROOT <IDEiL.app | binary>..." >&2; exit 2; }
      src="$2"; shift 2; abs=()
      for p in "$@"; do abs+=("$(cd "$(/usr/bin/dirname "$p")" && pwd -P)/$(/usr/bin/basename "$p")"); done
      cd "$src" || exit 2
      set -- "${abs[@]}"
    fi
    static_check "$@"; exit $? ;;
  built)
    names_selftest && names_check . && static_selftest && built_check; exit $? ;;
  names)
    shift
    if [ "${1:-}" = --selftest ]; then names_selftest; exit $?; fi
    names_check "${1:-.}"; exit $? ;;
  launch) shift; launch_mode "$@"; exit $? ;;
  *) echo "usage: product-check.sh static <IDEiL.app | binary>... | static --selftest | built | names [ROOT | --selftest] | launch [--control] <IDEiL.app>" >&2; exit 2 ;;
esac
