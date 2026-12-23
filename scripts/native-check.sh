#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# The C and Objective-C layer (c/) under the address checker and the undefined-behaviour checker of the system's
# clang, driven by the tests that exist (docs/HARDENING.md, "The memory checkers"). macOS only.
#   scripts/native-check.sh                 build the checked programs, run every stage
#   scripts/native-check.sh STAGE...        build them, run these: ring rt pass3d native unit stub terminal engine gui
#   scripts/native-check.sh --plants        planted faults are each reported (in scratch copies of c/ideil_gui_words.c)
# The checked copies are in .lake/checked (scripts/NativeCheck.lean); .lake/build is read and never written after
# Lake's own build: the run compares the sums of its programs, libraries and C objects before and after, and the
# product's programs must not name the checkers' runtime.
# Every report is a file in .lake/checked/reports. A report fails the run; there is no list of exceptions.
# A stage's own checks count too. The timing units are left out: the checkers slow the C layer down.
# The interface runs as the stub, offscreen, or in a hidden window (IDEIL_GUI_BACKGROUND=1); no device is opened.
# Exit status: 0 when every stage passed and there is no report, 1 otherwise, 2 on a bad argument.
# Shell, not Lean: it is the suite runner around the test programs, which it runs under a scratch home.
set -u
source "$(dirname "${BASH_SOURCE[0]}")/crashpad-off.sh"  # a report ends its program with abort: no dumps
source "$(dirname "${BASH_SOURCE[0]}")/home-isolate.sh"
cd "$(dirname "${BASH_SOURCE[0]}")/.." || exit 1
source scripts/env.sh
[ "$(uname)" = Darwin ] || { echo "native-check: macOS only"; exit 2; }
lake="$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake"
out=.lake/checked; reports=$out/reports; logs=$out/logs
san="-O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer"
ALL="ring rt pass3d native unit stub terminal engine gui"
# the engine lanes: the worker, its supervisor and the shared runtime on the plain fixtures; not the lanes that start
# other toolchains or plant altered files, whose programs hold no C of ours
LANES="feat:hover feat:complete rename symbols status scratch misc runtime helpers"
# the terminal's modules that drive the C layer: raw mode, the pseudo-terminal, signals, spawning, recovery copies
# (test_spawn_attrs is left out: it aborts a worker on purpose and wants the words of Lean's own signal handler)
PTY="test_signals_recovery test_child_fds test_resize_and_stderr test_bracketed_paste test_hot_exit"
# the scripted flows of the hidden interface: flow, file under tests/fixtures, settings
FLOWS="menus_mouse:ok.lean:IDEIL_CHROME=on IDEIL_ENGINE=embedded IDEIL_INFOVIEW_AUTO=off
find_toggles_mouse:find/find.lean:IDEIL_CHROME=on IDEIL_ENGINE=off
window_resize_mouse:ok.lean:IDEIL_CHROME=on IDEIL_ENGINE=off
image_mouse:img/a.png:
glyphs_cjk:wide.lean:
web_view_mouse:ok.lean:IDEIL_CHROME=on IDEIL_WEB_TEST_URL=file://$PWD/tests/fixtures/web/hello.html"

# The checks that measure the program's own memory: the checkers keep freed blocks for a while, so what they measure is
# not comparable here. A stage whose failed checks are all among them passes, with a note; a report still fails it.
MEASURED='^FAIL: serve memory: 32 requests at once '

# reports_in: the files that hold a report (a file with only the symbolizer's notes is none).
reports_in() { grep -lE 'ERROR: AddressSanitizer|runtime error:|SUMMARY:' "$reports"/* 2>/dev/null; }

# plants: the checkers report a read past an array, one past a Lean ByteArray, and a signed overflow, and nothing in the same code without them.
plants() {
  local t bad=0 p want; t="$(mktemp -d)"
  for p in none read bytes overflow; do
    cp c/ideil_gui_words.c "$t/$p.c"
    { echo '#include <stdlib.h>'; echo 'int main(int n, char **v) { (void)v; int *a = calloc(4, sizeof *a), r = 0;'
      case $p in none) echo 'r = a[n];' ;; read) echo 'r = a[n + 3];' ;; overflow) echo 'r = 2147483647 + n;' ;;
        bytes) echo 'lean_sarray_object *s = calloc(1, 64); lean_set_st_header((lean_object *)s, LeanScalarArray, 1); s->m_size = s->m_capacity = 3;'
          echo 'r = lean_sarray_cptr((lean_object *)s)[n + 2]; free(s);' ;; esac
      echo 'free(a); return r == 7; }'; } >>"$t/$p.c"
    # shellcheck disable=SC2086
    cc $san -include tests/build/checked_lean.h -Ic -I"$IDEIL_SUITE_TOOLCHAIN_DIR/include" "$t/$p.c" -Wl,-undefined,dynamic_lookup -o "$t/$p" || { bad=1; continue; }
    "$t/$p" >"$t/$p.log" 2>&1
    case $p in none) want='' ;; read | bytes) want='heap-buffer-overflow' ;; overflow) want='signed integer overflow' ;; esac
    if [ -z "$want" ]; then [ -s "$t/$p.log" ] && { echo "plants: a report without a plant"; cat "$t/$p.log"; bad=1; }
    else grep -q "$want" "$t/$p.log" || { echo "plants: no report of the $p"; cat "$t/$p.log"; bad=1; }; fi
  done
  rm -rf "$t"; [ $bad = 0 ] && echo "native-check plants: PASS (a read past an array and past a ByteArray, a signed overflow)"; return $bad
}

# sums: the sums of what Lake built that a checked build could touch.
sums() { find .lake/build/bin .lake/build/c .lake/build/lib -maxdepth 1 -type f -print0 | sort -z | xargs -0 shasum; }

[ "${1:-}" = --plants ] && { plants; exit; }
stages="${*:-$ALL}"
for s in $stages; do case " $ALL " in *" $s "*) ;; *) echo "native-check: no stage $s (of: $ALL)"; exit 2 ;; esac; done
case " $stages " in *" terminal "*) python3 -c 'import pexpect, pyte' 2>/dev/null ||
  { echo "native-check: the terminal stage needs the Python modules pexpect and pyte"; exit 2; } ;; esac
programs="ideil-rt-test ideil-test ideil-gui-test ideil-pass3d-test ideil-native-test ideil-gui ideil ideil-engine ideil-engine-hooks ideil-engine-rt"
# shellcheck disable=SC2086
"$lake" build --wfail $programs ideil-engine-lib lean-libs || exit 1
rm -rf "$out"; mkdir -p "$logs"
sums >"$logs/before"
# shellcheck disable=SC2086
"$lake" env lean --run scripts/NativeCheck.lean $programs libideil_engine.dylib || exit 1
bad=0
# run STAGE CMD...: one stage, its output in a log; its result and its new reports in one line.
run() {
  local s=$1 rc n0 n1 note=""; shift
  n0=$(reports_in | wc -l); "$@" </dev/null >"$logs/$s.log" 2>&1; rc=$?; n1=$(reports_in | wc -l)
  if [ $rc = 1 ] && grep -q '^FAIL' "$logs/$s.log" && ! grep '^FAIL' "$logs/$s.log" | grep -qvE "$MEASURED"; then
    rc=0; note=", not comparable: $(grep '^FAIL' "$logs/$s.log")"; fi
  [ $rc = 0 ] && [ "$n0" = "$n1" ] || bad=1
  echo "native-check $s: exit $rc, $((n1 - n0)) reports ($logs/$s.log)$note"
}
b=$out/bin; leak="bash scripts/home-leak-check.sh env"
for s in $stages; do
  # shellcheck disable=SC2086
  case $s in
    ring) run ring bash -c "cc $san tests/build/ndof_ring.c -o $b/ndof-ring && $b/ndof-ring" ;;
    rt) run rt "$b/ideil-rt-test" --all ;;
    unit) run unit env IDEIL_TEST_SHARD=1/1 "$b/ideil-test" ;;
    stub) run stub $leak IDEIL_TEST_SHARD=1/1 "$b/ideil-gui-test" ;;
    pass3d) run pass3d $leak "$b/ideil-pass3d-test" --all ;;
    native) run native env IDEIL_SUITE_BUILD=$out bash tests/gui/native_view.sh ;;
    terminal) run terminal env IDEIL_SUITE_BUILD=$out PYTHONPATH=tests/pty python3 -m unittest -v $PTY ;;
    engine) for l in $LANES; do
        run "engine-${l/:/_}" env IDEIL_SUITE_BUILD=$out ENGINE_SUITE_BUILT=1 ENGINE_LANE="$l" bash tests/engine/run.sh; done ;;
    gui) while IFS=: read -r f file set; do
        run "gui-$f" env GUI_DRIVE_BIN="$PWD/$b/ideil-gui" GUI_DRIVE_GUARD_BIN="$PWD/.lake/build/bin/ideil-gui" \
          GUI_DRIVE_OUT="$PWD/$out/shots" GUI_DRIVE_TIMEOUT=240 GUI_DRIVE_ENV="$set" \
          bash scripts/gui-drive.sh "tests/gui/$f.txt" $([ "$f" = image_mouse ] && echo tests/fixtures/ok.lean) "tests/fixtures/$file"
      done <<<"$FLOWS" ;;
  esac
done
sums >"$logs/after"
cmp -s "$logs/before" "$logs/after" || { echo "native-check: the run changed the ordinary build:"; diff "$logs/before" "$logs/after"; bad=1; }
for p in ideil-product ideil-gui-product; do
  [ -f ".lake/build/bin/$p" ] && otool -L ".lake/build/bin/$p" | grep -q clang_rt && { echo "native-check: $p names the checkers' runtime"; bad=1; }
done
for f in $(reports_in); do echo "== $f"; grep -vE 'symbolizer|sandbox allow' "$f" | head -n 14; done
[ $bad = 0 ] && echo "native-check: PASS" || echo "native-check: FAIL"
exit $bad
