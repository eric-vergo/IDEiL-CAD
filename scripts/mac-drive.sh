#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# Drive the real IDEiL app with real input (docs/QA-GUI.md). bash + osascript (AppleScript
# for System Events, JXA scripts/mac-drive.js for Quartz windows and mouse events); no C.
# Needs the terminal to have Accessibility (System Events, CGEventPost) and Screen Recording
# (screencapture of another app's window).
#
#   activate                  bring IDEiL to the front
#   window                    "id x y w h" of the IDEiL window (screen points, title bar included)
#   webwindow                 the same for the web window (titled Web View, Blueprint
#                             or Documentation; else the smallest other IDEiL window)
#   webshot <png>             screencapture of the web window only
#   cell <col> <row>          "x y": screen point of a cell centre (from the app's geometry file;
#                             through the tile showing that cell, from the targets file)
#   target <name>             "x y": screen point of a named chrome target's centre
#                             (Ideil/UI/PxTargets.lean: status:gotoLine, tab:ok.lean, ...)
#   clicktarget <name> [n]    click a named target (target + click)
#   targets                   the named targets of the current frame, one per line
#   click <x> <y> [n]         left click (n = 2/3: double/triple) at a screen point
#   tap <x> <y> [ms]          left press of `ms` milliseconds (default 8; 1 ms = a trackpad tap), no
#                             pointer motion before it
#   itap <target> <ms> [n] [right]
#                             n in-process taps of `ms` ms on a named target (the app started with
#                             IDEIL_GUI_INJECT=<file>; c/ideil_gui_inject.m): AppKit's own event path,
#                             nothing posted to the system
#   rightclick <x> <y>        right click
#   clickcell <col> <row> [n] click a cell centre (cell + click)
#   drag <x1> <y1> <x2> <y2>  left drag
#   move <x> <y>              pointer motion (hover)
#   wheel <x> <y> <n> [shift] n wheel notches at a screen point (positive: down)
#   key <key> [cmd] [shift] [alt] [ctrl]
#                             a named key (Enter Esc Tab Space BS Del Up Down Left Right Home End
#                             PgUp PgDn F1..F12 Grave) by key code, harness names with C-/S-/A-
#                             prefixes (C-s, S-F10, A-Grave), else a keystroke (text is typed)
#   type <text>               keystroke the text
#   menu <Menu> <Item>        click a menu-bar item of the IDEiL process
#   menus                     the IDEiL process's menu bar item names, one per line
#   axsize <w> <h>            set the IDEiL window's size (points) through Accessibility
#   axmove <x> <y>            set the IDEiL window's top-left corner (screen points) through Accessibility
#   edgedrag <zone> <profile> <dx> <dy> [<dx> <dy> ...]
#                             a real resize drag: a left press 2 points inside the window's zone
#                             (l r t b tl tr bl br: an edge or a corner, AppKit's resize margin),
#                             dragged through the waypoints (offsets from the press, points) at the
#                             profile's speed (N points a second, ramp/A/B, step/A/B, stopgo/V/MS,
#                             sine/M/A/HZ, human/SEED/M: scripts/mac-drive.js speedFn), one event
#                             every IDEIL_DRIVE_STEP_MS (default 8) ms (IDEIL_DRIVE_LOG=<file>: each
#                             event's time and commanded point written there), released at
#                             the last one; only under the GUI lock (scripts/gui-lock.sh run), after
#                             2 s without any mouse or keyboard use, only while the pinned pid is
#                             frontmost and its window is the topmost one at the press, at most 10 s,
#                             no key ever; the button is released on every exit path and the pointer
#                             put back. The one verb that posts through the HID event stream (it moves
#                             the real pointer): AppKit starts a resize only for a press that comes
#                             through the window server; it reads the window's frame afresh and stops
#                             (button released) when the displays' configuration changes mid-drag
#   shot <png>                screencapture of the IDEiL window only (-l <window id>)
#   fullshot <png>            screencapture of the whole screen
#   pid                       the IDEiL process id
#   display                   the displays now, one per line: "x y w h (points) scale hz"
#   screens                   each screen's frame, one "x y w h" line, in pointer coordinates (points,
#                             the origin at the main screen's top-left corner)
#   visible                   the main screen's frame without the menu bar and the Dock, likewise
#   buildpath <path>          the real path of an IDEiL binary or bundle a real-display check may run:
#                             a build output (.lake/build/bin) or the test bundle (dist/test/) of the
#                             checkout this script lies in, or a copy under /tmp that lies in no
#                             checkout; REFUSED for anything else (a product bundle in any checkout's
#                             dist/, anything of another checkout, /Applications, the home folder)
#   buildpath-selftest        the rule of `buildpath` on planted checkouts (a worktree, an exported
#                             tree, a checkout under /tmp); nothing is launched and nothing posted
#   selftest                  print the events the helpers would post (nothing posted) and check the refusals
# SAFETY (docs/QA-GUI.md "Safety"): every pointer and key
# event goes to the pinned pid only (CGEventPostToPid), only when it is frontmost, pointer events only inside
# its windows, key codes from an allow-list, no Ctrl+Option+Cmd chord, no Cmd-Q with another modifier, no
# System Events keystrokes; menus are IDEiL's own (never the Apple menu, never a power / session item).
# Environment: IDEIL_PID=<pid>, required by every verb that looks at or drives the app (there is no
# default), names the instance under test; refused when it is not a running process whose executable
# `buildpath` accepts;
# IDEIL_GUI_INJECT=<file> for itap.
# Exit status: 0 on success, 1 on an error (message on stderr), 2 without a verb (this usage is
# printed); a refused event exits 3 inside mac-drive.js and is reported as an error.
# Shell, not Lean: it orchestrates osascript, screencapture and ps to observe and drive the app from
# outside, and must work with any build of it, installed or not.
set -u
source "$(dirname "${BASH_SOURCE[0]}")/home-isolate.sh"  # HOME is a scratch directory
here="$(cd "$(dirname "$0")" && pwd)"

# die <message...>: print `mac-drive: <message>` on stderr and exit 1.
die() { echo "mac-drive: $*" >&2; exit 1; }
# jxa <verb> [args...]: run scripts/mac-drive.js under osascript (JXA) with no pinned pid, for the
# read-only queries (window, webwindow, frontpid); prints the helper's output.
jxa() { osascript -l JavaScript "$here/mac-drive.js" "$@"; }
# SAFETY: every event-posting helper is pinned to the IDEiL pid (docs/QA-GUI.md "Safety")
ev() { need_pid; IDEIL_DRIVE_PID="$pid" osascript -l JavaScript "$here/mac-drive.js" "$@"; }

# ideil_pid: print the pid to drive: $IDEIL_PID, which must be set, be a number, name a running
# process and that process's executable must be a build `build_path` accepts (a build output or the
# test bundle of this checkout, or a copy under /tmp in no checkout; a relative path is read against the
# process's own folder). There is no default: never "the
# newest IDEiL", which can be the user's own app. Dies with REFUSED otherwise.
ideil_pid() {
  [ -n "${IDEIL_PID:-}" ] || die "REFUSED: no IDEIL_PID (name the pid of the instance under test)"
  [[ "$IDEIL_PID" =~ ^[0-9]+$ ]] || die "REFUSED: IDEIL_PID '$IDEIL_PID' is not a pid"
  local exe; exe="$(ps -o comm= -p "$IDEIL_PID" 2>/dev/null)"
  [ -n "$exe" ] || die "REFUSED: no process $IDEIL_PID"
  case "$exe" in /*) ;; *)  # started by a relative path: it is relative to the process's own folder
    local cwd; cwd="$(lsof -a -p "$IDEIL_PID" -d cwd -Fn 2>/dev/null | sed -n 's/^n//p' | head -1)"
    [ -n "$cwd" ] || die "REFUSED: process $IDEIL_PID was started by a relative path ($exe) and its folder is not known"
    exe="$cwd/$exe" ;;
  esac
  build_path "$exe" >/dev/null
  echo "$IDEIL_PID"
}
# checkout_of <real path>: print the nearest folder above the path that is an IDEiL checkout (it holds
# `lean-toolchain` and `scripts/mac-drive.sh`: a clone, a worktree or an exported tree, wherever it
# lies and whatever it is called); nothing when the path lies in none.
checkout_of() {
  local d="$1"
  while [ -n "$d" ] && [ "$d" != / ] && [ "$d" != . ]; do
    d="$(dirname "$d")"
    if [ -f "$d/lean-toolchain" ] && [ -f "$d/scripts/mac-drive.sh" ]; then echo "$d"; return 0; fi
  done
  return 0
}
# path_rule <real path> <own checkout>: the rule of what a real-display check may run, decided from
# what the guard is for: a person's own IDEiL (an installed app, the product bundle a checkout built
# into its dist/) is never driven; only what was built to be tested is. Returns 0 for
#   - a build output (.lake/build/bin/) or the test bundle (dist/test/) of <own checkout>, the checkout
#     the running script lies in;
#   - a path under /tmp that lies in no checkout (a copy made for a test);
# and returns 1 with the reason on stdout for everything else: an installed app (any Applications
# folder), anything else of this checkout (its dist/ product, wherever the checkout lies and
# whatever its folder is called), anything of another checkout, anything outside /tmp. The rule reads
# no folder name of a checkout: a clone at any path, a worktree and an exported tree are judged alike.
path_rule() {
  local real="$1" repo="$2" co
  case "$real" in /Applications/*|*/Applications/*) echo "$real is an installed app"; return 1 ;; esac
  co="$(checkout_of "$real")"
  if [ -n "$co" ]; then
    if [ "$co" != "$repo" ]; then
      echo "$real belongs to another checkout ($co): its own tools drive its builds"; return 1
    fi
    case "$real" in "$repo"/.lake/build/bin/*|"$repo"/dist/test/*) return 0 ;; esac
    echo "$real is not a build output (.lake/build/bin) or the test bundle (dist/test) of its checkout (copy a product bundle to /tmp first)"
    return 1
  fi
  case "$real" in /tmp/*|/private/tmp/*) return 0 ;; esac
  echo "$real is not a build, the test bundle or a copy under /tmp (copy a product bundle to /tmp first)"
  return 1
}
# build_path: the real path of $1 when it is an IDEiL build a real-display check may run (`path_rule`
# for this script's checkout), printed; dies with REFUSED otherwise: never a product bundle in a
# checkout's dist/, an installed app, or anything else in the home folder.
build_path() {
  local p="$1" real repo why
  [ -n "$p" ] || die "REFUSED: no binary or bundle named (pass a build, a test bundle or a /tmp path)"
  [ -e "$p" ] || die "REFUSED: $p does not exist"
  # every link resolved, the last component's too: a link under /tmp to an installed app is judged
  # as the app it names
  real="$(python3 -I -c 'import os, sys; print(os.path.realpath(sys.argv[1]))' "$p" 2>/dev/null)"
  [ -n "$real" ] || die "REFUSED: $p cannot be resolved"
  repo="$(cd "$here/.." && pwd -P)"
  why="$(path_rule "$real" "$repo")" || die "REFUSED: $why"
  echo "$real"
}
# rule_selftest: `path_rule` on planted checkouts under a scratch folder in /tmp (so every planted path
# is under /tmp, as an exported tree or a clone there is): a worktree-named checkout, an exported tree
# inside another checkout's dist/, a loose copy, an installed app. Only the rule runs: nothing is
# launched, nothing posted. Prints one line per case and PASS or FAIL; returns the number of failures.
rule_selftest() {
  local t fails=0 own exp p
  t="$(cd "$(mktemp -d /tmp/ideil-drive-rule.XXXXXX)" && pwd -P)"
  own="$t/a/IDEIL-wt-x"; exp="$own/dist/published"
  for p in "$own" "$exp"; do
    mkdir -p "$p/scripts" "$p/.lake/build/bin" "$p/dist/test/IDEiL.app/Contents/MacOS" "$p/dist/IDEiL.app/Contents/MacOS"
    : >"$p/lean-toolchain"; : >"$p/scripts/mac-drive.sh"
  done
  # yes <path> <own>: the rule must accept; no <path> <own>: it must refuse
  yes() { if path_rule "$1" "$2" >/dev/null; then echo "  accepted as wanted: ${1#"$t"/}"; else echo "FAIL: ${1#"$t"/} refused (own checkout ${2#"$t"/})"; fails=$((fails+1)); fi; }
  no() { if path_rule "$1" "$2" >/dev/null; then echo "FAIL: ${1#"$t"/} accepted (own checkout ${2#"$t"/})"; fails=$((fails+1)); else echo "  refused as wanted: ${1#"$t"/}"; fi; }
  echo "== a checkout under /tmp whose folder has a worktree's name: its builds, never its dist/ product"
  yes "$own/.lake/build/bin/ideil-gui" "$own"; yes "$own/dist/test/IDEiL.app/Contents/MacOS/IDEiL" "$own"
  no "$own/dist/IDEiL.app/Contents/MacOS/IDEiL" "$own"; no "$own/dist/IDEiL.app" "$own"
  no "$own/dist/IDEiL.dmg" "$own"; no "$own/scripts/env.sh" "$own"
  echo "== an exported tree inside that checkout's dist/: a checkout of its own"
  yes "$exp/.lake/build/bin/ideil-gui" "$exp"; yes "$exp/dist/test/IDEiL.app/Contents/MacOS/IDEiL" "$exp"
  no "$exp/dist/IDEiL.app/Contents/MacOS/IDEiL" "$exp"
  echo "== another checkout's files, its builds included"
  no "$exp/.lake/build/bin/ideil-gui" "$own"; no "$exp/dist/test/IDEiL.app/Contents/MacOS/IDEiL" "$own"
  no "$own/.lake/build/bin/ideil-gui" "$exp"; no "$own/dist/IDEiL.app/Contents/MacOS/IDEiL" "$exp"
  echo "== outside every checkout: a copy under /tmp, never an installed app or another folder"
  yes "$t/copy/IDEiL.app/Contents/MacOS/IDEiL" "$own"
  no "$t/Applications/IDEiL.app/Contents/MacOS/IDEiL" "$own"
  no "/Applications/IDEiL.app/Contents/MacOS/IDEiL" "$own"
  no "/Applications/IDEiL-CAD.app/Contents/MacOS/IDEiL" "$own"
  no "/Volumes/elsewhere/IDEiL.app/Contents/MacOS/IDEiL" "$own"
  no "/Volumes/elsewhere/checkout/dist/IDEiL.app/Contents/MacOS/IDEiL" "$own"
  rm -rf "$t"
  [ $fails = 0 ] && echo "drive path rule selftest: PASS" || echo "drive path rule selftest: FAIL ($fails)"
  return $fails
}

# edge_target: edgedrag's target guard (it drags a real window edge): the pid every verb takes
# (`ideil_pid`: IDEIL_PID set, a running process whose executable `build_path` accepts).
edge_target() { ideil_pid >/dev/null; }
# need_pid: set the global `pid` from ideil_pid (which dies with REFUSED when IDEIL_PID is missing or
# names anything but a build under test). `$(...)` runs it in a subshell, so its exit is passed on.
need_pid() { pid="$(ideil_pid)" || exit 1; }

# window: print `id x y w h` of the pinned IDEiL window (window id, then screen points, title bar
# included) from mac-drive.js; dies when the process has no on-screen window.
window() {
  need_pid
  local w; w="$(jxa window "$pid")"
  [ "$w" != none ] && [ -n "$w" ] || die "no on-screen window for pid $pid"
  echo "$w"
}

# geometry_file: print the path of the app's geometry file ideil-gui-geometry-<pid>.txt, looked for
# in $TMPDIR, the per-user temp directory and /tmp; dies when it is missing. Needs `pid`.
geometry_file() {
  local d
  for d in "${TMPDIR:-}" "$(getconf DARWIN_USER_TEMP_DIR 2>/dev/null)" /tmp/; do
    [ -n "$d" ] || continue
    d="${d%/}"
    [ -f "$d/ideil-gui-geometry-$pid.txt" ] && { echo "$d/ideil-gui-geometry-$pid.txt"; return; }
  done
  die "no geometry file ideil-gui-geometry-$pid.txt (is the app new enough?)"
}

# The targets file (`name x y w h` in window points, `#tile col row cols rows x y`,
# `#cell cw ch cols rows` with the cell in hundredths of a point) next to the geometry file.
targets_file() {
  local g; g="$(geometry_file)"; local t="${g/ideil-gui-geometry-/ideil-gui-targets-}"
  [ -f "$t" ] || die "no targets file $(basename "$t") (pixel chrome off?)"
  echo "$t"
}
# the content's top-left on screen: window bounds + the render height (geometry fields 5, 7)
content_origin() {
  local w g; w="$(window)"; g="$(cat "$(geometry_file)")"
  awk -v w="$w" -v g="$g" 'BEGIN { split(w, W, " "); split(g, G, " "); k = G[5] / 100
    printf "%d %d\n", W[2], W[3] + W[5] - G[7] / k }'
}
# target <name>: print `x y`, the screen point (points) of the centre of the named chrome target:
# the content origin plus the target's rectangle from the targets file; dies when the name is
# unknown.
target() {
  need_pid
  local o t; o="$(content_origin)"; t="$(targets_file)"
  awk -v o="$o" -v n="$1" 'BEGIN { split(o, O, " ") } $1 == n { x = O[1] + $2 + $4 / 2; y = O[2] + $3 + $5 / 2; f = 1 }
    END { if (!f) exit 1; printf "%d %d\n", x, y }' "$t" || die "no target $1"
}
# cell centre through its tile (the last tile holding it), else the old uniform rule
cell_tiles() {
  local o t; o="$(content_origin)"; t="$(targets_file 2>/dev/null)" || return 1
  awk -v o="$o" -v c="$1" -v r="$2" 'BEGIN { split(o, O, " ") }
    $1 == "#cell" { cw = $2 / 100; ch = $3 / 100 }
    $1 == "#tile" && c >= $2 && c < $2 + $4 && r >= $3 && r < $3 + $5 { x = $6 + (c - $2 + 0.5) * cw; y = $7 + (r - $3 + 0.5) * ch; f = 1 }
    END { if (!f) exit 1; printf "%d %d\n", O[1] + x, O[2] + y }' "$t"
}

# cell centre: window bounds (points, title bar included) + geometry (pixels, dpi%); the content
# area is the bottom renderH/scale points of the window. Geometry field 8 is the pixel
# status band's height in points (0/absent: none); the last row (the status row) is its centre.
cell() {
  need_pid
  cell_tiles "$1" "$2" && return 0
  local w g; w="$(window)"; g="$(cat "$(geometry_file)")"
  awk -v w="$w" -v g="$g" -v c="$1" -v r="$2" 'BEGIN {
    split(w, W, " "); split(g, G, " "); k = G[5] / 100
    top = W[3] + W[5] - G[7] / k
    y = top + (r + 0.5) * G[2] / k
    if (G[8] > 0 && r + 1 >= G[4]) y = top + G[7] / k - G[8] / 2
    printf "%d %d\n", W[2] + (c + 0.5) * G[1] / k, y }'
}

# keycode <name>: print the US-layout virtual key code (decimal) of a named key (Enter, Tab, Esc,
# arrows, Home/End, PgUp/PgDn, F1..F12, ...), else of a one-character name through lettercode;
# returns 1 when there is none.
keycode() {
  case "$1" in
    Enter|Return|CR) echo 36 ;; Tab) echo 48 ;; Space) echo 49 ;; BS|Backspace) echo 51 ;;
    Esc|Escape) echo 53 ;; Del|Delete) echo 117 ;; Left) echo 123 ;; Right) echo 124 ;;
    Down) echo 125 ;; Up) echo 126 ;; Home) echo 115 ;; End) echo 119 ;; PgUp) echo 116 ;;
    PgDn) echo 121 ;; Grave) echo 50 ;; F1) echo 122 ;; F2) echo 120 ;; F3) echo 99 ;;
    F4) echo 118 ;; F5) echo 96 ;; F6) echo 97 ;; F7) echo 98 ;; F8) echo 100 ;; F9) echo 101 ;;
    F10) echo 109 ;; F11) echo 103 ;; F12) echo 111 ;; Slash) echo 44 ;; Minus) echo 27 ;;
    Equal|Plus) echo 24 ;; Backslash) echo 42 ;; *) lettercode "$1" ;;
  esac
}

# US-layout key code of one character (chords need a key code: see key())
lettercode() {
  [ ${#1} -eq 1 ] || return 1
  local c; c="$(printf '%s' "$1" | tr 'A-Z' 'a-z')"
  case "$c" in
    a) echo 0 ;; s) echo 1 ;; d) echo 2 ;; f) echo 3 ;; h) echo 4 ;; g) echo 5 ;; z) echo 6 ;;
    x) echo 7 ;; c) echo 8 ;; v) echo 9 ;; b) echo 11 ;; q) echo 12 ;; w) echo 13 ;; e) echo 14 ;;
    r) echo 15 ;; y) echo 16 ;; t) echo 17 ;; 1) echo 18 ;; 2) echo 19 ;; 3) echo 20 ;; 4) echo 21 ;;
    6) echo 22 ;; 5) echo 23 ;; =) echo 24 ;; 9) echo 25 ;; 7) echo 26 ;; -) echo 27 ;; 8) echo 28 ;;
    0) echo 29 ;; ']') echo 30 ;; o) echo 31 ;; u) echo 32 ;; '[') echo 33 ;; i) echo 34 ;;
    p) echo 35 ;; l) echo 37 ;; j) echo 38 ;; k) echo 40 ;; ';') echo 41 ;; ',') echo 43 ;;
    /) echo 44 ;; n) echo 45 ;; m) echo 46 ;; .) echo 47 ;; '`') echo 50 ;; ' ') echo 49 ;;
    '\') echo 42 ;; "'") echo 39 ;;  # TeX needs the backslash
    *) return 1 ;;
  esac
}
# The US-layout key under a shifted character (`$` is Shift-4), for `type`: the Unicode key
# events of `ev type` arrive in the native view as the key code 0 they carry (an `a`).
shiftcode() {
  [ ${#1} -eq 1 ] || return 1
  case "$1" in
    '!') echo 18 ;; '@') echo 19 ;; '#') echo 20 ;; '$') echo 21 ;; '%') echo 23 ;; '^') echo 22 ;;
    '&') echo 26 ;; '*') echo 28 ;; '(') echo 25 ;; ')') echo 29 ;; '_') echo 27 ;; '+') echo 24 ;;
    '{') echo 33 ;; '}') echo 30 ;; '|') echo 42 ;; ':') echo 41 ;; '"') echo 39 ;; '<') echo 43 ;;
    '>') echo 47 ;; '?') echo 44 ;; '~') echo 50 ;;
    *) return 1 ;;
  esac
}

# Named keys and chords go through Quartz (mac-drive.js key), which holds the modifiers for
# 60 ms around the key, so the key event carries them.
# Plain text goes through System Events keystroke.
key() {
  local k="${1#<}"; k="${k%>}"; shift
  local mods=()
  while [ ${#k} -gt 2 ] && [ "${k:1:1}" = - ]; do
    case "${k:0:1}" in
      C) mods+=(ctrl) ;; S) mods+=(shift) ;; A|M) mods+=(alt) ;; D) mods+=(cmd) ;; *) break ;;
    esac
    k="${k:2}"
  done
  for m in "$@"; do
    case "$m" in
      cmd) mods+=(cmd) ;; shift) mods+=(shift) ;; alt|option) mods+=(alt) ;;
      ctrl|control) mods+=(ctrl) ;; *) die "unknown modifier $m" ;;
    esac
  done
  local code
  if code="$(keycode "$k")" && { [ ${#mods[@]} -gt 0 ] || [ ${#k} -gt 1 ]; }; then
    ev key "$code" ${mods[@]+"${mods[@]}"}
  elif [ ${#mods[@]} -gt 0 ]; then
    die "no key code for '$k' with modifiers"
  else
    bash "$0" type "$k"  # key events to the pinned pid (no System Events keystroke)
  fi
}

# under_lock: succeed when this process runs inside `scripts/gui-lock.sh run` that holds the GUI lock
# now (the lock's owner file carries the token the run exported); IDEIL_GUI_LOCK_DIR as there.
under_lock() {
  local f="${IDEIL_GUI_LOCK_DIR:-/tmp/ideil-gui.lock}/owner"
  [ -n "${IDEIL_GUI_LOCK_TOKEN:-}" ] && [ -f "$f" ] && [ "$(sed -n 's/^token=//p' "$f" | head -1)" = "$IDEIL_GUI_LOCK_TOKEN" ]
}

# zone_point <zone> <x> <y> <w> <h>: print the screen point 2 points inside the frame (x y w h) in
# the zone (l r t b tl tr bl br: the middle of an edge, or a corner); returns 1 for another zone.
zone_point() {
  local z=$1 x=$(($2 + $4 / 2)) y=$(($3 + $5 / 2))
  case $z in l|r|t|b|tl|tr|bl|br) ;; *) return 1 ;; esac
  case $z in l|tl|bl) x=$(($2 + 2)) ;; r|tr|br) x=$(($2 + $4 - 2)) ;; esac
  case $z in t|tl|tr) y=$(($3 + 2)) ;; b|bl|br) y=$(($3 + $5 - 2)) ;; esac
  echo "$x $y"
}

# screens: each screen's frame as an `x y w h` line in pointer coordinates (mac-drive.js `screens`, a
# read-only query); $IDEIL_DRIVE_DRYSCREENS instead when it is set (frames separated by `;`: the
# selftest's made-up displays), and one 1920 x 1080 screen in a dry run on a machine without a display.
screens() {
  if [ -n "${IDEIL_DRIVE_DRYSCREENS:-}" ]; then printf '%s\n' "$IDEIL_DRIVE_DRYSCREENS" | tr ';' '\n'; return; fi
  local s; s="$(jxa screens 2>/dev/null)"
  if [ -z "$s" ] && [ "${IDEIL_DRIVE_DRYRUN:-}" = 1 ]; then s="0 0 1920 1080"; fi
  printf '%s\n' "$s"
}
# on_a_screen <x> <y>: succeed when the point lies on one of the `screens`. A press outside every
# screen cannot happen: the window server pins the pointer to a screen's edge, and the press lands
# somewhere else than the caller computed.
on_a_screen() {
  screens | awk -v x="$1" -v y="$2" 'NF >= 4 && x >= $1 && x < $1 + $3 && y >= $2 && y < $2 + $4 { f = 1 } END { exit !f }'
}

ED_RUNNING=0; ED_X=0; ED_Y=0; ED_OUT=""  # edgedrag's state for its EXIT trap
# edgedrag <zone> <speed> <dx> <dy> [...]: the verb (see the header). The JXA helper does the drag,
# its own refusals (before posting anything) and the release when the drag stops on the way; this side
# checks the lock, computes the press and the waypoints, bounds the helper's run (it is killed after
# 15 s) and posts the release at the press when the helper was killed or this shell interrupted while
# it ran (ED_RUNNING; globals, since the EXIT trap runs after the function returned).
edgedrag() {
  [ $# -ge 4 ] && [ $(( ($# - 2) % 2 )) -eq 0 ] || die "usage: edgedrag <zone> <profile> <dx> <dy> [<dx> <dy> ...]"
  under_lock || die "REFUSED: edgedrag runs only under the GUI lock (bash scripts/gui-lock.sh run ...)"
  edge_target
  local z=$1 speed=$2; shift 2
  need_pid
  local id fx fy fw fh px py
  if [ "${IDEIL_DRIVE_DRYRUN:-}" = 1 ] && [ "${IDEIL_DRIVE_DRYFRAME:-}" != window ]; then
    read -r fx fy fw fh <<<"${IDEIL_DRIVE_DRYFRAME:-100 100 800 600}"
  else  # no on-screen window (minimised, hidden): refused before any arithmetic on its frame
    # (IDEIL_DRIVE_DRYFRAME=window: a dry run that looks the real window up, a read-only query)
    local wl; wl="$(window 2>/dev/null)" || die "REFUSED: no on-screen window for pid $pid"
    read -r id fx fy fw fh <<<"$wl"; fi
  read -r px py < <(zone_point "$z" "${fx%.*}" "${fy%.*}" "${fw%.*}" "${fh%.*}") || die "REFUSED: zone '$z' (l r t b tl tr bl br)"
  on_a_screen "$px" "$py" || die "REFUSED: the press at $px $py is on no screen (the window's $z zone is off the display: move or shrink the window)"
  [[ "$speed" =~ ^[a-z]*(/?[0-9]+)+$ ]] || die "REFUSED: speed profile '$speed' (N, ramp/A/B, step/A/B, stopgo/V/MS, sine/M/A/HZ, human/SEED/M)"
  local pts=()
  while [ $# -ge 2 ]; do
    [[ "$1" =~ ^-?[0-9]+$ && "$2" =~ ^-?[0-9]+$ ]] || die "REFUSED: waypoint '$1 $2' is not whole points"
    pts+=($((px + $1)) $((py + $2))); shift 2
  done
  # the pointer is the user's too: refuse while someone used the mouse or keyboard in the last 2 s
  local idle
  if [ "${IDEIL_DRIVE_DRYRUN:-}" != 1 ]; then
    idle="$(ioreg -c IOHIDSystem -d 4 | awk '/HIDIdleTime/ { print int($NF / 1000000); exit }')"
    [ "${idle:-0}" -ge 2000 ] || die "REFUSED: the mouse or keyboard was used ${idle:-?} ms ago (wait for 2 s of rest)"
  fi
  local step="${IDEIL_DRIVE_STEP_MS:-8}" out rc jpid
  out="$(mktemp /tmp/ideil-edgedrag.XXXXXX)"
  ED_X=$px; ED_Y=$py; ED_OUT=$out
  trap '[ "$ED_RUNNING" = 1 ] && ev release "$ED_X" "$ED_Y" >&2; rm -f "$ED_OUT"; ideil_home_done' EXIT
  trap 'exit 130' INT; trap 'exit 143' TERM
  ED_RUNNING=1
  ev edgedrag "$px" "$py" "$speed" "$step" "${pts[@]}" >"$out" 2>&1 &
  jpid=$!
  for _ in $(seq 1 300); do kill -0 "$jpid" 2>/dev/null || break; sleep 0.05; done
  if kill -0 "$jpid" 2>/dev/null; then
    kill "$jpid" 2>/dev/null; wait "$jpid" 2>/dev/null; cat "$out" >&2
    die "edgedrag: the helper ran past 15 s and was stopped"
  fi
  wait "$jpid"; rc=$?; ED_RUNNING=0
  cat "$out"
  [ "$rc" = 0 ] || exit "$rc"
}

cmd="${1:-}"; [ -n "$cmd" ] || { sed -n '4,64p' "$0"; exit 2; }
shift
case "$cmd" in
  pid) need_pid; echo "$pid" ;;
  display) jxa display ;;
  screens) screens ;;
  visible) jxa visible ;;
  buildpath) [ $# -eq 1 ] || die "usage: buildpath <path>"; build_path "$1" ;;
  buildpath-selftest) rule_selftest; exit $? ;;
  activate)
    # by pid only (another copy of the same bundle, or another build of the app, can run beside it)
    need_pid
    if [ "$(jxa frontpid)" != "$pid" ]; then
      osascript -e "tell application \"System Events\" to set frontmost of (first process whose unix id is $pid) to true" \
        >/dev/null || die "cannot activate pid $pid"
    fi
    sleep 0.3 ;;
  window) window ;;
  webwindow)
    need_pid; w="$(jxa webwindow "$pid")"
    [ "$w" != none ] && [ -n "$w" ] || die "no web window for pid $pid"; echo "$w" ;;
  webshot)
    [ $# -eq 1 ] || die "usage: webshot <png>"; need_pid
    read -r id _ < <(jxa webwindow "$pid"); [ "$id" != none ] || die "no web window for pid $pid"
    screencapture -x -o -l "$id" "$1" || die "screencapture failed"; echo "$1" ;;
  cell) [ $# -eq 2 ] || die "usage: cell <col> <row>"; cell "$1" "$2" ;;
  target) [ $# -eq 1 ] || die "usage: target <name>"; target "$1" ;;
  clicktarget)
    [ $# -ge 1 ] || die "usage: clicktarget <name> [n]"
    read -r x y < <(target "$1"); ev click "$x" "$y" left "${2:-1}" >/dev/null; echo "$x $y" ;;
  targets) need_pid; grep -v '^#' "$(targets_file)" ;;
  click) [ $# -ge 2 ] || die "usage: click <x> <y> [n]"; ev click "$1" "$2" left "${3:-1}" >/dev/null ;;
  tap) [ $# -ge 2 ] || die "usage: tap <x> <y> [ms]"; ev tap "$1" "$2" "${3:-8}" >/dev/null ;;
  itap)  # in-process taps (c/ideil_gui_inject.m): the instance was started with IDEIL_GUI_INJECT=<file>
    [ $# -ge 2 ] || die "usage: itap <target> <ms> [n] [right]"; need_pid; [ -n "${IDEIL_GUI_INJECT:-}" ] || die "itap: set IDEIL_GUI_INJECT"
    xy="$(awk -v n="$1" '$1 == n { printf "%d %d\n", $2 + $4 / 2, $3 + $5 / 2; f = 1 } END { if (!f) exit 1 }' "$(targets_file)")" || die "no target $1"
    echo "tap $xy $2 ${3:-1} ${4:-}" >>"$IDEIL_GUI_INJECT" ;;
  rightclick) [ $# -eq 2 ] || die "usage: rightclick <x> <y>"; ev click "$1" "$2" right 1 >/dev/null ;;
  clickcell)
    [ $# -ge 2 ] || die "usage: clickcell <col> <row> [n]"
    read -r x y < <(cell "$1" "$2"); ev click "$x" "$y" left "${3:-1}" >/dev/null; echo "$x $y" ;;
  drag) [ $# -eq 4 ] || die "usage: drag <x1> <y1> <x2> <y2>"; ev drag "$@" >/dev/null ;;
  move) [ $# -eq 2 ] || die "usage: move <x> <y>"; ev move "$1" "$2" >/dev/null ;;
  wheel) [ $# -ge 3 ] || die "usage: wheel <x> <y> <notches> [shift]"; ev wheel "$@" >/dev/null ;;
  key) [ $# -ge 1 ] || die "usage: key <key> [cmd] [shift] [alt] [ctrl]"; key "$@" >/dev/null ;;
  type)  # key events to the pinned pid: US-layout key codes where there is one, else Unicode
    t="$*"
    for ((i = 0; i < ${#t}; i++)); do
      ch="${t:i:1}"
      if code="$(lettercode "$ch")"; then
        if [[ "$ch" =~ [A-Z] ]]; then ev key "$code" shift >/dev/null; else ev key "$code" >/dev/null; fi
      elif code="$(shiftcode "$ch")"; then ev key "$code" shift >/dev/null
      else ev type "$ch" >/dev/null; fi
    done ;;
  menu)
    [ $# -eq 2 ] || die "usage: menu <Menu> <Item>"; need_pid
    # SAFETY: IDEiL's own named menus only, never the Apple menu or a power / session item
    case "$1" in Apple|""|*$'\xef\xa3\xbf'*) die "REFUSED: menu '$1' is not one of IDEiL's" ;; esac
    if printf '%s' "$2" | grep -qiE 'shut ?down|restart|log ?out|sleep|lock screen|force quit'; then die "REFUSED: menu item '$2'"; fi
    osascript -e "tell application \"System Events\" to tell (first process whose unix id is $pid) to click menu item \"$2\" of menu \"$1\" of menu bar item \"$1\" of menu bar 1" >/dev/null ;;
  axsize)  # the main window's size by AX (pinned pid; no event is posted)
    [ $# -eq 2 ] && [ "$1" -ge 640 ] && [ "$2" -ge 420 ] && [ "$1" -le 6000 ] && [ "$2" -le 4000 ] || die "usage: axsize <w> <h> (points, 640x420 .. 6000x4000)"
    need_pid
    osascript -e "tell application \"System Events\" to tell (first process whose unix id is $pid) to set size of window 1 to {$1, $2}" >/dev/null ;;
  edgedrag) edgedrag "$@" ;;
  axmove)  # the main window's place by AX (pinned pid; no event is posted), on a screen
    [ $# -eq 2 ] && [[ "$1" =~ ^[0-9]+$ && "$2" =~ ^[0-9]+$ ]] && [ "$1" -le 6000 ] && [ "$2" -le 4000 ] || die "usage: axmove <x> <y> (points, 0..6000 x 0..4000)"
    need_pid
    osascript -e "tell application \"System Events\" to tell (first process whose unix id is $pid) to set position of window 1 to {$1, $2}" >/dev/null ;;
  menus)
    need_pid
    # the bundled app (launcher exec'ing ideil-gui) must have a menu bar
    nbars="$(osascript -e "tell application \"System Events\" to get count of menu bars of (first process whose unix id is $pid)")"
    if [ "${nbars:-0}" = 0 ]; then echo "mac-drive: pid $pid has no menu bar" >&2; exit 0; fi
    osascript -e "tell application \"System Events\" to get name of every menu bar item of menu bar 1 of (first process whose unix id is $pid)" \
      | tr ',' '\n' | sed 's/^ *//' ;;
  shot)
    [ $# -eq 1 ] || die "usage: shot <png>"
    read -r id _ < <(window)
    screencapture -x -o -l "$id" "$1" || die "screencapture failed (Screen Recording permission?)"
    [ -s "$1" ] || die "no PNG written (Screen Recording permission?)"
    echo "$1" ;;
  fullshot)
    [ $# -eq 1 ] || die "usage: fullshot <png>"
    screencapture -x "$1" || die "screencapture failed"; echo "$1" ;;
  selftest)  # SAFETY: the events the helpers WOULD post (nothing is posted), and the refusals
    export IDEIL_DRIVE_DRYRUN=1 IDEIL_DRIVE_DRYFRAME="100 100 800 600"
    fails=0
    # want_ok <cmd...>: selftest check that the command is allowed (it succeeds in the dry run):
    # prints its output indented, else `FAIL (refused)` and counts a failure in `fails`.
    want_ok() { local o; if o="$("$@" 2>&1)"; then printf '%s\n' "$o" | sed 's/^/  /'; else echo "FAIL (refused): $*: $o"; fails=$((fails+1)); fi; }
    # want_no <cmd...>: selftest check that the command is refused: it must fail with REFUSED /
    # refused in its message; anything else prints FAIL and counts a failure in `fails`.
    want_no() { local o; if o="$("$@" 2>&1)"; then echo "FAIL (posted): $*"; fails=$((fails+1))
      elif printf '%s' "$o" | grep -q 'REFUSED\|refused'; then echo "  refused as wanted: $* -> ${o##*: }"
      else echo "FAIL (error, not a refusal): $*: $o"; fails=$((fails+1)); fi; }
    # the target: an explicit pid whose executable is a build under /tmp (a copy of a system program
    # is killed by the system, so a two-line idle program is compiled there)
    lk="$(mktemp -d /tmp/ideil-drive-lock.XXXXXX)"
    printf '#include <unistd.h>\nint main(void) { sleep(60); return 0; }\n' >"$lk/idle.c"
    cc -o "$lk/idle" "$lk/idle.c" || die "selftest: cc failed"
    "$lk/idle" & tpid=$!
    export IDEIL_PID=$tpid
    echo "== no pid, or a pid that is not a build under test: every verb refused"
    (unset IDEIL_PID; want_no ev tap 400 300 8; want_no bash "$0" type ab; want_no bash "$0" pid)
    IDEIL_PID=x12 want_no ev tap 400 300 8
    IDEIL_PID=999999 want_no ev click 400 300 left 1
    IDEIL_PID=$$ want_no ev key 12 cmd
    IDEIL_PID=1 want_no bash "$0" menu IDEiL "About IDEiL"
    echo "== allowed (dry run)"
    want_ok ev tap 400 300 8; want_ok ev click 400 300 left 1; want_ok ev key 12 cmd; want_ok ev key 1 ctrl
    want_ok ev wheel 400 300 2; want_ok ev type "ab"
    echo "== refused"
    want_no ev tap 50 50 8; want_no ev click 400 5 left 1; want_no ev key 12 cmd shift; want_no ev key 12 cmd ctrl
    want_no ev key 12 cmd alt; want_no ev key 1 ctrl alt cmd; want_no ev key 53 cmd alt; want_no ev key 48 cmd
    want_no ev key 49 cmd; want_no ev key 126 ctrl; want_no ev key 63; want_no ev key 57; want_no ev key 145
    want_no bash "$0" menu Apple "About This Mac"; want_no bash "$0" menu IDEiL "Shut Down…"
    echo "== edgedrag (dry run, under a private lock)"
    mkdir "$lk/lock"; printf 'token=selftest\n' >"$lk/lock/owner"
    export IDEIL_GUI_LOCK_DIR="$lk/lock"
    IDEIL_GUI_LOCK_TOKEN=other want_no bash "$0" edgedrag br 400 -100 -50
    export IDEIL_GUI_LOCK_TOKEN=selftest
    echo "== edgedrag: a press off every screen is refused, the same window on a taller screen accepted"
    IDEIL_DRIVE_DRYFRAME="600 400 1100 750" IDEIL_DRIVE_DRYSCREENS="0 0 1920 1080" \
      want_no bash "$0" edgedrag bl 1500 -400 250 0 0
    IDEIL_DRIVE_DRYFRAME="600 400 1100 750" IDEIL_DRIVE_DRYSCREENS="0 0 2560 1440" \
      want_ok bash "$0" edgedrag bl 1500 -400 250 0 0
    IDEIL_DRIVE_DRYFRAME="2000 100 800 600" IDEIL_DRIVE_DRYSCREENS="0 0 1920 1080;1920 0 1920 1080" \
      want_ok bash "$0" edgedrag l 300 -100 0 0 0
    echo "== edgedrag's target guard"
    (unset IDEIL_PID; want_no bash "$0" edgedrag br 400 -100 -50)
    IDEIL_PID=x12 want_no bash "$0" edgedrag br 400 -100 -50
    IDEIL_PID=999999 want_no bash "$0" edgedrag br 400 -100 -50
    IDEIL_PID=$$ want_no bash "$0" edgedrag br 400 -100 -50
    mkdir -p "$lk/Applications"; cp "$lk/idle" "$lk/Applications/idle"; "$lk/Applications/idle" & apid=$!
    IDEIL_PID=$apid want_no bash "$0" edgedrag br 400 -100 -50
    kill "$apid" 2>/dev/null
    export IDEIL_PID=$tpid
    o="$(bash "$0" edgedrag br 2000 -100 -50 0 0 2>&1)" || { echo "FAIL (refused): edgedrag br: $o"; fails=$((fails+1)); }
    # the press 2 points inside the corner, only mouse events, the release last
    printf '%s\n' "$o" | sed -n '1p;2,3p;$p' | sed 's/^/  /'
    printf '%s\n' "$o" | grep -q 'type=1 x=898 y=698' || { echo "FAIL: edgedrag br pressed elsewhere"; fails=$((fails+1)); }
    printf '%s\n' "$o" | grep -qi 'key\|scroll\|type ' && { echo "FAIL: edgedrag sent a key or a scroll"; fails=$((fails+1)); }
    [ "$(printf '%s\n' "$o" | tail -1 | cut -d' ' -f2)" = type=2 ] || { echo "FAIL: edgedrag did not end with the release"; fails=$((fails+1)); }
    o="$(IDEIL_DRIVE_DRYSTOP=3 bash "$0" edgedrag r 400 200 0 2>&1)"
    printf '%s\n' "$o" | grep -A9 'type=6' | grep -q 'type=2' && echo "  stopped after 3 drags: released" \
      || { echo "FAIL: an interrupted edgedrag was not released: $o"; fails=$((fails+1)); }
    # a process with no on-screen window (a minimised window): refused before anything is computed
    # (still a dry run: the window is looked up for real, nothing could be posted)
    o="$(IDEIL_DRIVE_DRYFRAME=window IDEIL_PID=$tpid bash "$0" edgedrag r 400 100 0 2>&1)"
    if printf '%s' "$o" | grep -q 'REFUSED: no on-screen window' && ! printf '%s' "$o" | grep -q 'syntax error'; then
      echo "  refused as wanted: edgedrag without an on-screen window"
    else echo "FAIL: edgedrag without an on-screen window: $o"; fails=$((fails+1)); fi
    want_no bash "$0" edgedrag xx 400 10 10; want_no bash "$0" edgedrag br 400 2000 0
    want_no bash "$0" edgedrag br 10 -300 0; want_no bash "$0" edgedrag br 0 -30 0
    want_no bash "$0" edgedrag br 400 1.5x 0; want_no bash "$0" edgedrag br warp/9 100 0
    for prof in ramp/100/1500 step/300/1500 stopgo/600/100 sine/800/600/2 human/7/800; do
      want_ok bash -c "bash '$0' edgedrag br $prof 300 200 0 0 | tail -1"
    done
    a="$(bash "$0" edgedrag br human/7/800 300 0 2>&1 | md5)"; b="$(bash "$0" edgedrag br human/7/800 300 0 2>&1 | md5)"
    [ "$a" = "$b" ] && echo "  human/7/800 is the same path twice" || { echo "FAIL: a seeded profile differs between runs"; fails=$((fails+1)); }
    kill "$tpid" 2>/dev/null; rm -rf "$lk"; unset IDEIL_GUI_LOCK_DIR IDEIL_GUI_LOCK_TOKEN
    [ $fails -eq 0 ] && echo "selftest: PASS" || { echo "selftest: FAIL ($fails)"; exit 1; } ;;
  *) die "unknown command $cmd (run without arguments for help)" ;;
esac
