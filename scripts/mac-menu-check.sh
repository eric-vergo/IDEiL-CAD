#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# Menu-bar check (built on mac-drive.sh): launch the test bundle on a copy of ok.lean, then
#   1. menus:   the menu bar (System Events) is exactly `Apple, <app>, File, Edit, View, Go, Lean, Git, Blueprint, Terminal, Window, Help`
#               (<app>: the application menu, which macOS titles with the bundle's name, IDEiL-CAD;
#               scripts/app_identity.py get name) and the app is the frontmost process;
#   2. sidebar: View > Toggle Sidebar clicked through the real menu bar changes the window
#               (before/after window shots, printed; read them to see the sidebar go);
#   3. save:    a typed character, then File > Save from the menu bar, reaches the file on disk;
#   4. quit:    <app> > Quit IDEiL (routed through Command.quit) ends the clean process.
# Prints PASS/FAIL per step and overall. Leaves every process it did not start alone.
# Usage: bash scripts/mac-menu-check.sh [--allow-installed] [path/to/IDEiL-CAD.app] [shot-dir]
#   default app: the tree's test bundle dist/test/IDEiL-CAD.app only (its timed close is a test hook, which
#   the product ignores; a test never launches the installed app; a
#   path under /Applications or ~/Applications is refused unless --allow-installed); shots:
#   /tmp/ideil-menu-shots
# Exit status: 0 when every step passed, 1 on a failed step or an app that does not start, 2 when
# the app is missing from this tree or is an installed app without --allow-installed.
# Shell, not Lean: it launches the bundled app with open and drives its real menu bar from outside
# (System Events through mac-drive.sh).
set -u
source "$(dirname "${BASH_SOURCE[0]}")/crashpad-off.sh"  # no crash dumps from test children
source "$(dirname "${BASH_SOURCE[0]}")/home-isolate.sh"  # HOME is a scratch directory
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/.." && pwd)"
allow=0
if [ "${1:-}" = --allow-installed ]; then allow=1; shift; fi
app="${1:-}"
# the app's name and its bundle's folder name (Ideil/Core/AppIdentity.lean)
appname="$(python3 -I "$here/app_identity.py" get name)" && bundle="$(python3 -I "$here/app_identity.py" get bundle)" \
  || { echo "mac-menu-check: FAIL (the app's identity cannot be read: scripts/app_identity.py)"; exit 2; }
if [ -z "$app" ]; then
  [ -d "$root/dist/test/$bundle" ] || { echo "mac-menu-check: FAIL (no dist/test/$bundle: run bash scripts/bundle-app.sh --flavour test)"; exit 2; }
  app="$root/dist/test/$bundle"
fi
shots="${2:-/tmp/ideil-menu-shots}"; mkdir -p "$shots"
[ -d "$app" ] || { echo "mac-menu-check: FAIL (no app at $app)"; exit 1; }
app="$(cd "$app" && pwd -P)"  # `open -a` needs an absolute path; symlinks resolved for the check below
case "$app" in
  /Applications/*|"$HOME"/Applications/*)
    if [ $allow = 0 ]; then echo "mac-menu-check: FAIL (refusing the installed app $app; pass --allow-installed)"; exit 2; fi ;;
  # anything else must be a build, the test bundle or a /tmp copy, never the user's dist/ product
  *) g="$(bash "$here/mac-drive.sh" buildpath "$app" 2>&1)" || { echo "mac-menu-check: FAIL ($g)"; exit 2; } ;;
esac
echo "mac-menu-check: launching $app"
work="$(mktemp -d /tmp/ideil-menu.XXXXXX)"
cp "$root/tests/fixtures/ok.lean" "$work/ok.lean"
# the pid of the app this check opened: a new process of $app's own executable (not "the newest
# ideil-gui": other worktrees' background test instances run at the same time and are newer)
# app_pids: the pids of the app processes LaunchServices started from this bundle's executable (parent
# launchd: the app may start further processes of the same executable), sorted.
app_pids() { ps -axo pid=,ppid=,command= | awk -v a="$app/Contents/MacOS/IDEiL" '$2 == 1 && index($0, " " a) { print $1 }' | sort; }
before="$(app_pids)"
open -n ${IDEIL_OPEN_ISOLATE[@]+"${IDEIL_OPEN_ISOLATE[@]}"} --env IDEIL_RECOVERY=off --env IDEIL_RECENT=off --env IDEIL_CONFIG=off --env IDEIL_SESSION=off --env IDEIL_GUI_QUIT_MS=40000 -a "$app" "$work/ok.lean"
pid=""; t=0
while [ -z "$pid" ] && [ $t -lt 40 ]; do sleep 0.25; t=$((t + 1)); pid="$(comm -13 <(echo "$before") <(app_pids) | tail -1)"; done
sleep 4
if [ -z "$pid" ]; then echo "mac-menu-check: FAIL (the app did not start)"; exit 1; fi
export IDEIL_PID="$pid"
# wait for the menu bar (up to 20 s more) instead of trusting the 4 s: the bar can take longer
# than that to appear after the app starts
t=0; while [ $t -lt 40 ] && [ -z "$(bash "$here/mac-drive.sh" menus 2>/dev/null)" ]; do sleep 0.5; t=$((t + 1)); done
echo "mac-menu-check: menu bar after $((4 + t / 2)).$(( (t % 2) * 5 )) s"
fail=0
# step <name> <PASS|FAIL> [detail]: print one result line and set `fail` to 1 unless it is PASS.
step() { echo "  $1: $2${3:+ ($3)}"; [ "$2" = PASS ] || fail=1; }

front="$(osascript -e 'tell application "System Events" to get unix id of first process whose frontmost is true')"
menus="$(bash "$here/mac-drive.sh" menus)"
echo "menu bar of pid $pid ($app):"
if [ -n "$menus" ]; then echo "$menus" | sed 's/^/  /'; else echo "  (none: the process has no menu bar)"; fi
got="$(echo "$menus" | paste -sd, - | sed 's/,/, /g')"
want="Apple, $appname, File, Edit, View, Go, Lean, Git, Blueprint, Terminal, Window, Help"  # the menu bar's titles in order
if [ "$got" = "$want" ]; then step menus PASS "$got"; else step menus FAIL "want: $want"; fi
if [ "$front" = "$pid" ]; then step frontmost PASS; else step frontmost FAIL "frontmost pid $front"; fi

bash "$here/mac-drive.sh" activate
# a missing or empty shot proves nothing (`cmp -s` of two missing files is non-zero, which
# would read as "changed"): stale shots are removed first and an absent / empty one is a SKIP that
# names the file (Screen Recording not granted), never a PASS. A failed menu click stays a FAIL.
rm -f "$shots/sidebar-before.png" "$shots/sidebar-after.png"
bash "$here/mac-drive.sh" shot "$shots/sidebar-before.png" >/dev/null 2>&1
if bash "$here/mac-drive.sh" menu View "Toggle Sidebar"; then
  sleep 0.8
  bash "$here/mac-drive.sh" shot "$shots/sidebar-after.png" >/dev/null 2>&1
  missing=""
  for f in "$shots/sidebar-before.png" "$shots/sidebar-after.png"; do
    [ -s "$f" ] || missing="${missing:+$missing, }$f"
  done
  if [ -n "$missing" ]; then
    echo "  sidebar: SKIP (menu click ok, but no window shot: $missing missing or empty; grant Screen Recording to prove the change)"
  elif cmp -s "$shots/sidebar-before.png" "$shots/sidebar-after.png"; then step sidebar FAIL "window unchanged"
  else step sidebar PASS "$shots/sidebar-before.png -> $shots/sidebar-after.png"; fi
else step sidebar FAIL "mac-drive.sh menu View \"Toggle Sidebar\" failed"; fi

# the keystroke needs IDEiL frontmost; a second try covers a focus change during the step
for try in 1 2; do
  bash "$here/mac-drive.sh" activate
  sleep 0.5
  bash "$here/mac-drive.sh" type Z
  sleep 0.5
  bash "$here/mac-drive.sh" menu File Save
  sleep 1
  head -c 1 "$work/ok.lean" | grep -q Z && break
done
if head -c 1 "$work/ok.lean" | grep -q Z; then step save PASS "File > Save wrote the typed Z (try $try)"
else step save FAIL "$(head -1 "$work/ok.lean")"; fi

bash "$here/mac-drive.sh" menu "$appname" "Quit IDEiL"
for _ in 1 2 3 4 5 6 7 8 9 10; do kill -0 "$pid" 2>/dev/null || break; sleep 0.5; done
if kill -0 "$pid" 2>/dev/null; then
  step quit FAIL "still running after $appname > Quit IDEiL"
  for _ in $(seq 1 40); do kill -0 "$pid" 2>/dev/null || break; sleep 1; done  # IDEIL_GUI_QUIT_MS
  kill "$pid" 2>/dev/null
else step quit PASS; fi
rm -rf "$work"
if [ $fail = 0 ]; then echo "mac-menu-check: PASS"; exit 0; fi
echo "mac-menu-check: FAIL"
exit 1
