#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# Regenerate the manual's screenshots (manual/static/shots/) with the scripted GUI.
#
#   bash scripts/docs-shots.sh [name …]     all shots, or only the scripts tests/gui/docs_<name>.txt
#   bash scripts/docs-shots.sh --list        print the names a run without names takes, and stop
#
# Without names every tests/gui/docs_<name>.txt is taken except the mouse-only flows docs_*_mouse.txt,
# which are scripts/gui-smoke.sh's (docs_button_mouse: the activity bar's Documentation button on a
# stand-in site), not pictures of the manual.
# Each tests/gui/docs_<name>.txt runs twice through scripts/gui-drive.sh (the built
# .lake/build/bin/ideil-gui, never an installed app; the isolation environment of gui-drive.sh:
# no config, session, recent files, git or theme file of the user), once with the default dark
# theme (Dark 2026) and once in Light 2026 (View ▸ Light 2026 Theme first), on a fresh copy of
# tests/gui/docs_project/ named `odd-sums` (the folder is the workspace; the scripts open their
# files with Go to File; a folder tests/gui/docs_<name>/ gives the script files of its own beside them); IDEIL_GUI_SCALE=2 (gui-drive.sh's default) makes 2× pictures. Every
# `shot x.png` of the script becomes manual/static/shots/x-dark.png and x-light.png, scaled to at
# most 1600 pixels wide (`sips`), so the manual's `:::shot "x"` shows the one that matches the
# page's theme, and the shot's named targets (IdeilGui.Native.writeShotTargets) become
# x-dark.targets.txt and x-light.targets.txt beside them: the annotated figures of the manual
# (manual/Manual/Figures/Shots.lean) place their callouts from these.
#
# The workspace is /Volumes/Home/odd-sums: a small disk image the script makes under /tmp and attaches
# as the volume `Home` (never browsed or opened; detached and removed on every exit), so that a path
# in a picture (the trust prompt's file, the Library's folder) is the same on every machine and names
# no scratch folder. The script refuses to start when /Volumes/Home exists.
#
# A script may ask for more environment with header lines `# docs-env: K=V K=V` (values without
# spaces; every such line is taken, before the script's first step). Two names expand per run:
# `@EMPTY@` is an empty file made in the run's folder (IDEIL_TRUST=@EMPTY@ runs the folder
# untrusted: the trust prompt and restricted mode; without it the volume is trusted), `@RUN@` is the folder the workspace is in
# (IDEIL_LIBRARY=@RUN@/Library/Caches/ideil/library). The variables follow the common ones, so they
# win.
#
# docs_blueprint needs a project with a built Verso blueprint: DOCS_SHOTS_BLUEPRINT=<dir> (an APFS
# clone is made under /tmp and removed afterwards); without it that script is skipped.
# DOCS_SHOTS_TIMEOUT: seconds before one run of the app is killed (default 90).
#
# Opens app windows: run it holding the GUI lock:
#   until mkdir /tmp/ideil-gui.lock 2>/dev/null; do sleep 20; done; bash scripts/docs-shots.sh; rmdir /tmp/ideil-gui.lock
# The script refuses to run when the lock is not held.
# With the user's watch toggle on for docs-shots (scripts/watch.sh) and the watch slot free,
# every run is shown on the display (IDEIL_GUI_WATCH=1 through gui-drive.sh, a caption, paced), one after
# the other as always; the caller's lock covers them.
# Exit status: 0 on PASS or SKIP (not macOS), 1 when a script or shot failed, 2 when the lock is not
# held, /Volumes/Home exists or the image could not be attached.
# Shell, not Lean: it drives the built app from outside through gui-drive.sh, attaches the image with
# hdiutil and resizes the pictures with sips.
root="$(cd "$(dirname "$0")/.." && pwd)"
# the scripts a run takes (before the set-up below, so that --list changes nothing)
names=()
if [ $# -eq 0 ] || [ "$1" = --list ]; then
  for f in "$root"/tests/gui/docs_*.txt; do
    case "$f" in *_mouse.txt) continue ;; esac  # gui-smoke.sh's flows (see the header)
    n="${f##*/docs_}"; names+=("${n%.txt}")
  done
  [ "${1:-}" = --list ] && { printf '%s\n' "${names[@]}"; exit 0; }
else names=("$@"); fi
source "$(dirname "${BASH_SOURCE[0]}")/crashpad-off.sh"  # no crash-handler dumps from test children
source "$(dirname "${BASH_SOURCE[0]}")/home-isolate.sh"  # HOME is a scratch directory
set -u
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root" || exit 2
[ "$(uname -s)" = "Darwin" ] || { echo "docs-shots: SKIP (not macOS)"; exit 0; }
[ -d /tmp/ideil-gui.lock ] || { echo "docs-shots: hold the GUI lock first (mkdir /tmp/ideil-gui.lock)"; exit 2; }
dest=manual/static/shots
mkdir -p "$dest"
# one fixed work folder (the GUI lock admits one run at a time) for the logs, the pictures as taken
# and the image; the workspace is on the volume (see the header)
home=/Volumes/Home
[ -e "$home" ] && { echo "docs-shots: $home exists: detach or rename it first"; exit 2; }
rm -rf /tmp/ideil-docs-shots; mkdir -p /tmp/ideil-docs-shots; tmp="$(cd /tmp/ideil-docs-shots && pwd -P)"
hdiutil create -quiet -type SPARSE -fs HFS+ -volname Home -size 256m "$tmp/home" \
  && hdiutil attach -quiet -nobrowse -noautoopen "$tmp/home.sparseimage" && [ -d "$home" ] \
  || { echo "docs-shots: could not attach the image as $home"; rm -rf "$tmp"; exit 2; }
watched=0; total=$(( ${#names[@]} * 2 )); k=0  # the user's watch toggle
if [ -n "$(bash scripts/watch.sh want docs-shots)" ]; then
  if bash scripts/watch.sh claim docs-shots $$; then watched=1; echo "watch: watched docs-shots on this display ($(basename "$root"))"; fi
fi
trap 'hdiutil detach -quiet "$home" 2>/dev/null || hdiutil detach -quiet -force "$home"; rm -rf "$tmp"; [ "$watched" = 1 ] && bash scripts/watch.sh release $$; ideil_home_done' EXIT
fail=0; made=0
for n in "${names[@]}"; do
  script="tests/gui/docs_$n.txt"
  [ -f "$script" ] || { echo "docs-shots: no $script"; fail=1; continue; }
  for theme in dark light; do
    # the workspace (its name shows in the window) and gui-drive.sh's own work folder (its log)
    # the volume holds one run's files at a time
    find "$home" -mindepth 1 -maxdepth 1 ! -name '.*' -exec rm -rf {} +
    proj="$home/odd-sums"; work="$tmp/$n-$theme/drive"; out="$tmp/$n-$theme/out"
    mkdir -p "$work" "$out"
    # the status bar hidden, as the app starts (the suites' default shows it); the workspace on
    # the volume and the run's folder (the blueprint project's copy) trusted: the suites' trust
    # file names /tmp, the checkout and TMPDIR, not the volume, and without this every picture
    # would show restricted mode
    printf '%s\n' "$home" "$tmp" >"$tmp/trust-$n-$theme"
    envs="IDEIL_CHROME=on IDEIL_MATH_PREVIEW=on IDEIL_STATUS_BAR=off IDEIL_TRUST=$tmp/trust-$n-$theme"
    # light: VS Code's current light theme, Light 2026, chosen from the View menu as the first
    # step after the script's first line (its `resize`)
    run="$script"
    if [ "$theme" = light ]; then
      run="$tmp/$n-light/docs_$n.txt"; mkdir -p "$tmp/$n-light"
      { head -n "$(grep -n -m1 '^resize' "$script" | cut -d: -f1)" "$script"
        printf 'menu View Light 2026 Theme\nwait 500\n'
        tail -n +"$(( $(grep -n -m1 '^resize' "$script" | cut -d: -f1) + 1 ))" "$script"; } >"$run"
    fi
    # the script's own `# docs-env:` lines (see the header)
    mkdir -p "$tmp/$n-$theme"; : >"$tmp/$n-$theme/empty"
    extra="$(sed -n 's/^# docs-env: *//p' "$script" | tr '\n' ' ' \
      | sed -e "s|@EMPTY@|$tmp/$n-$theme/empty|g" -e "s|@RUN@|$home|g")"
    [ -n "$extra" ] && envs="$envs $extra"
    if [ "$n" = blueprint ]; then
      if [ -z "${DOCS_SHOTS_BLUEPRINT:-}" ]; then echo "docs-shots: docs_blueprint SKIP (DOCS_SHOTS_BLUEPRINT not set)"; continue 2; fi
      proj="$tmp/$n-$theme/$(basename "$DOCS_SHOTS_BLUEPRINT")"
      cp -c -R -p "$DOCS_SHOTS_BLUEPRINT" "$proj" || { echo "docs-shots: cannot clone $DOCS_SHOTS_BLUEPRINT"; fail=1; continue 2; }
      envs="$envs IDEIL_BLUEPRINT_CACHE=off"
    else
      mkdir -p "$proj"; cp -R tests/gui/docs_project/. "$proj/"
      [ ! -d "tests/gui/docs_$n" ] || cp -R "tests/gui/docs_$n/." "$proj/"
    fi
    k=$((k + 1))
    [ "$watched" = 1 ] && export IDEIL_GUI_WATCH=1 IDEIL_WATCH_PACEDIR="$tmp/pace" \
      IDEIL_WATCH_CAPTION="watch: docs-shots · $n ($theme) · $k/$total · $(basename "$root")"
    # the folder is the only argument: the scripts open their files with Go to File (Cmd-P)
    res="$(GUI_DRIVE_OUT="$out" GUI_DRIVE_WORK="$work" GUI_DRIVE_NOFILE=1 GUI_DRIVE_CWD="$proj" \
      GUI_DRIVE_TIMEOUT="${DOCS_SHOTS_TIMEOUT:-90}" GUI_DRIVE_ENV="$envs" \
      bash scripts/gui-drive.sh "$run" "$proj" 2>&1)"; code=$?
    if [ "$code" -ne 0 ] || echo "$res" | grep -q "^shot missing"; then
      echo "$res" | tail -5; echo "docs-shots: FAIL ($script, $theme, exit $code)"; fail=1; continue
    fi
    for png in "$out"/*.png; do
      [ -e "$png" ] || continue
      b="$(basename "$png" .png)"
      sips -Z 1600 "$png" --out "$dest/$b-$theme.png" >/dev/null 2>&1 || cp "$png" "$dest/$b-$theme.png"
      # the named targets of the shot's frame (points, `#window w h` first), for the annotated figures
      if [ -s "$out/$b.targets.txt" ]; then cp "$out/$b.targets.txt" "$dest/$b-$theme.targets.txt"
      else rm -f "$dest/$b-$theme.targets.txt"; fi
      made=$((made + 1))
    done
  done
done
echo "docs-shots: $made pictures in $dest"
[ "$watched" = 1 ] && bash scripts/watch.sh record docs-shots "$([ "$fail" = 0 ] && echo PASS || echo FAIL) ($k runs)" "$SECONDS"
[ "$fail" = 0 ] && echo "docs-shots: PASS" || { echo "docs-shots: FAIL"; exit 1; }
