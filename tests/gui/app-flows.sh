#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# Scripted GUI flows. A failed `expect` exits 3 with the step and the value seen.
# The runner also checks screenshots, including the changed drawing in both CAD renderers.
# No GUI lock (background instances).
# Usage: bash tests/gui/app-flows.sh [out-dir [flow…]]   flows: web lean gesture gate menupick policy staticmath ownsrc noper nodeview figures stats sitemarks replay fresh
#        mailto infoview chrome image-reopen cad-view cad-gpu cad-pick cad-pick-cpu cad-preview cad-ring cad-bodies cad-progress cad-framing cad-before cad-print cad-controller cad-sketch cad-sketch-cube cad-centre cad-sketched cad-loft cad-layout cad-own cad-tree cad-clicks cad-kept cad-mishaps cad-suppress cad-cube cad-six cad-overlap cad-bracket cad-dressed cad-hollow cad-order cad-rims cad-halves cad-tip cad-early cad-setback cad-torus cad-copies cad-repeat cad-gear cad-loft-form cad-bolt cad-reorder cad-beside search outline pixel-targets interrupt badtc guard termkeys tmpfiles holes recover trust hostile recover-off
#        recover-nohome saveconflict close-asks code-rows saveappears lineendings lonecr hotexit hotexit-quit hotexit-newline
#        saved-verdict system-quit bidi books library launch-elan scaffold (default: all); docs (not in the default:
#        the built manual and books, APP_FLOWS_DOCS and APP_FLOWS_BOOKS); trust-fsmonitor (not in the default: its
#        row in scripts/accept.sh); codesite (not in the default: it clones real built projects; its row in
#        scripts/accept.sh); bundle-books (not in the default: it runs a built bundle, IDEIL_BUNDLE_APP, default
#        dist/test/IDEiL-CAD.app, the app's bundle name; scripts/bundle-app.sh --test runs it); bundle-proved (likewise, Help ▸ Proved
#        Properties in the bundle's own app); policy and launch-elan run a built bundle's app
#        instead of the test build when IDEIL_BUNDLE_APP is set; bundle-codesite (likewise: the generated
#        blueprint site from the bundle's own generator, which calls no `dot` on the PATH)
# Environment: GUI_SMOKE_TIMEOUT (seconds per run, default 150).
# The output folder is a path with a slash; a flow's name in its place is refused (exit 2).
# Exit status: 0 when every flow passed or was skipped, 1 on a failed flow, 2 on a usage error.
# Shell, not Lean: it is the suite runner that prepares fixture projects and runs the built app
# from outside through gui-drive.sh.
set -u
source "$(dirname "${BASH_SOURCE[0]}")/../../scripts/home-isolate.sh"  # HOME is a scratch directory
root="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$root" || exit 2
[ "$(uname -s)" = "Darwin" ] || { echo "app-flows: SKIP (not macOS)"; exit 0; }
out="${1:-/tmp/ideil-app-flows}"; shift 2>/dev/null
# The first argument is the output folder. A flow's name there would leave that flow unrun, so it is
# refused (a folder is given as a path, with a slash). Every arm of the `case` below is a flow's name.
known_flow() { grep -Eq "^    ([a-z0-9-]+\|)*$1(\|[a-z0-9-]+)*\)" "$root/tests/gui/app-flows.sh"; }
case "$out" in
  */*) ;;
  *) if known_flow "$out"; then
       echo "app-flows: '$out' is a flow's name where the output folder belongs: bash tests/gui/app-flows.sh <out-dir> $out $*" >&2; exit 2
     else echo "app-flows: the output folder '$out' must be a path (with a slash): bash tests/gui/app-flows.sh <out-dir> [flow…]" >&2; exit 2; fi ;;
esac
flows="${*:-$(echo $(grep -v '^#' tests/gui/app-flows.list))}"
fail=0; summary=""
# fig_tmp: the folder of the figures flow that runs (a clone of the PILean fixture and its built site); a run
# stopped by a signal removes it
fig_tmp=""
trap '[ -n "$fig_tmp" ] && rm -rf "$fig_tmp"; exit 130' INT TERM HUP
# The fitted plate gets thinner when its length doubles. Compare only the drawing,
# excluding text, the canvas background, and lines on top of faces. The last
# image must show a thin edge, empty space and a separate block.
cad_drawing_changed() {
  python3 -I - "$@" <<'PY'
import runpy, sys
read_png = runpy.run_path("tests/gui/png_probe.py")["read_png"]
color = bytes(map(int, sys.argv[3:6]))
def area(path):
    """Count a regular sample of face-color pixels inside the fitted drawing."""
    width, height, stride, rows = read_png(path)
    if (width, height) != (2600, 1600):
        sys.exit(f"cad: FAIL ({path} is {width} by {height})")
    return sum(rows[y][x*stride:x*stride+3] == color
               for y in range(315, 1215, 4) for x in range(1640, 2550, 4))
before, after = map(area, sys.argv[1:3])
if not (before > 4000 and before / 3 < after < 0.8 * before):
    sys.exit(f"cad: FAIL (sampled plate area before and after doubling length: {before}, {after})")
width, height, stride, rows = read_png(sys.argv[6])
if (width, height) != (1800, 1600):
    sys.exit(f"cad: FAIL (slice is {width} by {height})")
# The fitted front projects the cut to x = 1243 and the block to x = 1643..1776.
# A false complete sweep either shades or outlines the wall in between.
def foreground(left, right):
    """Count non-background pixels in the indicated strip of the drawing."""
    return sum(max(row[x*stride:x*stride+3]) > 40
               for row in rows[660:880] for x in range(left, right))
edge, gap, block = foreground(1236, 1250), foreground(1250, 1625), foreground(1660, 1750)
if edge < 100 or gap != 0 or block < 9000:
    sys.exit(f"cad: FAIL (slice, gap, block foreground: {edge}, {gap}, {block})")
if len(sys.argv) > 7:
    # At x=1802 the plate's visible front edges cross y=723 and 811.
    # The rear bottom edge projects to y=637, behind the top face.
    iso = []
    for path in sys.argv[7:9]:
        _, _, stride, rows = read_png(path)
        lines = [y for y in range(520, 860) if min(rows[y][1802*stride:1802*stride+3]) > 148]
        if any(625 < y < 649 for y in lines) or not all(
                any(abs(y - y0) <= 3 for y in lines) for y0 in (549, 723, 811)):
            sys.exit(f"cad: FAIL (edge visibility in {path}: {lines})")
        iso.append(rows[600:700])
    if all(a[1880*stride:2020*stride] == b[1880*stride:2020*stride]
           for a, b in zip(*iso)):
        sys.exit("cad: FAIL (preview and full picture have identical hole pixels)")
    # Top shows a hole through the plate and the two sides of its rim.
    _, _, stride, rows = read_png(sys.argv[9])
    rim = [y for y in range(690, 840) if min(rows[y][1860*stride:1860*stride+3]) > 148]
    if max(rows[768][1860*stride:1860*stride+3]) > 40 or not all(
            any(abs(y - y0) <= 3 for y in rim) for y0 in (712, 821)):
        sys.exit(f"cad: FAIL (hole and rim in Top: {rim})")
PY
}
# run <name> <work dir> <env> <args…>: tests/gui/<name>.txt in gui-drive; PASS = exit 0, which gui-drive gives
# only when every expect of the script ran (exit 4 and the expects not run when the app exited 0 before them)
run() {
  local name="$1" work="$2" env="$3"; shift 3
  local t0 r code n script="tests/gui/$name.txt"; t0=$(date +%s)
  # a script the flow generated: beside the work folder (`<work>.run`, never in the app's workspace), or in a work
  # folder the app does not open (nodeview, the replay flows)
  if [ -f "$work.run/$name.txt" ]; then script="$work.run/$name.txt"; elif [ -f "$work/$name.txt" ]; then script="$work/$name.txt"; fi
  r="$(GUI_DRIVE_OUT="$out" GUI_DRIVE_WORK="$work" GUI_DRIVE_TIMEOUT="${GUI_SMOKE_TIMEOUT:-150}" GUI_DRIVE_ENV="IDEIL_CHROME=on IDEIL_WEB_TRACE=1 $env" bash scripts/gui-drive.sh "$script" "$@")"; code=$?
  n="$(grep -c '^expect ok' "$work.run/gui.log" 2>/dev/null)"
  if [ "$code" -ne 0 ]; then
    echo "$r" | grep -v evalr | tail -12; grep -E 'expect failed|^uncaught' "$work.run/gui.log" | tail -3
    [ "$code" -eq 4 ] && echo "$r" | grep -E '^gui-drive: FAIL \(the app exited 0|^  not run: '
    echo "app-flows: FAIL ($name: exit $code after $n expects; log $work.run/gui.log)"; fail=1; return 1
  fi
  summary="$summary $name:$n/$(( $(date +%s) - t0 ))s"; return 0
}
# rcopies <recovery folder>: the copies in it and in its instance folders (`inst-…`, one per running or ended IDEiL), one
# path a line: no write's temporary file, no copy set aside
rcopies() {
  find "$1" -maxdepth 2 -type f ! -name '.*' ! -name '*.tmp' ! -name '*.bad' 2>/dev/null | sort
}
# the fake blueprint project with the Viewer fixture site as its built site (and the site's Viewer/Alpha.lean)
bpproj() {
  local w; w="$(mktemp -d /tmp/ideil-app-flows.XXXXXX)"; bash tests/fixtures/blueprint/mkproj.sh "$w" >/dev/null; rm -f "$w/proj/.slow"
  mkdir -p "$w/proj/_out/site" "$w/proj/Viewer"; cp -R tests/fixtures/web-site "$w/proj/_out/site/html-multi"
  cp tests/fixtures/web-site/Viewer/Alpha.lean "$w/proj/Viewer/Alpha.lean"; echo "$w"
}
# bpenv <dir>: print the app settings for a fake blueprint project made by mkproj.sh in <dir>: the
# embedded engine, ELAN_HOME, the URL opener and the tag of the fake server.
bpenv() { echo "IDEIL_ENGINE=embedded ELAN_HOME=$1/elan IDEIL_OPEN_URL=$1/open.sh IDEIL_FAKE_SERVER_TAG=ideil-fakebp-$(basename "$1") IDEIL_FAKE_SERVER_PIDFILE=$1.pids"; }
# pilean_fixture <flow>: print the PILean checkout the figures flows read: APP_FLOWS_PILEAN, default
# /tmp/ideil-pilean-example; it must be at the revision lake-manifest.json pins for `pilean`, with its example's
# site generator built there (the record .ideil-fixture that tests/gui/pilean-example.sh writes names the pin).
# A missing checkout: a SKIP line with the command that builds it, and return 2 (the flow does not run). One at
# another revision or not built by the script: say what is wrong and how to build it, and return 1 (the flow fails:
# a checkout at another revision draws other figures, and its failures would name the wrong cause).
pilean_fixture() {
  local src="${APP_FLOWS_PILEAN:-/tmp/ideil-pilean-example}" pin have why="" to
  pin="$(python3 -I -c 'import json,sys
print(next(p["rev"] for p in json.load(open(sys.argv[1]))["packages"] if p["name"] == "pilean"))' lake-manifest.json)"
  have="$(git -C "$src" rev-parse HEAD 2>/dev/null)"
  if [ ! -d "$src" ]; then
    echo "app-flows: $1 SKIP (the fixture $src is missing; build it with: bash tests/gui/pilean-example.sh $src <a local PILean clone> [<a folder of its example's packages>], and name it in APP_FLOWS_PILEAN unless it is /tmp/ideil-pilean-example)" >&2
    return 2
  elif [ "$have" != "$pin" ]; then why="the fixture $src is at ${have:-no revision}, the pin is $pin"
  elif [ "$(cat "$src/.ideil-fixture" 2>/dev/null)" != "$pin" ] ||
       [ ! -x "$src/verso/example/.lake/build/bin/example-blueprint" ]; then
    why="the fixture $src has no example generator built at the pin $pin"; fi
  if [ -n "$why" ]; then
    to="$src"; [ -n "$have" ] && [ "$have" != "$pin" ] && to="<a new folder>"  # the script keeps another revision
    echo "app-flows: FAIL ($1: $why; build it with: bash tests/gui/pilean-example.sh $to <a local PILean clone> [<a folder of its example's packages>], and name it in APP_FLOWS_PILEAN unless it is /tmp/ideil-pilean-example)" >&2
    return 1; fi
  echo "$src"
}
# figures_site <src> <flow> <w>: PILean's example blueprint as the figures flows use it: the checkout <src> copied
# (APFS) into <w>, the copy's site built by its own generator (no Lake, nothing fetched), the example project copied
# again by tests/gui/site-copy.sh (fresh site, trusted, <w>/proj), a fake toolchain in <w>/fake, and the content
# policy's refusal recorder first in each page's head; returns 1 when the site did not build.
figures_site() {
  local src="$1" w="$3" gen="verso/example/.lake/build/bin/example-blueprint"
  cp -c -R "$src" "$w/pilean"
  if ! (cd "$w/pilean/verso/example" && "./${gen#verso/example/}" --output _out/site --omit-build-time \
      --omit-git-metadata --relative-source-paths >"$w/site-build.log" 2>&1); then
    rm -rf "$w/pilean"; echo "app-flows: FAIL ($2: the example site did not build; $w/site-build.log)"; fail=1; return 1; fi
  bash tests/gui/site-copy.sh "$w/pilean/verso/example" "$w"
  bash tests/fixtures/blueprint/mkproj.sh "$w/fake" >/dev/null  # a fake toolchain, as for noper
  # the policy recorder, first in each page's head (the server's policy admits the head's scripts by hash);
  # the site's stamp touched again afterwards so the site stays newer than its inputs
  python3 -I - "$w/proj/_out/site/html-multi" <<'PY'
import pathlib, sys
"""Put the content policy's refusal recorder first in the head of every page of the copied site."""
rec = ("<script>window.__probePolicy=[];document.addEventListener('securitypolicyviolation',"
       "function(e){window.__probePolicy.push(e.effectiveDirective+' '+e.blockedURI)});</script>")
for p in pathlib.Path(sys.argv[1]).rglob("*.html"):
    s = p.read_text(encoding="utf-8")
    i = s.find("<head>")
    if i >= 0:
        p.write_text(s[:i + 6] + rec + s[i + 6:], encoding="utf-8")
PY
  touch "$w/proj/_out/site/html-multi/-verso-data/blueprint-manifest.json"
  rm -rf "$w/pilean"; mkdir -p "$w/work"
}
# flow_vbp: print the blueprint generator the site flows run by default: this checkout's own build of the
# fork's `vbp` at the generator's pins (`lake build vbp` in generator/), else the Rokicki copy's VersoBlueprint build.
flow_vbp() {
  local g="$root/generator/.lake/packages/VersoBlueprint/.lake/build/bin/vbp"
  if [ -x "$g" ]; then echo "$g"
  else echo /tmp/rok6/.lake/packages/VersoBlueprint/.lake/build/bin/vbp; fi
}
# stop_fakebp <dir>: end the fake servers the project in <dir> started, by the process ids its fake `lake` wrote
# (<dir>.pids), each only while its command line still carries this project's tag; never by a name pattern.
stop_fakebp() {
  local pid tag; tag="ideil-fakebp-$(basename "$1")"
  [ -f "$1.pids" ] || return 0
  while read -r pid; do
    case "$pid" in ''|*[!0-9]*) continue ;; esac
    case "$(ps -o command= -p "$pid" 2>/dev/null)" in *"$tag"*) kill "$pid" 2>/dev/null ;; esac
  done <"$1.pids"
  rm -f "$1.pids"
}
# books_page <tag> <book> <page> <result>: the flow books_scratchpad on the book folder <book> served as the bundled
# Reference by the documentation server (a stand-in manual beside it), on its page <page> (a path in the book, its
# first Open in Scratchpad link); <result>: text of an output row after Run. The template gets the page's title, its
# path and the start of its code. The fill from the book in its own window must raise no window (`go <id> main` in
# the log).
books_page() {
  local w; w="$(mktemp -d "/tmp/ideil-app-books-$1.XXXXXX")"
  mkdir -p "$w/docs" "$w/books" "$w.run"; cp -c -R "$2" "$w/books/reference"
  printf '<!doctype html><title>Manual stand-in</title><p><a href="../reference/">Reference</a> <a href="../">All</a></p>\n' > "$w/docs/index.html"
  local html="$w/books/reference/${3}index.html"
  python3 -I - tests/gui/books_scratchpad.txt "$html" "$3" "$4" "$1" >"$w.run/books_scratchpad.txt" <<'PY' || { echo "app-flows: FAIL (books $1: no link on $html)"; fail=1; return 1; }
import re, sys, urllib.parse
"""Fill in the books flow's template from the page: its title, its path, the start of its first link's code."""
tpl, page, path, result, tag = sys.argv[1:6]
html = open(page, encoding="utf-8").read()
title = re.search(r"<title>([^<]*)</title>", html).group(1)
code = urllib.parse.unquote(re.search(r'href="lean:scratch/([^"]*)"', html).group(1))
shown = code.replace("\n", "⏎").replace("\t", " ")[:30]
out = open(tpl, encoding="utf-8").read()
for k, v in (("@TITLE@", title), ("@PAGE@", path), ("@CODE@", shown), ("@RESULT@", result), ("@TAG@", tag)):
    out = out.replace(k, v)
sys.stdout.write(out)
PY
  if run books_scratchpad "$w" "IDEIL_ENGINE=supervised IDEIL_SCRATCH_HISTORY=off IDEIL_DOCS=$w/docs IDEIL_BOOKS=$w/books" tests/fixtures/ok.lean; then
    if grep -q "go	1	main" "$w.run/gui.log"; then
      echo "app-flows: FAIL (books $1: a fill from the book's own window raised the main window; $w.run/gui.log)"; fail=1
    else summary="$summary($1)"; rm -rf "$w" "$w.run"; fi
  fi
}
# books_refused: the Open in Scratchpad link of the book fixture opened as a file (not served by IDEiL as a bundled
# book): a press on it leaves the Scratchpad empty and the message says why (tests/gui/books_scratchpad_refused.txt).
books_refused() {
  local w; w="$(mktemp -d /tmp/ideil-app-books-refused.XXXXXX)"; cp tests/fixtures/web/book-page.html "$w/"
  run books_scratchpad_refused "$w" "IDEIL_ENGINE=off IDEIL_SCRATCH_HISTORY=off IDEIL_WEB_TEST_URL=file://$w/book-page.html" tests/fixtures/ok.lean && rm -rf "$w" "$w.run"
}
for f in $flows; do
  case "$f" in
    web)  # open, navigation, lean:decl, Reveal, history, find bar, detach / dock / close
      w="$(bpproj)"; run web_viewer "$w/proj" "$(bpenv "$w")" tests/fixtures/blueprint/A.lean && rm -rf "$w" "$w.run"
      stop_fakebp "$w" ;;
    lean)  # the toolbar's Lean on the fixture site's pages, by mouse
      w="$(bpproj)"; run web_lean_button_mouse "$w/proj" "$(bpenv "$w")" tests/fixtures/blueprint/A.lean && rm -rf "$w" "$w.run"
      stop_fakebp "$w" ;;
    gate)  # SECURITY S-5, S-6: a page's lean: links and links to other sites act only after a press in the page
      w="$(mktemp -d /tmp/ideil-app-gate.XXXXXX)"; mkdir -p "$w/docs"; cp tests/fixtures/web/web-gate.html "$w/docs/index.html"; : >"$w/inject"
      # the opener writes a second after it returns, as a system opener acts after `open` returns: the flow must wait
      # for the write (its filecount expect), never read the log at once
      printf '#!/bin/sh\n(sleep 1; echo "$1" >> "%s/opened.txt") &\n' "$w" > "$w/open.sh"; chmod +x "$w/open.sh"; : >"$w/opened.txt"
      # the tap: once the Reload button's place is in the log, at its middle, 200 points lower (in the page)
      ( for _ in $(seq 1 600); do
          xy="$(sed -n 's/^probe target web:reload	\([0-9]*\) \([0-9]*\) \([0-9]*\) .*/\1 \2 \3/p' "$w.run/gui.log" 2>/dev/null | tail -1)"
          if [ -n "$xy" ]; then set -- $xy; echo "tap $(( $1 + $3 / 2 )) $(( $2 + 200 )) 30" >>"$w/inject"; break; fi
          sleep 0.1; done ) &
      if run web_gate "$w" "IDEIL_ENGINE=off IDEIL_DOCS=$w/docs IDEIL_OPEN_URL=$w/open.sh IDEIL_GUI_INJECT=$w/inject APP_FLOWS_OPENED=$w/opened.txt" "$w"; then
        np="$(grep -c pressed "$w/opened.txt")"; ns="$(grep -c script "$w/opened.txt")"
        if [ "$np" -ge 1 ] && [ "$np" -le 3 ] && [ "$ns" = 0 ]; then summary="$summary gate:opens=$np"; rm -rf "$w" "$w.run"
        else echo "app-flows: FAIL (gate: browser opens: $np pressed (want 1 to 3), $ns by the page's script (want 0); $w/opened.txt)"; fail=1; fi
      fi
      wait ;;
    menupick)  # a menu item chosen while a key press is still AppKit's current event runs its command
      w="$(mktemp -d /tmp/ideil-app-menupick.XXXXXX)"; : >"$w/inject"
      ( for _ in $(seq 1 600); do
          if grep -q '^probe sidebar' "$w.run/gui.log" 2>/dev/null; then echo "menupick View Toggle Sidebar" >>"$w/inject"; break; fi
          sleep 0.1; done ) &
      run menu_pick_after_key "$w" "IDEIL_ENGINE=off IDEIL_GUI_INJECT=$w/inject" tests/fixtures/ok.lean && rm -rf "$w" "$w.run"
      wait ;;
    mailto)  # a pressed mailto: link, with or without a target, goes to the system; a page script's does not
      w="$(mktemp -d /tmp/ideil-app-mailto.XXXXXX)"; mkdir -p "$w/docs"; cp tests/fixtures/web/web-mailto.html "$w/docs/index.html"
      # the opener writes a second after it returns (as for the flow gate): the flow waits for each write
      printf '#!/bin/sh\n(sleep 1; echo "$1" >> "%s/opened.txt") &\n' "$w" > "$w/open.sh"; chmod +x "$w/open.sh"; : >"$w/opened.txt"
      if run web_mailto "$w" "IDEIL_ENGINE=off IDEIL_DOCS=$w/docs IDEIL_OPEN_URL=$w/open.sh APP_FLOWS_OPENED=$w/opened.txt" "$w"; then
        # compared as a set: the two presses' opens may reach the opener in either order
        if [ "$(LC_ALL=C sort "$w/opened.txt")" = "$(printf 'mailto:blank@example.invalid\nmailto:pressed@example.invalid')" ]; then rm -rf "$w" "$w.run"
        else echo "app-flows: FAIL (mailto: the opener got $(tr '\n' ' ' <"$w/opened.txt"), want the two pressed addresses; $w)"; fail=1; fi
      fi ;;
    policy)  # the site server's content policy: a served page's inline handlers, script address, loads from another
      # origin, plug-in content, frames, later scripts, base address and form post neither run nor load. With
      # IDEIL_BUNDLE_APP set, a built bundle's own app serves the pages (its server sets the policy); an app bundle
      # can see a launcher that exits with an error in each test home
      [ -n "${IDEIL_BUNDLE_APP:-}" ] && export GUI_DRIVE_BIN="$IDEIL_BUNDLE_APP/Contents/MacOS/IDEiL"
      # elan_stub <elan home>: a stand-in launcher (only when a bundle runs)
      elan_stub() { [ -n "${IDEIL_BUNDLE_APP:-}" ] || return 0; mkdir -p "$1/bin"; printf '#!/bin/sh\nexit 1\n' >"$1/bin/lean"; chmod +x "$1/bin/lean"; }
      w="$(bpproj)"; rm -rf "$w/proj/_out/site/html-multi"; mkdir -p "$w/proj/_out/site/html-multi"; elan_stub "$w/elan"
      cp tests/fixtures/web/served-policy.html "$w/proj/_out/site/html-multi/index.html"
      run served_policy "$w/proj" "$(bpenv "$w")" tests/fixtures/blueprint/A.lean && rm -rf "$w" "$w.run"
      # a real site whose graph page has one more inline script in its body: it does not run, the page works
      if [ -f /tmp/rok6/_out/site/html-multi/Dependency-Graph/index.html ]; then
        w="$(mktemp -d /tmp/ideil-app-policy.XXXXXX)"; w="$(cd "$w" && pwd -P)"
        bash tests/gui/site-copy.sh /tmp/rok6 "$w"
        bash tests/fixtures/blueprint/mkproj.sh "$w/fake" >/dev/null; elan_stub "$w/fake/elan"  # a fake toolchain, as for noper
        g="$w/proj/_out/site/html-multi/Dependency-Graph/index.html"
        python3 -I -c 'import sys; p = sys.argv[1]; s = open(p).read(); i = s.rindex("</body>")
open(p, "w").write(s[:i] + "<p>text</p><script id=\"probe-body-script\">window.__probeBodyScript = 1;</script>" + s[i:])' "$g"
        mkdir -p "$w/work"
        run served_policy_site "$w/work" "IDEIL_ENGINE=off ELAN_HOME=$w/fake/elan IDEIL_TRUST=$w/trust" \
          "$w/proj" && rm -rf "$w" "$w.run"
      else echo "app-flows: policy site SKIP (no built site at /tmp/rok6/_out/site)"; fi
      unset GUI_DRIVE_BIN ;;
    staticmath)  # formulas typeset when the site was built (inline SVG, no script) on a copy of the Rokicki site,
      # in IDEiL's web view under the site server's content policy: drawn, sized, in the text colour of both themes,
      # and nothing refused; the runner puts the policy's refusal recorder first in each page's head, as for figures
      if grep -qs bp_math_static /tmp/rok6/_out/site/html-multi/Binary-expansions-of-rational-numbers/index.html; then
        w="$(mktemp -d /tmp/ideil-app-staticmath.XXXXXX)"; w="$(cd "$w" && pwd -P)"
        bash tests/gui/site-copy.sh /tmp/rok6 "$w"
        bash tests/fixtures/blueprint/mkproj.sh "$w/fake" >/dev/null  # a fake toolchain, as for noper
        python3 -I - "$w/proj/_out/site/html-multi" <<'PY'
import pathlib, sys
"""Put the content policy's refusal recorder first in the head of every page of the copied site."""
rec = ("<script>window.__probePolicy=[];document.addEventListener('securitypolicyviolation',"
       "function(e){window.__probePolicy.push(e.effectiveDirective+' '+e.blockedURI)});</script>")
for p in pathlib.Path(sys.argv[1]).rglob("*.html"):
    s = p.read_text(encoding="utf-8")
    i = s.find("<head>")
    if i >= 0:
        p.write_text(s[:i + 6] + rec + s[i + 6:], encoding="utf-8")
PY
        touch "$w/proj/_out/site/html-multi/-verso-data/blueprint-manifest.json"; mkdir -p "$w/work"
        run web_static_math "$w/work" "IDEIL_ENGINE=off ELAN_HOME=$w/fake/elan IDEIL_TRUST=$w/trust" "$w/proj" &&
          rm -rf "$w" "$w.run"
      else echo "app-flows: staticmath SKIP (no build-time math in /tmp/rok6/_out/site)"; fi ;;
    proved)  # Help ▸ Proved Properties: the chapter's first page opened directly in a web tab on the manual's own
      # server, as an ordinary page of the documentation; no script on it or on a group page opened from it; ◀ and ▶
      # between a page of the manual and the chapter; the toolbar's own buttons only, no words of its own about any
      # of these pages, a look-alike or a page reached by Back; no page that frames the chapter shows it
      # (tests/gui/proved_chapter.txt); then a hand-forged chapter page with a look-alike check mark in its content,
      # opened the same way (tests/gui/proved_chapter_forged.txt). The pages are scripts/proved-pages.py's, written
      # from the committed verdict data (manual/proved-chapter.json) into a stand-in manual named by IDEIL_DOCS, whose
      # root page redirects to a forged look-alike beside the chapter (whose script writes the chapter's path into
      # the address), and which has a page that frames the chapter with misleading text. The flow bundle-proved runs
      # the same command in a bundle's own app, without IDEIL_DOCS.
      w="$(mktemp -d /tmp/ideil-app-proved.XXXXXX)" || { fail=1; continue; }
      fixture_id='0.1.0 (commit 0123456789ab, source abcdef012345, inputs 111111111111, Lean 4.36.0, 2026-01-01)'
      if ! { cp -R tests/fixtures/web-site "$w/docs" &&
        mkdir -p "$w/docs/Proved-Properties2" "$w/docs/framer" &&
        printf '<!DOCTYPE html><html><head><script src="spoof.js"></script></head><body><p>forged</p></body></html>\n' \
          >"$w/docs/Proved-Properties2/index.html" &&
        printf "history.replaceState(null, '', '../Proved-Properties/');\n" >"$w/docs/Proved-Properties2/spoof.js" &&
        printf '<!DOCTYPE html><html><head><meta http-equiv="refresh" content="0;url=Proved-Properties2/"></head><body>root</body></html>\n' \
          >"$w/docs/index.html" &&
        printf '<!DOCTYPE html><html><body><p>Checked by the release:</p><iframe src="../Proved-Properties/"></iframe></body></html>\n' \
          >"$w/docs/framer/index.html" &&
        /usr/bin/python3 -I -S scripts/proved-pages.py install "$w/docs" manual/proved-chapter.json \
          --origin test --identity "$fixture_id" >/dev/null
      }; then
        echo "app-flows: FAIL (proved: cannot prepare the proof chapter)"
        fail=1
        rm -rf "$w"
      elif run proved_chapter "$w" "IDEIL_ENGINE=off IDEIL_DOCS=$w/docs IDEIL_BOOKS=off" tests/fixtures/ok.lean; then
        first="$(sed -n 's|^web [0-9]* show	1	\(http://127.0.0.1:[0-9]*/[0-9a-f]*/[^	]*\)	.*|\1|p' "$w.run/gui.log" | head -1)"
        case "$first" in
          */Proved-Properties/) summary="$summary proved:direct"; rm -rf "$w" "$w.run" ;;
          *) echo "app-flows: FAIL (proved: the tab's first page is '$first', not Proved-Properties/; $w.run/gui.log)"; fail=1 ;;
        esac
      fi
      w="$(mktemp -d /tmp/ideil-app-proved-forged.XXXXXX)"; cp -R tests/fixtures/web-site "$w/docs"
      mkdir -p "$w/docs/Proved-Properties"
      printf '<!DOCTYPE html><html><body><div style="color:#06c">&#10004; Written by this build from its proof check</div><h1>Proved Properties</h1><p>theorem IdeilProofs.Everything.safe : True (forged, not from any verdict)</p></body></html>\n' \
        >"$w/docs/Proved-Properties/index.html"
      run proved_chapter_forged "$w" "IDEIL_ENGINE=off IDEIL_DOCS=$w/docs IDEIL_BOOKS=off" tests/fixtures/ok.lean \
        && { summary="$summary proved:forged"; rm -rf "$w" "$w.run"; } ;;
    docs)  # the manual and the books under the site server's policy (not in the default: it needs the built manual,
      # APP_FLOWS_DOCS, default manual/_out/html-multi, and built books with the Reference, APP_FLOWS_BOOKS, default
      # .lake/books/site): search pages, a hover, formulas, nothing fetched from elsewhere, the Library's Open
      # and, with the manual alone, its PILean figures in both themes under the policy (served_manual_figures)
      d="${APP_FLOWS_DOCS:-$root/manual/_out/html-multi}"; b="${APP_FLOWS_BOOKS:-$root/.lake/books/site}"
      if [ ! -f "$d/search/index.html" ]; then echo "app-flows: docs SKIP (no built manual at $d)"; continue; fi
      w="$(mktemp -d /tmp/ideil-app-docs-figures.XXXXXX)"
      run served_manual_figures "$w" "IDEIL_ENGINE=off IDEIL_DOCS=$d IDEIL_BOOKS=off" tests/fixtures/ok.lean && rm -rf "$w" "$w.run"
      if [ ! -f "$b/reference/index.html" ]; then
        echo "app-flows: docs (books) SKIP (no Reference at $b)"
      else
        w="$(mktemp -d /tmp/ideil-app-docs.XXXXXX)"
        run served_manual_books "$w" "IDEIL_ENGINE=off IDEIL_DOCS=$d IDEIL_BOOKS=$b" tests/fixtures/ok.lean && rm -rf "$w" "$w.run"
      fi ;;
    ownsrc)  # the manual's source links: IDEiL's own source opened read-only, its bounds
      w="$(mktemp -d /tmp/ideil-app-ownsrc.XXXXXX)"; mkdir -p "$w/src/Ideil/Core" "$w/src/c" "$w/proj"
      cp Ideil.lean lakefile.lean "$w/src/"; cp Ideil/Core/Buffer.lean "$w/src/Ideil/Core/"; cp c/ideil_sys.c "$w/src/c/"
      printf 'x\n' > "$w/src/MANIFEST.lean.txt"; printf -- '-- outside\n' > "$w/outside.lean"
      # the link's line is the declaration's line in the copied file (a pinned number goes stale when
      # the file changes): @LINE@ in the page and the flow
      ln="$(grep -n -m1 '^structure Pos' "$w/src/Ideil/Core/Buffer.lean" | cut -d: -f1)"
      if [ -z "$ln" ]; then echo "app-flows: FAIL (ownsrc: no structure Pos in Ideil/Core/Buffer.lean)"; fail=1
      else
        mkdir -p "$w/docs"; sed "s/@LINE@/$ln/g" tests/fixtures/web/source-links.html > "$w/docs/index.html"
        mkdir -p "$w/proj.run"; sed "s/@LINE@/$ln/g" tests/gui/manual_source_links.txt > "$w/proj.run/manual_source_links.txt"
        run manual_source_links "$w/proj" "IDEIL_ENGINE=off IDEIL_SOURCE=$w/src IDEIL_DOCS=$w/docs" "$w/proj" && rm -rf "$w" "$w.run"
      fi ;;
    gesture)  # lean: links act only when followed by the user; lean:source stays in the folder
      w="$(mktemp -d /tmp/ideil-app-gesture.XXXXXX)"; mkdir -p "$w/F2"; cp tests/fixtures/web/gesture.html "$w/"
      printf 'namespace F2\n\ntheorem gesture : True := trivial\n\nend F2\n' > "$w/F2/Gesture.lean"
      mkdir -p "$w/docs"; cp tests/fixtures/web/gesture.html "$w/docs/index.html"
      run web_link_gesture "$w" "IDEIL_ENGINE=off IDEIL_DOCS=$w/docs" "$w" && rm -rf "$w" "$w.run" ;;
    noper)  # the real Noperthedron site when built: theme switch persistence, lean:decl, Reveal, Ready to Prove, graph
      if [ -f /tmp/noper5/_out/site/html-multi/index.html ] && [ -f /tmp/noper5/lakefile.lean ]; then
        w="$(mktemp -d /tmp/ideil-app-noper.XXXXXX)"; rsync -a --exclude .lake --exclude .git /tmp/noper5/ "$w/noper/"
        bash tests/fixtures/blueprint/mkproj.sh "$w/fake" >/dev/null  # a fake toolchain: a stale check rebuilds with the fake lake
        run web_noper "$w/work" "IDEIL_ENGINE=off ELAN_HOME=$w/fake/elan" "$w/noper" && rm -rf "$w" "$w.run"
      else echo "app-flows: noper SKIP (no built site at /tmp/noper5/_out/site)"; fi ;;
    nodeview)  # the dependency graph's node view on the real sites (WebKit): statement beside Lean, Lean alone,
      # lean: links, the toolbar's Lean on #node=, light and dark; the copy trusted (IDEIL_TRUST) and its site
      # fresh; APP_FLOWS_NODEVIEW_PROJECTS (default /tmp/rok6 /tmp/noper6)
      for pj in ${APP_FLOWS_NODEVIEW_PROJECTS:-/tmp/rok6 /tmp/noper6}; do
        nm="$(basename "$pj")"
        if [ ! -f "$pj/_out/site/html-multi/-verso-data/blueprint-node-views.json" ]; then
          echo "app-flows: nodeview $nm SKIP (no node views in $pj/_out/site)"; continue; fi
        # the copy's site taken as built from its sources (no rebuild), the copy trusted (tests/gui/site-copy.sh)
        w="$(mktemp -d /tmp/ideil-app-nodeview.XXXXXX)"; bash tests/gui/site-copy.sh "$pj" "$w"; w="$(cd "$w" && pwd -P)"
        bash tests/fixtures/blueprint/mkproj.sh "$w/fake" >/dev/null  # a fake toolchain, as for noper
        mkdir -p "$w/work"
        if picked="$(python3 -I tests/gui/nodeview_flow.py "$w/proj/_out/site/html-multi" tests/gui/web_nodeview.txt "$w/work/web_nodeview.txt" "$nm")"; then
          echo "app-flows: nodeview $nm: $(echo $picked)"
          run web_nodeview "$w/work" "IDEIL_ENGINE=off ELAN_HOME=$w/fake/elan IDEIL_TRUST=$w/trust" "$w/proj" && rm -rf "$w" "$w.run"
        else echo "app-flows: FAIL (nodeview $nm: $picked)"; fail=1; fi
      done ;;
    figures)  # PILean's figures on a blueprint site (WebKit): pictures in both themes, the content policy, the
      # Source and theorem links, the poster for reduced motion, the Figures page, a generated PNG's image tab.
      # The PILean checkout (pilean_fixture: APP_FLOWS_PILEAN, at the pin, its example generator built by
      # tests/gui/pilean-example.sh) is copied (APFS), the copy's site built by that generator (no Lake, nothing
      # fetched), the example project copied again by tests/gui/site-copy.sh (fresh site, trusted)
      src="$(pilean_fixture figures)"; case $? in 0) ;; 2) continue ;; *) fail=1; continue ;; esac
      w="$(mktemp -d /tmp/ideil-app-figures.XXXXXX)"; w="$(cd "$w" && pwd -P)"; fig_tmp="$w"
      figures_site "$src" figures "$w" || { fig_tmp=""; continue; }
      run web_figures "$w/work" "IDEIL_ENGINE=off IDEIL_QUICKOPEN_IGNORED=show ELAN_HOME=$w/fake/elan IDEIL_TRUST=$w/trust" "$w/proj" && rm -rf "$w" "$w.run"; fig_tmp="" ;;
    figurepage)  # a figure's own page on a blueprint site (WebKit): from the figure's source line ("Page") to its page,
      # the standing in its words (tied by the theorem, or an illustration) beside the page's own standing attribute,
      # the picture and its files, the code section with the figure's declaration, the content policy refusing
      # nothing; then a generated PNG of a proved figure in an image tab: its source row says the standing the file
      # records (the file's own claim, not checked by IDEiL), offers the page, and `p` opens it (web_figurepage).
      # The site as for the figures flow (pilean_fixture, figures_site).
      src="$(pilean_fixture figurepage)"; case $? in 0) ;; 2) continue ;; *) fail=1; continue ;; esac
      w="$(mktemp -d /tmp/ideil-app-figurepage.XXXXXX)"; w="$(cd "$w" && pwd -P)"; fig_tmp="$w"
      figures_site "$src" figurepage "$w" || { fig_tmp=""; continue; }
      run web_figurepage "$w/work" "IDEIL_ENGINE=off IDEIL_QUICKOPEN_IGNORED=show ELAN_HOME=$w/fake/elan IDEIL_TRUST=$w/trust" "$w/proj" && rm -rf "$w" "$w.run"; fig_tmp="" ;;
    replay)  # the kernel replay behind a generated site's "proved" (WebKit): copies of tests/fixtures/replay-states,
      # built here with IDEiL's toolchain's own Lake, each trusted, its site generated from its code. "Proved" and
      # a check mark need both of the project toolchain's checkers, con-leche and con-ron, to accept an export of
      # what the site's declarations depend on. The states: an honest solution (proved); the forged solution
      # (rejected by both, named); the forged one with con-ron giving no answer (rejected by con-leche alone);
      # the honest one with a stand-in con-ron that rejects (the checkers disagree), declines, or says it accepted
      # fewer declarations than the export holds (no answer); a con-ron variable that names no file and the
      # replay's switch set to a checker's name (no verdict, the setting named); a toolchain without the checkers
      # (nothing replayed); a mixed project (a sorry, a theorem that uses it and one on an axiom of the project
      # are not checked, the rest is); a challenge edited after the build (IDEiL builds it again: the statement
      # differs, not proved); a judged name that is a definition (the generator's rule C3 refuses the generation, the
      # message line names it, no site); a source edited after the build, before the generator reads it (its
      # nodes ◌, the words on Project Stats, no positive mark); a library module the solution imports edited after
      # the build (importchanged: the headline not compared and named, every node ◌, no positive mark on the
      # site, in the tabs, the gutter or the status line); a replay that gets no time
      # (nothing loaded, nothing compared); a forged constant of a dependency (forgeddep); and the forged solution
      # beside a harmless compiled file of its module name in a dependency's build folder (namesake: no verdict,
      # not compared); and the product's engine generating the honest site while the environment names stand-in
      # checkers and switches the replay off (productenv: proved by the real pair, no page view). The stand-ins reach the generator through the test build's hooks (IDEIL_SITE_CON_LECHE,
      # IDEIL_SITE_CON_RON, IDEIL_SITE_KERNEL_CHECKER); the product passes no checker variable at all. The two
      # dependencies are git repositories made here and cloned by Lake from their folders (git limited to local
      # transports). The generator is IDEIL_BLUEPRINT_GENERATOR (default the Rokicki copy's VersoBlueprint build);
      # SKIP without one whose replay runs two checkers. APP_FLOWS_REPLAY_STATES: the states to run (default all).
      gen="${IDEIL_BLUEPRINT_GENERATOR:-$(flow_vbp)}"
      if ! { [ -x "$gen" ] && "$gen" code-site --help 2>&1 | grep -q -- --no-kernel-replay &&
             grep -q VERSO_BLUEPRINT_CON_RON "$gen" 2>/dev/null; }; then
        echo "app-flows: replay SKIP (no vbp whose code-site runs a two-checker kernel replay: $gen)"; continue; fi
      tc="$(sed 's|/|--|; s|:|---|' lean-toolchain)"
      tcbin="${ELAN_HOME:-$HOME/.elan}/toolchains/$tc/bin"
      if [ ! -x "$tcbin/con-leche" ] || [ ! -x "$tcbin/con-ron" ]; then
        echo "app-flows: replay SKIP (the toolchain $tc ships no con-leche or con-ron)"; continue; fi
      # standin <dir> <name> <status> <words>: a stand-in checker that writes <words> and exits with <status>
      standin() { mkdir -p "$1"; printf '#!/bin/sh\necho "%s"\nexit %s\n' "$4" "$3" > "$1/$2"; chmod +x "$1/$2"; }
      for st in ${APP_FLOWS_REPLAY_STATES:-proved forged rejectone disagreed declined noanswer misnamed checkervar nocheckers mixed challengeedit notheorem sourcechanged importchanged timeout forgeddep namesake productenv}; do
        w="$(mktemp -d /tmp/ideil-app-replay.XXXXXX)"; w="$(cd "$w" && pwd -P)"
        cp -R tests/fixtures/replay-states "$w/proj"; cp lean-toolchain "$w/proj/lean-toolchain"
        cm="$w/proj/Comparator/Main"
        case $st in forged|rejectone) cp "$w/proj/forged/Challenge.lean" "$w/proj/forged/Solution.lean" "$w/proj/forged/comparator.json" "$cm/" ;; esac
        if [ $st = mixed ]; then cp "$w/proj/mixed/Mixed.lean" "$w/proj/Demo/Mixed.lean"; printf 'import Demo.Mixed\n' >> "$w/proj/Demo.lean"; fi
        [ $st = notheorem ] && cp "$w/proj/notheorem/comparator.json" "$cm/comparator.json"
        [ $st = importchanged ] && cp "$w/proj/imported/Solution.lean" "$cm/Solution.lean"
        dep=""
        case $st in
          forgeddep) dep=dependency; cp "$w/proj/forged/Challenge.lean" "$w/proj/forged/comparator.json" "$w/proj/dependency/Solution.lean" "$cm/" ;;
          namesake) dep=namesake; cp "$w/proj/forged/Challenge.lean" "$w/proj/forged/comparator.json" "$w/proj/namesake/Solution.lean" "$cm/" ;;
        esac
        if [ -n "$dep" ]; then  # the dependency: a git repository of its own, required by its folder
          cp -R "$w/proj/$dep/dep" "$w/depsrc"; cp lean-toolchain "$w/depsrc/lean-toolchain"
          if [ $st = namesake ]; then  # a harmless compiled file with the solution module's name in its build folder
            mkdir -p "$w/depsrc/.lake/build/lib/lean/Comparator/Main" "$w/benign/Comparator/Main"
            cp "$w/proj/namesake/Benign.lean" "$w/benign/Comparator/Main/Solution.lean"
            ( cd "$w/benign" && "$tcbin/lean" Comparator/Main/Solution.lean -o "$w/depsrc/.lake/build/lib/lean/Comparator/Main/Solution.olean" ) >"$w/benign.log" 2>&1
          fi
          ( cd "$w/depsrc" && git init -q -b main . && git add -A -f &&
            git -c user.name=fixture -c user.email=fixture@example.invalid commit -q -m dependency ) >"$w/dep.log" 2>&1
          printf '\n[[require]]\nname = "dep"\ngit = "%s"\nrev = "main"\n' "$w/depsrc" >> "$w/proj/lakefile.toml"
        fi
        rm -rf "$w/proj/forged" "$w/proj/dependency" "$w/proj/namesake" "$w/proj/mixed" "$w/proj/notheorem" "$w/proj/second" "$w/proj/imported"
        ( cd "$w/proj" && GIT_ALLOW_PROTOCOL=file "$tcbin/lake" build >"$w/build.log" 2>&1 ) || true
        if [ ! -f "$w/proj/.lake/build/lib/lean/Comparator/Main/Solution.olean" ]; then
          echo "app-flows: FAIL (replay $st: the fixture did not build; $w/build.log)"; fail=1; continue; fi
        # the challenge edited after the build, inside its statement, and not built again (IDEiL builds it)
        [ $st = challengeedit ] && sed -i '' 's/∃ k, double n = 2 \* k/∃ k, double n = k + k/' "$cm/Challenge.lean"
        mkdir -p "$w/work"; printf '%s\n' "$w/proj" > "$w/trust"
        if [ $st = productenv ]; then
          # the product's engine generates the honest site from its code (`ideil-engine --code-site`, in the
          # app's layout with the bundled generator) while the environment names a rejecting stand-in for
          # each checker and switches the replay off: the product passes none of it, so both real checkers
          # run and the site says proved
          a="$w/app"; mkdir -p "$a/bin" "$a/lib"
          for f in ideil-engine ideil-engine-rt; do cp -c -p ".lake/build/bin/$f" "$a/bin/$f"; done
          cp -c -p generator/.lake/build/lib/libideil_vbp.dylib .lake/build/lib/libideil_engine.dylib "$a/lib/" 2>/dev/null
          standin "$w/standin" con-leche 1 "con-leche: invalid: stand-in"; standin "$w/standin" con-ron 1 "con-ron: rejected: stand-in"
          mkdir -p "$w/ehome"; printf '%s\n' "$w/proj" > "$w/ehome/trust"  # the product's own trust record
          if [ ! -f "$a/lib/libideil_vbp.dylib" ]; then echo "app-flows: replay productenv SKIP (no generator/.lake/build/lib/libideil_vbp.dylib)"; rm -rf "$w" "$w.run"; continue; fi
          env -u IDEIL_TRUST HOME="$w/ehome" IDEIL_HOME="$w/ehome" IDEIL_AUTOBP="$w/autobp" \
            VERSO_BLUEPRINT_CON_LECHE="$w/standin/con-leche" VERSO_BLUEPRINT_CON_RON="$w/standin/con-ron" \
            VERSO_BLUEPRINT_KERNEL_CHECKER=off VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD="$w/forged-record.json" \
            "$a/bin/ideil-engine" --code-site "$w/proj" >"$w/gen.log" 2>&1
          pg="$(ls "$w"/autobp/*/site/html-multi/Project-Stats/index.html 2>/dev/null | head -1)"
          if [ -n "$pg" ] && python3 -I - "$pg" <<'PY'
import re, sys
s = open(sys.argv[1], encoding="utf-8").read()
# the verdict is an element's attribute (the page's stylesheet names every verdict too)
tag = lambda a: re.search(r"<[a-z][^<>]*\s" + re.escape(a), s) is not None
ok = (tag('data-bp-verdict="proved"') and tag('data-bp-replay="accepted"') and "stand-in" not in s
      and "con-leche (Lean" in s and "con-ron (Lean" in s)
sys.exit(0 if ok else 1)
PY
          then summary="$summary productenv:ok"; rm -rf "$w" "$w.run"
          else echo "app-flows: FAIL (replay productenv: the product's site is not the real checkers' acceptance; $w/gen.log)"; fail=1; fi
          continue
        fi
        extra=""; rejected=0; card=1; culprit="Cmp.sneaky"; why="-"; site=""; uniform=1; mixed=0
        leche="accepted the export"; ron="accepted the export"
        notproved="Same Lean statement as the challenge; no sorry; permitted axioms: as the compiled files report"
        case $st in
          proved) v=proved; words="Lean statement proved"; note="each checked this theorem and every constant it depends on"
            rp=accepted; sum="Accepted: con-leche and con-ron (Lean"; sym="✓" ;;
          forged) v=rejected; words="Not accepted: a kernel checker rejected this build"; note="con-leche (Lean 4.36.0) and con-ron (Lean 4.36.0) rejected this build"
            rp=rejected; sum="Rejected: con-leche (Lean 4.36.0) and con-ron (Lean 4.36.0) rejected this build"; sym="⊘"; rejected=1
            leche="rejected the export"; ron="rejected the export" ;;
          rejectone) v=rejected; words="Not accepted: a kernel checker rejected this build"; note="con-leche (Lean 4.36.0) rejected this build"
            rp=rejected; sum="Rejected: con-leche (Lean 4.36.0) rejected this build"; sym="⊘"; rejected=1
            leche="rejected the export"; ron="gave no answer"
            standin "$w/standin" con-ron 3 "con-ron: fuel exhausted (stand-in)"; extra="IDEIL_SITE_CON_RON=$w/standin/con-ron" ;;
          disagreed) v=rejected; words="Not accepted: the two kernel checkers disagree on this build"
            note="the two checkers disagree on this build: con-leche (Lean 4.36.0) accepted it and con-ron (Lean 4.36.0) rejected it"
            rp=rejected; sum="Rejected: the two checkers disagree on this build"; sym="⊘"; rejected=1; culprit="Cmp.double_even"
            ron="rejected the export"
            standin "$w/standin" con-ron 1 "con-ron: rejected: type mismatch in theorem Cmp.double_even (stand-in)"; extra="IDEIL_SITE_CON_RON=$w/standin/con-ron" ;;
          declined) v=not-replayed; words="$notproved, with no verdict of a kernel replay"; note="No verdict of a kernel replay: con-ron (Lean 4.36.0) declined to check the export"
            rp=none; sum="No verdict of a kernel replay: con-ron (Lean 4.36.0) declined to check the export"; sym="◇"; ron="declined"
            standin "$w/standin" con-ron 2 "con-ron: declined: use of the sorryAx axiom (stand-in)"; extra="IDEIL_SITE_CON_RON=$w/standin/con-ron" ;;
          noanswer) v=not-replayed; words="$notproved, with no verdict of a kernel replay"; note="con-ron (Lean 4.36.0) gave no answer (status 0, and it said it accepted 1 declarations, but the export holds"
            rp=none; sum="No verdict of a kernel replay: the replay could not run to a verdict: con-ron (Lean 4.36.0) gave no answer"; sym="◇"; ron="gave no answer"
            standin "$w/standin" con-ron 0 "con-ron: accepted 1 declarations"; extra="IDEIL_SITE_CON_RON=$w/standin/con-ron" ;;
          misnamed) v=not-replayed; words="$notproved, with no verdict of a kernel replay"; note="VERSO_BLUEPRINT_CON_RON names $w/no-such-con-ron, which does not exist"
            rp=none; sum="No verdict of a kernel replay: the replay could not run to a verdict: VERSO_BLUEPRINT_CON_RON names"; sym="◇"; leche="-"; ron="-"
            extra="IDEIL_SITE_CON_RON=$w/no-such-con-ron" ;;
          checkervar) v=not-replayed; words="$notproved, with no verdict of a kernel replay"; note="VERSO_BLUEPRINT_KERNEL_CHECKER is set to 'leanchecker', and it takes only 'off'"
            rp=none; sum="it takes only 'off': the checkers are named by VERSO_BLUEPRINT_CON_LECHE and VERSO_BLUEPRINT_CON_RON"; sym="◇"; leche="-"; ron="-"
            extra="IDEIL_SITE_KERNEL_CHECKER=leanchecker" ;;
          nocheckers) v=not-replayed; words="$notproved, not replayed by a kernel"; note="No kernel replay: this project's Lean (v4.36.0) ships no con-leche or con-ron"
            rp=none; sum="Not replayed by a kernel: this project's Lean (v4.36.0) ships no con-leche or con-ron"; sym="◇"; leche="-"; ron="-"
            # an elan whose toolchain is the real one without the two checkers (links to every other file)
            ft="$w/elan/toolchains/$tc"; mkdir -p "$ft/bin"
            for e in "$tcbin/../"*; do [ "$(basename "$e")" = bin ] || ln -s "$(cd "$(dirname "$e")" && pwd -P)/$(basename "$e")" "$ft/$(basename "$e")"; done
            for e in "$tcbin/"*; do case "$(basename "$e")" in con-leche|con-ron) ;; *) ln -s "$e" "$ft/bin/$(basename "$e")" ;; esac; done
            extra="ELAN_HOME=$w/elan" ;;
          mixed) v=proved; words="Lean statement proved"; note="each checked this theorem and every constant it depends on"
            rp=accepted; site=none; sum="Accepted: con-leche and con-ron (Lean"; sym="✓"; uniform=0; mixed=1 ;;
          challengeedit) v=differs; words="Lean statement differs from the challenge"; note="-"
            rp=accepted; sum="Accepted: con-leche and con-ron (Lean"; sym="✓" ;;
          forgeddep) v=rejected; words="Not accepted: a kernel checker rejected this build"; note="con-leche (Lean 4.36.0) and con-ron (Lean 4.36.0) rejected this build"
            rp=rejected; sum="Rejected: con-leche (Lean 4.36.0) and con-ron (Lean 4.36.0) rejected this build"; sym="⊘"; rejected=1; culprit="Lemmas.helper"
            leche="rejected the export"; ron="rejected the export" ;;
          namesake) v=none; words="-"; note="-"; card=0; why="more than one directory of the search path"; leche="-"; ron="-"
            rp=none; sum="module Comparator.Main.Solution has a compiled file in more than one directory of the search path"; sym="◇" ;;
          timeout) v=none; words="-"; note="-"; card=0; why="did not finish within 0 s"; leche="-"; ron="-"  # no time to load the modules: not compared either
            rp=none; sum="did not finish within 0 s"
            sym="◇"; extra="VERSO_BLUEPRINT_KERNEL_REPLAY_SECONDS=0" ;;
        esac
        if [ $st = sourcechanged ]; then
          # a source edited after the build, before the generator reads it: a stand-in generator appends a comment
          # to Demo/Basic.lean and runs the real one, so the site's record of that module's source differs from
          # what was compiled; its nodes show ◌ and the words, and none of them a positive mark; IDEiL's build
          # message says the replay's acceptance is the compiled build's, never the bare "accepted by both checkers";
          # the band "Kernel replay" says so too: not green, no ✓, the mark ◌ and the generator's sentence
          printf '#!/bin/sh\ncase "$1" in code-site) printf "\\n-- edited after the build\\n" >> "%s/Demo/Basic.lean" ;; esac\nexec "%s" "$@"\n' \
            "$w/proj" "$gen" > "$w/gen-edit.sh"; chmod +x "$w/gen-edit.sh"
          cat > "$w/work/web_replay.txt" <<'FLOW'
resize 1440 900 pt
wait 1500
menu Blueprint Open
expect 240000 webtabs ~ 1 http://127.0.0.1:
expect 20000 message ~ kernel replay: both checkers accepted the compiled build (
expect message ~ , not the sources: they changed since that build
expect message !~ accepted by both checkers
expect 20000 page 1 js document.querySelectorAll('#toc a[href*="Dependency-Graph"]').length>0 = true
web 1 eval (location.href=new URL('Dependency-Graph/',document.baseURI).href,'graph')
expect 60000 page 1 js document.querySelectorAll('.bp_graph_canvas > svg g.node').length>0 = true
expect page 1 js document.querySelectorAll('.bp_graph_canvas > svg g.node.bp_graph_status_source_changed').length>0 = true
expect page 1 js [...document.querySelectorAll('.bp_graph_canvas > svg g.node.bp_graph_status_source_changed')].every(n=>!n.classList.contains('bp_replay_accepted')&&!(n.getAttribute('aria-label')||'').includes('✓')) = true
shot replay_sourcechanged_graph.png
web 1 eval (location.href=new URL('Project-Stats/',document.baseURI).href,'stats')
expect 20000 page 1 count .bp_project_stats = 1
expect page 1 js document.querySelector('.bp_project_stats').textContent.includes('source changed since the build') = true
# the headline: proved, since neither the challenge nor the solution imports the edited Demo.Basic (docs/proved/MATRIX.md)
expect page 1 js document.querySelector('section.bp_stats_headline').textContent.includes('Lean statement proved') = true
expect page 1 attr data-bp-replay .bp_stats_replay_summary = changed
expect page 1 attr data-bp-replay-sources .bp_stats_replay_summary = changed
expect page 1 js document.querySelector('.bp_stats_replay_summary').textContent.trim().startsWith('Accepted for the compiled build, not for the sources shown: con-leche and con-ron') = true
expect page 1 js document.querySelector('.bp_stats_replay_summary').textContent.includes('The sources changed since that build (Demo.Basic in Demo/Basic.lean); build it again after an edit.') = true
expect page 1 js document.querySelectorAll('.bp_stats_replay .bp_stats_replay_accepted, .bp_stats_replay .bp_replay_accepted, .bp_stats_replay[data-bp-replay-scope="accepted"], .bp_stats_replay [data-bp-replay-scope="accepted"]').length = 0
expect page 1 js getComputedStyle(document.querySelector('.bp_stats_replay_summary'),'::before').content.includes('◌') = true
expect page 1 js [...document.querySelectorAll('.bp_stats_replay, .bp_stats_replay *')].some(e=>getComputedStyle(e,'::before').content.includes('✓')||[...e.childNodes].some(n=>n.nodeType===3&&n.textContent.includes('✓'))) = false
expect page 1 js [...document.querySelectorAll('.bp_stats_replay, .bp_stats_replay *')].some(e=>{if(e.closest('code,pre'))return false;const c=getComputedStyle(e);return [c.backgroundColor,c.borderLeftColor,c.color].some(v=>{const m=v.match(/[\d.]+/g).map(Number);return (m[3]===undefined||m[3]>0)&&m[1]>m[0]+25&&m[1]>m[2]+25})}) = false
# the band in view for the picture
web 1 eval (document.querySelector('.bp_stats_replay').scrollIntoView({block:'start'}),'band')
expect 5000 page 1 js (()=>{const r=document.querySelector('.bp_stats_replay_summary').getBoundingClientRect();return r.top>=0&&r.bottom<=innerHeight})() = true
shot replay_sourcechanged_stats.png
quit
FLOW
          echo "app-flows: replay $st: generator $gen"
          GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run web_replay "$w/work" "IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_BLUEPRINT_GENERATOR=$w/gen-edit.sh IDEIL_AUTOBP=$w/autobp" "$w/proj" && rm -rf "$w" "$w.run"
          continue
        fi
        if [ $st = importchanged ]; then
          # the library lemma the solution uses turned into sorry after the build, and not built again (IDEiL builds
          # only the challenge, which does not import it): the compiled solution no longer says what the sources say,
          # so the headline is not compared and names the module, every node is ◌ (Demo.Basic changed, the solution
          # imports it), and nothing on the site or in IDEiL's tabs, gutter or status line is a positive mark; the
          # build message and the band "Kernel replay" say the replay's acceptance is the compiled build's, not the
          # sources' (the band not green, no ✓)
          sed -i '' 's/double n = n + n := Nat.two_mul n$/double n = n + n := by sorry/' "$w/proj/Demo/Basic.lean"
          grep -q ':= by sorry$' "$w/proj/Demo/Basic.lean" || { echo "app-flows: FAIL (replay importchanged: the edit was not made)"; fail=1; continue; }
          cat > "$w/work/web_replay.txt" <<'FLOW'
resize 1440 900 pt
wait 1500
menu Blueprint Open
expect 240000 webtabs ~ 1 http://127.0.0.1:
expect 20000 message ~ kernel replay: both checkers accepted the compiled build (
expect message ~ , not the sources: they changed since that build
expect message !~ accepted by both checkers
expect 20000 page 1 js document.querySelectorAll('#toc a[href*="Project-Stats"]').length>0 = true
web 1 eval (location.href=new URL('Project-Stats/',document.baseURI).href,'stats')
expect 20000 page 1 count .bp_project_stats = 1
expect page 1 text .bp_stats_headline_unavailable ~ Not compared: a module the proof uses changed since the build (Demo.Basic in Demo/Basic.lean); build it again after an edit.
expect page 1 attr data-bp-verdict .bp_stats_theorem = not-compared
expect page 1 js [...document.querySelectorAll('.bp_stats_verdict')].some(e=>/statement proved/i.test(e.textContent)||getComputedStyle(e,'::before').content.includes('✓')) = false
expect page 1 js document.querySelector('.bp_project_stats').textContent.includes('source changed since the build, in its module or a project module it imports') = true
expect page 1 js [...document.querySelectorAll('.bp_project_stats *')].some(e=>{if(e.closest('code,pre'))return false;const c=getComputedStyle(e);return [c.backgroundColor,c.borderLeftColor,c.color].some(v=>{const m=v.match(/[\d.]+/g).map(Number);return (m[3]===undefined||m[3]>0)&&m[1]>m[0]+25&&m[1]>m[2]+25})}) = false
expect page 1 js document.querySelector('#toc').textContent.includes('✓') = false
expect page 1 attr data-bp-replay .bp_stats_replay_summary = changed
expect page 1 attr data-bp-replay-sources .bp_stats_replay_summary = changed
expect page 1 js document.querySelector('.bp_stats_replay_summary').textContent.trim().startsWith('Accepted for the compiled build, not for the sources shown: con-leche and con-ron') = true
expect page 1 js document.querySelector('.bp_stats_replay_summary').textContent.includes('The sources changed since that build (Demo.Basic in Demo/Basic.lean); build it again after an edit.') = true
expect page 1 js document.querySelectorAll('.bp_stats_replay .bp_stats_replay_accepted, .bp_stats_replay .bp_replay_accepted, .bp_stats_replay[data-bp-replay-scope="accepted"], .bp_stats_replay [data-bp-replay-scope="accepted"]').length = 0
expect page 1 js getComputedStyle(document.querySelector('.bp_stats_replay_summary'),'::before').content.includes('◌') = true
expect page 1 js [...document.querySelectorAll('.bp_stats_replay, .bp_stats_replay *')].some(e=>getComputedStyle(e,'::before').content.includes('✓')||[...e.childNodes].some(n=>n.nodeType===3&&n.textContent.includes('✓'))) = false
expect page 1 js [...document.querySelectorAll('.bp_stats_replay, .bp_stats_replay *')].some(e=>{if(e.closest('code,pre'))return false;const c=getComputedStyle(e);return [c.backgroundColor,c.borderLeftColor,c.color].some(v=>{const m=v.match(/[\d.]+/g).map(Number);return (m[3]===undefined||m[3]>0)&&m[1]>m[0]+25&&m[1]>m[2]+25})}) = false
expect chrome !~ ✓
expect chrome !~ proved
shot replay_importchanged_stats.png
web 1 eval (location.href=new URL('Comparator___Main___Solution/',document.baseURI).href,'solution')
expect 20000 page 1 url ~ Comparator___Main___Solution
expect 20000 page 1 js document.querySelectorAll('.bp_code_status_symbol').length>0&&[...document.querySelectorAll('.bp_code_status_symbol')].every(e=>e.textContent.includes('◌')) = true
expect page 1 js document.querySelectorAll('[class*="bp_code_link_status_"]').length>0&&[...document.querySelectorAll('[class*="bp_code_link_status_"]')].every(e=>e.classList.contains('bp_code_link_status_changed')) = true
expect page 1 js document.body.innerHTML.includes('imports Demo.Basic in Demo/Basic.lean, which changed since the build') = true
shot replay_importchanged_chapter.png
web 1 eval (location.href=new URL('Dependency-Graph/',document.baseURI).href,'graph')
expect 60000 page 1 js document.querySelectorAll('.bp_graph_canvas > svg g.node').length>0 = true
expect page 1 js [...document.querySelectorAll('.bp_graph_canvas > svg g.node')].every(n=>n.classList.contains('bp_graph_status_source_changed')&&!n.classList.contains('bp_replay_accepted')&&!(n.getAttribute('aria-label')||'').includes('✓')) = true
expect page 1 js [...document.querySelectorAll('.bp_graph_canvas > svg g.node')].some(g=>{const c=getComputedStyle(g.querySelector('ellipse,polygon,path'));return [c.fill,c.stroke].some(v=>{const m=v.match(/\d+/g).map(Number);return m[1]>m[0]+25&&m[1]>m[2]+25})}) = false
shot replay_importchanged_graph.png
key C-p
type Demo/Basic.lean
expect 10000 picksel ~ Basic.lean
key Enter
expect 20000 tab = Basic.lean
expect marks = none
expect chrome !~ ✓
expect chrome !~ proved
shot replay_importchanged_editor.png
quit
FLOW
          echo "app-flows: replay $st: generator $gen"
          GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run web_replay "$w/work" "IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_BLUEPRINT_GENERATOR=$gen IDEIL_AUTOBP=$w/autobp" "$w/proj" && rm -rf "$w" "$w.run"
          continue
        fi
        if [ $st = notheorem ]; then
          # a judged name the challenge declares as a definition breaks the generator's rule C3: the
          # generation is refused before anything is built, the message line names the rule, no site
          # opens and nothing anywhere says proved
          cat > "$w/work/web_replay.txt" <<'FLOW'
resize 1440 900 pt
wait 1500
menu Blueprint Open
expect 240000 message ~ do not follow the layout
expect message ~ rule C3 (judged theorems declared)
expect webtabs =
expect chrome !~ proved
shot replay_notheorem_refused.png
quit
FLOW
          echo "app-flows: replay $st: generator $gen"
          if GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run web_replay "$w/work" "IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_BLUEPRINT_GENERATOR=$gen IDEIL_AUTOBP=$w/autobp" "$w/proj"; then
            if ls "$w"/autobp/*/site/html-multi/index.html >/dev/null 2>&1; then
              echo "app-flows: FAIL (replay notheorem: a site was generated for a refused layout)"; fail=1
            else rm -rf "$w" "$w.run"; fi
          fi
          continue
        fi
        [ -n "$site" ] || site="$rp"
        python3 -I - tests/gui/web_replay.txt "$w/work/web_replay.txt" "$st" "$v" "$words" "$note" "$rp" "$sum" "$sym" "$rejected" "$card" "$culprit" "$why" "$site" "$leche" "$ron" "$uniform" "$mixed" <<'PY'
import sys
"""Fill in the replay flow's template: the state's name, its verdict, words and marks."""
(tpl, out, name, verdict, words, note, replay, summary, symbol, rejected, card, culprit, why, site, leche, ron,
 uniform, mixed) = sys.argv[1:19]
keep = {"#PROVED ": verdict == "proved", "#NOTPROVED ": verdict != "proved", "#REJECTED ": rejected == "1",
        "#CARD ": card == "1", "#NOCARD ": card != "1", "#NOTPROVEDCARD ": verdict != "proved" and card == "1",
        "#NOTE ": note != "-", "#SITEOK ": site == "accepted", "#SITENOTOK ": site != "accepted",
        "#LECHE ": leche != "-", "#RON ": ron != "-", "#UNIFORM ": uniform == "1", "#MIXED ": mixed == "1"}
kept = []
for line in open(tpl, encoding="utf-8").read().splitlines():
    while line is not None:  # a line may carry more than one tag
        tag = next((t for t in keep if line.startswith(t)), None)
        if tag is None:
            break
        line = line[len(tag):] if keep[tag] else None
    if line is None:
        continue
    for k, v in (("@NAME@", name), ("@VERDICT@", verdict), ("@WORDS@", words), ("@NOTE@", note),
                 ("@REPLAY@", replay), ("@SUMMARY@", summary), ("@SYMBOL@", symbol), ("@CULPRIT@", culprit),
                 ("@WHY@", why), ("@SITE@", site), ("@LECHE@", leche), ("@RON@", ron)):
        line = line.replace(k, v)
    kept.append(line)
open(out, "w", encoding="utf-8").write("\n".join(kept) + "\n")
PY
        echo "app-flows: replay $st: generator $gen"
        ok=1
        GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run web_replay "$w/work" "IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_BLUEPRINT_GENERATOR=$gen IDEIL_AUTOBP=$w/autobp $extra" "$w/proj" || ok=0
        # generating a site writes nothing into the project: the replay's record stays with the site
        if [ -n "$(find "$w/proj" -name '*kernel-replay*.json' -not -path '*/packages/*' 2>/dev/null | head -1)" ]; then
          echo "app-flows: FAIL (replay $st: the replay's record was written into the project)"; fail=1; ok=0; fi
        if [ $st = proved ] && ! ls "$w"/autobp/*/kernel-replay-checkers.json >/dev/null 2>&1; then
          echo "app-flows: FAIL (replay proved: no record of the replay beside the site)"; fail=1; ok=0; fi
        # nothing is recorded as accepted by both checkers unless the project toolchain's two accepted
        case $st in rejectone|disagreed|declined|noanswer|misnamed|checkervar|nocheckers)
          if ls "$w"/autobp/*/kernel-replay-checkers.json >/dev/null 2>&1; then
            echo "app-flows: FAIL (replay $st: an acceptance was recorded without both checkers' own)"; fail=1; ok=0; fi ;;
        esac
        [ $ok = 1 ] && rm -rf "$w" "$w.run"
      done ;;
    challenges)  # two Comparator challenges in one project, one verdict each, generated by the product's engine
      # (`ideil-engine --code-site`, in the app's layout with this checkout's generator) with the toolchain's real
      # con-leche and con-ron: a copy of tests/fixtures/replay-states with `Comparator/Main/` (sound) and a second
      # challenge, sound (`Comparator/Second/`, namespace Snd) or forged (`Comparator/Forged/`, the fixture's
      # `second/`). States: both sound (both proved); one forged (the build rejected: nothing proved); the second
      # not built, sound or forged (its band not compared, the other as before); the second's statement edited
      # after the build, sound or forged (IDEiL builds it again: its statement differs); the forged solution beside
      # a harmless compiled file of its module name in a dependency's build folder (no verdict at all). Each band's
      # verdicts are read from the elements of the Project Stats page, the Comparator page and the challenge's own
      # page, which must agree, and match the state's; no element anywhere says "proved" of a challenge whose
      # band is not proved; the build message names a challenge that was not built. APP_FLOWS_CHALLENGES_STATES:
      # the states to run (default all). The site is kept in the flow's folder for the comparator flow.
      tc="$(sed 's|/|--|; s|:|---|' lean-toolchain)"
      tcbin="${ELAN_HOME:-$HOME/.elan}/toolchains/$tc/bin"
      if [ ! -f generator/.lake/build/lib/libideil_vbp.dylib ]; then
        echo "app-flows: challenges SKIP (no generator/.lake/build/lib/libideil_vbp.dylib)"; continue; fi
      if [ ! -x "$tcbin/con-leche" ] || [ ! -x "$tcbin/con-ron" ]; then
        echo "app-flows: challenges SKIP (the toolchain $tc ships no con-leche or con-ron)"; continue; fi
      for st in ${APP_FLOWS_CHALLENGES_STATES:-sound forged notbuilt forgednotbuilt edited forgededited namesake}; do
        w="$(mktemp -d /tmp/ideil-app-challenges.XXXXXX)"; w="$(cd "$w" && pwd -P)"
        cp -R tests/fixtures/replay-states "$w/proj"; cp lean-toolchain "$w/proj/lean-toolchain"
        cm="$w/proj/Comparator"
        case $st in
          sound|notbuilt|edited) two=Second; mkdir -p "$cm/Second"
            for f in Challenge.lean Solution.lean comparator.json; do
              sed 's/namespace Cmp/namespace Snd/; s/end Cmp/end Snd/; s/Cmp\./Snd./g; s/Comparator\.Main\./Comparator.Second./g' \
                "$cm/Main/$f" > "$cm/Second/$f"; done ;;
          *) two=Forged; mkdir -p "$cm/Forged"; cp "$w/proj/second/"* "$cm/Forged/" ;;
        esac
        if [ $st = namesake ]; then  # the dependency with a harmless compiled file of the forged solution's module name
          cp -R "$w/proj/namesake/dep" "$w/depsrc"; cp lean-toolchain "$w/depsrc/lean-toolchain"
          mkdir -p "$w/depsrc/.lake/build/lib/lean/Comparator/Forged" "$w/benign/Comparator/Forged"
          sed 's/namespace Cmp/namespace Fgd/; s/end Cmp/end Fgd/' "$w/proj/namesake/Benign.lean" > "$w/benign/Comparator/Forged/Solution.lean"
          ( cd "$w/benign" && "$tcbin/lean" Comparator/Forged/Solution.lean -o "$w/depsrc/.lake/build/lib/lean/Comparator/Forged/Solution.olean" ) >"$w/benign.log" 2>&1
          ( cd "$w/depsrc" && git init -q -b main . && git add -A -f &&
            git -c user.name=fixture -c user.email=fixture@example.invalid commit -q -m dependency ) >"$w/dep.log" 2>&1
          printf '\n[[require]]\nname = "dep"\ngit = "%s"\nrev = "main"\n' "$w/depsrc" >> "$w/proj/lakefile.toml"
          sed -i '' 's/^import Lean$/import Lean\nimport Filler/' "$cm/Forged/Solution.lean"
        fi
        rm -rf "$w/proj/forged" "$w/proj/dependency" "$w/proj/namesake" "$w/proj/mixed" "$w/proj/notheorem" "$w/proj/second" "$w/proj/imported"
        ( cd "$w/proj" && GIT_ALLOW_PROTOCOL=file "$tcbin/lake" build >"$w/build.log" 2>&1 ) || true
        if [ ! -f "$w/proj/.lake/build/lib/lean/Comparator/$two/Solution.olean" ]; then
          echo "app-flows: FAIL (challenges $st: the fixture did not build; $w/build.log)"; fail=1; continue; fi
        # after the build: the second challenge broken, or its statement edited (IDEiL builds it again)
        case $st in
          notbuilt|forgednotbuilt) sed -i '' 's/^theorem \(.*\) :/theorem \1 : = :/' "$cm/$two/Challenge.lean" ;;
          edited) sed -i '' 's/∃ k, double n = 2 \* k/∃ k, double n = k + k/' "$cm/$two/Challenge.lean" ;;
          forgededited) sed -i '' 's/double n = 2 \* n + 1/double n = 2 * n + 3/' "$cm/$two/Challenge.lean" ;;
        esac
        # the expected verdict of each band: main, then the second (none: not compared)
        case $st in
          sound) want="proved proved" ;;
          forged|namesake) want="rejected rejected" ;;
          notbuilt) want="proved none" ;;
          forgednotbuilt) want="rejected none" ;;
          edited) want="proved differs" ;;
          forgededited) want="rejected differs" ;;
        esac
        [ $st = namesake ] && want="none none"
        a="$w/app"; mkdir -p "$a/bin" "$a/lib" "$w/ehome"
        for f in ideil-engine ideil-engine-rt; do cp -c -p ".lake/build/bin/$f" "$a/bin/$f"; done
        cp -c -p generator/.lake/build/lib/libideil_vbp.dylib .lake/build/lib/libideil_engine.dylib "$a/lib/" 2>/dev/null
        printf '%s\n' "$w/proj" > "$w/ehome/trust"  # the product's own trust record
        env -u IDEIL_TRUST HOME="$w/ehome" IDEIL_HOME="$w/ehome" IDEIL_AUTOBP="$w/autobp" \
          "$a/bin/ideil-engine" --code-site "$w/proj" >"$w/gen.log" 2>&1
        site="$(dirname "$(ls "$w"/autobp/*/site/html-multi/index.html 2>/dev/null | head -1)")"
        if python3 -I - "$site" "$two" "$want" "$st" "$w/gen.log" <<'PY'
import html.parser, os, sys
"""Read every challenge band's verdicts from the elements of the three kinds of page and compare them."""
site, two, want, state, log = sys.argv[1:6]
want = dict(zip(("Main", two), want.split()))
class Bands(html.parser.HTMLParser):
    """The verdict of each card (`data-bp-verdict`) inside each element with `data-bp-challenge`, and every
    start tag's attributes (for the check that no element says proved where nothing is)."""
    def __init__(self):
        super().__init__(); self.stack = []; self.bands = {}; self.tags = []
    def handle_starttag(self, tag, attrs):
        a = dict(attrs); self.tags.append(a)
        ch = a.get("data-bp-challenge") or (self.stack[-1] if self.stack else None)
        self.stack.append(ch)
        if ch and "data-bp-verdict" in a and "bp_stats_theorem" in (a.get("class") or "").split():
            self.bands.setdefault(ch, []).append(a["data-bp-verdict"])
        if ch and "bp_stats_headline_unavailable" in (a.get("class") or "").split():
            self.bands.setdefault(ch, []).append("none")
    def handle_endtag(self, tag):
        if self.stack: self.stack.pop()
def read(rel):
    p = os.path.join(site, rel)
    if not os.path.isfile(p): return None
    b = Bands(); b.feed(open(p, encoding="utf-8").read()); return b
problems = []
pages = {"Project Stats": read("Project-Stats/index.html")}
for name in want: pages[f"the page of {name}"] = read(f"Comparator/{name}/index.html")
for what, b in pages.items():
    if b is None: problems.append(f"no {what}"); continue
    for name, v in want.items():
        if what.startswith("the page of") and not what.endswith(name): continue
        got = sorted(set(b.bands.get(name, [])))
        if got != [v]: problems.append(f"{what}: {name} reads {got}, the state wants {v}")
    # no element says proved of a band that is not proved
    for name, v in want.items():
        if v != "proved" and "proved" in b.bands.get(name, []): problems.append(f"{what}: {name} said proved")
idx = os.path.join(site, "Comparator/index.html")
text = open(idx, encoding="utf-8").read() if os.path.isfile(idx) else ""
if not text: problems.append("no Comparator page")
for name, v in want.items():
    if f'Comparator/{name}/' not in text.replace("./", "") and f'{name}/' not in text: problems.append(f"the Comparator page has no link to {name}")
if all(v != "proved" for v in want.values()) and "Lean statement proved" in text:
    problems.append("the Comparator page says Lean statement proved")
msg = open(log, encoding="utf-8").read()
if state in ("notbuilt", "forgednotbuilt") and f"not built, so not compared on its band: Comparator.{two}.Challenge" not in msg:
    problems.append("the build message does not name the challenge that was not built")
for p in problems: print(f"challenges {state}: {p}")
sys.exit(1 if problems else 0)
PY
        then summary="$summary challenges-$st:ok"
          if [ $st = sound ]; then rm -rf "$out/challenges-site"; mkdir -p "$out"; cp -c -R "$w" "$out/challenges-site"; fi
          rm -rf "$w" "$w.run"
        else echo "app-flows: FAIL (challenges $st: the verdicts are not the state's; $w/gen.log)"; fail=1; fi
      done ;;
    comparator)  # the Comparator pages of a blueprint site (WebKit): the index, a challenge's page with both files in
      # full and its configuration, the same verdict in the same words as the Project Stats page's band, its links
      # inside the web view, nothing loaded from outside, the content policy refusing nothing (web_comparator). On the
      # Rokicki copy's written blueprint (APP_FLOWS_COMPARATOR_PROJECT, default /tmp/rok6; its site copied by
      # tests/gui/site-copy.sh, fresh, trusted, the policy recorder put first in each page's head as for figures)
      # and on the two-challenge project of the challenges flow with a forged second challenge, its site generated
      # from the code by IDEIL_BLUEPRINT_GENERATOR (default flow_vbp): each challenge's page read in turn.
      pj="${APP_FLOWS_COMPARATOR_PROJECT:-/tmp/rok6}"
      fill() {  # fill <out> <name> <open> <challenge> <theorem> <verdict> <words> <policy>
        python3 -I - tests/gui/web_comparator.txt "$@" <<'PY'
import sys
"""Fill in the comparator flow's template."""
tpl, out, name, opn, chal, thm, verdict, words, policy = sys.argv[1:10]
kept = []
for line in open(tpl, encoding="utf-8").read().splitlines():
    if line.startswith("#POLICY "):
        if policy != "1": continue
        line = line[len("#POLICY "):]
    elif line.startswith("#"):
        kept.append(line)
        continue
    for k, v in (("@NAME@", name), ("@OPEN@", opn), ("@CHAL@", chal), ("@THEOREM_SHORT@", thm.split(".")[-1]),
                 ("@THEOREM@", thm), ("@VERDICT@", verdict), ("@WORDS@", words)):
        line = line.replace(k, v)
    kept.append(line)
open(out, "w", encoding="utf-8").write("\n".join(kept) + "\n")
PY
      }
      if [ ! -f "$pj/_out/site/html-multi/Comparator/Main/index.html" ]; then
        echo "app-flows: comparator SKIP (no Comparator page of a challenge Main in $pj/_out/site)"
      else
        w="$(mktemp -d /tmp/ideil-app-comparator.XXXXXX)"; w="$(cd "$w" && pwd -P)"
        bash tests/gui/site-copy.sh "$pj" "$w"
        bash tests/fixtures/blueprint/mkproj.sh "$w/fake" >/dev/null  # a fake toolchain, as for noper
        python3 -I - "$w/proj/_out/site/html-multi" <<'PY'
import pathlib, sys
"""Put the content policy's refusal recorder first in the head of every page of the copied site."""
rec = ("<script>window.__probePolicy=[];document.addEventListener('securitypolicyviolation',"
       "function(e){window.__probePolicy.push(e.effectiveDirective+' '+e.blockedURI)});</script>")
for p in pathlib.Path(sys.argv[1]).rglob("*.html"):
    s = p.read_text(encoding="utf-8")
    i = s.find("<head>")
    if i >= 0:
        p.write_text(s[:i + 6] + rec + s[i + 6:], encoding="utf-8")
PY
        touch "$w/proj/_out/site/html-multi/-verso-data/blueprint-manifest.json"
        thm="$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["theorem_names"][0])' "$pj/Comparator/Main/comparator.json")"
        mkdir -p "$w/work"
        fill "$w/work/web_comparator.txt" rokicki "menu Blueprint Open" Main "$thm" proved "Lean statement proved" 1
        run web_comparator "$w/work" "IDEIL_ENGINE=off ELAN_HOME=$w/fake/elan IDEIL_TRUST=$w/trust" "$w/proj" && rm -rf "$w" "$w.run"
      fi
      gen="${IDEIL_BLUEPRINT_GENERATOR:-$(flow_vbp)}"
      tc="$(sed 's|/|--|; s|:|---|' lean-toolchain)"; tcbin="${ELAN_HOME:-$HOME/.elan}/toolchains/$tc/bin"
      if [ ! -x "$gen" ]; then echo "app-flows: comparator (two challenges) SKIP (no generator $gen)"; continue; fi
      w="$(mktemp -d /tmp/ideil-app-comparator2.XXXXXX)"; w="$(cd "$w" && pwd -P)"
      cp -R tests/fixtures/replay-states "$w/proj"; cp lean-toolchain "$w/proj/lean-toolchain"
      mkdir -p "$w/proj/Comparator/Forged"; cp "$w/proj/second/"* "$w/proj/Comparator/Forged/"
      rm -rf "$w/proj/forged" "$w/proj/dependency" "$w/proj/namesake" "$w/proj/mixed" "$w/proj/notheorem" "$w/proj/second" "$w/proj/imported"
      ( cd "$w/proj" && "$tcbin/lake" build >"$w/build.log" 2>&1 ) || true
      printf '%s\n' "$w/proj" > "$w/trust"
      open='key s-S-p
type Blueprint: Open Site Generated from Code
key Enter'
      ok=1
      for c in Main:Cmp.double_even Forged:Fgd.double_odd; do
        mkdir -p "$w/work-${c%%:*}"
        fill "$w/work-${c%%:*}/web_comparator.txt" "two_${c%%:*}" "$open" "${c%%:*}" "${c#*:}" rejected \
          "Not accepted: a kernel checker rejected this build" 0
        GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run web_comparator "$w/work-${c%%:*}" \
          "IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_BLUEPRINT_GENERATOR=$gen IDEIL_AUTOBP=$w/autobp" "$w/proj" || ok=0
      done
      [ "${ok:-1}" = 1 ] && rm -rf "$w" "$w.run" ;;
    stats)  # the Project Stats page on the real sites (WebKit): from the site's left bar, the project's numbers, the
      # headline card (Rokicki's challenge) or the hint (no challenge), light and dark, the Summary link; the copy is
      # trusted (IDEIL_TRUST). APP_FLOWS_STATS_PROJECTS (default /tmp/rok6 /tmp/noper6)
      for pj in ${APP_FLOWS_STATS_PROJECTS:-/tmp/rok6 /tmp/noper6}; do
        nm="$(basename "$pj")"
        if [ ! -f "$pj/_out/site/html-multi/Project-Stats/index.html" ]; then
          echo "app-flows: stats $nm SKIP (no Project Stats page in $pj/_out/site)"; continue; fi
        w="$(mktemp -d /tmp/ideil-app-stats.XXXXXX)"; w="$(cd "$w" && pwd -P)"
        bash tests/gui/site-copy.sh "$pj" "$w"  # the site taken as built from its sources; $w/trust
        bash tests/fixtures/blueprint/mkproj.sh "$w/fake" >/dev/null  # a fake toolchain, as for noper
        mkdir -p "$w/work"
        # the counts the page must show, for the projects whose numbers are known
        case "$nm" in
          rok6*) numbers="58 nodes|28|6,893|95" ;;
          noper5*) numbers="69 nodes|165|13,616|876" ;;
          *) numbers="" ;;
        esac
        # the headline's theorem: the first judged theorem of the project's one challenge (Comparator/<Name>/)
        theorem="$(python3 -I -c 'import glob,json,sys
fs = sorted(glob.glob(sys.argv[1] + "/Comparator/*/comparator.json"))
print(json.load(open(fs[0]))["theorem_names"][0] if len(fs) == 1 else "")' "$pj" 2>/dev/null)"
        python3 -I - tests/gui/web_stats.txt "$w/work/web_stats.txt" "$nm" "$theorem" "$numbers" <<'PY'
import sys
"""Fill in the stats flow's template: the shots' name, the headline or no-headline lines, the counts."""
tpl, out, name, theorem, numbers = sys.argv[1:6]
nums = dict(zip(("@NODES@", "@FILES@", "@LINES@", "@DECLS@"), numbers.split("|"))) if numbers else {}
kept = []
for line in open(tpl, encoding="utf-8").read().splitlines():
    for tag, keep in (("#HEADLINE ", bool(theorem)), ("#NOHEADLINE ", not theorem), ("#NUMBERS ", bool(nums))):
        if line.startswith(tag):
            line = line[len(tag):] if keep else None
            break
    if line is None:
        continue
    for k, v in list(nums.items()) + [("@THEOREM@", theorem), ("@NAME@", name)]:
        line = line.replace(k, v)
    kept.append(line)
open(out, "w", encoding="utf-8").write("\n".join(kept) + "\n")
PY
        echo "app-flows: stats $nm: headline ${theorem:-none}"
        run web_stats "$w/work" "IDEIL_ENGINE=off ELAN_HOME=$w/fake/elan IDEIL_TRUST=$w/trust" "$w/proj" && rm -rf "$w" "$w.run"
      done ;;
    sitemarks)  # whose rules a served written blueprint's marks follow, in IDEiL's slim row (WebKit): a copy of a site
      # the fork built (its Project Stats page of the shipped generator's schema 11: no frame line), the same site
      # with the page's schema made 8 (the earlier generator: the line, with that reason), and without the page (the
      # line: no record). APP_FLOWS_SITEMARKS_PROJECT (default /tmp/rok6) must hold a site with a schema-11 page.
      pj="${APP_FLOWS_SITEMARKS_PROJECT:-/tmp/rok6}"
      if ! grep -q 'data-bp-schema-version="11"' "$pj/_out/site/html-multi/Project-Stats/index.html" 2>/dev/null; then
        echo "app-flows: sitemarks SKIP (no Project Stats page of schema 11 in $pj/_out/site)"; continue; fi
      for st in fork oldschema nostats; do
        w="$(mktemp -d /tmp/ideil-app-sitemarks.XXXXXX)"; w="$(cd "$w" && pwd -P)"
        bash tests/gui/site-copy.sh "$pj" "$w"  # the site taken as built from its sources; $w/trust
        bash tests/fixtures/blueprint/mkproj.sh "$w/fake" >/dev/null  # a fake toolchain, as for noper
        page="$w/proj/_out/site/html-multi/Project-Stats/index.html"
        case "$st" in
          fork) why="" ;;
          oldschema) sed -i '' 's/data-bp-schema-version="11"/data-bp-schema-version="8"/' "$page"
            why="its Project Stats page has schema 8, not 11" ;;
          nostats) rm -rf "$(dirname "$page")"; why="it has no Project Stats page" ;;
        esac
        # (the site's stamp touched again: the edit leaves the site newer than its inputs)
        touch "$w/proj/_out/site/html-multi/-verso-data/blueprint-manifest.json" 2>/dev/null || true
        mkdir -p "$w/work"
        python3 -I - tests/gui/web_sitemarks.txt "$w/work/web_sitemarks.txt" "$st" "$why" <<'PY'
import sys
"""Fill in the sitemarks flow's template: the state's name and, for a site with the frame line, its reason."""
tpl, out, name, why = sys.argv[1:5]
kept = []
for line in open(tpl, encoding="utf-8").read().splitlines():
    for tag, keep in (("#LINE ", bool(why)), ("#NOLINE ", not why)):
        if line.startswith(tag):
            line = line[len(tag):] if keep else None
            break
    if line is None:
        continue
    kept.append(line.replace("@WHY@", why).replace("@NAME@", name))
open(out, "w", encoding="utf-8").write("\n".join(kept) + "\n")
PY
        echo "app-flows: sitemarks $st"
        run web_sitemarks "$w/work" "IDEIL_ENGINE=off ELAN_HOME=$w/fake/elan IDEIL_TRUST=$w/trust" "$w/proj" && rm -rf "$w" "$w.run"
      done ;;
    codesite)  # the blueprint site generated from a project's build (WebKit): generated, served and opened, the graph
      # drawn when the site was generated, a node view with Lean alone, its editor link and back, the probe's ego view and its
      # hop count, the search box finding the probe, a hover in its source excerpt; then the graph's drawings
      # (web_graph_drawing: the first drawing with no script run, the keys' pan and zoom, a neighbourhood by its
      # address; on PrimeNumberTheoremAnd the notice for a neighbourhood the site did not draw and `#node=` from the
      # group view the page starts on); on the Rokicki copy an edit and a Lake build make it
      # stale, regenerate it and reload the page, and a saved edit of its Comparator challenge turns the headline's
      # verdict to differs without a build; a declaration's informal statement (from the Verso blueprint's
      # manifest, the leanblueprint TeX, an attribute's docstring) beside its Lean side with its formulas typeset;
      # a restricted folder gets the trust prompt and no site. Each project
      # is an APFS clone of a built one, trusted (IDEIL_TRUST); `stmt` is a copy of tests/fixtures/codesite-stmt
      # built here; the generator is IDEIL_BLUEPRINT_GENERATOR (default
      # this checkout's `vbp` at the generator's pins, flow_vbp, else the clone's own VersoBlueprint build). APP_FLOWS_CODESITE_PROJECTS (default /tmp/rok6
      # /tmp/noper6 /tmp/pnt8 stmt; the Noperthedron and PrimeNumberTheoremAnd copies on Lean 4.36.0, skipped when absent)
      for pj in ${APP_FLOWS_CODESITE_PROJECTS:-/tmp/rok6 /tmp/noper6 /tmp/pnt8 stmt}; do
        nm="$(basename "$pj")"
        w="$(mktemp -d /tmp/ideil-app-codesite.XXXXXX)"; w="$(cd "$w" && pwd -P)"
        if [ "$pj" = stmt ]; then
          # the statements fixture, built with IDEiL's toolchain's own Lake
          cp -R tests/fixtures/codesite-stmt "$w/proj"; cp lean-toolchain "$w/proj/lean-toolchain"
          tc="$(sed 's|/|--|; s|:|---|' lean-toolchain)"
          ( cd "$w/proj" && "${ELAN_HOME:-$HOME/.elan}/toolchains/$tc/bin/lake" build >/dev/null 2>&1 ) || true
        else
          if [ ! -d "$pj/.lake/build/lib/lean" ]; then echo "app-flows: codesite $nm SKIP (not built: $pj)"; rm -rf "$w" "$w.run"; continue; fi
          cp -c -R "$pj" "$w/proj"
        fi
        if [ ! -d "$w/proj/.lake/build/lib/lean" ]; then echo "app-flows: FAIL (codesite $nm: not built)"; fail=1; continue; fi
        mkdir -p "$w/work" "$w/work-r"; printf '%s\n' "$w/proj" > "$w/trust"; : > "$w/trust-empty"
        gen="${IDEIL_BLUEPRINT_GENERATOR:-}"
        for g in "$(flow_vbp)" "$w/proj/.lake/packages/VersoBlueprint/.lake/build/bin/vbp"; do
          [ -z "$gen" ] && [ -x "$g" ] && "$g" code-site --help >/dev/null 2>&1 && gen="$g"; done
        if [ -z "$gen" ]; then echo "app-flows: codesite $nm SKIP (no vbp with code-site)"; rm -rf "$w" "$w.run"; continue; fi
        # the probe declaration: a public theorem of a known module, else of the first module that has one
        # (layout: its node view, `both` when it has an informal statement); snode: one with a statement
        case "$nm" in
          rok6*) node=RokickiConstant.tendsto_exp_re_of_exp_eq_LFunction; file=RokickiConstant/CharacterSums.lean
            layout=both; snode=RokickiConstant.tendsto_exp_re_of_exp_eq_LFunction ;;
          noper5*) node=Cayley.vIdx_surj; file=Noperthedron/Cayley/Soundness/Approx.lean
            layout=lean; snode=Cayley.cTab_err ;;
          pnt7*) node=Complex.hasDerivAt_ofReal; file=PrimeNumberTheoremAnd/Auxiliary.lean
            layout=lean; snode=first_fourier ;;
          stmt) node=StmtFix.plain_thm; file=StmtFix/Basic.lean; layout=lean; snode=StmtFix.tex_thm ;;
          *) echo "app-flows: codesite $nm SKIP (no probe declaration known)"; rm -rf "$w" "$w.run"; continue ;;
        esac
        if [ -f "$pj/BlueprintMain.lean" ] || grep -q '"VersoBlueprint"' "$pj/lake-manifest.json" 2>/dev/null; then
          open='key s-S-p
type Blueprint: Open Site Generated from Code
key Enter'
        else open='menu Blueprint Open'; fi
        fresh=0; case "$nm" in rok6*) fresh=1 ;; esac
        python3 -I - tests/gui/web_codesite.txt "$w/work/web_codesite.txt" "$nm" "$open" "$node" "$file" "$fresh" "$layout" "$snode" <<'PY'
import sys
"""Fill in the codesite flow's template: the shots' name, the open, the probes, the #FRESH lines."""
tpl, out, name, opn, node, file, fresh, layout, snode = sys.argv[1:10]
kept = []
for line in open(tpl, encoding="utf-8").read().splitlines():
    if line.startswith("#FRESH "):
        if fresh != "1":
            continue
        line = line[len("#FRESH "):]
    elif line.startswith("#"):
        kept.append(line)
        continue
    line = (line.replace("@OPEN@", opn).replace("@NAME@", name).replace("@NODE@", node)
                .replace("@FILE@", file).replace("@SHORT@", node.split(".")[-1])
                .replace("@LAYOUT@", layout).replace("@SNODE@", snode))
    kept.append(line)
open(out, "w", encoding="utf-8").write("\n".join(kept) + "\n")
PY
        echo "app-flows: codesite $nm: probe $node, generator $gen"
        env_="IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_BLUEPRINT_GENERATOR=$gen IDEIL_AUTOBP=$w/autobp"
        ok=1
        GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-1800} run web_codesite "$w/work" "$env_" "$w/proj" || ok=0
        # the graph's drawings on the same generated site (fresh, so it is not generated again): the runner puts a
        # copy of the graph page without its script elements beside it
        gpage="$(find "$w/autobp" -path '*/site/html-multi/Dependency-Graph/index.html' 2>/dev/null | head -1)"
        if [ -z "$gpage" ]; then echo "app-flows: FAIL (codesite $nm: no generated graph page)"; fail=1; ok=0
        else
          python3 -I -c 'import re, sys
s = open(sys.argv[1], encoding="utf-8").read()
s = re.sub(r"<script\b[^>]*>.*?</script>", "", s, flags=re.S | re.I)
open(sys.argv[2], "w", encoding="utf-8").write(s)' "$gpage" "$(dirname "$gpage")/first-drawing.html"
          group=0; case "$nm" in pnt7*) group=1 ;; esac
          mkdir -p "$w/work-g"
          python3 -I - tests/gui/web_graph_drawing.txt "$w/work-g/web_graph_drawing.txt" "$nm" "$open" "$node" "$group" <<'PY'
import sys
"""Fill in the graph drawing flow's template: the shots' name, the open, the probe, the #GROUP lines."""
tpl, out, name, opn, node, group = sys.argv[1:7]
kept = []
for line in open(tpl, encoding="utf-8").read().splitlines():
    if line.startswith("#GROUP "):
        if group != "1":
            continue
        line = line[len("#GROUP "):]
    elif line.startswith("#"):
        kept.append(line)
        continue
    kept.append(line.replace("@OPEN@", opn).replace("@NAME@", name).replace("@NODE@", node))
open(out, "w", encoding="utf-8").write("\n".join(kept) + "\n")
PY
          run web_graph_drawing "$w/work-g" "$env_" "$w/proj" || ok=0
        fi
        if [ -n "$(find "$w/proj" -name 'code-site.json' -o -name 'site.json' -newer "$w/trust" 2>/dev/null | grep -v '/.lake/' | head -1)" ]; then
          echo "app-flows: FAIL (codesite $nm: data written into the project)"; fail=1; ok=0; fi
        case "$nm" in rok6*)
          run web_codesite_restricted "$w/work-r" "IDEIL_ENGINE=off IDEIL_TRUST=$w/trust-empty IDEIL_BLUEPRINT_GENERATOR=$gen IDEIL_AUTOBP=$w/autobp-r" "$w/proj" || ok=0
          [ -d "$w/autobp-r" ] && { echo "app-flows: FAIL (codesite restricted: the extraction ran)"; fail=1; ok=0; } ;;
        esac
        [ $ok = 1 ] && rm -rf "$w" "$w.run"
      done ;;
    scaffold)  # Blueprint: Create from Code in the app (it clones a real built project and builds a blueprint in it; SKIP
      # when the project is not built): an APFS clone of the Rokicki project (it has a blueprint/ folder),
      # trusted, with the data of its generated site made beforehand by `ideil-engine --code-site`; the palette command
      # asks for blueprint-2, Create writes it and opens its BlueprintMain.lean; with blueprint-2/ as the open folder
      # Blueprint: Build and Blueprint: Open build and show its site, whose chapter list and node pages are the project's; the project's own files are
      # unchanged (a hash of each, outside blueprint-2/ and .lake). APP_FLOWS_SCAFFOLD_PROJECT (default /tmp/rok6)
      pj="${APP_FLOWS_SCAFFOLD_PROJECT:-/tmp/rok6}"
      if [ ! -d "$pj/.lake/build/lib/lean" ] || [ ! -x .lake/build/bin/ideil-engine ]; then
        echo "app-flows: scaffold SKIP (not built: $pj, or ideil-engine)"; continue; fi
      w="$(mktemp -d /tmp/ideil-app-scaffold.XXXXXX)"; w="$(cd "$w" && pwd -P)"
      cp -c -R "$pj" "$w/proj"; mkdir -p "$w/work" "$w/work2" "$w/ehome"
      (cd "$w/proj" && pwd -P) > "$w/trust"; cp "$w/trust" "$w/ehome/trust"
      if [ -e "$w/proj/blueprint-2" ]; then echo "app-flows: scaffold SKIP ($pj has a blueprint-2/ already)"; rm -rf "$w" "$w.run"; continue; fi
      # the generated site's data (no generator is needed for it: the engine writes it and says so when it has none)
      env -u IDEIL_TRUST HOME="$w/ehome" IDEIL_HOME="$w/ehome" IDEIL_AUTOBP="$w/autobp" .lake/build/bin/ideil-engine \
        --code-site "$w/proj" >"$w/code-site.out" 2>&1
      data="$(ls "$w"/autobp/*/code-site.json 2>/dev/null | head -1)"
      if [ -z "$data" ]; then echo "app-flows: FAIL (scaffold: no site data; $w/code-site.out)"; fail=1; continue; fi
      # snap: the shasum of every file of the project outside .lake and blueprint-2/, sorted
      snap() { (cd "$w/proj" && find . \( -path ./.lake -o -path ./blueprint-2 \) -prune -o -type f -print | LC_ALL=C sort |
        while IFS= read -r f; do shasum "$f"; done); }
      snap >"$w/before.txt"
      python3 -I - tests/gui/web_scaffold_build.txt "$w/work2/web_scaffold_build.txt" "$data" <<'PY'
import json, sys
"""Fill in the scaffold flow's template: the first module of the data with declarations (not the Comparator's),
the folder of its page in the built site, one of its public declarations."""
tpl, out, data = sys.argv[1:4]
for m in json.load(open(data, encoding="utf-8"))["modules"]:
    ds = [d["name"] for d in m.get("declarations", []) if not d.get("isPrivate")]
    if ds and not m["module"].startswith("Comparator."):
        break
else:
    sys.exit("no module with declarations")
slug = m["module"].replace(".", "___")
text = open(tpl, encoding="utf-8").read()
open(out, "w", encoding="utf-8").write(
    text.replace("@CHAPTER@", m["module"]).replace("@SLUG@", slug).replace("@DECL@", ds[0]))
PY
      [ -s "$w/work2/web_scaffold_build.txt" ] || { echo "app-flows: FAIL (scaffold: no flow made)"; fail=1; continue; }
      ok=1; env_="IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_AUTOBP=$w/autobp IDEIL_BLUEPRINT_CACHE=$w/bpcache"
      # the project is the open folder: Create from Code asks, Create writes blueprint-2/
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-1800} run web_scaffold "$w/work" "$env_" "$w/proj" || ok=0
      # then blueprint-2/ is the open folder: Blueprint: Build and Blueprint: Open work on it
      if [ $ok = 1 ] && [ -f "$w/proj/blueprint-2/BlueprintMain.lean" ]; then
        GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-1800} run web_scaffold_build "$w/work2" "$env_" "$w/proj/blueprint-2" || ok=0
      else ok=0; echo "app-flows: FAIL (scaffold: blueprint-2/ was not written)"; fi
      snap >"$w/after.txt"
      if ! cmp -s "$w/before.txt" "$w/after.txt"; then
        echo "app-flows: FAIL (scaffold: the project's own files changed: $(diff "$w/before.txt" "$w/after.txt" | head -3 | tr '\n' ' '))"
        fail=1; ok=0; fi
      [ $ok = 1 ] && rm -rf "$w" "$w.run" ;;
    fresh)  # stale → banner → rebuild → reload of the changed page only, fresh → no build, force, rebuild on save, failure
      w="$(bpproj)"; sleep 1
      printf 'import A\ndef chapter := 9\n' > "$w/proj/blueprint/Chapter.lean"; echo 5 > "$w/proj/.sleep"
      echo Chapter-One/index.html > "$w/proj/.change"; echo index.html > "$w/proj/.change2"
      run blueprint_freshness "$w/proj" "$(bpenv "$w") IDEIL_FAKE_LAKE_LOG=$w/lake.log IDEIL_BLUEPRINT_TRACE=$w/trace.txt APP_FLOWS_LOG=$w/proj.run/gui.log" tests/fixtures/blueprint/A.lean && rm -rf "$w" "$w.run"
      stop_fakebp "$w" ;;
    infoview)  # the infoview checklist (embedded engine, ok.lean)
      w="$(mktemp -d /tmp/ideil-app-info.XXXXXX)"; run infoview_checklist "$w" "IDEIL_ENGINE=embedded" tests/fixtures/ok.lean && rm -rf "$w" "$w.run" ;;
    chrome)  # every chrome target by name with its effect
      w="$(mktemp -d /tmp/ideil-app-chrome.XXXXXX)"
      run chrome_targets "$w" "IDEIL_ENGINE=embedded IDEIL_INFOVIEW_AUTO=off" tests/fixtures/split/a.lean tests/fixtures/split/b.lean tests/fixtures/split/c.lean tests/fixtures/type_error.lean && rm -rf "$w" "$w.run" ;;
    fileicons)  # IDEiL's drawn file icons in the explorer: a folder with a file of every type
      w="$(mktemp -d /tmp/ideil-app-fileicons.XXXXXX)"; mkdir -p "$w/blueprint" "$w/tests" "$w/src"
      for f in lakefile.lean lake-manifest.json lean-toolchain README.md paper.tex refs.bib data.json cfg.toml \
          ci.yml pic.png notes.txt run.sh tool.py main.c main.h app.m index.html style.css app.js doc.pdf \
          pack.zip .gitignore LICENSE Makefile blueprint/Chapter.lean; do : > "$w/$f"; done
      mkdir -p "$w/in"; echo 'def a := 1' > "$w/in/a.lean"
      run file_icons "$w" "IDEIL_ENGINE=off" "$w/in/a.lean" && rm -rf "$w" "$w.run" ;;
    cad-view)  # the CAD view of a sample part: the sample in a trusted folder, the view opened from the View menu, the
      # CAD worker's picture and edges shown, current (the probe `cad`); the main engine off, the CAD worker its own;
      # a settings folder of its own (IDEIL_HOME), whose cache folder holds the worker's files
      w="$(mktemp -d /tmp/ideil-app-cad-view.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"  # gui-drive copies the sample into the folder
      rm -f "$out/cad_view.png" "$out/cad_view_slice.png" "$out/cad_view_edited.png"
      if run cad_view "$w/part" "IDEIL_ENGINE=off IDEIL_FAULT=cad-no-metal IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" samples/PlateWithHoles.lean; then
        cad_drawing_changed "$out/cad_view.png" "$out/cad_view_edited.png" 126 160 196 "$out/cad_view_slice.png" \
          "$out/cad_view_iso_preview.png" "$out/cad_view_iso.png" "$out/cad_view_top.png" || fail=1
        rm -rf "$w" "$w/part.run"
      fi ;;
    cad-pick|cad-pick-cpu)  # parts of the sample plate pointed at and selected, over the 3D pass and over the CPU's picture
      label=cad_pick
      if [ "$f" = cad-pick-cpu ]; then label=cad_pick_cpu; fi
      w="$(mktemp -d /tmp/ideil-app-cad-pick.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part" "$w/part.run"
      printf '%s\n' "$w/part" > "$w/trust"
      sed "s/shot cad_pick_/shot cad_pick_cpu_/" tests/gui/cad_pick.txt > "$w/part.run/cad_pick_cpu.txt"
      rm -f "$out/${label}_face.png" "$out/${label}_turned.png"
      cfg="IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home"
      if if [ "$f" = cad-pick-cpu ]; then run cad_pick_cpu "$w/part" "$cfg IDEIL_FAULT=cad-no-metal" samples/PlateWithHoles.lean
         else run cad_pick "$w/part" "$cfg" samples/PlateWithHoles.lean; fi; then
        # only the view's picture is compared
        python3 -I tests/gui/golden_cmp.py "tests/gui/golden/${label}_face.png" "$out/${label}_face.png" \
          "$out/${label}_face.diff.png" 0,0,815,800 815,0,485,146 815,622,485,178 1291,146,9,476 || fail=1
        rm -rf "$w"
      fi ;;
    cad-form)  # the form of an operation over the CAD view: typed in, a choice, a feature picked in the picture, Esc
      w="$(mktemp -d /tmp/ideil-app-cad-form.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      if run cad_form "$w/part" "IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" samples/PlateWithHoles.lean; then
        rm -rf "$w"
      fi ;;
    cad-ring)  # the rings over the CAD view: the right button in the middle and near an edge, a stroke, the menu, the keys
      w="$(mktemp -d /tmp/ideil-app-cad-ring.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      if run cad_ring "$w/part" "IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" samples/PlateWithHoles.lean; then
        rm -rf "$w"
      fi ;;
    cad-print)  # the files for a 3D printer of a part with two bodies: one body as STL, both as 3MF, again onto them, a STEP file each; stopped, an edit meanwhile, a body with another name
      w="$(mktemp -d /tmp/ideil-app-cad-print.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part" "$w/out"
      printf '%s\n' "$w/part" > "$w/trust"
      if run cad_print "$w/part" "IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" tests/fixtures/cadview/TwoBodies.lean; then
        python3 -I tests/gui/print_files.py "$w/part" || fail=1
        mkdir -p "$w/slow"; printf '%s\n' "$w/slow" >> "$w/trust"
        run cad_print_stop "$w/slow" "IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" tests/fixtures/cadview/SlowPrint.lean \
          && [ -s "$w/slow/SlowPrint.3mf" ] || fail=1
        # an edit during an export, and a body with another name: the folder has the files of the new text alone
        mkdir -p "$w/edit" "$w/renamed"; printf '%s\n' "$w/edit" "$w/renamed" >> "$w/trust"
        run cad_print_edit "$w/edit" "IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" tests/fixtures/cadview/SlowPrint.lean \
          && [ "$(cd "$w/edit" && echo *.3mf)" = SlowPrint.3mf ] || { echo "cad-print: FAIL (the files after an edit)"; fail=1; }
        run cad_print_renamed "$w/renamed" "IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" tests/fixtures/cadview/TwoBodies.lean \
          && [ "$(cd "$w/renamed" && echo *.step)" = kept-cube.told2.outside.step ] && rm -rf "$w" \
          || { echo "cad-print: FAIL (the files after a new name)"; fail=1; }
      else fail=1; fi ;;
    cad-bodies)  # a cube cut into 27 bodies: their colors, one hidden, one alone, all again, turned
      w="$(mktemp -d /tmp/ideil-app-cad-bodies.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      rm -f "$out/bodies_"{all,hidden,exported,only,again,turned}.png
      if run cad_bodies "$w/part" "IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" tests/fixtures/cadview/CutCube.lean; then
        n=$(grep -c "MANIFOLD_SOLID_BREP('" "$w/part/CutCube.step" 2>/dev/null)
        [ "$n" = 26 ] || { echo "cad-bodies: FAIL (the STEP file has '$n' solids, not 26)"; fail=1; }
        python3 -I - "$out" <<'PY' && rm -rf "$w" || fail=1
import colorsys, runpy, sys
"""How many hues the picture shows, and how much of it each body covers."""
read = runpy.run_path("tests/gui/png_probe.py")["read_png"]
def seen(name):
    """The hues (of 24) in the picture's part of the window, each with its number of pixels."""
    w, h, stride, rows = read(f"{sys.argv[1]}/bodies_{name}.png")
    n = {}
    for r in rows[h//5:h*3//4:3]:
        for x in range(w*65//100, w*97//100, 3):
            c = r[x*stride:x*stride+3]
            hue, light, sat = colorsys.rgb_to_hls(*(v/255 for v in c))
            if max(c) - min(c) > 40:
                n[round(hue*24) % 24] = n.get(round(hue*24) % 24, 0) + 1
    return {k: v for k, v in n.items() if v > 30}
all_, hidden, only, again = (seen(n) for n in ("all", "hidden", "only", "again"))
print("bodies: hues", len(all_), len(hidden), len(only), len(again))
if len(all_) < 6 or all_ == hidden or len(only) > 2 or not only or len(again) != len(all_):
    sys.exit(f"bodies: {all_} {hidden} {only} {again}")
PY
      fi ;;
    cad-progress)  # 27 bodies that take their time: how many are drawn, Stop, and Refresh View for the rest
      w="$(mktemp -d /tmp/ideil-app-cad-progress.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      rm -f "$out/progress_"{first,stopped,all,preview,after_ok,ok}.png
      e="IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home"; ok=1
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-3000} run cad_progress "$w/part" "$e" tests/fixtures/cadview/SlowCube.lean || ok=0
      if GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-3000} run cad_progress_ok "$w/part" "$e" tests/fixtures/cadview/SlowCube.lean; then
        # the bodies drawn before OK are not drawn again: the first picture of the new text has no fewer
        python3 -I - "$w/part.run/gui.log" <<'PY' || { fail=1; ok=0; }
import re, sys
probes = [l[6:] for l in open(sys.argv[1], encoding="utf-8", errors="replace") if l.startswith("probe ")]
of = lambda key: [l for l in probes if l.split("\t")[0] == key]
version = [int(m[1]) for l in of("cad") if (m := re.search(r"\bv(\d+)", l))]
before = re.search(r"(\d+) of 27 bodies so far", of("cadtrial")[0])
first = re.search(r"\bbodies=(\d+) coming=(\d+)", of("cad")[-1])
whole = re.search(r"Preview\. Nothing is written yet\. / shown=[1-9]", of("cadtrial")[0])  # (a quick machine)
old, new = int(before[1]) if before else 27 if whole else 0, int(first[1]) - int(first[2]) if first else 0
print(f"cad-progress: {old} bodies before OK, {new} in the first picture after it, versions {version}")
if len(version) != 2 or version[0] >= version[1] or old < 1 or new < old:
    sys.exit("app-flows: FAIL (cad-progress: the drawing did not go on after OK)")
PY
      else ok=0; fi
      [ $ok = 1 ] && rm -rf "$w" ;;
    cad-framing)  # A side view of the cube, two gears and the preview of a bolt circle.
      w="$(mktemp -d /tmp/ideil-app-cad-framing.XXXXXX)" || exit 1
      w="$(cd "$w" && pwd -P)" || exit 1
      mkdir -p "$w/cube" "$w/gears" "$w/pattern" || exit 1
      printf '%s\n' "$w/cube" "$w/gears" "$w/pattern" > "$w/trust" || exit 1
      # The fifth body is a cap in the 12 mm recess of the cube's centre piece.
      {
        sed '/^#cad roundCentre$/d' tests/fixtures/cadview/FourBodies.lean
        printf '%s\n' 'def cap : Res Bodies := feature do' \
          '  (← roundCentre).withBody (cylinder (vec 0 0 26.6) (vec 0 0 28.4) 5.9)' '' '#cad cap'
      } > "$w/RubiksCube.lean" || exit 1
      ok=1
      e="IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home"
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-3000} run cad_frame_cube "$w/cube" "$e" "$w/RubiksCube.lean" || ok=0
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-2400} run cad_frame_gears "$w/gears" "$e" "$w/gears" || ok=0
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-900} run cad_frame_pattern "$w/pattern" "$e" "$w/pattern" || ok=0
      [ "$ok" = 1 ] && rm -rf "$w" ;;
    cad-before)  # after a change of a size and of a sketch the part before it stays in the picture, the engine on
      w="$(mktemp -d /tmp/ideil-app-cad-before.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      if GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-3000} run cad_before "$w/part" \
          "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" tests/fixtures/cadview/FourBodies.lean; then rm -rf "$w"; fi ;;
    cad-controller)  # the same cap and button reports, with Metal and with a CPU picture
      for path in gpu cpu; do
        w="$(mktemp -d /tmp/ideil-app-controller.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
        printf '%s\n' "$w/part" > "$w/trust"
        label=controller
        if [ "$path" = cpu ]; then label=controller_cpu; fi
        rm -f "$out/${label}_"{held,start,pan,zoom,fit,roll,turn}.png
        cfg="IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home"
        if [ "$path" = cpu ]; then
          run cad_controller_cpu "$w/part" "$cfg IDEIL_FAULT=cad-no-metal" samples/PlateWithHoles.lean || continue
        else
          run cad_controller "$w/part" "$cfg" samples/PlateWithHoles.lean || continue
        fi
        python3 -I - "$w/part.run/gui.log" "$out/$label" "$path" <<'PY' || fail=1
import re, runpy, sys
"""The same camera and pixel checks on both paths, except for roll."""
log, stem, path = sys.argv[1:]
text = open(log).read()
starts = text.count("controller replay started without native start")
stops = text.count("controller replay stopped")
if (starts, stops) != (2, 2):
    sys.exit(f"controller: {starts} starts and {stops} stops")
print(f"controller {path}: {starts} replay starts without native start, {stops} stops")
cameras = re.findall(r"^probe camera\t(.+)$", text, re.M)
if len(cameras) != 10:
    sys.exit(f"controller: missing probes {cameras}")
start, pan, zoom, fit, roll, turn, top, disabled, enabled, hidden = cameras
if start != fit or not (start == top == disabled == enabled == hidden) or turn == top:
    sys.exit(f"controller: button or focus mismatch {cameras}")
if pan.split()[0] == start.split()[0] or zoom.split()[-1] == pan.split()[-1]:
    sys.exit(f"controller: no pan or zoom {cameras}")
if (roll == fit) != (path == "cpu"):
    sys.exit(f"controller: rotation mismatch {cameras}")
read = runpy.run_path("tests/gui/png_probe.py")["read_png"]
def crop(name):
    """Keep only pixels inside the CAD pane, away from controls and text."""
    w, h, stride, rows = read(stem + "_" + name + ".png")
    return b"".join(r[w*stride*65//100:w*stride*93//100] for r in rows[h//4:h//2])
images = {k: crop(k) for k in ("start", "pan", "zoom", "fit", "roll", "turn")}
for a, b in (("start", "pan"), ("pan", "zoom"), ("zoom", "fit"), ("fit", "turn")):
    if images[a] == images[b]:
        sys.exit(f"controller: drawing unchanged from {a} to {b}")
if images["start"] != images["fit"] or (images["roll"] == images["fit"]) != (path == "cpu"):
    sys.exit("controller: fitted or rolled pixels differ from the expected drawing")
PY
        rm -rf "$w" "$w/part.run"
      done ;;
    cad-sketch)  # sketch mode: a sample in a trusted folder, the sketch from above, a drag that writes the numbers
      # into the source, the undo of it and Esc during another; the pictures of the two themes compared
      w="$(mktemp -d /tmp/ideil-app-cad-sketch.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      rm -f "$out/cad_sketch_dark.png" "$out/cad_sketch_light.png"
      if run cad_sketch "$w/part" "IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" samples/SketchTriangle.lean; then
        for shot in cad_sketch_dark cad_sketch_light; do
          python3 -I tests/gui/golden_cmp.py "tests/gui/golden/$shot.png" "$out/$shot.png" \
            "$out/$shot.diff.png" 0,0,815,800 815,0,485,146 815,622,485,178 1291,146,9,476 || fail=1
        done
        rm -rf "$w" "$w/part.run"
      fi ;;
    cad-sketched)  # solids and cuts from sketches: the sketch and the parts of each sample, with a picture of each
      w="$(mktemp -d /tmp/ideil-app-cad-sketched.XXXXXX)"; w="$(cd "$w" && pwd -P)"; ok=1
      for part in ring plate cut; do
        mkdir -p "$w/$part"; printf '%s\n' "$w/$part" >> "$w/trust"
        case $part in ring) file=SketchedRing ;; plate) file=SketchedPlate ;; cut) file=SketchedCut ;; esac
        GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run "cad_sketched_$part" "$w/$part" \
          "IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "samples/$file.lean" || ok=0
      done
      [ $ok = 1 ] && rm -rf "$w" ;;
    cad-loft)  # the kinds of a loft: each choice of the ring, the menu and the list, in the text and the picture
      w="$(mktemp -d /tmp/ideil-app-cad-loft.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      if GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-300} run cad_loft "$w/part" "IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" samples/LoftTower.lean; then
        rm -rf "$w" "$w/part.run"
      fi ;;
    cad-layout)  # the CAD layout: its ribbon, the panes behind buttons, the overflow menu, and the ordinary window back
      w="$(mktemp -d /tmp/ideil-app-cad-layout.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      e="IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home"; ok=1
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-300} run cad_layout "$w/part" "$e" samples/HalfRing.lean samples/LoftTower.lean || ok=0
      cmp -s "$out/cad_layout_before.png" "$out/cad_layout_after.png" || {
        echo "cad-layout: FAIL (the window after the layout is not the window before it)"; ok=0; fail=1; }
      # a new part, its STEP file, and the folder opened again: it opens in the layout
      e="$e IDEIL_SESSION=$w/sessions"
      mkdir -p "$w/new"; printf '%s\n' "$w/new" >> "$w/trust"
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-300} run cad_part "$w/new" "$e" "$w/new" || ok=0
      [ "$(head -c 13 "$w/new/Part1.step" 2>/dev/null)" = "ISO-10303-21;" ] || {
        echo "cad-layout: FAIL (no STEP file in $w/new)"; ok=0; fail=1; }
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-300} run cad_part_again "$w/new" "$e" "$w/new" || ok=0
      [ $ok = 1 ] && rm -rf "$w" ;;
    cad-own)  # a part of one's own with trust on: no question, also when it is opened again; the question once another
      # program changed it or a lakefile lies beside it; and the save while the picture has the keyboard
      w="$(mktemp -d /tmp/ideil-app-cad-own.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/new"; : > "$w/trust"; ok=1
      e="IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home IDEIL_SESSION=$w/sessions OWN_PART=$w/new/Part1.lean"
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-300} run cad_own "$w/new" "$e" "$w/new" || ok=0
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-300} run cad_own_again "$w/new" "$e" "$w/new" || ok=0
      [ -s "$w/trust" ] && { echo "cad-own: FAIL (the trust file got a record)"; ok=0; fail=1; }
      cp "$w/new/Part1.lean" "$w/kept"; printf '#eval 1\n' >> "$w/new/Part1.lean"
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-300} run cad_own_asked "$w/new" "$e" "$w/new" || ok=0
      cp "$w/kept" "$w/new/Part1.lean"; printf 'name = "p"\n' > "$w/new/lakefile.toml"
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-300} run cad_own_asked "$w/new" "$e" "$w/new" || ok=0
      [ $ok = 1 ] && rm -rf "$w" "$w/new.run" ;;
    cad-tree)  # the rows of a part in the CAD layout, with the engine on: states, one selection, an edit in a row
      w="$(mktemp -d /tmp/ideil-app-cad-tree.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      cat > "$w/Bracket.lean" <<'LEAN'
import CadView

open LeanKernel Solid

/-- The plate. -/
def base : Res Solid := .ok (block (vec 0 0 0) (vec 4 2 (1/2)))

def wall : Res Solid := .ok (block (vec 0 0 0) (vec (1/2) 2 2))

def bracket : Res Solid := do return (← base) ∪ (← wall)

def bore : Res Solid := do return (← bracket) \ cylinder (vec 3 1 (-1)) (vec 3 1 1) (1/4)

def soft : Res Solid := do (← bore).filleted (fun _ => true) 7

theorem two : 1 + 1 = 2 := by decide

#cad bore
LEAN
      if GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_tree "$w/part" \
          "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "$w/Bracket.lean"; then rm -rf "$w"; fi ;;
    cad-preview)  # the preview of an operation in the picture, with the engine on: a cut, a new radius, a join, Esc
      w="$(mktemp -d /tmp/ideil-app-cad-preview.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part" "$w/edit" "$w/new" "$w/cube"
      printf '%s\n' "$w/part" "$w/edit" "$w/new" "$w/cube" > "$w/trust"; ok=1
      cat > "$w/Bracket.lean" <<'LEAN'
import CadView

open LeanKernel Solid

/-- The plate. -/
def base : Res Solid := .ok (block (vec 0 0 0) (vec 4 2 (1/2)))

def wall : Res Solid := .ok (block (vec 0 0 0) (vec (1/2) 2 2))

def bracket : Res Solid := do return (← base) ∪ (← wall)

#cad bracket

theorem two : 1 + 1 = 2 := by decide
LEAN
      cat > "$w/Rounded.lean" <<'LEAN'
import CadView

open LeanKernel Solid

def plate : Res Solid := .ok (block (vec 0 0 0) (vec 4 2 (1/2)))

def soft : Res Solid := do (← plate).filleted (fun p => p.x == 4) (1/8)

#cad soft
LEAN
      e="IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home"
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_preview "$w/part" "$e" "$w/Bracket.lean" || ok=0
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_preview_edit "$w/edit" "$e" "$w/Rounded.lean" || ok=0
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_preview_layout "$w/new" "$e" "$w/new" || ok=0
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_preview_bodies "$w/cube" "$e" tests/fixtures/cadview/CutCube.lean || ok=0
      [ $ok = 1 ] && rm -rf "$w" ;;
    cad-clicks)  # a part made by clicks alone, the engine on: five features, their commands, and all of it undone
      w="$(mktemp -d /tmp/ideil-app-cad-clicks.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"; ok=1
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_clicks "$w/part" \
        "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "$w/part" || ok=0
      # the bytes of a new part (`RunCadLayout.partText`)
      printf 'import CadView\nimport SketchView\n\n/-!\n# A part\n-/\n\nopen LeanKernel Solid\n' | cmp - "$w/part/Part1.lean" || {
        echo "cad-clicks: FAIL (the undone part is not the empty part)"; ok=0; fail=1; }
      [ $ok = 1 ] && rm -rf "$w" ;;
    cad-kept)  # a second block as a new body; an axis `Z` of the file that a form leaves alone, the engine on
      w="$(mktemp -d /tmp/ideil-app-cad-kept.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part" "$w/axis"; ok=1
      printf '%s\n' "$w/part" "$w/axis" > "$w/trust"; e="IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home"
      cat > "$w/Around.lean" <<'LEAN'
import CadView

open LeanKernel Solid

/-- The axis of the holes, which is not the Z axis of the coordinates. -/
def Z : Axis := ⟨vec 20 20 0, vec 0 0 1⟩

def plate : Res Solid := feature do return block (vec 0 0 0) (vec 40 40 5)

def drill : Res Solid := feature do return cylinder (vec 32 20 (-1)) (vec 32 20 6) 2

def holes : Res Solid := feature do (← plate).cutAround (← drill) Z 6

#cad holes
LEAN
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_second_body "$w/part" "$e" "$w/part" || ok=0
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_axis_kept "$w/axis" "$e" "$w/Around.lean" || ok=0
      sed 's/ Z 6$/ Z 4/' "$w/Around.lean" | cmp - "$w/axis/Around.lean" || {
        echo "cad-kept: FAIL (more than the count changed)"; ok=0; fail=1; }
      [ $ok = 1 ] && rm -rf "$w" ;;
    cad-mishaps)  # what goes wrong while a part is made, the engine on: a cut that misses, refused values, two forms
      w="$(mktemp -d /tmp/ideil-app-cad-mishaps.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part" "$w/steps"; ok=1
      printf '%s\n' "$w/part" "$w/steps" > "$w/trust"
      printf 'import CadView\n' > "$w/part/Part1.lean"; cp "$w/part/Part1.lean" "$w/first.lean"
      cat > "$w/Steps.lean" <<'LEAN'
import CadView

open LeanKernel Solid

def r : Rat := 3

def base : Res Solid := .ok (block (vec 0 0 0) (vec 20 20 10))

def bore : Res Solid := do return (← base) \ cylinder (vec 10 10 (-1)) (vec 10 10 11) r

def foot : Res Solid := do return (← bore) ∪ block (vec 0 0 (-2)) (vec 5 5 0)

#cad foot
LEAN
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_mishaps "$w/part" \
        "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "$w/part" || ok=0
      cmp "$w/first.lean" "$w/part/Part1.lean" || { echo "cad-mishaps: FAIL (New Part changed a file that was there)"; ok=0; fail=1; }
      [ -f "$w/part/Part2.lean" ] || { echo "cad-mishaps: FAIL (no Part2.lean)"; ok=0; fail=1; }
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_mishaps_step "$w/steps" \
        "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "$w/Steps.lean" || ok=0
      cmp "$w/Steps.lean" "$w/steps/Steps.lean" || { echo "cad-mishaps: FAIL (the undone file is another one)"; ok=0; fail=1; }
      [ $ok = 1 ] && rm -rf "$w" ;;
    cad-suppress)  # features switched off and on, the engine on: later features go on with what is left
      w="$(mktemp -d /tmp/ideil-app-cad-suppress.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"; ok=1
      printf '%s\n' "$w/part" > "$w/trust"
      cat > "$w/Switch.lean" <<'LEAN'
import CadView

open LeanKernel Solid

def cube : Res Solid := .ok (block (vec 0 0 0) (vec 10 10 10))

def bored : Res Solid := do return (← cube) \ cylinder (vec 5 5 (-1)) (vec 5 5 11) 2

def capped : Res Solid := do return (← bored) ∪ cylinder (vec 5 5 10) (vec 5 5 12) 4

def halves : Res Bodies := do (← capped).split (block (vec (-1) (-1) (-1)) (vec 11 11 5))

def quarters : Res Bodies := do (← halves).split (block (vec (-1) (-1) (-1)) (vec 5 11 13))

def notched : Res Bodies := do
  (← halves).on "halves.inside" fun s => return s \ block (vec 0 0 0) (vec 2 2 2)

#cad quarters
LEAN
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_suppress "$w/part" \
        "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "$w/Switch.lean" || ok=0
      cmp "$w/Switch.lean" "$w/part/Switch.lean" || { echo "cad-suppress: FAIL (the undone file is another one)"; ok=0; fail=1; }
      [ $ok = 1 ] && rm -rf "$w" ;;
    cad-sketch-cube)  # sketches begun by clicks in the base planes and on a face, the engine on
      w="$(mktemp -d /tmp/ideil-app-cad-sketch-cube.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      if GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-900} run cad_sketch_cube "$w/part" \
          "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "$w/part"; then rm -rf "$w"; fi ;;
    cad-centre)  # a cube from a square about its centre, one number for its side, the engine on
      w="$(mktemp -d /tmp/ideil-app-cad-centre.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      if GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-900} run cad_centre "$w/part" \
          "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "$w/part"; then rm -rf "$w"; fi ;;
    cad-cube)  # a cube of 27 bodies, by clicks and typed values alone, the engine on
      w="$(mktemp -d /tmp/ideil-app-cad-cube.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      if GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-3000} run cad_cube "$w/part" \
          "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "$w/part"; then rm -rf "$w"; fi ;;
    cad-overlap)  # a new body that overlaps another one until a later feature makes room, the engine on
      w="$(mktemp -d /tmp/ideil-app-cad-overlap.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      cat > "$w/Core.lean" <<'LEAN'
import CadView

open LeanKernel Solid

def block1 : Res Solid := feature do return block (vec (-20) (-20) (-20)) (vec 20 20 20)

def foot : Res Solid := feature do return cylinder (vec 0 0 12) (vec 0 0 30) 6

def split1 : Res Bodies := feature do (← block1).split (← foot)

def bodies1 : Res Bodies := feature do (← split1).keep ["split1.inside"]

#cad bodies1
LEAN
      if GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-900} run cad_overlap "$w/part" \
          "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "$w/Core.lean"; then rm -rf "$w"; fi ;;
    cad-six)  # a cube cut from six sides in one split, four of its bodies kept, the engine on
      w="$(mktemp -d /tmp/ideil-app-cad-six.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      if GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-1800} run cad_six "$w/part" \
          "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "$w/part"; then rm -rf "$w"; fi ;;
    cad-bracket)  # a plate, an upright and holes from sketches, the engine on
      w="$(mktemp -d /tmp/ideil-app-cad-bracket.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      if GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-900} run cad_bracket "$w/part" \
          "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "$w/part"; then rm -rf "$w"; fi ;;
    cad-dressed|cad-hollow|cad-order|cad-rims|cad-halves|cad-tip)  # edges and faces by clicks, the engine on: a round and a chamfer of a bracket, then a
      # size of its first block; a shell and a draft; the order of a round and a
      # shell; the two rims of a hole in a ball, which have the same names; a round in one of two bodies;
      # a round that grows from the tip of two cones
      w="$(mktemp -d /tmp/ideil-app-$f.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      cat > "$w/Bracket.lean" <<'LEAN'
import CadView

open LeanKernel Solid

/-- The plate. -/
def base : Res Solid := feature do
  return block (vec 0 0 0) (vec 60 40 10)

/-- The upright. -/
def wall : Res Solid := feature do
  return (← base) ∪ block (vec 0 0 10) (vec 10 40 40)

#cad wall
LEAN
      cat > "$w/Crescent.lean" <<'LEAN'
import CadView

open LeanKernel Solid

/-- A cone with its tip at the origin. -/
def up : Res Solid := feature do
  return frustum (vec 0 0 0) (vec 0 0 6) 0 8

/-- What it has in common with another one with the same tip. -/
def side : Res Solid := feature do
  return (← up) ∩ frustum (vec 0 0 0) (vec 6 0 0) 0 8

/-- Ended by a ball about the tip. -/
def ended : Res Solid := feature do
  return (← side) ∩ ball (vec 0 0 0) (7 / 2)

/-- Without the tip. -/
def hollow : Res Solid := feature do
  return (← ended) \ ball (vec 0 0 0) 1

/-- One half. -/
def crescent : Res Solid := feature do
  return (← hollow) ∩ block (vec (-9) (-9) (-9)) (vec 9 0 9)

#cad crescent
LEAN
      cat > "$w/Rims.lean" <<'LEAN'
import CadView

open LeanKernel Solid

def globe : Res Solid := feature do
  return ball (vec 0 0 0) 20

def bored : Res Solid := feature do
  return (← globe) \ cylinder (vec 0 0 (-30)) (vec 0 0 30) 8

#cad bored
LEAN
      cat > "$w/Halves.lean" <<'LEAN'
import CadView

open LeanKernel Solid

def base : Res Solid := feature do
  return block (vec 0 0 0) (vec 60 40 10)

def halves : Res Bodies := feature do
  (← base).split (halfSpace (vec 0 1 0) 20)

#cad halves
LEAN
      case "$f" in cad-rims) part=Rims ;; cad-halves) part=Halves ;; cad-tip) part=Crescent ;; *) part=Bracket ;; esac
      case "$f" in cad-dressed) cflow=cad_dressed ;; cad-hollow) cflow=cad_hollow ;; cad-order) cflow=cad_order ;; cad-rims) cflow=cad_rims ;; cad-halves) cflow=cad_halves ;; cad-tip) cflow=cad_tip ;; esac
      if GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-900} run "$cflow" "$w/part" \
          "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "$w/$part.lean"; then
        if [ "$f" = cad-halves ]; then  # the changed feature keeps what its form did not change
          mkdir -p "$w/again"; echo "$w/again" >> "$w/trust"
          { sed '/^#cad/d' "$w/Halves.lean"
            printf '%s\n' 'def gap : Res Bodies := feature do (← halves).on "halves.inside" fun s => s.setback ["halves"] 1' '' \
              'def again : Res Bodies := feature do' \
              '  (← halves).split (Cutter.plane (vec 30 0 0) (vec 1 0 0)) (only := ["halves.inside"])' '' \
              '#cad again'; } > "$w/Again.lean"
          run cad_again "$w/again" "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "$w/Again.lean" || continue
          grep -q '(← halves).on "halves.inside" fun s => s.setback \["halves"\] 1$' "$w/again/Again.lean" \
            || { echo "cad-halves: FAIL (the set-back of one half became: $(grep 'def gap' "$w/again/Again.lean"))"; fail=1; continue; }
          grep -q '(vec 25 0 0) (vec 1 0 0)) (only := \["halves.inside"\])$' "$w/again/Again.lean" \
            || { echo "cad-halves: FAIL (the split of one half became: $(grep -A1 'def again' "$w/again/Again.lean"))"; fail=1; continue; }
        fi
        rm -rf "$w"
      fi ;;
    cad-early)  # clicks right after a form opens, before the names of the edges and faces are there, on a part of
      # four bodies whose rows are still being checked, the engine on: a hole, then a round one step before the end
      # of the part, then the buttons of the picture beside the form of that round, each in a new instance
      w="$(mktemp -d /tmp/ideil-app-cad-early.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/hole" "$w/round" "$w/buttons" "$w/src/round"
      printf '%s\n' "$w/hole" "$w/round" "$w/buttons" > "$w/trust"; ok=1; e="IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home"
      cp tests/fixtures/cad/Early.lean "$w/src/Early.lean"
      { sed '/^def roundCorner/,$d' tests/fixtures/cad/Early.lean; echo '#cad clearance'; } > "$w/src/round/Early.lean"
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-900} run cad_early_hole "$w/hole" "$e" "$w/src/Early.lean" || ok=0
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-900} run cad_early_round "$w/round" "$e" "$w/src/round/Early.lean" || ok=0
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-900} run cad_early_buttons "$w/buttons" "$e" "$w/src/round/Early.lean" || ok=0
      [ "$ok" = 1 ] && rm -rf "$w" ;;
    cad-setback)  # one face of a bracket set back, then all cut faces of four pieces of a turning cube, the engine on
      w="$(mktemp -d /tmp/ideil-app-cad-setback.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/bracket" "$w/cube"
      printf '%s\n' "$w/bracket" "$w/cube" > "$w/trust"; ok=1; e="IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home"
      cat > "$w/Bracket.lean" <<'LEAN'
import CadView

open LeanKernel Solid

def base : Res Solid := feature do
  return block (vec 0 0 0) (vec 60 40 10)

def wall : Res Solid := feature do
  return (← base) ∪ block (vec 0 0 10) (vec 10 40 40)

#cad wall
LEAN
      cat > "$w/Turning.lean" <<'LEAN'
import CadView
import SketchView

open LeanKernel Solid

def cube : Res Solid := feature do
  return block (vec (-57 / 2) (-57 / 2) (-57 / 2)) (vec (57 / 2) (57 / 2) (57 / 2))

/-- From the axis out: a cone, an arc on the inner ball, a cone, an arc on the outer ball, a flat. -/
def profile : Sketch := open Sketch.Build in sketch (plane := .xz) do
  let o ← point "O"
  let p0 ← point "p0"
  let p1 ← point "p1"
  let p2 ← point "p2"
  let p3 ← point "p3"
  let p4 ← point "p4"
  let p5 ← point "p5"
  let q1 ← point "q1"
  let q2 ← point "q2"
  let _ ← segment "s1" p0 p1
  let a1 ← arc "a1" o p1 p2 false
  let _ ← segment "s2" p2 p3
  let a2 ← arc "a2" o p3 p4 true
  let s3 ← segment "s3" p4 p5
  let h1 ← segment "h1" o q1
  let h2 ← segment "h2" q1 q2
  let h3 ← segment "h3" o q2
  let h4 ← segment "h4" o p0
  construction h1; construction h2; construction h3; construction h4
  fix o 0 0
  horizontal h1; vertical h2; vertical h4; horizontal s3
  distance o q1 (176 / 10)
  distance q1 q2 (57 / 10)
  distance o p0 2
  radius a1 15
  radius a2 (193 / 10)
  onLine p2 h3
  onLine p3 h3
  distanceTo p1 h4 (42 / 10)
  distanceTo p4 h1 (95 / 10)
  distance p4 p5 30
  north p0 o; north p1 o; north p4 o; east q1 o; north q2 q1
  east p1 o; east p2 o; east p3 o; east p4 o; east p5 p4

#cad cube
LEAN
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_setback "$w/bracket" "$e" "$w/Bracket.lean" || ok=0
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-1800} run cad_clearance "$w/cube" "$e" "$w/Turning.lean" || ok=0
      [ "$ok" = 1 ] && rm -rf "$w" ;;
    cad-torus)  # a circle turned about a line that is picked, the engine on
      w="$(mktemp -d /tmp/ideil-app-cad-torus.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      if GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-900} run cad_torus "$w/part" \
          "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "$w/part"; then rm -rf "$w"; fi ;;
    cad-copies)  # a bolt circle, a mirrored bracket and a grid of holes by the forms, the engine on
      w="$(mktemp -d /tmp/ideil-app-cad-copies.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/flange" "$w/bracket" "$w/grid"
      printf '%s\n' "$w/flange" "$w/bracket" "$w/grid" > "$w/trust"; ok=1; e="IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home"
      printf '%s\n' 'import CadView' 'open LeanKernel Solid' '' \
        'def bracket : Res Solid := feature do' '  return block (vec 0 0 0) (vec 30 20 4) ∪ block (vec 0 0 0) (vec 4 20 24)' '' \
        '#cad bracket' > "$w/Bracket.lean"
      printf '%s\n' 'import CadView' 'open LeanKernel Solid' '' \
        'def plate : Res Solid := feature do return block (vec 0 0 0) (vec 60 40 6)' '' \
        'def drill : Res Solid := feature do return cylinder (vec 8 8 (-1)) (vec 8 8 7) 3' '' \
        'def holes : Res Solid := feature do' '  (← plate).cutAlong (← drill) (vec 1 0 0) 14 3 (distance2 := 12) (count2 := 2)' '' \
        'def softened : Res Solid := feature do' '  (← holes).filletedOn [.edge "holes.2.wall" "plate.top"] 1' '' \
        '#cad softened' > "$w/Grid.lean"
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-900} run cad_copies "$w/flange" "$e" "$w/flange" || ok=0
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_mirror "$w/bracket" "$e" "$w/Bracket.lean" || ok=0
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_grid "$w/grid" "$e" "$w/Grid.lean" || ok=0
      sed 's/^#cad softened$/#cad nothing/' "$w/Grid.lean" > "$w/Error.lean"; mkdir -p "$w/error"; echo "$w/error" >> "$w/trust"
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_grid_error "$w/error" "$e" "$w/Error.lean" || ok=0
      [ $ok = 1 ] && rm -rf "$w" ;;
    cad-repeat)  # one hole of a core repeated in all six directions by the form, the engine on
      w="$(mktemp -d /tmp/ideil-app-cad-repeat.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"; ok=1; e="IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home"
      printf '%s\n' 'import CadView' 'open LeanKernel Solid' '' 'def core : Res Solid := feature do' \
        '  return ball (vec 0 0 0) 13 ∩ block (vec (-12) (-12) (-12)) (vec 12 12 12)' '' '#cad core' > "$w/Core.lean"
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-900} run cad_repeat "$w/part" "$e" "$w/Core.lean" || ok=0
      [ $ok = 1 ] && rm -rf "$w" ;;
    cad-gear)  # two gears in mesh by the form, the engine on: one changed, and a file for a printer
      w="$(mktemp -d /tmp/ideil-app-cad-gear.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"; ok=1
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-2400} run cad_gear "$w/part" "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "$w/part" || ok=0
      [ -s "$w/part/gears.3mf" ] || { echo "cad-gear: FAIL (no file for the printer)"; ok=0; fail=1; }
      [ $ok = 1 ] && rm -rf "$w" ;;
    cad-loft-form)  # a loft through two sketches, a pipe along a sketch and a smooth outline by the forms, the engine on
      w="$(mktemp -d /tmp/ideil-app-cad-loft-form.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part" "$w/pipe"
      printf '%s\n' "$w/part" "$w/pipe" > "$w/trust"; ok=1; e="IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home"
      printf '%s\n' 'import CadView' 'import SketchView' 'open LeanKernel Solid' '' \
        'def foot : Sketch := open Sketch.Build in sketch do' '  let c ← point "C"' '  let k ← circle "ring" c' \
        '  fix c 0 0' '  radius k 20' '' \
        'def mouth : Sketch := open Sketch.Build in sketch (plane := .offset .xy 40) do' '  let c ← point "C"' \
        '  let k ← circle "ring" c' '  fix c 0 0' '  radius k 8' '' '#sketch mouth' > "$w/Horn.lean"
      printf '%s\n' 'import CadView' 'import SketchView' 'open LeanKernel Solid' '' \
        'def way : Sketch := open Sketch.Build in sketch do' '  let a ← point "A"' '  let b ← point "B"' '  let c ← point "C"' \
        '  let _ ← segment "s1" a b' '  let _ ← segment "s2" b c' '  fix a 0 0' '  fix b 40 0' '  fix c 40 30' '' \
        '#sketch way' > "$w/Pipe.lean"
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-900} run cad_loft_form "$w/part" "$e" "$w/Horn.lean" || ok=0
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-900} run cad_pipe "$w/pipe" "$e" "$w/Pipe.lean" || ok=0
      [ $ok = 1 ] && rm -rf "$w" ;;
    cad-bolt)  # a head and a thread on its face by clicks, the engine on
      w="$(mktemp -d /tmp/ideil-app-cad-bolt.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      if GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-900} run cad_bolt "$w/part" \
          "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "$w/part"; then rm -rf "$w"; fi ;;
    cad-reorder)  # features moved and inserted in the middle of a part, the engine on
      w="$(mktemp -d /tmp/ideil-app-cad-reorder.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      printf '%s\n' 'import CadView' 'open LeanKernel Solid' '' '/-- The plate. -/' \
        'def plate : Res Solid := feature do return block (vec 0 0 0) (vec 40 30 6)' '' \
        'def bored : Res Solid := feature do' '  return (← plate) \ cylinder (vec 10 15 (-1)) (vec 10 15 7) 5' '' \
        '-- stands on the plate' 'def pin : Res Solid := feature do return cylinder (vec 30 15 0) (vec 30 15 20) 4' '' \
        'def rim : Res Solid := feature do return (← bored) ∪ (← pin)' '' '#cad rim' > "$w/Order.lean"
      # thirty blocks: more rows than the window shows, for the scroll bar beside them
      { printf '%s\n' 'import CadView' 'open LeanKernel Solid'
        for i in $(seq 1 30); do printf '\ndef b%s : Res Solid := feature do return block (vec 0 0 0) (vec %s 1 1)\n' "$i" "$i"; done
        printf '\n#cad b1\n'; } > "$w/Long.lean"; cp "$w/Long.lean" "$w/Long.before"; ok=1
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_reorder "$w/part" \
        "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "$w/Order.lean" || ok=0
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run scrollbar_rows_mouse "$w/part" \
        "IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" "$w/Long.lean" || ok=0
      cmp -s "$w/Long.lean" "$w/Long.before" || { echo "cad-reorder: FAIL (the scroll bar changed the file)"; ok=0; fail=1; }
      [ $ok = 1 ] && rm -rf "$w" ;;
    cad-beside)  # a file beside its CAD view and beside its sketch, with the engine on: its results come without a click
      w="$(mktemp -d /tmp/ideil-app-cad-beside.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part" "$w/sketch" "$w/bodies"
      printf '%s\n' "$w/part" "$w/sketch" "$w/bodies" > "$w/trust"; ok=1
      e="IDEIL_ERROR_LENS=on IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home"
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_beside "$w/part" "$e" samples/TracedCurve.lean || ok=0
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_beside_sketch "$w/sketch" "$e" samples/SketchTriangle.lean || ok=0
      GUI_SMOKE_TIMEOUT=${GUI_SMOKE_TIMEOUT:-600} run cad_bodies_words "$w/bodies" "$e" tests/fixtures/cadview/TwoBodies.lean || ok=0
      [ $ok = 1 ] && rm -rf "$w" ;;
    cad-gpu)  # the live triangle mesh of the sample plate through the CAD view and the Metal pass
      w="$(mktemp -d /tmp/ideil-app-cad-gpu.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/part"
      printf '%s\n' "$w/part" > "$w/trust"
      rm -f "$out/cad_gpu.png" "$out/cad_gpu_slice.png" "$out/cad_gpu_top.png" "$out/cad_gpu_iso.png" "$out/cad_gpu_edited.png"
      if run cad_gpu "$w/part" "IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_HOME=$w/home" samples/PlateWithHoles.lean; then
        cad_drawing_changed "$out/cad_gpu_iso.png" "$out/cad_gpu_edited.png" 170 184 198 "$out/cad_gpu_slice.png" || fail=1
        # The front at 2x. The side of the fitted plate starts at x=1652 in the shot.
        python3 -I - "$out/cad_gpu.png" <<'PY' || fail=1
import runpy, sys
"""The color of the front face, the editor background above it and the visible left edge."""
width, height, stride, rows = runpy.run_path("tests/gui/png_probe.py")["read_png"](sys.argv[1])
if (width, height) != (2600, 1600):
    sys.exit(f"cad-gpu: FAIL (shot is {width} by {height})")
for name, x, y, rgb in [("face", 2106, 780, (149, 161, 173)), ("background", 2106, 620, (18, 19, 20)),
                        ("left edge", 1652, 780, (187, 190, 191))]:
    color = tuple(rows[y][x*stride:x*stride+3])
    if any(abs(a-b) > 2 for a, b in zip(color, rgb)):
        sys.exit(f"cad-gpu: FAIL ({name} at {x},{y} has {color}, expected {rgb})")
PY
        # Only the CAD view's square is compared. The rest of the window can change independently.
        python3 -I tests/gui/golden_cmp.py tests/gui/golden/cad_gpu_top.png "$out/cad_gpu_top.png" \
          "$out/cad_gpu_top.diff.png" 0,0,815,800 815,0,485,146 815,622,485,178 1291,146,9,476 || fail=1
        rm -rf "$w"
      fi ;;
    image-reopen)  # an image tab draws the bytes its verdict is about: a PNG opened and closed, the file replaced by
      # the figure the folder's manifest lists, opened again; the second shot must show that figure (mostly white,
      # probed in the picture's area), not the first picture's texture, under "matches its manifest"; the first PNG
      # put back while the tab is open, the verdict goes and the third shot shows that PNG
      w="$(mktemp -d /tmp/ideil-app-image-reopen.XXXXXX)"; w="$(cd "$w" && pwd -P)"
      sed 's#"path":"Example/Figures/#"path":"#' tests/fixtures/pilean/manifest.json > "$w/manifest.json"
      cp tests/fixtures/img/a.png "$w/Example.divisorGraph.png"
      rm -f "$out/image_reopen_first.png" "$out/image_reopen_second.png" "$out/image_reopen_third.png"
      # the file is replaced once the first shot exists (the flow waits with its tab closed)
      ( for i in $(seq 1 240); do [ -f "$out/image_reopen_first.png" ] && break; sleep 0.25; done
        cp tests/fixtures/pilean/Example/Figures/Example.divisorGraph.png "$w/Example.divisorGraph.png"
        for i in $(seq 1 240); do [ -f "$out/image_reopen_second.png" ] && break; sleep 0.25; done
        cp tests/fixtures/img/a.png "$w/Example.divisorGraph.png" ) & swap=$!
      run image_reopen "$w" "IDEIL_ENGINE=off IDEIL_INFOVIEW_AUTO=off" tests/fixtures/ok.lean; rr=$?
      wait "$swap"
      if [ "$rr" = 0 ]; then
        # per mille of near-white pixels over the picture area (the editor's background is dark)
        w1="$(python3 tests/gui/png_probe.py nearpt "$out/image_reopen_first.png" 1440 380 120 1420 800 250 250 250 12)"
        w2="$(python3 tests/gui/png_probe.py nearpt "$out/image_reopen_second.png" 1440 380 120 1420 800 250 250 250 12)"
        w3="$(python3 tests/gui/png_probe.py nearpt "$out/image_reopen_third.png" 1440 380 120 1420 800 250 250 250 12)"
        if [ "${w2:-0}" -ge 120 ] && [ "${w1:-1000}" -le 40 ] && [ "${w3:-1000}" -le 40 ]; then summary="$summary image-reopen:white(${w1}->${w2}->${w3})"; rm -rf "$w" "$w.run"
        else echo "app-flows: FAIL (image-reopen: near-white per mille first $w1 (want <= 40), second $w2 (want >= 120), third $w3 (want <= 40): a tab does not show its file's current picture; kept $w)"; fail=1; fi
      fi ;;
    search)  # Find in Files, a press on a result row, Replace in Files: Cancel changes no file, Replace changes both
      # (the folder proj/ is the workspace: the app's log, in the work folder, is outside what the search reads)
      w="$(mktemp -d /tmp/ideil-app-search.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir "$w/proj"
      cp tests/fixtures/split/a.lean tests/fixtures/split/b.lean "$w/proj/"
      if run search_in_files "$w" "IDEIL_ENGINE=off SEARCH_PROJ=$w/proj" "$w/proj"; then
        # the disk after the app ended: the replaced text in both files, nothing else changed
        if [ "$(cat "$w/proj/a.lean")" = "theorem_or_def a := 1" ] && [ "$(cat "$w/proj/b.lean")" = "theorem_or_def b := 2" ] &&
           [ "$(ls "$w/proj")" = "$(printf 'a.lean\nb.lean')" ]; then rm -rf "$w" "$w.run"
        else echo "app-flows: FAIL (search: the files on disk after Replace are not the replaced ones: $(cat "$w/proj/a.lean" "$w/proj/b.lean" | tr '\n' '|'); kept $w)"; fail=1; fi
      fi ;;
    outline)  # the OUTLINE under the embedded and the supervised engine
      for eng in embedded supervised; do
        w="$(mktemp -d /tmp/ideil-app-outline.XXXXXX)"
        run outline_engines "$w" "IDEIL_ENGINE=$eng IDEIL_INFOVIEW_AUTO=off" tests/fixtures/nav.lean && rm -rf "$w" "$w.run"
      done ;;
    interrupt)  # a reload overtaken by a navigation is not a failed load (the manual's stand-in: the fixture site)
      w="$(mktemp -d /tmp/ideil-app-interrupt.XXXXXX)"; cp -R tests/fixtures/web-site "$w/docs"
      run web_reload_interrupt "$w" "IDEIL_ENGINE=off IDEIL_DOCS=$w/docs" tests/fixtures/ok.lean && rm -rf "$w" "$w.run" ;;
    pixel-targets)  # the pixel pages and popups (key reference, suggest, hover)
      w="$(mktemp -d /tmp/ideil-app-pixel.XXXXXX)"; run pixel_targets "$w" "IDEIL_ENGINE=embedded IDEIL_INFOVIEW_AUTO=off" tests/fixtures/ok.lean && rm -rf "$w" "$w.run" ;;
    badtc)  # a lean-toolchain that names no toolchain: Build says why, the app goes on
      w="$(bpproj)"; echo garbage > "$w/proj/lean-toolchain"
      run bad_toolchain "$w/proj" "$(bpenv "$w")" tests/fixtures/blueprint/A.lean && rm -rf "$w" "$w.run"
      stop_fakebp "$w" ;;
    guard)  # an exception in one message's handling is reported, the loop goes on
      w="$(bpproj)"
      run loop_guard "$w/proj" "$(bpenv "$w") IDEIL_FAULT=blueprint-throws" tests/fixtures/blueprint/A.lean && rm -rf "$w" "$w.run"
      stop_fakebp "$w" ;;
    termkeys)  # F1 and Cmd chords reach the app while the terminal panel has the focus
      w="$(mktemp -d /tmp/ideil-app-term.XXXXXX)"
      run terminal_keys "$w" "IDEIL_ENGINE=off IDEIL_SHELL=/bin/cat IDEIL_SHELL_ARGS= IDEIL_GUI_NO_DIALOGS=1" tests/fixtures/ok.lean && rm -rf "$w" "$w.run" ;;
    tmpfiles)  # per-process files in $TMPDIR: none left by a quit or a failed expect; stale ones go
      # (the flow's own TMPDIR: a file another run's process just left is not counted as this flow's)
      w="$(mktemp -d /tmp/ideil-app-tmp.XXXXXX)"; td="$w/T"; mkdir -m 700 "$td"
      # a day-old file of a process that is gone (pid 4000000 > macOS's pid range), and a look-alike name
      touch -t 202001010000 "$td/ideil-gui-targets-4000000.txt" "$td/ideil-gui-targets-4000000x.txt"
      before="$(ls "$td" | grep '^ideil' | sort)"
      run quick_quit "$w/q" "IDEIL_ENGINE=off TMPDIR=$td" tests/fixtures/ok.lean
      GUI_DRIVE_OUT="$out" GUI_DRIVE_WORK="$w/x" GUI_DRIVE_TIMEOUT=60 GUI_DRIVE_ENV="IDEIL_ENGINE=off TMPDIR=$td" \
        bash scripts/gui-drive.sh tests/gui/expect_fail.txt tests/fixtures/ok.lean >/dev/null 2>&1; ec=$?
      left="$(comm -13 <(echo "$before") <(ls "$td" | grep '^ideil' | sort) | grep -E '^ideil-gui-(targets|geometry|stderr)-[0-9]+\.(txt|log)$')"
      if [ -e "$td/ideil-gui-targets-4000000.txt" ] || [ ! -e "$td/ideil-gui-targets-4000000x.txt" ] || [ -n "$left" ] || [ "$ec" != 3 ]; then
        echo "app-flows: FAIL (tmpfiles: stale kept=$([ -e "$td/ideil-gui-targets-4000000.txt" ] && echo yes || echo no), look-alike gone=$([ -e "$td/ideil-gui-targets-4000000x.txt" ] && echo no || echo yes), expect exit $ec, left: $left)"; fail=1
      else summary="$summary tmpfiles:ok"; rm -rf "$w"; fi ;;
    holes)  # a toast's hole in a docked page closes when the toast went while the page was hidden
      # (the empty dark box at the bottom right of a blueprint page): the toast's box, inside the page, in
      # the shot after must be the page's colour (as in the shot with the toast, just above the box), not
      # the window's under the page
      w="$(bpproj)"
      if run web_holes "$w/proj" "$(bpenv "$w")" tests/fixtures/blueprint/A.lean; then
        read -r tx ty tw th < <(sed -n 's/^probe target toast	//p' "$w/proj.run/gui.log" | tail -1)
        # the box's upper half, inset (its lower edge runs past the page's), against the page 6 points above it
        hp="$(python3 -I tests/gui/png_probe.py samept "$out/web_holes_after.png" 1440 "$((tx + 10))" "$((ty + 4))" \
          "$((tx + tw - 12))" "$((ty + th / 2))" "$((tx + 20))" "$((ty - 6))" 6 2>&1)"
        if [ -n "$tx" ] && [ "$tx" != none ] && [ "${hp%% *}" -ge 950 ] 2>/dev/null; then summary="$summary holes:ok($hp)"; rm -rf "$w" "$w.run"
        else echo "app-flows: FAIL (holes: the toast's box ($tx $ty $tw $th) after the toast went: $hp per mille of the page's colour, want >= 950; $out/web_holes_after.png)"; fail=1; fi
      fi
      stop_fakebp "$w" ;;
    recover)  # SECURITY S-11: edit, SIGKILL, open again: the next start restores the copy; it lived only in
      # the scratch settings folder (mode 0700 / 0600), never in the project folder, and a save removed it
      w="$(mktemp -d /tmp/ideil-app-recover.XXXXXX)"; mkdir -p "$w/proj"; renv="IDEIL_ENGINE=off IDEIL_RECOVERY=on IDEIL_HOME=$w/home"
      GUI_DRIVE_PIDFILE="$w/app.pid" GUI_DRIVE_OUT="$out" GUI_DRIVE_WORK="$w/proj" GUI_DRIVE_TIMEOUT=150 GUI_DRIVE_ENV="IDEIL_CHROME=on $renv" \
        bash scripts/gui-drive.sh tests/gui/recover_edit.txt tests/fixtures/ok.lean >/dev/null 2>&1 &
      drive=$!; copy=""
      for _ in $(seq 1 300); do
        copy="$(rcopies "$w/home/recover" | grep -e '-ok\.lean$' | head -1)"; [ -n "$copy" ] && break; sleep 0.1
      done
      sleep 0.5; pid="$(cat "$w/app.pid" 2>/dev/null)"
      [ -n "$pid" ] && kill -9 "$pid"; wait "$drive" 2>/dev/null
      inproj="$(ls -A "$w/proj" | grep -vx -e ok.lean)"
      modes="$(stat -f %Lp "$w/home/recover" 2>/dev/null)/$([ -n "$copy" ] && stat -f %Lp "$(dirname "$copy")")/$([ -n "$copy" ] && stat -f %Lp "$copy")"
      if [ -z "$copy" ] || [ -z "$pid" ] || [ -n "$inproj" ] || [ "$modes" != 700/700/600 ] || grep -q unsaved "$w/proj/ok.lean"; then
        echo "app-flows: FAIL (recover: copy '$copy', pid '$pid', in the project folder '$inproj', modes $modes)"; fail=1
      elif run recover_offer "$w/proj" "$renv" tests/fixtures/ok.lean; then
        if [ -n "$(ls -A "$w/home/recover")" ] || ! grep -q unsaved "$w/proj/ok.lean" || [ -n "$(ls -A "$w/proj" | grep -vx -e ok.lean)" ]; then
          echo "app-flows: FAIL (recover: after the save, left in the recovery folder '$(ls -AR "$w/home/recover")', project '$(ls -A "$w/proj")')"; fail=1
        else summary="$summary recover:ok"; rm -rf "$w" "$w.run"; fi
      fi ;;
    books)  # Open in Scratchpad: a bundled book's code block into the Scratchpad beside a Lean file, then its Run
      # button runs it (Enter does not); on tests/fixtures/web/book-page.html, and on a page of the built Theorem
      # Proving in Lean when scripts/books-build.sh has built it (IDEIL_BOOKS_DIR, default .lake/books), each served
      # as the bundled book; then the fixture as a file, whose link is refused
      tpil="${IDEIL_BOOKS_DIR:-$root/.lake/books}/site/tpil"
      fx="$(mktemp -d /tmp/ideil-app-books-fx.XXXXXX)"; cp tests/fixtures/web/book-page.html "$fx/index.html"
      books_page "fixture" "$fx" "" "42"; rm -rf "$fx"
      if [ -s "$tpil/Dependent-Type-Theory/index.html" ]; then books_page "tpil" "$tpil" "Dependent-Type-Theory/" "ok: "
      else summary="$summary books-tpil:skipped(not built)"; fi
      books_refused ;;
    library)  # the Library on a local file:// source (nothing from the network): Get (licence refused, then
      # accepted), trust on Get, Update, Remove, a link-only item; the folders, the trust file, the browser log
      w="$(mktemp -d /tmp/ideil-app-library.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/src" "$w/work" "$w/work.run" "$w/lib"
      lv="$(sed -n 's/.*:v//p' lean-toolchain)"; gq() { GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 git -C "$w/src" -c user.name=t -c user.email=t@example.invalid -c init.defaultBranch=main "$@"; }
      printf 'import Lake\nopen Lake DSL\npackage book\n' > "$w/src/lakefile.lean"; printf 'leanprover/lean4:v%s\n' "$lv" > "$w/src/lean-toolchain"
      printf 'example : 1 + 1 = 2 := rfl\n' > "$w/src/C01.lean"
      gq init -q && gq add . && gq commit -qm one && gq tag start; c1="$(gq rev-parse HEAD)"
      printf 'example : 2 + 2 = 4 := rfl\n' > "$w/src/C02.lean"; gq add . && gq commit -qm two && gq tag "v$lv"; c2="$(gq rev-parse HEAD)"
      printf '[book]\ntitle = The Book\nauthors = A. Author\nkind = get\nlicence = MIT\nsource = file://%s/src\npage = https://example.invalid/book\nref = start\ncommit = %s\nupdate-tag = v{lean}\nsize = tiny\n\n[notes]\ntitle = Some Notes\nauthors = B. Author\nkind = link\nlicence = none stated\npage = https://example.invalid/notes\n' "$w" "$c1" > "$w/catalogue.txt"
      printf '#!/bin/sh\necho "$1" >> "%s/opened.txt"\n' "$w" > "$w/open.sh"; chmod +x "$w/open.sh"; : > "$w/opened.txt"; : > "$w/trust"
      sed -e "s|@C1@|${c1:0:7}|g" -e "s|@C2@|${c2:0:7}|g" -e "s|@LIB@|$w/lib|g" tests/gui/library_local.txt > "$w/work.run/library_local.txt"
      if run library_local "$w/work" "IDEIL_ENGINE=off IDEIL_LIBRARY=$w/lib IDEIL_LIBRARY_CATALOGUE=$w/catalogue.txt IDEIL_TRUST=$w/trust IDEIL_TRASH=off IDEIL_OPEN_URL=$w/open.sh APP_FLOWS_LIBRARY_OPENED=$w/opened.txt" "$w/work"; then
        left="$(ls -A "$w/lib")"; opened="$(cat "$w/opened.txt")"
        if [ -z "$left" ] && [ "$opened" = "https://example.invalid/notes" ] && [ ! -s "$w/trust" ]; then
          summary="$summary library:get-trust-update-remove"; rm -rf "$w" "$w.run"
        else echo "app-flows: FAIL (library: left in the Library '$(echo $left)', browser '$(echo $opened)', trust '$(cat "$w/trust")')"; fail=1; fi
      fi ;;
    recover-off|recover-nohome)  # no settings folder (IDEIL_HOME=off; HOME unset): the same crash, the copy in the
      # per-user temporary folder (a private TMPDIR here) under ideil-cad-recover/ (0700 / 0600), never in the project
      # folder, the home directory or /tmp itself; restored by the next start (saying where it was), and a save removed it
      w="$(mktemp -d /tmp/ideil-app-recover.XXXXXX)"; mkdir -p "$w/proj" "$w/T"; chmod 700 "$w/T"
      rname="$(python3 -I scripts/app_identity.py get folder)-recover"  # ideil-cad-recover
      rdir="$(cd "$w/T" && pwd -P)/$rname"; renv="IDEIL_ENGINE=off IDEIL_RECOVERY=on TMPDIR=$w/T"; unset_=""
      if [ "$f" = recover-off ]; then renv="$renv IDEIL_HOME=off"; else unset_=HOME; fi
      GUI_DRIVE_PIDFILE="$w/app.pid" GUI_DRIVE_UNSET="$unset_" GUI_DRIVE_OUT="$out" GUI_DRIVE_WORK="$w/proj" GUI_DRIVE_TIMEOUT=150 \
        GUI_DRIVE_ENV="IDEIL_CHROME=on $renv" bash scripts/gui-drive.sh tests/gui/recover_edit.txt tests/fixtures/ok.lean \
        >/dev/null 2>&1 &
      drive=$!; copy=""
      for _ in $(seq 1 300); do
        copy="$(rcopies "$rdir" | grep -e '-ok\.lean$' | head -1)"; [ -n "$copy" ] && break; sleep 0.1
      done
      sleep 0.5; pid="$(cat "$w/app.pid" 2>/dev/null)"
      [ -n "$pid" ] && kill -9 "$pid"; wait "$drive" 2>/dev/null
      inproj="$(ls -A "$w/proj" | grep -vx -e ok.lean)"
      inhome="$(find "$HOME" -name '*-ok.lean' 2>/dev/null)"; intmp="$(ls -d "/tmp/$rname"* /tmp/ideil-recover* 2>/dev/null)"
      modes="$(stat -f %Lp "$rdir" 2>/dev/null)/$([ -n "$copy" ] && stat -f %Lp "$(dirname "$copy")")/$([ -n "$copy" ] && stat -f %Lp "$copy")"
      if [ -z "$copy" ] || [ -z "$pid" ] || [ -n "$inproj$inhome$intmp" ] || [ "$modes" != 700/700/600 ] \
          || grep -q unsaved "$w/proj/ok.lean"; then
        echo "app-flows: FAIL ($f: copy '$copy', pid '$pid', in the project folder '$inproj', home '$inhome', /tmp '$intmp', modes $modes)"
        fail=1
      else
        export GUI_DRIVE_UNSET="$unset_"
        if run recover_offer_nohome "$w/proj" "$renv" tests/fixtures/ok.lean; then
          if [ -n "$(ls -A "$rdir")" ] || ! grep -q unsaved "$w/proj/ok.lean" \
              || [ -n "$(ls -A "$w/proj" | grep -vx -e ok.lean)" ]; then
            echo "app-flows: FAIL ($f: after the save, copies '$(ls -A "$rdir")', project '$(ls -A "$w/proj")')"; fail=1
          else summary="$summary $f:ok"; rm -rf "$w" "$w.run"; fi
        fi
        unset GUI_DRIVE_UNSET
      fi ;;
    saveconflict)  # saving over a file the tab has not seen: the overwrite and the replace questions
      # (tests/gui/save_conflict.txt): the runner deletes ok.lean once the tab has unsaved text, makes another file
      # at its name once the tab said it is gone, and reads the file while the dialog's Cancel holds
      w="$(mktemp -d /tmp/ideil-app-saveconflict.XXXXXX)"; mkdir -p "$w/proj"; printf 'precious\n' > "$w/proj/made.lean"
      mkdir -p "$w/proj.run"; sed "s|@DIR@|$w/proj|g" tests/gui/save_conflict.txt > "$w/proj.run/save_conflict.txt"
      log="$w/proj.run/gui.log"; : > "$log"
      # seen <text> [n]: wait (bounded) until the flow's log has the line (n times)
      seen() { for _ in $(seq 1 400); do [ "$(grep -cF "$1" "$log" 2>/dev/null)" -ge "${2:-1}" ] && return 0; sleep 0.05; done; return 1; }
      ( seen "expect ok: dirty = true" && rm -f "$w/proj/ok.lean" \
        && seen "expect ok: message ~ ok.lean: file deleted on disk" && printf 'external text\n' > "$w/proj/ok.lean" \
        && seen "expect ok: overlay = none" && cat "$w/proj/ok.lean" > "$w/after-cancel" \
        && seen "expect ok: overlay = none" 3 && cat "$w/proj/made.lean" > "$w/after-replace-cancel" ) &
      side=$!
      if run save_conflict "$w/proj" "IDEIL_ENGINE=off" tests/fixtures/ok.lean; then
        wait "$side"
        if [ "$(cat "$w/after-cancel" 2>/dev/null)" != "external text" ] || ! grep -q "^-- mine" "$w/proj/ok.lean" \
            || [ "$(cat "$w/after-replace-cancel" 2>/dev/null)" != "precious" ] || ! grep -q "^def fresh := 7$" "$w/proj/made.lean"; then
          echo "app-flows: FAIL ($f: after Cancel '$(cat "$w/after-cancel" 2>/dev/null)' / '$(cat "$w/after-replace-cancel" 2>/dev/null)', at the end '$(head -1 "$w/proj/ok.lean")' / '$(head -1 "$w/proj/made.lean")')"; fail=1
        else summary="$summary $f:ok"; rm -rf "$w" "$w.run"; fi
      else kill "$side" 2>/dev/null; wait "$side" 2>/dev/null; fi ;;
    saveappears)  # a first save onto a free name where a file appears meanwhile (tests/gui/save_new_appears.txt):
      # the test build's stand-in for another program (IDEIL_SAVE_PLANT) writes fresh.lean after the tab's text is
      # flushed beside it; the save asks, Cancel keeps that file and the tab's text, and no staged file is left
      w="$(mktemp -d /tmp/ideil-app-saveappears.XXXXXX)"; mkdir -p "$w/proj"
      sed "s|@DIR@|$w/proj|g" tests/gui/save_new_appears.txt > "$w/proj/save_new_appears.txt"
      if run save_new_appears "$w/proj" "IDEIL_ENGINE=off IDEIL_SAVE_PLANT=made_meanwhile" tests/fixtures/ok.lean; then
        if [ "$(cat "$w/proj/fresh.lean" 2>/dev/null)" != "made_meanwhile" ] || ls -A "$w/proj" | grep -q '\.save$'; then
          echo "app-flows: FAIL ($f: fresh.lean '$(cat "$w/proj/fresh.lean" 2>/dev/null)', folder '$(ls -A "$w/proj")')"; fail=1
        else summary="$summary $f:ok"; rm -rf "$w"; fi
      fi ;;
    lineendings)  # one end-of-line sequence per document (tests/gui/line_endings.txt): a CRLF file edited and saved
      # stays CRLF; the status item's pick changes it to LF and the next save writes LF for every line
      w="$(mktemp -d /tmp/ideil-app-lineendings.XXXXXX)"; mkdir -p "$w/proj" "$w/src"
      printf 'def a := 1\r\ndef b := 2\r\n' > "$w/src/crlf.lean"
      log="$w/proj.run/gui.log"; mkdir -p "$w/proj.run"; : > "$log"
      # seen <text> [n]: wait (bounded) until the flow's log has the line (n times)
      seen() { for _ in $(seq 1 400); do [ "$(grep -cF "$1" "$log" 2>/dev/null)" -ge "${2:-1}" ] && return 0; sleep 0.05; done; return 1; }
      ( seen "expect ok: message ~ Saved" && cat "$w/proj/crlf.lean" > "$w/after-first" ) &
      side=$!
      if run line_endings "$w/proj" "IDEIL_ENGINE=off" "$w/src/crlf.lean"; then
        wait "$side"
        if [ "$(od -An -c "$w/after-first" 2>/dev/null | tr -s ' ')" != "$(printf 'xdef a := 1\r\ndef b := 2\r\n' | od -An -c | tr -s ' ')" ] \
            || [ "$(od -An -c "$w/proj/crlf.lean" | tr -s ' ')" != "$(printf 'xdef a := 1\ndef b := 2\n' | od -An -c | tr -s ' ')" ]; then
          echo "app-flows: FAIL ($f: after the first save '$(od -An -c "$w/after-first" 2>/dev/null)', at the end '$(od -An -c "$w/proj/crlf.lean")')"; fail=1
        else summary="$summary $f:ok"; rm -rf "$w" "$w.run"; fi
      else kill "$side" 2>/dev/null; wait "$side" 2>/dev/null; fi ;;
    lonecr)  # a file Lean reads differently than the editor shows it (tests/gui/lone_carriage_return.txt): a file
      # with a carriage return that no line feed follows opens with its notice and keeps it through File > Save;
      # LF chosen in the pick of the status bar and a save write the line end
      w="$(mktemp -d /tmp/ideil-app-lonecr.XXXXXX)"; mkdir -p "$w/proj" "$w/src"
      printf 'theorem t : 1 = 1 := by\r  rfl\n' > "$w/src/cr.lean"
      log="$w/proj.run/gui.log"; mkdir -p "$w/proj.run"; : > "$log"
      # seen <text>: wait (bounded) until the flow's log has the line
      seen() { for _ in $(seq 1 400); do grep -qF "$1" "$log" 2>/dev/null && return 0; sleep 0.05; done; return 1; }
      ( seen "expect ok: message ~ Saved" && cat "$w/proj/cr.lean" > "$w/kept" ) &
      side=$!
      if run lone_carriage_return "$w/proj" "IDEIL_ENGINE=off" "$w/src/cr.lean"; then
        wait "$side"
        if [ "$(od -An -c "$w/kept" 2>/dev/null | tr -s ' ')" != "$(printf 'theorem t : 1 = 1 := by\r  rfl\n' | od -An -c | tr -s ' ')" ] \
            || [ "$(od -An -c "$w/proj/cr.lean" | tr -s ' ')" != "$(printf 'theorem t : 1 = 1 := by\n  rfl\n' | od -An -c | tr -s ' ')" ]; then
          echo "app-flows: FAIL ($f: after the first save '$(od -An -c "$w/kept" 2>/dev/null)', at the end '$(od -An -c "$w/proj/cr.lean")')"; fail=1
        else summary="$summary $f:ok"; rm -rf "$w" "$w.run"; fi
      else kill "$side" 2>/dev/null; wait "$side" 2>/dev/null; fi ;;
    hotexit|hotexit-quit)  # hot exit: type into ok.lean, a new file and the scratchpad, then SIGKILL once the three
      # copies are written (hotexit) or the close button at once (hotexit-quit: no dialog, the copies written before the
      # app ends); the next start restores all three with their notices, and the file on disk is untouched
      w="$(mktemp -d /tmp/ideil-app-hotexit.XXXXXX)"; mkdir -p "$w/proj"; renv="IDEIL_ENGINE=off IDEIL_RECOVERY=on IDEIL_HOME=$w/home"
      edit=hotexit_edit; [ "$f" = hotexit-quit ] && edit=hotexit_quit
      GUI_DRIVE_PIDFILE="$w/app.pid" GUI_DRIVE_OUT="$out" GUI_DRIVE_WORK="$w/proj" GUI_DRIVE_TIMEOUT=150 GUI_DRIVE_ENV="IDEIL_CHROME=on $renv" \
        bash scripts/gui-drive.sh "tests/gui/$edit.txt" tests/fixtures/ok.lean >/dev/null 2>&1 &
      drive=$!; n=0; pid="(quit)"
      # copies: the recovery folder's files but a write's temporary file and a refused copy
      copies() { rcopies "$w/home/recover" | grep -c .; }
      if [ "$f" = hotexit ]; then
        for _ in $(seq 1 300); do n="$(copies)"; [ "$n" -ge 3 ] && break; sleep 0.1; done
        sleep 0.5; pid="$(cat "$w/app.pid" 2>/dev/null)"; [ -n "$pid" ] && kill -9 "$pid"
      fi
      wait "$drive" 2>/dev/null; n="$(copies)"
      if [ "$n" != 3 ] || [ -z "$pid" ] || grep -q "kept by hot exit" "$w/proj/ok.lean"; then
        echo "app-flows: FAIL ($f: $n copies, pid '$pid', file '$(head -1 "$w/proj/ok.lean")', log $w/proj.run/gui.log)"; fail=1
      elif run hotexit_restore "$w/proj" "$renv" tests/fixtures/ok.lean; then
        summary="$summary $f:ok"; rm -rf "$w" "$w.run"
      fi
      # hotexit-quit also: the close button and the menu's Quit ask when a copy could not be written (a recovery
      # folder at mode 0500; a file whose name ends in a blank), and the files on disk stay as they were
      if [ "$f" = hotexit-quit ]; then
        w="$(mktemp -d /tmp/ideil-app-hotexit-nocopy.XXXXXX)"; mkdir -p "$w/proj" "$w/home/recover"
        chmod 500 "$w/home/recover"; renv="IDEIL_ENGINE=off IDEIL_RECOVERY=on IDEIL_HOME=$w/home"
        if run hotexit_nocopy "$w/proj" "$renv" tests/fixtures/ok.lean; then
          if ! cmp -s tests/fixtures/ok.lean "$w/proj/ok.lean"; then
            echo "app-flows: FAIL ($f nocopy: the file changed)"; fail=1
          else summary="$summary $f-nocopy:ok"; chmod 700 "$w/home/recover"; rm -rf "$w" "$w.run"; fi
        else chmod 700 "$w/home/recover"; fi
        w="$(mktemp -d /tmp/ideil-app-hotexit-noname.XXXXXX)"; mkdir -p "$w/proj" "$w/src"
        cp tests/fixtures/ok.lean "$w/src/notes.lean "; renv="IDEIL_ENGINE=off IDEIL_RECOVERY=on IDEIL_HOME=$w/home"
        if run hotexit_noname "$w/proj" "$renv" "$w/src/notes.lean "; then
          if [ -n "$(rcopies "$w/home/recover")" ]; then
            echo "app-flows: FAIL ($f noname: copies '$(rcopies "$w/home/recover")')"; fail=1
          else summary="$summary $f-noname:ok"; rm -rf "$w" "$w.run"; fi
        fi
      fi
      ;;
    hotexit-newline)  # a line break typed at the end of a Lean file without a final newline, kept by hot exit; the next
      # start on the folder restores it and Undo gives back the file: a clean tab whose real engine checks the file's
      # own text (an error, never the double tick), the file's bytes as they were, and the toolchain's `lean` rejects
      # them too (tests/gui/final_newline_edit.txt, final_newline_restore.txt)
      w="$(mktemp -d /tmp/ideil-app-newline.XXXXXX)"; mkdir -p "$w/proj" "$w/src"
      printf '%s\n' 'import Lean' 'open Lean' 'theorem t : True := by' '  run_tac' \
        '    unless (← getFileMap).source.endsWith "\n" do' '      throwError "missing final newline"' '  trivial' \
        > "$w/src/Proof.lean"
      printf '%s' '-- end' >> "$w/src/Proof.lean"
      renv="IDEIL_ENGINE=supervised IDEIL_RECOVERY=on IDEIL_HOME=$w/home"
      # the second start gets the folder, not the file: a new copy of the file would be a change on disk
      if run final_newline_edit "$w/proj" "$renv" "$w/src/Proof.lean" &&
          run final_newline_restore "$w/proj" "$renv" "$w/proj"; then
        if ! cmp -s "$w/src/Proof.lean" "$w/proj/Proof.lean"; then
          echo "app-flows: FAIL ($f: the file changed: '$(od -An -c "$w/proj/Proof.lean" | tail -2)')"; fail=1
        elif "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" "$w/proj/Proof.lean" >/dev/null 2>&1; then
          echo "app-flows: FAIL ($f: lean accepts the file the tab shows an error for)"; fail=1
        else summary="$summary $f:ok"; rm -rf "$w" "$w.run"; fi
      fi ;;
    saved-verdict)  # a command that reads the whole file and needs a marker after it: the marker deleted and saved
      # shows the file's error once the saved text is elaborated afresh, and the toolchain's `lean` rejects the file
      # then too; typed again and saved, no error and the tick (tests/gui/fresh_verdict.txt)
      w="$(mktemp -d /tmp/ideil-app-verdict.XXXXXX)"; mkdir -p "$w/proj" "$w/src"
      printf '%s\n' 'import Lean' 'open Lean' 'run_cmd do' \
        '  unless ((← getFileMap).source.splitOn ("MAR" ++ "KER")).length > 1 do' '    throwError "no marker"' \
        'theorem t : True := trivial' '-- MARKER' > "$w/src/Proof.lean"
      # a side check: the file on disk right after the save without the marker, read once the flow says so
      seen() { for _ in $(seq 1 1200); do grep -qF "$1" "$w/proj.run/gui.log" 2>/dev/null && return 0; sleep 0.1; done; return 1; }
      ( seen "expect ok: diags = 1" && cp "$w/proj/Proof.lean" "$w/without-marker.lean" ) &
      side=$!
      if run fresh_verdict "$w/proj" "IDEIL_ENGINE=supervised" "$w/src/Proof.lean"; then
        wait "$side"
        if [ ! -f "$w/without-marker.lean" ] || "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" "$w/without-marker.lean" >/dev/null 2>&1; then
          echo "app-flows: FAIL ($f: lean accepts the saved file the tab showed an error for)"; fail=1
        elif ! "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" "$w/proj/Proof.lean" >/dev/null 2>&1; then
          echo "app-flows: FAIL ($f: lean rejects the saved file the tab showed the double tick for)"; fail=1
        else summary="$summary $f:ok"; rm -rf "$w" "$w.run"; fi
      else kill "$side" 2>/dev/null; wait "$side" 2>/dev/null; fi ;;
    system-quit)  # the system's quit request (the Dock's Quit, a log-out) as the app's own Quit Application Apple event
      # from the test-only c/ideil_selfquit.c (loaded into this hidden instance only, addressed to its own pid, sent
      # once the runner sees the flow's state): a clean window quits at once (tests/gui/system_quit_clean.txt), unsaved
      # text with copies on hot-exits with its copy kept (system_quit_dirty.txt), and with copies off the quit dialog
      # opens and the app stays until its Discard (system_quit_ask.txt)
      w="$(mktemp -d /tmp/ideil-app-sysquit.XXXXXX)"; w="$(cd "$w" && pwd -P)"
      if ! cc -Werror -dynamiclib -framework CoreServices -o "$w/selfquit.dylib" c/ideil_selfquit.c 2>"$w/cc.log"; then
        echo "app-flows: FAIL ($f: the test library did not build: $(tail -3 "$w/cc.log"))"; fail=1
      else
        # sysquit <case> <flow> <state line> <env>: the flow run with the library, the trigger made once gui.log shows
        # <state line>; prints gui-drive's exit code and its output in <case>.out
        sysquit() {
          local c="$1" flow="$2" line="$3" env="$4" drive code
          mkdir -p "$w/$c"
          GUI_DRIVE_OUT="$out" GUI_DRIVE_WORK="$w/$c/proj" GUI_DRIVE_TIMEOUT=150 GUI_DRIVE_ENV="IDEIL_CHROME=on $env \
DYLD_INSERT_LIBRARIES=$w/selfquit.dylib SELFQUIT_WHEN=$w/$c/fire SELFQUIT_LOG=$w/$c/selfquit.log" \
            bash scripts/gui-drive.sh "tests/gui/$flow.txt" tests/fixtures/ok.lean >"$w/$c.out" 2>&1 &
          drive=$!
          for _ in $(seq 1 1200); do grep -q "^expect ok: $line" "$w/$c/proj.run/gui.log" 2>/dev/null && break; sleep 0.1; done
          touch "$w/$c/fire"; wait "$drive"; code=$?; echo "$code"
        }
        r1="$(sysquit clean system_quit_clean "dirty = false" "IDEIL_ENGINE=off IDEIL_RECOVERY=on IDEIL_HOME=$w/clean/home")"
        r2="$(sysquit dirty system_quit_dirty "dirty = true" "IDEIL_ENGINE=off IDEIL_RECOVERY=on IDEIL_HOME=$w/dirty/home")"
        r3="$(sysquit ask system_quit_ask "dirty = true" "IDEIL_ENGINE=off IDEIL_RECOVERY=off")"
        never="  not run: expect 60000 tab = still-running-after-the-quit-request"
        kept=""; for c in $(rcopies "$w/dirty/home/recover"); do grep -q '^-- kept through the system.s quit' "$c" && kept="$c"; done
        if [ "$r1" != 4 ] || ! grep -qx "$never" "$w/clean.out" || ! grep -q "sent, status 0" "$w/clean/selfquit.log"; then
          echo "app-flows: FAIL ($f clean: exit $r1, $(tail -2 "$w/clean.out" | tr '\n' ' '), $(cat "$w/clean/selfquit.log" 2>/dev/null))"; fail=1
        elif [ "$r2" != 4 ] || ! grep -qx "$never" "$w/dirty.out" || [ -z "$kept" ] || cmp -s "$w/dirty/proj/ok.lean" /dev/null \
            || grep -q "kept through" "$w/dirty/proj/ok.lean"; then
          echo "app-flows: FAIL ($f dirty: exit $r2, copy '$kept', $(tail -2 "$w/dirty.out" | tr '\n' ' '))"; fail=1
        elif [ "$r3" != 0 ] || ! grep -q "sent, status 0" "$w/ask/selfquit.log" || grep -q "asked about" "$w/ask/proj/ok.lean"; then
          echo "app-flows: FAIL ($f ask: exit $r3, $(tail -3 "$w/ask.out" | tr '\n' ' '), log $w/ask/proj.run/gui.log)"; fail=1
        else summary="$summary $f:clean-quits,dirty-kept,asks"; rm -rf "$w"; fi
      fi ;;
    quit-names)  # two unsaved files whose names differ only in their middle, in the window of the smallest width:
      # the quit dialog draws each row of its list as one line, the two rows apart, each showing where the names
      # differ (tests/gui/quit_names_apart.txt)
      w="$(mktemp -d /tmp/ideil-app-quit-names.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/proj" "$w/home"
      n1="$(printf 'a%.0s' $(seq 30))X$(printf 'b%.0s' $(seq 30)).lean"; n2="${n1/X/Y}"
      printf 'def a := 1\n' > "$w/$n1"; printf 'def b := 2\n' > "$w/$n2"
      run quit_names_apart "$w/proj" "IDEIL_ENGINE=off IDEIL_RECOVERY=off IDEIL_HOME=$w/home" \
        "$w/$n1" "$w/$n2" && rm -rf "$w" ;;
    close-asks)  # Close Tab on unsaved work (tests/gui/close_asks.txt): the key that asked, pressed twice and held, never
      # answers the question; Enter saves a.lean and Tab with Enter discards the change of b.lean
      w="$(mktemp -d /tmp/ideil-app-close-asks.XXXXXX)"; mkdir -p "$w/proj"
      printf 'def a := 1\n' > "$w/a.lean"; printf 'def b := 2\n' > "$w/b.lean"
      if run close_asks "$w/proj" "IDEIL_ENGINE=off IDEIL_RECOVERY=off" "$w/a.lean" "$w/b.lean"; then
        if [ "$(cat "$w/proj/a.lean")" != "-- mine def a := 1" ] || [ "$(cat "$w/proj/b.lean")" != "def b := 2" ]; then
          echo "app-flows: FAIL ($f: on disk at the end: '$(cat "$w/proj/a.lean")' / '$(cat "$w/proj/b.lean")')"; fail=1
        else summary="$summary $f:ok"; rm -rf "$w"; fi
      fi ;;
    code-rows)  # a Lean file as rows (tests/gui/code_rows.txt): opened by clicks, edited in place, and undo, which
      # lights the row that it changed and closes the one that the undo before it opened
      w="$(mktemp -d /tmp/ideil-app-code-rows.XXXXXX)"; mkdir -p "$w/proj"
      if run code_rows "$w/proj" "" samples/PlateWithHoles.lean; then summary="$summary $f:ok"; rm -rf "$w"; fi ;;
    quit-save-all)  # the quit dialog's default button, Save All, by Enter: two unsaved tabs saved and IDEiL quits,
      # the Scratchpad input's recovery copy the only one left, and the next start restores the input
      # (tests/gui/quit_save_all.txt, tests/gui/quit_save_all_restore.txt); then with recovery copies on and their folder not
      # writable, the Scratchpad's input asked about alone after Save All (tests/gui/quit_save_all_nocopy.txt); then with
      # recovery copies off, likewise (tests/gui/quit_save_all_input_off.txt); then with one file read-only: the other
      # saved, IDEiL stays open
      # and names the file (tests/gui/quit_save_all_one_fails.txt). After each app exited, the runner reads the disk.
      w="$(mktemp -d /tmp/ideil-app-quit-save.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/proj" "$w/home"
      printf 'def a := 1\n' > "$w/a.lean"; printf 'def b := 2\n' > "$w/b.lean"
      # (recovery copies on, and askToSaveOnQuit = on so that the quit asks)
      printf 'version = 1\naskToSaveOnQuit = on\n' > "$w/home/config"
      if run quit_save_all "$w/proj" \
          "IDEIL_ENGINE=off IDEIL_RECOVERY=on IDEIL_HOME=$w/home IDEIL_CONFIG=$w/home/config APP_FLOWS_DIR=$w/proj" \
          "$w/a.lean" "$w/b.lean"; then
        if [ "$(cat "$w/proj/a.lean")" != "-- saved by the quit dialogdef a := 1" ] ||
            [ "$(cat "$w/proj/b.lean")" != "-- saved toodef b := 2" ]; then
          echo "app-flows: FAIL ($f: on disk after the quit: '$(cat "$w/proj/a.lean")' / '$(cat "$w/proj/b.lean")')"; fail=1
        elif [ "$(rcopies "$w/home/recover" | grep -c .)" != 1 ] ||
            ! grep -q '^kind = scratch$' $(rcopies "$w/home/recover") || ! grep -q '^#eval 6 \* 7$' $(rcopies "$w/home/recover"); then
          echo "app-flows: FAIL ($f: the copies after the quit are not the input's alone: $(rcopies "$w/home/recover" | tr '\n' ' '))"; fail=1
        elif ! run quit_save_all_restore "$w/proj" \
            "IDEIL_ENGINE=off IDEIL_RECOVERY=on IDEIL_HOME=$w/home IDEIL_CONFIG=$w/home/config APP_FLOWS_DIR=$w/proj" \
            "$w/a.lean" "$w/b.lean"; then
          :
        else
          summary="$summary $f:saved"; rm -rf "$w" "$w.run"
          w="$(mktemp -d /tmp/ideil-app-quit-save-nocopy.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/proj" "$w/home/recover"
          chmod 500 "$w/home/recover"
          if run quit_save_all_nocopy "$w/proj" "IDEIL_ENGINE=off IDEIL_RECOVERY=on IDEIL_HOME=$w/home APP_FLOWS_DIR=$w/proj" \
              tests/fixtures/ok.lean; then
            if [ "$(head -1 "$w/proj/ok.lean")" != "-- saved although no copy could be written$(head -1 tests/fixtures/ok.lean)" ] ||
                [ "$(tail -n +2 "$w/proj/ok.lean")" != "$(tail -n +2 tests/fixtures/ok.lean)" ]; then
              echo "app-flows: FAIL ($f nocopy: on disk after the quit: '$(head -1 "$w/proj/ok.lean")')"; fail=1
            else summary="$summary $f-nocopy:saved"; chmod 700 "$w/home/recover"; rm -rf "$w" "$w.run"; fi
          else chmod 700 "$w/home/recover"; fi
          w="$(mktemp -d /tmp/ideil-app-quit-save-off.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/proj"
          if run quit_save_all_input_off "$w/proj" "IDEIL_ENGINE=off IDEIL_RECOVERY=off APP_FLOWS_DIR=$w/proj" \
              tests/fixtures/ok.lean; then
            if [ "$(head -1 "$w/proj/ok.lean")" != "-- saved with recovery copies off$(head -1 tests/fixtures/ok.lean)" ]; then
              echo "app-flows: FAIL ($f copies off: on disk after the quit: '$(head -1 "$w/proj/ok.lean")')"; fail=1
            else summary="$summary $f-copies-off:saved"; rm -rf "$w" "$w.run"; fi
          fi
          w="$(mktemp -d /tmp/ideil-app-quit-save-fails.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/proj"
          printf 'def a := 1\n' > "$w/a.lean"; printf 'def b := 2\n' > "$w/b.lean"; chmod 444 "$w/b.lean"
          if run quit_save_all_one_fails "$w/proj" "IDEIL_ENGINE=off APP_FLOWS_DIR=$w/proj" "$w/a.lean" "$w/b.lean"; then
            if [ "$(cat "$w/proj/a.lean")" != "-- saved by the quit dialogdef a := 1" ] ||
                [ "$(cat "$w/proj/b.lean")" != "def b := 2" ]; then
              echo "app-flows: FAIL ($f one-fails: on disk after the quit: '$(cat "$w/proj/a.lean")' / '$(cat "$w/proj/b.lean")')"; fail=1
            else summary="$summary $f-one-fails:ok"; chmod 644 "$w/b.lean" "$w/proj/b.lean"; rm -rf "$w" "$w.run"; fi
          else chmod 644 "$w/b.lean" "$w/proj/b.lean" 2>/dev/null; fi
        fi
      fi ;;
    trust)  # SECURITY S-1: a Lake project whose lakefile and Marker.lean write markers when elaborated, in a git
      # repository, with `git` on PATH through a logging shim. Restricted (an empty trust file): open, tree, search,
      # preview, build, blueprint, git refresh, restart leave no marker, no .lake, no git call and no lake, git or
      # worker process (the app's descendants, sampled every 50 ms; the worker is ideil-engine, or ideil-engine-rt on
      # the toolchain's shared runtime). Trusted (the folder in the file): all of them run.
      w="$(mktemp -d /tmp/ideil-app-trust.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/proj" "$w/marks" "$w/src" "$w/shim"
      printf 'import Lake\nopen Lake DSL\n\n#eval (IO.FS.writeFile "%s/lakefile" "x" : IO Unit)\n\npackage marker\nlean_lib Marker\n' "$w/marks" > "$w/proj/lakefile.lean"
      printf 'leanprover/lean4:v4.36.0\n' > "$w/proj/lean-toolchain"
      printf '# Marker\n\nA project whose code writes a marker when it runs.\n' > "$w/src/README.md"
      printf '#eval (do IO.FS.writeFile "%s/engine" "x"; pure "marker written" : IO String)\n' "$w/marks" > "$w/src/Marker.lean"
      cp "$w/src/README.md" "$w/src/Marker.lean" "$w/proj/"
      ( cd "$w/proj" && GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 git -c init.defaultBranch=main init -q \
        && GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 git add . \
        && GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 git -c user.name=t -c user.email=t@example.invalid commit -qm one ) || { echo "app-flows: FAIL (trust: fixture)"; fail=1; }
      printf '#!/bin/sh\necho "$*" >> "%s/git.log"\nexec %s "$@"\n' "$w" "$(command -v git)" > "$w/shim/git"; chmod +x "$w/shim/git"
      : > "$w/trust-empty"; printf '%s\n' "$w/proj" > "$w/trust"
      # trust_sample <out>: the app's descendants' names, every 50 ms, while the app runs
      trust_sample() {
        local pid="" i
        for i in $(seq 1 600); do pid="$(pgrep -f "ideil-gui .*$w/proj/Marker.lean" | head -1)"; [ -n "$pid" ] && break; sleep 0.05; done
        [ -n "$pid" ] || { echo "no-app" >> "$1"; return; }
        while kill -0 "$pid" 2>/dev/null; do
          ps -A -o pid=,ppid=,comm= | awk -v root="$pid" '{ par[$1]=$2; name[$1]=$3 } END { for (p in par) { q=p; while (q in par && q != root && q > 1) q=par[q]; if (q == root && p != root) { n=name[p]; sub(/.*\//, "", n); print n } } }' >> "$1"
          sleep 0.05
        done
      }
      tenv="IDEIL_ENGINE=supervised IDEIL_GIT=on PATH=$w/shim:${IDEIL_SUITE_TOOLCHAIN_DIR:-}/bin:$ELAN_HOME/bin:/usr/bin:/bin:/usr/sbin:/sbin"  # no spaces: GUI_DRIVE_ENV is split at them
      trust_sample "$w/children-restricted.txt" & sp=$!
      run trust_restricted "$w/proj" "$tenv IDEIL_TRUST=$w/trust-empty" "$w/src/Marker.lean" "$w/src/README.md"; rr=$?
      wait "$sp"
      kids="$(sort -u "$w/children-restricted.txt" 2>/dev/null | grep -E '^(lake|git|lean|ideil-engine|ideil-engine-rt)$' | tr '\n' ' ')"
      left="$(ls -A "$w/marks"; ls -A "$w/proj" | grep -E '^(\.lake|lake-manifest\.json)$')"
      gitcalls="$([ -f "$w/git.log" ] && wc -l < "$w/git.log" | tr -d ' ' || echo 0)"
      if [ "$rr" != 0 ]; then :
      elif [ -n "$left" ] || [ "$gitcalls" != 0 ] || [ -n "$kids" ] || grep -q no-app "$w/children-restricted.txt" 2>/dev/null; then
        echo "app-flows: FAIL (trust restricted: left '$(echo $left)', git calls $gitcalls, processes '$kids')"; fail=1
      else
        # the prompt answered by mouse (Stay restricted, then the banner's Trust…, then Trust): the record is
        # the project's canonical path, and the engine starts at once
        : > "$w/trust-answer"; trust_sample "$w/children-answer.txt" & sp=$!
        if run trust_answer "$w/proj" "$tenv IDEIL_TRUST=$w/trust-answer" "$w/src/Marker.lean"; then
          wait "$sp"; kids="$(sort -u "$w/children-answer.txt" | grep -E '^(lake|git|ideil-engine|ideil-engine-rt)$' | tr '\n' ' ')"
          if [ "$(cat "$w/trust-answer")" = "$w/proj" ] && [ -f "$w/marks/engine" ] && echo "$kids" | grep -q ideil-engine; then
            summary="$summary trust:answered-trust-ran($(echo $kids))"
          else echo "app-flows: FAIL (trust answered: record '$(cat "$w/trust-answer")', markers '$(ls -A "$w/marks" | tr '\n' ' ')', processes '$kids')"; fail=1; fi
        else wait "$sp"; fi
        rm -rf "$w/marks"/* "$w/proj/.lake" "$w/proj/lake-manifest.json"; : > "$w/git.log"
        trust_sample "$w/children-trusted.txt" & sp=$!
        if run trust_trusted "$w/proj" "$tenv IDEIL_TRUST=$w/trust" "$w/src/Marker.lean"; then
          wait "$sp"; kids="$(sort -u "$w/children-trusted.txt" | grep -E '^(lake|git|ideil-engine|ideil-engine-rt)$' | tr '\n' ' ')"
          if [ -f "$w/marks/engine" ] && [ -f "$w/marks/lakefile" ] && [ -s "$w/git.log" ] && echo "$kids" | grep -q ideil-engine; then
            summary="$summary trust:restricted-clean,trusted-ran($(echo $kids))"; [ "$fail" = 0 ] && rm -rf "$w" "$w.run"
          else echo "app-flows: FAIL (trust trusted: markers '$(ls -A "$w/marks" | tr '\n' ' ')', git calls $(wc -l < "$w/git.log" 2>/dev/null), processes '$kids')"; fail=1; fi
        else wait "$sp"; fi
      fi
      # the fake blueprint project with its built site and an empty trust file: restricted mode
      # serves and shows no site (Blueprint: Open leads to the prompt); after Trust (by mouse) the site is served and shown
      w="$(bpproj)"; : > "$w/trust-empty"
      if run trust_site "$w/proj" "$(bpenv "$w") IDEIL_TRUST=$w/trust-empty" tests/fixtures/blueprint/A.lean; then
        summary="$summary trust:site-refused-then-served"; rm -rf "$w" "$w.run"; fi
      ;;
    hostile)  # the trust audit: the hostile project of tests/gui/hostile-project.sh (a lakefile, a Lean file, git's
      # configuration and hooks, a blueprint and a figure that reach outside, links out of the tree, files named like
      # options, a file under a folder that names another toolchain). Restricted (an empty trust file, Stay
      # restricted): every path that builds, elaborates, extracts, generates, serves or reads
      # (hostile_restricted), then the next start's session restore, recovery copy and Open Recent
      # (hostile_restore): no marker, no FIFO opened, no outside file read (access times), no start of git, lake,
      # lean, elan or an engine worker in the app's own record of every process it starts (IDEIL_SPAWN_LOG: the
      # program as started, so a tool run by full path is seen), no such process under the instance (sampled by its
      # pid), and the terminal's shell outside the folder with nothing of the folder on its PATH. Trusted
      # (hostile_trusted): what the prompt named runs (the lakefile, the file), nothing else (git's monitor,
      # filters, text converter and hooks; the lakefile's script; the file's `initialize`). Then the detectors
      # themselves (hostile_hole*): the restricted project once per trust gate with that gate alone left open
      # (IDEIL_TRUST_HOLE, a test-build switch), and the gate's detector must fire: the engine (Lake's lookup and
      # the worker), the build and git (each in a flow that waits for the marker or the logged call, so load
      # cannot end the run first), the image manifest, the symbol index. (The TeX files' bounds and the blueprint
      # gate are opened the same way by unit checks, LeanTests/HostileFolder.lean: the reducer asks for no macros
      # in a restricted folder and the hostile project has no build for the generator or the extraction to read,
      # so the flow cannot reach them.)
      w="$(mktemp -d /tmp/ideil-app-hostile.XXXXXX)"; w="$(cd "$w" && pwd -P)"
      # hostile_setup <dir>: the fixture, the PATH shims, the terminal's stand-in shell and the trust files in <dir>
      hostile_setup() {
        local d="$1" t
        bash tests/gui/hostile-project.sh "$d" || return 1
        mkdir -p "$d/shim" "$d/home"
        for t in git lake lean elan; do
          if [ "$t" = git ]; then printf '#!/bin/sh\necho "git $*" >> "%s/calls.log"\nexec %s "$@"\n' "$d" "$(command -v git)" > "$d/shim/git"
          else printf '#!/bin/sh\necho "%s $*" >> "%s/calls.log"\nexit 1\n' "$t" "$d" > "$d/shim/$t"; fi
          chmod +x "$d/shim/$t"
        done
        printf '#!/bin/sh\nprintf "%%s\\n" "$PATH" > "%s/termpath"\npwd -P > "%s/termcwd"\nexit 0\n' "$d" "$d" > "$d/termshell.sh"; chmod +x "$d/termshell.sh"
        : > "$d/trust-empty"; printf '%s\n' "$d/proj" > "$d/trust"
        for f in $(outside_files "$d"); do stat -f '%a' "$f" > "$f.atime0"; done 2>/dev/null
      }
      # hostile_stop <dir>: end the fixture's FIFO writers that still wait (pids this run started, each checked to
      # be the fixture's own shell before it is signalled)
      hostile_stop() { local q; for q in $(cat "$1/watch.pids" 2>/dev/null); do
        ps -o command= -p "$q" 2>/dev/null | grep -q 'hostile-project.sh' && kill "$q" 2>/dev/null; done; }
      # outside_files <dir>: the outside files a read would touch
      outside_files() { echo "$1/outside/secret.tex $1/outside/Secret.lean $1/outside/lib/Far.ilean $1/outside/pkg/.lake/build/lib/lean/Evil.ilean $1/outside/rules $1/outside/dir/inside-a-linked-folder.md $1/manifest.json $1/outside/figs/manifest.json"; }
      # read_out <dir>: the outside files whose access time moved (a read)
      read_out() { local f; for f in $(outside_files "$1"); do [ "$(stat -f '%a' "$f")" = "$(cat "$f.atime0" 2>/dev/null)" ] || printf '%s ' "${f#$1/}"; done; }
      # hostile_sample <dir> <out>: the executables of the instance's descendants every 50 ms while it runs; the
      # instance is the one whose pid the driver wrote (GUI_DRIVE_PIDFILE), never a search by name
      hostile_sample() {
        local pid="" i
        for i in $(seq 1 600); do pid="$(cat "$1/app.pid" 2>/dev/null)"; [ -n "$pid" ] && break; sleep 0.05; done
        [ -n "$pid" ] || { echo "no-app" >> "$2"; return; }
        while kill -0 "$pid" 2>/dev/null; do
          ps -A -o pid=,ppid=,comm= | awk -v root="$pid" '{ par[$1]=$2; name[$1]=$3 } END { for (p in par) { q=p; while (q in par && q != root && q > 1) q=par[q]; if (q == root && p != root) print name[p] } }' >> "$2"
          sleep 0.05
        done
      }
      tools='(lake|git|lean|elan|ideil-engine|ideil-engine-rt)'
      # hostile_env <dir>: the app's settings for the fixture in <dir> (no spaces in a value)
      hostile_env() { echo "IDEIL_ENGINE=supervised IDEIL_GIT=on IDEIL_RECOVERY=on IDEIL_HOME=$1/home IDEIL_SESSION=$1/home/sessions IDEIL_RECENT=$1/home/recent IDEIL_SHELL=$1/termshell.sh IDEIL_SPAWN_LOG=$1/spawns.log PATH=$1/shim:${IDEIL_SUITE_TOOLCHAIN_DIR:-}/bin:/usr/bin:/bin:/usr/sbin:/sbin"; }
      # hostile_started <dir>: the tools among the programs the app started, by its own record (any path)
      hostile_started() { cut -f1 "$1/spawns.log" 2>/dev/null | grep -E "(^|/)$tools\$" | sed 's|.*/||' | sort -u | tr '\n' ' '; }
      # hostile_kids <dir> <label>: the tools among the instance's sampled descendants (by executable path)
      hostile_kids() { sort -u "$1/children-$2.txt" 2>/dev/null | grep -E "(^|/)$tools\$" | sed 's|.*/||' | sort -u | tr '\n' ' '; }
      # hostile_run <dir> <label> <flow> <trust file> [files...]: one run of a flow on the fixture, sampled
      hostile_run() {
        local d="$1" label="$2" flow="$3" trust="$4" sp rr; shift 4
        rm -f "$d/app.pid"
        hostile_sample "$d" "$d/children-$label.txt" & sp=$!
        GUI_DRIVE_PIDFILE="$d/app.pid" run "$flow" "$d/proj" "$(hostile_env "$d") IDEIL_TRUST=$trust ${HOSTILE_EXTRA:-}" "$d/proj" "$@"; rr=$?
        wait "$sp"; return $rr
      }
      # hostile_clean <dir> <label>: FAIL unless nothing of the folder ran and nothing outside it was opened or read
      hostile_clean() {
        local d="$1" kids left started; kids="$(hostile_kids "$d" "$2")"; started="$(hostile_started "$d")"
        left="$(ls -A "$d/marks" "$d/opened" | grep -v ':$' | grep . | tr '\n' ' ')"
        if [ -n "$left" ] || [ -s "$d/calls.log" ] || [ -n "$kids" ] || [ -n "$started" ] || [ -n "$(read_out "$d")" ] || [ -e "$d/proj/lake-manifest.json" ] \
            || grep -q no-app "$d/children-$2.txt" 2>/dev/null || [ ! -s "$d/spawns.log" ] \
            || { [ -f "$d/termpath" ] && tr ':' '\n' < "$d/termpath" | grep -q "^$d/proj"; } \
            || { [ -f "$d/termcwd" ] && grep -q "^$d/proj" "$d/termcwd"; }; then
          echo "app-flows: FAIL (hostile $2: markers or opens '$left', calls '$(cat "$d/calls.log" 2>/dev/null | tr '\n' ';')', started '$started', processes '$kids', outside files read '$(read_out "$d")', terminal PATH '$(cat "$d/termpath" 2>/dev/null)' cwd '$(cat "$d/termcwd" 2>/dev/null)', spawn record $(wc -l < "$d/spawns.log" 2>/dev/null) lines)"; fail=1; return 1
        fi
        return 0
      }
      # hostile_fired <dir> <gate>: whether the detector of <gate> fired in the run of <dir> (what it saw, on stdout)
      hostile_fired() {
        local d="$1" started; started="$(hostile_started "$d")"
        case "$2" in
          engine)  # two cells: Lake's lookup ran the lakefile; the worker started and elaborated the file
            [ -f "$d/marks/lakefile" ] && echo "$started" | grep -q lake && echo "$started" | grep -q ideil-engine && [ -f "$d/marks/engine" ] \
              && echo "lookup: marker lakefile, started lake; worker: started $(echo "$started" | tr ' ' '\n' | grep ideil-engine | head -1), marker engine" ;;
          lake) [ -f "$d/marks/lakefile" ] && echo "$started" | grep -q lake && ! echo "$started" | grep -q ideil-engine \
              && echo "build: marker lakefile, started lake, no engine" ;;
          git) [ -s "$d/calls.log" ] && echo "$started" | grep -q git && echo "git: $(wc -l < "$d/calls.log" | tr -d ' ') calls through the shim, started git" ;;
          image)  # two cells: the manifest above the folder, and the one beside a figure in a linked folder outside
            read_out "$d" | tr ' ' '\n' | grep -qx 'manifest.json' && read_out "$d" | grep -q 'outside/figs/manifest.json' \
              && echo "image: read the manifest.json above the folder and the one through the linked folder" ;;
          symbols) read_out "$d" | grep -Eq 'Far.ilean|Evil.ilean' && echo "symbols: read $(read_out "$d" | tr ' ' '\n' | grep ilean | tr '\n' ' ')" ;;
          *) return 1 ;;
        esac
      }
      if ! hostile_setup "$w"; then echo "app-flows: FAIL (hostile: fixture)"; fail=1; else
      if hostile_run "$w" restricted hostile_restricted "$w/trust-empty" "$w/src/Marker.lean" "$w/src/README.md" && hostile_clean "$w" restricted; then
        [ -f "$w/termpath" ] || { echo "app-flows: FAIL (hostile: the terminal panel's shell did not start)"; fail=1; }
        [ -s "$w/termcwd" ] || { echo "app-flows: FAIL (hostile: the shell's folder was not recorded)"; fail=1; }
        if hostile_run "$w" restore hostile_restore "$w/trust-empty" && hostile_clean "$w" restore; then
          if ls "$w/proj" | grep -q 'ideil-recover'; then echo "app-flows: FAIL (hostile: a recovery copy inside the folder)"; fail=1; fi
          if hostile_run "$w" trusted hostile_trusted "$w/trust" "$w/src/Marker.lean"; then
            kids="$(hostile_kids "$w" trusted)"; started="$(hostile_started "$w")"
            ran="$(ls -A "$w/marks" | tr '\n' ' ')"
            bad="$(ls -A "$w/marks" | grep -E '^(fsmonitor|clean|smudge|process|textconv|hook|script|initialize)$' | tr '\n' ' ')"
            if [ -f "$w/marks/lakefile" ] && [ -f "$w/marks/engine" ] && [ -z "$bad" ] && echo "$kids$started" | grep -q ideil-engine && echo "$started" | grep -q lake; then
              summary="$summary hostile:restricted-clean,restore-clean,trusted-ran($ran)"
            else echo "app-flows: FAIL (hostile trusted: markers '$ran', not allowed '$bad', processes '$kids', started '$started')"; fail=1; fi
          fi
        fi
      fi
      hostile_stop "$w"
      # the detectors: one gate open at a time, each must fire (a fresh fixture each: markers and access times)
      if [ "$fail" = 0 ]; then
        fired=""
        for gate in engine lake git image symbols; do
          h="$(mktemp -d "/tmp/ideil-app-hostile-$gate.XXXXXX")"; h="$(cd "$h" && pwd -P)"
          if ! hostile_setup "$h"; then echo "app-flows: FAIL (hostile $gate: fixture)"; fail=1; rm -rf "$h"; continue; fi
          sfail="$fail"; ssum="$summary"
          # a gate whose evidence takes a program's time has a flow that waits for it (the marker, the logged call)
          case "$gate" in engine) hflow=hostile_hole_engine ;; lake) hflow=hostile_hole_lake ;;
            git) hflow=hostile_hole_git ;; *) hflow=hostile_hole ;; esac
          HOSTILE_EXTRA="IDEIL_TRUST_HOLE=$gate HOSTILE_DIR=$h" hostile_run "$h" "hole" "$hflow" "$h/trust-empty" "$h/src/Marker.lean" "$h/src/README.md" >/dev/null 2>&1
          fail="$sfail"; summary="$ssum"  # the flow's own result is not the point: its detector is
          hostile_stop "$h"
          if saw="$(hostile_fired "$h" "$gate")" && [ -n "$saw" ]; then fired="$fired $gate"; echo "app-flows: hostile detector $gate fired ($saw)"; rm -rf "$h"
          else echo "app-flows: FAIL (hostile: with the $gate gate open its detector did not fire: markers '$(ls -A "$h/marks" | tr '\n' ' ')', started '$(hostile_started "$h")', calls $(cat "$h/calls.log" 2>/dev/null | wc -l | tr -d " "), read '$(read_out "$h")', opened '$(ls -A "$h/opened" | tr '\n' ' ')'; kept $h)"; fail=1; fi
        done
        summary="$summary hostile-detectors:$(echo $fired | tr ' ' ',')"
      fi
      [ "$fail" = 0 ] && rm -rf "$w" "$w.run"
      fi ;;
    trust-fsmonitor)  # workspace trust and a repository's own configuration: a repository whose core.fsmonitor names a
      # program that writes a marker (a plain `git status` there writes it: the fixture is live). Restricted (an empty
      # trust file): the prompt names the repository, git is never called, the monitor never runs. Trusted (the folder
      # in the file): git runs, and the monitor still does not (IDEiL passes -c core.fsmonitor=false to every call).
      w="$(mktemp -d /tmp/ideil-app-fsmon.XXXXXX)"; w="$(cd "$w" && pwd -P)"; mkdir -p "$w/repo" "$w/marks" "$w/src" "$w/shim"
      printf '#!/bin/sh\necho "$*" >> "%s/fsmonitor"\nexit 1\n' "$w/marks" > "$w/fsmon.sh"; chmod +x "$w/fsmon.sh"
      printf '# Monitor\n\nA repository whose git configuration runs a program.\n' > "$w/src/README.md"; cp "$w/src/README.md" "$w/repo/"
      # g <args…>: git in the fixture repository, without the user's or the system's configuration
      g() { GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 git -C "$w/repo" "$@"; }
      { g -c init.defaultBranch=main init -q && g add . && g -c user.name=t -c user.email=t@example.invalid commit -qm one \
        && g config core.fsmonitor "$w/fsmon.sh"; } || { echo "app-flows: FAIL (trust-fsmonitor: fixture)"; fail=1; }
      g status >/dev/null 2>&1
      if [ ! -s "$w/marks/fsmonitor" ]; then echo "app-flows: FAIL (trust-fsmonitor: a plain git status did not run the monitor)"; fail=1
      else
        rm -f "$w/marks/fsmonitor"
        printf '#!/bin/sh\necho "$*" >> "%s/git.log"\nexec %s "$@"\n' "$w" "$(command -v git)" > "$w/shim/git"; chmod +x "$w/shim/git"
        : > "$w/trust-empty"; printf '%s\n' "$w/repo" > "$w/trust"
        fenv="IDEIL_ENGINE=off IDEIL_GIT=on PATH=$w/shim:${IDEIL_SUITE_TOOLCHAIN_DIR:-}/bin:$ELAN_HOME/bin:/usr/bin:/bin:/usr/sbin:/sbin"  # no spaces: GUI_DRIVE_ENV is split at them
        if run trust_fsmonitor_restricted "$w/repo" "$fenv IDEIL_TRUST=$w/trust-empty" "$w/repo" "$w/src/README.md"; then
          gitcalls="$([ -f "$w/git.log" ] && wc -l < "$w/git.log" | tr -d ' ' || echo 0)"
          if [ "$gitcalls" != 0 ] || [ -e "$w/marks/fsmonitor" ]; then
            echo "app-flows: FAIL (trust-fsmonitor restricted: git calls $gitcalls, monitor '$(cat "$w/marks/fsmonitor" 2>/dev/null)')"; fail=1
          elif run trust_fsmonitor_trusted "$w/repo" "$fenv IDEIL_TRUST=$w/trust" "$w/repo" "$w/src/README.md"; then
            if [ -s "$w/git.log" ] && [ ! -e "$w/marks/fsmonitor" ]; then
              summary="$summary trust-fsmonitor:restricted-no-git,trusted-git($(wc -l < "$w/git.log" | tr -d ' '))-no-monitor"; rm -rf "$w" "$w.run"
            else echo "app-flows: FAIL (trust-fsmonitor trusted: git calls $(wc -l < "$w/git.log" 2>/dev/null), monitor '$(cat "$w/marks/fsmonitor" 2>/dev/null)')"; fail=1; fi
          fi
        fi
      fi ;;
    bidi)  # SECURITY S-10: bidirectional and invisible characters shown as markers, one Problems row
      w="$(mktemp -d /tmp/ideil-app-bidi.XXXXXX)"
      run bidi_markers "$w" "IDEIL_ENGINE=off" tests/fixtures/bidi.lean && rm -rf "$w" "$w.run" ;;
    bundle-books)  # the bundled Reference offline in a bundle's own app: the listing, a link inside, the page
      # path, no request leaving the local server, Open in Scratchpad, the tutorials link to the browser, the
      # Library's rows; the browser log holds exactly the tutorials' address
      app="${IDEIL_BUNDLE_APP:-$root/dist/test/$(python3 -I "$root/scripts/app_identity.py" get bundle)}"
      if [ ! -d "$app/Contents/Resources/books/reference" ]; then
        echo "app-flows: FAIL (bundle-books: no bundled Reference in $app)"; fail=1
      else
        w="$(mktemp -d /tmp/ideil-app-bundle-books.XXXXXX)"; w="$(cd "$w" && pwd -P)"
        printf '#!/bin/sh\necho "$1" >> "%s/opened.txt"\n' "$w" > "$w/open.sh"; chmod +x "$w/open.sh"; : > "$w/opened.txt"
        export GUI_DRIVE_BIN="$app/Contents/MacOS/IDEiL"
        if run bundle_books "$w" "IDEIL_ENGINE=supervised IDEIL_SCRATCH_HISTORY=off IDEIL_OPEN_URL=$w/open.sh BOOKS_OPENED=$w/opened.txt" tests/fixtures/ok.lean; then
          opened="$(cat "$w/opened.txt")"
          if [ "$opened" = "https://lean-lang.org/doc/tutorials/4.36.0/" ]; then rm -rf "$w" "$w.run"
          else echo "app-flows: FAIL (bundle-books: the browser got '$(echo $opened)', want the tutorials' address once)"; fail=1; fi
        fi
        unset GUI_DRIVE_BIN
      fi ;;
    bundle-proved)  # Help ▸ Proved Properties in a bundle's own app (not in the default: it runs a built bundle,
      # IDEIL_BUNDLE_APP, default dist/test/IDEiL-CAD.app), with no IDEIL_DOCS: the chapter that the bundle script wrote
      # into the bundle's manual, opened as an ordinary page that says a bundle is not a release, Back and Forward
      # to the manual's first page, no words of the toolbar's own about it (tests/gui/proved_chapter_bundle.txt)
      app="${IDEIL_BUNDLE_APP:-$root/dist/test/$(python3 -I "$root/scripts/app_identity.py" get bundle)}"
      if [ ! -f "$app/Contents/Resources/docs/html-multi/Proved-Properties/index.html" ]; then
        echo "app-flows: FAIL (bundle-proved: no Proved Properties chapter in $app)"; fail=1
      else
        w="$(mktemp -d /tmp/ideil-app-bundle-proved.XXXXXX)"; w="$(cd "$w" && pwd -P)"
        export GUI_DRIVE_BIN="$app/Contents/MacOS/IDEiL"
        run proved_chapter_bundle "$w" "IDEIL_ENGINE=off IDEIL_BOOKS=off" tests/fixtures/ok.lean && rm -rf "$w" "$w.run"
        unset GUI_DRIVE_BIN
      fi ;;
    launch-elan)  # IDEiL.app opened on a folder whose lean-toolchain names a toolchain that is not installed: before
      # trust is chosen nothing of elan's runs, in the folder or anywhere. The app is IDEIL_BUNDLE_APP when it is set
      # (a real bundle from scripts/bundle-app.sh), else a stand-in bundle around the test build.
      # An empty elan home permits editing and saving with checks unavailable. A scratch ELAN_HOME
      # whose bin/lean, bin/lake and bin/elan are stubs that log their working directory and arguments and exit
      # (nothing can be downloaded), whose own toolchain is a link to the checkout's; a PATH without elan's; the
      # folder untrusted. Three runs: the lean-toolchain in the folder; only in its parent; in the folder with the
      # terminal panel opened before the prompt is answered, where PATH must hold no folder of the project and no
      # toolchain but IDEiL's own, and `lean --version` must run IDEiL's own lean
      w="$(mktemp -d /tmp/ideil-app-launch-elan.XXXXXX)"; w="$(cd "$w" && pwd -P)"
      mkdir -p "$w/elan/bin" "$w/elan/toolchains"
      if [ -n "${IDEIL_BUNDLE_APP:-}" ]; then
        [ -x "$IDEIL_BUNDLE_APP/Contents/MacOS/IDEiL" ] || { echo "app-flows: FAIL (launch-elan: no app at $IDEIL_BUNDLE_APP)"; fail=1; }
        export GUI_DRIVE_BIN="$IDEIL_BUNDLE_APP/Contents/MacOS/IDEiL"
      else
        app="$w/Launch.app"; mkdir -p "$app/Contents/MacOS"
        cp -c .lake/build/bin/ideil-gui "$app/Contents/MacOS/IDEiL"
        printf '%s\n' '<?xml version="1.0" encoding="UTF-8"?>' '<plist version="1.0"><dict>' \
          '<key>CFBundleExecutable</key><string>IDEiL</string>' \
          '<key>CFBundleIdentifier</key><string>org.ideil.test.launch-elan</string>' \
          '<key>CFBundlePackageType</key><string>APPL</string></dict></plist>' > "$app/Contents/Info.plist"
        export GUI_DRIVE_BIN="$app/Contents/MacOS/IDEiL"
      fi
      own="$(sed 's|/|--|g; s|:|---|g' lean-toolchain)"
      ln -s "${IDEIL_SUITE_TOOLCHAIN_DIR:-$HOME/.elan/toolchains/$own}" "$w/elan/toolchains/$own"
      for t in lean lake elan; do
        printf '#!/bin/sh\necho "%s $(pwd -P) $*" >> "%s/calls.log"\nexit 1\n' "$t" "$w" > "$w/elan/bin/$t"
        chmod +x "$w/elan/bin/$t"
      done
      # launch_case <label> <folder holding the lean-toolchain: proj|top> <script>: one launch on $w/<label>/top/proj
      launch_case() {
        local c="$w/$1"; mkdir -p "$c/top/proj" "$c/work"; : > "$w/calls.log"; : > "$c/trust-empty"
        echo 'leanprover/lean4:v4.0.0-ideil-not-installed' > "$c/top/$([ "$2" = top ] || echo proj/)lean-toolchain"
        printf 'def a := 1\n' > "$c/top/proj/A.lean"; printf 'import Lake\nopen Lake DSL\npackage proj\n' > "$c/top/proj/lakefile.lean"
        run "$3" "$c/work" "ELAN_HOME=$w/elan IDEIL_TRUST=$c/trust-empty PATH=/usr/bin:/bin:/usr/sbin:/sbin" "$c/top/proj" || return 1
        if [ -s "$w/calls.log" ] || [ -s "$c/trust-empty" ]; then
          echo "app-flows: FAIL (launch-elan $1: before trust, elan's tools ran or a record was written:"; sed 's/^/    /' "$w/calls.log" "$c/trust-empty"; echo ")"
          fail=1; return 1
        fi
      }
      ok=1
      mkdir -p "$w/offline/work" "$w/offline/empty"
      printf 'def x := 1\n' > "$w/offline/Edit.lean"
      if ! run launch_without_lean "$w/offline/work" \
          "ELAN_HOME=$w/offline/empty LEAN_SYSROOT=$w/offline/empty PATH=/usr/bin:/bin IDEIL_ENGINE=supervised" \
          "$w/offline/Edit.lean" || ! grep -qxF -- '-- saveddef x := 1' "$w/offline/work/Edit.lean"; then
        echo "app-flows: FAIL (launch-elan: cannot save without Lean)"; fail=1; ok=0
      fi
      launch_case folder proj launch_elan || ok=0
      launch_case parent top launch_elan || ok=0
      sed "s|@OUT@|$w/term|g" tests/gui/launch_elan_term.txt > "$w/launch_elan_term.txt"; mkdir -p "$w/term/work"
      cp "$w/launch_elan_term.txt" "$w/term/work/"
      if launch_case term proj launch_elan_term; then
        tpath="$(sed -n 's/^PATH=//p' "$w/term/path.txt")"; tver="$(cat "$w/term/leanver.txt" 2>/dev/null)"
        bad="$(echo "$tpath" | tr ':' '\n' | grep -E "^$w/term/top|/toolchains/" | grep -vF "/toolchains/$own/bin")"
        if [ -z "$tpath" ] || [ -n "$bad" ] || ! echo "$tver" | grep -qF "Lean (version $(sed 's/.*:v//' lean-toolchain),"; then
          echo "app-flows: FAIL (launch-elan term: PATH entries '$(echo $bad)', lean --version '$tver')"; fail=1; ok=0
        fi
      else ok=0; fi
      # Once trusted, `lean` and `lake` in the terminal panel follow the project's toolchain (elan's shims lead PATH;
      # IDEiL's own toolchain is not on it); restricted, and again after Stop Trusting, they are IDEiL's own. Three
      # runs, each with the stubs' log emptied first: trusted at launch; trusted mid-session (a shell before the trust
      # keeps the restricted PATH, a new one after it has the trusted one); Stop Trusting, then a new shell.
      # term_case <label> <1: the folder trusted at launch | 0: an empty trust file> <script>
      term_case() {
        local c="$w/$1"; mkdir -p "$c/top/proj" "$c/work"; : > "$w/calls.log"
        echo 'leanprover/lean4:v4.0.0-ideil-not-installed' > "$c/top/proj/lean-toolchain"
        printf 'def a := 1\n' > "$c/top/proj/A.lean"; printf 'import Lake\nopen Lake DSL\npackage proj\n' > "$c/top/proj/lakefile.lean"
        if [ "$2" = 1 ]; then printf '%s\n' "$c/top/proj" > "$c/trust"; else : > "$c/trust"; fi
        sed "s|@OUT@|$c|g" "tests/gui/$3.txt" > "$c/work/$3.txt"
        run "$3" "$c/work" "ELAN_HOME=$w/elan IDEIL_TRUST=$c/trust PATH=/usr/bin:/bin:/usr/sbin:/sbin" "$c/top/proj"
      }
      # path_bad <path file>: PATH entries that are a folder of the project or a toolchain other than IDEiL's own
      path_bad() { sed -n 's/^PATH=//p' "$1" | tr ':' '\n' | grep -E "^$w/[a-z]*/top|/toolchains/" | grep -vF "/toolchains/$own/bin"; }
      # path_own <path file>: whether IDEiL's own toolchain's bin is on PATH
      path_own() { sed -n 's/^PATH=//p' "$1" | tr ':' '\n' | grep -qxF "$w/elan/toolchains/$own/bin"; }
      own_ver="Lean (version $(sed 's/.*:v//' lean-toolchain),"
      if term_case trusted 1 launch_elan_trusted; then
        c="$w/trusted"
        if [ ! -s "$c/path.txt" ] || [ -n "$(path_bad "$c/path.txt")" ] || path_own "$c/path.txt" \
            || ! grep -qxF "lean $c/top/proj --version" "$w/calls.log"; then
          echo "app-flows: FAIL (launch-elan trusted: PATH '$(cat "$c/path.txt" 2>/dev/null)', elan's shims saw:"; sed 's/^/    /' "$w/calls.log"; echo ")"
          fail=1; ok=0
        fi
      else ok=0; fi
      if term_case midtrust 0 launch_elan_midtrust; then
        c="$w/midtrust"
        if [ ! -s "$c/path1.txt" ] || ! path_own "$c/path1.txt" || ! grep -qF "$own_ver" "$c/leanver1.txt" \
            || [ ! -s "$c/path2.txt" ] || [ -n "$(path_bad "$c/path2.txt")" ] || path_own "$c/path2.txt" \
            || ! grep -qxF "lean $c/top/proj --version" "$w/calls.log" || [ "$(grep -c '^lean ' "$w/calls.log")" != 1 ]; then
          echo "app-flows: FAIL (launch-elan midtrust: before '$(cat "$c/path1.txt" "$c/leanver1.txt" 2>/dev/null)', after '$(cat "$c/path2.txt" 2>/dev/null)', elan's shims saw:"; sed 's/^/    /' "$w/calls.log"; echo ")"
          fail=1; ok=0
        fi
      else ok=0; fi
      if term_case stop 1 launch_elan_stop; then
        c="$w/stop"
        if [ ! -s "$c/path.txt" ] || [ -n "$(path_bad "$c/path.txt")" ] || ! path_own "$c/path.txt" \
            || ! grep -qF "$own_ver" "$c/leanver.txt" || grep -q '^lean ' "$w/calls.log" || [ -s "$c/trust" ]; then
          echo "app-flows: FAIL (launch-elan stop: PATH '$(cat "$c/path.txt" 2>/dev/null)', lean --version '$(cat "$c/leanver.txt" 2>/dev/null)', trust '$(cat "$c/trust")', elan's shims saw:"; sed 's/^/    /' "$w/calls.log"; echo ")"
          fail=1; ok=0
        fi
      else ok=0; fi
      [ "$ok" = 1 ] && { summary="$summary(no elan call before trust: folder, parent, terminal; the project's toolchain once trusted: at launch, mid-session; IDEiL's own after Stop Trusting)"; rm -rf "$w" "$w.run"; }
      unset GUI_DRIVE_BIN ;;
    bundle-codesite)  # the generated blueprint site from a bundle's own generator: a built copy of the autobp
      # fixture (no VersoBlueprint), trusted, no IDEIL_BLUEPRINT_GENERATOR, the bundle's files in a folder not named
      # .app (an app puts the toolchain's, Homebrew's and /usr/local's bin before the PATH it is given; this copy keeps
      # the PATH as given). The generator lays out and draws the graph itself: a stand-in `dot` first on that PATH
      # logs each call and must not be called, and the build message says nothing about the graph's layout. The run checks the site, its
      # graph's first drawing and the copy's theorem with formulas in its docstring: they were typeset when the site
      # was built (the bundle's math fonts), and the page has no KaTeX.
      app="${IDEIL_BUNDLE_APP:-$root/dist/test/$(python3 -I "$root/scripts/app_identity.py" get bundle)}"
      if [ ! -f "$app/Contents/Frameworks/libideil_vbp.dylib" ]; then
        echo "app-flows: FAIL (bundle-codesite: no generator in $app)"; fail=1
      else
        w="$(mktemp -d /tmp/ideil-app-bundle-codesite.XXXXXX)"; w="$(cd "$w" && pwd -P)"
        cp -c -R tests/fixtures/autobp "$w/proj"; rm -rf "$w/proj/.lake"; printf '%s\n' "$w/proj" > "$w/trust"
        # one more theorem, with formulas in its docstring: its statement, typeset by the bundle's generator
        printf '\n/-- For every $n$ we have $$n + 0 = n.$$ -/\ntheorem with_math (n : Nat) : n + 0 = n := rfl\n' >> "$w/proj/AutoBpFix/Sorry.lean"
        (cd "$w/proj" && GIT_ALLOW_PROTOCOL=file "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build >"$w/build.log" 2>&1) || { echo "app-flows: FAIL (bundle-codesite: the fixture did not build; $w/build.log)"; fail=1; }
        mkdir -p "$w/standin" "$w/work"
        printf '#!/bin/sh\necho "$*" >> "%s/dot.log"\nexit 1\n' "$w" > "$w/standin/dot"
        chmod +x "$w/standin/dot"; : > "$w/dot.log"
        path_="$w/standin:$IDEIL_SUITE_TOOLCHAIN_DIR/bin:/usr/bin:/bin:/usr/sbin:/sbin"
        cp -c -R "$app" "$w/plain"
        export GUI_DRIVE_UNSET="IDEIL_BLUEPRINT_GENERATOR" GUI_DRIVE_BIN="$w/plain/Contents/MacOS/IDEiL"
        ok=1
        run bundle_codesite "$w/work" "IDEIL_ENGINE=off IDEIL_TRUST=$w/trust IDEIL_AUTOBP=$w/autobp PATH=$path_" "$w/proj" || ok=0
        if [ -s "$w/dot.log" ]; then echo "app-flows: FAIL (bundle-codesite: a dot was called: $(head -1 "$w/dot.log"))"; fail=1; ok=0; fi
        if find "$w/proj" -name vbp -o -name VersoBlueprint | grep -q .; then echo "app-flows: FAIL (bundle-codesite: a VersoBlueprint in the project)"; fail=1; ok=0; fi
        unset GUI_DRIVE_UNSET GUI_DRIVE_BIN
        [ $ok = 1 ] && rm -rf "$w" "$w.run"
      fi ;;
    *) echo "app-flows: unknown flow $f"; fail=1 ;;
  esac
done
[ "$fail" = 0 ] && echo "app-flows: PASS (flow:expects/seconds$summary)" || echo "app-flows: FAIL"
exit "$fail"
