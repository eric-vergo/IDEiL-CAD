#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# Build the IDEiL manual and check it (the docs gate).
#
#   bash scripts/docs-build.sh [--force] [--fingerprint] [--selftest] [--figure-statements]
#                              [--figure-audit] [--site-assets] [--audit-record-in-sandbox]
#
# The manual is the Lake package manual/ (Verso's Manual genre on the eric-vergo forks of verso and
# subverso, on their branches `release/v4.36.0` and `release/verso-v4.36.0`, pinned by revision in
# manual/lake-manifest.json; it requires IDEiL itself by path for the docstrings of the API
# reference). This script
#   1. computes the fingerprint of its inputs: every manual/**/*.lean, the screenshots in
#      manual/static/, the licence texts in vendor/licenses/, manual/lakefile.lean,
#      manual/lake-manifest.json, manual/lean-toolchain, the root's lake-manifest.json (the PILean pin) and
#      IdeilArt/ (the logo's sources), IDEiL's Lean sources
#      (*.lean under Ideil/ IdeilGui/ and the root), whose docstrings the API reference shows and
#      whose code the excerpts quote, and what the checked roles read (docs/FEATURES.md,
#      docs/PURITY.md, the C and Objective-C sources, the list of tracked paths, and what the
#      figures are drawn from: scripts/layers.txt and LeanTests/Reach/Allow.lean), and the record
#      that the site's style sheets and scripts are compared with (scripts/site-assets.txt); shasum of the
#      sorted (path, content hash) list and the hash of the tracked paths;
#   2. when manual/_out/.fingerprint holds that value and the site is there, says "fresh" and stops
#      (unless --force);
#   3. otherwise builds the highlighted source of the modules the manual quotes (`{declSource}`,
#      `{declSig}`: SubVerso's `highlighted` facet, `lake build +M:highlighted` in manual/, for every
#      module with a JSON in manual/.lake/build/highlighted/ and every module a page asked for in
#      manual/.lake/build/highlighted-wanted/); when what the checked roles read changed since the
#      last build (those JSONs, FEATURES, PURITY, the tracked paths, the C sources), it removes the
#      Lake traces of the pages that use {file}, {env}, {cfun}, {declSource} or {declSig}, so Lake
#      elaborates them again (Lake tracks a page's source and imports only); a build that fails
#      having asked for new modules is retried once after they are built (Manual.Meta.Excerpt says
#      why this keeps an excerpt current); after the build, elaborates manual/tests/RoleChecks.lean
#      and fails unless its broken uses give exactly their expected errors;
#      then builds (`lake build` in manual/: a warning fails the gate) and generates the site
#      (`lake exe ideil-manual --output _out`, run in manual/) into manual/_out/html-multi, and
#      writes the fingerprint; the build fails, with no fingerprint written, when the generator
#      exits non-zero or reports an error (an unresolved `{ref}`: "No destination found …",
#      "An error was encountered!");
#   4. checks the site: the landing page, each part, the logo, the
#      copies of licence texts and links to them, the Lean and manual package notices against
#      their pinned sources, the dark theme (theme-toggle.js, the dark rules in book.css), that no
#      page loads scripts or stylesheets from the network, that the site has every screenshot
#      a page shows, and that no
#      Lean example shows a warning or an error (Verso keeps an example's messages out of the
#      build log and only marks them on the page, so an unused variable would pass unseen), and
#      that every figure's page shows its code as highlighted source, not signatures, that every
#      anchor the release's chapter pages give (scripts/proved-pages.py anchors) is on the block of the
#      same theorem in the Verso chapter, so a link of the manual reaches it on a release's page, and
#      that PILean's audit agrees with the figures' labels (figure_audit: the pinned PILean's
#      pilean-audit, started from an empty environment, on clean copies of the compiled files and the
#      site's manifest of figures), that each page shows a figure with the label that the audit gives
#      it, that every figure of the chapter Figures of Proved Statements is `linked` and the chapter
#      states their number (shown_figures), that the audit's line of each figure is that of the
#      tracked record manual/figure-audit.txt, and that the statement and the pins of each linked
#      figure are those of the tracked record manual/figure-statements.txt (figure_statements),
#      and that the words of the labels in scripts/release-data.py are the pinned PILean's
#      (standing_words),
#      and that every style sheet, script, font and load of the site, and of the
#      chapter that scripts/proved-pages.py writes into a bundle, is a line of the tracked record
#      scripts/site-assets.txt, which a release's comparison of the pages trusts for them
#      (site_record: `scripts/release-data.py site-assets`), and that each line of that record
#      that stands for a file of the pinned Verso or PILean, or for a script of manual/static/, is
#      that file (tests/build/site_asset_sources.sh).
#      The audit must run: a build that cannot run it fails (in a sandbox, or without
#      /usr/bin/sandbox-exec). The one exception is --audit-record-in-sandbox, which only a
#      release's step gives (scripts/release-build.sh, phase A; tests/build/phase_a_manual.sh
#      runs that step): in a sandbox PILean's audit does not run (it puts its second process in a
#      sandbox of its own, which macOS refuses inside one, and it lists /Volumes, which that
#      sandbox denies), and with the option the figures of the site's manifest and the figures
#      that the pages show are compared with the record instead; the lines printed name the
#      record, not the audit. Outside a sandbox the option changes nothing: the audit runs;
#   5. runs scripts/docs-coverage.sh (every docs/FEATURES.md row documented, the generated Key and
#      Command References current, every module of Ideil/ and IdeilGui/ described by an
#      Architecture chapter; IDEIL_DOCS_COVERAGE=off skips it).
# --fingerprint prints the fingerprint and exits (bundle-app.sh uses it).
# --figure-statements builds the figures' modules, writes manual/figure-statements.txt from them and
# exits: run it after reading what a change did to the figures, and commit the record with the change.
# --figure-audit builds and checks as usual, and writes manual/figure-audit.txt from the audit's run
# in the place of the comparison with it (not in a sandbox): commit the record with the change.
# --site-assets builds and checks as usual, and writes scripts/site-assets.txt from the site in the
# place of the comparison with it: run it after reading what a moved pin or a changed theme did to
# the style sheets and the scripts, and commit the record with the change.
# --selftest runs the generator-log and example-message checks on planted inputs, the check of the
# figures that pages show on planted pages, the lines of an audit and of a manifest of figures, the
# self-test of scripts/figure-audit.sh and the
# ratchet's self-test, and exits
# (scripts/qa.sh stage docs-selftest).
# Not part of `lake build` of the app; scripts/qa.sh runs it as the stage `docs` (IDEIL_QA_DOCS=off
# skips it). The first build fetches and builds verso (~1 GB under manual/.lake, a few minutes).
# Exit status: 0 when fresh or built and every check passed, 1 on a failed build or check, 2 on a
# bad option.
# Shell, not Lean: it orchestrates lake, shasum and grep over the generated site, and must run
# without a built IDEiL.
set -eu
source "$(dirname "${BASH_SOURCE[0]}")/home-isolate.sh"  # HOME is a scratch directory
# generator_problems EXIT LOG: prints why a run of ideil-manual failed (its exit status, the errors
# Verso printed); prints nothing for a clean run.
generator_problems() {
  [ "$1" = 0 ] || echo "ideil-manual exited $1"
  grep -E '^(No destination found|An error was encountered!|[0-9]+ errors were encountered!|error:|ERROR)' "$2" \
    | head -20 || true
}
# generate: runs the site's generator once (`lake exe ideil-manual --output _out` in manual/, into a
# new manual/_out), its output kept in a log of which the last lines are printed; fails when
# generator_problems finds a problem (a non-zero exit, an error that Verso printed), and then prints
# the problems and where each unresolved tag is used (Verso names the tag, not the file).
generate() {
  local glog code=0 why
  rm -rf manual/_out
  glog="$(mktemp "${TMPDIR:-/tmp}"/ideil-docs-gen.XXXXXX)" || return 1
  (cd manual && "${ELAN_HOME:-$HOME/.elan}/bin/lake" exe ideil-manual --output _out) >"$glog" 2>&1 || code=$?
  tail -3 "$glog"
  why="$(generator_problems "$code" "$glog")"; rm -f "$glog"
  [ -z "$why" ] && return 0
  echo "$why" | sed 's/^/   /'
  echo "$why" | sed -n "s/^No destination found for tag '\([^']*\)'.*/\1/p" | sort -u | while read -r t; do
    grep -rnF -- "\"$t\"" manual/Manual manual/Manual.lean | sed 's/^/   used at /' | head -5
  done
  return 1
}
# example_messages SITE: prints the pages whose Lean examples show a warning or an error (Verso's
# `has-info warning` / `has-info error` marks), one per line.
example_messages() {
  grep -rlE --include='*.html' -- 'class="has-info (warning|error)' "$1" || true
}
# diff_texts A B: the differences of the lines of the texts A and B, as diff prints them. The texts
# go through two files of a scratch folder: in the sandbox of a release's phase A a program cannot
# open the shell's `<(...)`, and the difference would be lost.
diff_texts() {
  local t; t="$(mktemp -d "${TMPDIR:-/tmp}"/ideil-diff-texts.XXXXXX)" || return 2
  printf '%s\n' "$1" >"$t/a"; printf '%s\n' "$2" >"$t/b"
  diff "$t/a" "$t/b"; rm -rf "$t"
}
# shown_figures SITE AUDIT: the figures that the pages of SITE show against the lines of PILean's
# audit in the file AUDIT. A page shows a figure as PILean's figure block (`<figure
# class="pilean-figure …">`), which names its declaration in its `Source` item and, for a figure
# with a linked theorem, has the theorem under a key with the class of the label
# (`pilean-source-linked`, `-linked-floating`, `-partial`, `-conditional`, `-unchecked`). Fails unless
# - each block with a theorem has an `ok:` line of AUDIT with the same label;
# - each block of the chapter Figures of Proved Statements (the folder Figures-of-Proved-Statements)
#   has a theorem under the label `linked`, so a picture without a theorem or with a weaker label
#   cannot stand in that chapter;
# - the chapter says "All N pictures of this chapter", with N the number of its blocks as a word.
# SOURCE says what the lines are in the texts printed: `the audit` (the default), or the record.
shown_figures() {
  python3 -I - "$1" "$2" "${3:-the audit}" <<'PY'
import html, os, re, sys
site, audit, source = sys.argv[1], sys.argv[2], sys.argv[3]
ok = dict(m.groups() for l in open(audit, encoding="utf-8").read().splitlines()
          if (m := re.match(r'ok: "([^"\\]+)" ([\w-]+)$', l)))
words = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
         "eleven", "twelve", "thirteen", "fourteen", "fifteen", "sixteen", "seventeen", "eighteen",
         "nineteen", "twenty"]
chapter = "Figures-of-Proved-Statements"
bad, in_chapter, shown, text = [], 0, 0, ""
for d, _, fs in sorted(os.walk(site)):
    if "index.html" not in fs:
        continue
    rel = os.path.relpath(d, site)
    page = open(os.path.join(d, "index.html"), encoding="utf-8").read()
    proved = rel == chapter or rel.startswith(chapter + os.sep)
    if proved:
        text += re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", " ", page)))
    for block in re.findall(r'<figure\b[^>]*\bclass="pilean-figure(?: [^"]*)?"[^>]*>.*?</figure>', page, re.S):
        src = re.search(r'<span class="pilean-source-key">Source</span>(.*?)</span>', block, re.S)
        name = re.search(r'>([^<>]+)<', src.group(1) + "<") if src else None
        decl = html.unescape(name.group(1)).strip() if name else "?"
        key = re.search(r'class="pilean-source-key pilean-source-([\w-]+)"', block)
        label = key.group(1) if key else None
        shown += 1
        if label and ok.get(decl) != label:
            bad.append(f"{rel}: {decl} is shown with the label {label}; {source} gives {ok.get(decl, 'no ok line')}")
        if proved:
            in_chapter += 1
            if label != "linked":
                bad.append(f"{rel}: {decl} is in the chapter of proved statements with "
                           + (f"the label {label}" if label else "no linked theorem"))
m = re.search(r"All (\w+) pictures of this chapter", text)
if in_chapter == 0:
    bad.append(f"no figure in {chapter}")
elif not m or in_chapter >= len(words) or m.group(1) != words[in_chapter]:
    bad.append(f"{chapter} shows {in_chapter} figures and says "
               + (f'"All {m.group(1)} pictures"' if m else "no number of pictures"))
for b in bad:
    print(f"   FAIL: {b}")
print(f"   figures on the pages: {shown} blocks, {in_chapter} in {chapter}" + ("" if bad else f", each as {source} gives it"))
sys.exit(1 if bad else 0)
PY
}
# audit_lines FILE: the lines of an audit's output FILE that the record keeps: the line `ok: "<figure>"
# <label>` of each figure, sorted.
audit_lines() { grep '^ok: ' "$1" | LC_ALL=C sort -u; }
# manifest_lines MANIFEST: the figures of a site's manifest of figures in the form of the audit's
# lines: `ok: "<figure>" <label>` for the declaration and the standing of each file, sorted.
manifest_lines() {
  python3 -I -c 'import json, sys
print("\n".join(sorted({"ok: \"%s\" %s" % (e["decl"], e["standing"]) for e in json.load(open(sys.argv[1]))["files"]})))' "$1" | LC_ALL=C sort -u
}
# in_sandbox: status 0 when this process is in a sandbox of macOS (the system then refuses to put a
# program that it starts into another one, which is what PILean's audit does with its second process).
# Status 2 when /usr/bin/sandbox-exec is not there: then it cannot tell, and the audit cannot run.
in_sandbox() {
  [ -x /usr/bin/sandbox-exec ] || return 2
  if /usr/bin/sandbox-exec -p '(version 1)(allow default)' /usr/bin/true 2>/dev/null; then return 1; fi
  return 0
}
# audit_folder PL: succeeds when the built pilean-audit of PL says that it reads PILean's library
# from PL's own build folder. The program fixes that folder when its module of sources is compiled
# (PILean.Trust.AuditSources), and prints it before it reads its arguments.
audit_folder() {
  local here; here="$(cd "$1" && pwd -P)/.lake/build/lib/lean"
  env -i HOME="$HOME" PATH=/usr/bin:/bin "$1/.lake/build/bin/pilean-audit" 2>/dev/null |
    grep -qxF "pilean: the library built in \"$here\""
}
# audit_here PL: builds pilean-audit in PL (the root's PILean package folder; Lake runs in the root's
# workspace, which has PILean's LeAnTeX) and makes sure that
# it is built for this folder. A build folder that was copied from another checkout (a worktree's
# clone, the tree of a release's sandboxed step) holds an audit that reads PILean's library and
# sources in that other checkout, and Lake finds nothing to build, as the sources are the same:
# then the compiled files of the module that holds the folder are removed, and Lake builds the
# module and the program again in this folder. Fails when the audit is not this folder's after that.
audit_here() {
  local pl="$1"
  "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build pilean/pilean-audit >/dev/null 2>&1 ||
    { echo "   FAIL: lake build pilean/pilean-audit"; return 1; }
  audit_folder "$pl" && return 0
  echo "   pilean-audit was built in another folder: building it again in $pl"
  find "$pl/.lake/build/lib/lean/PILean/Trust" "$pl/.lake/build/ir/PILean/Trust" -maxdepth 1 -type f \
    -name 'AuditSources.*' -delete 2>/dev/null
  "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build pilean/pilean-audit >/dev/null 2>&1 ||
    { echo "   FAIL: lake build pilean/pilean-audit"; return 1; }
  audit_folder "$pl" || { echo "   FAIL: pilean-audit in $pl does not read PILean's library from its own build folder"; return 1; }
}
# standing_words: the words that scripts/release-data.py compares a figure's page with (the labels,
# the leads and the text that a release puts under a label) against those of the pinned PILean, as
# its program pilean-info prints them (release-data.py standing-words).
standing_words() {
  local pl=.lake/packages/pilean t st=0
  t="$(mktemp -d "${TMPDIR:-/tmp}"/ideil-standing-words.XXXXXX)" || return 1
  if ! "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build pilean/pilean-info >"$t/log" 2>&1 ||
      ! "$pl/.lake/build/bin/pilean-info" --standing-words >"$t/words.json" 2>>"$t/log"; then
    echo "   FAIL: pilean-info --standing-words of $pl:"; tail -5 "$t/log" | sed 's/^/     /'; st=1
  else
    /usr/bin/python3 -I -S scripts/release-data.py standing-words "$t/words.json" | sed 's/^/   /'
    st="${PIPESTATUS[0]}"
  fi
  rm -rf "$t"; return "$st"
}
# audit_libs OUT: the copies of the compiled files that PILean's audit reads, made by
# scripts/figure-audit.sh (its `folders` mode, into OUT/copies), and the folders of the copies, each
# ended by a zero byte, in the file OUT/folders; fails when the copies fail. The folders go through a file, not a
# process substitution, which hides the exit status of the copies and needs the shell's /dev/fd: in
# the sandbox of a release's phase A a program cannot open the shell's `<(...)`, and a stricter
# sandbox refuses the shell itself.
audit_libs() {
  bash scripts/figure-audit.sh folders "$1/copies" --nul >"$1/folders"
}
# audit_lib_args FILE: the folders in FILE (audit_libs) as the audit's arguments `--lib FOLDER`, put
# into the array `args`; a folder's path may hold a newline (a TMPDIR of the caller).
audit_lib_args() {
  local l
  args=()
  while IFS= read -r -d '' l; do args+=(--lib "$l"); done <"$1"
}
# figure_audit SITE MODE: runs PILean's audit (pilean-audit of the PILean that the root pins, built in
# .lake/packages/pilean) on the manual's figures: the standings that it establishes again from the
# compiled files must be those of the site's manifest of figures and of every file that it lists
# (exit status 0), the pages must show each figure as the audit gives it (shown_figures: every
# figure of the chapter of proved statements `linked`), and the audit's line of each figure must be
# that of the tracked record manual/figure-audit.txt (MODE check) or is written there (MODE write).
# The audit reads only .olean files of this Lean, so the folders that it reads are APFS copies, made
# for the run by scripts/figure-audit.sh (`folders`: its header says what the copies leave out). It
# runs with --self-check: the PILean is the one this workspace pins, so the run is the build's own
# check, not the audit that PILean's "Establish a label yourself" asks a reader to run
# (`figure-audit.sh prepare` prepares that one). It is started from an empty environment (`env -i`),
# as the audit refuses Lake's and Lean's variables, on a copy of the site's figures folder, as it
# refuses a manifest in a home folder other than its own (this script runs under a scratch home).
# Its scratch folder is made in the caller's temporary folder (TMPDIR).
# In a sandbox (in_sandbox) the audit does not run, and the check fails unless the caller gave
# --audit-record-in-sandbox ($recordok). With it the figures of the site's manifest must be those of
# the record, line for line, and the pages are compared with the record (shown_figures, which then
# names the record); the line printed says that the record stood in for the audit. A record
# cannot be written there. Without /usr/bin/sandbox-exec the check fails.
figure_audit() {
  local site="$1" mode="$2" pl=.lake/packages/pilean rec=manual/figure-audit.txt man out mods out_file l new st=0
  local -a args=()
  man="$site/-verso-data/pilean-figures/manifest.json"
  [ -s "$man" ] || { echo "   FAIL: no manifest of figures ($man)"; return 1; }
  in_sandbox; l=$?
  if [ "$l" = 2 ]; then
    echo "   FAIL: no /usr/bin/sandbox-exec: PILean's audit cannot run, and this build cannot tell if it is in a sandbox"; return 1
  elif [ "$l" = 0 ]; then
    [ "$mode" = check ] || { echo "   FAIL: the record of the audit is not written in a sandbox"; return 1; }
    [ "$recordok" = 1 ] || { echo "   FAIL: this build is in a sandbox, where PILean's audit cannot run; only a release's step takes the audit's record in its place (--audit-record-in-sandbox)"; return 1; }
  fi
  out="$(mktemp -d "${TMPDIR:-/tmp}"/ideil-figure-audit.XXXXXX)" && out="$(cd "$out" && pwd -P)" && [ -n "$out" ] ||
    { echo "   FAIL: no scratch folder for the audit in ${TMPDIR:-/tmp}"; return 1; }
  if [ "$l" = 0 ]; then
    echo "   figure audit: not run (this build is in a sandbox, where PILean's audit cannot start its own); the site is compared with the audit's record $rec"
    grep -v '^#' "$rec" 2>/dev/null >"$out/record.txt"
    [ -s "$out/record.txt" ] || { echo "   FAIL: no record of the audit ($rec)"; return 1; }
    if [ "$(manifest_lines "$man")" != "$(cat "$out/record.txt")" ]; then
      echo "   FAIL: the figures of the site's manifest are not those of $rec (< the record, > the manifest):"
      manifest_lines "$man" >"$out/manifest.txt"
      diff "$out/record.txt" "$out/manifest.txt" | grep '^[<>]' | head -12 | sed 's/^/     /'; return 1
    fi
    shown_figures "$site" "$out/record.txt" "the record $rec" || return 1
    echo "   figures of the manifest: $(grep -c . "$out/record.txt"), each with the label that $rec records"
    rm -rf "$out"; return 0
  fi
  audit_here "$pl" || return 1
  audit_libs "$out" || { echo "   FAIL: scripts/figure-audit.sh folders did not make the copies of the compiled files"; return 1; }
  audit_lib_args "$out/folders"
  [ "${#args[@]}" -gt 0 ] || { echo "   FAIL: no compiled files to audit (scripts/figure-audit.sh folders)"; return 1; }
  mods="$(python3 -I -c 'import json,sys; print("\n".join(sorted({e["module"] for e in json.load(open(sys.argv[1]))["files"]})))' "$man")"
  for m in $mods; do args+=(--module "$m"); done
  # the figures folder copied beside them: the audit reads a manifest only outside every home folder
  # but the one it runs under, and this script runs under a scratch home
  cp -c -R "$(dirname "$man")" "$out/figures"
  out_file="$out/audit.txt"
  env -i HOME="$HOME" PATH=/usr/bin:/bin "$pl/.lake/build/bin/pilean-audit" "${args[@]}" \
    --manifest "$out/figures/manifest.json" --self-check >"$out_file" 2>&1 || st=$?
  grep '^summary:' "$out_file" | sed 's/^/   pilean-audit /'
  if [ "$st" != 0 ]; then
    echo "   FAIL: pilean-audit exit $st:"; grep -E '^(refused|not established|difference|not registered|not listed|refused link):' "$out_file" | cut -c1-400 | sed 's/^/     /'
  else
    shown_figures "$site" "$out_file" || st=1
    new="$(audit_lines "$out_file")"
    # the manifest's figures in the audit's own lines: what a build in a sandbox compares with the record
    if [ "$(manifest_lines "$man")" != "$new" ]; then
      echo "   FAIL: the figures of the site's manifest are not the audit's lines (< the audit, > the manifest):"
      diff_texts "$new" "$(manifest_lines "$man")" | grep '^[<>]' | head -12 | sed 's/^/     /'; st=1
    elif [ "$mode" = write ]; then
      { sed -n '/^#/p' "$rec" 2>/dev/null; printf '%s\n' "$new"; } >"$rec.new" && mv "$rec.new" "$rec"
      echo "   wrote $rec ($(printf '%s\n' "$new" | grep -c .) figures)"
    elif [ "$(grep -v '^#' "$rec" 2>/dev/null)" != "$new" ]; then
      echo "   FAIL: the audit's lines are not those of $rec (< the record, > the audit):"
      diff_texts "$(grep -v '^#' "$rec" 2>/dev/null)" "$new" | grep '^[<>]' | head -12 | sed 's/^/     /'
      echo "     read what changed in the figures; then \`bash scripts/docs-build.sh --figure-audit\` writes the record, to commit with the change"
      st=1
    else
      echo "   figure audit: $(printf '%s\n' "$new" | grep -c .) figures, each as $rec records it"
    fi
  fi
  [ "$st" = 0 ] && rm -rf "$out"
  [ "$st" = 0 ] || echo "   (the audit's output: $out_file)"
  return "$st"
}
# site_record SITE MODE [RECORD]: the style sheets, the scripts and the loads of SITE and of the
# chapter that scripts/proved-pages.py writes into a bundle, as `scripts/release-data.py site-assets`
# records them, against the tracked record RECORD (default scripts/site-assets.txt;
# docs/design/release-site-assets.md). MODE check fails when the lines differ, or when the site has
# a style, a script or a load that no record covers; MODE write writes the lines into RECORD, after
# its comment lines. It compares files of its scratch folder: in the sandbox of a release's phase A
# a program cannot open the shell's `<(...)`.
site_record() {
  local site="$1" mode="$2" rec="${3:-scripts/site-assets.txt}" t st=0
  t="$(mktemp -d "${TMPDIR:-/tmp}"/ideil-site-record.XXXXXX)" && mkdir "$t/chapter" || return 1
  if ! /usr/bin/python3 -I -S scripts/proved-pages.py render manual/proved-chapter.json --origin bundle \
      --into "$t/chapter/Proved-Properties" >/dev/null; then
    echo "   FAIL: scripts/proved-pages.py did not write the chapter"; rm -rf "$t"; return 1
  fi
  if ! /usr/bin/python3 -I -S scripts/release-data.py site-assets "$site" "$t/chapter" >"$t/lines"; then
    echo "   FAIL: the site has something that no record covers ($rec):"
    head -20 "$t/lines" | cut -c1-300 | sed 's/^/     /'
    echo "     \`--site-assets\` does not change this. When the manual has an element or an attribute for the first time, it is put on the list ELEMENTS of scripts/release-data.py, a file of the trusted base (docs/design/release-site-assets.md); any other line names markup or data that no site of a release may have"
    rm -rf "$t"; return 1
  fi
  if [ "$mode" = write ]; then
    { grep '^#' "$rec"; cat "$t/lines"; } >"$t/new" && cat "$t/new" >"$rec" \
      && echo "   the site's style sheets, scripts and loads: $(wc -l <"$t/lines" | tr -d ' ') lines written to $rec"
  elif ! { grep -v '^#' "$rec" >"$t/record"; diff "$t/record" "$t/lines" >"$t/diff"; }; then
    echo "   FAIL: the site's style sheets, scripts or loads are not those of $rec (< the record, > this build):"
    head -20 "$t/diff" | cut -c1-200 | sed 's/^/     /'
    echo "     read what changed (a pin of Verso, SubVerso or PILean, the manual's theme, scripts/proved-pages.py); then \`bash scripts/docs-build.sh --site-assets\` writes the record, to commit with the change"
    st=1
  else echo "   the site's style sheets, scripts and loads: the $(wc -l <"$t/lines" | tr -d ' ') lines of $rec"; fi
  rm -rf "$t"; return "$st"
}
# figure_statements MODE: builds the modules manual/tests/FigureStatements.lean imports (in manual/;
# a failed build fails the check), then elaborates the file, which prints the hash of the statement of each theorem linked to a figure and of
# each pin of it. MODE `check` compares the lines with the tracked record
# manual/figure-statements.txt and fails on a difference, naming how to write the record again;
# MODE `write` writes the record. The comparison makes a change to a figure's drawing function, data
# or a function of IDEiL that it uses a difference in a tracked file; it proves nothing.
figure_statements() {
  local rec=manual/figure-statements.txt new imports
  # the modules the file imports are built first: on a site found fresh nothing else builds them, and the
  # proofs package they import may be older than its sources, or not built (a copy without proofs/.lake)
  imports="$(sed -n 's/^import \([A-Za-z0-9_.]*\)$/\1/p' manual/tests/FigureStatements.lean | tr '\n' ' ' | sed 's/ $//')"
  # shellcheck disable=SC2086
  new="$(cd manual && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build $imports 2>&1)" ||
    { echo "   FAIL: lake build of the modules manual/tests/FigureStatements.lean imports ($imports), in manual/:"
      echo "$new" | grep -v '^✔' | tail -5 | sed 's/^/     /'; return 1; }
  new="$(cd manual && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" env lean tests/FigureStatements.lean 2>&1)" ||
    { echo "   FAIL: manual/tests/FigureStatements.lean:"; echo "$new" | tail -5 | sed 's/^/     /'; return 1; }
  if ! printf '%s\n' "$new" | grep -q '^figure ' || printf '%s\n' "$new" | grep -qvE '^(figure|theorem|pin) [^ ]+( [0-9]+)?$'; then
    echo "   FAIL: manual/tests/FigureStatements.lean printed other lines:"; printf '%s\n' "$new" | grep -vE '^(figure|theorem|pin) ' | head -5 | sed 's/^/     /'; return 1
  fi
  if [ "$1" = write ]; then
    { sed -n '/^#/p' "$rec" 2>/dev/null; printf '%s\n' "$new"; } >"$rec.new" && mv "$rec.new" "$rec"
    echo "   wrote $rec ($(printf '%s\n' "$new" | grep -c '^figure ') figures)"; return 0
  fi
  if [ "$(grep -v '^#' "$rec" 2>/dev/null)" != "$new" ]; then
    echo "   FAIL: the statements of the linked figures are not those of $rec:"
    diff_texts "$(grep -v '^#' "$rec" 2>/dev/null)" "$new" | grep '^[<>]' | head -12 | sed 's/^/     /'
    echo "     read what changed in the figures; then \`bash scripts/docs-build.sh --figure-statements\` writes the record, to commit with the change"
    return 1
  fi
  echo "   figure statements: $(printf '%s\n' "$new" | grep -c '^figure ') figures, $(printf '%s\n' "$new" | grep -c '^pin ') pins, as $rec records them"
}
# selftest: both checks on planted inputs, the check of the figures that pages show on planted pages
# and audit lines, then the self-tests of scripts/figure-audit.sh and of the ratchet
# (scripts/docs-ratchet.py);
# exit 0 when each catches what it should and passes the rest.
selftest() {
  local d ok=0; d="$(mktemp -d)"
  # the checks' own scratch folders lie in this one, which goes at the end: a check whose output is cut off
  # (`| grep -q`) does not come to remove its folder
  mkdir "$d/tmp"; export TMPDIR="$d/tmp"
  printf 'Building pages\n' >"$d/clean.log"
  printf "No destination found for tag 'x' in Verso.Genre.Manual.section\nAn error was encountered!\n" >"$d/ref.log"
  mkdir -p "$d/s1/a" "$d/s2/a"
  printf '<code class="hl lean block"><span class="has-info information">x</span></code>\n' >"$d/s1/a/index.html"
  printf '<code class="hl lean block"><span class="has-info warning">x</span></code>\n' >"$d/s2/a/index.html"
  [ -z "$(generator_problems 0 "$d/clean.log")" ] && echo "  ok   a clean generator run passes" || { echo "  FAIL a clean run"; ok=1; }
  [ -n "$(generator_problems 0 "$d/ref.log")" ] && echo "  ok   an unresolved {ref} fails (exit 0)" || { echo "  FAIL an unresolved {ref}"; ok=1; }
  [ -n "$(generator_problems 1 "$d/clean.log")" ] && echo "  ok   a non-zero exit fails" || { echo "  FAIL a non-zero exit"; ok=1; }
  [ -z "$(example_messages "$d/s1")" ] && echo "  ok   an example with an information message passes" || { echo "  FAIL information"; ok=1; }
  [ -n "$(example_messages "$d/s2")" ] && echo "  ok   an example with a warning fails" || { echo "  FAIL a warning"; ok=1; }
  # the figures that pages show against an audit's lines (shown_figures)
  local blk='<figure class="pilean-figure pilean-figure-has-dark" id="x"><figcaption><span class="pilean-figure-source"><span class="pilean-source-item"><span class="pilean-source-key">Source</span><a class="pilean-lean-link" href="lean:decl/F.DECL">F.DECL</a></span>KEY</span></figcaption></figure>'
  local key='<span class="pilean-source-item"><span class="pilean-source-key pilean-source-LABEL">words</span>T</span>'
  page() {  # page DIR SENTENCE BLOCK...: a site whose chapter of proved statements has the blocks
    local dir="$1" sentence="$2"; shift 2
    mkdir -p "$dir/Figures-of-Proved-Statements" "$dir/Architecture"
    { echo "<p>$sentence</p>"; printf '%s\n' "$@"; } >"$dir/Figures-of-Proved-Statements/index.html"
  }
  local linked="${blk/KEY/${key/LABEL/linked}}" partial="${blk/KEY/${key/LABEL/partial}}" bare="${blk/KEY/}"
  printf 'ok: "F.a" linked\nok: "F.b" linked\nok: "F.c" partial\nok: "F.d" illustration\n' >"$d/audit.txt"
  page "$d/p1" "All two pictures of this chapter have the label" "${linked//DECL/a}" "${linked//DECL/b}"
  page "$d/p2" "All three pictures of this chapter have the label" "${linked//DECL/a}" "${linked//DECL/b}" "${partial//DECL/c}"
  page "$d/p3" "All three pictures of this chapter have the label" "${linked//DECL/a}" "${linked//DECL/b}" "${bare//DECL/d}"
  page "$d/p4" "All seven pictures of this chapter have the label" "${linked//DECL/a}" "${linked//DECL/b}"
  page "$d/p5" "All two pictures of this chapter have the label" "${linked//DECL/a}" "${linked//DECL/c}"
  page "$d/p6" "All two pictures of this chapter have the label" "${linked//DECL/a}" "${linked//DECL/b}"
  echo "${linked//DECL/c}" >"$d/p6/Architecture/index.html"
  shown_figures "$d/p1" "$d/audit.txt" >/dev/null && echo "  ok   a chapter of linked figures with its number passes" || { echo "  FAIL a chapter of linked figures"; ok=1; }
  case "$(shown_figures "$d/p1" "$d/audit.txt")" in *"each as the audit gives it") ;; *) ok=1; echo "  FAIL the line of a comparison with an audit's output" ;; esac
  case "$(shown_figures "$d/p1" "$d/audit.txt" "the record R")" in *"each as the record R gives it") echo "  ok   a comparison with the record names the record, not the audit" ;; *) ok=1; echo "  FAIL a comparison with the record does not name it" ;; esac
  ( recordok=0; in_sandbox() { return 0; }; mkdir -p "$d/s/-verso-data/pilean-figures"; echo '{"files": []}' >"$d/s/-verso-data/pilean-figures/manifest.json"
    figure_audit "$d/s" check | grep -q "FAIL: this build is in a sandbox" ) && echo "  ok   in a sandbox without the release's option the figure check fails" || { echo "  FAIL a sandboxed build without the option"; ok=1; }
  ( recordok=1; in_sandbox() { return 2; }; figure_audit "$d/s" check | grep -q "FAIL: no /usr/bin/sandbox-exec" ) && echo "  ok   without sandbox-exec the figure check fails" || { echo "  FAIL a build without sandbox-exec"; ok=1; }
  ! shown_figures "$d/p2" "$d/audit.txt" >/dev/null && echo "  ok   a figure with a partial label in the chapter fails" || { echo "  FAIL a partial figure in the chapter"; ok=1; }
  ! shown_figures "$d/p3" "$d/audit.txt" >/dev/null && echo "  ok   a figure without a theorem in the chapter fails" || { echo "  FAIL a figure without a theorem"; ok=1; }
  ! shown_figures "$d/p4" "$d/audit.txt" >/dev/null && echo "  ok   a wrong number of pictures in the chapter's sentence fails" || { echo "  FAIL a wrong number"; ok=1; }
  ! shown_figures "$d/p5" "$d/audit.txt" >/dev/null && echo "  ok   a figure shown as linked that the audit gives another label fails" || { echo "  FAIL a label the audit does not give"; ok=1; }
  ! shown_figures "$d/p6" "$d/audit.txt" >/dev/null && echo "  ok   a figure of another page shown as linked that the audit gives another label fails" || { echo "  FAIL another page's label"; ok=1; }
  # the lines of an audit and of a manifest of figures: one form, so that the record of one stands for the other
  printf 'pilean-audit: identity "x"\nok: "F.b" linked\nreads: "/x"\nok: "F.a" illustration\nsummary: figures=2\n' >"$d/audit-out.txt"
  printf '{"format": "m", "files": [{"decl": "F.b", "standing": "linked"}, {"decl": "F.a", "standing": "illustration"}, {"decl": "F.b", "standing": "linked"}]}\n' >"$d/manifest.json"
  [ "$(audit_lines "$d/audit-out.txt")" = "$(printf 'ok: "F.a" illustration\nok: "F.b" linked')" ] && [ "$(manifest_lines "$d/manifest.json")" = "$(audit_lines "$d/audit-out.txt")" ] \
    && echo "  ok   the lines of an audit and of a manifest of the same figures are the same" || { echo "  FAIL the lines of an audit and of a manifest"; ok=1; }
  printf '{"format": "m", "files": [{"decl": "F.b", "standing": "partial"}, {"decl": "F.a", "standing": "illustration"}]}\n' >"$d/manifest2.json"
  [ "$(manifest_lines "$d/manifest2.json")" != "$(audit_lines "$d/audit-out.txt")" ] \
    && echo "  ok   a manifest with another label for a figure differs from the audit's lines" || { echo "  FAIL a manifest with another label"; ok=1; }
  # the record of a site's style sheets, scripts and loads (site_record), on the fixture of
  # tests/build/release_figures.sh
  local fx=tests/fixtures/release-figures
  site_record "$fx/site" check "$fx/site-assets.txt" | grep -q "the 15 lines of $fx/site-assets.txt" \
    && echo "  ok   a site whose style sheets, scripts and loads are the record's passes" || { echo "  FAIL a site with the record's style sheets and scripts"; ok=1; }
  cp -R "$fx/site" "$d/site-sheet"; echo '.pilean-decl { display: none }' >>"$d/site-sheet/book.css"
  site_record "$d/site-sheet" check "$fx/site-assets.txt" | grep -q "FAIL: the site's style sheets, scripts or loads are not those of" \
    && echo "  ok   a site with a changed style sheet fails, with the lines that differ" || { echo "  FAIL a site with a changed style sheet"; ok=1; }
  cp -R "$fx/site" "$d/site-style"; sed -i '' -e 's|</main>|<p style="color: green">x</p></main>|' "$d/site-style/Guide/index.html"
  out="$(site_record "$d/site-style" check "$fx/site-assets.txt" || true)"
  printf '%s\n' "$out" | grep -q "FAIL: the site has something that no record covers" && printf '%s\n' "$out" | grep -q "the list ELEMENTS of scripts/release-data.py, a file of the trusted base" \
    && echo "  ok   a site with a style attribute fails, and the hint names the list of the trusted base" || { echo "  FAIL a site with a style attribute"; ok=1; }
  [ "$(diff_texts "$(printf 'a\nb')" "$(printf 'a\nc')" | grep -c '^[<>]' || true)" = 2 ] && [ -z "$(diff_texts x x)" ] \
    && echo "  ok   the differences of two texts are printed without a process substitution" || { echo "  FAIL the differences of two texts"; ok=1; }
  grep '^#' "$fx/site-assets.txt" >"$d/record.txt"; site_record "$d/site-sheet" write "$d/record.txt" >/dev/null
  site_record "$d/site-sheet" check "$d/record.txt" >/dev/null && ! site_record "$fx/site" check "$d/record.txt" >/dev/null \
    && echo "  ok   the record that is written for a site is that site's, and no other's" || { echo "  FAIL the record written for a site"; ok=1; }
  # the statements of the figures are compared on a build of what manual/tests/FigureStatements.lean imports, made
  # first (a site found fresh builds nothing else): a stand-in lake records its calls; the build comes first and names
  # each import, and a failed build fails the check before the file is elaborated
  mkdir -p "$d/tc/bin"
  printf '%s\n' '#!/usr/bin/env bash' 'echo "$*" >>"$LAKE_CALLS"' '[ "$1" = build ] && [ -n "${LAKE_FAIL:-}" ] && exit 1' \
    '[ "$1" = env ] && echo "figure F.a 1"; exit 0' >"$d/tc/bin/lake"; chmod +x "$d/tc/bin/lake"
  local imports; imports="$(grep '^import ' manual/tests/FigureStatements.lean | cut -d' ' -f2 | tr '\n' ' ' | sed 's/ $//')"
  ( IDEIL_SUITE_TOOLCHAIN_DIR="$d/tc" LAKE_CALLS="$d/calls" figure_statements check >/dev/null ) || true
  [ -n "$imports" ] && [ "$(sed -n 1p "$d/calls" 2>/dev/null)" = "build $imports" ] && [ "$(sed -n 2p "$d/calls" 2>/dev/null)" = "env lean tests/FigureStatements.lean" ] \
    && echo "  ok   the figures' statements are elaborated after a build of the file's imports" || { echo "  FAIL the build of the figure statements' imports: $(cat "$d/calls" 2>/dev/null)"; ok=1; }
  rm -f "$d/calls"
  out="$(IDEIL_SUITE_TOOLCHAIN_DIR="$d/tc" LAKE_CALLS="$d/calls" LAKE_FAIL=1 figure_statements check)" || true
  [ "$(cat "$d/calls")" = "build $imports" ] && echo "$out" | grep -q 'FAIL: lake build of the modules manual/tests/FigureStatements.lean imports' \
    && echo "  ok   a failed build of the imports fails the check before the file is elaborated" || { echo "  FAIL a failed build of the imports: $out"; ok=1; }
  # the site's generator runs once (generate), and an error that it prints fails the step: a
  # stand-in lake records its calls
  mkdir -p "$d/gen/manual" "$d/gen-elan/bin"
  printf '%s\n' '#!/usr/bin/env bash' 'echo "$*" >>"$GEN_CALLS"' \
    '[ -n "${GEN_FAIL:-}" ] && echo "An error was encountered!"; exit 0' >"$d/gen-elan/bin/lake"
  chmod +x "$d/gen-elan/bin/lake"
  ( cd "$d/gen" && ELAN_HOME="$d/gen-elan" GEN_CALLS="$d/gen-calls" generate >/dev/null ) \
    && [ "$(cat "$d/gen-calls")" = "exe ideil-manual --output _out" ] \
    && echo "  ok   the site's generator runs once" || { echo "  FAIL the generator's runs: $(cat "$d/gen-calls" 2>/dev/null)"; ok=1; }
  rm -f "$d/gen-calls"
  out="$(cd "$d/gen" && ELAN_HOME="$d/gen-elan" GEN_CALLS="$d/gen-calls" GEN_FAIL=1 generate 2>&1)" && st=0 || st=$?
  [ "$st" = 1 ] && [ "$(cat "$d/gen-calls")" = "exe ideil-manual --output _out" ] && echo "$out" | grep -q '   An error was encountered!' \
    && echo "  ok   an error of the generator's one run fails the step" || { echo "  FAIL an error of the generator: $st $out"; ok=1; }
  # the copies' folders reach the audit through a file (audit_libs), with the status of the copies:
  # a stand-in scripts/figure-audit.sh prints two folders, one with newlines, and fails when asked
  mkdir -p "$d/fa/scripts" "$d/fa/plain" "$d/fa/failing" "$d/fa/fdless"
  printf '%s\n' '#!/usr/bin/env bash' '[ "$3" = --nul ] && printf "%s\0" /x/f1 "$FA_LINES"; exit "${FA_EXIT:-0}"' >"$d/fa/scripts/figure-audit.sh"
  local -a args=()
  local FA_LINES; FA_LINES="$(printf '/x\n--lib\n/f2')"; export FA_LINES
  ( cd "$d/fa" && audit_libs "$d/fa/plain" ) && audit_lib_args "$d/fa/plain/folders" \
    && [ "${#args[@]}" = 4 ] && [ "${args[0]} ${args[1]} ${args[2]}" = "--lib /x/f1 --lib" ] && [ "${args[3]}" = "$FA_LINES" ] \
    && echo "  ok   the folders of the copies reach the audit through a file" || { echo "  FAIL the folders of the copies"; ok=1; }
  ! ( cd "$d/fa" && FA_EXIT=1 audit_libs "$d/fa/failing" ) && echo "  ok   a failure of the copies fails the audit's step" \
    || { echo "  FAIL a failure of the copies passed"; ok=1; }
  # and so in a sandbox that refuses every read of /dev/fd, where a process substitution reads
  # nothing (stricter than phase A's sandbox, in which a program cannot open the shell's `<(...)`)
  local fdless='(version 1)(allow default)(deny file-read* (regex #"^/dev/fd/"))' sbx=0
  in_sandbox || sbx=$?
  if [ "$sbx" = 1 ]; then
    [ "$(/usr/bin/sandbox-exec -p "$fdless" /bin/bash -c 'n=0; while read -r _; do n=$((n+1)); done < <(echo a); echo $n' 2>/dev/null)" = 0 ] \
      && ( cd "$d/fa" && /usr/bin/sandbox-exec -p "$fdless" /bin/bash -c "$(declare -f audit_libs); audit_libs '$d/fa/fdless'" ) \
      && cmp -s "$d/fa/plain/folders" "$d/fa/fdless/folders" \
      && echo "  ok   in a sandbox where a process substitution reads nothing, every folder reaches the audit" \
      || { echo "  FAIL the folders of the copies in a sandbox without /dev/fd"; ok=1; }
  else
    echo "  --   the folders of the copies in a sandbox without /dev/fd: not run (this run is in a sandbox, or has no sandbox-exec)"
  fi
  # the copies of compiled files that the audit reads (scripts/figure-audit.sh)
  bash scripts/figure-audit.sh --selftest | sed 's/^/  /' && [ "${PIPESTATUS[0]}" = 0 ] || ok=1
  bash tests/build/notice_check.sh || ok=1
  # the record of the site's files against their sources (tests/build/site_asset_sources.sh)
  bash tests/build/site_asset_sources.sh --selftest | sed 's/^/  /' && [ "${PIPESTATUS[0]}" = 0 ] || ok=1
  python3 -I scripts/docs-ratchet.py --selftest | sed 's/^/  /' && [ "${PIPESTATUS[0]}" = 0 ] || ok=1
  rm -rf "$d"
  [ "$ok" = 0 ] && echo "docs-build selftest: PASS" || echo "docs-build selftest: FAIL"
  return "$ok"
}
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
# shellcheck disable=SC1091
source scripts/env.sh
force=0; printfp=0; writestatements=0; auditmode=check; recordok=0; sitemode=check
for a in "$@"; do
  case "$a" in
    --force) force=1 ;;
    --fingerprint) printfp=1 ;;
    --selftest) selftest; exit $? ;;
    --figure-statements) writestatements=1 ;;
    --figure-audit) auditmode=write ;;
    --site-assets) sitemode=write ;;
    --audit-record-in-sandbox) recordok=1 ;;
    -h|--help) sed -n '4,40p' "$0"; exit 0 ;;
    *) echo "usage: $0 [--force] [--fingerprint] [--selftest] [--figure-statements] [--figure-audit] [--site-assets] [--audit-record-in-sandbox]" >&2; exit 2 ;;
  esac
done

# fingerprint: the inputs' paths and content hashes, sorted (LC_ALL=C: the same order everywhere)
fingerprint() {
  { {
    find manual -name '*.lean' -not -path 'manual/.lake/*' -not -path 'manual/_out/*'
    find manual/static -type f 2>/dev/null
    find vendor/licenses -type f
    printf '%s\n' manual/lakefile.lean manual/lake-manifest.json manual/lean-toolchain lake-manifest.json
    find Ideil/ IdeilGui/ IdeilArt/ -name '*.lean'
    ls ./*.lean | sed 's|^\./||'
    # what the checked roles read: the registries ({env}, {cfun}), the C sources ({cfun}'s lines)
    printf '%s\n' docs/FEATURES.md docs/PURITY.md
    # what the figures are drawn from (manual/Manual/Figures/Data.lean)
    printf '%s\n' scripts/layers.txt LeanTests/Reach/Allow.lean
    # what the site's style sheets and scripts are compared with (site_record)
    printf '%s\n' scripts/site-assets.txt
    find c mac -name '*.[cmh]'
  } | LC_ALL=C sort -u | while read -r f; do printf '%s %s\n' "$(shasum -a 256 "$f" | cut -d' ' -f1)" "$f"; done
    git ls-files | shasum -a 256 | cut -d' ' -f1   # the tracked paths {file} accepts
  } | shasum -a 256 | cut -d' ' -f1
}
hl=manual/.lake/build/highlighted
wanted=manual/.lake/build/highlighted-wanted
# hl_modules: the modules to highlight, one per line: those with a JSON whose source still exists,
# and those the pages asked for (Manual.Meta.Excerpt leaves an empty file named after the module)
hl_modules() {
  {
    [ -d "$hl" ] && find "$hl" -name '*.json' | sed "s|^$hl/||; s|\.json\$||; s|/|.|g"
    [ -d "$wanted" ] && ls "$wanted"
  } | LC_ALL=C sort -u | while read -r m; do
    [ -f "$(echo "$m" | tr . /).lean" ] && echo "$m"
  done
  return 0
}
# hl_stamp: the content hashes of the highlighted JSONs (one line)
hl_stamp() {
  [ -d "$hl" ] || return 0
  find "$hl" -name '*.json' | LC_ALL=C sort | xargs shasum -a 256 2>/dev/null | shasum -a 256 | cut -d' ' -f1
}
# checking_pages: the manual's pages that use a checked role or quote code ({file}, {env}, {cfun},
# {declSource …}, {declSig …}), and the figure modules that read files, as Lean files
checking_pages() {
  grep -rlE '(^|[^`])\{(file|env|cfun|declSource|declSig)[ }]' manual/Manual manual/Manual.lean \
    --include='*.lean' 2>/dev/null | grep -v '^manual/Manual/Meta/' || true
  # the figure modules whose terms read files (manual/Manual/Figures/Data.lean)
  grep -rlE '(module_imports|layer_table|spawn_sites|shot_targets)%' manual/Manual/Figures \
    --include='*.lean' 2>/dev/null | grep -v '^manual/Manual/Figures/Data.lean' || true
}
# checks_stamp: a hash of what the checked roles and the figures read besides the pages
# themselves: the highlighted JSONs, the two registries, the tracked paths, the C sources, the
# layer table, the start sites, the shots' targets and the executables' roots
checks_stamp() {
  {
    hl_stamp
    cat docs/FEATURES.md docs/PURITY.md
    git ls-files
    find c mac -name '*.[cmh]' | LC_ALL=C sort | xargs cat
    # what the figures read: the layer table, the start sites, the shots' targets, the headers of
    # the modules the manual cannot import
    cat scripts/layers.txt LeanTests/Reach/Allow.lean Main.lean ProductMain.lean EngineMain.lean \
      IdeilGui/Main.lean IdeilGui/ProductMain.lean
    find manual/static/shots -name '*.targets.txt' | LC_ALL=C sort | xargs cat
  } | shasum -a 256 | cut -d' ' -f1
}
# verso_manual_alias: makes manual/.lake/packages/«pilean-verso-manual» a link to the folder
# pilean-verso-manual. PILean's trust check of the site's renderer (`workspacePackages` in
# PILean.Trust.Attr) looks for a package's folder under the name that lake-manifest.json writes,
# which has guillemets around a name with a hyphen, while Lake clones the package into the folder
# without them; without the link the check refuses the renderer and the build of any figure with a
# linked theorem fails. The link points into the same package folder, so it trusts nothing more.
verso_manual_alias() {
  local pkgs=manual/.lake/packages
  [ -d "$pkgs/pilean-verso-manual" ] || return 0
  [ -L "$pkgs/«pilean-verso-manual»" ] && [ "$(readlink "$pkgs/«pilean-verso-manual»")" = pilean-verso-manual ] && return 0
  [ -e "$pkgs/«pilean-verso-manual»" ] && { echo "docs-build: $pkgs/«pilean-verso-manual» exists and is not the link" >&2; return 1; }
  ln -s pilean-verso-manual "$pkgs/«pilean-verso-manual»"
}
# highlight: builds the highlighted JSON of every module of hl_modules (dropping the JSON of a
# module whose source is gone); then, when what the checked roles read changed since the last
# build, removes the Lake traces of the pages that use them, so Lake elaborates them again (Lake
# tracks a page's source and imports, not the files a role reads)
highlight() {
  local mods targets m stamp
  [ -d "$hl" ] && find "$hl" -name '*.json' | while read -r j; do
    m="${j#"$hl"/}"; [ -f "${m%.json}.lean" ] || rm -f "$j" "$j.trace" "$j.hash"
  done
  mods="$(hl_modules)"
  rm -rf "$wanted"
  if [ -n "$mods" ]; then
    targets="$(echo "$mods" | sed 's/^/+/; s/$/:highlighted/' | tr '\n' ' ')"
    echo "== highlighted sources of $(echo "$mods" | wc -l | tr -d ' ') quoted modules"
    # shellcheck disable=SC2086
    (cd manual && "${ELAN_HOME:-$HOME/.elan}/bin/lake" build $targets) >"$hl.log" 2>&1 || {
      grep -v '^✔' "$hl.log" | tail -30; return 1; }
  fi
  stamp="$(checks_stamp)"
  if [ "$stamp" != "$(cat manual/.lake/build/checked-roles.stamp 2>/dev/null)" ]; then
    for f in $(checking_pages); do
      rel="${f#manual/}"; rm -f "manual/.lake/build/lib/lean/${rel%.lean}.trace"
    done
    mkdir -p manual/.lake/build && echo "$stamp" >manual/.lake/build/checked-roles.stamp
  fi
  return 0
}
# role_checks: elaborates manual/tests/RoleChecks.lean (in manual/, with the manual's build) and
# passes when its errors are exactly one for each of its `expect:` lines, each containing that text
role_checks() {
  local out trace count
  trace="$(mktemp "${TMPDIR:-/tmp}"/ideil-role-trace.XXXXXX)" || return 1
  out="$(cd manual && "${ELAN_HOME:-$HOME/.elan}/bin/lake" env /usr/bin/env GIT_TRACE="$trace" lean tests/RoleChecks.lean 2>&1)"
  count="$(grep -c 'built-in: git ls-files' "$trace")"
  rm -f "$trace"
  if [ "$count" != 1 ]; then
    echo "   FAIL: expected one git ls-files for the file roles, got $count"
    return 1
  fi
  python3 -I - "$out" manual/tests/RoleChecks.lean <<'PY'
import re, sys
out, fixture = sys.argv[1], sys.argv[2]
expects = [l[len("expect: "):].strip() for l in open(fixture, encoding="utf-8") if l.startswith("expect: ")]
blocks, cur = [], None
for line in out.split("\n"):
    if re.match(r"^\S+\.lean:\d+:\d+: (error|warning)", line):
        cur = [line]; blocks.append(cur)
    elif cur is not None:
        cur.append(line)
texts = ["\n".join(b) for b in blocks]
bad = [e for e in expects if sum(e in t for t in texts) != 1]
extra = [t for t in texts if not any(e in t for e in expects)]
for e in bad:
    print(f"   FAIL: no single error containing: {e}")
for t in extra:
    print("   FAIL: unexpected message:\n     " + t.replace("\n", "\n     "))
print(f"   {len(expects)} broken uses, {len(texts)} errors" + ("" if bad or extra else ", each as expected"))
sys.exit(1 if bad or extra else 0)
PY
}
if [ "$writestatements" = 1 ]; then
  echo "== the record of the figures' statements (manual/figure-statements.txt)"
  figure_statements write; exit $?
fi
fp="$(fingerprint)"
if [ "$printfp" = 1 ]; then echo "$fp"; exit 0; fi

site=manual/_out/html-multi
stamp=manual/_out/.fingerprint
if [ "$force" = 0 ] && [ -f "$site/index.html" ] && [ "$(cat "$stamp" 2>/dev/null)" = "$fp" ]; then
  echo "docs-build: fresh ($fp)"
else
  t0=$(date +%s)
  verso_manual_alias || { echo "docs-build: FAIL (the link of the Verso adapter's package folder)"; exit 1; }
  highlight || { echo "docs-build: FAIL (highlighted sources)"; exit 1; }
  # the logo the manual shows, drawn by PILean into the root's build folder (IdeilArt)
  echo "== lake build ideil-art-logo (the manual's logo)"
  "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build ideil-art-logo >/dev/null || { echo "docs-build: FAIL (lake build ideil-art-logo)"; exit 1; }
  echo "== lake build (manual/)"
  log="$(mktemp "${TMPDIR:-/tmp}"/ideil-docs-build.XXXXXX)"
  if ! (cd manual && "${ELAN_HOME:-$HOME/.elan}/bin/lake" build) >"$log" 2>&1; then
    if [ -n "$(ls "$wanted" 2>/dev/null)" ]; then
      echo "   pages asked for new highlighted modules: $(ls "$wanted" | tr '\n' ' ')"
      highlight || { rm -f "$log"; echo "docs-build: FAIL (highlighted sources)"; exit 1; }
      echo "== lake build (manual/), again"
      (cd manual && "${ELAN_HOME:-$HOME/.elan}/bin/lake" build) >"$log" 2>&1 || {
        grep -v '^✔' "$log" | tail -40; rm -f "$log"; echo "docs-build: FAIL (lake build in manual/)"; exit 1; }
    else
      grep -v '^✔' "$log" | tail -40; rm -f "$log"; echo "docs-build: FAIL (lake build in manual/)"; exit 1
    fi
  fi
  if grep -qE '^(⚠|warning:)' "$log"; then
    grep -E -A4 '^(⚠|warning:)' "$log" | head -40; rm -f "$log"; echo "docs-build: FAIL (warnings in the manual's build)"; exit 1
  fi
  rm -f "$log"
  echo "== role checks (manual/tests/RoleChecks.lean)"
  role_checks || { echo "docs-build: FAIL (role checks)"; exit 1; }
  echo "== ideil-manual --output _out"
  generate || { echo "docs-build: FAIL (ideil-manual reported errors; no fingerprint written)"; exit 1; }
  echo "$fp" >"$stamp"
  echo "   built in $(( $(date +%s) - t0 )) s"
fi

echo "== checks ($site)"
fail=0
for f in -verso-data/pilean-figures/manifest.json Figures/index.html index.html User-Guide/index.html User-Guide/Getting-Started/index.html Architecture/index.html \
         API-Reference/index.html Non-Lean-Surface/index.html -verso-data/ideil-logo.png \
         theme-toggle.js book.css Licences/index.html licenses/README.md licenses/IDEiL-Apache-2.0.txt; do
  [ -s "$site/$f" ] || { echo "   FAIL: $f missing"; fail=1; }
done
python3 -I scripts/notice-check.py manual "$site/Licences/index.html" || fail=1
# Check even a cached site. Read the licence texts at the manual's exact git revisions,
# since the adapter and the library can come from separate revisions of PILean.
python3 -I - "$site" <<'PY' || fail=1
import hashlib, json, re, subprocess, sys
from pathlib import Path

site = Path(sys.argv[1])
page = (site / "Licences/index.html").read_text()
texts = Path("vendor/licenses")
for text in texts.glob("*.txt"):
    if text.read_bytes() != (site / "licenses" / text.name).read_bytes():
        sys.exit(f"FAIL: the site copy of {text} differs")
    if f'href="licenses/{text.name}"' not in page:
        sys.exit(f"FAIL: the Licenses page omits {text.name}")

pins = Path("scripts/toolchain-pins.txt").read_text().splitlines()
if "toolchain " + Path("lean-toolchain").read_text().strip() not in pins:
    sys.exit("FAIL: the licence pins are for another Lean toolchain")
for source, copy in [("LICENSE", "Lean-4-Apache-2.0.txt"),
                     ("LICENSES", "Lean-4-bundled-LICENSES.txt")]:
    digest = hashlib.sha256((texts / copy).read_bytes()).hexdigest()
    if f"{digest}  {source}" not in pins:
        sys.exit(f"FAIL: {copy} differs from the pinned Lean {source}")

packages = json.loads(Path("manual/lake-manifest.json").read_text())["packages"]
revs = {p["name"].strip("«»"): p["rev"] for p in packages if p["type"] == "git"}
for name, source, copy in [
        ("leantex", "LICENSE", "IDEiL-Apache-2.0.txt"),
        ("leantex", "LICENSE-KaTeX", "KaTeX-MIT.txt"),
        ("leantex", "fonts/newcomputermodern/License.txt", "New-Computer-Modern-License.txt"),
        ("leantex", "fonts/GUST-FONT-LICENSE.txt", "GUST-FONT-LICENSE.txt"),
        ("leantex", "fonts/LPPL-1.3c.txt", "LPPL-1.3c.txt"),
        ("pilean", "LICENSE", "PILean-Apache-2.0.txt"),
        ("pilean-verso-manual", "LICENSE", "PILean-Apache-2.0.txt"),
        ("leancad", "LICENSE-APACHE", "leancad-Apache-2.0.txt"),
        ("leancad", "LICENSE-MIT", "leancad-MIT.txt"),
        ("verso", "LICENSE", "Verso-Apache-2.0.txt"),
        ("subverso", "LICENSE", "SubVerso-Apache-2.0.txt")]:
    rev = revs.get(name, "")
    if not re.fullmatch("[0-9a-f]{40}", rev):
        sys.exit(f"FAIL: no manual revision for {name}")
    package = Path("manual/.lake/packages") / name
    try:
        data = subprocess.check_output(["git", "--no-replace-objects", "-C", str(package),
                                        "cat-file", "blob", f"{rev}:{source}"])
    except subprocess.CalledProcessError:
        sys.exit(f"FAIL: cannot read {source} in {package} at {rev}")
    if (texts / copy).read_bytes() != data:
        sys.exit(f"FAIL: {copy} differs from {name} at {rev} ({source})")
PY
grep -q 'data-theme="dark"' "$site/book.css" || { echo "   FAIL: book.css has no dark theme (verso fork without the Manual dark theme?)"; fail=1; }
grep -q 'ideil-hero' "$site/index.html" || { echo "   FAIL: the landing page has no banner"; fail=1; }
ext="$(grep -rhoE '<(script|link)[^>]*(src|href)="https?://[^"]*"' "$site" --include='*.html' | sort -u || true)"
if [ -n "$ext" ]; then echo "   FAIL: pages load from the network:"; echo "$ext" | sed 's/^/     /'; fail=1; fi
# every screenshot a page names is in the site (`:::shot`, from manual/static/shots/)
for img in $(grep -rhoE 'src="shots/[^"]+"' "$site" --include='*.html' | sed 's/^src="//; s/"$//' | sort -u); do
  [ -s "$site/$img" ] || { echo "   FAIL: $img missing"; fail=1; }
done
# every figure's page shows its code as highlighted source: a page that fell back to signatures says
# "Shown by its signature" (PILean's `signatureOnlyText`), as when SubVerso could not find a module's source
figpages="$(find "$site/Figures" -mindepth 2 -name index.html 2>/dev/null | wc -l | tr -d ' ')"
[ "$figpages" -gt 0 ] || { echo "   FAIL: no figure pages under Figures/"; fail=1; }
sigpages="$(grep -rl 'Shown by its signature' "$site/Figures" --include=index.html 2>/dev/null || true)"
if [ -n "$sigpages" ]; then
  echo "   FAIL: figure pages that show signatures instead of highlighted source:"; echo "$sigpages" | sed 's/^/     /'; fail=1
fi
standing_words || { echo "   FAIL: the words of scripts/release-data.py are not those of the pinned PILean"; fail=1; }
figure_audit "$site" "$auditmode" || fail=1
figure_statements check || fail=1
site_record "$site" "$sitemode" || fail=1
# the record's lines that are files of the pinned packages or of this repository are those files
bash tests/build/site_asset_sources.sh --required | sed 's/^/   /'
[ "${PIPESTATUS[0]}" = 0 ] || { echo "   FAIL: a line of scripts/site-assets.txt is not the file that it stands for"; fail=1; }
# the release's chapter pages carry the anchors Verso gives the same blocks (proved-pages.py anchors)
/usr/bin/python3 -I -S scripts/proved-pages.py anchors "$site" manual/proved-chapter.json | sed 's/^/   /'
[ "${PIPESTATUS[0]}" = 0 ] || { echo "   FAIL: an anchor of the release's chapter pages is not on its block in the Verso chapter"; fail=1; }
bad="$(example_messages "$site")"
if [ -n "$bad" ]; then echo "   FAIL: Lean examples with a warning or an error:"; echo "$bad" | sed 's/^/     /'; fail=1; fi
pages="$(find "$site" -name index.html | wc -l | tr -d ' ')"
[ "$fail" = 0 ] || { echo "docs-build: FAIL"; exit 1; }
# the coverage gate (every FEATURES row has a section; the generated references are current);
# IDEIL_DOCS_COVERAGE=off skips it
if [ "${IDEIL_DOCS_COVERAGE:-on}" != off ]; then
  bash scripts/docs-coverage.sh | sed 's/^/   /' ; [ "${PIPESTATUS[0]}" = 0 ] || { echo "docs-build: FAIL (docs-coverage)"; exit 1; }
fi
echo "docs-build: PASS ($pages pages, $(du -sh "$site" | cut -f1), fingerprint $fp)"
