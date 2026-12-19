#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# Prepares the package folders that the proofs check (scripts/proofs-check.sh) reads, for a reader
# who checks a release from a new clone of the public repository. The sealed build takes each git
# package of lake-manifest.json from the git objects of .lake/packages/<name> and refuses objects
# that do not hold the whole history of the pinned revision (`git fsck --strict`), so a partial
# clone (what Lake makes) does not pass. First, .lake and .lake/packages must be folders of this
# checkout (no symbolic link, nothing that resolves outside it); then, for each git package of this
# checkout's lake-manifest.json:
#   - no folder .lake/packages/<name>: a new git repository whose origin is the manifest's URL, with
#     every object of the manifest's revision and its history fetched from that URL (no filter, no
#     tags), the revision checked out (detached); made in a new folder beside it and moved into
#     place only when the checkout worked;
#   - a folder that Lake made (a partial clone: remote.origin.promisor is true) whose origin is the
#     manifest's URL and whose HEAD is the manifest's revision: the missing objects fetched from
#     that URL (`git fetch --refetch --no-filter`, which fetches the revision's objects as a new
#     clone does);
#   - any other folder whose origin is the manifest's URL and whose HEAD is the manifest's revision:
#     left as it is;
#   - anything else (a symbolic link, a folder that is not a git repository, a .git file, an
#     alternates file, another URL, another revision): refused and left as it is.
# Last, the folders are checked as the sealed build checks them: `bash scripts/sealed-build.sh
# packages` copies the object files of each folder into a new repository in a private temporary
# folder and runs `git fsck --strict` at the revision there; the temporary folder is then removed.
# Each package fetched or completed is printed with its URL, its revision and the size of its git
# objects.
# The manifest is read before anything runs: each package must be of type git or path; a git
# package's name is a plain folder name, its revision 40 hexadecimal digits, its URL an https URL
# of printable ASCII characters only (0x21 to 0x7e: no blank, no control character, no DEL, nothing
# outside ASCII), else the script stops and prints no text of the manifest but an escaped form. A
# manifest with no git package passes with a line that says so (IDEiL's own manifest pins three).
# The script is in the trusted base (scripts/trusted-base.txt): a reader runs it before the proofs
# check, so it is reviewed as part of the check, and its digest is in the trusted-base digest that a
# reader compares first (docs/MAC-APP.md, "Check the proved chapter yourself"). It is the one
# trusted script that fetches: the tool check of `release-build.sh --selftest` takes `git fetch`
# and `git config --get` from this file only. The sealed build trusts nothing it did: it checks the
# packages itself (the object files, `git fsck --strict`, the revision, scripts/dependency-pins.txt).
#   bash scripts/fetch-packages.sh              prepare the folders (needs the network for a fetch)
#   bash scripts/fetch-packages.sh --selftest   the cases above on scratch repositories (no network)
# Git runs with an empty environment but for its fixed settings (no global or system configuration,
# no replace objects, no grafts, no hooks, no terminal prompt, no lazy fetch), with every setting
# that names a program for a fetch turned off (credential helpers, askpass, the SSH command, the
# alternate refs command, submodule recursion, automatic maintenance), and fetches only over https
# (a file URL only in the self-test).
# Exit status: 0 when every package passes the last check, 1 on a refusal or a failed step, 2 on a
# bad option.
# Shell, not Lean: it runs git before any Lean package of the checkout is present.
set -u
here="$(cd "$(/usr/bin/dirname "${BASH_SOURCE[0]}")" && pwd -P)"
protocols=https

# fpgit <args...>: git with an empty environment but for its fixed settings, no global or system
# configuration, no replace objects or grafts, no hooks, no prompt, no lazy fetch, every program a
# fetch could start turned off, and only the transports in $protocols.
fpgit() {
  /usr/bin/env -i PATH=/usr/bin:/bin LANG=C LC_ALL=C GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 \
    GIT_ATTR_NOSYSTEM=1 GIT_NO_REPLACE_OBJECTS=1 GIT_GRAFT_FILE=/dev/null GIT_ALLOW_PROTOCOL="$protocols" \
    GIT_TERMINAL_PROMPT=0 GIT_NO_LAZY_FETCH=1 \
    /usr/bin/git -c core.hooksPath=/dev/null -c core.fsmonitor=false -c advice.detachedHead=false \
    -c advice.graftFileDeprecated=false -c credential.helper= -c core.askPass= -c core.sshCommand= \
    -c core.alternateRefsCommand= -c fetch.recurseSubmodules=false -c submodule.recurse=false -c gc.auto=0 \
    -c maintenance.auto=false "$@"
}

# packages MANIFEST: one line `<name> TAB <rev> TAB <url>` for each git package of MANIFEST, each
# field checked for its form (see the header); fails on any other form, naming the package by its
# position and an escaped form of the text (never the text itself).
packages() {
  /usr/bin/python3 -I -S - "$1" "$protocols" <<'PY'
import json, re, sys
schemes = tuple(p + "://" for p in sys.argv[2].split(":"))
def say(i, what, text):
    sys.exit(f"fetch-packages: the manifest's package {i} has {what} this script does not take: "
             f"{ascii(text)[:120]}")
try:
    doc = json.load(open(sys.argv[1], encoding="utf-8"))
except (OSError, ValueError) as e:
    sys.exit(f"fetch-packages: lake-manifest.json cannot be read as JSON ({type(e).__name__})")
pkgs = doc.get("packages") if isinstance(doc, dict) else None
if not isinstance(pkgs, list):
    sys.exit("fetch-packages: lake-manifest.json has no list of packages")
for i, p in enumerate(pkgs, 1):
    if not isinstance(p, dict) or p.get("type") not in ("git", "path"):
        say(i, "a type", p.get("type") if isinstance(p, dict) else p)
    if p["type"] != "git":
        continue
    name, rev, url = p.get("name"), p.get("rev"), p.get("url")
    if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.-]*", name.strip("«»")):
        say(i, "a name", name)
    if not isinstance(rev, str) or not re.fullmatch(r"[0-9a-f]{40}", rev):
        say(i, "a revision", rev)
    if not isinstance(url, str) or not url.startswith(schemes) or any(not 0x21 <= ord(c) <= 0x7e for c in url):
        say(i, "a URL", url)
    print(f"{name.strip('«»')}\t{rev}\t{url}")
PY
}

# size DIR: the size of DIR's git objects, in KiB.
size() { echo "$(/usr/bin/du -sk "$1/.git/objects" | /usr/bin/cut -f1) KiB"; }

# prepare DIR NAME REV URL: the folder DIR/NAME as the header says; prints what it did.
prepare() {
  local dir="$1" name="$2" rev="$3" url="$4" dst tmp
  dst="$dir/$name"
  if [ ! -e "$dst" ] && [ ! -L "$dst" ]; then
    tmp="$(/usr/bin/mktemp -d "$dir/.fetch-$name.XXXXXX")" || return 1
    if fpgit init -q --template= "$tmp" && fpgit -C "$tmp" remote add origin "$url" \
        && fpgit -C "$tmp" fetch -q --no-tags --no-filter origin "$rev" \
        && fpgit -C "$tmp" checkout -q --detach "$rev" \
        && [ "$(fpgit -C "$tmp" rev-parse HEAD)" = "$rev" ] && /bin/mv "$tmp" "$dst"; then
      echo "fetch-packages: $name: fetched $url at $rev ($(size "$dst"))"
      return 0
    fi
    /bin/rm -rf "$tmp"
    echo "fetch-packages: $name: the fetch of $url at $rev failed"; return 1
  fi
  # a plain repository: a folder (no link) whose .git is a folder (not a .git file that points
  # elsewhere), with no alternates file (objects borrowed from another repository)
  [ -d "$dst" ] && [ ! -L "$dst" ] && [ -d "$dst/.git" ] && [ ! -L "$dst/.git" ] \
    || { echo "fetch-packages: $name: $dst is not a plain git repository; move it aside and run again"; return 1; }
  [ ! -e "$dst/.git/objects/info/alternates" ] && [ ! -e "$dst/.git/objects/info/http-alternates" ] \
    || { echo "fetch-packages: $name: $dst borrows objects from another repository (alternates); move it aside and run again"; return 1; }
  # its origin is the manifest's URL, and its HEAD the manifest's revision
  [ "$(fpgit -C "$dst" config --get remote.origin.url)" = "$url" ] \
    || { echo "fetch-packages: $name: the origin of $dst is not $url; move it aside and run again"; return 1; }
  [ "$(fpgit -C "$dst" rev-parse --verify HEAD 2>/dev/null)" = "$rev" ] \
    || { echo "fetch-packages: $name: $dst is not at $rev; move it aside and run again"; return 1; }
  if [ "$(fpgit -C "$dst" config --get remote.origin.promisor)" = true ]; then
    fpgit -C "$dst" fetch -q --no-tags --refetch --no-filter "$url" "$rev" \
      || { echo "fetch-packages: $name: the fetch of the missing objects from $url failed"; return 1; }
    echo "fetch-packages: $name: completed the partial clone from $url at $rev ($(size "$dst"))"
  else
    echo "fetch-packages: $name: present at $rev"
  fi
}

# inside ROOT PATH: whether PATH, if it exists, is a folder (not a symbolic link) whose physical
# path is ROOT/PATH (ROOT itself physical).
inside() {
  [ ! -e "$1/$2" ] && [ ! -L "$1/$2" ] && return 0
  [ -d "$1/$2" ] && [ ! -L "$1/$2" ] && [ "$(cd "$1/$2" && pwd -P)" = "$1/$2" ]
}

# prepare_all ROOT: every git package of ROOT/lake-manifest.json prepared in ROOT/.lake/packages
# (ROOT a physical path), then the sealed build's own check of the folders in a private temporary
# folder.
prepare_all() {
  local root="$1" list name rev url bad=0 tmp rc
  list="$(packages "$root/lake-manifest.json" 2>&1)" || { printf '%s\n' "$list"; return 1; }
  if [ -z "$list" ]; then
    echo "fetch-packages: PASS (lake-manifest.json names no git package; nothing to fetch)"; return 0
  fi
  inside "$root" .lake && inside "$root" .lake/packages \
    || { echo "fetch-packages: FAIL (.lake or .lake/packages is a symbolic link or not a folder of this checkout)"; return 1; }
  /bin/mkdir -p "$root/.lake/packages" && inside "$root" .lake && inside "$root" .lake/packages \
    || { echo "fetch-packages: FAIL (.lake/packages cannot be made in this checkout)"; return 1; }
  while IFS="$(printf '\t')" read -r name rev url; do
    [ -n "$name" ] || continue
    prepare "$root/.lake/packages" "$name" "$rev" "$url" || bad=1
  done <<<"$list"
  [ "$bad" = 0 ] || { echo "fetch-packages: FAIL"; return 1; }
  # the folder by its physical path: the sealed build's copy (cpio) writes through no symbolic link,
  # and the account's temporary folder is under /var, a link to /private/var
  tmp="$(/usr/bin/mktemp -d "${TMPDIR:-/tmp}/ideil-fetch-packages.XXXXXX")" && tmp="$(cd "$tmp" && pwd -P)" || return 1
  /bin/bash "$here/sealed-build.sh" packages "$root/lake-manifest.json" "$tmp/packages" "$root/.lake/packages" \
    | /usr/bin/sed 's/^/   /'
  rc="${PIPESTATUS[0]}"
  /bin/rm -rf "$tmp"
  [ "$rc" = 0 ] || { echo "fetch-packages: FAIL (the folders do not pass the sealed build's check of the packages)"; return 1; }
  echo "fetch-packages: PASS (every package of lake-manifest.json passes the sealed build's check of the packages)"
}

# checkout DIR REV URL: a stand-in checkout DIR whose lake-manifest.json names the git package `pkg`
# at REV from URL, with an empty .lake/packages.
checkout() {
  /bin/mkdir -p "$1/.lake/packages"
  printf '{"version": "1.1.0", "packages": [{"type": "git", "name": "pkg", "rev": "%s", "url": "%s", "inherited": false}]}\n' \
    "$2" "$3" >"$1/lake-manifest.json"
}

# selftest: the cases of the header on scratch repositories over the file transport.
selftest() {
  local T bad=0 rev out up c
  T="$(/usr/bin/mktemp -d "${TMPDIR:-/tmp}/ideil-fetch-packages-selftest.XXXXXX")" && T="$(cd "$T" && pwd -P)" || return 1
  protocols="file"
  # a package with three commits, served over the file transport (which takes a filter when told)
  /bin/mkdir -p "$T/src/d" && fpgit init -q --template= "$T/src" || return 1
  for i in 1 2 3; do
    echo "$i" >"$T/src/d/f$i" && echo "top $i" >"$T/src/top$i"
    fpgit -C "$T/src" add -A && fpgit -C "$T/src" -c user.name=t -c user.email=t@example.com commit -q -m "c$i" || return 1
  done
  rev="$(fpgit -C "$T/src" rev-parse HEAD)"
  up="/usr/bin/git -c uploadpack.allowFilter=true upload-pack"
  # no folder: fetched, and the sealed build's check passes (with a temporary folder named through a
  # symbolic link, as the account's own is)
  /bin/mkdir -p "$T/tmpdir" && /bin/ln -s "$T/tmpdir" "$T/tmplink"
  checkout "$T/a" "$rev" "file://$T/src"; out="$(TMPDIR="$T/tmplink/" prepare_all "$T/a")" || { echo "selftest: a missing package was not fetched: $out"; bad=1; }
  case "$out" in *"pkg: fetched file://$T/src at $rev"*) ;; *) echo "selftest: the fetch was not printed: $out"; bad=1 ;; esac
  [ -z "$(/bin/ls -A "$T/a/.lake/packages" | /usr/bin/grep -v '^pkg$')" ] || { echo "selftest: the fetch left a folder beside the package"; bad=1; }
  # a second run leaves the folder as it is
  out="$(prepare_all "$T/a")" && case "$out" in *"pkg: present at $rev"*) ;; *) false ;; esac \
    || { echo "selftest: a prepared package was not taken as it is: $out"; bad=1; }
  # a partial clone as Lake makes it: the sealed build's check refuses it before, and passes after
  checkout "$T/b" "$rev" "file://$T/src"; fpgit init -q "$T/b/.lake/packages/pkg" && fpgit -C "$T/b/.lake/packages/pkg" remote add origin "file://$T/src" \
    && fpgit -C "$T/b/.lake/packages/pkg" fetch -q --upload-pack="$up" --filter=tree:0 origin "$rev" \
    && fpgit -C "$T/b/.lake/packages/pkg" update-ref --no-deref HEAD "$rev" || { echo "selftest: no partial clone"; bad=1; }
  [ "$(fpgit -C "$T/b/.lake/packages/pkg" config --get remote.origin.promisor)" = true ] \
    || { echo "selftest: the stand-in is not a partial clone"; bad=1; }
  /bin/bash "$here/sealed-build.sh" packages "$T/b/lake-manifest.json" "$T/b-before" "$T/b/.lake/packages" >/dev/null 2>&1 \
    && { echo "selftest: the sealed build's check took the partial clone (the case tests nothing)"; bad=1; }
  out="$(prepare_all "$T/b")" && case "$out" in *"pkg: completed the partial clone"*PASS*) ;; *) false ;; esac \
    || { echo "selftest: a partial clone was not completed: $out"; bad=1; }
  # refused, and left as they were, each by its own check (the message names the check): another
  # URL (an empty repository), another revision, a link, a folder without git, an alternates file
  # (a copy of the prepared package that borrows objects), a .git file that points at the prepared
  # package's repository, and the right revision with another origin URL
  checkout "$T/c" "$rev" "file://$T/src"; fpgit init -q "$T/c/.lake/packages/pkg" && fpgit -C "$T/c/.lake/packages/pkg" remote add origin https://example.com/other.git
  checkout "$T/d" "$rev" "file://$T/src"; /bin/cp -c -R "$T/a/.lake/packages/pkg" "$T/d/.lake/packages/pkg" && fpgit -C "$T/d/.lake/packages/pkg" checkout -q --detach "$rev~1"
  checkout "$T/e" "$rev" "file://$T/src"; /bin/ln -s "$T/a/.lake/packages/pkg" "$T/e/.lake/packages/pkg"
  checkout "$T/f" "$rev" "file://$T/src"; /bin/mkdir -p "$T/f/.lake/packages/pkg" && echo keep >"$T/f/.lake/packages/pkg/keep"
  checkout "$T/h" "$rev" "file://$T/src"; /bin/cp -c -R "$T/a/.lake/packages/pkg" "$T/h/.lake/packages/pkg" \
    && echo "$T/src/.git/objects" >"$T/h/.lake/packages/pkg/.git/objects/info/alternates"
  checkout "$T/i" "$rev" "file://$T/src"; /bin/mkdir -p "$T/i/.lake/packages/pkg" \
    && echo "gitdir: $T/a/.lake/packages/pkg/.git" >"$T/i/.lake/packages/pkg/.git"
  checkout "$T/j" "$rev" "file://$T/src"; /bin/cp -c -R "$T/a/.lake/packages/pkg" "$T/j/.lake/packages/pkg" \
    && fpgit -C "$T/j/.lake/packages/pkg" remote set-url origin "file://$T/other"
  for c in c:"the origin of" d:"is not at $rev" e:"not a plain git repository" f:"not a plain git repository" \
      h:"borrows objects from another repository" i:"not a plain git repository" j:"the origin of"; do
    out="$(prepare_all "$T/${c%%:*}")" && { echo "selftest: case ${c%%:*} was not refused: $out"; bad=1; }
    case "$out" in *"${c#*:}"*"move it aside and run again"*FAIL*) ;; *) echo "selftest: case ${c%%:*}: not refused by its check (${c#*:}): $out"; bad=1 ;; esac
  done
  [ "$(fpgit -C "$T/d/.lake/packages/pkg" rev-parse HEAD)" = "$(fpgit -C "$T/src" rev-parse "$rev~1")" ] \
    && [ -L "$T/e/.lake/packages/pkg" ] && [ "$(/bin/cat "$T/f/.lake/packages/pkg/keep")" = keep ] \
    && [ "$(fpgit -C "$T/c/.lake/packages/pkg" config --get remote.origin.url)" = https://example.com/other.git ] \
    && [ -f "$T/i/.lake/packages/pkg/.git" ] && [ -f "$T/h/.lake/packages/pkg/.git/objects/info/alternates" ] \
    && [ "$(fpgit -C "$T/j/.lake/packages/pkg" config --get remote.origin.url)" = "file://$T/other" ] \
    || { echo "selftest: a refused folder was changed"; bad=1; }
  # .lake or .lake/packages a symbolic link (here to a folder outside the checkout): refused before
  # anything is made, and nothing is written where the link points
  /bin/mkdir -p "$T/outside1" "$T/outside2" "$T/k1" "$T/k2/.lake"
  checkout "$T/k1" "$rev" "file://$T/src"; /bin/rm -rf "$T/k1/.lake" && /bin/ln -s "$T/outside1" "$T/k1/.lake"
  checkout "$T/k2" "$rev" "file://$T/src"; /bin/rm -rf "$T/k2/.lake/packages" && /bin/ln -s "$T/outside2" "$T/k2/.lake/packages"
  for c in k1 k2; do
    out="$(prepare_all "$T/$c")" && { echo "selftest: case $c (a linked .lake) was not refused: $out"; bad=1; }
    case "$out" in *"is a symbolic link or not a folder of this checkout"*) ;; *) echo "selftest: case $c: no refusal of the link printed: $out"; bad=1 ;; esac
  done
  [ -z "$(/bin/ls -A "$T/outside1" "$T/outside2" | /usr/bin/grep -v ':$' | /usr/bin/grep -v '^$')" ] \
    || { echo "selftest: a run through a linked .lake wrote outside the checkout"; bad=1; }
  # a manifest URL of a scheme this script does not fetch over is refused before anything runs
  checkout "$T/g" "$rev" "file://$T/src"; protocols=https; out="$(prepare_all "$T/g")" && { echo "selftest: a file URL was taken outside the self-test"; bad=1; }
  [ -z "$(/bin/ls -A "$T/g/.lake/packages")" ] || { echo "selftest: a refused manifest made a folder"; bad=1; }
  # a URL, name or revision with a character outside 0x21..0x7e (a blank, a control character such
  # as ESC or CR, DEL, a character outside ASCII) is refused, and its text is not printed raw
  protocols=file
  for c in "file://$T/src x" 'file://'"$T"'/src\u001b[2J' 'file://'"$T"'/src\r' 'file://'"$T"'/src\u007f' \
      'file://'"$T"'/src\u202e'; do
    checkout "$T/m" "$rev" "$c"; out="$(prepare_all "$T/m")" && { echo "selftest: a URL with a character outside 0x21..0x7e was taken"; bad=1; }
    case "$out" in *"has a URL this script does not take"*) ;; *) echo "selftest: a URL with a character outside 0x21..0x7e was not named: $(printf '%s' "$out" | /usr/bin/od -c | /usr/bin/head -3)"; bad=1 ;; esac
    LC_ALL=C /usr/bin/grep -q "$(printf '[\001-\011\013-\037\177\200-\377]')" <<<"$out" \
      && { echo "selftest: the refusal printed the manifest's text raw"; bad=1; }
    [ -z "$(/bin/ls -A "$T/m/.lake/packages")" ] || { echo "selftest: a refused URL made a folder"; bad=1; }
    /bin/rm -rf "$T/m"
  done
  /bin/mkdir -p "$T/n/.lake/packages"
  printf '{"packages": [{"type": "git", "name": "p\\u001b]0;x\\u0007", "rev": "%s", "url": "file://%s/src"}]}\n' "$rev" "$T" >"$T/n/lake-manifest.json"
  out="$(prepare_all "$T/n")" && { echo "selftest: a name with control characters was taken"; bad=1; }
  case "$out" in *"has a name this script does not take"*) ;; *) echo "selftest: a bad name was not named"; bad=1 ;; esac
  LC_ALL=C /usr/bin/grep -q "$(printf '[\001-\011\013-\037\177]')" <<<"$out" && { echo "selftest: the refusal printed a name raw"; bad=1; }
  printf '{"packages": [{"type": "git", "name": "p", "rev": "%s\\n", "url": "file://%s/src"}]}\n' "$rev" "$T" >"$T/n/lake-manifest.json"
  out="$(prepare_all "$T/n")" && { echo "selftest: a revision with a newline was taken"; bad=1; }
  # a manifest with no git package passes, saying so; one with a package of another type, or with
  # no list of packages, is refused (an empty list is never a silent pass)
  printf '{"packages": [{"type": "path", "name": "p", "dir": "x"}]}\n' >"$T/n/lake-manifest.json"
  out="$(prepare_all "$T/n")" && case "$out" in *"names no git package"*) ;; *) false ;; esac \
    || { echo "selftest: a manifest without a git package did not pass with its line: $out"; bad=1; }
  for c in '{"packages": [{"type": "Git", "name": "p", "rev": "x", "url": "x"}]}' '{"version": "1.1.0"}' '[]'; do
    printf '%s\n' "$c" >"$T/n/lake-manifest.json"
    out="$(prepare_all "$T/n")" && { echo "selftest: the manifest $c passed: $out"; bad=1; }
  done
  # git starts no credential helper and no askpass program: a package folder whose configuration
  # names a stand-in for both; `git credential fill` (which asks the helpers, then askpass) runs
  # neither through fpgit, and runs it without fpgit's settings (the case tests something)
  checkout "$T/q" "$rev" "file://$T/src"; /bin/cp -c -R "$T/a/.lake/packages/pkg" "$T/q/.lake/packages/pkg"
  printf '#!/bin/sh\necho ran >>"%s/ran"\n' "$T" >"$T/standin" && /bin/chmod +x "$T/standin"
  /usr/bin/git config -f "$T/q/.lake/packages/pkg/.git/config" credential.helper "!$T/standin"
  /usr/bin/git config -f "$T/q/.lake/packages/pkg/.git/config" core.askPass "$T/standin"
  printf 'protocol=https\nhost=example.com\n\n' | fpgit -C "$T/q/.lake/packages/pkg" credential fill >/dev/null 2>&1
  [ ! -e "$T/ran" ] || { echo "selftest: git started a credential helper or askpass program named by a package's configuration"; bad=1; }
  printf 'protocol=https\nhost=example.com\n\n' | /usr/bin/env -i PATH=/usr/bin:/bin GIT_CONFIG_GLOBAL=/dev/null \
    GIT_CONFIG_NOSYSTEM=1 GIT_TERMINAL_PROMPT=0 /usr/bin/git -C "$T/q/.lake/packages/pkg" credential fill >/dev/null 2>&1
  [ -e "$T/ran" ] || { echo "selftest: the stand-in helper does not run even without fpgit's settings (the case tests nothing)"; bad=1; }
  out="$(prepare_all "$T/q")" && case "$out" in *"pkg: present at $rev"*PASS*) ;; *) false ;; esac \
    || { echo "selftest: a package with a credential helper in its configuration did not pass: $out"; bad=1; }
  /bin/rm -rf "$T"
  if [ $bad = 0 ]; then echo "fetch-packages selftest: PASS"; return 0; fi
  echo "fetch-packages selftest: FAIL"; return 1
}

# main ARGS...: see the header; called on the last line together with `exit`.
main() {
  case "${1:-}" in
    "") [ $# = 0 ] || exit 2; prepare_all "$(cd "$here/.." && pwd -P)" ;;
    --selftest) selftest ;;
    -h|--help) /usr/bin/sed -n '4,50p' "$0" ;;
    *) echo "usage: $0 [--selftest]" >&2; return 2 ;;
  esac
}

main "$@"; exit $?  # one line: bash has read the exit before main runs
