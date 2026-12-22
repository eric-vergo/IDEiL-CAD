#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# Worktrees of the two repositories this checkout is built with, each made with APFS clones of
# its build tree's build folders, so that nothing is rebuilt in a new worktree. The repositories:
#   ideil    this repository. The build tree is its main checkout (the folder above the git common
#            folder); worktree NAME is the folder <main checkout>-wt-NAME beside it.
#   leancad  the solid-modelling kernel. The build tree is LEANCAD_DIR (default: the folder leancad
#            beside this repository's main checkout); worktree NAME is <LEANCAD_DIR>-wt-NAME.
#
#   bash scripts/cad-worktree.sh add ideil NAME [--base REV] [--branch BRANCH] [--wait SECS]
#   bash scripts/cad-worktree.sh add leancad NAME --base REV [--branch BRANCH] [--wait SECS]
#   bash scripts/cad-worktree.sh check ideil|leancad [NAME]
#   bash scripts/cad-worktree.sh remove ideil NAME [--force] [--keep-branch]
#   bash scripts/cad-worktree.sh remove leancad NAME [--force] [--delete-branch]
#   bash scripts/cad-worktree.sh selftest
#
# What is cloned is given by two lists for each repository, set right below this header, and
# nowhere else: the build folders (IDEIL_BUILD, LEANCAD_BUILD), which the build tree must have, and
# other ignored folders that tests need (IDEIL_EXTRA, LEANCAD_EXTRA), cloned when the build tree has
# them. Each is a list of folders relative to the checkout's top; add and check both read them, so
# a change that brings a new build folder adds one word to a list.
# add: makes the new branch BRANCH (default wt-NAME) at REV (ideil: default main; leancad: no
#   default; a topic branch starts from the head of the branch the build tree has checked out, a
#   review from the head it reviews) and checks it out in the worktree's folder (git worktree add
#   -b). Then it takes the build tree's build lock (scripts/build-lock.sh take --tree <build tree>
#   --pid <this script>, waiting at most SECS, default 7200). With the lock held, when REV is not
#   the commit the build tree is at, it says so: the cloned build folders were built from the build
#   tree's commit, so whatever differs between the two commits is out of date in the new worktree
#   and its first build rebuilds it. Then it makes an APFS clone (cp -c -R) of each folder of both
#   lists, with the package folders inside them. The lock is freed when the clones are made, and on
#   every exit. INT, TERM or HUP while add waits for the lock end the wait within 2 s. For ideil,
#   tests/harness/node_modules becomes a symbolic link to the build tree's (never add it to git,
#   never write through it). Last, the check below runs on the new worktree. A build folder that the
#   build tree does not have is not cloned, and the run fails; an extra folder that it does not have
#   is named and not cloned. When the lock is not taken (exit 4: its holder is gone; 75: the wait ran
#   out; 128+N: the signal N came while add waited), the new worktree and its branch are removed
#   again and that status is returned. NAME is
#   lower-case letters, digits and hyphens; the folder and the branch must not exist.
# check: in the worktree (without NAME: in the build tree itself), each build folder exists, each extra folder exists when the build tree
#   has it, and each git package of each lake-manifest.json that belongs to one of those folders
#   (the manifest beside a folder named .lake, or inside any other folder) is a git checkout of its
#   own, in the manifest's packagesDir (default .lake/packages), whose HEAD is the manifest's rev and
#   whose origin URL is the manifest's url (else Lake fetches it again). Each package is printed ok or
#   MISMATCH, each extra folder present or absent; path packages are named and not checked.
# remove: refuses (exit 1, nothing changed) when the worktree has modified, staged or untracked
#   files (ignored files, such as the build folders, do not count) or when its HEAD holds commits
#   that no other branch, local or remote-tracking, holds. Otherwise it removes the worktree (git
#   worktree remove deletes its folder with the cloned folders). Its branch: for ideil it is deleted
#   (its commits are on other branches), unless --keep-branch is given; for leancad it is kept,
#   because a topic branch of the kernel stays after it has been merged, unless --delete-branch is
#   given (for a scratch branch, such as a review's). With --force the worktree is removed in both
#   cases (its uncommitted changes are listed first and then lost), but a branch with commits that
#   no other branch holds is always kept and named.
# selftest: the cases of add, check and remove on scratch repositories, with copies of this script
#   and of build-lock.sh; then PASS or FAIL.
# The build trees are only read (cloned), never written. Nothing is fetched or pushed. Git's own
# variables that point it at another repository (GIT_DIR and its kin, set inside a git hook) are
# cleared first.
# Exit status: 0 done; 1 a failed step, a mismatch or a refusal; 2 a usage error; 4 or 75 from the
# build lock, as above.
# Shell, not Lean: it drives git and cp on checkouts before anything in the new worktree is built.
set -u
# shellcheck disable=SC2046
unset $(git rev-parse --local-env-vars)

# The folders cloned into a new worktree and checked there (see the header).
IDEIL_BUILD=".lake manual/.lake proofs/.lake generator/.lake"
IDEIL_EXTRA="vendor/lean4lean tests/fixtures/lakeproj/.lake sketch/.lake cadview/.lake sketch-proofs/.lake"
LEANCAD_BUILD=".lake proofs/.lake"
LEANCAD_EXTRA=""

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
WAIT=7200
TAKEN=0
WAITING=0
NEW_BRANCH=""

# die STATUS TEXT: print TEXT on stderr and exit with STATUS.
die() { echo "cad-worktree: $2" >&2; exit "$1"; }
# usage: print the commands of the header and exit 2.
usage() { sed -n '11,16s/^# \{0,1\}//p' "$0" >&2; exit 2; }

# main_checkout: print the main checkout of this repository.
main_checkout() {
  local gd
  gd="$(git -C "$here" rev-parse --path-format=absolute --git-common-dir 2>/dev/null)" \
    || die 2 "no repository holds $here"
  dirname "$gd"
}

# set_repo REPO NAME: set SRC (the build tree), FOLDERS and EXTRA (its lists of build folders and
# extra folders) and WT (the worktree; the build tree itself for an empty NAME).
set_repo() {
  local m top
  m="$(main_checkout)"
  case "$1" in
    ideil) SRC="$m"; FOLDERS="$IDEIL_BUILD"; EXTRA="$IDEIL_EXTRA" ;;
    leancad) SRC="${LEANCAD_DIR:-$(dirname "$m")/leancad}"; FOLDERS="$LEANCAD_BUILD"; EXTRA="$LEANCAD_EXTRA" ;;
    *) die 2 "the repository is ideil or leancad, not $1" ;;
  esac
  [ -d "$SRC" ] || die 2 "no build tree $SRC"
  SRC="$(cd "$SRC" && pwd -P)"
  top="$(git -C "$SRC" rev-parse --show-toplevel 2>/dev/null)" || die 2 "$SRC is not a git checkout"
  [ "$(cd "$top" && pwd -P)" = "$SRC" ] || die 2 "$SRC is not the top folder of its checkout"
  [ -n "$2" ] || { WT="$SRC"; return; }
  case "$2" in -*|*[!a-z0-9-]*) die 2 "a NAME is lower-case letters, digits and hyphens: '$2'" ;; esac
  WT="$(dirname "$SRC")/$(basename "$SRC")-wt-$2"
}

# free_lock: give the build lock back when this script holds it or may hold it (on every exit;
# TAKEN is set before the take, so that a signal during the take cannot leave the lock behind).
# A lock that another holder has is refused by free (status 5) and kept.
free_lock() {
  local rc
  [ "$TAKEN" = 1 ] || return 0
  bash "$here/build-lock.sh" free --tree "$SRC" --pid $$ 2>/dev/null; rc=$?
  case "$rc" in 0|5) ;; *) echo "cad-worktree: could not free the build lock of $SRC (status $rc)" >&2 ;; esac
  TAKEN=0
}

# drop_new: remove the new worktree WT and its branch NEW_BRANCH again (add did not get the lock).
drop_new() { git -C "$SRC" worktree remove --force "$WT" && git -C "$SRC" branch -q -D "$NEW_BRANCH"; }

# stop_add STATUS: on INT, TERM or HUP. While add waits for the lock (WAITING), end the take (the
# one background job, also when the signal came before its pid was read), free the lock if the
# take got it all the same, and remove the new worktree and its branch; then exit with STATUS (the
# exit trap frees the lock when the clones had begun).
stop_add() {
  local t
  trap '' INT TERM HUP
  if [ "$WAITING" = 1 ]; then
    for t in $(jobs -p); do kill -TERM "$t" 2>/dev/null; wait "$t"; done
    WAITING=0
    free_lock
    drop_new
    echo "cad-worktree: stopped while waiting for the build lock; $WT and $NEW_BRANCH were removed again" >&2
  fi
  exit "$1"
}

# warn_base SHA: say so when SHA is not the commit that the build tree is at (read while the lock
# is held, so that it is the commit the clones come from).
warn_base() {
  local at on n
  at="$(git -C "$SRC" rev-parse --verify --quiet HEAD)" || return 0
  [ "$1" = "$at" ] && return 0
  on="$(git -C "$SRC" symbolic-ref -q --short HEAD || true)"
  n="$(git -C "$SRC" diff --name-only "$at" "$1" | wc -l | tr -d ' ')"
  echo "cad-worktree: warning: $BASE ($(printf '%.12s' "$1")) is not the commit that the build tree $SRC is at ($(printf '%.12s' "$at")${on:+, $on})." >&2
  echo "cad-worktree: the build folders cloned into the worktree were built from that commit, so whatever depends on a file that differs between the two commits (files that differ: $n) is out of date there, and the worktree's first build rebuilds it." >&2
  [ "$on" != "$BASE" ] || echo "cad-worktree: $BASE moved while add waited for the build lock; a worktree made now starts from its new head." >&2
  [ -z "$on" ] || echo "cad-worktree: a topic branch starts from the head of $on; a review starts from the head it reviews and builds only what that head changes." >&2
}

# packages DIR: print each package of DIR/lake-manifest.json as type, name (without the French
# quotes of an escaped name, as its folder is named), rev, url and dir, separated by the unit
# separator, after a first line with the packages folder.
packages() {
  python3 -I -c 'import json, sys
m = json.load(open(sys.argv[1]))
print(m.get("packagesDir", ".lake/packages"))
for p in m.get("packages", []):
    n = str(p.get("name", ""))
    p["name"] = n[1:-1] if n[:1] == chr(171) and n[-1:] == chr(187) else n
    print("\x1f".join(str(p.get(k, "")) for k in ("type", "name", "rev", "url", "dir")))' "$1/lake-manifest.json"
}

# manifest_dir F: print the folder whose lake-manifest.json belongs to the cloned folder F: the
# folder above F when F is a folder named .lake, else F itself.
manifest_dir() { case "$1" in .lake) echo . ;; */.lake) dirname "$1" ;; *) echo "$1" ;; esac; }

# is_extra F: succeed when F is on the list of extra folders of the repository.
is_extra() { case " $EXTRA " in *" $1 "*) return 0 ;; esac; return 1; }

# check_tree DIR: check the build folders, the extra folders and the package folders of the
# worktree DIR; status 1 when one is missing or differs from its pin.
check_tree() {
  local dir="$1" bad=0 f d pdir type name rev url head origin top seen="" n=0 folders="$FOLDERS"
  for f in $FOLDERS; do
    [ -d "$dir/$f" ] || { echo "MISMATCH no build folder $f"; bad=1; }
  done
  for f in $EXTRA; do
    if [ ! -d "$SRC/$f" ]; then
      echo "absent $f (the build tree has none)"
    elif [ -d "$dir/$f" ]; then
      echo "ok   extra folder $f"; folders="$folders $f"
    else
      echo "MISMATCH no $f, which the build tree has"; bad=1
    fi
  done
  for f in $folders; do
    d="$(manifest_dir "$f")"
    case " $seen " in *" $d "*) continue ;; esac
    seen="$seen $d"
    [ -f "$dir/$d/lake-manifest.json" ] || continue
    { read -r pdir || pdir=.lake/packages
      while IFS=$'\x1f' read -r type name rev url _; do
        case "$type" in
          path) echo "path $d: $name (not checked)"; continue ;;
          git) ;;
          *) echo "MISMATCH $d: $name has the type '$type'"; bad=1; continue ;;
        esac
        n=$((n + 1))
        f="$dir/$d/$pdir/$name"
        top="$(git -C "$f" rev-parse --show-toplevel 2>/dev/null || true)"
        if [ ! -d "$f" ] || [ -z "$top" ] || [ "$(cd "$top" && pwd -P)" != "$(cd "$f" && pwd -P)" ]; then
          echo "MISMATCH $d: $name has no git checkout at $d/$pdir/$name"; bad=1; continue
        fi
        head="$(git -C "$f" rev-parse HEAD 2>/dev/null)"
        origin="$(git -C "$f" config --get remote.origin.url 2>/dev/null || true)"
        if [ "$head" != "$rev" ]; then
          echo "MISMATCH $d: $name is at $head, the manifest pins $rev"; bad=1
        elif [ "$origin" != "$url" ]; then
          echo "MISMATCH $d: $name has the origin '$origin', the manifest names $url"; bad=1
        else
          echo "ok   $d: $name $(printf '%.12s' "$rev")"
        fi
      done
    } < <(packages "$dir/$d")
  done
  if [ "$bad" = 0 ]; then echo "cad-worktree: $n git packages at their pins in $dir"; return 0; fi
  echo "cad-worktree: $dir lacks a folder of its lists or has a package that is not at its pin" >&2
  return 1
}

# cmd_add NAME: the add command (the options are read by the caller).
cmd_add() {
  local branch="${BRANCH:-wt-$1}" sha rc f bad=0 cloned=""
  [ -n "$BASE" ] || die 2 "leancad needs --base REV (for a topic branch the head of the branch that $SRC has checked out; for a review the head it reviews)"
  git check-ref-format --branch "$branch" >/dev/null 2>&1 || die 2 "not a branch name: $branch"
  [ -e "$WT" ] && die 1 "$WT exists"
  git -C "$SRC" show-ref --verify --quiet "refs/heads/$branch" && die 1 "the branch $branch exists in $SRC"
  sha="$(git -C "$SRC" rev-parse --verify --quiet "$BASE^{commit}")" || die 1 "no commit $BASE in $SRC"
  git -C "$SRC" worktree add -q -b "$branch" "$WT" "$sha" || die 1 "git worktree add failed"
  echo "cad-worktree: $WT on the new branch $branch at $BASE ($sha)"
  NEW_BRANCH="$branch"
  trap free_lock EXIT
  trap 'stop_add 130' INT; trap 'stop_add 143' TERM; trap 'stop_add 129' HUP
  TAKEN=1
  # The take runs in the background so that a signal ends the wait at once (a trap runs only
  # when the command in the foreground has ended).
  WAITING=1
  bash "$here/build-lock.sh" take --tree "$SRC" --pid $$ --wait "$WAIT" --why "clone of the build folders into $WT" >/dev/null &
  wait "$!"
  rc=$?
  WAITING=0
  if [ "$rc" != 0 ]; then
    TAKEN=0
    drop_new
    echo "cad-worktree: the build lock was not taken (status $rc); $WT and $branch were removed again" >&2
    exit "$rc"
  fi
  warn_base "$sha"
  for f in $FOLDERS $EXTRA; do
    if [ ! -d "$SRC/$f" ]; then
      if is_extra "$f"; then echo "cad-worktree: $SRC has no $f; not cloned"; continue; fi
      echo "cad-worktree: $SRC has no $f (not built); not cloned" >&2; bad=1; continue
    fi
    [ -e "$WT/$f" ] && { echo "cad-worktree: $WT/$f exists; not cloned" >&2; bad=1; continue; }
    if mkdir -p "$(dirname "$WT/$f")" && cp -c -R "$SRC/$f" "$WT/$f"; then
      cloned="$cloned $f"
    else
      echo "cad-worktree: the clone of $f failed" >&2; bad=1
    fi
  done
  free_lock
  echo "cad-worktree: cloned$cloned from $SRC"
  if [ "$REPO" = ideil ] && [ -d "$SRC/tests/harness/node_modules" ] && [ ! -e "$WT/tests/harness/node_modules" ]; then
    ln -s "$SRC/tests/harness/node_modules" "$WT/tests/harness/node_modules" && echo "cad-worktree: linked tests/harness/node_modules"
  fi
  check_tree "$WT" || bad=1
  [ "$bad" = 0 ] || { echo "cad-worktree: $WT was made, with the problems above" >&2; exit 1; }
}

# cmd_remove: the remove command.
cmd_remove() {
  local branch head dirty others unique
  git -C "$SRC" worktree list --porcelain | grep -qxF "worktree $WT" || die 1 "$WT is not a worktree of $SRC"
  branch="$(git -C "$WT" symbolic-ref -q --short HEAD || true)"
  head="$(git -C "$WT" rev-parse HEAD)" || die 1 "no HEAD in $WT"
  dirty="$(git -C "$WT" status --porcelain --untracked-files=normal)"
  others="$(git -C "$SRC" for-each-ref --format='%(refname)' refs/heads refs/remotes | grep -vxF "refs/heads/$branch" || true)"
  # shellcheck disable=SC2086
  unique="$(git -C "$SRC" rev-list --count "$head" --not $others)"
  if [ -n "$dirty" ]; then
    echo "cad-worktree: $WT has uncommitted changes:" >&2
    printf '%s\n' "$dirty" | sed 's/^/  /' >&2
    [ "$FORCE" = 1 ] || die 1 "refused (commit them, or --force to lose them)"
  fi
  if [ "$unique" != 0 ]; then
    echo "cad-worktree: $WT holds $unique commits that no other branch holds:" >&2
    # shellcheck disable=SC2086
    git -C "$SRC" log --oneline "$head" --not $others | head -20 | sed 's/^/  /' >&2
    [ "$FORCE" = 1 ] || die 1 "refused (merge them, or --force to remove the worktree and keep the branch)"
  fi
  if [ "$FORCE" = 1 ]; then git -C "$SRC" worktree remove --force "$WT"; else git -C "$SRC" worktree remove "$WT"; fi \
    || die 1 "git worktree remove failed"
  echo "cad-worktree: removed $WT"
  [ -n "$branch" ] || return 0
  if [ "$unique" != 0 ]; then
    echo "cad-worktree: kept the branch $branch at $head (it holds commits that no other branch holds)"
  elif [ "$DROP" = 1 ]; then
    git -C "$SRC" branch -q -D "$branch" && echo "cad-worktree: deleted the branch $branch (its commits are on other branches)"
  elif [ "$REPO" = leancad ]; then
    echo "cad-worktree: kept the branch $branch at $head (a branch of the kernel is kept; --delete-branch deletes a scratch branch)"
  else
    echo "cad-worktree: kept the branch $branch at $head (--keep-branch)"
  fi
}

# selftest: the cases of add, check and remove on scratch repositories (a build tree of each kind,
# with copies of this script and of build-lock.sh); print PASS or FAIL.
selftest() {
  local T bad=0 rc out rev f b tok bg t0 x=""
  local -a me lk
  T="$(mktemp -d "${TMPDIR:-/tmp}/cad-worktree-selftest.XXXXXX")" || return 1
  T="$(cd "$T" && pwd -P)"
  # g ARG...: git with a fixed identity and no signing, for the scratch commits.
  g() { git -c user.name=selftest -c user.email=selftest@example.com -c commit.gpgsign=false "$@"; }
  # check WHAT EXPECTED GOT: record a failed case.
  check() { if [ "$2" != "$3" ]; then echo "selftest: $1: expected $2, got $3"; bad=1; fi; }
  # has WHAT TEXT PATTERN: record a failed case when TEXT does not match the shell pattern.
  # shellcheck disable=SC2254 # PATTERN is a glob on purpose
  has() { case "$2" in $3) ;; *) echo "selftest: $1: no match for '$3' in: $2"; bad=1 ;; esac; }
  # gone WHAT PATH BRANCH: record a failed case when the folder PATH or the branch BRANCH exists.
  gone() {
    [ ! -e "$2" ] || { echo "selftest: $1: $2 exists"; bad=1; }
    ! git -C "$T/ideil" show-ref --verify --quiet "refs/heads/$3" || { echo "selftest: $1: the branch $3 exists"; bad=1; }
  }
  # The dependency that the scratch manifest pins, and the scratch build tree of this repository:
  # its tracked files, every folder of its lists with a file in it, the dependency's checkout.
  { g init -q -b main "$T/dep" && echo dep >"$T/dep/README" && g -C "$T/dep" add README \
      && g -C "$T/dep" commit -qm dep; } || return 1
  rev="$(git -C "$T/dep" rev-parse HEAD)"
  g init -q -b main "$T/ideil" || return 1
  mkdir -p "$T/ideil/scripts" "$T/ideil/tests/harness/node_modules" "$T/ideil/vendor"
  cp "$here/cad-worktree.sh" "$here/build-lock.sh" "$T/ideil/scripts/" || return 1
  printf '.lake/\nvendor/*/\ntests/harness/node_modules\n' >"$T/ideil/.gitignore"
  printf '{"packagesDir": ".lake/packages", "packages": [{"type": "git", "name": "dep", "rev": "%s", "url": "%s"}]}\n' \
    "$rev" https://example.com/dep.git >"$T/ideil/lake-manifest.json"
  echo harness >"$T/ideil/tests/harness/package.json"
  { g -C "$T/ideil" add -A && g -C "$T/ideil" commit -qm tree; } || return 1
  echo later >"$T/ideil/later.txt"
  { g -C "$T/ideil" add later.txt && g -C "$T/ideil" commit -qm later; } || return 1
  for f in $IDEIL_BUILD $IDEIL_EXTRA; do mkdir -p "$T/ideil/$f" && echo built >"$T/ideil/$f/out"; done
  { git clone -q "$T/dep" "$T/ideil/.lake/packages/dep" \
      && git -C "$T/ideil/.lake/packages/dep" remote set-url origin https://example.com/dep.git; } || return 1
  # An extra folder that is a Lake package of its own (as vendor/lean4lean is) gets the same manifest
  # and dependency inside it.
  for f in $IDEIL_EXTRA; do case "$f" in .lake|*/.lake) ;; *) x="$f"; break ;; esac; done
  if [ -n "$x" ]; then
    cp "$T/ideil/lake-manifest.json" "$T/ideil/$x/" && cp -R "$T/ideil/.lake" "$T/ideil/$x/" || return 1
  fi
  # The scratch build tree of the kernel, beside it, where set_repo looks without LEANCAD_DIR.
  { g init -q -b main "$T/leancad" && printf '.lake/\n' >"$T/leancad/.gitignore" && g -C "$T/leancad" add -A \
      && g -C "$T/leancad" commit -qm kernel; } || return 1
  for f in $LEANCAD_BUILD $LEANCAD_EXTRA; do mkdir -p "$T/leancad/$f" && echo built >"$T/leancad/$f/out"; done
  me=(env -u LEANCAD_DIR -u BUILD_LOCK_PATH bash "$T/ideil/scripts/cad-worktree.sh")
  lk=(env -u BUILD_LOCK_PATH bash "$T/ideil/scripts/build-lock.sh")
  # add clones every folder of both lists, links node_modules, and its check passes.
  out="$("${me[@]}" add ideil one 2>&1)"; check "add ideil" 0 $?
  case "$out" in *warning*) echo "selftest: add at the build tree's commit warned: $out"; bad=1 ;; esac
  for f in $IDEIL_BUILD $IDEIL_EXTRA; do
    [ "$(cat "$T/ideil-wt-one/$f/out" 2>/dev/null)" = built ] || { echo "selftest: add did not clone $f"; bad=1; }
  done
  [ -L "$T/ideil-wt-one/tests/harness/node_modules" ] || { echo "selftest: add did not link node_modules"; bad=1; }
  has "the check of add" "$out" "*ok   .: dep *"
  [ -z "$x" ] || has "the check of add, in $x" "$out" "*ok   $x: dep *"
  "${me[@]}" check ideil one >/dev/null 2>&1; check "check of a new worktree" 0 $?
  # check finds an extra folder that the build tree has and the worktree lacks.
  f="${IDEIL_EXTRA%% *}"
  mv "$T/ideil-wt-one/$f" "$T/aside"
  out="$("${me[@]}" check ideil one 2>&1)"; check "check without an extra folder" 1 $?
  has "check without an extra folder" "$out" "*MISMATCH no $f,*"
  mv "$T/aside" "$T/ideil-wt-one/$f"
  # check without a NAME reads the build tree itself: its own package folders, at their pins or not.
  out="$("${me[@]}" check ideil 2>&1)"; check "check of the build tree" 0 $?
  has "check of the build tree" "$out" "*packages at their pins in $T/ideil"
  g -C "$T/ideil/.lake/packages/dep" commit -q --allow-empty -m moved
  out="$("${me[@]}" check ideil 2>&1)"; check "check of a moved package in the build tree" 1 $?
  has "check of a moved package in the build tree" "$out" "*MISMATCH .: dep is at*"
  git -C "$T/ideil/.lake/packages/dep" reset -q --hard "$rev"
  "${me[@]}" remove ideil "" >/dev/null 2>&1; check "remove with an empty name" 2 $?
  # variables that point git at another repository, as a git hook has them, change nothing.
  out="$(GIT_DIR="$T/leancad/.git" GIT_WORK_TREE="$T/leancad" GIT_INDEX_FILE="$T/leancad/.git/index" \
    GIT_COMMON_DIR="$T/leancad/.git" GIT_OBJECT_DIRECTORY="$T/leancad/.git/objects" "${me[@]}" check ideil one 2>&1)"
  check "check inside a git hook of another repository" 0 $?
  has "check inside a git hook of another repository" "$out" "*packages at their pins in $T/ideil-wt-one"
  # check finds a package away from its pin, and one with another origin.
  g -C "$T/ideil-wt-one/.lake/packages/dep" commit -q --allow-empty -m moved
  out="$("${me[@]}" check ideil one 2>&1)"; check "check of a moved package" 1 $?
  has "check of a moved package" "$out" "*MISMATCH .: dep is at*"
  git -C "$T/ideil-wt-one/.lake/packages/dep" reset -q --hard "$rev"
  git -C "$T/ideil-wt-one/.lake/packages/dep" remote set-url origin https://example.com/other.git
  out="$("${me[@]}" check ideil one 2>&1)"; check "check of a package with another origin" 1 $?
  has "check of a package with another origin" "$out" "*MISMATCH .: dep has the origin*"
  git -C "$T/ideil-wt-one/.lake/packages/dep" remote set-url origin https://example.com/dep.git
  if [ -n "$x" ]; then
    g -C "$T/ideil-wt-one/$x/.lake/packages/dep" commit -q --allow-empty -m moved
    out="$("${me[@]}" check ideil one 2>&1)"; check "check of a moved package in $x" 1 $?
    has "check of a moved package in $x" "$out" "*MISMATCH $x: dep is at*"
    git -C "$T/ideil-wt-one/$x/.lake/packages/dep" reset -q --hard "$rev"
  fi
  # An extra folder that the build tree lacks is named and skipped; check then finds it missing
  # once the build tree has it.
  mv "$T/ideil/$f" "$T/aside"
  out="$("${me[@]}" add ideil two 2>&1)"; check "add without an extra folder in the build tree" 0 $?
  has "add without an extra folder in the build tree" "$out" "*has no $f; not cloned*absent $f*"
  [ ! -e "$T/ideil-wt-two/$f" ] || { echo "selftest: add made $f, which the build tree lacks"; bad=1; }
  mv "$T/aside" "$T/ideil/$f"
  "${me[@]}" check ideil two >/dev/null 2>&1; check "check after the build tree gained an extra folder" 1 $?
  # A build folder that the build tree lacks fails add.
  b="${IDEIL_BUILD##* }"
  mv "$T/ideil/$b" "$T/aside"
  "${me[@]}" add ideil three >/dev/null 2>&1; check "add without a build folder in the build tree" 1 $?
  mv "$T/aside" "$T/ideil/$b"
  "${me[@]}" remove ideil three >/dev/null 2>&1; check "remove of a clean worktree" 0 $?
  gone "remove of a clean worktree" "$T/ideil-wt-three" wt-three
  # While the build lock is held, add waits, gives up with 75 and removes what it made.
  tok="$("${lk[@]}" take --tree "$T/ideil" --hold 60 --why selftest 2>/dev/null)"; check "take of the lock" 0 $?
  "${me[@]}" add ideil four --wait 3 >/dev/null 2>&1; check "add while the lock is held" 75 $?
  gone "add while the lock is held" "$T/ideil-wt-four" wt-four
  "${lk[@]}" free --tree "$T/ideil" --token "$tok" >/dev/null 2>&1; check "free of the lock" 0 $?
  # add from another commit than the build tree's says that the cloned folders are out of date there.
  out="$("${me[@]}" add ideil five --base HEAD~1 2>&1)"; check "add from an older commit" 0 $?
  has "add from an older commit" "$out" "*warning: HEAD~1 *is not the commit that the build tree*(files that differ: 1)*"
  # remove of a merged branch of ideil deletes it, unless --keep-branch; both options are refused.
  "${me[@]}" remove ideil five --keep-branch --delete-branch >/dev/null 2>&1; check "remove with both branch options" 2 $?
  "${me[@]}" remove ideil five --keep-branch >/dev/null 2>&1; check "remove --keep-branch" 0 $?
  [ ! -e "$T/ideil-wt-five" ] || { echo "selftest: remove --keep-branch left the worktree"; bad=1; }
  git -C "$T/ideil" show-ref --verify --quiet refs/heads/wt-five || { echo "selftest: remove --keep-branch deleted the branch"; bad=1; }
  # The base warning compares with the commit the build tree is at once add holds the lock: a
  # commit that lands on main while add waits is warned about.
  tok="$("${lk[@]}" take --tree "$T/ideil" --hold 60 --why selftest 2>/dev/null)"
  "${me[@]}" add ideil six --wait 30 >"$T/six.out" 2>&1 &
  bg=$!
  for _ in $(seq 1 50); do [ -d "$T/ideil-wt-six" ] && break; sleep 0.1; done
  sleep 0.5
  g -C "$T/ideil" commit -q --allow-empty -m landed
  "${lk[@]}" free --tree "$T/ideil" --token "$tok" >/dev/null 2>&1
  wait "$bg"; check "add while a commit lands" 0 $?
  has "add while a commit lands" "$(cat "$T/six.out")" "*warning: main *is not the commit that the build tree*main moved while add waited*"
  "${me[@]}" remove ideil six >/dev/null 2>&1; check "remove after the landing" 0 $?
  # TERM to add while it waits for the lock ends the wait at once, removes what add made, leaves
  # the holder's lock alone and leaves no take behind that could take the lock later.
  tok="$("${lk[@]}" take --tree "$T/ideil" --hold 60 --why selftest 2>/dev/null)"
  "${me[@]}" add ideil seven --wait 8 >/dev/null 2>&1 &
  bg=$!
  for _ in $(seq 1 50); do [ -d "$T/ideil-wt-seven" ] && break; sleep 0.1; done
  sleep 0.5
  t0=$SECONDS
  kill -TERM "$bg"; wait "$bg"; check "add ended by TERM while it waits" 143 $?
  [ $((SECONDS - t0)) -le 4 ] || { echo "selftest: TERM to a waiting add acted only after $((SECONDS - t0)) s"; bad=1; }
  gone "add ended by TERM while it waits" "$T/ideil-wt-seven" wt-seven
  "${lk[@]}" status --tree "$T/ideil" >/dev/null 2>&1; check "the holder's lock after TERM to a waiting add" 1 $?
  "${lk[@]}" free --tree "$T/ideil" --token "$tok" >/dev/null 2>&1; check "free of the lock" 0 $?
  sleep 2.5
  "${lk[@]}" status --tree "$T/ideil" >/dev/null 2>&1; check "the lock after TERM to a waiting add" 0 $?
  # remove refuses untracked files and commits that no other branch holds; --force keeps the branch.
  echo x >"$T/ideil-wt-one/untracked"
  "${me[@]}" remove ideil one >/dev/null 2>&1; check "remove with an untracked file" 1 $?
  rm -f "$T/ideil-wt-one/untracked"
  g -C "$T/ideil-wt-one" commit -q --allow-empty -m work
  "${me[@]}" remove ideil one >/dev/null 2>&1; check "remove with a commit of its own" 1 $?
  [ -d "$T/ideil-wt-one" ] || { echo "selftest: a refused remove removed the worktree"; bad=1; }
  "${me[@]}" remove ideil one --force >/dev/null 2>&1; check "remove --force" 0 $?
  [ ! -e "$T/ideil-wt-one" ] || { echo "selftest: remove --force left the worktree"; bad=1; }
  git -C "$T/ideil" show-ref --verify --quiet refs/heads/wt-one || { echo "selftest: remove --force lost a branch"; bad=1; }
  "${me[@]}" remove ideil two >/dev/null 2>&1; check "remove of a worktree without changes" 0 $?
  gone "remove of a worktree without changes" "$T/ideil-wt-two" wt-two
  # The kernel: --base is required; every folder of its lists is cloned.
  "${me[@]}" add leancad one >/dev/null 2>&1; check "add leancad without --base" 2 $?
  "${me[@]}" add leancad one --base main >/dev/null 2>&1; check "add leancad" 0 $?
  for f in $LEANCAD_BUILD $LEANCAD_EXTRA; do
    [ "$(cat "$T/leancad-wt-one/$f/out" 2>/dev/null)" = built ] || { echo "selftest: add leancad did not clone $f"; bad=1; }
  done
  "${me[@]}" remove leancad one >/dev/null 2>&1; check "remove of a kernel worktree" 0 $?
  [ ! -e "$T/leancad-wt-one" ] || { echo "selftest: remove left the kernel worktree"; bad=1; }
  git -C "$T/leancad" show-ref --verify --quiet refs/heads/wt-one \
    || { echo "selftest: remove deleted a merged branch of the kernel without --delete-branch"; bad=1; }
  # A kernel worktree from another commit than the build tree's is warned about; --delete-branch
  # removes a scratch branch of the kernel with its worktree.
  g -C "$T/leancad" branch -q older main && g -C "$T/leancad" commit -q --allow-empty -m newer
  out="$("${me[@]}" add leancad two --base older 2>&1)"; check "add leancad from an older commit" 0 $?
  has "add leancad from an older commit" "$out" "*warning: older *is not the commit that the build tree*"
  "${me[@]}" remove leancad two --delete-branch >/dev/null 2>&1; check "remove --delete-branch" 0 $?
  [ ! -e "$T/leancad-wt-two" ] || { echo "selftest: remove --delete-branch left the kernel worktree"; bad=1; }
  ! git -C "$T/leancad" show-ref --verify --quiet refs/heads/wt-two \
    || { echo "selftest: remove --delete-branch kept the branch"; bad=1; }
  # Usage errors.
  "${me[@]}" add ideil Bad >/dev/null 2>&1; check "a NAME with a capital letter" 2 $?
  "${me[@]}" add other one >/dev/null 2>&1; check "an unknown repository" 2 $?
  rm -rf "$T"
  if [ "$bad" = 0 ]; then echo "cad-worktree: selftest PASS"; return 0; fi
  echo "cad-worktree: selftest FAIL"; return 1
}

[ "${1:-}" = selftest ] && [ "$#" = 1 ] && { selftest; exit $?; }
cmd="${1:-}"; REPO="${2:-}"; NAME="${3:-}"
if [ "$cmd" = check ] && [ "$#" = 2 ]; then shift 2
else [ "$#" -ge 3 ] && [ -n "$NAME" ] || usage; shift 3; fi
BASE=""; BRANCH=""; FORCE=0; KEEP=""; DELETE=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --base) BASE="${2:?}"; shift 2 ;;
    --branch) BRANCH="${2:?}"; shift 2 ;;
    --wait) WAIT="${2:?}"; shift 2 ;;
    --force) FORCE=1; shift ;;
    --keep-branch) KEEP=1; shift ;;
    --delete-branch) DELETE=1; shift ;;
    *) die 2 "unknown argument $1" ;;
  esac
done
case "$WAIT" in ''|*[!0-9]*) die 2 "--wait takes a whole number of seconds" ;; esac
set_repo "$REPO" "$NAME"
[ -z "$KEEP$DELETE" ] || { [ "$cmd" = remove ] && [ "$KEEP$DELETE" = 1 ]; } || usage
# DROP: whether remove deletes a branch whose commits are on other branches.
if [ "$REPO" = leancad ]; then DROP="${DELETE:-0}"; else DROP=1; [ -z "$KEEP" ] || DROP=0; fi
case "$cmd" in
  add) [ "$FORCE" = 0 ] || usage
       [ "$REPO" = ideil ] && BASE="${BASE:-main}"
       cmd_add "$NAME" ;;
  check) [ -z "$BASE$BRANCH" ] && [ "$FORCE" = 0 ] || usage
         [ -d "$WT" ] || die 1 "no worktree $WT"
         check_tree "$WT" ;;
  remove) [ -z "$BASE$BRANCH" ] || usage
          cmd_remove ;;
  *) usage ;;
esac
