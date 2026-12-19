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
#   bash scripts/cad-worktree.sh check ideil|leancad NAME
#   bash scripts/cad-worktree.sh remove ideil|leancad NAME [--force]
#
# add: makes the new branch BRANCH (default wt-NAME) at REV (ideil: default main; leancad: no
#   default, for example the integration branch or the pinned upstream commit) and checks it out in
#   the worktree's folder (git worktree add -b). Then it takes the build tree's build lock
#   (scripts/build-lock.sh take --tree <build tree> --pid <this script>, waiting at most SECS,
#   default 7200) and makes an APFS clone (cp -c -R) of each build folder of the build tree, with
#   the package folders inside them: ideil .lake, manual/.lake, proofs/.lake and generator/.lake;
#   leancad .lake and proofs/.lake. The lock is freed when the clones are made, and on every exit.
#   For ideil, tests/harness/node_modules becomes a symbolic link to the build tree's (never add it
#   to git, never write through it). Last, the check below runs on the new worktree. A build folder
#   that the build tree does not have is not cloned, and the run fails. When the lock is not taken
#   (exit 4: its holder is gone; 75: the wait ran out), the new worktree and its branch are removed
#   again and that status is returned. NAME is lower-case letters, digits and hyphens; the folder
#   and the branch must not exist.
# check: in the worktree, each build folder exists, and each git package of each lake-manifest.json
#   beside a build folder (in its packagesDir, default .lake/packages) is a git checkout of its own
#   whose HEAD is the manifest's rev and whose origin URL is the manifest's url (else Lake fetches it
#   again). Each package is printed ok or MISMATCH; path packages are named and not checked.
# remove: refuses (exit 1, nothing changed) when the worktree has modified, staged or untracked
#   files (ignored files, such as the build folders, do not count) or when its HEAD holds commits
#   that no other branch, local or remote-tracking, holds. Otherwise it removes the worktree (git
#   worktree remove deletes its folder with the cloned build folders) and deletes its branch. With
#   --force the worktree is removed in both cases (its uncommitted changes are listed first and then
#   lost), but a branch with commits that no other branch holds is kept and named.
# The build trees are only read (cloned), never written. Nothing is fetched or pushed.
# Exit status: 0 done; 1 a failed step, a mismatch or a refusal; 2 a usage error; 4 or 75 from the
# build lock, as above.
# Shell, not Lean: it drives git and cp on checkouts before anything in the new worktree is built.
set -u
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
WAIT=7200
TAKEN=0

# die STATUS TEXT: print TEXT on stderr and exit with STATUS.
die() { echo "cad-worktree: $2" >&2; exit "$1"; }
# usage: print the commands of the header and exit 2.
usage() { sed -n '11,14s/^# \{0,1\}//p' "$0" >&2; exit 2; }

# main_checkout: print the main checkout of this repository.
main_checkout() {
  local gd
  gd="$(git -C "$here" rev-parse --path-format=absolute --git-common-dir 2>/dev/null)" \
    || die 2 "no repository holds $here"
  dirname "$gd"
}

# set_repo REPO NAME: set SRC (the build tree), FOLDERS (its build folders) and WT (the worktree).
set_repo() {
  local m top
  m="$(main_checkout)"
  case "$1" in
    ideil) SRC="$m"; FOLDERS=".lake manual/.lake proofs/.lake generator/.lake" ;;
    leancad) SRC="${LEANCAD_DIR:-$(dirname "$m")/leancad}"; FOLDERS=".lake proofs/.lake" ;;
    *) die 2 "the repository is ideil or leancad, not $1" ;;
  esac
  [ -d "$SRC" ] || die 2 "no build tree $SRC"
  SRC="$(cd "$SRC" && pwd -P)"
  top="$(git -C "$SRC" rev-parse --show-toplevel 2>/dev/null)" || die 2 "$SRC is not a git checkout"
  [ "$(cd "$top" && pwd -P)" = "$SRC" ] || die 2 "$SRC is not the top folder of its checkout"
  case "$2" in ''|-*|*[!a-z0-9-]*) die 2 "a NAME is lower-case letters, digits and hyphens: '$2'" ;; esac
  WT="$(dirname "$SRC")/$(basename "$SRC")-wt-$2"
}

# free_lock: give the build lock back when this script holds it (on every exit).
free_lock() {
  [ "$TAKEN" = 1 ] || return 0
  bash "$here/build-lock.sh" free --tree "$SRC" --pid $$ || echo "cad-worktree: could not free the build lock of $SRC" >&2
  TAKEN=0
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

# check_tree DIR: check the build folders and the package folders of the worktree DIR; status 1
# when one is missing or differs from its pin.
check_tree() {
  local dir="$1" bad=0 f d pdir type name rev url head origin top seen="" n=0
  for f in $FOLDERS; do
    [ -d "$dir/$f" ] || { echo "MISMATCH no build folder $f"; bad=1; }
    d="$(dirname "$f")"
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
  echo "cad-worktree: $dir has a missing build folder or a package that is not at its pin" >&2
  return 1
}

# cmd_add NAME: the add command (the options are read by the caller).
cmd_add() {
  local branch="${BRANCH:-wt-$1}" sha rc f bad=0
  [ -n "$BASE" ] || die 2 "leancad needs --base REV (the integration branch or the pinned commit)"
  git check-ref-format --branch "$branch" >/dev/null 2>&1 || die 2 "not a branch name: $branch"
  [ -e "$WT" ] && die 1 "$WT exists"
  git -C "$SRC" show-ref --verify --quiet "refs/heads/$branch" && die 1 "the branch $branch exists in $SRC"
  sha="$(git -C "$SRC" rev-parse --verify --quiet "$BASE^{commit}")" || die 1 "no commit $BASE in $SRC"
  git -C "$SRC" worktree add -q -b "$branch" "$WT" "$sha" || die 1 "git worktree add failed"
  echo "cad-worktree: $WT on the new branch $branch at $BASE ($sha)"
  trap free_lock EXIT
  trap 'exit 130' INT; trap 'exit 143' TERM; trap 'exit 129' HUP
  bash "$here/build-lock.sh" take --tree "$SRC" --pid $$ --wait "$WAIT" --why "clone of the build folders into $WT"
  rc=$?
  if [ "$rc" != 0 ]; then
    git -C "$SRC" worktree remove --force "$WT" && git -C "$SRC" branch -q -D "$branch"
    echo "cad-worktree: the build lock was not taken (status $rc); $WT and $branch were removed again" >&2
    exit "$rc"
  fi
  TAKEN=1
  for f in $FOLDERS; do
    if [ ! -d "$SRC/$f" ]; then echo "cad-worktree: $SRC has no $f (not built); not cloned" >&2; bad=1; continue; fi
    [ -e "$WT/$f" ] && { echo "cad-worktree: $WT/$f exists; not cloned" >&2; bad=1; continue; }
    if ! { mkdir -p "$(dirname "$WT/$f")" && cp -c -R "$SRC/$f" "$WT/$f"; }; then
      echo "cad-worktree: the clone of $f failed" >&2; bad=1
    fi
  done
  free_lock
  echo "cad-worktree: cloned $FOLDERS from $SRC"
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
  if [ "$unique" = 0 ]; then
    git -C "$SRC" branch -q -D "$branch" && echo "cad-worktree: deleted the branch $branch (its commits are on other branches)"
  else
    echo "cad-worktree: kept the branch $branch at $head"
  fi
}

cmd="${1:-}"; REPO="${2:-}"; NAME="${3:-}"
[ "$#" -ge 3 ] || usage
shift 3
BASE=""; BRANCH=""; FORCE=0
while [ "$#" -gt 0 ]; do
  case "$1" in
    --base) BASE="${2:?}"; shift 2 ;;
    --branch) BRANCH="${2:?}"; shift 2 ;;
    --wait) WAIT="${2:?}"; shift 2 ;;
    --force) FORCE=1; shift ;;
    *) die 2 "unknown argument $1" ;;
  esac
done
case "$WAIT" in ''|*[!0-9]*) die 2 "--wait takes a whole number of seconds" ;; esac
set_repo "$REPO" "$NAME"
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
