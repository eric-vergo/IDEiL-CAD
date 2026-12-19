#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# Build the IDEiL manual on this machine and publish it to the `gh-pages` branch, which GitHub Pages
# serves at https://eric-vergo.github.io/IDEIL/. There is no CI: this script is the only way the site
# is updated.
#
#   bash scripts/docs-publish.sh            refused in this checkout (exit 2): it publishes nothing
#   bash scripts/docs-publish.sh --no-push  build, check and commit in a temporary worktree, then stop
#                                           (the worktree and its branch are kept, the path printed)
#
# 1. Refuses to run when the working tree has a modified, staged or untracked file (ignored files do
#    not count), and when HEAD is not origin's main (after `git fetch origin main`). Thus the site
#    is built from a commit that anyone can check out, and the commit on gh-pages names it.
# 2. Takes a gate place (scripts/gate-slot.py, at most 40 tries) and runs scripts/docs-build.sh, which
#    builds the manual into manual/_out/html-multi (or finds it fresh by its fingerprint, which
#    covers every input and the list of tracked paths) and always runs its site checks and
#    scripts/docs-coverage.sh. The place is given back on every exit.
# 3. Checks the site for what does not work under the /IDEIL/ subpath or leaks this machine:
#    - an address from the server's root: an attribute (`href`, `src`, `srcset`, `poster`,
#      `data`, `action`) or a CSS `url(…)` whose value starts with `/`. This covers `/…` and
#      `//host/…`, in double quotes, in single quotes or in none;
#    - an address that leaves the site (`href="../…"`: every page's `<base>` is the site's root);
#    - a `file:` address;
#    - this machine's home folder or repository path in any file.
# 4. Adds a temporary worktree of origin's gh-pages branch (or a new orphan branch when there is
#    none), replaces its files with the site, adds `.nojekyll` (GitHub Pages then serves the
#    folders whose names start with `-` or `_`, such as `-verso-search/`), replaces the Proved
#    Properties chapter by the pages written from the verdict of a sealed proofs run of the commit
#    (scripts/proofs-check.sh --render; the published site carries no claim of a release), and stamps the copy with
#    the build identity (scripts/identity.sh: `source` computes it, with the commit's date as
#    SOURCE_DATE_EPOCH, so the same commit gives the same pages. The proof renderer writes its
#    own footer. `html` stamps the other footers and the "This Build" page; `srclinks` points the Source links at the commit).
#    It refuses a page that is still unstamped, then commits "Manual built from <short sha>".
#    manual/_out stays unstamped, so the build's fingerprint check is not changed. An unchanged
#    site commits nothing and removes the worktree.
# 5. Pushes that commit to origin's gh-pages as a fast-forward (never a force-push), then removes
#    the worktree and its temporary branch.
# Exit status: 0 when published (or unchanged, or committed with --no-push), 1 on a refusal or a
# failed build or check, 2 on a bad option.
# Shell, not Lean: it drives git, scripts/docs-build.sh and grep over the generated site, and must
# run without a built IDEiL.
set -euo pipefail

push=1
case "${1:-}" in
  "") echo "docs-publish: this checkout publishes nothing; --no-push builds and checks the site" >&2; exit 2 ;;
  --no-push) push=0 ;;
  *) echo "usage: bash scripts/docs-publish.sh [--no-push]" >&2; exit 2 ;;
esac

root="$(git rev-parse --show-toplevel)"
cd "$root"

# 1. A clean tree at origin's main.
if [ -n "$(git status --porcelain --untracked-files=normal)" ]; then
  echo "docs-publish: the working tree has modified or untracked files; commit or remove them first" >&2
  git status --short | head -20 >&2
  exit 1
fi
git fetch --quiet origin main
if [ "$(git rev-parse HEAD)" != "$(git rev-parse refs/remotes/origin/main)" ]; then
  echo "docs-publish: HEAD is not origin/main; push it (or check out origin/main) first" >&2
  exit 1
fi
rev="$(git rev-parse --short HEAD)"

# 2. Build and check the site, holding a gate place.
id="docs-publish-$$"
slot=0
for _ in $(seq 1 40); do
  if python3 -I scripts/gate-slot.py take "$id"; then slot=1; break; fi
done
if [ "$slot" != 1 ]; then
  echo "docs-publish: no gate place after 40 waits (scripts/gate-slot.py status)" >&2
  exit 1
fi
# free_slot: gives the gate place back (also on failure).
free_slot() { python3 -I scripts/gate-slot.py free "$id" >/dev/null 2>&1 || true; }
trap free_slot EXIT
bash scripts/docs-build.sh
free_slot
trap - EXIT
site="$root/manual/_out/html-multi"
test -f "$site/index.html"

# 3. Nothing from the server's root, no file: address, no path of this machine.
q="[\"']?"
attr="(^|[[:space:]])(href|src|srcset|poster|data|action)=$q"
css="url\\([[:space:]]*$q"
home="$(cd ~ && pwd -P)"
bad="$( { grep -rIlE "${attr}(/|\\.\\./|file:)" --include='*.html' "$site"
  grep -rIlE "${css}(/|file:)" --include='*.css' --include='*.html' "$site"
  grep -rIlF -e "$home/" -e "$root" "$site"; } | sort -u || true)"
if [ -n "$bad" ]; then
  echo "docs-publish: these files use an address from the server's root or out of the site," \
    "a file: address or a path of this machine:" >&2
  echo "$bad" | head -20 >&2
  exit 1
fi

# 4. A temporary worktree of gh-pages.
branch="docs-publish-$$"
wt="$(mktemp -d "${TMPDIR:-/tmp}/ideil-gh-pages.XXXXXX")"
# cleanup: removes the temporary worktree and its branch.
cleanup() {
  git -C "$root" worktree remove --force "$wt" 2>/dev/null || rm -rf "$wt"
  git -C "$root" worktree prune
  git -C "$root" branch -D "$branch" >/dev/null 2>&1 || true
}
if [ "$push" = 1 ]; then trap cleanup EXIT; fi

git fetch --quiet origin
if git rev-parse --verify --quiet refs/remotes/origin/gh-pages >/dev/null; then
  git worktree add --quiet -b "$branch" "$wt" refs/remotes/origin/gh-pages
else
  git worktree add --quiet --orphan -b "$branch" "$wt"
fi

# Replace the worktree's files with the site (everything but .git).
find "$wt" -mindepth 1 -maxdepth 1 ! -name .git -exec rm -rf {} +
cp -R "$site"/. "$wt"/
touch "$wt/.nojekyll"

# Stamp the copy: the footer of every page names the commit that the site was built from.
srcdir="$(mktemp -d "${TMPDIR:-/tmp}/ideil-publish-src.XXXXXX")"
ident="$(SOURCE_DATE_EPOCH="$(git log -1 --format=%ct HEAD)" bash scripts/identity.sh source "$srcdir/src")"
chmod -R u+w "$srcdir"; rm -rf "$srcdir"

# The Proved Properties chapter, written from the verdict of a sealed proofs run of this commit
# (scripts/proofs-check.sh --render: the proofs gate, then scripts/proved-pages.py, which removes the
# chapter the manual's build made and writes every page from the verdict). The published chapter
# holds nothing of the manual's build; the published site carries no claim of a release.
bash scripts/proofs-check.sh --render "$wt" --identity "$ident" --tree "$(git rev-parse 'HEAD^{tree}')"

bash scripts/identity.sh html "$wt" "$ident"
links="$(bash scripts/identity.sh srclinks "$wt")"
left="$( { grep -rlF --include='*.html' -- '<!--ideil-identity-->development build, not stamped' "$wt" \
  || true; } | wc -l | tr -d ' ')"
if [ "$left" != 0 ]; then
  echo "docs-publish: $left pages are not stamped with the identity $ident" >&2
  exit 1
fi
echo "docs-publish: stamped $ident; Source links at $links"

git -C "$wt" add -A
if git -C "$wt" diff --cached --quiet; then
  echo "docs-publish: the site is unchanged; nothing to publish"
  [ "$push" = 1 ] || cleanup
  exit 0
fi
git -C "$wt" commit --quiet -m "Manual built from $rev"

if [ "$push" = 0 ]; then
  echo "docs-publish: committed in $wt (branch $branch); not pushed"
  exit 0
fi

# 5. Fast-forward origin's gh-pages.
git -C "$wt" push --quiet origin "HEAD:refs/heads/gh-pages"
echo "docs-publish: published the manual built from $rev ($(git -C "$wt" rev-parse --short HEAD) on gh-pages)"
