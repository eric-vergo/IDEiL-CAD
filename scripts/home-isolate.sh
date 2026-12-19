# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# Source this right after scripts/crashpad-off.sh in every script that launches IDEiL or a test
# executable:
#   source "$(dirname "${BASH_SOURCE[0]}")/home-isolate.sh"             # from scripts/
#   source "$(dirname "${BASH_SOURCE[0]}")/../../scripts/home-isolate.sh"   # from tests/<x>/
# It points HOME (and CFFIXED_USER_HOME, which AppKit and Foundation read instead of HOME:
# NSHomeDirectory, the Caches and Application Support folders, WebKit's data store) at a fresh
# per-run scratch directory /tmp/ideil-home.<random> (IDEIL_HOME_ROOT, made absolute, in place of /tmp when set:
# a test of this file names a private folder), so that even a product bug cannot write the
# real settings and cache folders of this app or of the installed IDEiL (~/.config/ideil-cad,
# ~/.config/ideil, ~/Library/Caches/ideil-cad, ~/Library/Caches/ideil) or the like (docs/design/testing.md).
# What still needs the real home is passed explicitly: ELAN_HOME (and on PATH the bin of the
# toolchain the checkout names, then elan's: scripts/env.sh, sourced below), PYTHONUSERBASE (pyte lives in the user site), PLAYWRIGHT_BROWSERS_PATH.
# IDEIL_REAL_HOME keeps the real home for the tools that only read it (crashdump-check.sh,
# home-guard.sh). Nested scripts (IDEIL_REAL_HOME already set) keep the scratch home they got.
# The home it makes records its holder, `<pid> <start time>` of the sourcing shell, in `.ideil-home-holder`, and is
# removed when that shell exits, unless a process it started still names it as its HOME (the EXIT trap
# `ideil_home_done`, set when the shell has none yet; a script that sets its own EXIT trap calls `ideil_home_done`
# in it, and a script that re-runs itself does so through `ideil_home_reexec`; a home that is not removed then is
# left to the sweep below). No run removes another run's home: `python3 -I scripts/home_isolate.py sweep`
# (qa.sh and accept.sh run it first) removes only homes whose holder is gone (the pid not running, or running with
# another start time), never one without an holder record.
# It works sourced from bash or zsh; a shell where it cannot find its own folder gets an error and status 1
# before anything is changed.
# `open -n` does not pass the shell's environment to the app it starts: IDEIL_OPEN_ISOLATE holds
# the `--env` arguments for it (`open -n ${IDEIL_OPEN_ISOLATE[@]+"${IDEIL_OPEN_ISOLATE[@]}"} …`;
# the `+` form because bash 3.2 calls an empty array unbound under `set -u`).
# NSUserDefaults cannot be redirected this way (cfprefsd writes the real ~/Library/Preferences
# whatever HOME says); scripts/home_guard.py checks that folder instead.
# There is deliberately no switch to turn it off.
# Exit status: none of its own (it is sourced).
# Shell, not Lean: it sets the calling shell's environment before any program is started, which only
# sourcing can do.
# this file's folder: BASH_SOURCE in bash, the zsh prompt escape %x when sourced from zsh; found before anything
# changes, so a shell that cannot name it is refused with the environment untouched
_hi_dir="${BASH_SOURCE[0]:-${(%):-%x}}"
_hi_dir="$(cd "$(dirname "$_hi_dir")" 2>/dev/null && pwd)"
if [ -z "$_hi_dir" ] || [ ! -r "$_hi_dir/env.sh" ] || [ ! -r "$_hi_dir/home_isolate.py" ]; then
  echo "home-isolate.sh: ERROR: cannot find its own folder (scripts/env.sh) from this shell; nothing was changed" >&2
  unset _hi_dir
  return 1 2>/dev/null || exit 1
fi
# ideil_home_done: release the scratch home this shell made (`_IDEIL_HOME_MADE`, the path recorded when it made
# it; `home_isolate.py release` removes it unless a process it started, or one whose environment names it, still
# runs, and then leaves it to the sweep); nothing in a shell that made none. It is this file's EXIT trap; a
# script that sets its own EXIT trap after sourcing this file calls it there (tests/build/home_isolate_test.sh
# checks that every one does).
ideil_home_done() {
  if [ -n "${_IDEIL_HOME_MADE:-}" ] && [ -d "$_IDEIL_HOME_MADE" ]; then
    python3 -I "$_IDEIL_HOME_HELPER" release "$_IDEIL_HOME_MADE" "$$" >/dev/null 2>&1 || true
  fi
  _IDEIL_HOME_MADE=""
}
# ideil_home_reexec CMD...: run CMD in place of this shell (`exec`, as a script that re-runs itself under the
# GUI lock does). In the shell that made the scratch home, the home is released first and CMD starts under the
# real home, so the script it runs makes, and later removes, its own; in a nested shell CMD keeps the home.
ideil_home_reexec() {
  if [ -n "${_IDEIL_HOME_MADE:-}" ]; then
    _hi_real="$IDEIL_REAL_HOME"
    ideil_home_done
    exec env -u IDEIL_REAL_HOME -u IDEIL_TRUST -u CFFIXED_USER_HOME -u ZDOTDIR HOME="$_hi_real" "$@"
  fi
  exec "$@"
}
_IDEIL_HOME_HELPER="$_hi_dir/home_isolate.py"
if [ -z "${IDEIL_REAL_HOME:-}" ] || [ "$HOME" = "$IDEIL_REAL_HOME" ]; then
  export IDEIL_REAL_HOME="$HOME"
  export ELAN_HOME="${ELAN_HOME:-$HOME/.elan}"
  case ":$PATH:" in *":$ELAN_HOME/bin:"*) ;; *) export PATH="$ELAN_HOME/bin:$PATH" ;; esac
  if [ -z "${PYTHONUSERBASE:-}" ]; then
    _hi_ub="$(python3 -c 'import site; print(site.getuserbase())' 2>/dev/null || true)"
    [ -n "$_hi_ub" ] && export PYTHONUSERBASE="$_hi_ub"
    unset _hi_ub
  fi
  if [ "$(uname -s)" = Darwin ] && [ -z "${PLAYWRIGHT_BROWSERS_PATH:-}" ] \
      && [ -d "$HOME/Library/Caches/ms-playwright" ]; then
    export PLAYWRIGHT_BROWSERS_PATH="$HOME/Library/Caches/ms-playwright"
  fi
  # the folder the home is made in: IDEIL_HOME_ROOT when set (made absolute: a test of this file names a
  # private folder), else /tmp
  _hi_root="${IDEIL_HOME_ROOT:-/tmp}"
  case "$_hi_root" in /*) ;; *) _hi_root="$(pwd)/$_hi_root" ;; esac
  _hi_h="$(mktemp -d "$_hi_root/ideil-home.XXXXXX")"
  unset _hi_root
  # the holder: this shell's pid and its start time (a pid reused later has another start time)
  printf '%s %s\n' "$$" "$(ps -o lstart= -p "$$" 2>/dev/null | sed 's/^ *//; s/ *$//')" >"$_hi_h/.ideil-home-holder"
  # and its process group when it leads one (its children are then in it, also after it exits)
  [ "$(ps -o pgid= -p "$$" 2>/dev/null | tr -d ' ')" = "$$" ] && echo "$$" >"$_hi_h/.ideil-home-group"
  export HOME="$_hi_h" CFFIXED_USER_HOME="$_hi_h"
  _hi_first=1
  # removed when this shell exits (unless the shell already has an EXIT trap, which is left as it is)
  # shellcheck disable=SC2064
  # (the list goes through a file: a command substitution's subshell does not see zsh's traps)
  trap >"$_hi_h/.ideil-traps" 2>/dev/null
  # (removed only when no process it started still names it; else the sweep removes it later)
  _IDEIL_HOME_MADE="$_hi_h"  # not exported: a nested script keeps the home and releases nothing
  grep -qw EXIT "$_hi_h/.ideil-traps" 2>/dev/null || trap ideil_home_done EXIT
  rm -f "$_hi_h/.ideil-traps"
  unset _hi_h
else
  _IDEIL_HOME_MADE=""  # a nested shell (a subshell inherits the variable) made no home and releases none
fi
export CFFIXED_USER_HOME="${CFFIXED_USER_HOME:-$HOME}"
# The shells the suites start (the terminal panel, `launch-elan` flows) read no start-up file of the
# real home: zsh reads its rc files from ZDOTDIR, bash an interactive file from BASH_ENV, sh from
# ENV. ZDOTDIR points at the scratch home; BASH_ENV, ENV and PROMPT_COMMAND go. At the first
# isolation (not in a nested script, whose caller set its variables on purpose) so does every other
# variable whose value is a path in the real home or a `:` list of paths with one there (XDG_*
# folders, a tool's cache folder), except those the suites need from it (`_hi_keep`): the toolchain
# (ELAN_HOME, the suite toolchain), the Python user site, the browser cache, IDEIL_* settings, and
# PATH, PWD and OLDPWD, IDEIL_REAL_HOME, and an IDEIL_* setting that names this checkout or the
# toolchain (a fixture, the suite toolchain); an IDEIL_HOME or another IDEIL_* setting naming a folder
# of the real home elsewhere goes. A value is a path when it starts with `/` and holds no `=` (a path
# with blanks is one); anything else is a setting and stays. The Python twin is home_isolate.scrub().
export ZDOTDIR="$HOME"
unset BASH_ENV ENV PROMPT_COMMAND USER_ZDOTDIR
if [ -n "${_hi_first:-}" ]; then
  _hi_keep=" HOME CFFIXED_USER_HOME ZDOTDIR ELAN_HOME PYTHONUSERBASE PLAYWRIGHT_BROWSERS_PATH PATH PWD OLDPWD IDEIL_REAL_HOME "
  _hi_co="$(cd "$_hi_dir/.." && pwd)"
  for _hi_n in $(env | sed -n 's/^\([A-Za-z_][A-Za-z0-9_]*\)=.*/\1/p'); do
    case "$_hi_keep" in *" $_hi_n "*) continue ;; esac
    eval "_hi_v=\${$_hi_n-}"
    case "$_hi_v" in /*) ;; *) continue ;; esac
    case "$_hi_v" in *=*) continue ;; esac
    case "$_hi_n" in IDEIL_*)
      case "$_hi_v" in "$_hi_co" | "$_hi_co"/* | "$ELAN_HOME" | "$ELAN_HOME"/*) continue ;; esac ;;
    esac
    case "$_hi_v" in
      "$IDEIL_REAL_HOME" | "$IDEIL_REAL_HOME"/* | *:"$IDEIL_REAL_HOME" | *:"$IDEIL_REAL_HOME"/* | *:"$IDEIL_REAL_HOME":*)
        unset "$_hi_n" ;;
    esac
  done
  unset _hi_n _hi_v _hi_keep _hi_co
fi
unset _hi_first
# The toolchain every suite runs under (docs/design/testing.md): the one this
# checkout's lean-toolchain names, its bin first on PATH, never elan's default (scripts/env.sh).
# shellcheck source=env.sh
source "$_hi_dir/env.sh"
# Workspace trust for the suites (docs/design/testing.md): unless the caller names its
# own (a test of trust itself names an empty file), IDEIL_TRUST is a file in the scratch home that
# trusts the fixture roots: /tmp, $TMPDIR and this checkout, each by its real path. Every launch below
# inherits it, so a test is trusted without saying so. The Python twin is home_isolate.trust().
if [ -z "${IDEIL_TRUST:-}" ]; then
  _hi_t="$HOME/.ideil-suite-trust"
  { (cd /tmp && pwd -P)
    [ -n "${TMPDIR:-}" ] && [ -d "$TMPDIR" ] && (cd "$TMPDIR" && pwd -P)
    (cd "$_hi_dir/.." && pwd -P); } >"$_hi_t"
  export IDEIL_TRUST="$_hi_t"
  unset _hi_t
fi
# The Library's downloads (docs/design/library-and-books.md): off unless the caller names a folder
# (a test of the Library names a scratch one), so no suite writes a Library folder. The Python
# twin is in home_isolate.isolate().
export IDEIL_LIBRARY="${IDEIL_LIBRARY:-off}"
# The status bar (docs/design/chrome.md): the product hides it unless the settings file
# says; the suites keep it shown (the test build's IDEIL_STATUS_BAR hook) unless the caller names
# another value (a test of the hidden default sets off). The Python twin is in home_isolate.isolate().
export IDEIL_STATUS_BAR="${IDEIL_STATUS_BAR:-on}"
IDEIL_OPEN_ISOLATE=(--env "HOME=$HOME" --env "CFFIXED_USER_HOME=$CFFIXED_USER_HOME" --env "ZDOTDIR=$ZDOTDIR"
  --env "ELAN_HOME=$ELAN_HOME" --env "IDEIL_REAL_HOME=$IDEIL_REAL_HOME" --env "PATH=$PATH"
  --env "IDEIL_TRUST=$IDEIL_TRUST" --env "IDEIL_LIBRARY=$IDEIL_LIBRARY"
  --env "IDEIL_STATUS_BAR=$IDEIL_STATUS_BAR")
unset _hi_dir
