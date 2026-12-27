# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# Source this to put the Lean toolchain on PATH: `source scripts/env.sh`. scripts/home-isolate.sh
# sources it too, so every suite runs under the toolchain fixed here; scripts/home_isolate.py is
# its Python twin (docs/design/testing.md).
# macOS (elan): the toolchain is the one this checkout's lean-toolchain names, IDEIL_SUITE_TOOLCHAIN
# (leanprover/lean4:v4.36.0), found in elan's folder by name: IDEIL_SUITE_TOOLCHAIN_DIR =
# $ELAN_HOME/toolchains/leanprover--lean4---v4.36.0 (ELAN_HOME defaults to the real home's .elan:
# IDEIL_REAL_HOME, else HOME). Its bin goes first on PATH, then elan's proxies ($ELAN_HOME/bin).
# elan is never asked: neither its default toolchain nor the current directory's lean-toolchain
# decides which `lean` and `lake` a suite runs, and the real bin also holds the checkers elan does
# not proxy (con-leche, leanexport, ...). When that toolchain is not installed it fails
# closed: an error, status 1, and no elan proxy left on PATH (every folder holding an `elan` and
# $ELAN_HOME/bin are taken off), so nothing is downloaded. A suite that
# runs a fixture on another toolchain calls that toolchain by full path:
# `ideil_toolchain_dir <name>` prints its folder, or fails when it is not installed (skip, naming it).
# Linux (no elan): IDEIL_TOOLCHAIN (default /opt/lean/lean-4.36.0-linux) is put on PATH and exported
# as LEAN_SYSROOT and IDEIL_SUITE_TOOLCHAIN_DIR, and PLAYWRIGHT_BROWSERS_PATH defaults to
# /opt/pw-browsers.
# Lake's artifact cache stays out of every build that sources this file: LAKE_CACHE_DIR,
# LAKE_ARTIFACT_CACHE and LAKE_RESTORE_ARTIFACTS of the caller are dropped. A folder in LAKE_CACHE_DIR is
# enough for Lake to read from it, a module that Lake takes from there has lost its warnings (`--wfail` then
# passes a file with `sorry`), and Lake does not compare the file with its hash. A test about that cache sets
# the variables for its own programs.
# Exit status (it is sourced: `source` returns it): 0, or 1 when the pinned toolchain is not
# installed (macOS).
# Shell, not Lean: it sets the environment variables of the calling shell, which only sourcing can
# do, before any Lean program can be located.

# ideil_toolchain_dir <name>: the folder of toolchain <name> (`leanprover/lean4:v4.34.1`, or the short
# `v4.34.1`) in elan's toolchains, printed; status 1 when it is not installed there.
ideil_toolchain_dir() {
  local t="$1" d
  case "$t" in *:*) ;; *) t="leanprover/lean4:$t" ;; esac
  d="${ELAN_HOME:-${IDEIL_REAL_HOME:-$HOME}/.elan}/toolchains/$(printf '%s' "$t" | sed 's|/|--|g; s|:|---|g')"
  [ -x "$d/bin/lean" ] || return 1
  printf '%s\n' "$d"
}

# ideil_drop_elan_bins: PATH without $ELAN_HOME/bin and without any folder that holds an `elan`
# (elan's proxies, wherever they are), printed.
ideil_drop_elan_bins() {
  local rest="$PATH:" d out=""
  while [ -n "$rest" ]; do
    d="${rest%%:*}"; rest="${rest#*:}"
    if [ -z "$d" ] || [ "$d" = "$ELAN_HOME/bin" ] || [ -x "$d/elan" ]; then continue; fi
    out="${out:+$out:}$d"
  done
  printf '%s\n' "$out"
}

unset LAKE_CACHE_DIR LAKE_ARTIFACT_CACHE LAKE_RESTORE_ARTIFACTS
_ideil_env_status=0
if [ "$(uname -s)" = "Darwin" ]; then
  export ELAN_HOME="${ELAN_HOME:-${IDEIL_REAL_HOME:-$HOME}/.elan}"
  case ":$PATH:" in *":$ELAN_HOME/bin:"*) ;; *) export PATH="$ELAN_HOME/bin:$PATH" ;; esac
  # this file's folder: BASH_SOURCE in bash, the zsh prompt escape %x when sourced from zsh
  _ideil_env="${BASH_SOURCE[0]:-${(%):-%x}}"
  IDEIL_SUITE_TOOLCHAIN="$(tr -d '[:space:]' <"$(cd "$(dirname "$_ideil_env")/.." && pwd)/lean-toolchain")"
  unset _ideil_env
  export IDEIL_SUITE_TOOLCHAIN
  if IDEIL_SUITE_TOOLCHAIN_DIR="$(ideil_toolchain_dir "$IDEIL_SUITE_TOOLCHAIN")"; then
    export IDEIL_SUITE_TOOLCHAIN_DIR
    case "$PATH:" in "$IDEIL_SUITE_TOOLCHAIN_DIR/bin:"*) ;;
      *) export PATH="$IDEIL_SUITE_TOOLCHAIN_DIR/bin:$PATH" ;; esac
  else
    # fail closed: with elan's proxies off PATH nothing is downloaded
    unset IDEIL_SUITE_TOOLCHAIN_DIR
    PATH="$(ideil_drop_elan_bins)"; export PATH
    echo "env.sh: ERROR: $IDEIL_SUITE_TOOLCHAIN is not installed in $ELAN_HOME/toolchains;" \
      "elan's proxies are off PATH, so nothing is downloaded (install it: elan toolchain install" \
      "$IDEIL_SUITE_TOOLCHAIN)" >&2
    _ideil_env_status=1
  fi
else
  export IDEIL_TOOLCHAIN="${IDEIL_TOOLCHAIN:-/opt/lean/lean-4.36.0-linux}"
  export PATH="$IDEIL_TOOLCHAIN/bin:$PATH"
  export LEAN_SYSROOT="$IDEIL_TOOLCHAIN"
  export IDEIL_SUITE_TOOLCHAIN_DIR="$IDEIL_TOOLCHAIN"
  export PLAYWRIGHT_BROWSERS_PATH="${PLAYWRIGHT_BROWSERS_PATH:-/opt/pw-browsers}"
fi
(exit "$_ideil_env_status")
