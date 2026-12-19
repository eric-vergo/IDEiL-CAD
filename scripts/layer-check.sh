#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# Layer gate: the production Lean modules import only downwards in the layer table
# scripts/layers.txt (stage `layer` of scripts/qa.sh). Exits 0 iff
#   1. the self-test passes: a planted upward import, a cycle between layers, a module missing from
#      the table, a table row matching no module, a stale exception, and Lean.Elab / Lean.Meta /
#      Lean.Compiler / Lean imported by the UI core (directly and deep in its imports) are each
#      caught, and the header parser reads a tricky header right;
#   2. the check passes: no upward import outside the table's exceptions, no cycle between layers,
#      every module assigned, every row used, no forbidden import in the UI core, no import outside
#      its allowed prefixes in a package the table's `isolated` rows name, and the header parser
#      agrees with `lean --deps-json` (when lean is on PATH; scripts/env.sh puts it there).
# Writes nothing, so several worktrees can run it at once; takes well under a second.
#   bash scripts/layer-check.sh            self-test, then check
#   bash scripts/layer-check.sh --report   the problems as a Markdown list (no exit status)
# Exit status: 0 on PASS, 1 on FAIL, 2 on a bad argument or when the repository cannot be entered.
# Shell, not Lean: it is a gate that must run without building anything; the work is in
# scripts/layer_check.py.
set -u
source "$(dirname "${BASH_SOURCE[0]}")/crashpad-off.sh"  # it runs lean --deps-json
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root" || exit 2
[ -f scripts/env.sh ] && source scripts/env.sh >/dev/null 2>&1
py=(python3 -I scripts/layer_check.py)
case "${1:-}" in
  "") ;;
  --report) "${py[@]}" --report; exit 0 ;;
  *) echo "layer-check.sh: unknown argument $1" >&2; exit 2 ;;
esac
"${py[@]}" --selftest || { echo "layer-check: FAIL (self-test)"; exit 1; }
"${py[@]}"
