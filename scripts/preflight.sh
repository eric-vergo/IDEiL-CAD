#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# IDEiL preflight: checks that this machine can build, test, launch and inspect IDEiL, and makes the
# Mathlib test project the Mathlib checks use; it exercises each capability in the order a build,
# a test run and a manual inspection need it, so permission prompts and environment snags show up now.
# Non-destructive except: a throwaway git worktree + branch, a git push --dry-run,
# scratch files under /tmp, and processes it spawns and kills itself.
#   bash scripts/preflight.sh
# Prints PASS / WARN / FAIL lines per section and a summary. Exit status: the number of FAILs
# (0 means the environment can build, test, launch, drive and inspect the app).
# Shell, not Lean: it probes the machine itself (elan, lake, git, pmset, screen capture, sockets)
# and must run before anything of IDEiL is built.
set -u
source "$(dirname "${BASH_SOURCE[0]}")/crashpad-off.sh"  # no crash dumps from test children
source "$(dirname "${BASH_SOURCE[0]}")/home-isolate.sh"  # HOME is a scratch directory
HERE="$(cd "$(dirname "$0")/.." && pwd)"
cd "$HERE"
PASS=0; WARN=0; FAIL=0
# ok, warn, bad, section, have: ok / warn / bad <text...> print a PASS / WARN / FAIL line and count
# it in PASS / WARN / FAIL; section <title...> prints a section heading; have <command> succeeds
# when the command is on PATH.
ok()   { PASS=$((PASS+1)); printf '  PASS  %s\n' "$*"; }
warn() { WARN=$((WARN+1)); printf '  WARN  %s\n' "$*"; }
bad()  { FAIL=$((FAIL+1)); printf '  FAIL  %s\n' "$*"; }
section() { printf '\n== %s\n' "$*"; }
have() { command -v "$1" >/dev/null 2>&1; }
OS="$(uname -s)"; ARCH="$(uname -m)"
[ -f scripts/env.sh ] && . scripts/env.sh

section "machine"
echo "  $OS $ARCH, cores: $( (sysctl -n hw.ncpu 2>/dev/null || nproc) ), free disk: $(df -h . | awk 'NR==2{print $4}')"
if [ "$OS" = "Darwin" ]; then
  if pmset -g 2>/dev/null | grep -qE '^\s*sleep\s+0'; then ok "system sleep disabled"; else warn "system sleep is not disabled (pmset); run: sudo pmset -a sleep 0 disablesleep 1, or keep 'caffeinate -dims' running"; fi
  pgrep -x caffeinate >/dev/null && ok "caffeinate running" || warn "caffeinate not running (tmux pane: caffeinate -dims)"
  xcode-select -p >/dev/null 2>&1 && ok "Xcode command line tools present" || bad "Xcode CLT missing: xcode-select --install"
fi

section "toolchain"
if have lean && have lake; then
  V="$("$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" --version 2>&1)"; echo "  $V"
  case "$V" in *"4.36.0"*) ok "lean 4.36.0";; *) bad "lean is not 4.36.0 (elan should pick lean-toolchain; run: elan toolchain install leanprover/lean4:v4.36.0)";; esac
  PFX="$("$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lean" --print-prefix 2>/dev/null)"; [ -n "$PFX" ] && ok "lean --print-prefix = $PFX" || bad "lean --print-prefix failed"
  for b in con-leche leanexport; do
    [ -x "$PFX/bin/$b" ] && ok "bundled $b" || warn "toolchain lacks bin/$b (check: ls $PFX/bin)"
  done
else
  bad "lean/lake not on PATH"
fi
have cc && ok "cc present ($(cc --version 2>&1 | head -1))" || bad "no C compiler"
have node && ok "node $(node --version)" || bad "node missing (brew install node@22)"
have python3 && ok "python3 $(python3 --version 2>&1)" || bad "python3 missing"
python3 -c "import pexpect, pyte" 2>/dev/null && ok "pexpect + pyte importable" || bad "pip3 install pexpect pyte"
have tmux && ok "tmux" || warn "tmux missing (brew install tmux)"
if have timeout || have gtimeout; then ok "timeout/gtimeout"; else warn "no timeout binary: brew install coreutils (qa.sh runs unbounded without it)"; fi

section "build (lake)"
if "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail >/tmp/ideil-preflight-build.log 2>&1; then ok "lake build --wfail"; else bad "lake build failed; see /tmp/ideil-preflight-build.log"; tail -20 /tmp/ideil-preflight-build.log; fi
if "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build --wfail ideil-engine ideil-test >>/tmp/ideil-preflight-build.log 2>&1; then ok "lake build ideil-engine ideil-test"; else bad "exe build failed"; fi
[ -x .lake/build/bin/ideil ] && ok "ideil binary" || bad "no ideil binary"
./.lake/build/bin/ideil-test --all >/tmp/ideil-preflight-unit.log 2>&1 && ok "unit tests: $(tail -1 /tmp/ideil-preflight-unit.log)" || bad "unit tests failed"
nm .lake/build/c/ideil_term.o 2>/dev/null | grep -q ideil_term_enable_raw && ok "C shim compiled" || warn "could not verify C shim object"

section "engines (spawning lean --server, in-process elaboration)"
if bash tests/engine/run.sh >/tmp/ideil-preflight-engine.log 2>&1; then ok "$(tail -1 /tmp/ideil-preflight-engine.log)"; else bad "engine tests failed; see /tmp/ideil-preflight-engine.log"; tail -15 /tmp/ideil-preflight-engine.log; fi

section "pty editor tests (pexpect, raw mode, process kill of lean child)"
RUN="python3 -m unittest discover -s tests/pty -p 'test_e*.py'"
TO=""; have timeout && TO="timeout 600"; [ -z "$TO" ] && have gtimeout && TO="gtimeout 600"
if $TO bash -c "$RUN" >/tmp/ideil-preflight-pty.log 2>&1; then
  ok "pty tests: $(grep -E '^Ran ' /tmp/ideil-preflight-pty.log | tail -1)"
else
  bad "pty tests failed; see /tmp/ideil-preflight-pty.log"; grep -E '^(FAIL|ERROR):' /tmp/ideil-preflight-pty.log | head
fi

section "harness (node-pty, xterm.js, Playwright Chromium screenshot)"
if [ -d tests/harness/node_modules/node-pty ]; then ok "node_modules present"; else warn "npm install not done in tests/harness"; (cd tests/harness && npm install --silent) && ok "npm install"; fi
for sh in tests/harness/node_modules/node-pty/prebuilds/*/spawn-helper; do
  [ -f "$sh" ] && [ ! -x "$sh" ] && chmod +x "$sh" && warn "restored exec bit on $sh (npm strips it; bootstrap.sh now does this)"
done
NODE_PATH="$(npm root -g 2>/dev/null)" node -e "require('playwright')" 2>/dev/null && ok "playwright module" || bad "playwright not resolvable: npm install -g playwright && npx playwright install chromium"
H="node tests/harness/cli.mjs"
if $H start --cols 100 --rows 30 -- ./.lake/build/bin/ideil --engine embedded tests/fixtures/ok.lean >/tmp/ideil-preflight-h.log 2>&1 \
   && $H expect --timeout 20000 "IDEiL" >>/tmp/ideil-preflight-h.log 2>&1 \
   && $H key C-g >>/tmp/ideil-preflight-h.log 2>&1 \
   && $H expect --timeout 20000 "Goals" >>/tmp/ideil-preflight-h.log 2>&1 \
   && $H shot preflight >>/tmp/ideil-preflight-h.log 2>&1 \
   && $H proc >>/tmp/ideil-preflight-h.log 2>&1; then
  ok "harness drove the app, goals pane opened, screenshot tests/harness/shots/preflight.png"
  [ -s tests/harness/shots/preflight.png ] && ok "screenshot file is non-empty ($(wc -c < tests/harness/shots/preflight.png) bytes)" || bad "screenshot missing/empty"
else
  bad "harness run failed; see /tmp/ideil-preflight-h.log"; tail -20 /tmp/ideil-preflight-h.log
fi
$H stop >/dev/null 2>&1 || true

section "git and network"
git status --porcelain >/dev/null && ok "git works in repo" || bad "git status failed"
B="$(git rev-parse --abbrev-ref HEAD)"; echo "  branch: $B"
git push --dry-run origin "$B" >/tmp/ideil-preflight-push.log 2>&1 && ok "git push --dry-run to origin/$B" || bad "cannot push to origin (auth?): $(tail -1 /tmp/ideil-preflight-push.log)"
WT=/tmp/ideil-preflight-wt; git worktree remove --force "$WT" >/dev/null 2>&1; git branch -D preflight-wt >/dev/null 2>&1
if git worktree add -q -b preflight-wt "$WT" >/dev/null 2>&1; then ok "git worktree add (a second checkout of the repository)"; git worktree remove --force "$WT"; git branch -D preflight-wt -q; else bad "git worktree add failed"; fi
curl -sS -o /dev/null -I -L --max-time 20 -w '%{http_code}' https://github.com/leanprover/lean4/releases >/tmp/ideil-c1 2>/dev/null; grep -q 200 /tmp/ideil-c1 && ok "github.com reachable" || warn "github.com: HTTP $(cat /tmp/ideil-c1)"
curl -sS -o /dev/null -I -L --max-time 20 -w '%{http_code}' https://lean-lang.org/ >/tmp/ideil-preflight-lean 2>/dev/null; grep -q 200 /tmp/ideil-preflight-lean && ok "lean-lang.org reachable (docs, elan)" || warn "lean-lang.org: HTTP $(cat /tmp/ideil-preflight-lean)"
curl -sS -o /dev/null -I -L --max-time 20 -w '%{http_code}' https://registry.npmjs.org/node-pty >/tmp/ideil-preflight-npm 2>/dev/null; grep -q 200 /tmp/ideil-preflight-npm && ok "npm registry reachable" || warn "npm registry: HTTP $(cat /tmp/ideil-preflight-npm)"

section "mathlib cache (the test project the Mathlib checks use)"
if [ "$OS" = "Darwin" ]; then
  T=/tmp/ideil-preflight-mathlib; mkdir -p "$T"; cd "$T"   # kept between runs: the cache is ~7 GB
  [ -f lake-manifest.json ] || cat > lakefile.toml <<'EOF'
name = "preflightmathlib"
defaultTargets = ["PreflightMathlib"]
[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.36.0"
[[lean_lib]]
name = "PreflightMathlib"
EOF
  echo "leanprover/lean4:v4.36.0" > lean-toolchain
  # a small module of Mathlib at v4.36.0 to import.
  printf 'import Mathlib.Logic.Function.Basic\nexample (p : Prop) : p → p := id\n' > PreflightMathlib.lean
  if { [ -f lake-manifest.json ] || "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" update >/tmp/ideil-preflight-ml.log 2>&1; } && "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" exe cache get >>/tmp/ideil-preflight-ml.log 2>&1; then
    ok "Mathlib v4.36.0 manifest + olean cache downloaded (kept at $T)"
    "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build >>/tmp/ideil-preflight-ml.log 2>&1 && ok "a Mathlib-importing file builds" || warn "Mathlib import build failed; see /tmp/ideil-preflight-ml.log"
  else
    warn "Mathlib cache fetch failed (tag v4.36.0 may not exist; see /tmp/ideil-preflight-ml.log); the Mathlib checks need a Mathlib release that matches the toolchain"
  fi
  cd "$HERE"
else
  warn "skipped on Linux"
fi

section "summary"
printf '  PASS %d  WARN %d  FAIL %d\n' "$PASS" "$WARN" "$FAIL"
[ "$FAIL" -eq 0 ] && echo "  preflight OK: the environment can build, test, launch, drive and inspect the app" || echo "  preflight has failures: fix them before building and testing"
exit "$FAIL"
