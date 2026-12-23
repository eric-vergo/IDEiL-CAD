#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
# The re-check's acceptance tests (con-leche, the one second checker).
#
#   tests/kernel/run.sh
#
# 1. `ideil-engine --check` on the fixtures: ok accepts with a count, sorry and axiom are declined
#    with the reason, deep_decide gets no answer (con-leche's fuel runs out on a `decide +kernel`
#    proof Lean's kernel accepts: exit 3, never a rejection or an acceptance); the same through
#    `Engine.verify` in a supervised worker; `--checker` takes `con-leche` or `off` only.
# 2. A hand-corrupted export (theorem `t` of ok.lean retyped as `False`) fed to con-leche directly
#    must not be accepted.
# 3. What con-leche itself answers for exports that hold nothing of the file: an empty file, a
#    file with only the metadata line and a file cut at a line boundary exit 0 with a count of 0
#    or less than the records written (why IDEiL's rule reads the count and the export it wrote:
#    `Ideil.Kernel.Verify.judge`, `census`), a file cut inside a line exits 3, a missing file exits
#    1 with an uncaught exception (an error, not a rejection).
# 4. What the export leaves out is named beside an acceptance (`tests/fixtures/unjudged/`).
# 5. `ideil-kernel-test`: the rule on every such answer, the export census, the pin, and the real
#    con-leche on hand-built declarations.
# Exit status: 0 when every check passed, 1 otherwise.
# Shell, not Lean: it is the suite runner around the built `ideil-engine` and `ideil-kernel-test`
# binaries and the external checker.
set -u
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"
cd "$root" || exit 1
# shellcheck source=/dev/null
source scripts/env.sh

# the shared-runtime worker too (ideil-engine-lib, ideil-engine-rt: the supervised engine's default)
lake build ideil-engine ideil-engine-lib ideil-engine-rt ideil-kernel-test >/dev/null 2>&1 \
  || { echo "build failed"; lake build ideil-engine ideil-engine-lib ideil-engine-rt ideil-kernel-test; exit 1; }
bin="$root/.lake/build/bin/ideil-engine"
fx="$root/tests/fixtures"
out="$root/.lake/kernel-test-out"
rm -rf "$out"; mkdir -p "$out"

pass=0; fail=0
# ok <name>, ko <name> [file]: ok counts and prints a passed check; ko counts a failure, prints it,
# and shows the optional file's lines indented.
ok() { pass=$((pass+1)); echo "PASS $1"; }
ko() { fail=$((fail+1)); echo "FAIL $1"; [ -n "${2:-}" ] && sed 's/^/    /' "$2"; }

# expect NAME FILE RC_REGEX OUTPUT_REGEX [extra args...]
expect() {
  local name=$1 f=$2 rcre=$3 re=$4; shift 4
  "$bin" "$@" --check "$f" >"$out/$name.out" 2>&1; local rc=$?
  echo "rc=$rc" >>"$out/$name.out"
  if [[ "$rc" =~ ^($rcre)$ ]] && grep -Eq "$re" "$out/$name.out"; then ok "$name"
  else ko "$name (rc=$rc)" "$out/$name.out"; fi
}

expect ok-accepted     "$fx/ok.lean"    0   'con-leche: accepted [1-9][0-9]* declarations \([0-9]+ ms, [1-9][0-9]* records'
expect sorry-declined  "$fx/sorry.lean" 2   'con-leche: declined: .*sorryAx'
expect axiom-not-acc   "$fx/axiom.lean" '1|2' 'con-leche: (declined|rejected): .*evil'
expect fuel-no-answer  "$fx/deep_decide.lean" 3 'con-leche: no answer: fuel exhausted'
# the axiom a macro declared is named with its macro scopes erased (no address of the file)
expect axiom-macro-name "$fx/macro_axiom.lean" 2 'con-leche: declined: .*non-standard axiom \(hid\) \('
expect checker-off     "$fx/ok.lean"    3   'off: unavailable' --checker off
# The same checks through `Engine.verify` in an `ideil-engine --serve` worker
expect ok-accepted-sup    "$fx/ok.lean"    0   'con-leche: accepted [1-9][0-9]* declarations' --engine supervised
expect sorry-declined-sup "$fx/sorry.lean" 2   'con-leche: declined: .*sorryAx' --engine supervised
# what the export leaves out is named with the acceptance: an `unsafe` declaration, a `partial`
# definition's body, an `example` (alone, and mixed in namespaces, sections, mutual blocks and
# under `open … in` / `set_option … in`), and no item for recursion the compiler copies
uj="$fx/unjudged"
expect unjudged-unsafe  "$uj/Unsafe.lean"  0 'accepted [0-9]+ declarations .*; not judged: `unsafe` ug \(line 2\)$'
expect unjudged-example "$uj/Example.lean" 0 'accepted [0-9]+ declarations .*; not judged: an `example` \(line 2\)$'
expect unjudged-partial "$uj/Partial.lean" 0 'accepted [0-9]+ declarations .*; not judged: `partial` loop \(line 2\)$'
expect unjudged-mixed   "$uj/Mixed.lean"   0 'not judged: an `example` \(line 4\), `partial` f \(line 7\), `partial` g \(line 8\), `unsafe` foo \(line 10\), `unsafe` ugImpl \(line 11\), `unsafe` N.hid \(line 13\), an `example` \(line 15\), an `example` \(line 17\)$'
expect unjudged-mixed-sup "$uj/Mixed.lean" 0 'not judged: an `example` \(line 4\), .*an `example` \(line 17\)$' --engine supervised
# an `example` that is not written as one is found all the same (Lean's information tree):
# under `#guard_msgs in`, from a macro, from `run_cmd`, from an `elab` command, from
# `macro_rules` beside a theorem
for c in "GuardMsgs 3" "MacroExample 3" "RunCmdExample 4" "ElabExample 5" "MacroRules 5"; do
  set -- $c
  expect "unjudged-elaborated-$1" "$uj/$1.lean" 0 \
    "accepted [0-9]+ declarations .*; not judged: an \`example\` \\(line $2\\)\$"
done
expect unjudged-elaborated-sup "$uj/MacroExample.lean" 0 'not judged: an `example` \(line 3\)$' \
  --engine supervised
# a macro's `unsafe` declaration is named with its macro scopes erased (no path of the file)
expect unjudged-macro-name "$uj/MacroUnsafe.lean" 0 'not judged: `unsafe` hidden \(line 3\)$'
# a declaration Lean elaborated and did not keep; commands of which Lean kept no record
expect unjudged-recall "$uj/Recall.lean" 0 \
  'not judged: a declaration whose constant was not kept \(line 3\)$'
expect unjudged-not-kept "$uj/NotKept.lean" 0 'not judged: t4, whose constant was not kept \(line 6\)$'
unseen='a command with no record of what it elaborated'
expect unjudged-unseen "$uj/InfoOff.lean" 0 "not judged: $unseen \\(line 5\\), $unseen \\(line 6\\)\$"
# a command whose first token has no position (a genre's parser can make one: Verso's lists) is
# seen; one that switches the trees off is not, and is placed at its first token with a position
expect unjudged-positionless "$uj/Positionless.lean" 0 \
  "not judged: $unseen \\(line 20\\), $unseen \\(line 21\\)\$"
# a snapshot that dropped the command's syntax (`internal.cmdlineSnapshots`): its tree's root is
# not the command, which is not seen, placed at the command its tree records
expect unjudged-cmdline "$uj/CmdlineSnapshots.lean" 0 \
  "not judged: $unseen \\(line 2\\), an \`example\` \\(line 3\\), $unseen \\(line 3\\)\$"
"$bin" --check "$uj/Recursion.lean" >"$out/unjudged-none.out" 2>&1; rc=$?
if [ "$rc" -eq 0 ] && grep -q 'con-leche: accepted' "$out/unjudged-none.out" &&
    ! grep -q 'not judged' "$out/unjudged-none.out"; then ok "unjudged-none-for-recursion"
else ko "unjudged-none-for-recursion (rc=$rc)" "$out/unjudged-none.out"; fi
# no other checker is taken
"$bin" --checker leanchecker --check "$fx/ok.lean" >"$out/other-checker.out" 2>&1; rc=$?
if [ "$rc" -ne 0 ] && grep -q "unknown checker 'leanchecker'" "$out/other-checker.out"; then ok "other-checker-refused"
else ko "other-checker-refused (rc=$rc)" "$out/other-checker.out"; fi

# corrupted export, straight to con-leche
"$bin" --export "$fx/ok.lean" >"$out/ok.ndjson" 2>"$out/export.err"
if python3 "$here/corrupt.py" "$out/ok.ndjson" "$out/bad.ndjson" t 2>"$out/corrupt.err"; then
  con-leche --verified --jobs=2 "$out/bad.ndjson" >"$out/bad.out" 2>&1; rc=$?
  echo "rc=$rc" >>"$out/bad.out"
  con-leche --verified --jobs=2 "$out/ok.ndjson" >"$out/good.out" 2>&1; rc0=$?
  if [ "$rc" -ne 0 ] && [ "$rc0" -eq 0 ]; then ok "corrupted-export-rejected ($(head -1 "$out/bad.out"))"
  else ko "corrupted-export-rejected (rc=$rc, clean rc=$rc0)" "$out/bad.out"; fi
else
  ko "corrupted-export-rejected (corrupt.py failed)" "$out/corrupt.err"
fi

# what con-leche answers for exports that hold nothing of the file (the reason for IDEiL's rule)
# cl NAME FILE RC STDOUT_REGEX: con-leche on FILE exits RC and prints a line matching the regex
cl() {
  local name=$1 f=$2 want=$3 re=$4
  con-leche --verified --jobs=2 "$f" >"$out/$name.out" 2>&1; local rc=$?
  echo "rc=$rc" >>"$out/$name.out"
  if [ "$rc" -eq "$want" ] && grep -Eq "$re" "$out/$name.out"; then ok "$name"
  else ko "$name (rc=$rc)" "$out/$name.out"; fi
}
records=$(grep -Ec '^\{"(def|thm|opaque|axiom|inductive|quot)":' "$out/ok.ndjson")
: >"$out/empty.ndjson"
head -1 "$out/ok.ndjson" >"$out/meta.ndjson"
head -n $(( $(wc -l <"$out/ok.ndjson") / 2 )) "$out/ok.ndjson" >"$out/cut.ndjson"
head -c $(( $(wc -c <"$out/ok.ndjson") / 2 )) "$out/ok.ndjson" >"$out/cutmid.ndjson"
cl con-leche-empty-accepts-0 "$out/empty.ndjson" 0 'accepted 0 declarations'
cl con-leche-meta-only-accepts-0 "$out/meta.ndjson" 0 'accepted 0 declarations'
cl con-leche-cut-at-line "$out/cut.ndjson" 0 'accepted [0-9]+ declarations'
cut_n=$(grep -Eo 'accepted [0-9]+' "$out/con-leche-cut-at-line.out" | grep -Eo '[0-9]+')
if [ -n "$cut_n" ] && [ "$cut_n" -lt "$records" ]; then ok "con-leche-cut-count-short ($cut_n of $records)"
else ko "con-leche-cut-count-short (${cut_n:-none} of $records)" "$out/con-leche-cut-at-line.out"; fi
cl con-leche-cut-mid-line "$out/cutmid.ndjson" 3 'con-leche: .*:[0-9]+: '
cl con-leche-missing-file "$out/no-such.ndjson" 1 'uncaught exception'

# the rule, the census and the pin, and con-leche on hand-built declarations
if "$root/.lake/build/bin/ideil-kernel-test" --all >"$out/unit.out" 2>&1; then ok "kernel-unit ($(tail -1 "$out/unit.out"))"
else ko "kernel-unit" "$out/unit.out"; fi

echo "kernel tests: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
