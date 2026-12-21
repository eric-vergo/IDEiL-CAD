#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# The sketch package on its own (docs/design/sketcher.md): it builds with plain Lake in sketch/,
# with leancad as its only dependency, and a file that imports it elaborates with plain `lean`.
#   1. the sketch package's manifest and lakefile pin the leancad of the root's manifest, and
#      require nothing else (no IDEiL module can be imported from it), checked before any build,
#      so that a drifted pin never sends Lake to fetch;
#   2. `lake build --wfail Sketch SketchSamples SketchNumeric` in sketch/, with git limited to local transports
#      (the leancad checkout is the root's, shared through `packagesDir`; nothing is cloned);
#   3. a scratch file outside the checkout that imports `Sketch` and a sample sketch, solves it and
#      checks the exact answer with `#guard`, elaborates with the toolchain's `lean` on the
#      search path of the two packages' build folders, and a wrong answer in it fails.
#   4. the exact sources do not use floating point or import the numeric library. Lean prints
#      the standard axioms of both checker theorems, and rejects a changed point.
#   bash tests/build/sketch_standalone.sh
# Exit status: 0 when every check passes, 1 otherwise (each failure named).
# Shell, not Lean: it runs Lake and `lean` from outside, as a user of the package would.
set -u
root="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$root" || exit 1
source scripts/env.sh
tc="$(ideil_toolchain_dir "$(tr -d '[:space:]' <lean-toolchain)")" || { echo "  FAIL no toolchain"; exit 1; }
tmp="$(mktemp -d "${TMPDIR:-/tmp}/ideil-sketch.XXXXXX")"; trap 'rm -rf "$tmp"' EXIT
fail=0
# ok NAME COND...: run COND; print the result line; remember a failure
ok() { local n="$1"; shift; if "$@"; then echo "  ok   $n"; else echo "  FAIL $n"; fail=1; fi; }

echo "== its one dependency is the root's leancad"
# pins: sketch/lake-manifest.json names leancad alone, at the revision of the root's manifest and
# of sketch/lakefile.toml's `rev`
pins() {
  python3 -I - sketch/lake-manifest.json lake-manifest.json sketch/lakefile.toml <<'PY'
import json, re, sys
own = json.load(open(sys.argv[1]))["packages"]
revs = re.findall(r'^rev = "([0-9a-f]+)"$', open(sys.argv[3]).read(), re.M)
root = {p["name"]: p.get("rev") for p in json.load(open(sys.argv[2]))["packages"]}
names = [p["name"] for p in own]
if names != ["leancad"]:
    sys.exit(f"the sketch package requires {names}, not leancad alone")
if own[0].get("rev") != root.get("leancad"):
    sys.exit(f"leancad at {own[0].get('rev')}, the root pins {root.get('leancad')}")
if revs != [root.get("leancad")]:
    sys.exit(f"sketch/lakefile.toml requires leancad at {revs}, the root pins {root.get('leancad')}")
PY
}
ok "sketch/lake-manifest.json pins leancad alone, at the root's revision" pins
[ $fail = 0 ] || { echo "sketch-standalone: FAIL (a pin differs; nothing built)"; exit 1; }

echo "== the package builds alone"
# build: the libraries of sketch/ with warnings as errors; the log's end on a failure
build() {
  (cd sketch && GIT_ALLOW_PROTOCOL=file "$tc/bin/lake" build --wfail Sketch SketchSamples SketchNumeric) \
    >"$tmp/build.log" 2>&1 || { tail -20 "$tmp/build.log"; return 1; }
}
ok "lake build --wfail Sketch SketchSamples SketchNumeric in sketch/" build

echo "== a file that imports it elaborates with plain lean"
lp="$root/sketch/.lake/build/lib/lean:$root/.lake/packages/leancad/.lake/build/lib/lean"
cat >"$tmp/Use.lean" <<'EOF'
import Sketch
import SketchSamples.Triangle
open LeanKernel

#guard match SketchSamples.triangle.solve with
  | .ok sol => (sol.values.point? 2).any fun (x, y) =>
    x == Surd.ofRat (16 / 5) && y == Surd.ofRat (12 / 5)
  | .error _ => false
EOF
sed 's|(16 / 5)|(16 / 6)|' "$tmp/Use.lean" >"$tmp/Wrong.lean"
# use: the scratch file elaborates; its output on a failure
use() { (cd "$tmp" && LEAN_PATH="$lp" "$tc/bin/lean" Use.lean) >"$tmp/use.log" 2>&1 || { cat "$tmp/use.log"; return 1; }; }
# wrong: the file with a wrong answer does not elaborate
wrong() { ! (cd "$tmp" && LEAN_PATH="$lp" "$tc/bin/lean" Wrong.lean) >/dev/null 2>&1; }
ok "a scratch file solves the sample triangle exactly" use
ok "the same file with a wrong answer fails" wrong

# exact: the exact layer has no reference to the numeric layer or either floating-point type.
exact() {
  local rc=0
  grep -Enw 'SketchNumeric|Float|Float32' sketch/Sketch.lean sketch/Sketch/*.lean || rc=$?
  [ "$rc" = 1 ]
}
ok "the exact source stays independent of floating point" exact
cat >"$tmp/Theorems.lean" <<'EOF'
import SketchSamples.InKernel
open SketchSamples
#print axioms triangle_accepted
#print axioms plate_accepted
EOF
# axioms: check both outputs in full, including the names of the theorems.
axioms() {
  (cd "$tmp" && LEAN_PATH="$lp" "$tc/bin/lean" Theorems.lean) >"$tmp/theorems.log" 2>&1 || return 1
  cat "$tmp/theorems.log"
  local n
  for n in triangle plate; do
    grep -Fxq "'SketchSamples.${n}_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]"       "$tmp/theorems.log" || return 1
  done
}
ok "the checker theorems use the standard axioms" axioms
cat >"$tmp/Changed.lean" <<'EOF'
import SketchSamples.InKernel
open SketchSamples
example : triangle.check (triangleValues.place 2 (3, 2)) triangle.proposal.2 = true := by
  decide +kernel
EOF
# changed: the failure must be from the proof, not from an unavailable imported module.
changed() {
  (cd "$tmp" && LEAN_PATH="$lp" "$tc/bin/lean" Changed.lean) >"$tmp/changed.log" 2>&1 && return 1
  grep -q 'Tactic .decide. failed' "$tmp/changed.log"
}
ok "the checker theorem fails with a changed coordinate" changed

[ $fail = 0 ] && echo "sketch-standalone: PASS" || echo "sketch-standalone: FAIL"
exit $fail
