#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# Verify This Build (Ideil.Project.BuildVerify; docs/design/build-manifests.md) on small
# test apps, through `ideil --verify-build`, the command's printed form:
#   bash tests/build/verify-build.sh fixture DIR [TERMINAL]
#       make DIR/IDEiL-CAD.app, a small app as scripts/bundle-app.sh lays one out (a program, the engine
#       library stamped with an identity, the source with its MANIFEST, a manual, other files,
#       Info.plist naming the identity, BUILD-INPUTS.json), DIR/ideil (a copy of TERMINAL, default
#       the engine library, a small program with an identity slot) beside it, BUILD-OUTPUTS.json
#       written by the reference (scripts/build-manifest.py outputs), then signed ad hoc as the
#       bundle step signs, and the terminal editor stamped with the identity and signed after that,
#       as the bundle step does;
#   bash tests/build/verify-build.sh
#       the checks: a fresh test app matches (and the reference's check agrees); a flipped byte in a
#       resource, in a program, in the shipped source and in the manual, a missing file, an extra
#       file, a symbolic link, a changed terminal editor (also with the app named `IDEiL-CAD.app/`,
#       `IDEiL-CAD.app/.`, `IDEiL-CAD.app//`, `.` from inside it, or through a symbolic link), a terminal
#       editor whose identity was overwritten and signed again, with bytes after its signature, with
#       one byte of its identity or of its signature flipped (each with the rule it breaks), a folder that
#       cannot be read, a damaged manifest and a manifest naming a path outside the app are each
#       reported, naming the file or the rule; a restamped identity is not a difference of the
#       program (the signature check names it); the reference's check fails on each changed copy too.
# Exit status: 0 when every check passes, 1 otherwise (each failure named), 2 on bad usage.
# Shell, not Lean: it builds the test app with the bundle step's own tools (codesign, the reference
# script, identity.sh) and runs the built `ideil` as a user would.
set -u
source "$(dirname "${BASH_SOURCE[0]}")/../../scripts/crashpad-off.sh"
source "$(dirname "${BASH_SOURCE[0]}")/../../scripts/home-isolate.sh"  # HOME is a scratch directory
root="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$root" || exit 1
# the app's bundle name, IDEiL-CAD.app (Ideil/Core/AppIdentity.lean): the test app is named as the
# bundle step names it, so the terminal editor finds it beside itself
APP="$(python3 -I scripts/app_identity.py get bundle)" || exit 1

# fixture DIR [TERMINAL [RECORD]]: make and sign the test app with the chosen input record.
# A stale component flag or a missing field is the only fault. All hashes cover that record.
fixture() {
  local t="$1" term="${2:-$root/.lake/build/lib/libideil_engine.dylib}"
  local a="$t/$APP" r="$t/$APP/Contents/Resources"
  rm -rf "$t"; mkdir -p "$a/Contents/MacOS" "$a/Contents/Frameworks" "$r/src/Ideil" "$r/docs/html-multi/x" || return 1
  cp "$root/.lake/build/bin/ideil-engine-rt" "$a/Contents/MacOS/IDEiL" || return 1
  cp "$root/.lake/build/lib/libideil_engine.dylib" "$a/Contents/Frameworks/libideil_engine.dylib" || return 1
  cp -c "$term" "$t/ideil" 2>/dev/null || cp "$term" "$t/ideil" || return 1
  printf 'def a := 1\n' >"$r/src/Ideil/A.lean"
  printf 'int b;\n' >"$r/src/b.c"
  printf 'body { }\n' >"$r/other.css"
  printf '<html>manual</html>\n' >"$r/docs/html-multi/index.html"
  printf 'x { }\n' >"$r/docs/html-multi/x/y.css"
  local body sh ih id
  body="$(cd "$r/src" && python3 -I -c 'import hashlib, sys
for f in sys.argv[1:]:
    d = open(f, "rb").read()
    print(f"{hashlib.sha256(d).hexdigest()}  {len(d)}  {f}")' Ideil/A.lean b.c)"
  sh="$(printf '%s\n' "$body" | shasum -a 256 | cut -d' ' -f1)"
  local schema=2 components='"components": {"manual": true, "books": false, "generator": false},'
  case "${3:-current}" in
    current) ;;
    legacy) schema=1; components="" ;;
    missing) components="" ;;
    stale) components='"components": {"manual": true, "books": false, "generator": true},' ;;
    *) return 1 ;;
  esac
  cat >"$r/BUILD-INPUTS.json" <<J
{
  "compiler": {}, "flavour": "test", "schema": "ideil-build-inputs/$schema",
  $components
  "manual": {},
  "sdk": {}, "settings": {}, "toolchain": {"name": "leanprover/lean4:v4.36.0"}, "vendored": {},
  "source": {"commit": "0123456789abcdef0123456789abcdef01234567", "dirty": false, "manifest_sha256": "$sh"}
}
J
  ih="$(shasum -a 256 "$r/BUILD-INPUTS.json" | cut -c1-12)"
  id="0.0.1 (commit 0123456789ab, source ${sh:0:12}, inputs $ih, Lean 4.36.0, 2026-11-13)"
  { printf '# identity: %s\n' "$id"; printf '%s\n' "$body"; } >"$r/src/MANIFEST"
  cat >"$a/Contents/Info.plist" <<P
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
	<key>CFBundleExecutable</key>
	<string>IDEiL</string>
	<key>CFBundleIdentifier</key>
	<string>org.ideil.verify-build-test</string>
	<key>CFBundlePackageType</key>
	<string>APPL</string>
	<key>IDEiLBuildIdentity</key>
	<string>$id</string>
</dict>
</plist>
P
  bash scripts/identity.sh stamp "$a/Contents/Frameworks/libideil_engine.dylib" "$id" || return 1
  python3 -I scripts/build-manifest.py outputs "$a" "$r/BUILD-OUTPUTS.json" --extra "ideil=$t/ideil" || return 1
  codesign --force --sign - "$a/Contents/Frameworks/libideil_engine.dylib" 2>/dev/null || return 1
  codesign --force --sign - "$a" 2>/dev/null || return 1
  bash scripts/identity.sh stamp "$t/ideil" "$id" || return 1
  codesign --force --sign - "$t/ideil" 2>/dev/null || return 1
}

# flip FILE OFFSET: change one bit of the byte at OFFSET (from the end when negative)
flip() {
  python3 -I -c 'import sys
p, o = sys.argv[1], int(sys.argv[2])
b = bytearray(open(p, "rb").read())
b[o] ^= 1
open(p, "wb").write(b)' "$1" "$2"
}

case "${1:-}" in
  fixture) [ $# -ge 2 ] || { echo "usage: $0 fixture DIR [TERMINAL]" >&2; exit 2; }
           fixture "$2" "${3:-}"; exit $? ;;
  "") ;;
  *) echo "usage: $0 [fixture DIR [TERMINAL]]" >&2; exit 2 ;;
esac

bin="$root/.lake/build/bin/ideil"
[ -x "$bin" ] || { echo "verify-build: build ideil first ($bin)" >&2; exit 1; }
tmp="$(mktemp -d /tmp/ideil-verify-build.XXXXXX)"; trap 'rm -rf "$tmp"; ideil_home_done' EXIT
fail=0
# ok NAME COND...: run COND; print the result line; remember a failure
ok() { local n="$1"; shift; if "$@"; then echo "  ok   $n"; else echo "  FAIL $n"; fail=1; fi; }
# run DIR: `ideil --verify-build` of DIR/IDEiL-CAD.app into DIR.out, its exit status into DIR.code
run() { IDEIL_CONFIG=off "$bin" --verify-build "$1/$APP" >"$1.out" 2>&1; echo $? >"$1.code"; }
# runAs DIR ARG OUT: `ideil --verify-build ARG` (DIR's app named another way) into OUT.out and OUT.code
runAs() { IDEIL_CONFIG=off "$bin" --verify-build "$2" >"$3.out" 2>&1; echo $? >"$3.code"; }
# runIn CWD ARG OUT: `ideil --verify-build ARG` run in folder CWD into OUT.out and OUT.code
runIn() { (cd "$1" && IDEIL_CONFIG=off "$bin" --verify-build "$2") >"$3.out" 2>&1; echo $? >"$3.code"; }
# ref DIR: the reference's check of DIR/IDEiL-CAD.app (0 when it passes)
ref() { python3 -I scripts/build-manifest.py check "$1/$APP" --extra "ideil=$1/ideil" >/dev/null 2>&1; }
# variant NAME: a copy of the fresh test app (APFS clone)
variant() {
  if [ -e "$tmp/$1" ] || [ -L "$tmp/$1" ]; then
    echo "  FAIL duplicate fixture name: $1" >&2
    exit 1
  fi
  cp -c -R "$tmp/fresh" "$tmp/$1" || { echo "  FAIL cannot copy fixture: $1" >&2; exit 1; }
}
# says DIR TEXT: DIR's report holds TEXT (a fixed string) and it exited 1
says() { [ "$(cat "$1.code")" = 1 ] && grep -qF -- "$2" "$1.out"; }

echo "== the fresh test app"
fixture "$tmp/fresh" || { echo "  FAIL the test app could not be made"; exit 1; }
run "$tmp/fresh"
ok "a fresh test app matches (exit 0)" test "$(cat "$tmp/fresh.code")" = 0
ok "  its report says so" grep -q '^This build matches its build manifests\.$' "$tmp/fresh.out"
for g in Source "Build record" Programs "Other files" Manual "Terminal editor" Signature; do
  ok "  $g matches" grep -qE "^$g +matches " "$tmp/fresh.out"
done
ok "  and names the toolchain's runtime check" grep -q "engine checks it each time it starts" "$tmp/fresh.out"
ok "the reference's check agrees" ref "$tmp/fresh"
[ "$fail" = 0 ] || { sed 's/^/       /' "$tmp/fresh.out"; }

echo "== input schema and declared components"
for record in legacy missing stale; do
  d="$tmp/record-$record"
  fixture "$d" "" "$record" || { echo "  FAIL cannot make $record app"; exit 1; }
  run "$d"
  if [ "$record" = legacy ]; then
    ok "the editor reads a signed legacy record" test "$(cat "$d.code")" = 0
    ok "the reference accepts the legacy record" ref "$d"
    if python3 -I scripts/build-manifest.py check "$d/$APP" --current >/dev/null 2>&1; then
      echo "  FAIL the assembly check accepted a legacy record"; fail=1
    fi
  else
    ok "the editor refuses $record components despite matching hashes" says "$d" "components"
    if ref "$d"; then echo "  FAIL the reference accepted $record components"; fail=1; fi
  fi
done

echo "== changed copies"
R=$APP/Contents/Resources
variant flip-res; flip "$tmp/flip-res/$R/other.css" 2; run "$tmp/flip-res"
ok "a flipped byte in a resource names the file" says "$tmp/flip-res" "Contents/Resources/other.css: changed"
ok "  under Other files" grep -qE "^Other files +differs " "$tmp/flip-res.out"
ok "  and the signature no longer holds" grep -qE "^Signature +differs " "$tmp/flip-res.out"
ok "  the reference fails too" bash -c "! python3 -I scripts/build-manifest.py check '$tmp/flip-res/$APP' --extra 'ideil=$tmp/flip-res/ideil' >/dev/null 2>&1"
variant flip-prog; flip "$tmp/flip-prog/$APP/Contents/Frameworks/libideil_engine.dylib" 20000; run "$tmp/flip-prog"
ok "a flipped byte in a program names it" says "$tmp/flip-prog" "Contents/Frameworks/libideil_engine.dylib: changed"
ok "  under Programs" grep -qE "^Programs +differs " "$tmp/flip-prog.out"
variant restamp
bash scripts/identity.sh stamp "$tmp/restamp/$APP/Contents/Frameworks/libideil_engine.dylib" "another identity" >/dev/null
run "$tmp/restamp"
ok "a restamped identity is not a difference of the program" grep -qE "^Programs +matches " "$tmp/restamp.out"
ok "  but the signature names it" says "$tmp/restamp" "the signature: "
variant src; printf 'def a := 2\n' >"$tmp/src/$R/src/Ideil/A.lean"; run "$tmp/src"
ok "a changed source file is named under Source" says "$tmp/src" "Contents/Resources/src/Ideil/A.lean: changed"
variant manual; flip "$tmp/manual/$R/docs/html-multi/x/y.css" 0; run "$tmp/manual"
ok "a changed page of the manual is reported" says "$tmp/manual" "Contents/Resources/docs/html-multi: differs"
variant missing; rm "$tmp/missing/$R/other.css"; run "$tmp/missing"
ok "a missing file is reported" says "$tmp/missing" "Contents/Resources/other.css: missing from the app"
ok "the missing file leaves the build record valid" grep -qE "^Build record +matches " "$tmp/missing.out"
variant extra; printf 'new\n' >"$tmp/extra/$R/added.txt"; run "$tmp/extra"
ok "an extra file is reported" says "$tmp/extra" "Contents/Resources/added.txt: not in BUILD-OUTPUTS.json"
variant link; ln -s /etc/hosts "$tmp/link/$R/hosts"; run "$tmp/link"
ok "a symbolic link is reported, not followed" says "$tmp/link" "Contents/Resources/hosts: a symbolic link (not followed)"
variant term; flip "$tmp/term/ideil" 20000; run "$tmp/term"
ok "a changed terminal editor beside the app is reported" says "$tmp/term" "ideil (beside the app): changed"
# the app named as shell completion writes a folder, or through its own folder: the same app
for form in "$APP/" "$APP/." "$APP//"; do
  runAs "$tmp/term" "$tmp/term/$form" "$tmp/term-form"
  ok "  also when the app is named $form" says "$tmp/term-form" "ideil (beside the app): changed"
done
runIn "$tmp/term/$APP" . "$tmp/term-dot"
ok "  also as . from inside the app" says "$tmp/term-dot" "ideil (beside the app): changed"
runIn "$tmp/term" "$APP/" "$tmp/term-rel"
ok "  also as $APP/ from its folder" says "$tmp/term-rel" "ideil (beside the app): changed"
ln -s "$tmp/term/$APP" "$tmp/term-link.app"
runAs "$tmp/term" "$tmp/term-link.app" "$tmp/term-link"
ok "  also through a symbolic link to the app (its real path is checked and named)" \
  bash -c "grep -qF 'ideil (beside the app): changed' '$tmp/term-link.out' && grep -qF 'App: $(cd "$tmp/term" && pwd -P)/$APP' '$tmp/term-link.out'"
runAs "$tmp/fresh" "$tmp/fresh/$APP/" "$tmp/fresh-slash"
ok "a fresh test app named with a trailing slash: the terminal editor matches" \
  bash -c "[ \"\$(cat '$tmp/fresh-slash.code')\" = 0 ] && grep -qE '^Terminal editor +matches ' '$tmp/fresh-slash.out'"
# the terminal editor lies outside the app's seal: the parts its normalised hash leaves out
# slotat FILE: the offset of the first byte of FILE's identity slot (after its marker)
slotat() { python3 -I -c 'import sys; print(open(sys.argv[1], "rb").read().index(b"@ideil-identity@") + 16)' "$1"; }
# sigat FILE: an offset in the middle of FILE's code signature (LC_CODE_SIGNATURE's dataoff + datasize / 2)
sigat() { python3 -I -c 'import struct, sys
d = open(sys.argv[1], "rb").read(); off = 32
for _ in range(struct.unpack_from("<I", d, 16)[0]):
    c, n = struct.unpack_from("<II", d, off)
    if c == 0x1D: print(struct.unpack_from("<II", d, off + 8)[0] + struct.unpack_from("<II", d, off + 8)[1] // 2)
    off += n' "$1"; }
variant forged; python3 -I -c 'import sys
p, o = sys.argv[1], int(sys.argv[2]); b = bytearray(open(p, "rb").read())
b[o:o + 12] = b"0.0.9-FORGED"; open(p, "wb").write(b)' "$tmp/forged/ideil" "$(slotat "$tmp/forged/ideil")"
codesign --force --sign - "$tmp/forged/ideil" 2>/dev/null; run "$tmp/forged"
ok "a terminal editor whose identity was overwritten and signed again is reported" \
  says "$tmp/forged" "ideil (beside the app): its identity is not this build's"
ok "  under Terminal editor" grep -qE "^Terminal editor +differs " "$tmp/forged.out"
ok "  the reference fails too" bash -c "! python3 -I scripts/build-manifest.py check '$tmp/forged/$APP' --extra 'ideil=$tmp/forged/ideil' >/dev/null 2>&1"
variant appended; printf '\0\0\0\0\0\0\0\0' >>"$tmp/appended/ideil"; run "$tmp/appended"
ok "bytes appended after the terminal editor's signature are reported" \
  says "$tmp/appended" "ideil (beside the app): 8 bytes follow its code signature"
ok "  and its own signature no longer holds" says "$tmp/appended" "ideil (beside the app): its signature: "
variant slotflip; flip "$tmp/slotflip/ideil" "$(slotat "$tmp/slotflip/ideil")"; run "$tmp/slotflip"
ok "one byte of the terminal editor's identity flipped is reported" \
  says "$tmp/slotflip" "ideil (beside the app): its identity is not this build's"
ok "  and its own signature no longer holds" says "$tmp/slotflip" "ideil (beside the app): its signature: "
variant sigflip; flip "$tmp/sigflip/ideil" "$(sigat "$tmp/sigflip/ideil")"; run "$tmp/sigflip"
ok "one byte flipped inside the terminal editor's signature is reported" \
  says "$tmp/sigflip" "ideil (beside the app): its signature: "
variant resigned; flip "$tmp/resigned/ideil" 20000; codesign --force --sign - "$tmp/resigned/ideil" 2>/dev/null
run "$tmp/resigned"
ok "a flipped byte of the terminal editor's program, signed again, is still a change" \
  says "$tmp/resigned" "ideil (beside the app): changed"
ok "a fresh test app's terminal editor: identity, end and signature hold" \
  grep -qE "^Terminal editor +matches +ideil beside the app, its signature valid" "$tmp/fresh.out"
# a planted file name with control sequences: the printed report carries no escape byte
variant planted; : >"$tmp/planted/$R/$(printf 'x\033]0;PWNED\007\033[2J\033[31mred')"; run "$tmp/planted"
ok "a planted file name with escape sequences prints no control byte, and still reads" \
  bash -c "! LC_ALL=C grep -q \$'[\\x01-\\x08\\x0b-\\x1f\\x7f]' '$tmp/planted.out' && grep -qF 'Contents/Resources/x␛]0;PWNED␇␛[2J␛[31mred: not in BUILD-OUTPUTS.json' '$tmp/planted.out'"
variant noterm; rm "$tmp/noterm/ideil"; run "$tmp/noterm"
ok "no terminal editor beside the app is not a difference" grep -qE "^Terminal editor +absent +ideil is not beside" "$tmp/noterm.out"

variant locked; mkdir "$tmp/locked/$R/docs/html-multi/locked"; chmod 000 "$tmp/locked/$R/docs/html-multi/locked"
run "$tmp/locked"; chmod 755 "$tmp/locked/$R/docs/html-multi/locked"
ok "a folder of the manual that cannot be read: a report with the reason, no exception" \
  bash -c "[ \"\$(cat '$tmp/locked.code')\" = 1 ] && grep -q '^This build could not be verified: .*permission denied' '$tmp/locked.out' && ! grep -q 'uncaught exception' '$tmp/locked.out'"

echo "== damaged manifests"
variant cut; python3 -I -c 'import sys; p = sys.argv[1]; d = open(p, "rb").read(); open(p, "wb").write(d[:len(d) // 2])' \
  "$tmp/cut/$R/BUILD-OUTPUTS.json"; run "$tmp/cut"
ok "a truncated BUILD-OUTPUTS.json is a clear message" says "$tmp/cut" "This build could not be verified: BUILD-OUTPUTS.json is damaged: "
variant escape
python3 -I -c 'import json, sys
p = sys.argv[1]; d = json.load(open(p))
d["files"]["../../outside"] = next(iter(d["files"].values()))
open(p, "w").write(json.dumps(d))' "$tmp/escape/$R/BUILD-OUTPUTS.json"
run "$tmp/escape"
ok "a path outside the app is refused by name" says "$tmp/escape" "it names a path that leaves the app or is malformed: \"../../outside\""
variant deep; python3 -I -c 'import sys; open(sys.argv[1], "w").write("[" * 100000 + "]" * 100000)' \
  "$tmp/deep/$R/BUILD-OUTPUTS.json"; run "$tmp/deep"
ok "a manifest nested 100,000 deep is refused" says "$tmp/deep" "nested more than 16 levels deep"
variant noinputs; rm "$tmp/noinputs/$R/BUILD-INPUTS.json"; run "$tmp/noinputs"
ok "a missing BUILD-INPUTS.json is a clear message" says "$tmp/noinputs" "BUILD-INPUTS.json is damaged: missing"

echo "== not an app"
IDEIL_CONFIG=off "$bin" --verify-build >"$tmp/dev.out" 2>&1; code=$?
ok "a development build says it has no manifests (exit 1)" bash -c "[ $code = 1 ] && grep -q 'not part of an app' '$tmp/dev.out'"

if [ "$fail" = 0 ]; then echo "verify-build: PASS"; else echo "verify-build: FAIL"; fi
exit "$fail"
