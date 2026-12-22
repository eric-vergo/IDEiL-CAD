#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# Cut a release, or assemble a bundle: the product's programs from a sealed build, the bundle's data
# from the repository's untrusted steps run in a sandbox, put together by trusted scripts only and
# verified as the very last step (docs/design/proofs-package.md, "The release in three phases").
#
#   bash scripts/release-build.sh [--log FILE] <folder> --name NAME --email EMAIL --date DATE
#        [--message TEXT] [--packages-from CHECKOUT] [--books DIR | --no-books] [--no-docs]
#        [--generator-sources LIST | --no-generator] [--phase-a-builds CHECKOUT] [--commit-only]
#   bash scripts/release-build.sh --bundle [--flavour product|test] [--out DIR] [--dmg]
#        [--no-docs] [--no-books] [--no-generator] [--phase-a-only]
#   bash scripts/release-build.sh --final-check APP|IMAGE SEALED DIGEST COMMIT MANIFEST [EDITOR]
#   bash scripts/release-build.sh --trusted-digest COMMIT
#   bash scripts/release-build.sh --selftest
#
#   --log FILE   first, before every other argument (in any form of the command): the run's whole
#              output also into FILE, which must not exist in any form (no file, link, FIFO or
#              folder; made with O_EXCL, no link followed); the exit status stays the run's
#   <folder>   must not exist or must be empty; it becomes the release checkout
#   --name, --email   the author and committer of the one commit
#   --date     its author and committer date, in a form git reads without the local time zone
#              (`2026-01-31T12:00:00+0000`, or `@<seconds> +0000`); also the build date of the identity
#   --message  the commit's message (default: `IDEiL <version>`, the version of Ideil/Core/Version.lean)
#   --packages-from   the checkout whose package folders give the pinned packages' git objects
#              (default: this checkout; scripts/sealed-build.sh packages: sources only); the
#              generator takes its packages from that checkout's generator/.lake/packages first
#   --books DIR   the built books (a copy is made; the folder itself is never written); --no-books
#              leaves the Reference out; --no-docs leaves the manual and the books out
#   --generator-sources   IDEIL_GENERATOR_SOURCES of scripts/generator-build.sh; --no-generator
#              leaves the generator out
#   --phase-a-builds CHECKOUT   seeds phase A's work tree with APFS clones of CHECKOUT's build
#              folders (.lake, manual/.lake, generator/.lake), so that the manual and the generator
#              are not built from nothing; phase A's output is untrusted data either way
#   --commit-only   stop after the commit and the release check: prints the hash and builds nothing
#   --bundle   scripts/bundle-app.sh's assembly: the same three phases on this checkout's tracked
#              files as they are (the sealed build's worktree mode), into --out (default dist, or
#              dist/test for the test flavour). Phase A works in its own copy of the checkout
#              (pa_bundle_tree: the tracked files, a git index, APFS clones of the build folders)
#              and never writes the checkout's own build folders. The test flavour takes its
#              programs from phase A's output (built in that copy): it is not covered by the
#              claim, writes no disk image, and is never written into dist/
#              itself.
#   --phase-a-only   with --bundle: phase A alone, then stop. The steps run as a bundle's do, in
#              the sandbox, in phase A's own copy of the checkout, but the copy gets no built
#              manual (manual/_out), so the whole manual step runs there: the build on the
#              cloned build folders, the generation and every check of the site, the figure
#              audit among them. Its output is taken and listed as a release's is; nothing is
#              sealed or assembled and no output folder is made (tests/build/phase_a_manual.sh)
#
# First, before any other trusted script runs (this script's own code, `trusted_base`): every file of
# scripts/trusted-base.txt in this checkout must be HEAD's (release mode), and the digest of the
# trusted base is printed (again at the end, in SEAL and in BUILD-INPUTS.json; `--trusted-digest
# COMMIT` prints a commit's without building, for the operator to compare with the reviewed one's,
# and for a reader to compare with the one the release publishes; when COMMIT is checked out, every
# trusted file of the work tree must also be the commit's, else each difference is named and it fails).
# Phase A, untrusted, before any sealed build exists: each step that builds or runs repository code
# the proofs check does not scan runs under /usr/bin/sandbox-exec with scripts/phase-a.sb (writes
# only in phase A's own tree; the sealed root, the toolchain, phase C's folder and the trusted
# scripts denied; no network; no launchd job or LaunchServices start; reads only its own tree, the
# toolchains and the system: a release works in a copy of the exported commit, a bundle in its own
# copy of the checkout, each with the generator's sources and the books copied in), with a clean
# environment and a scratch HOME: the release check, the art
# tool (`ideil-art`: the icon set, logo.png, file-icons.bin, the disk image's pictures), the manual
# (scripts/docs-build.sh and its fingerprint), the Reference (scripts/books-build.sh), the generator
# (scripts/generator-build.sh: libideil_vbp.dylib and its fonts), and for the test flavour the test
# programs. Their outputs are data files in phase A's output folder; the manual's step also copies
# the compiled files that PILean's audit of the figures reads (scripts/figure-audit.sh folders) into
# a folder beside it. When the steps have ended, no
# process may be left that carries the phase's token in its environment or has its current folder
# or program under phase A's trees (ps -E, lsof); then this script writes the phase-A manifest
# (the SHA-256 of each output file, and the normalised SHA-256 of a Mach-O file) into phase C's
# private folder and keeps its digest in memory.
# Phase B: the sealed build of the commit (scripts/sealed-build.sh build --result: the toolchain
# against scripts/toolchain-pins.txt first, then the build); its directory and seal digest come from
# the result file and are kept in memory. Nothing else runs. The version its verdict read from the
# sealed .olean (out/version.txt) must equal the literal read from Ideil/Core/Version.lean.
# Phase C, trusted scripts and system tools only (no lake, no repository program but the sealed
# product's own self-check): the proofs stage on the sealed directory (rl_proofs_stage: the
# generated files against the committed ones, the self-test, con-leche's check), the bundle
# assembled from the sealed binaries (each copy checked against SEAL) and from a private copy of
# phase A's data (checked against the phase-A manifest). With the manual, before the assembly:
# PILean's audit of the figures (`figures_stage`, docs/design/release-figure-audit.md): the sealed
# build's `pilean-audit` on the sealed build's compiled files and, for the modules that only the
# manual has, phase A's; its output compared with the commit's records, the site's manifest of figures
# and the pages. A release whose audit fails or does not run is not assembled, and no option ships
# it. Then, in the assembly, the manual's Proved Properties chapter
# (phase A's chapter folder removed, every page written from the verdict by proved-pages.py
# install), the identity stamped (never into the chapter), PILean's lead and text for a label that
# the audit gave written into the own page of each figure with a theorem (release-data.py
# mark-audited), the terminal editor with the worker's
# relative links into the bundle beside it (scripts/build-manifest.py beside), product-check.sh
# static (from scripts/c-symbols.txt), the output manifest, the signature; `ideil --verify-build`
# on a copy of the bundle in a scratch folder under the sandbox (it cannot write the artifacts);
# then the final verification, the last step that touches the artifacts: `sealed-build.sh verify`
# against the seal digest kept in memory, every Mach-O file of the bundle and the editor beside it
# against SEAL's normalised digest (the generator against the phase-A manifest's; any other Mach-O
# file is a fault), the copied data against the phase-A manifest, BUILD-OUTPUTS.json against the
# bundle, every file of the chapter against the pages the verdict gives (proved-pages.py same), the
# manual's figures against the kept output of the audit (release-data.py figures --pilean); the
# disk image built (scripts/dmg-build.sh with the checked picture), attached read-only
# and checked the same way; only then the image's SHA-256 is printed. In release mode the chapter
# is also checked with the reader's own command, as the chapter's first page gives it (from the
# release checkout: proved-pages.py same on the bundle's manual with manual/proved-chapter.json
# --origin release --tree TREE).
# Release mode before the phases: scripts/tree-export.py writes this checkout's HEAD into <folder>
# (attribute-free), one commit of exactly those files with the given name, e-mail, date and
# message and no setting of the machine (the same export and values give the same hash anywhere),
# the trusted scripts this run uses must equal the commit's, the pinned package folders sources
# only from their git objects. It never pushes, adds no remote, publishes nothing, installs nothing
# and never opens the app.
# --final-check: the final verification again, on a bundle or a disk image (attached read-only)
# that a release made, run from the release's checkout (`checkout_is`: COMMIT checked out, every
# file of the trusted base and manual/proved-chapter.json as the commit has them): SEALED's manifest has
# DIGEST and says PASS for COMMIT, every program is the checked one, the copied data are as the
# phase-A MANIFEST lists, and the chapter is the verdict's for COMMIT's source tree. The release
# keeps that manifest in its logs folder (<logs>/phase-a.manifest) and beside it the audit's output
# (<logs>/figure-audit.txt, whose digest the bundle's BUILD-INPUTS.json holds), prints the whole command at its
# end, and runs it itself on the image and on the bundle after its clean-up.
# --selftest: the checks of this script on scratch files (the normalised comparison across a
# re-signature, the Mach-O inventory, the sandbox's denials (writes, reads, services, signals,
# programs, every setuid program of the system), a step's scratch folder (in its TMPDIR; none from
# a template that names /tmp, and no script that a release runs has such a template), the phase-A
# exit check, the clean-up raced by a sandboxed process, the bounded removal and the result file);
# no build. The manual's step itself runs in the sandbox in tests/build/phase_a_manual.sh.
# Exit status: 0 done, 1 a step failed, 2 usage or a folder that is not empty.
# Shell, not Lean: it runs git, the sandbox, the sealed build, codesign and hdiutil around a
# checkout that has no build yet.
set -u
# A clean environment for the whole run (as scripts/sealed-build.sh): only the listed variables
# pass, PATH is the system's. With `--log FILE` first, the run's whole output (standard output and
# standard error) also goes into FILE, a new file made exclusively (anything that exists at that
# path, a symbolic link, a FIFO or a folder among them, is refused and not opened), and the exit
# status is the run's own, not that of the copy.
# clean_start ARGS...: this script again, in place of the calling shell, with the clean environment.
clean_start() {
  exec /usr/bin/env -i IDEIL_RELEASE_CLEAN=1 PATH=/usr/bin:/bin:/usr/sbin:/sbin LANG=C LC_ALL=C \
    LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}" IDEIL_BOOKS_DIR="${IDEIL_BOOKS_DIR:-}" \
    IDEIL_GENERATOR_SOURCES="${IDEIL_GENERATOR_SOURCES:-}" IDEIL_SEALED_ROOT="${IDEIL_SEALED_ROOT:-}" \
    IDEIL_SIGN="${CODESIGN_IDENTITY:-${IDEIL_SIGN_IDENTITY:--}}" \
    IDEIL_REAL_HOME="$(/usr/bin/dscl . -read "/Users/$(/usr/bin/id -un)" NFSHomeDirectory | /usr/bin/awk '{ print $2 }')" \
    /bin/bash "$0" "$@"
}
if [ -z "${IDEIL_RELEASE_CLEAN:-}" ]; then
  if [ "${1:-}" = --log ]; then
    [ $# -ge 2 ] && [ -n "$2" ] || { echo "release-build: --log needs a file" >&2; exit 2; }
    log="$2"; shift 2
    # a new file, made with O_EXCL and O_NOFOLLOW: nothing that exists is taken or opened (a file, a
    # symbolic link, dangling or not, a FIFO, a folder) and no link is followed; tee then appends to it
    # (python3 with the clean environment of the run: the system's python3 starts through the
    # developer tools, and a DEVELOPER_DIR or SDKROOT of the caller, which the run does not take,
    # must not stop it; a python3 that does not start is said as that, not as a fault of the file)
    /usr/bin/env -i PATH=/usr/bin:/bin:/usr/sbin:/sbin LANG=C LC_ALL=C /usr/bin/python3 -I -S - "$log" 2>/dev/null <<'PY'
import os, sys
try:
    os.close(os.open(sys.argv[1], os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644))
except OSError:
    sys.exit(3)
PY
    case $? in
      0) ;;
      3) echo "release-build: $log exists or cannot be made (--log takes a new file)" >&2; exit 2 ;;
      *) echo "release-build: /usr/bin/python3 does not start (it needs the Command Line Tools or Xcode; \`/usr/bin/xcrun -f python3\` shows what it finds); no log file was made" >&2; exit 2 ;;
    esac
    clean_start "$@" 2>&1 | /usr/bin/tee -a "$log"
    exit "${PIPESTATUS[0]}"
  fi
  clean_start "$@"
fi
here="$(cd "$(/usr/bin/dirname "${BASH_SOURCE[0]}")" && pwd -P)"; root="$(cd "$here/.." && pwd -P)"
PY=(/usr/bin/python3 -I -S)
RD=("${PY[@]}" "$here/release-data.py"); PP=("${PY[@]}" "$here/proved-pages.py")

# trusted_base MODE REPO REV: the trusted base of REPO's commit REV (scripts/trusted-base.txt as REV
# has it: its files, and each listed folder's files, from their blobs) and its digest, printed as
# `<sha256> <files> <commit>`. The digest is the SHA-256 of `ideil-trusted-base/1`, then for each line of the
# list, in its order, the line and, for each file it names (sorted by path), the path, its size and
# its bytes, so a change of any trusted file, of the list or of its order changes it. git runs with an
# empty environment but for its fixed settings, no replace objects and no grafts, so no ref, file or
# variable of the checkout or the caller puts other bytes in place of a blob. With MODE
# `check`, each of these files in REPO's work tree (the invoking checkout) must also be byte-equal to
# its blob, else each difference is printed and the status is 1. This is the entry script's own
# code (inline Python, run before any other trusted script), so the comparison does not rest on a
# copy of a script it compares.
trusted_base() {
  "${PY[@]}" - "$@" <<'PY'
import hashlib, os, subprocess, sys
mode, repo, rev = sys.argv[1:4]
def out(args, data=None):
    r = subprocess.run(["/usr/bin/env", "-i", "PATH=/usr/bin:/bin", "GIT_CONFIG_GLOBAL=/dev/null",
                        "GIT_CONFIG_NOSYSTEM=1", "GIT_NO_LAZY_FETCH=1", "GIT_LITERAL_PATHSPECS=1",
                        "GIT_NO_REPLACE_OBJECTS=1", "GIT_GRAFT_FILE=/dev/null", "/usr/bin/git", "-C", repo,
                        "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false",
                        "-c", "advice.graftFileDeprecated=false", *args],
                       input=data, capture_output=True)
    if r.returncode != 0:
        sys.exit(f"trusted base: git {' '.join(args[:2])}: {r.stderr.decode(errors='replace').strip()}")
    return r.stdout
commit = out(["rev-parse", "--verify", "--end-of-options", rev + "^{commit}"]).decode().strip()
listing = out(["cat-file", "blob", commit + ":scripts/trusted-base.txt"])
entries = [l for l in listing.decode("utf-8").split("\n") if l and not l.startswith("#")]
tree = {}
for rec in out(["ls-tree", "-r", "-z", "--full-tree", commit]).split(b"\0"):
    if rec:
        meta, path = rec.split(b"\t", 1)
        kind, sha = meta.split(b" ")[1:3]
        tree[path.decode("utf-8")] = (kind.decode(), sha.decode())
h = hashlib.sha256(b"ideil-trusted-base/1\n")
probs, n = [], 0
for e in entries:
    files = sorted((p for p in tree if p == e or (e.endswith("/") and p.startswith(e))), key=str.encode)
    if not files:
        probs.append(f"{e}: listed in scripts/trusted-base.txt, not in the commit")
    h.update(e.encode() + b"\n")
    for p in files:
        kind, sha = tree[p]
        if kind != "blob":
            probs.append(f"{p}: not a file in the commit")
            continue
        data = out(["cat-file", "blob", sha])
        h.update(p.encode() + b"\0" + str(len(data)).encode() + b"\0" + data)
        n += 1
        if mode == "check":
            try:
                fd = os.open(os.path.join(repo, p), os.O_RDONLY | os.O_NOFOLLOW)
                with os.fdopen(fd, "rb") as f:
                    disk = f.read()
            except OSError as err:
                disk = None
                probs.append(f"{p}: {err.strerror} in this checkout")
            if disk is not None and disk != data:
                probs.append(f"{p}: this checkout's file differs from the commit's")
for p in probs:
    print(f"trusted base: {p}", file=sys.stderr)
print(f"{h.hexdigest()} {n} {commit}")
sys.exit(1 if probs else 0)
PY
}

# usage: print the header's usage lines on stderr and exit 2.
usage() { /usr/bin/sed -n '8,15p' "$0" >&2; exit 2; }
# fail <message...>: print `release-build: FAIL (<message>)` and exit 1.
fail() { echo "release-build: FAIL ($*)"; exit 1; }
# step <text>: print the heading of a step.
step() { echo "== release-build: $*"; }
# clean_git <args...>: git in the release checkout with no setting of the machine: no global or system
# configuration, no replace objects or grafts, no hooks, no signature, no conversion of line endings,
# and no automatic garbage collection (which runs in the background and repacks the objects while the
# release copies them).
clean_git() {
  GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_ATTR_NOSYSTEM=1 GIT_NO_REPLACE_OBJECTS=1 \
    GIT_GRAFT_FILE=/dev/null /usr/bin/git -C "$dest" -c advice.graftFileDeprecated=false \
    -c core.hooksPath=/dev/null -c commit.gpgsign=false -c core.autocrlf=false -c core.fileMode=true \
    -c core.symlinks=true -c core.precomposeUnicode=false -c core.quotepath=off -c core.fsmonitor=false \
    -c gc.auto=0 -c maintenance.auto=false "$@"
}
# size_hash <file>: print `<bytes> bytes, sha256 <hash>` of a file.
size_hash() { echo "$(/usr/bin/stat -f %z "$1") bytes, sha256 $(sha "$1")"; }
# sha <file>: its SHA-256.
sha() { /usr/bin/shasum -a 256 "$1" | /usr/bin/cut -d' ' -f1; }
# normal <file>: its normalised SHA-256 (scripts/build-manifest.py normal: a Mach-O file's signature
# cut off, the identity slot reset), the same before and after stamping and signing.
normal() { "${PY[@]}" "$here/build-manifest.py" normal "$1"; }
# The scripts phase B and C run (the tool check of the self-test reads them).
phase_c_scripts=(release-build.sh release-lib.sh identity.sh dmg-build.sh release-tree.sh sealed-build.sh
  product-check.sh proofs-check.sh build-manifest.py release-data.py proved-pages.py tree-export.py dmg-layout.py
  dmg-layout-read.py cad-delivery.py)
# The scripts phase A's steps run (untrusted, in the sandbox): each takes its scratch files from
# TMPDIR, which is in phase A's tree (the self-test reads them for a template that names /tmp).
# They are named without their `.sh`: this script runs them in the sandboxed steps only.
phase_a_scripts=(release-check env home-isolate docs-build figure-audit docs-coverage docs-reference
  books-build generator-build)
# The mach services that phase A must not reach (scripts/phase-a.sb denies every service it does
# not list; the self-test asks the sandbox for each of these and requires a refusal).
sandbox_denied_services=(com.apple.cfprefsd.agent com.apple.cfprefsd.daemon com.apple.pasteboard.1
  com.apple.securityd com.apple.secd com.apple.SecurityServer com.apple.sharedfilelistd
  com.apple.backgroundtaskmanagementagent com.apple.backgroundtaskmanagement.agent com.apple.tccd
  com.apple.tccd.system com.apple.coreservices.launchservicesd com.apple.coreservices.quarantine-resolver
  com.apple.distributed_notifications@1v3 com.apple.distributed_notifications@Uv3 com.apple.lsd.mapdb
  com.apple.window_proxies com.apple.windowserver.active com.apple.audio.coreaudiod
  com.apple.system.notification_center)
# seal_line KIND PATH: the digest SEAL lists for PATH on its KIND lines (file or normal).
seal_line() { /usr/bin/awk -v k="$1" -v f="$2" '$1 == k && $3 == f { print $2 }' "$sealed/SEAL"; }

# pa_run NAME SCRIPT: one step of phase A: SCRIPT run by /bin/bash in phase A's work tree under the
# sandbox, with a clean environment (HOME, TMPDIR and the output folder in phase A's tree, the
# phase's token), its output in the step's log; the log's tail shown (prefixed) on a failure.
# `xcrun_db` names the file in which xcrun keeps the tools that it found. The system's git, python3
# and cc ask xcrun at every start, and its own place, the account's temporary folder, is closed to a
# step: without the variable each start would run xcodebuild to look the tool up again.
pa_run() {
  local name="$1" script="$2" rc t
  t=$(/bin/date +%s)
  echo "-- phase A: $name"
  (cd "$work" && rl_sandboxed "$here/phase-a.sb" "$A" "$pa_builds" "$pa_reads" "$sealroot" "$tc" "$C" "$here" -- \
    /usr/bin/env -i HOME="$A/home" CFFIXED_USER_HOME="$A/home" TMPDIR="$A/tmp/" xcrun_db="$A/tmp/xcrun_db" \
      PATH=/usr/bin:/bin:/usr/sbin:/sbin LANG=C LC_ALL=C IDEIL_REAL_HOME="$IDEIL_REAL_HOME" \
      ELAN_HOME="$IDEIL_REAL_HOME/.elan" LEAN_NUM_THREADS="$LEAN_NUM_THREADS" GIT_ALLOW_PROTOCOL=file \
      GIT_NO_LAZY_FETCH=1 IDEIL_PHASE_A="$token" OUT="$A/out" VERSION="$version" \
      IDEIL_BOOKS_DIR="$books_dir" IDEIL_GENERATOR_SOURCES="$gensrc" \
      /bin/bash -c "$script") >"$R/logs/a-$name.log" 2>&1; rc=$?
  if [ $rc = 0 ]; then echo "   ($(( $(/bin/date +%s) - t )) s)"
  else /usr/bin/tail -n 30 "$R/logs/a-$name.log" | /usr/bin/sed 's/^/   | /'; echo "   phase A step $name failed; log $R/logs/a-$name.log"; fi
  return $rc
}

# pa_bundle_tree ROOT WORK: phase A's own copy of the checkout ROOT for a bundle (`--bundle`), so
# that its steps run, like a release's, in a tree that is theirs to write: WORK gets ROOT's
# tracked files as they are on disk (scripts/tree-export.py --worktree: the files the sealed build
# of the bundle exports too), a git index of them (the manual's build lists the tracked files), and
# APFS clones of ROOT's build folders (.lake, manual/.lake, manual/_out, proofs/.lake,
# generator/.lake), so the steps build on what ROOT built (with --phase-a-only, manual/_out is left
# out, so the manual's step builds the site itself). A site found built is not built again, so the
# manual's checks then import the modules of the packages manual/lakefile.lean requires by path
# from those packages' build folders as ROOT has them (.lake, proofs/.lake); the manual's step
# builds those modules first (scripts/docs-build.sh, figure_statements). A build folder ROOT lacks
# (or holds as a link) is named and not copied. Nothing of ROOT is written, and phase A reads
# nothing of it.
# (Bash 3.2 writes a here-document into the first of /var/tmp, /tmp and /usr/tmp it can write, and
# else into its current folder; under phase A's profile that is the current folder, and the steps
# change into their tree's top folder themselves, so that folder must be phase A's own.)
pa_bundle_tree() {
  local src="$1" w="$2" d
  local -a built=(.lake manual/.lake manual/_out proofs/.lake generator/.lake)
  [ "${pa_only:-0}" = 0 ] || built=(.lake manual/.lake proofs/.lake generator/.lake)
  /usr/bin/python3 -I -S "$here/tree-export.py" export --repo "$src" --dest "$w" --worktree . >/dev/null || return 1
  (cd "$w" && /usr/bin/env -i PATH=/usr/bin:/bin HOME="$w" GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 \
    GIT_NO_REPLACE_OBJECTS=1 /usr/bin/git -c core.hooksPath=/dev/null init -q --template= \
    && /usr/bin/env -i PATH=/usr/bin:/bin HOME="$w" GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 \
    GIT_NO_REPLACE_OBJECTS=1 /usr/bin/git -c core.hooksPath=/dev/null add -A) || return 1
  for d in "${built[@]}"; do
    if [ ! -d "$src/$d" ] || [ -L "$src/$d" ]; then
      echo "   phase A's copy: $d: not built in $src (not a folder); the steps that read it build it"; continue
    fi
    /bin/mkdir -p "$(/usr/bin/dirname "$w/$d")" && /bin/cp -c -R "$src/$d" "$w/$d" || return 1
  done
}

# pa_bundle_setup ROOT: phase A's places for a bundle of the checkout ROOT: it works in its own copy
# (pa_bundle_tree into $A/work), with the generator's sources (IDEIL_GENERATOR_SOURCES) and the books
# ($books_src, unless --no-books) copied into its tree, as a release does; it writes and reads only
# that tree (work, pa_builds, pa_reads, books_dir and gensrc are set), so ROOT is neither written nor
# read by phase A.
pa_bundle_setup() {
  local g i=0 gl
  work="$A/work"; pa_builds="$A"; books_dir="$A/books"; pa_reads="$A"; gensrc=""
  pa_bundle_tree "$1" "$work" || return 1
  IFS=: read -r -a gl <<<"${IDEIL_GENERATOR_SOURCES:-}"
  for g in ${gl[@]+"${gl[@]}"}; do
    [ -d "$g" ] || continue
    /bin/cp -c -R "$g" "$A/gensrc.$i" || return 1
    gensrc="${gensrc:+$gensrc:}$A/gensrc.$i"; i=$((i + 1))
  done
  if [ "$nobooks" = 0 ] && [ -d "$books_src" ]; then
    /bin/cp -c -R "$books_src" "$books_dir" || return 1
  fi
}

# take SRC DEST: one program into the bundle: for the product, from the sealed directory, DEST
# then has the digest SEAL lists for SRC; for the test flavour, from phase A's test build.
take() {
  /bin/rm -f "$2"
  if [ "$flavour" = product ]; then
    /bin/cp "$sealed/src/$1" "$2" && /bin/chmod u+w "$2" || return 1
    [ "$(sha "$2")" = "$(seal_line file "$1")" ] || { echo "release-build: $2 is not the sealed $1"; return 1; }
  else
    /bin/cp "$data/test-build/$1" "$2" && /bin/chmod u+w "$2"
  fi
}

# take_libs RES FW: the libraries that come with the app (lakefile.lean's lean-libs) into the bundle:
# the list and every compiled module of the build's .lake/build/lean-libs into RES, and each plugin
# that the list names (scripts/release-data.py lean-libs) from .lake/build/cad-final into FW, every file by
# `take`; the plugins' build files are left in lean_lib_files for the final verification.
take_libs() {
  local base=.lake/build/lean-libs src="$data/test-build" f plugs p
  [ "$flavour" = product ] && src="$sealed/src"
  /bin/mkdir -p "$1" && take "$base/libraries.txt" "$1/libraries.txt" || return 1
  while IFS= read -r -d '' f; do
    /bin/mkdir -p "$1/$(/usr/bin/dirname "${f#"$base"/}")" && take "$f" "$1/${f#"$base"/}" || return 1
  done < <(cd "$src" && /usr/bin/find "$base" -type f -name '*.olean' -print0)
  plugs="$("${RD[@]}" lean-libs "$1/libraries.txt")" || { printf '%s\n' "$plugs"; return 1; }
  lean_lib_files=()
  for p in $plugs; do
    take ".lake/build/cad-final/$p" "$2/$p" || return 1
    lean_lib_files+=(".lake/build/cad-final/$p")
  done
}

# The programs of the bundle and the sealed file each is (Mach-O files compared with SEAL).
bundle_programs=("Contents/MacOS/IDEiL=.lake/build/bin/ideil-gui-product"
  "Contents/MacOS/cad-entry=.lake/build/bin/cad-entry"
  "Contents/MacOS/cad-measure=.lake/build/bin/cad-measure"
  "Contents/MacOS/ideil-engine=.lake/build/bin/ideil-engine"
  "Contents/MacOS/ideil-engine-rt=.lake/build/bin/ideil-engine-rt"
  "Contents/Frameworks/libideil_engine.dylib=.lake/build/lib/libideil_engine.dylib")

# final_check APP [EDITOR]: the comparison of the final verification on a bundle (the built one or
# the one inside the attached image): scripts/release-data.py final (every Mach-O file against
# SEAL's normalised digest, the generator against the phase-A manifest's, any other Mach-O file a
# fault, each program's signature flags and entitlements as SIGNING states, the data copied
# unchanged from phase A, no symbolic link), the bundle against its BUILD-OUTPUTS.json, and with
# the manual every file of its Proved Properties chapter against the pages the verdict gives
# (scripts/proved-pages.py same: none missing, extra, different or a link); prints one line and
# returns 1 on a problem.
final_check() {
  local p rc runtime
  runtime="$(/usr/bin/awk '$1 == "toolchain" { print $3 }' "$sealed/SEAL")"
  "${PY[@]}" "$here/cad-delivery.py" installed product "$runtime" --app "$1" \
    --reference "$sealed/src/.lake/build/cad-inventory.json" ${2:+--terminal "$2"} || return 1
  p="$("${RD[@]}" final "$1" --seal "$sealed/SEAL" --manifest "$C/phase-a.manifest" --sign "$sign" ${2:+--editor "$2"})"; rc=$?
  if [ $rc != 0 ] || [ -n "$p" ]; then printf '%s\n' "$p" | /usr/bin/sed 's/^/   FAIL: /'; return 1; fi
  "${PY[@]}" "$here/build-manifest.py" check "$1" --current ${2:+--extra "ideil=$2"} | /usr/bin/sed 's/^/   /'
  [ "${PIPESTATUS[0]}" = 0 ] || return 1
  if [ -d "$1/Contents/Resources/docs/html-multi" ]; then
    "${PP[@]}" same "$1/Contents/Resources/docs/html-multi" "$sealed/out/proved-chapter.json" --origin "$origin" \
      ${ptree[@]+"${ptree[@]}"} | /usr/bin/sed 's/^/   /'
    [ "${PIPESTATUS[0]}" = 0 ] || return 1
    if [ "$origin" = release ]; then
      # the reader's check, exactly as the chapter's first page gives it, from the release checkout
      (cd "$ck" && /usr/bin/python3 -I -S scripts/proved-pages.py same "$1/Contents/Resources/docs/html-multi" \
        manual/proved-chapter.json --origin release --tree "$tree") | /usr/bin/sed 's/^/   the reader check: /'
      [ "${PIPESTATUS[0]}" = 0 ] || return 1
    fi
  fi
  if [ -d "$1/Contents/Resources/docs/html-multi" ]; then
    figures_same "$1/Contents/Resources" | /usr/bin/sed 's/^/   /'
    [ "${PIPESTATUS[0]}" = 0 ] || return 1
  fi
  echo "   every program as SEAL lists it (normalised) and signed as SIGNING states, the data as the phase-A manifest lists it"
}

# audit_args SITE: the arguments of release-data.py figures and mark-audited for the manual at SITE, in
# fargs: the audit's output kept in phase C's private folder, the identity that SEAL records, the
# records of the release checkout and the PILean that its manifests pin. An audit that the release
# takes ended with 0 and wrote nothing to its standard error (figures_stage requires it).
audit_args() {
  local id rev
  id="$(/usr/bin/awk '$1 == "audit-identity" { print $2 }' "$sealed/SEAL")"
  rev="$("${RD[@]}" figure-pins "$ck/lake-manifest.json" "$ck/manual/lake-manifest.json")" || { echo "$rev"; return 1; }
  : >"$C/no-errors" || return 1
  fargs=("$C/figure-audit.txt" --exit 0 --stderr "$C/no-errors" --identity "$id" --record "$ck/manual/figure-audit.txt"
    --statements "$ck/manual/figure-statements.txt" --site "$1" --pilean "$rev")
}

# figures_same RESOURCES: the manual's figures in the bundle's folder RESOURCES against the audit's
# output that the release kept: its digest is the one BUILD-INPUTS.json holds, and every label is
# the audit's, under PILean's lead for a label that the release's audit gave.
figures_same() {
  local want
  want="$(/usr/bin/awk -F'"' '$2 == "figure_audit_sha256" { print $4 }' "$1/BUILD-INPUTS.json")"
  [ -f "$C/figure-audit.txt" ] && [ -n "$want" ] && [ "$(sha "$C/figure-audit.txt")" = "$want" ] \
    || { echo "FAIL: the kept output of the figures' audit is not the one that BUILD-INPUTS.json names"; return 1; }
  audit_args "$1/docs/html-multi" && "${RD[@]}" figures "${fargs[@]}"
}

# figures_stage: PILean's audit of the manual's figures, in phase C (docs/design/release-figure-audit.md):
# the folders of compiled files (release-data.py audit-libs: the sealed build's, and phase A's for the
# modules that the sealed build did not compile), the sealed audit program on them and on the site's
# manifest of figures, and the comparison of its output with the commit's records and phase A's pages.
# The output goes into phase C's private folder and the logs; audit_sum gets its digest. Any other
# end than a pass fails the release, with the last line of the comparison.
figures_stage() {
  local w="$C/audit" d line out rc site="$data/html-multi" libs=()
  audit_args "$site" || fail "figures: the pins of PILean: ${rev:-}"
  out="$("${RD[@]}" audit-libs "$sealed" "$w/a" "$w/a.manifest" "$w/libs" "$w/libs.manifest")"; rc=$?
  while IFS= read -r line; do
    case "$line" in "lib "*) libs+=("$w/libs/${line#lib }") ;; *) echo "   $line" ;; esac
  done <<<"$out"
  [ $rc = 0 ] && [ "${#libs[@]}" -gt 0 ] || fail "figures: the folders for the audit"
  d="$site/-verso-data/pilean-figures/manifest.json"
  "${RD[@]}" figure-modules "$d" >"$w/modules" || fail "figures: the site's manifest of figures"
  /bin/bash "$ck/scripts/sealed-build.sh" figure-audit "$sealed" "$w" "$d" "$w/modules" "${libs[@]}" || fail "figures: the audit did not start"
  rc="$(/bin/cat "$w/audit.exit")"
  /bin/cp "$w/audit.txt" "$C/figure-audit.txt" && /bin/cp "$w/audit.txt" "$R/logs/figure-audit.txt" || fail "the copy of the audit's output"
  audit_sum="$(sha "$C/figure-audit.txt")"
  echo "   figures: the audit ran in this build: pilean-audit ${fargs[6]} of PILean ${fargs[14]} (sealed file $(seal_line file .lake/packages/pilean/.lake/build/bin/pilean-audit)); a self-check with the PILean that this commit pins: the publisher's check, not a reader's"
  # the pages as phase A's build wrote them: the same comparison without the lead of the audit
  out="$("${RD[@]}" figures "$w/audit.txt" --exit "$rc" --stderr "$w/audit.err" "${fargs[@]:5:8}")"; rc=$?
  printf '%s\n' "$out" | /usr/bin/sed 's/^/   /'
  echo "   figures: the audit's output: $R/logs/figure-audit.txt $audit_sum"
  [ $rc = 0 ] || fail "$(printf '%s\n' "$out" | /usr/bin/tail -n 1)"
  "${RD[@]}" remove "$C" audit | /usr/bin/sed 's/^/   /'
}

# finish: the EXIT trap: removes the big trees of the work folder by its own rule (the folder
# directly under the account's temporary folder, its name, its marker, no link followed): phase A's
# tree, the private copy and the self-check's copy, each by scripts/release-data.py remove (through
# folder descriptors: no link followed, no other device entered, modes and user flags changed only
# through the folder's own descriptor), so a process of phase A that is still running cannot turn
# the clean-up into a change outside the work folder; a tree that cannot be removed is named and
# left. The logs stay and are named.
finish() {
  local tmp; tmp="$(rl_user_tmp)"
  [ -z "${finished:-}" ] || return 0
  finished=1
  [ "${R%/*}" = "$tmp" ] && [[ "${R##*/}" =~ ^ideil-release\.[A-Za-z0-9]{6}$ ]] && [ -d "$R" ] && [ ! -L "$R" ] \
    && [ -f "$R/.sealed-build" ] || return 0
  "${RD[@]}" remove "$R" a | /usr/bin/sed 's/^/release-build: clean-up: /'
  "${RD[@]}" remove "$R/c" data | /usr/bin/sed 's/^/release-build: clean-up: /'
  [ ! -e "$R/c/audit" ] || "${RD[@]}" remove "$R/c" audit | /usr/bin/sed 's/^/release-build: clean-up: /'
  "${RD[@]}" remove "$R" v | /usr/bin/sed 's/^/release-build: clean-up: /'
}

# sign_one FILE BUNDLE-PATH: the signature with $sign: for the product, an executable with the
# hardened runtime and the entitlements scripts/release-data.py SIGNING states (written by it), a
# library plainly; the test flavour as the suites run it (they load the Apple Event guard into a test
# instance through DYLD_INSERT_LIBRARIES).
sign_one() {
  local o=()
  if [ "$2" = Contents/MacOS/cad-entry ]; then o=(--identifier io.github.eric-vergo.ideil-cad.cad-entry); fi
  if [ "$flavour" = product ] && [ "${2##*.}" != dylib ]; then
    o+=(--options runtime)
    "${RD[@]}" entitlements "$2" "$C/ents.$$" && o+=(--entitlements "$C/ents.$$") || return 1
  fi
  /usr/bin/codesign --force --sign "$sign" ${o[@]+"${o[@]}"} "$1"; local rc=$?
  /bin/rm -f "$C/ents.$$"; return $rc
}

# selftest: see the header.
selftest() {
  local T bad=0 f out off
  T="$(rl_private_dir "$(rl_user_tmp)" ideil-release-selftest)" || return 1
  # the other trusted checkers' own plants (release-data.py: phase A's tree, the manifest, the
  # rewriting of listed pages, the repository's strings, Info.plist, the signature policy, the tool
  # check; proved-pages.py: the manual against the verdict; build-manifest.py: the normalisation)
  for t in release-data.py proved-pages.py build-manifest.py; do
    "${PY[@]}" "$here/$t" selftest >"$T/$t.log" 2>&1 || { /usr/bin/sed 's/^/  | /' "$T/$t.log"; echo "selftest: $t selftest failed"; bad=1; }
  done
  # every phase-C script names each system tool by its absolute path, and each is on the list
  out="$("${RD[@]}" tools "$here/trusted-base.txt" "${phase_c_scripts[@]/#/$here/}")" \
    || { printf 'selftest: %s\n' "$out"; bad=1; }
  # and the reader's script that fetches the packages, alone (its functions are not taken for
  # commands of the other scripts); it is the one script whose git may fetch
  out="$("${RD[@]}" tools "$here/trusted-base.txt" "$here/fetch-packages.sh")" \
    || { printf 'selftest: %s\n' "$out"; bad=1; }
  # the normalised digest: a re-signature alone keeps it, a changed byte of code does not
  printf 'int main(void) { return 0; }\n' >"$T/prog.c"
  /usr/bin/cc -o "$T/prog" "$T/prog.c" || { echo "selftest: no C compiler"; return 1; }
  f="$(normal "$T/prog")"
  /usr/bin/codesign --force --sign - --identifier other.name "$T/prog" 2>/dev/null
  [ "$(/usr/bin/codesign -dv "$T/prog" 2>&1 | /usr/bin/grep -c 'Identifier=other.name')" = 1 ] && [ "$(normal "$T/prog")" = "$f" ] || { echo "selftest: a re-signature changed the normalised digest"; bad=1; }
  # the final comparison on a bundle: the GUI signed as SIGNING states passes; re-signed with an
  # extra entitlement, without the hardened runtime, or with bytes after its signature, it fails
  /bin/mkdir -p "$T/app/Contents/MacOS" "$T/app/Contents/Resources/lean-libs" "$T/fc"
  printf '{"dirs": [], "files": {}, "schema": "ideil-phase-a/2"}\n' >"$T/fc/phase-a.manifest"
  # the libraries that come with the app: an empty list, as the sealed build lists it
  : >"$T/app/Contents/Resources/lean-libs/libraries.txt"
  echo "file $(sha "$T/app/Contents/Resources/lean-libs/libraries.txt")  .lake/build/lean-libs/libraries.txt" >"$T/fc/SEAL"
  for p in "${bundle_programs[@]}"; do
    /bin/mkdir -p "$T/app/$(/usr/bin/dirname "${p%%=*}")" && /bin/cp "$T/prog" "$T/app/${p%%=*}"
    echo "normal $f  ${p#*=}" >>"$T/fc/SEAL"
  done
  sealed="$T/fc"; C="$T/fc"; sign=-; flavour=product; app="$T/app"
  for p in "${bundle_programs[@]}"; do sign_one "$T/app/${p%%=*}" "${p%%=*}" || bad=1; done
  echo "file $(sha "$T/app/Contents/MacOS/cad-measure")  .lake/build/bin/cad-measure" >>"$T/fc/SEAL"
  out="$("${RD[@]}" final "$T/app" --seal "$T/fc/SEAL" --manifest "$T/fc/phase-a.manifest" --sign -)" \
    || { printf 'selftest: an honest bundle failed the final comparison: %s\n' "$out"; bad=1; }
  printf '<?xml version="1.0" encoding="UTF-8"?><plist version="1.0"><dict><key>com.apple.security.get-task-allow</key><true/></dict></plist>\n' >"$T/extra.plist"
  /bin/cp "$T/app/Contents/MacOS/IDEiL" "$T/IDEiL.keep"
  /usr/bin/codesign --force --sign - --options runtime --entitlements "$T/extra.plist" "$T/app/Contents/MacOS/IDEiL" 2>/dev/null
  out="$("${RD[@]}" final "$T/app" --seal "$T/fc/SEAL" --manifest "$T/fc/phase-a.manifest" --sign -)" \
    && { echo "selftest: a program re-signed with an extra entitlement passed the final comparison"; bad=1; }
  case "$out" in *"Contents/MacOS/IDEiL: signed with the entitlements"*) ;; *) echo "selftest: the extra entitlement was not named: $out"; bad=1 ;; esac
  /usr/bin/codesign --force --sign - "$T/app/Contents/MacOS/IDEiL" 2>/dev/null
  out="$("${RD[@]}" final "$T/app" --seal "$T/fc/SEAL" --manifest "$T/fc/phase-a.manifest" --sign -)" \
    && { echo "selftest: a program signed without the hardened runtime passed the final comparison"; bad=1; }
  /bin/cp "$T/IDEiL.keep" "$T/app/Contents/MacOS/IDEiL" && printf 'appended' >>"$T/app/Contents/MacOS/IDEiL"
  out="$("${RD[@]}" final "$T/app" --seal "$T/fc/SEAL" --manifest "$T/fc/phase-a.manifest" --sign -)" \
    && { echo "selftest: bytes after a program's signature passed the final comparison"; bad=1; }
  /bin/cp "$T/IDEiL.keep" "$T/app/Contents/MacOS/IDEiL"
  # a changed byte of code changes the normalised digest and fails the comparison
  off="$(/usr/bin/otool -l "$T/prog" | /usr/bin/awk '/sectname __text/ { f = 1 } f && $1 == "offset" { print $2; exit }')"
  "${PY[@]}" -c 'import sys; p = sys.argv[1]; d = bytearray(open(p, "rb").read()); d[int(sys.argv[2])] ^= 1; open(p, "wb").write(d)' "$T/prog" "$off"
  [ "$(normal "$T/prog")" != "$f" ] || { echo "selftest: a changed byte of code kept the normalised digest"; bad=1; }
  /bin/cp "$T/prog" "$T/app/Contents/MacOS/IDEiL" && sign_one "$T/app/Contents/MacOS/IDEiL" Contents/MacOS/IDEiL
  out="$("${RD[@]}" final "$T/app" --seal "$T/fc/SEAL" --manifest "$T/fc/phase-a.manifest" --sign -)"
  case "$out" in *"Contents/MacOS/IDEiL: not the checked program"*) ;;
    *) echo "selftest: a program that is not the sealed one was not found: $out"; bad=1 ;; esac
  # the Mach-O inventory: a program among the data is named
  /bin/cp /bin/echo "$T/app/Contents/Resources/ideil-gui-product"
  out="$("${RD[@]}" final "$T/app" --seal "$T/fc/SEAL" --manifest "$T/fc/phase-a.manifest" --sign -)"
  case "$out" in *"Contents/Resources/ideil-gui-product: a Mach-O file the bundle may not hold"*) ;;
    *) echo "selftest: a program among the data was not found"; bad=1 ;; esac
  # the sandbox: a write outside the output folder and one into the sealed root are denied
  /bin/mkdir -p "$T/a/out" "$T/sealroot" "$T/c" "$T/victim"
  rl_sandboxed "$here/phase-a.sb" "$T/a" "$T/a" "$T/a" "$T/sealroot" "$T/tc" "$T/c" "$here" -- /bin/sh -c \
    "echo x >'$T/a/out/ok'; (echo x >'$T/victim/x') 2>/dev/null; (echo x >'$T/sealroot/x') 2>/dev/null; /usr/bin/curl -s -m 3 -o /dev/null http://127.0.0.1:9 ; true"
  [ -f "$T/a/out/ok" ] || { echo "selftest: the sandbox denied its own output folder"; bad=1; }
  [ ! -e "$T/victim/x" ] && [ ! -e "$T/sealroot/x" ] || { echo "selftest: the sandbox allowed a write outside its folders"; bad=1; }
  # a step's scratch folder: one made in the step's TMPDIR (in phase A's tree) is there; one made
  # with a template that names the shared temporary folder is refused, so the step fails
  /bin/mkdir -p "$T/a/tmp"
  out="$(rl_sandboxed "$here/phase-a.sb" "$T/a" "$T/a" "$T/a" "$T/sealroot" "$T/tc" "$T/c" "$here" -- \
    /usr/bin/env -i TMPDIR="$T/a/tmp/" PATH=/usr/bin:/bin /bin/sh -c \
    'd="$(mktemp -d "${TMPDIR%/}/step.XXXXXX")" && echo "made $d"; shared=/tmp; d="$(mktemp -d "$shared/ideil-step.XXXXXX" 2>/dev/null)" && { echo "shared $d"; rmdir "$d"; }; true')"
  case "$out" in "made $T/a/tmp/step."??????) ;; *) echo "selftest: a step's scratch folder in its TMPDIR: $out"; bad=1 ;; esac
  # no script that a release runs makes a scratch file or folder from such a template
  out="$(cd "$here" && /usr/bin/grep -nE 'mktemp( +-[a-z]+)* +"?/(private/)?(var/)?tmp/' "${phase_a_scripts[@]/%/.sh}" "${phase_c_scripts[@]}" fetch-packages.sh)"
  [ -z "$out" ] || { printf 'selftest: a scratch folder outside TMPDIR in a script that a release runs:\n%s\n' "$out"; bad=1; }
  # --log with a developer directory of the caller that does not exist: the run does not take the
  # caller's variables, so the file is made and the run goes on (here to the usage text: no other
  # argument); a file that exists is refused as that
  before="$(/bin/ls "$(rl_user_tmp)")"
  out="$(IDEIL_RELEASE_CLEAN="" DEVELOPER_DIR=/nonexistent /bin/bash "$here/release-build.sh" --log "$T/run.log" 2>&1)"
  case "$out" in *"takes a new file"*|*"does not start"*) echo "selftest: --log under a DEVELOPER_DIR that does not exist: $out"; bad=1 ;; esac
  [ -f "$T/run.log" ] || { echo "selftest: --log under a DEVELOPER_DIR that does not exist made no file"; bad=1; }
  out="$(IDEIL_RELEASE_CLEAN="" DEVELOPER_DIR=/nonexistent /bin/bash "$here/release-build.sh" --log "$T/run.log" 2>&1)"
  case "$out" in *"run.log exists or cannot be made (--log takes a new file)") ;; *) echo "selftest: --log with a file that exists: $out"; bad=1 ;; esac
  # a command line that is refused makes no work folder in the account's temporary folder
  [ "$(/bin/ls "$(rl_user_tmp)" | /usr/bin/grep '^ideil-release\.')" = "$(printf '%s\n' "$before" | /usr/bin/grep '^ideil-release\.')" ] \
    || { echo "selftest: a refused command line left a work folder (ideil-release.*) in the temporary folder"; bad=1; }
  # the sealed root, the toolchain, phase C and the trusted scripts stay denied inside an allowed folder
  /bin/mkdir -p "$T/a/sr" "$T/a/tc" "$T/a/c" "$T/a/tr"
  rl_sandboxed "$here/phase-a.sb" "$T/a" "$T/a" "$T/a" "$T/a/sr" "$T/a/tc" "$T/a/c" "$T/a/tr" -- /bin/sh -c \
    "for d in sr tc c tr; do (echo x >'$T/a/'\$d/x) 2>/dev/null; done; true"
  for d in sr tc c tr; do [ ! -e "$T/a/$d/x" ] || { echo "selftest: the sandbox let a step write $d inside its folder"; bad=1; }; done
  # the sandbox's other denials (each must hold): the mach services of the preferences daemon, the
  # pasteboard, the keychain, TCC, login items, LaunchServices, the quarantine resolver and the
  # distributed notifications; a signal to this process and a look at it; a listing of the home; the
  # programs that would reach those services or start a job; while the services the honest steps
  # need are allowed
  printf '%s\n' '#include <bootstrap.h>' '#include <libproc.h>' '#include <signal.h>' '#include <stdio.h>' \
    '#include <stdlib.h>' '#include <servers/bootstrap.h>' \
    'int main(int argc, char **argv) { pid_t t = (pid_t)atoi(argv[1]); char p[PROC_PIDPATHINFO_MAXSIZE];' \
    '  printf("signal %s\n", kill(t, 0) == 0 ? "allowed" : "denied");' \
    '  printf("process-info %s\n", proc_pidpath(t, p, sizeof p) > 0 ? "allowed" : "denied");' \
    '  for (int i = 2; i < argc; i++) { mach_port_t m = MACH_PORT_NULL;' \
    '    printf("%s %s\n", argv[i], bootstrap_look_up(bootstrap_port, argv[i], &m) == KERN_SUCCESS ? "allowed" : "denied"); }' \
    '  return 0; }' >"$T/probe.c"
  /usr/bin/cc -o "$T/probe" "$T/probe.c" || { echo "selftest: the sandbox probe does not compile"; bad=1; }
  out="$(rl_sandboxed "$here/phase-a.sb" "$T/a" "$T/a" "$T/a" "$T/sealroot" "$T/tc" "$T/c" "$here" -- "$T/probe" "$$" \
    "${sandbox_denied_services[@]}" com.apple.system.opendirectoryd.libinfo 2>&1)"
  for w in "signal denied" "process-info denied" "com.apple.system.opendirectoryd.libinfo allowed" \
      "${sandbox_denied_services[@]/%/ denied}"; do
    case "$out" in *"$w"*) ;; *) echo "selftest: the sandbox probe did not report: $w"; bad=1 ;; esac
  done
  home="$(/usr/bin/dscl . -read "/Users/$(/usr/bin/id -un)" NFSHomeDirectory | /usr/bin/awk '{ print $2 }')"
  rl_sandboxed "$here/phase-a.sb" "$T/a" "$T/a" "$T/a" "$T/sealroot" "$T/tc" "$T/c" "$here" -- /bin/ls "$home" >/dev/null 2>&1 \
    && { echo "selftest: the sandbox let a step list the home folder"; bad=1; }
  for p in /usr/bin/defaults /usr/bin/pbpaste /usr/bin/security /bin/launchctl /usr/bin/osascript /usr/bin/open; do
    rl_sandboxed "$here/phase-a.sb" "$T/a" "$T/a" "$T/a" "$T/sealroot" "$T/tc" "$T/c" "$here" -- "$p" -h >/dev/null 2>&1
    [ $? = 71 ] || { echo "selftest: the sandbox let a step start $p"; bad=1; }
  done
  # every setuid or setgid program of the system's folders is among the profile's denied starts
  out="$(/usr/bin/find /bin /sbin /usr/bin /usr/sbin /usr/libexec /System/Library -xdev -type f \( -perm -4000 -o -perm -2000 \) \
    -print0 2>/dev/null | "${PY[@]}" -c 'import re, sys
prof = open(sys.argv[1]).read()
block = prof.split("(deny process-exec*", 1)[1].split("(deny mach-lookup)", 1)[0]
denied = set(re.findall(r"\(literal \"([^\"]+)\"\)", block))
for p in sys.stdin.buffer.read().decode("utf-8", "replace").split("\0"):
    if p and p not in denied:
        print(p)' "$here/phase-a.sb")"
  [ -z "$out" ] || { printf 'selftest: a setuid or setgid program the sandbox does not deny: %s\n' $out; bad=1; }
  # what a release's phase A reads: it names no folder but its own tree, so the invoking checkout's
  # docs/, the shared temporary folder, the account's temporary folder, /Volumes and a private file
  # beside its tree are denied, and its own tree is not
  /bin/mkdir -p "$T/private" && echo secret >"$T/private/secret" && echo own >"$T/a/own"
  for p in "$root/docs" /private/tmp "$(rl_user_tmp)" /Volumes; do
    rl_sandboxed "$here/phase-a.sb" "$T/a" "$T/a" "$T/a" "$T/sealroot" "$T/tc" "$T/c" "$here" -- /bin/ls "$p" >/dev/null 2>&1 \
      && { echo "selftest: the sandbox let a step list $p"; bad=1; }
  done
  rl_sandboxed "$here/phase-a.sb" "$T/a" "$T/a" "$T/a" "$T/sealroot" "$T/tc" "$T/c" "$here" -- /bin/cat "$T/private/secret" \
    >/dev/null 2>&1 && { echo "selftest: the sandbox let a step read a file beside its tree"; bad=1; }
  [ "$(rl_sandboxed "$here/phase-a.sb" "$T/a" "$T/a" "$T/a" "$T/sealroot" "$T/tc" "$T/c" "$here" -- /bin/cat "$T/a/own" 2>/dev/null)" = own ] \
    || { echo "selftest: the sandbox denied a step its own tree"; bad=1; }
  # the clean-up follows no link that a process of phase A still running makes: a sandboxed loop
  # keeps putting a link to a victim beside the tree where a read-only folder of the tree was,
  # while the tree is removed; the victim's mode and file stay as they were
  /bin/mkdir -p "$T/race/a/d/e" "$T/victim2" && echo v >"$T/victim2/f" && /bin/chmod 0751 "$T/victim2" \
    && /bin/chmod 0500 "$T/race/a/d/e" "$T/race/a/d"
  rl_sandboxed "$here/phase-a.sb" "$T/race/a" "$T/race/a" "$T/race/a" "$T/sealroot" "$T/tc" "$T/c" "$here" -- /bin/sh -c \
    "i=0; while [ \$i -lt 300 ]; do /bin/mkdir -p '$T/race/a/x/y' 2>/dev/null; /bin/chmod 0500 '$T/race/a/x' 2>/dev/null;
      /bin/chmod 0700 '$T/race/a/x' 2>/dev/null; /bin/rm -rf '$T/race/a/x' 2>/dev/null; /bin/ln -sfn '$T/victim2' '$T/race/a/x' 2>/dev/null;
      /bin/rm -f '$T/race/a/x' 2>/dev/null; i=\$((i + 1)); done" &
  local dpid=$!
  /bin/sleep 0.3; "${RD[@]}" remove "$T/race" a >/dev/null; wait "$dpid" 2>/dev/null
  "${RD[@]}" remove "$T/race" a >/dev/null
  [ "$(/usr/bin/stat -f %Lp "$T/victim2")" = 751 ] && [ "$(/bin/cat "$T/victim2/f")" = v ] && [ ! -e "$T/race/a" ] \
    || { echo "selftest: the clean-up changed a folder outside phase A's tree, or left the tree"; bad=1; }
  # a step of phase A (pa_run) runs in that sandbox
  R="$T"; A="$T/a"; C="$T/c"; work="$T/a"; pa_builds="$T/a"; pa_reads="$T/a"; sealroot="$T/sealroot"; tc="$T/tc"
  token=probe; version=0; books_dir=""; gensrc=""; /bin/mkdir -p "$T/logs"
  pa_run probe "(echo x >'$T/victim/y') 2>/dev/null; echo x >\"\$OUT/ok2\"" >/dev/null
  [ -f "$T/a/out/ok2" ] && [ ! -e "$T/victim/y" ] || { echo "selftest: a step of phase A ran outside the sandbox"; bad=1; }
  # a step's git, python3 and cc find their tool in phase A's own cache of xcrun, so only the first
  # start of each looks it up
  pa_run tools 'for t in git python3 cc; do "/usr/bin/$t" --version || exit 1; done' >/dev/null \
    && [ -s "$T/a/tmp/xcrun_db" ] && ! /usr/bin/grep -q "couldn't create cache file" "$T/logs/a-tools.log" \
    || { echo "selftest: a step of phase A has no cache for the system's tools"; bad=1; }
  # a bundle's step runs in phase A's own copy of the checkout (pa_bundle_setup): a here-document
  # works there even after the step changes into its tree's top folder (bash 3.2 writes it into the
  # current folder under the profile), and the checkout itself stays as it was
  /bin/mkdir -p "$T/ck/.lake/build" && printf '%s\n' 'cd "$(/usr/bin/dirname "$0")" || exit 1' \
    '/bin/cat <<HERE >"$OUT/heredoc"' 'here' 'HERE' >"$T/ck/step.sh" && echo built >"$T/ck/.lake/build/x"
  (cd "$T/ck" && /usr/bin/env -i PATH=/usr/bin:/bin HOME="$T" GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 \
    /bin/sh -c '/usr/bin/git init -q --template= && /usr/bin/git add step.sh &&
      /usr/bin/git -c user.name=t -c user.email=t@example.com commit -q -m t') >/dev/null 2>&1
  nobooks=1; IDEIL_GENERATOR_SOURCES=""; A="$T/ba"; /bin/mkdir -p "$T/ba/out" "$T/ba/home" "$T/ba/tmp"
  if pa_bundle_setup "$T/ck"; then
    pa_run heredoc 'bash step.sh' >/dev/null
    [ "$(/bin/cat "$T/ba/out/heredoc" 2>/dev/null)" = here ] && [ "$(/bin/cat "$work/.lake/build/x")" = built ] \
      && [ "$(/bin/ls -A "$T/ck")" = "$(printf '.git\n.lake\nstep.sh')" ] \
      || { echo "selftest: a bundle's step with a here-document failed, or its tree is not a copy of the checkout"; bad=1; }
  else echo "selftest: phase A's copy of a checkout could not be made"; bad=1; fi
  A="$T/a"
  # the exit check: a process left with the token, and one with its folder in the tree, are found
  # (ps reads no environment of Apple's own programs, so the token case runs a compiled one)
  token="selftest$$"
  printf '#include <unistd.h>\nint main(void) { sleep(30); return 0; }\n' >"$T/wait.c"
  /usr/bin/cc -o "$T/wait" "$T/wait.c" || return 1
  (cd / && exec /usr/bin/env IDEIL_PHASE_A="$token" "$T/wait") & local pid=$!
  (cd "$T/a" && exec /usr/bin/env -i /bin/sleep 30) & local pid2=$!
  /bin/sleep 1
  /bin/mkdir -p "$T/other-tree"
  out="$(rl_left_processes "$token" "$T/other-tree" "$T/a" 2>&1)"  # several trees, as a bundle names them
  kill "$pid" "$pid2" 2>/dev/null; wait "$pid" "$pid2" 2>/dev/null
  case "$out" in *"process $pid "*) ;; *) echo "selftest: a process left by phase A with its token was not found"; bad=1 ;; esac
  case "$out" in *"process $pid2 "*) ;; *) echo "selftest: a process left in phase A's tree was not found"; bad=1 ;; esac
  # the bounded removal: a victim outside the root, a symbolic link, a folder without the marker
  /bin/mkdir -p "$T/root/seal.aaaaaa" "$T/root/seal.bbbbbb" "$T/root/victimdir"; /bin/ln -s "$T/victim" "$T/root/seal.cccccc"
  rl_marker "$T/root/seal.bbbbbb"
  printf 'ideil-sealed-build seal.cccccc 1 x\n' >"$T/victim/.sealed-build"
  printf 'ideil-sealed-build victimdir 1 x\n' >"$T/root/victimdir/.sealed-build"
  rl_bounded_remove "$T/root" "$T/root/victimdir" >/dev/null && { echo "selftest: removed a folder of another name"; bad=1; }
  /bin/mkdir -p "$T/elsewhere/seal.dddddd"; rl_marker "$T/elsewhere/seal.dddddd"
  rl_bounded_remove "$T/root" "$T/elsewhere/seal.dddddd" >/dev/null && { echo "selftest: removed a folder outside the root"; bad=1; }
  local nl="$T/new"$'\n'"line"; /bin/mkdir -p "$nl/seal.eeeeee"; rl_marker "$nl/seal.eeeeee"
  rl_bounded_remove "$nl" "$nl/seal.eeeeee" >/dev/null && { echo "selftest: removed a path with a newline"; bad=1; }
  [ -d "$T/elsewhere/seal.dddddd" ] && [ -d "$nl/seal.eeeeee" ] || { echo "selftest: a refused folder was removed"; bad=1; }
  /bin/rm -rf "$nl"
  rl_bounded_remove "$T/root" "$T/victim" >/dev/null && { echo "selftest: removed a folder outside the root"; bad=1; }
  rl_bounded_remove "$T/root" "$T/root/seal.cccccc" >/dev/null && { echo "selftest: removed through a symbolic link"; bad=1; }
  rl_bounded_remove "$T/root" "$T/root/seal.aaaaaa" >/dev/null && { echo "selftest: removed a folder without the marker"; bad=1; }
  rl_bounded_remove "$T/root" "seal.bbbbbb" >/dev/null && { echo "selftest: removed a relative path"; bad=1; }
  [ -d "$T/victim" ] && [ -d "$T/root/seal.aaaaaa" ] && [ -d "$T/root/victimdir" ] || { echo "selftest: the victim was removed"; bad=1; }
  rl_bounded_remove "$T/root" "$T/root/seal.bbbbbb" >/dev/null && [ ! -e "$T/root/seal.bbbbbb" ] \
    || { echo "selftest: a sealed build's own folder was not removed"; bad=1; }
  # the proofs stage compares the generated files before anything else: a stale one stops it
  /bin/mkdir -p "$T/ck/manual/Manual" "$T/s/out" "$T/stub"
  for f in "${rl_generated[@]}"; do echo committed >"$T/ck/$f"; echo verdict >"$T/s/out/${f##*/}"; done
  printf 'echo STUB-RAN\n' >"$T/stub/sealed-build.sh"
  out="$(rl_proofs_stage "$T/ck" "$T/s" "$T/stub" 2>&1)" && { echo "selftest: a stale generated file passed the proofs stage"; bad=1; }
  case "$out" in *STUB-RAN*) echo "selftest: the proofs stage ran on past a stale generated file"; bad=1 ;; esac
  # the product's self-check runs in the sandbox: it cannot write the bundle or the sealed root
  /bin/mkdir -p "$T/v" "$T/dist/IDEiL.app"
  rl_sandboxed "$here/phase-a.sb" "$T/v" "$T/v" "$T/v" "$T/sealroot" "$T/tc" "$T/c" "$here" -- /bin/sh -c \
    "(echo x >'$T/dist/IDEiL.app/forged') 2>/dev/null; (echo x >'$T/sealroot/forged') 2>/dev/null; true"
  [ ! -e "$T/dist/IDEiL.app/forged" ] && [ ! -e "$T/sealroot/forged" ] \
    || { echo "selftest: the self-check's sandbox let it write the bundle or the sealed root"; bad=1; }
  # scripts/bundle-app.sh runs its assembly exactly once, with its arguments, and its test paths
  # re-execute it (scripts/crashpad-off.sh) with the whole command line (a stand-in assembly records
  # each call)
  /bin/mkdir -p "$T/ba/scripts" && /bin/cp "$here/bundle-app.sh" "$here/crashpad-off.sh" "$here/crashpad_off.py" \
    "$here/home-isolate.sh" "$here/home_isolate.py" "$here/env.sh" "$here/release-data.py" \
    "$here/build-manifest.py" "$T/ba/scripts/" && /bin/cp "$root/lean-toolchain" "$T/ba/"
  printf '%s\n' 'echo "$* crashpad=${IDEIL_CRASHPAD_OFF:-}" >>calls' 'o="${5:?}"; /bin/mkdir -p "$o/IDEiL.app/Contents/MacOS"' \
    ': >"$o/IDEiL.app/Contents/MacOS/IDEiL"; /bin/chmod +x "$o/IDEiL.app/Contents/MacOS/IDEiL"' >"$T/ba/scripts/release-build.sh"
  (cd "$T/ba" && /usr/bin/env -u IDEIL_CRASHPAD_OFF -u IDEIL_CRASHPAD_KEEP HOME="$T/ba" IDEIL_REAL_HOME="$T/ba/real" ELAN_HOME="$IDEIL_REAL_HOME/.elan" \
    PATH=/usr/bin:/bin /bin/bash scripts/bundle-app.sh --no-docs --no-books --no-generator --out "$T/ba/dist" >"$T/ba/out.log" 2>&1)
  [ "$(/bin/cat "$T/ba/calls" 2>/dev/null)" = "--bundle --flavour product --out $T/ba/dist --no-docs --no-books --no-generator crashpad=" ] \
    || { echo "selftest: bundle-app.sh did not run its assembly exactly once, with its arguments, outside crashpad-off.sh: $(/bin/cat "$T/ba/calls" 2>/dev/null)"; bad=1; }
  /bin/rm -rf "$T/ba/dist" "$T/ba/calls"
  (cd "$T/ba" && /usr/bin/env -u IDEIL_CRASHPAD_OFF -u IDEIL_CRASHPAD_KEEP HOME="$T/ba" IDEIL_REAL_HOME="$T/ba/real" ELAN_HOME="$IDEIL_REAL_HOME/.elan" \
    PATH=/usr/bin:/bin /bin/bash scripts/bundle-app.sh --test-only --out "$T/ba/dist" >"$T/ba/out-test.log" 2>&1)
  [ ! -e "$T/ba/calls" ] && /usr/bin/grep -q 'no .* to test' "$T/ba/out-test.log" \
    || { echo "selftest: bundle-app.sh --test-only lost its arguments when it re-executed"; bad=1; }
  # a bundle's Source links: identity.sh names the commit, or says the tree is dirty
  [[ "$(/bin/bash "$here/identity.sh" ref)" =~ ^(blob/[0-9a-f]{40}|dirty)$ ]] \
    || { echo "selftest: identity.sh ref does not name where a bundle's Source links point"; bad=1; }
  # every untrusted step goes through pa_run (the sandbox): its commands appear nowhere else
  out="$("${PY[@]}" - "$0" <<'PY'
import re, sys
text = re.sub(r"^selftest\(\) \{.*?^\}\n", "", open(sys.argv[1]).read(), flags=re.M | re.S)
calls = re.findall(r"^\s*pa_run [a-z-]+ '(.*?)'", text, re.M | re.S)
rest = re.sub(r"^\s*pa_run [a-z-]+ '(.*?)'", "", text, flags=re.M | re.S)
rest = "\n".join(l for l in rest.split("\n") if not l.lstrip().startswith("#"))
for word in ("docs-build.sh", "books-build.sh", "generator-build.sh", "release-check.sh",
             "bin/ideil-art", "bin/lake", "test-build"):
    if not any(word in c for c in calls):
        print(f"{word}: in no sandboxed step")
    for line in rest.split("\n"):
        if word in line and "out/" not in line and "$data" not in line and "selftest" not in line \
                and "OUT/" not in line and "dmg/" not in line:
            print(f"{word}: outside the sandboxed steps: {line.strip()}")
PY
)"
  [ -z "$out" ] || { printf 'selftest: %s\n' "$out"; bad=1; }
  # the final verification is the last step on the artifacts: verify, the data, the bundle, the
  # image built, attached read-only and checked, and only then the image's digest
  out="$("${PY[@]}" - "$0" <<'PY'
import sys
t = open(sys.argv[1]).read()
t = t[t.rindex('step "phase C: the final verification'):]  # the run's, not this test's own text
marks = ['sealed-build.sh" verify', 'check "$data"', 'check "$A/out"', 'final_check "$app"', "dmg-build.sh build",
         "attach -quiet -readonly", 'final_check "$mnt/IDEiL.app"', "release-build: image",
         # then, in release mode, the clean-up and the final check run again on the image and the bundle
         'if [ "$mode" = release ]; then\n  # the final verification again', "\n  finish\n",
         'for artifact in "$img" "$app"; do', 'release-build.sh" --final-check "${rc_args[@]}"',
         '[ "${PIPESTATUS[0]}" = 0 ] || fail "the final check run again after the release ($artifact)"',
         "release-build: DONE"]
at = [t.find(m) for m in marks]
if -1 in at or at != sorted(at):
    print("the final verification is not in its order: " + ", ".join(f"{m!r}@{a}" for m, a in zip(marks, at)))
PY
)"
  [ -z "$out" ] || { printf 'selftest: %s\n' "$out"; bad=1; }
  # the reader's check runs in every final check of a release (the bundle, the image, and the final
  # check run again): final_check runs it, from the release checkout, whenever the origin is
  # release, and a failure of it fails the final check; a release's origin is release
  out="$("${PY[@]}" - "$0" <<'PY'
import re, sys
t = open(sys.argv[1]).read()
body = re.search(r"^final_check\(\) \{\n(.*?)^\}\n", t, re.M | re.S).group(1)
marks = ['if [ -d "$1/Contents/Resources/docs/html-multi" ]; then', 'if [ "$origin" = release ]; then',
         '(cd "$ck" && /usr/bin/python3 -I -S scripts/proved-pages.py same "$1/Contents/Resources/docs/html-multi"',
         'manual/proved-chapter.json --origin release --tree "$tree")', "the reader check: ",
         '[ "${PIPESTATUS[0]}" = 0 ] || return 1\n    fi']
at = [body.find(m) for m in marks]
if -1 in at or at != sorted(at):
    print("final_check does not run the reader's check: " + ", ".join(f"{m!r}@{a}" for m, a in zip(marks, at)))
run = t[t.rindex('step "phase C: the proofs stage'):]
if 'origin=release; [ "$mode" = release ] || origin=bundle' not in run:
    print("a release's chapter is not checked with the origin release")
rc = re.search(r"^recheck_release\(\) \{\n(.*?)^\}\n", t, re.M | re.S).group(1)
if "origin=release" not in rc or 'final_check "$mnt/IDEiL.app"' not in rc or 'final_check "$target"' not in rc:
    print("--final-check does not run the final check with the origin release on the image and the bundle")
PY
)"
  [ -z "$out" ] || { printf 'selftest: %s\n' "$out"; bad=1; }
  # a bundle's copy for phase A (pa_bundle_tree): the tracked files, and a clone of every build folder
  # the manual's step reads when it finds the site built (manual/_out) and builds nothing: the
  # manual's own and that of each package manual/lakefile.lean requires by path (the checks import
  # their modules); with --phase-a-only the same, without manual/_out
  local need d w
  need="$("${PY[@]}" - "$root/manual/lakefile.lean" <<'PY'
import os, re, sys
for p in re.findall(r'^require\s+\S+\s+from\s+"([^"]+)"\s*$', open(sys.argv[1]).read(), re.M):
    print(os.path.normpath(os.path.join("manual", p, ".lake")))
PY
)"
  for d in .lake proofs/.lake; do
    printf '%s\n' "$need" | /usr/bin/grep -qx "$d" || { echo "selftest: manual/lakefile.lean's path requires were not read ($d)"; bad=1; }
  done
  K="$T/pt"; /bin/mkdir -p "$K/manual" && echo x >"$K/tracked"
  scratch_git init -q --template= && scratch_git add -A && scratch_git commit -q -m one
  for d in manual/.lake manual/_out $need; do /bin/mkdir -p "$K/$d" && echo x >"$K/$d/built"; done
  for pa_only in 0 1; do
    w="$T/pt-work-$pa_only"
    out="$(pa_bundle_tree "$K" "$w")" || { echo "selftest: pa_bundle_tree failed (--phase-a-only $pa_only)"; bad=1; }
    [ -f "$w/tracked" ] || { echo "selftest: phase A's copy lacks a tracked file"; bad=1; }
    for d in manual/.lake $need; do
      [ -f "$w/$d/built" ] || { echo "selftest: phase A's copy lacks the build folder $d (--phase-a-only $pa_only)"; bad=1; }
    done
    [ "$pa_only" = 1 ] && [ -e "$w/manual/_out" ] && { echo "selftest: --phase-a-only copied the built manual"; bad=1; }
    [ "$pa_only" = 0 ] && [ ! -f "$w/manual/_out/built" ] && { echo "selftest: phase A's copy lacks the built manual"; bad=1; }
  done
  pa_only=0
  # a build folder the checkout lacks is named (the step that reads it builds it in phase A's copy)
  /bin/rm -rf "$K/proofs/.lake"
  out="$(pa_bundle_tree "$K" "$T/pt-work-absent")"
  case "$out" in *"proofs/.lake: not built in $K"*) ;; *) echo "selftest: an absent proofs/.lake was not named: $out"; bad=1 ;; esac
  # a scratch release checkout: two commits; its trusted base is proved-pages.py, and a copy of this
  # script lies beside it (untracked), for the --log, --trusted-digest and --final-check cases
  K="$T/rk"; /bin/mkdir -p "$K/scripts" "$K/manual"
  /bin/cp "$here/proved-pages.py" "$K/scripts/" && printf 'scripts/proved-pages.py\n' >"$K/scripts/trusted-base.txt" \
    && echo '{}' >"$K/manual/proved-chapter.json"
  scratch_git init -q --template= && scratch_git add -A && scratch_git commit -q -m one && echo two >"$K/other" && scratch_git add -A && scratch_git commit -q -m two
  local c1 c2; c1="$(scratch_git rev-parse HEAD~1)"; c2="$(scratch_git rev-parse HEAD)"
  /bin/cp "$here/release-build.sh" "$K/scripts/release-build.sh"
  # --log FILE: the run's whole output also in the new FILE, with the run's own exit status (a
  # failing run fails through it), and an existing FILE refused and left as it was
  out="$(cd "$T" && /usr/bin/env -u IDEIL_RELEASE_CLEAN /bin/bash "$here/release-build.sh" --log "$T/failing.log" \
    --final-check x y z 0000000000000000000000000000000000000000 "$T/fc/phase-a.manifest" 2>&1)"; rc=$?
  [ "$rc" = 1 ] && [ "$(/bin/cat "$T/failing.log")" = "$out" ] \
    && case "$out" in *"release-build: FAIL (this checkout does not hold the commit"*) ;; *) false ;; esac \
    || { echo "selftest: --log changed a failing run's status or output (status $rc): $out"; bad=1; }
  out="$(/usr/bin/env -u IDEIL_RELEASE_CLEAN /bin/bash "$K/scripts/release-build.sh" --log "$T/passing.log" --trusted-digest HEAD 2>&1)"; rc=$?
  [ "$rc" = 0 ] && [ "$(/bin/cat "$T/passing.log")" = "$out" ] \
    && case "$out" in "release-build: trusted base "*) ;; *) false ;; esac \
    || { echo "selftest: --log changed a passing run's status or output (status $rc): $out"; bad=1; }
  out="$(/usr/bin/env -u IDEIL_RELEASE_CLEAN /bin/bash "$here/release-build.sh" --log "$T/failing.log" --trusted-digest HEAD 2>&1)"; rc=$?
  [ "$rc" = 2 ] && [ "$(/usr/bin/tail -n 1 "$T/failing.log")" != "$(/usr/bin/tail -n 1 "$T/passing.log")" ] \
    || { echo "selftest: --log wrote over an existing file (status $rc): $out"; bad=1; }
  # and anything else that exists is refused without being followed or opened: a symbolic link to a
  # file, a dangling one, a FIFO (held open for reading and writing on descriptor 9, so that no open
  # or write of it can block the test; whatever was written to it is read back before an end mark)
  # and a folder
  local f before line got=
  before="$(/usr/bin/shasum -a 256 "$T/passing.log")"
  /bin/ln -s "$T/passing.log" "$T/link.log" && /bin/ln -s "$T/none.log" "$T/dangling.log" \
    && /usr/bin/mkfifo "$T/fifo.log" && /bin/mkdir "$T/dir.log" || { echo "selftest: no stand-ins for --log"; bad=1; }
  exec 9<>"$T/fifo.log"
  for f in link dangling fifo dir; do
    out="$(/usr/bin/env -u IDEIL_RELEASE_CLEAN /bin/bash "$here/release-build.sh" --log "$T/$f.log" --trusted-digest HEAD 2>&1)"; rc=$?
    [ "$rc" = 2 ] || { echo "selftest: --log took an existing $f (status $rc): $out"; bad=1; }
  done
  echo "end of the FIFO" >&9
  while IFS= read -r -t 2 -u 9 line && [ "$line" != "end of the FIFO" ]; do got="$got$line"; done
  exec 9<&-
  [ "$(/usr/bin/shasum -a 256 "$T/passing.log")" = "$before" ] && [ ! -e "$T/none.log" ] && [ -z "$got" ] \
    && [ -z "$(/bin/ls -A "$T/dir.log")" ] || { echo "selftest: --log wrote through a link, into a FIFO or into a folder"; bad=1; }
  # --final-check runs only from the release's checkout of the commit (checkout_is): a checkout that
  # holds the commit with another commit checked out, a changed trusted script and a changed
  # manual/proved-chapter.json are refused
  # before anything is checked; the checkout of the commit as it is gives the commit's tree
  out="$(checkout_is "$K" "$c1")" && { echo "selftest: --final-check ran with another commit checked out"; bad=1; }
  case "$out" in *"checked out, not the commit $c1"*) ;; *) echo "selftest: another HEAD was not named: $out"; bad=1 ;; esac
  scratch_git checkout -q --detach "$c1"
  [ "$(checkout_is "$K" "$c1")" = "$(scratch_git rev-parse "$c1^{tree}")" ] || { echo "selftest: the checkout of the commit was refused"; bad=1; }
  echo '# changed' >>"$K/scripts/proved-pages.py"
  out="$( (root="$K"; recheck_release "$T/app" "$T/fc" 0 "$c1" "$T/fc/phase-a.manifest") )" \
    && { echo "selftest: --final-check ran with a changed proved-pages.py"; bad=1; }
  case "$out" in *"scripts/proved-pages.py: this checkout's file differs from the commit's"*"a trusted file of this checkout is not the commit's"*) ;;
    *) echo "selftest: a changed proved-pages.py was not named: $out"; bad=1 ;; esac
  case "$out" in *"the sealed build"*) echo "selftest: --final-check went on past a changed proved-pages.py: $out"; bad=1 ;; esac
  scratch_git checkout -q -- scripts/proved-pages.py
  echo '{"x": 1}' >"$K/manual/proved-chapter.json"
  out="$(checkout_is "$K" "$c1")" && { echo "selftest: --final-check ran with a changed manual/proved-chapter.json"; bad=1; }
  case "$out" in *"manual/proved-chapter.json of this checkout is not the commit's"*) ;; *) echo "selftest: a changed chapter file was not named: $out"; bad=1 ;; esac
  scratch_git checkout -q -- manual/proved-chapter.json
  # a replace ref is ignored: the commit's blob of proved-pages.py replaced (git replace) by the
  # planted file of the work tree; checkout_is refuses the planted file, and the digest of the
  # trusted base (also through --trusted-digest) stays the commit's own
  local d0 orig planted dg dn dc
  d0="$(trusted_base digest "$K" "$c1")"; read -r dg dn dc <<<"$d0"
  out="$(/usr/bin/env -u IDEIL_RELEASE_CLEAN /bin/bash "$K/scripts/release-build.sh" --trusted-digest "$c1" 2>&1)" \
    && [ "$out" = "release-build: trusted base $dg ($dn files, the commit $dc; this checkout's trusted files are the commit's)" ] \
    || { echo "selftest: --trusted-digest of the checked-out commit is not its digest: $out"; bad=1; }
  echo '# planted' >>"$K/scripts/proved-pages.py"
  orig="$(scratch_git rev-parse "$c1:scripts/proved-pages.py")" && planted="$(scratch_git hash-object -w scripts/proved-pages.py)" \
    && scratch_git replace "$orig" "$planted" \
    && [ "$(scratch_git cat-file blob "$c1:scripts/proved-pages.py" | /usr/bin/tail -n 1)" = '# planted' ] \
    || { echo "selftest: no replace ref (the case tests nothing)"; bad=1; }
  out="$(checkout_is "$K" "$c1")" && { echo "selftest: a replace ref made a planted proved-pages.py pass for the commit's"; bad=1; }
  case "$out" in *"scripts/proved-pages.py: this checkout's file differs from the commit's"*) ;; *) echo "selftest: the planted file behind a replace ref was not named: $out"; bad=1 ;; esac
  [ "$(trusted_base digest "$K" "$c1")" = "$d0" ] || { echo "selftest: a replace ref changed the digest of the trusted base"; bad=1; }
  out="$(/usr/bin/env -u IDEIL_RELEASE_CLEAN /bin/bash "$K/scripts/release-build.sh" --trusted-digest "$c1" 2>&1)" \
    && { echo "selftest: --trusted-digest took a planted trusted file of the checked-out commit"; bad=1; }
  case "$out" in *"scripts/proved-pages.py: this checkout's file differs from the commit's"*"FAIL"*) ;; *) echo "selftest: --trusted-digest did not name the planted file: $out"; bad=1 ;; esac
  out="$(/usr/bin/env -u IDEIL_RELEASE_CLEAN /bin/bash "$K/scripts/release-build.sh" --trusted-digest "$c2" 2>&1)" \
    && case "$out" in *"files, the commit $c2)") ;; *) false ;; esac \
    || { echo "selftest: --trusted-digest of a commit that is not checked out read the work tree: $out"; bad=1; }
  scratch_git replace -d "$orig" >/dev/null && scratch_git checkout -q -- scripts/proved-pages.py
  # final_check runs the reader's check and fails when it fails (a behavioural check of that block):
  # a stand-in bundle whose chapter the verdict gives, with the comparisons before it stood in for
  # (they have their own cases above) and a release checkout that holds the verdict's chapter file;
  # with the checkout's own proved-pages.py the final check passes, with a stand-in that fails it fails
  local fid='0.1.0 (commit 0123456789ab, source abcdef012345, inputs 111111111111, Lean 4.36.0, 2026-01-01)'
  local fapp="$T/fca" fsealed="$T/fcs" fck="$T/rk2" ftree=0123456789abcdef0123456789abcdef01234567
  /bin/mkdir -p "$fapp/Contents/Resources/docs/html-multi" "$fsealed/out" "$T/stub" "$fck/scripts" "$fck/manual"
  /bin/cp "$root/manual/proved-chapter.json" "$fsealed/out/proved-chapter.json" && /bin/cp "$root/manual/proved-chapter.json" "$fck/manual/" \
    && /bin/cp "$here/proved-pages.py" "$here/release-data.py" "$here/build-manifest.py" "$fck/scripts/" \
    && "${RD[@]}" plist "$root/mac/Info.plist" "$fapp/Contents/Info.plist" --version 0.1.0 --identity "$fid" \
    && "${PP[@]}" install "$fapp/Contents/Resources/docs/html-multi" "$fsealed/out/proved-chapter.json" --origin release --tree "$ftree" --identity "$fid" >/dev/null \
    && printf 'import sys\nsys.exit(0)\n' >"$T/stub/release-data.py" && /bin/cp "$T/stub/release-data.py" "$T/stub/build-manifest.py" \
    && /bin/cp "$T/stub/release-data.py" "$T/stub/cad-delivery.py" \
    || { echo "selftest: no stand-in bundle for the final check"; bad=1; }
  # the kept output of the figures' audit and its digest in the bundle, which figures_same compares
  printf 'audit-identity %064d\n' 0 >"$fsealed/SEAL"; echo "an audit's output" >"$fsealed/figure-audit.txt"
  printf '{\n  "figure_audit_sha256": "%s"\n}\n' "$(sha "$fsealed/figure-audit.txt")" >"$fapp/Contents/Resources/BUILD-INPUTS.json"
  out="$( (RD=("${PY[@]}" "$T/stub/release-data.py"); here="$T/stub"; sealed="$fsealed"; C="$fsealed"; sign=-; origin=release; ck="$fck"
    tree="$ftree"; ptree=(--tree "$ftree"); final_check "$fapp") 2>&1)" \
    && case "$out" in *"the reader check: "*) ;; *) false ;; esac \
    || { echo "selftest: the final check of a stand-in bundle with the verdict's chapter failed: $out"; bad=1; }
  echo "another output" >"$fsealed/figure-audit.txt"
  out="$( (RD=("${PY[@]}" "$T/stub/release-data.py"); here="$T/stub"; sealed="$fsealed"; C="$fsealed"; sign=-; origin=release; ck="$fck"
    tree="$ftree"; ptree=(--tree "$ftree"); final_check "$fapp") 2>&1)" \
    && { echo "selftest: the final check passed with another output of the figures' audit: $out"; bad=1; }
  case "$out" in *"the kept output of the figures' audit is not the one that BUILD-INPUTS.json names"*) ;; *) echo "selftest: the changed output of the figures' audit was not named: $out"; bad=1 ;; esac
  printf 'import sys\nprint("planted failure")\nsys.exit(1)\n' >"$fck/scripts/proved-pages.py"
  out="$( (RD=("${PY[@]}" "$T/stub/release-data.py"); here="$T/stub"; sealed="$fsealed"; C="$fsealed"; sign=-; origin=release; ck="$fck"
    tree="$ftree"; ptree=(--tree "$ftree"); final_check "$fapp") 2>&1)" \
    && { echo "selftest: the final check passed with a failing reader check: $out"; bad=1; }
  case "$out" in *"the reader check: planted failure"*) ;; *) echo "selftest: the failing reader check was not run: $out"; bad=1 ;; esac
  /bin/rm -rf "$T/victim" "$T/root" && /bin/rm -rf "$T"
  if [ $bad = 0 ]; then echo "release-build selftest: PASS"; return 0; fi
  echo "release-build selftest: FAIL"; return 1
}

# scratch_git <args...>: git in the self-test's scratch repository $K, with a fixed author and no
# setting of the machine.
scratch_git() {
  /usr/bin/env -i PATH=/usr/bin:/bin HOME="$K" GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_AUTHOR_NAME=t \
    GIT_AUTHOR_EMAIL=t@example.com GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@example.com /usr/bin/git -C "$K" \
    -c core.hooksPath=/dev/null "$@"
}

# repo_git <args...>: git in the checkout $repo (set by checkout_is) with an empty environment but
# for its fixed settings: no global or system configuration, no replace objects or grafts (a replace
# ref would make another commit, tree or blob stand for the commit's), no hooks, no lazy fetch.
repo_git() {
  /usr/bin/env -i PATH=/usr/bin:/bin GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_NO_LAZY_FETCH=1 \
    GIT_NO_REPLACE_OBJECTS=1 GIT_GRAFT_FILE=/dev/null /usr/bin/git -C "$repo" -c core.hooksPath=/dev/null \
    -c core.fsmonitor=false -c advice.graftFileDeprecated=false "$@"
}

# blob_id FILE: the git object id (SHA-1) of FILE's bytes as a blob, computed from the bytes
# themselves (no git setting, filter or index entry applies).
blob_id() {
  { printf 'blob %s\0' "$(/usr/bin/stat -f %z "$1")"; /bin/cat "$1"; } | /usr/bin/shasum -a 1 | /usr/bin/cut -d' ' -f1
}

# checkout_is REPO COMMIT: whether the checkout REPO is the release's checkout of COMMIT as the
# final check reads it: HEAD is COMMIT, every file of COMMIT's trusted base (trusted_base check:
# the scripts the check runs, proved-pages.py among them) and manual/proved-chapter.json (which the
# reader check reads) are byte for byte the commit's; prints COMMIT's tree, or the refusal and
# returns 1.
checkout_is() {
  local repo="$1" commit="$2" head full ctree probs
  full="$(repo_git rev-parse --verify --end-of-options "$commit^{commit}" 2>/dev/null)" \
    && ctree="$(repo_git rev-parse --verify "$full^{tree}" 2>/dev/null)" \
    || { echo "release-build: FAIL (this checkout does not hold the commit $commit; run the check from the release's checkout)"; return 1; }
  head="$(repo_git rev-parse --verify HEAD 2>/dev/null)"
  [ "$head" = "$full" ] \
    || { echo "release-build: FAIL (this checkout has ${head:-no commit} checked out, not the commit $full; check out the commit first)"; return 1; }
  probs="$(trusted_base check "$repo" "$full" 2>&1 >/dev/null)" \
    || { printf '%s\n' "$probs" | /usr/bin/sed 's/^/   /'; echo "release-build: FAIL (a trusted file of this checkout is not the commit's)"; return 1; }
  [ -f "$repo/manual/proved-chapter.json" ] && [ ! -L "$repo/manual/proved-chapter.json" ] \
    && [ "$(blob_id "$repo/manual/proved-chapter.json")" \
      = "$(repo_git rev-parse --verify "$full:manual/proved-chapter.json" 2>/dev/null)" ] \
    || { echo "release-build: FAIL (manual/proved-chapter.json of this checkout is not the commit's)"; return 1; }
  echo "$ctree"
}

# recheck_release APP|IMAGE SEALED DIGEST COMMIT MANIFEST [EDITOR]: the `--final-check` command.
recheck_release() {
  local target="$1" ed="${6:-}" rc mnt T
  sealed="$2"; C="$(cd "$(/usr/bin/dirname "$5")" && pwd -P)"; sign="$IDEIL_SIGN"; ck="$root"; origin=release
  tree="$(checkout_is "$root" "$4")" || { echo "$tree"; return 1; }
  ptree=(--tree "$tree")
  # a private copy of the kept manifest and of the audit's output beside it
  T="$(rl_private_dir "$(rl_user_tmp)" ideil-final)" || { echo "release-build: FAIL (no private folder)"; return 1; }
  /bin/cp "$5" "$T/phase-a.manifest" || return 1
  [ ! -f "$C/figure-audit.txt" ] || /bin/cp "$C/figure-audit.txt" "$T/figure-audit.txt" || return 1
  C="$T"
  /bin/bash "$here/sealed-build.sh" verify "$sealed" --commit "$4" --digest "$3" "${bundle_programs[@]#*=}" \
    .lake/build/bin/ideil-product | /usr/bin/sed 's/^/   /'
  [ "${PIPESTATUS[0]}" = 0 ] || { echo "release-build: FAIL (the sealed build)"; return 1; }
  case "$target" in
    *.dmg)
      mnt="$(rl_private_dir "$(rl_user_tmp)" ideil-final-mnt)"
      /usr/bin/hdiutil attach -quiet -readonly -nobrowse -noautoopen -mountpoint "$mnt" "$target" || return 1
      final_check "$mnt/IDEiL.app"; rc=$?
      /usr/bin/hdiutil detach -quiet "$mnt" || /usr/bin/hdiutil detach -quiet -force "$mnt"
      /bin/rmdir "$mnt" ;;
    *) final_check "$target" ${ed:+"$ed"}; rc=$? ;;
  esac
  [ -z "${T:-}" ] || /bin/rm -rf "$T"
  [ $rc = 0 ] && echo "release-build: FINAL CHECK PASS ($target)" || echo "release-build: FAIL (the final check of $target)"
  return $rc
}

# main ARGS...: see the header. The script is one function called on its last line
# together with `exit`, so bash has read all of it, the exit included, before any step runs: an
# edit of the file while it runs changes nothing.
main() {
audit_sum=""; dest=""; name=""; email=""; date=""; message=""; from="$root"; books=""; gensrc_opt=""; commit_only=0
mode=release; flavour=product; out=""; dmg=0; docs=1; nobooks=0; gen=1; seed=""; pa_only=0
while [ $# -gt 0 ]; do
  case "$1" in
    --name) name="${2:-}"; shift 2 ;;
    --email) email="${2:-}"; shift 2 ;;
    --date) date="${2:-}"; shift 2 ;;
    --message) message="${2:-}"; shift 2 ;;
    --packages-from) from="${2:-}"; shift 2 ;;
    --books) books="${2:-}"; shift 2 ;;
    --no-books) nobooks=1; shift ;;
    --no-docs) docs=0; shift ;;
    --generator-sources) gensrc_opt="${2:-}"; shift 2 ;;
    --no-generator) gen=0; shift ;;
    --phase-a-builds) seed="${2:-}"; shift 2 ;;
    --commit-only) commit_only=1; shift ;;
    --bundle) mode=bundle; shift ;;
    --phase-a-only) pa_only=1; shift ;;
    --flavour) flavour="${2:-}"; shift 2 ;;
    --out) out="${2:-}"; shift 2 ;;
    --dmg) dmg=1; shift ;;
    --selftest) source "$here/release-lib.sh"; selftest; exit $? ;;
    --final-check) shift; [ $# -ge 5 ] || usage; source "$here/release-lib.sh"; recheck_release "$@"; exit $? ;;
    --trusted-digest)
      # COMMIT checked out: the files of this work tree must be the commit's too (they are what the
      # reader's next steps run)
      [ $# = 2 ] || usage
      repo="$root"; tmode=digest; tnote=""
      if [ "$(repo_git rev-parse --verify --end-of-options "$2^{commit}" 2>/dev/null)" = "$(repo_git rev-parse --verify HEAD 2>/dev/null)" ]; then
        tmode=check; tnote="; this checkout's trusted files are the commit's"
      fi
      tb="$(trusted_base "$tmode" "$root" "$2")" || { echo "release-build: FAIL (the trusted base of $2${tnote:+ in this checkout})"; exit 1; }
      read -r trusted nfiles tcommit <<<"$tb"
      echo "release-build: trusted base $trusted ($nfiles files, the commit $tcommit$tnote)"; exit 0 ;;
    -*) usage ;;
    *) [ -z "$dest" ] || usage; dest="$1"; shift ;;
  esac
done
case "$flavour" in product|test) ;; *) usage ;; esac
[ "$pa_only" = 0 ] || { [ "$mode" = bundle ] && [ "$flavour" = product ] && [ -z "$out" ] && [ "$dmg" = 0 ]; } || usage
# the arguments of each mode, before anything is made (a refused command line leaves no folder)
if [ "$mode" = release ]; then
  [ -n "$dest" ] && [ -n "$name" ] && [ -n "$email" ] && [ -n "$date" ] && [ "$flavour" = product ] || usage
else
  [ -z "$dest" ] && [ -z "$name" ] || usage
fi
# Before any other trusted script runs: in release mode, every trusted file of this checkout must be
# HEAD's (the commit the release exports), so the scripts this run executes are the commit's; the
# digest of the trusted base is printed here and at the end, for the operator to compare with the
# reviewed commit's (`--trusted-digest`).
if [ "$mode" = release ]; then
  tb="$(trusted_base check "$root" HEAD)" || { echo "release-build: FAIL (this checkout's trusted files are not HEAD's)"; exit 1; }
else
  tb="$(trusted_base digest "$root" HEAD)" || { echo "release-build: FAIL (the trusted base of HEAD)"; exit 1; }
fi
read -r trusted nfiles tcommit <<<"$tb"
echo "release-build: trusted base $trusted ($nfiles files of scripts/trusted-base.txt at $tcommit$([ "$mode" = release ] || echo '; a bundle runs the work tree as it is'))"
# shellcheck source=release-lib.sh
source "$here/release-lib.sh"
[ "$docs" = 1 ] || nobooks=1
t_all=$(/bin/date +%s)
R="$(rl_private_dir "$(rl_user_tmp)" ideil-release)" || fail "no private folder"
rl_marker "$R"
/bin/mkdir -p "$R/logs" "$R/c" "$R/home" "$R/a/home" "$R/a/tmp" "$R/a/out" || fail "mkdir"
export HOME="$R/home" TMPDIR="$R/home/"
A="$R/a"; C="$R/c"
trap finish EXIT

if [ "$mode" = release ]; then
  [ -n "$dest" ] && [ -n "$name" ] && [ -n "$email" ] && [ -n "$date" ] || usage
  [ "$flavour" = product ] || usage
  [ -d "$from" ] || { echo "release-build: no checkout at $from" >&2; exit 2; }
  from="$(cd "$from" && pwd -P)"
  if [ -e "$dest" ]; then
    [ -d "$dest" ] && [ -z "$(/bin/ls -A "$dest")" ] || { echo "release-build: $dest exists and is not an empty folder" >&2; exit 2; }
  fi
  step "1. the published tree (scripts/tree-export.py: every tracked file of HEAD from its blob)"
  (umask 022 && /bin/bash "$here/release-tree.sh" "$dest") || fail "the export"
  dest="$(cd "$dest" && pwd -P)"
  # the version, from the exported commit, in its checked form before any use
  version="$("${RD[@]}" version "$dest/Ideil/Core/Version.lean")" || fail "the version: $version"
  [ -n "$message" ] || message="IDEiL $version"
  step "2. the one commit"
  clean_git init -q -b main || fail "git init"
  clean_git add -A -f . || fail "git add"
  GIT_AUTHOR_NAME="$name" GIT_AUTHOR_EMAIL="$email" GIT_AUTHOR_DATE="$date" \
  GIT_COMMITTER_NAME="$name" GIT_COMMITTER_EMAIL="$email" GIT_COMMITTER_DATE="$date" TZ=UTC \
    clean_git commit -q --no-verify -m "$message" || fail "git commit"
  commit="$(clean_git rev-parse HEAD)"
  [ "$(clean_git ls-files | /usr/bin/wc -l | /usr/bin/tr -d ' ')" = "$(/usr/bin/find "$dest" -path "$dest/.git" -prune -o \( -type f -o -type l \) -print | /usr/bin/wc -l | /usr/bin/tr -d ' ')" ] \
    || fail "the commit does not hold exactly the exported files"
  tree="$(clean_git rev-parse 'HEAD^{tree}')"; ptree=(--tree "$tree")
  echo "release-build: commit $commit ($(clean_git ls-files | /usr/bin/wc -l | /usr/bin/tr -d ' ') files; tree $tree)"
  # the trusted scripts this run uses are the commit's (compared with HEAD before anything ran, and
  # again with the commit made from HEAD's export)
  tb2="$(trusted_base check "$dest" "$commit" 2>&1)" && [ "${tb2%% *}" = "$trusted" ] \
    || fail "the trusted base of the release commit is not HEAD's ($tb2)"
  while read -r f; do
    case "$f" in scripts/*) /usr/bin/cmp -s "$root/$f" "$dest/$f" || fail "$f of this checkout differs from the release commit's" ;; esac
  done < <(/usr/bin/grep -v '^#' "$root/scripts/trusted-base.txt")
  ck="$dest"; out="$dest/dist"; allow=(); books_src="$books"
else
  [ -z "$dest" ] && [ -z "$name" ] || usage
  ck="$root"; commit="$(repo="$root"; repo_git rev-parse HEAD)"
  version="$("${RD[@]}" version "$root/Ideil/Core/Version.lean")" || fail "the version: $version"
  if [ "$flavour" = product ]; then out="${out:-$root/dist}"; else out="${out:-$root/dist/test}"; fi
  if [ "$pa_only" = 0 ]; then /bin/mkdir -p "$out" && out="$(cd "$out" && pwd -P)" || fail "no output folder $out"; fi
  if [ "$flavour" = test ]; then
    [ "$out" != "$root/dist" ] || fail "the test flavour is never written into dist/ itself (the product's folder)"
    [ "$dmg" = 0 ] || fail "the test build honours test hooks; only the product goes into a disk image"
  fi
  allow=(--allow-modified); books_src="${IDEIL_BOOKS_DIR:-$root/.lake/books}"
fi
sealroot="$(rl_root_ok "${IDEIL_SEALED_ROOT:-$(rl_user_tmp)/ideil-sealed}")" || fail "$sealroot"
tcname="$("${RD[@]}" toolchain "$ck/lean-toolchain")" || fail "lean-toolchain: $tcname"
tcname="${tcname%% *}"; tcname="${tcname//\//--}"; tcname="${tcname//:/---}"
tc="$(cd "$IDEIL_REAL_HOME/.elan/toolchains/$tcname" 2>/dev/null && pwd -P)" \
  || fail "the toolchain of $ck/lean-toolchain is not installed"

[ "$mode" != bundle ] || [ "$IDEIL_SIGN" = - ] || fail "CAD delivery requires local ad hoc signing"
step "3. the release check on the commit's files (phase A, sandboxed)"
token="$(/usr/bin/openssl rand -hex 16)"
if [ "$mode" = release ]; then
  work="$A/work"; /bin/cp -c -R "$dest" "$work" || fail "the work tree of phase A"
  pa_builds="$A"; books_dir="$A/books"
  # the generator's package sources are copied into phase A's tree, so phase A reads nothing of the
  # checkout it came from (APFS clones; a link in them stays a link, which the sandbox does not let
  # a step follow out of its tree)
  gensrc=""; i=0; IFS=: read -r -a gl <<<"$from/generator/.lake/packages${gensrc_opt:+:$gensrc_opt}"
  for g in "${gl[@]}"; do
    [ -d "$g" ] || continue
    /bin/cp -c -R "$g" "$A/gensrc.$i" || fail "the copy of the generator's sources $g"
    gensrc="${gensrc:+$gensrc:}$A/gensrc.$i"; i=$((i + 1))
  done
  pa_reads="$A"  # phase A reads only its own tree (and the toolchains and the system)
  pa_run release-check 'bash scripts/release-check.sh --tracked' || fail "the release check"
  if [ "$commit_only" = 1 ]; then echo "release-build: COMMIT $commit (nothing built: --commit-only)"; exit 0; fi
  step "4. the pinned package folders, sources only, from the git objects of $from"
  for d in . manual; do
    /bin/bash "$dest/scripts/sealed-build.sh" packages "$dest/$d/lake-manifest.json" "$dest/$d/.lake/packages" \
      "$from/$d/.lake/packages" || fail "the packages of $d/lake-manifest.json"
    /bin/rm -rf "${work:?}/$d/.lake"; /bin/mkdir -p "$work/$d/.lake"; /bin/cp -c -R "$dest/$d/.lake/packages" "$work/$d/.lake/packages"
  done
  [ -z "$(clean_git status --porcelain)" ] || fail "the release checkout is not clean after the copies"
  if [ -n "$seed" ]; then
    for d in .lake manual/.lake generator/.lake; do
      [ -d "$seed/$d" ] || continue
      /bin/rm -rf "${work:?}/$d"; /bin/mkdir -p "$(/usr/bin/dirname "$work/$d")"; /bin/cp -c -R "$seed/$d" "$work/$d"
    done
    echo "   phase A's build folders seeded from $seed (untrusted data)"
  fi
  if [ "$nobooks" = 0 ]; then
    [ -d "$books_src/site/reference" ] || fail "no built books in '$books_src' (--books DIR, or --no-books)"
    /bin/cp -c -R "$books_src" "$books_dir" || fail "the copy of the books"
  fi
else
  pa_bundle_setup "$root" || fail "phase A's copy of this checkout"
fi

step "phase A: the untrusted steps, each in the sandbox (scripts/phase-a.sb)"
t_a=$(/bin/date +%s)
pa_run art 'set -e; source scripts/env.sh >/dev/null
  "$IDEIL_SUITE_TOOLCHAIN_DIR/bin/lake" build ideil-art ideil-art-logo ideil-art-icons
  .lake/build/bin/ideil-art iconset "$OUT/IDEiL.iconset"
  cp .lake/build/art/logo.png .lake/build/art/file-icons.bin "$OUT/"
  .lake/build/bin/ideil-art dmg "$OUT/dmg" --version "$VERSION" --arch arm64' || fail "phase A: the art"
if [ "$docs" = 1 ]; then
  pa_run docs 'set -e; bash scripts/docs-build.sh --fingerprint >"$OUT/docs-fingerprint"
    bash scripts/docs-build.sh --audit-record-in-sandbox; cp -R manual/_out/html-multi "$OUT/html-multi"
    bash scripts/figure-audit.sh folders "$OUT/../audit-libs"' || fail "phase A: the manual"
  # said here, by this script: the step ran in the sandbox, where PILean's audit of the figures
  # cannot run, with the option that makes it compare the figures with the commit's record
  if [ "$flavour" = product ] && [ "$pa_only" = 0 ]; then
    echo "   figures: compared with manual/figure-audit.txt $(sha "$ck/manual/figure-audit.txt"); the audit runs in phase C"
  else
    echo "   figures: audit not run in this build; compared with manual/figure-audit.txt $(sha "$ck/manual/figure-audit.txt")"
  fi
else
  echo "   figures: none in this build (no manual)"
fi
if [ "$nobooks" = 0 ]; then
  pa_run books 'set -e; bash scripts/books-build.sh reference; mkdir -p "$OUT/books"
    cp -R "$IDEIL_BOOKS_DIR/site/reference" "$OUT/books/reference"' || fail "phase A: the books"
fi
if [ "$gen" = 1 ]; then
  pa_run generator 'set -e; bash scripts/generator-build.sh; cp generator/.lake/build/lib/libideil_vbp.dylib "$OUT/"
    mkdir -p "$OUT/fonts/newcomputermodern"
    for f in NewCMMath-Book.otf NewCMMath-Bold.otf NewCM10-Book.otf NewCM10-BookItalic.otf NewCM10-BoldItalic.otf License.txt README; do
      cp "generator/.lake/packages/leantex/fonts/newcomputermodern/$f" "$OUT/fonts/newcomputermodern/$f"; done' \
    || fail "phase A: the generator"
fi
if [ "$flavour" = test ]; then
  pa_run test-build 'set -e; source scripts/env.sh >/dev/null
    tc="$IDEIL_SUITE_TOOLCHAIN_DIR"
    # A cloned response can name the original checkout. Relink only the delivered images.
    rm -rf .lake/build/cad-final cadview/.lake/build/cad-final
    rm -f .lake/build/cad-{inputs.txt,inventory.json,policy.json,records.txt,links.json}
    rm -f .lake/build/bin/{ideil,ideil-gui,ideil-engine,ideil-engine-rt,cad-entry}.{rsp,trace,hash}
    rm -f .lake/build/lib/{libideil_engine,libleancad_LeanKernel,libcadview_CadView}.dylib.{rsp,trace,hash,map}
    rm -f cadview/CadView/Cad/helper.receipt cadview/.lake/build/bin/cad-measure \
      cadview/.lake/build/lib/lean/MeasureMain.olean* .lake/build/bin/{ideil,ideil-gui,ideil-engine,ideil-engine-rt,cad-entry} \
      .lake/build/lib/{libideil_engine,libleancad_LeanKernel,libcadview_CadView}.dylib
    /usr/bin/python3 -I -S scripts/cad-delivery.py profile test "$tc"
    "$tc/bin/lake" build cadview/cad-measure
    /usr/bin/python3 -I -S scripts/cad-delivery.py helper test "$tc"
    "$tc/bin/lake" build lean-libs
    /usr/bin/python3 -I -S scripts/cad-delivery.py plugins test "$tc"
    "$tc/bin/lake" build ideil-gui ideil ideil-engine ideil-engine-rt ideil-engine-lib lean-libs cad-entry
    "$tc/bin/lake" env "$tc/bin/lean" --run scripts/CadInventory.lean >.lake/build/cad-records.txt
    /usr/bin/python3 -I -S scripts/cad-delivery.py audit test "$tc"
    mkdir -p "$OUT/test-build/.lake/build/bin" "$OUT/test-build/.lake/build/lib"
    cp -R .lake/build/cad-final .lake/build/cad-{inventory.json,policy.json,records.txt,inputs.txt,links.json} "$OUT/test-build/.lake/build/"
    mkdir -p "$OUT/test-build/cadview/.lake/build/bin"
    cp cadview/.lake/build/bin/cad-measure{,.rsp} "$OUT/test-build/cadview/.lake/build/bin/"
    cp cadview/CadView/Cad/helper.receipt "$OUT/test-build/cadview/"
    for b in ideil-gui ideil ideil-engine ideil-engine-rt cad-entry cad-measure {ideil-gui,ideil,ideil-engine,ideil-engine-rt,cad-entry}.rsp; do cp ".lake/build/bin/$b" "$OUT/test-build/.lake/build/bin/"; done
    cp .lake/build/lib/libideil_engine.dylib{,.rsp} .lake/build/lib/{libleancad_LeanKernel,libcadview_CadView}.dylib{.map,.rsp} "$OUT/test-build/.lake/build/lib/"
    (cd .lake/build && find lean-libs -name "*.olean" -o -name libraries.txt) | while read -r f; do
      mkdir -p "$OUT/test-build/.lake/build/$(dirname "$f")"; cp ".lake/build/$f" "$OUT/test-build/.lake/build/$f"; done
    while read -r pkg p rest; do [ -z "$p" ] || [ "$p" = - ] || cp ".lake/build/lib/$p" "$OUT/test-build/.lake/build/lib/"; done <.lake/build/lean-libs/libraries.txt' \
    || fail "phase A: the test build"
fi
# no process of phase A is left (its token, or its folder or program under phase A's trees)
left="$(IFS=:; rl_left_processes "$token" "$A" $([ "$mode" = bundle ] && echo "$pa_builds"))"
[ -z "$left" ] || { printf '%s\n' "$left" | /usr/bin/sed 's/^/   /'; fail "a process of phase A is still running"; }
# phase A's output, taken into phase C's private folder by the trusted walk (only files and
# folders with plain names; the bytes hashed as they are copied) with its manifest
"${RD[@]}" take "$A/out" "$C/data" "$C/phase-a.manifest" | /usr/bin/sed 's/^/   /'
[ "${PIPESTATUS[0]}" = 0 ] || fail "phase A's output is not a tree the release takes"
pa_sum="$(sha "$C/phase-a.manifest")"
if [ "$docs" = 1 ] && [ "$flavour" = product ]; then
  # the compiled files for the figures' audit, a take of their own with a manifest of their own
  /bin/mkdir "$C/audit" || fail "mkdir"
  "${RD[@]}" take "$A/audit-libs" "$C/audit/a" "$C/audit/a.manifest" | /usr/bin/sed 's/^/   the files for the audit: /'
  [ "${PIPESTATUS[0]}" = 0 ] || fail "phase A's copies for the figures' audit are not a tree the release takes"
fi
# a copy kept with the logs, which the clean-up leaves: `--final-check` reads it after the release
/bin/cp "$C/phase-a.manifest" "$R/logs/phase-a.manifest" || fail "the copy of the phase-A manifest"
echo "   phase A: manifest $pa_sum; no process left that the exit check sees; $(( $(/bin/date +%s) - t_a )) s"
if [ "$pa_only" = 1 ]; then
  echo "release-build: logs     $R/logs"
  echo "release-build: PHASE A PASS (manifest $pa_sum; nothing sealed or assembled: --phase-a-only)"; exit 0
fi

if [ "$flavour" = product ]; then
  step "phase B: the sealed build of $commit (scripts/sealed-build.sh: the toolchain's pins, then the build)"
  t_b=$(/bin/date +%s)
  res="$(rl_result_new)" || fail "no result file"
  if [ "$mode" = release ]; then
    /bin/bash "$dest/scripts/sealed-build.sh" build --commit "$commit" --packages-from "$from" --root "$sealroot" \
      --result "$res" --trusted-digest "$trusted"
  else
    /bin/bash "$root/scripts/sealed-build.sh" build --root "$sealroot" --result "$res" --trusted-digest "$trusted"
  fi
  sealed="$(rl_result_get "$res" directory)"; seal_digest="$(rl_result_get "$res" digest)"
  [ "$(rl_result_get "$res" result)" = PASS ] && [ -n "$seal_digest" ] || { rl_result_drop "$res"; fail "the sealed build (${sealed:-no directory})"; }
  rl_result_drop "$res"
  # the version is the one the sealed build compiled (Ideil.version, read by the verdict process from
  # the sealed .olean), and it must equal the form-checked literal read before phase A
  sv="$("${RD[@]}" sealed-version "$sealed/out/version.txt" "$version")" || fail "the version: $sv"
  version="$sv"
  echo "   phase B: $(( $(/bin/date +%s) - t_b )) s; the sealed build compiled the version $version"
  if [ "$mode" = bundle ] && [ -f "$out/.sealed" ]; then  # the one an earlier bundle kept
    read -r old_root old_dir <"$out/.sealed" || true
    [ -z "${old_dir:-}" ] || [ "$old_dir" = "$sealed" ] || rl_bounded_remove "$old_root" "$old_dir" | /usr/bin/sed 's/^/   /'
  fi
  [ "$mode" = release ] || printf '%s %s\n' "$sealroot" "$sealed" >"$out/.sealed"
fi

step "phase C: the proofs stage, the assembly from the sealed binaries and the checked data, the signature"
t_c=$(/bin/date +%s)
data="$C/data"
"${RD[@]}" check "$data" "$C/phase-a.manifest" | /usr/bin/sed 's/^/   /'
[ "${PIPESTATUS[0]}" = 0 ] || fail "phase A's data changed after its manifest"
if [ "$flavour" = product ]; then
  rl_proofs_stage "$ck" "$sealed" "$ck/scripts" || fail "the proofs stage"
  /bin/bash "$ck/scripts/sealed-build.sh" verify "$sealed" --commit "$commit" --digest "$seal_digest" ${allow[@]+"${allow[@]}"} \
    "${bundle_programs[@]#*=}" .lake/build/bin/ideil-product | /usr/bin/sed 's/^/   /'
  [ "${PIPESTATUS[0]}" = 0 ] || fail "the sealed build is not the one to bundle"
  if [ "$docs" = 1 ]; then
    step "phase C: the figures (PILean's audit, built in the sealed directory, on this build's compiled files)"
    figures_stage
  fi
  binroot="$sealed/src"
  chapter="$sealed/out/proved-chapter.json"; origin=release; [ "$mode" = release ] || origin=bundle
else
  binroot="$data/test-build"
  chapter="$ck/manual/proved-chapter.json"; origin=test
fi
gui_exe=ideil-gui-product; tui_exe=ideil-product; [ "$flavour" = product ] || { gui_exe=ideil-gui; tui_exe=ideil; }
# the bundle's folder name: the app's name in the fixed key set (scripts/release-data.py INFO_PLIST)
app="$out/$("${RD[@]}" bundle-name)" || fail "the bundle's name"
macos="$app/Contents/MacOS"; fw="$app/Contents/Frameworks"; res_dir="$app/Contents/Resources"
sign="$IDEIL_SIGN"; [ "$mode" = release ] && sign=-
cd "$ck" || fail "no checkout"
[ "$mode" = release ] && export SOURCE_DATE_EPOCH="$(TZ=UTC clean_git log -1 --format=%ct)"
/bin/rm -rf "$app"; /bin/mkdir -p "$macos" "$fw" "$res_dir" || fail "mkdir"
take ".lake/build/bin/$gui_exe" "$macos/IDEiL" || fail "the GUI"
printf 'APPL????' >"$app/Contents/PkgInfo"
/usr/bin/iconutil -c icns "$data/IDEiL.iconset" -o "$res_dir/IDEiL.icns" || fail "iconutil"
/bin/cp "$data/logo.png" "$data/file-icons.bin" "$res_dir/" && /bin/cp vendor/codicons/codicon.ttf mac/Credits.html "$res_dir/" || fail "the resources"
fp=()
if [ "$docs" = 1 ]; then
  fpv="$(/usr/bin/head -c 200 "$data/docs-fingerprint")"
  [[ "$fpv" =~ ^[0-9a-f]{64}$ ]] || fail "the manual's fingerprint is not 64 hexadecimal digits"
  fp=(--docs "$fpv")
fi
id="$(IDEIL_SIGN="$sign" IDEIL_SUITE_TOOLCHAIN_DIR="$tc" /bin/bash scripts/identity.sh source "$res_dir/src" --inputs "$res_dir/BUILD-INPUTS.json" \
  --generator "$gen" --books "$((1 - nobooks))" --flavour "$flavour" --rsp "$binroot/.lake/build/bin/$gui_exe.rsp" --version "$version" --trusted-digest "$trusted" \
  ${audit_sum:+--figure-audit "$audit_sum"} \
  ${fp[@]+"${fp[@]}"})" || fail "the identity"
"${RD[@]}" identity "$id" >/dev/null || fail "the identity is not of the release's form"
echo "   $id"
# the bundle's description from the fixed key set of scripts/release-data.py (the committed
# mac/Info.plist must hold exactly it), with the checked version and identity
"${RD[@]}" plist mac/Info.plist "$app/Contents/Info.plist" --version "$version" --identity "$id" || fail "Info.plist"
/bin/cp -R vendor/katex "$res_dir/katex" && /bin/cp -R vendor/licenses "$res_dir/licenses" || fail "the licences"
if [ "$docs" = 1 ]; then /bin/mkdir -p "$res_dir/docs" && /bin/cp -R "$data/html-multi" "$res_dir/docs/html-multi" || fail "the manual"; fi
if [ "$nobooks" = 0 ]; then /bin/mkdir -p "$res_dir/books" && /bin/cp -R "$data/books/reference" "$res_dir/books/reference" || fail "the books"; fi
/bin/mkdir -p "$res_dir/library" && /bin/cp mac/library/catalogue.txt "$res_dir/library/catalogue.txt" || fail "the catalogue"
if [ "$docs" = 1 ]; then
  # the Proved Properties chapter: phase A's chapter folder removed from the bundle's copy (whatever
  # it holds, in any letter case), every page written from the verdict (no script, nothing loaded)
  "${PP[@]}" install "$res_dir/docs/html-multi" "$chapter" --origin "$origin" ${ptree[@]+"${ptree[@]}"} \
    --identity "$id" | /usr/bin/sed 's/^/   /'
  [ "${PIPESTATUS[0]}" = 0 ] || fail "the Proved Properties chapter"
fi
# the identity and the Source links, only in the files the phase-A manifest lists
"${RD[@]}" identity-html "$res_dir/Credits.html" "$id" >/dev/null || fail "the identity in Credits.html"
if [ "$docs" = 1 ]; then
  "${RD[@]}" identity-html "$res_dir/docs/html-multi" "$id" --manifest "$C/phase-a.manifest" --prefix html-multi/ \
    | /usr/bin/sed 's/^/   /' || fail "the identity in the pages"
  if [ "$mode" = release ]; then ref="blob/$commit"; else ref="$(/bin/bash scripts/identity.sh ref)"; fi
  links="$("${RD[@]}" srclinks "$res_dir/docs/html-multi" "$ref" --manifest "$C/phase-a.manifest" --prefix html-multi/)" \
    || fail "the manual's Source links: $links"
  echo "   the manual's Source links: $links"
  if [ "$flavour" = product ]; then
    # the comparison again on the bundle's manual, then the lead and the text of PILean for a label
    # that the release's audit gave, in the own page of each figure with a theorem
    audit_args "$res_dir/docs/html-multi" && "${RD[@]}" mark-audited "${fargs[@]}" | /usr/bin/sed 's/^/   /'
    [ "${PIPESTATUS[0]}" = 0 ] || fail "the labels of the figures in the bundle's manual"
  fi
fi
/bin/bash scripts/identity.sh stamp "$macos/IDEiL" "$id" || fail "the stamp"
take .lake/build/bin/ideil-engine "$macos/ideil-engine" || fail "the engine"
/bin/bash scripts/identity.sh stamp "$macos/ideil-engine" "$id" || fail "the stamp"
take .lake/build/bin/ideil-engine-rt "$macos/ideil-engine-rt" || fail "the launcher"
take .lake/build/lib/libideil_engine.dylib "$fw/libideil_engine.dylib" || fail "the engine library"
/bin/bash scripts/identity.sh stamp "$fw/libideil_engine.dylib" "$id" || fail "the stamp"
take .lake/build/bin/cad-entry "$macos/cad-entry" || fail "the CAD launcher"
take .lake/build/bin/cad-measure "$macos/cad-measure" || fail "the signed CAD helper"
take .lake/build/cad-inventory.json "$res_dir/cad-inventory.json" || fail "the CAD inventory"
take_libs "$res_dir/lean-libs" "$fw" || fail "the libraries that come with the app"
echo "   the libraries that come with the app: $(/usr/bin/du -sk "$res_dir/lean-libs" | /usr/bin/cut -f1) KiB of compiled modules, ${#lean_lib_files[@]} plugin(s)"
if [ "$gen" = 1 ]; then
  /bin/cp "$data/libideil_vbp.dylib" "$fw/libideil_vbp.dylib" || fail "the generator"
  /bin/mkdir -p "$res_dir/fonts" && /bin/cp -R "$data/fonts/newcomputermodern" "$res_dir/fonts/newcomputermodern" || fail "the fonts"
fi
for b in "$macos/IDEiL" "$macos/cad-entry" "$macos/cad-measure" "$macos/ideil-engine" "$macos/ideil-engine-rt" "$fw"/*.dylib; do
  if /usr/bin/otool -L "$b" | /usr/bin/grep -q /opt/homebrew; then fail "$b references Homebrew"; fi
  case "$b" in "$fw"/*|*/cad-measure|*/cad-entry|*/ideil-engine-rt) /usr/bin/otool -l "$b" | /usr/bin/grep -q LC_RPATH && fail "$b has an rpath" ;; esac
done
for b in "$macos/ideil-engine" "$macos/ideil-engine-rt" "$macos/cad-entry" "$fw"/*.dylib; do
  case "$b" in "$fw/libleancad_LeanKernel.dylib"|"$fw/libcadview_CadView.dylib") continue ;; esac
  sign_one "$b" "${b#"$app"/}" || fail "codesign $b"
done
take ".lake/build/bin/$tui_exe" "$out/ideil" || fail "the terminal editor"
# the terminal editor's worker: the bundle's, through relative links beside it (no program is copied)
"${PY[@]}" scripts/build-manifest.py beside "$out" "$app" --make | /usr/bin/sed 's/^/   /'
[ "${PIPESTATUS[0]}" = 0 ] || fail "the worker's links beside the terminal editor"
if [ "$flavour" = product ]; then
  /bin/bash scripts/product-check.sh static --source "$ck" "$app" "$out/ideil" | /usr/bin/sed 's/^/   /'
  [ "${PIPESTATUS[0]}" = 0 ] || fail "the product bundle holds test hooks"
fi
"${PY[@]}" scripts/build-manifest.py outputs "$app" "$res_dir/BUILD-OUTPUTS.json" --extra "ideil=$out/ideil" || fail "the output manifest"
sign_one "$macos/IDEiL" Contents/MacOS/IDEiL && sign_one "$app" Contents/MacOS/IDEiL \
  && /usr/bin/codesign --verify --deep --strict "$app" || fail "codesign"
/bin/bash scripts/identity.sh stamp "$out/ideil" "$id" && sign_one "$out/ideil" ideil || fail "the editor's stamp"
echo "   $(/usr/bin/du -sh "$app" | /usr/bin/cut -f1) $app; $(( $(/bin/date +%s) - t_c )) s"

if [ "$flavour" = test ]; then
  "${RD[@]}" check "$data" "$C/phase-a.manifest" || fail "test build changed"
  /bin/rm -f "$out/.cad-phase-a" && /bin/cp "$C/phase-a.manifest" "$out/.cad-phase-a" || fail "the test manifest"
  "${PY[@]}" "$here/cad-delivery.py" installed test "$tc" --app "$app" --terminal "$out/ideil" \
    --reference "$binroot/.lake/build/cad-inventory.json" || fail "the installed test CAD files"
  "${PY[@]}" "$here/build-manifest.py" check "$app" --current --extra "ideil=$out/ideil" || fail "the test manifests"
  if [ "$docs" = 1 ]; then
    "${PP[@]}" same "$res_dir/docs/html-multi" "$chapter" --origin test || fail "the test chapter"
  fi
  echo "release-build: OK $app (the test build: built in phase A's own copy of this checkout, not covered by the claim)"
  exit 0
fi

step "phase C: the product's own check on a copy (ideil --verify-build, sandboxed, scratch home)"
V="$R/v"; /bin/mkdir -p "$V/home" "$V/tmp" && /bin/cp -c -R "$app" "$V/${app##*/}" && /bin/cp "$out/ideil" "$V/ideil" || fail "the copy"
rl_sandboxed "$here/phase-a.sb" "$V" "$V" "$V" "$sealroot" "$tc" "$C" "$here" -- /usr/bin/env -i HOME="$V/home" \
  CFFIXED_USER_HOME="$V/home" TMPDIR="$V/tmp/" PATH=/usr/bin:/bin IDEIL_CONFIG=off "$V/ideil" --verify-build \
  | /usr/bin/sed 's/^/   /'
[ "${PIPESTATUS[0]}" = 0 ] || fail "ideil --verify-build on the copy"
/bin/rm -rf "$V"

step "phase C: the final verification (the last step that touches the artifacts)"
/bin/bash "$ck/scripts/sealed-build.sh" verify "$sealed" --commit "$commit" --digest "$seal_digest" ${allow[@]+"${allow[@]}"} \
  "${bundle_programs[@]#*=}" ${lean_lib_files[@]+"${lean_lib_files[@]}"} .lake/build/bin/ideil-product | /usr/bin/sed 's/^/   /'
[ "${PIPESTATUS[0]}" = 0 ] || fail "the sealed build changed"
"${RD[@]}" check "$data" "$C/phase-a.manifest" | /usr/bin/sed 's/^/   /'
[ "${PIPESTATUS[0]}" = 0 ] || fail "phase A's data changed"
# phase A's own tree is as it was taken: a process of phase A that still writes is found here
"${RD[@]}" check "$A/out" "$C/phase-a.manifest" | /usr/bin/sed 's/^/   /'
[ "${PIPESTATUS[0]}" = 0 ] || fail "phase A's tree changed after it was taken (a process of phase A is still running)"
final_check "$app" "$out/ideil" || fail "the bundle is not the checked build"
if [ "$mode" = release ]; then
  links="$(/bin/bash scripts/identity.sh links "$res_dir/docs/html-multi" 2>/dev/null)"
  [ "$docs" = 0 ] || [ "$links" = "blob/$commit" ] || fail "the manual's Source links name '$links', not blob/$commit"
  case "$(/bin/bash scripts/identity.sh read "$macos/IDEiL")" in *"commit ${commit:0:12},"*) ;; *) fail "the identity does not name the commit" ;; esac
  [ "$(clean_git rev-parse HEAD)" = "$commit" ] && [ -z "$(clean_git status --porcelain)" ] \
    || fail "the release checkout moved or is not clean after the build"
fi
if [ "$mode" = release ] || [ "$dmg" = 1 ]; then
  img="$out/IDEiL-$version-arm64.dmg"
  /usr/bin/tiffutil -cathidpicheck "$data/dmg/dmg-background.png" "$data/dmg/dmg-background@2x.png" \
    -out "$C/background.tiff" >/dev/null 2>&1 || fail "tiffutil"
  /bin/bash scripts/dmg-build.sh build "$app" "$img" --version "$version" --arch arm64 --background "$C/background.tiff" \
    || fail "the disk image"
  mnt="$C/mnt"; /bin/mkdir -p "$mnt"
  /usr/bin/hdiutil attach -quiet -readonly -nobrowse -noautoopen -mountpoint "$mnt" "$img" || fail "attach the image"
  echo "   the image, attached read-only at $mnt:"
  final_check "$mnt/IDEiL.app"; rc=$?
  /usr/bin/hdiutil detach -quiet "$mnt" || /usr/bin/hdiutil detach -quiet -force "$mnt"
  [ $rc = 0 ] || fail "the bundle inside the image is not the checked build"
fi
step "the release"
echo "release-build: trusted  $trusted (the trusted base; compare it with the reviewed commit's: --trusted-digest)"
echo "release-build: commit   $commit"
[ "$mode" = release ] && echo "release-build: tree     $tree (the source tree; the chapter's first page names it)"
echo "release-build: sealed   $sealed (seal $seal_digest)"
echo "release-build: phase A  manifest $pa_sum"
echo "release-build: identity $id"
echo "release-build: bundle   $app ($(/usr/bin/du -sk "$app" | /usr/bin/awk '{printf "%.1f MB", $1 / 1024}'))"
echo "release-build: binary   $app/Contents/MacOS/IDEiL: $(size_hash "$macos/IDEiL")"
[ -n "${img:-}" ] && echo "release-build: image    $img: $(size_hash "$img")"
echo "release-build: times    phase A $(( t_b - t_a )) s, phase B $(( t_c - t_b )) s, phase C $(( $(/bin/date +%s) - t_c )) s, all $(( $(/bin/date +%s) - t_all )) s"
echo "release-build: logs     $R/logs (with phase-a.manifest)"
if [ "$mode" = release ]; then
  # the final verification again, as an operator runs it after the release: after the clean-up, from
  # the release checkout, with the manifest kept in the logs, in a clean environment
  finish
  for artifact in "$img" "$app"; do
    rc_args=("$artifact" "$sealed" "$seal_digest" "$commit" "$R/logs/phase-a.manifest")
    [ "$artifact" = "$app" ] && rc_args+=("$out/ideil")
    echo "release-build: recheck  (cd $ck && bash scripts/release-build.sh --final-check ${rc_args[*]})"
    /usr/bin/env -i /bin/bash "$ck/scripts/release-build.sh" --final-check "${rc_args[@]}" | /usr/bin/sed 's/^/   /'
    [ "${PIPESTATUS[0]}" = 0 ] || fail "the final check run again after the release ($artifact)"
  done
fi
echo "release-build: DONE (nothing pushed, published or installed; signed ${sign/#-/ad hoc})"
}

main "$@"; exit $?  # one line: bash has read the exit before main runs
