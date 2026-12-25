# IDEiL-CAD.app: the GUI as a macOS application

`bash scripts/bundle-app.sh [--flavour product|test] [--test] [--dmg] [--install] [--no-docs]
[--no-books] [--no-generator]` builds the app. There are two flavours of one tree
(`docs/design/product-build.md`):

- the **product** (the default, `dist/IDEiL-CAD.app`): what a user gets. It honours no test hook
  (`Ideil.Rt.TestHooks`) and links none of the C test objects, which `scripts/product-check.sh static`
  checks before the bundle is signed. Only the product goes into a disk image or `/Applications`, and
  `--install` copies it there only when the user asks. Its programs and libraries come only from a
  **sealed build** (`scripts/sealed-build.sh`; `docs/design/proofs-package.md`, "The sealed build"):
  the proofs check and the product's build in one fresh private directory, from the checkout's tracked
  files and the packages' pinned revisions, never from the checkout's `.lake`. The assembly is
  `scripts/release-build.sh --bundle`, the release's three phases ("The release in three phases" of the
  same note): the untrusted steps in a sandbox first, in phase A's own copy of the checkout (its
  tracked files, a git index and clones of its build folders: the checkout itself is neither written
  nor read, so its build folders are not updated by a bundle), then the sealed build (in `IDEIL_SEALED_ROOT`,
  default the account's own temporary folder; the path is kept in `dist/.sealed`), then the assembly by
  trusted scripts, which ends by comparing every program of the bundle with the seal.
- the **test build** (`--flavour test`, `dist/test/IDEiL-CAD.app`): the same app with the hooks, for
  the suites and the bundle's own checks. Every assembly, in either flavour, ends with the check of
  the app's identity (`scripts/app_identity.py check-bundle`, below). `--test` builds it and opens
  it twice on a copy of `tests/fixtures/ok.lean` (as a document and with arguments) under the GUI
  lock and checks that each run drew a canvas; `scripts/mac-smoke.sh` runs that as one of its steps.

Nothing is downloaded: the manual, the bundled book and the blueprint generator are built from what is
on the machine (`scripts/docs-build.sh`, `scripts/books-build.sh`, `scripts/generator-build.sh` with the
checkouts named in `IDEIL_GENERATOR_SOURCES`), and a missing piece stops the build with its name;
`--no-docs`, `--no-books` and `--no-generator` leave a piece out.

## The app's identity

This app is IDEiL with a CAD workspace. It is installed and run beside IDEiL on the same Mac, so it
meets macOS and the home folder under names of its own, kept in one place, the Lean module
`Ideil/Core/AppIdentity.lean` (`Ideil.AppIdentity`):

| What | Value | Where it is used |
|---|---|---|
| name | `IDEiL-CAD` | `CFBundleName` and `CFBundleDisplayName`: the Dock, the application menu's title, Finder |
| bundle | `IDEiL-CAD.app` | the bundle's folder in `dist/`, `dist/test/` and `/Applications`; where the terminal editor, the manual and the Library look for the app |
| identifier | `io.github.eric-vergo.ideil-cad` | `CFBundleIdentifier`: macOS keeps the preferences domain, the saved window state, WebKit's data and the privacy permissions under it |
| executable | `IDEiL` | `CFBundleExecutable`, `Contents/MacOS/IDEiL` |
| folder | `ideil-cad` | the settings folder `~/.config/ideil-cad`, the cache folder `~/Library/Caches/ideil-cad`, the recovery folder `ideil-cad-recover` in the per-user temporary folder |
| About | `IDEiL with a CAD workspace` | Help: About IDEiL and the About panel's credits |

The bundle's description `mac/Info.plist` and the release's fixed key set (`scripts/release-data.py`,
`INFO_PLIST`) hold the same name, identifier and executable, and the scripts read the bundle's name
from the module (`python3 -I scripts/app_identity.py get bundle`). `python3 -I scripts/app_identity.py
check-source` checks that the three agree, that none of them is IDEiL's (`IDEiL.app`,
`io.github.eric-vergo.ideil`, `~/.config/ideil`), that `mac/Credits.html` starts the About panel with
the About line, and that the code names none of IDEiL's folders or its identifier (a short list of
files that name them on purpose, such as the home guard, is in the script with a reason for each); the
gates and `qa.sh` run it with its self-test (stage `app-identity`). `check-bundle <app>` checks a built
bundle the same way, and `bundle-app.sh` runs it on every bundle it assembles. The names of the code
stay IDEiL's: the programs (`ideil`, `ideil-gui`), the menu items (About IDEiL, Quit IDEiL), the
window's title, the `IDEIL_*` variables.

What the two apps share on purpose, because it is not the app's own: the Lean toolchains that elan
keeps (`~/.elan`), the build folders of the projects they open (`.lake/`), the per-process files in
the temporary folder (`ideil-stderr-<pid>.log` and the like, named after the process, not the app),
and the `IDEIL_*` variables. Both apps say they can open `.lean` files (`LSHandlerRank` Alternate);
Finder's Open With chooses.

## The disk image

In this repository `--dmg` is refused: the image holds the app as `IDEiL.app`, the name of the
installed IDEiL, so dragging it onto `Applications` would replace that app. For IDEiL itself, `--dmg`
(the product only) adds `dist/IDEiL-<version>-arm64.dmg`: a compressed (UDZO) image of an
HFS+ volume `IDEiL` holding `IDEiL.app` and an `Applications` link to drag it onto, in a designed
window: the Blueprint drafting sheet as the background (`.background/background.tiff`), both icons 128
points at (170, 168) and (470, 168) in a 640 x 400 window with every bar off, labels 14 points on plates
132 x 24 points from y 235, and the app icon as the volume's icon (`.VolumeIcon.icns` with the
custom-icon bit on the volume's root). It carries the same ad hoc signature and the same elan
requirement as the app (below).

`scripts/dmg-build.sh` builds it from the finished, signed bundle without Finder and without opening
the image: the art for the build's version and architecture, a blank read-write HFS+ image attached
under the build's own scratch folder in `/tmp` with `-nobrowse -noautoopen` (nothing is mounted under
`/Volumes`), the hidden flags and the custom-icon bit set by `chflags` and `xattr`, the layout written by
`scripts/dmg-layout.py`, then the compressed image, which `dmg-build.sh check` attaches read-only under
the same scratch folder and checks as shipped (the items, the link, the picture, the volume icon, the
app's signature, the layout read back by the independent reader `scripts/dmg-layout-read.py`); a trap
detaches every image on every exit. Beside the image it writes `IDEiL-<version>-arm64.dmg.sha256`
(`shasum -a 256 -c` in that folder checks a copy). `BUILD-OUTPUTS.json` describes the bundle inside the
image, not the image. The layout file and the picture are the same for the same sources; the image as a
whole is not byte-reproducible: HFS+ records the build's clock in the volume header and in every file's
dates, and the compressed chunks follow from those bytes. Finder's own rendering of the window (the
picture's fit, the label colours in Light and Dark appearance, whether the window's content is the full
640 x 400 points) is checked by eye by the user, since no tool or test opens a Finder window.

The background is drawn by `ideil-art dmg DIR --version V --arch A` (IdeilArt/Dmg.lean, with PILean) at
640 x 400 points, once at 1 and once at 2 pixels per point, in the app icon's colours; nothing of it is
committed. The `art-sync` stage of `scripts/qa.sh` (`ideil-art check`) compares the SHA-256 of both
renders, of the icon and of the Welcome mark with `tests/art/hashes.txt` and checks the label plates'
contrast (4.5:1 at least), position and glyph coverage. It checks the icon's rim, face colours, depth
and whole-pixel steps. The self-test changes a pixel and a hash, removes a picture, tries a missing
glyph, paints on and beyond the rim, swaps tone fractions, removes a top row and blends a pixel.
The build joins the backgrounds into the image's Retina TIFF
(`tiffutil -cathidpicheck`). Its lettering is drawn by the program (single-stroke drafting letters), so
no font is involved. `tests/build/dmg_layout_test.py` and `tests/build/dmg_build_test.py` (the `dmg-layout` and
`dmg-build` stages) test the writer, the reader and the build.

## How a release is cut

A bundle carries a build identity and Source links (`blob/<commit>`, on every page of the bundled
manual) that name the commit it was built from, so a release is built from a commit that is then
published, with a hash known before anything is built. `scripts/release-build.sh` makes that commit
from the published tree (`scripts/release-tree.sh`) and builds from it:

```
bash scripts/release-build.sh --log release.log <empty folder> --name NAME --email EMAIL --date DATE \
     [--books DIR | --no-books] [--no-docs] [--generator-sources LIST | --no-generator] \
     [--packages-from CHECKOUT] [--phase-a-builds CHECKOUT]
```

`DATE` is a form git reads without the local time zone, such as `--date '@0 +0000'` (seconds since
1970 and an offset, quoted because of the space) or `--date 2026-01-31T12:00:00+0000`.

Before anything else the script compares every file of `scripts/trusted-base.txt` in this checkout
with HEAD's (it stops on a difference) and prints the **trusted-base digest**, again at the end; it is
also recorded in the seal and in `BUILD-INPUTS.json`. Compare it with the digest of the commit that
was reviewed: `bash scripts/release-build.sh --trusted-digest <commit>` prints it without building.
A different digest means the scripts that judged this release are not the reviewed ones.

1. It exports the tree into the folder, each file from its blob (no attribute, filter or line-ending
   conversion of the checkout applies), and makes the one commit there with the given author and
   committer name, e-mail and date, the message `IDEiL <version>` (or `--message`), and no setting of the
   machine (no global or system git configuration, no signature, no hooks). The same export with the
   same values gives the same commit hash on any machine: `--commit-only` prints it and stops, so the
   hash is known before anything is built or pushed. The scripts it runs must be the commit's.
2. **Phase A**, before any sealed build exists: the release check, the pictures (`ideil-art`), the
   manual, the book and the generator, each in the sandbox of `scripts/phase-a.sb`, in a copy of the
   exported commit. A step writes only its own folder; the sealed build's folder, the toolchain, the
   scripts and the account's home and preferences are out of reach, and so are reads of the home (but
   the Lean toolchains), of the shared temporary folder, of other volumes and of the account's temporary
   folder (but its own tree), the network, every system service but three kinds (user lookups, the
   temporary folder's path, the log), and signals to the release. The trusted
   `scripts/release-data.py` then copies the phase's output into a private folder: only plain files and
   folders with plain names, hashed as they are copied, with a manifest. A process of the phase that
   stays is reported and refused when the release sees it, and is confined by the sandbox when it
   does not.
3. **Phase B**: the sealed build of the commit (`scripts/sealed-build.sh build --commit`): every file of
   the toolchain against `scripts/toolchain-pins.txt`, then the proofs check and the product's programs
   in one new private directory, which must end PASS. The export takes only Lean sources, the sources
   in `c/` and a short list of files (no build folder, hidden file or compiled file), the build folders
   start empty, and no folder of Lean's search path but the toolchain's holds a name of a toolchain
   root (`Init`, `Std`, `Lean`, `Lake`), before and after the build. The pinned packages come from the git objects of
   an existing checkout's package folders (`--packages-from`): sources only, nothing fetched.
4. **Phase C**, trusted scripts and system tools only (each by its absolute path): the proofs stage (the
   committed generated files must be the verdict's, the self-test, con-leche's check), the version the
   sealed build compiled (it must equal the one read from the commit), the bundle from the sealed
   programs and the checked data, the manual's Proved Properties chapter (phase A's chapter folder
   removed, every page written from the verdict by `scripts/proved-pages.py`: each theorem, its
   statement as Lean printed it in the verdict's process in a box under a caption only the script
   writes, its docstring in a separate box marked as the authors' and not checked, and its axioms;
   no script), the
   identity,
   `Info.plist` from a fixed key set with that version, the product check, the signature (the programs with the hardened runtime), `ideil
   --verify-build` on a copy in the sandbox, and last the **final verification**: every program of the
   bundle and the terminal editor beside it is compared with the seal's normalised digest of its sealed
   file (the signature cut off and the identity slot reset) and its signature with the release's policy
   (its flags and entitlements), the data with the phase-A manifest, phase A's own folder with the same
   manifest, the bundle with its `BUILD-OUTPUTS.json`, every file of the chapter with the pages the
   verdict gives; then
   the disk image is built, attached read-only and checked the same way. In both, the chapter is also
   checked with the reader's own command (below). Only then it prints the commit hash, the source
   tree, the sealed directory and its seal's digest, the identity, and the size and SHA-256 of the
   executable and of the image. Last, after its clean-up, it runs `--final-check` (below) on the image
   and on the bundle, as an operator runs it afterwards.

The script pushes nothing, adds no remote, installs nothing and never opens the app. Run it with
`--log release.log` as its first option, as above: its whole output then also goes into
`release.log` (a new file; an existing one is refused), and its exit status stays the release's own.
Then read the bundled manual in the two browser engines: `<python> scripts/site-browser-check.py
<folder>/dist/IDEiL-CAD.app/Contents/Resources/docs/html-multi`, with a Python that has the package `playwright`
with its WebKit and Chromium (the script's header gives the commands that make one). It checks that no page
is wider than a phone's window and that the search box works in both. It needs `site-browser-check: PASS`
as its last line; the exit status 2 means that it did not run, which is not a pass.

Publish only when both commands exit with status 0 and the last line of `release.log` starts with
`release-build: DONE`. Publishing is then done by hand: push that one commit (the folder's `main`, a commit without a parent) to the public repository
under a tag of its own; make a release of that tag whose notes name the commit, its source tree
(the `tree` line the script prints, which the chapter's first page also names) and the
trusted-base digest (the `trusted` line, also `trusted_base_sha256` in the app's
`Contents/Resources/BUILD-INPUTS.json`), which a reader compares before running any script of the
source; and attach to it the
image, its `.sha256` and `release.log` (the trusted-base digest, the commit, the tree, the seal, the
binary's and the image's hashes, the final verification and its run again). The release keeps the
phase-A manifest in its logs folder, so `bash scripts/release-build.sh --final-check <image or
bundle> <sealed directory> <seal digest> <commit> <logs>/phase-a.manifest`, run from the release
checkout while the sealed directory exists, repeats the final verification; the script prints that
command. It runs only in a checkout that has the commit checked out, with every file of the trusted
base and `manual/proved-chapter.json` as the commit has them: it refuses another checked-out commit
and a changed file before it checks anything.
The bundle is signed ad hoc; a signature with a Developer ID and notarization
are not part of this script (they need a Developer ID certificate, and re-signing changes the image's
hash, so they come before the image is published). The bundled programs are the bytes the proofs check
judged: the final verification compares each with the seal manifest's normalised digest, in the bundle
and inside the image, against a seal whose digest the release kept from the sealed build. This holds
while no other process of the building account writes the sealed directory, the toolchain or the
release's output during the release. The rest of the bundle is data (the pictures, the manual, the
book, the fonts from phase A; the catalogue, the licences and the source from the commit), and the
blueprint site generator, a library that only the shared-runtime launcher loads, in its own process,
built in phase A from its own pinned packages: the release checks that these are the bytes phase A
wrote, not what they contain, and the proofs check says nothing about them. The pages under the
manual's `Proved-Properties/` are the release's own, written from the verdict, and the final
verification printed by the release says that each of them, in the bundle and in the image, is the
page the verdict gives. The app opens them (Help ▸ Proved Properties) as ordinary pages of the manual
and makes no claim of its own about them: its code is product source, outside the trusted base, so
nothing the app shows tells the release's chapter. A reader checks it from the release's source: the
chapter's first page names the source tree, the release notes name the commit and the trusted-base
digest; in a checkout of that commit `bash scripts/release-build.sh --trusted-digest <commit>` must
print that digest before any other script runs, then `python3 -I -S scripts/proved-pages.py same
"<app>/Contents/Resources/docs/html-multi" manual/proved-chapter.json --origin release --tree <tree>` compares every file of the app's chapter
with the pages that file gives, and `bash scripts/proofs-check.sh` checks that file against a new
sealed build (the steps and what each needs: [Check the proved chapter
yourself](#check-the-proved-chapter-yourself)). Except for the build footer, the pages of each group are byte for byte those of the chapter published for the same
source tree; the first page differs in its first paragraph, which names who wrote the pages. The
chapter's first page says all this. Every other page of the manual is documentation, not a checked claim (a page can show a link named
"Proved Properties" that goes elsewhere, or a check mark in its own content). Only the release carries
this claim: the
gate's proofs stage runs in the developer's account beside unsandboxed tests, so its PASS is a
development check, and the published site carries none.

**Signing.** The release signs ad hoc, and each program with the hardened runtime (the dynamic loader
then ignores every `DYLD_*` variable). The GUI has no entitlement. The engine, its shared-runtime
launcher and the terminal editor have one, `com.apple.security.cs.disable-library-validation`: they load
the Lean toolchain's libraries, the engine library, the generator and Lake's plugins, which no team of
IDEiL's signs, and an ad hoc signed program with the hardened runtime refuses all of them otherwise.
The test flavour keeps the plain ad hoc signature (its suites insert a guard library). A Developer ID
signature must keep the same options and entitlements. `--no-books` leaves the book out
(the release has no other way to the built Reference than `--books DIR`).

## Check the proved chapter yourself

A reader of a release checks its Proved Properties chapter from the public source, in three parts:
first, that the scripts that judge the release are the reviewed ones (the trusted-base digest); then
the app's chapter against the committed verdict file `manual/proved-chapter.json`; then that file
against a new sealed build of the same source.

What you need:

- a Mac with Apple silicon and macOS, with the Xcode command line tools (`xcode-select --install`)
  or Xcode: they give `/usr/bin/cc`, `/usr/bin/git` and `/usr/bin/python3`;
- a macOS 26 SDK that the Lean toolchain's linker reads, in `/Library/Developer/CommandLineTools/SDKs`
  or in `/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs` (the
  macOS 26 command line tools and Xcode 26 have one; Xcode 27 alone is not enough: that linker does
  not read the library stubs of the macOS 27 SDK). Either the command line tools or Xcode may be the
  selected developer directory (`xcode-select -p`): the sealed build compiles C with `/usr/bin/cc`,
  and links the app against the newest SDK of those two folders that the linker reads, the same one
  for either selection; no variable of your shell changes that. When no SDK there is usable, the
  build stops and names each SDK it found and why it cannot be used (`docs/design/mac-bundle.md`,
  "The SDK");
- git, `python3` (the command line tools have both) and the network, for the clone and the packages;
- elan, with the Lean toolchain that the commit's `lean-toolchain` names installed in `~/.elan` (the
  default place). The sealed build compares every file of that toolchain with
  `scripts/toolchain-pins.txt` before it runs any of them, and stops with each file that differs,
  is missing or is extra named;
- free disk space: about 8 GB (measured: about 0.5 GB for the clone with its packages, up to about
  5 GB for the sealed build while it runs, which it removes at the end, and about 2.5 GB for the
  toolchain when elan does not have it yet);
- the app of the release (below, `<app>` is its path, for example `/Applications/IDEiL-CAD.app`; keep the
  quotes in the commands, the path can hold a blank), and from the release notes the commit, the
  source tree that the chapter's first page also names, and the digest of the trusted base, which
  the app also holds (`trusted_base_sha256` in `<app>/Contents/Resources/BUILD-INPUTS.json`).

The commands, in order, in a new folder:

```
git clone https://github.com/eric-vergo/IDEiL-CAD.git ideil-check
cd ideil-check
git checkout --detach <commit>
git rev-parse 'HEAD^{tree}'
bash scripts/release-build.sh --trusted-digest <commit>
plutil -extract trusted_base_sha256 raw -o - "<app>/Contents/Resources/BUILD-INPUTS.json"
elan toolchain install "$(cat lean-toolchain)"
bash scripts/fetch-packages.sh
python3 -I -S scripts/proved-pages.py same "<app>/Contents/Resources/docs/html-multi" \
  manual/proved-chapter.json --origin release --tree <tree>
bash scripts/proofs-check.sh
```

- `git rev-parse` prints the source tree: it must be the tree that the chapter's first page names.
- `release-build.sh --trusted-digest` is the first script of the checkout to run. It prints
  `release-build: trusted base <digest> (<n> files, the commit <commit>; this checkout's trusted
  files are the commit's)`: the digest of every file that `scripts/trusted-base.txt` lists at the
  commit, read from the commit's git objects (no replace ref, no graft), after it has compared each
  of those files in your checkout with the commit's, byte for byte. It builds nothing and writes
  nothing. The digest must be the one the release notes give, and the one that `plutil` prints from
  the app. Take the digest you compare with from the release notes or the app, never from the
  checkout you check.
  - What equal digests give: the scripts and files that judge the release (the scripts you run
    next, `fetch-packages.sh`, `proved-pages.py` and `proofs-check.sh` among them, the sealed build,
    the checker's sources, the pins) are byte for byte the list that was reviewed for the release,
    and the copies in your checkout are those files.
  - What they do not give: that those scripts are correct (that is what their review is for), or
    anything about a file outside the list.
  - `--trusted-digest` is itself a script of the checkout (`release-build.sh` is on the list). A
    copy that a hostile checkout changed can print any digest. If you do not trust the checkout
    before this comparison, read `release-build.sh` up to its function `trusted_base` (the inline
    Python that computes the digest) before you run it, or compute the digest without the
    checkout's scripts: the SHA-256 of the bytes `ideil-trusted-base/1` and a newline, then, for
    each line of `scripts/trusted-base.txt` (as the commit has it) that is not empty and does not
    start with `#`, in order: the line and a newline, then for each file of the commit whose path
    is the line, or starts with the line when the line ends with `/`, in the order of the bytes of
    their paths: the path, a zero byte, the file's size in bytes as decimal digits, a zero byte and
    the file's bytes. The program at the end of this section does that with git and Python alone.
- `scripts/fetch-packages.sh` makes `.lake/packages/<name>` for each git package of `lake-manifest.json`:
  a new git repository with every object of the pinned revision and its history, fetched from the
  manifest's URL (a partial clone that `lake build` made is completed; any other folder there is
  refused and left as it is). It prints each package with its URL, revision and size, then checks the
  folders as the sealed build does and ends `fetch-packages: PASS`. It is on the trusted-base list,
  so the digest above covers it. It refuses `.lake` or `.lake/packages` as a symbolic link, a
  manifest entry with a character outside printable ASCII, and every git setting that starts a
  program for a fetch (credential helpers, askpass). The sealed build checks the packages again
  itself (`git fsck --strict` at the pinned revision on a copy of their objects, and the digests of
  their lakefiles and manifests in `scripts/dependency-pins.txt`). A partial clone does not pass that
  check, so the sealed build cannot use the folders that `lake build` alone makes.
- `proved-pages.py same` passes with the line `proved-pages: every page of Proved-Properties/ is the
  verdict's, and no other file or folder is there`.
- `scripts/proofs-check.sh` makes the sealed build in a new private folder under the account's
  temporary folder (`getconf DARWIN_USER_TEMP_DIR`), with no network, and removes it at the end. A
  pass prints `proofs: the generated files equal the verdict's (manual/Manual/ProvedProperties.lean
  manual/proved.tsv manual/proved-subjects.tsv manual/proved-chapter.json)` and ends with the line
  `proofs: PASS (sealed <digest>)`.

The trusted-base digest without the checkout's scripts: type this program in, or read it before
you run it, in the checkout, with the commit as its argument. It reads the commit's git objects,
not your working files, so `git status` must also show no change.

```
python3 -I -S - <commit> <<'EOF'
import hashlib, os, subprocess, sys
env = {"PATH": "/usr/bin:/bin", "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_NOSYSTEM": "1",
       "GIT_NO_REPLACE_OBJECTS": "1", "GIT_GRAFT_FILE": "/dev/null"}
git = lambda *a: subprocess.run(["/usr/bin/git", *a], env=env, check=True,
                                capture_output=True).stdout
c = git("rev-parse", "--verify", sys.argv[1] + "^{commit}").decode().strip()
lines = [l for l in git("cat-file", "blob", c + ":scripts/trusted-base.txt").decode().split("\n")
         if l and not l.startswith("#")]
paths = [r.split(b"\t", 1)[1].decode() for r in git("ls-tree", "-r", "-z", "--full-tree", c).split(b"\0") if r]
h = hashlib.sha256(b"ideil-trusted-base/1\n")
for l in lines:
    h.update(l.encode() + b"\n")
    for p in sorted((p for p in paths if p == l or (l.endswith("/") and p.startswith(l))), key=str.encode):
        d = git("cat-file", "blob", c + ":" + p)
        h.update(p.encode() + b"\0" + str(len(d)).encode() + b"\0" + d)
print(h.hexdigest())
EOF
```

## Check the labels of the manual's figures yourself

The chapter Figures of Proved Statements of the manual shows seven pictures with the label "Linked
theorem, an unconditional equation of the figure". The release ran PILean's audit on them before it
assembled the app, and stopped if the audit gave another label; each figure's own page says so and says
what that audit does not check. It kept the audit's output as `figure-audit.txt` in its logs, and the app
holds its digest (`figure_audit_sha256` in `Contents/Resources/BUILD-INPUTS.json`). That is the
publisher's check. The label is outside the proofs check above: you establish it yourself with PILean's audit, a program of the image
library PILean (`https://github.com/eric-vergo/PILean`) that you get and build yourself. The whole
procedure, what the audit establishes and what it leaves out are in `docs/proved/FIGURES.md` ("Run
the audit yourself") and on each figure's page ("Establish a label yourself"). In short, with the
checkout of the commit from the section above and a PILean checkout at a revision you choose:

```
(cd <pilean> && lake build pilean-audit)
bash scripts/figure-audit.sh prepare <out> --pilean <pilean>
```

`<out>` is a new folder outside your private folders. `figure-audit.sh` is not one of the trusted
scripts of the digest above: read it first. It builds the module of the figures (`lake build
Manual.Figures.Proofs` in `manual/`, which fetches the manual's nine pinned packages, about 50 MiB,
and runs the project's code as you), copies the compiled files into `<out>`, and prints one command
line. Start that command yourself, in a new terminal: it runs your `pilean-audit` from an empty
environment on the copies and writes `<out>/audit.txt`. Its last line for the seven figures is

```
summary: figures=7 ok=7 established=7 not-established=0 differences=0 not-registered=0 not-listed=0 refused-links=0 not-classified=0 refusals=0 subset=no self-check=no exit=0
```

with a line `ok: "IdeilManual.Figures.Proofs.<name>" linked` for each figure, followed by the
statement that the audit established: compare it with the statement on the figure's page. Any other
last line, `self-check=yes`, or an exit code other than 0 establishes nothing. The audit checks each
theorem and its proof with the Lean kernel, and draws each picture to check that every mark can be
seen; it does not check the pages.

## What is inside

| Path | What it is |
|---|---|
| `Contents/MacOS/cad-entry`, `Contents/MacOS/cad-measure` | the CAD launcher and the separate measuring program |
| `Contents/Frameworks/libleancad_LeanKernel.dylib`, `Contents/Frameworks/libcadview_CadView.dylib` | kernel and command plugins |
| `Contents/Resources/lean-libs/`, `Contents/Resources/cad-inventory.json` | compiled modules, the library list and the verified CAD file identities |
| `Contents/MacOS/IDEiL` | `lake build ideil-gui-product` (the test build: `ideil-gui`), renamed; the executable that `CFBundleExecutable` names, which macOS starts for the app (the other programs of this folder are its helpers). Its start-up Cocoa code is `c/ideil_gui_cocoa.m`. It links system frameworks only (AppKit, Metal, WebKit) |
| `Contents/MacOS/ideil-engine` | the built-in engine worker (`ideil-engine --serve`), statically linked: the supervised engine's fallback |
| `Contents/MacOS/ideil-engine-rt` | the shared-runtime worker's launcher (`c/ideil_engine_rt.c`, plain C, system libraries only, no rpath) |
| `Contents/Frameworks/libideil_engine.dylib` | the engine library the launcher runs on the installed toolchain's shared runtime, after the supervisor checked that runtime against the hashes compiled into the app (`docs/design/engine-worker.md`) |
| `Contents/Frameworks/libideil_vbp.dylib` | the blueprint site generator (verso-blueprint's `vbp` from the project's forks at the revisions `generator/lake-manifest.json` pins), built offline by `scripts/generator-build.sh` and run by `ideil-engine-rt` after the same runtime check |
| `Contents/Resources/IDEiL.icns`, `logo.png`, `file-icons.bin` | drawn by `ideil-art` from Lean values (IdeilArt/, with PILean; a solid turnstile with a gold gradient on the front, lighter tops and darker sides on a teal-to-navy tile): the icon set (`ideil-art iconset`, joined by `iconutil`; `CFBundleIconFile`), the Welcome page's mark and the manual's logo (`.lake/build/art/logo.png`) and the drawn file icons the Explorer, tabs and breadcrumbs show (`.lake/build/art/file-icons.bin`); `art-sync` fails when a picture is not what `tests/art/hashes.txt` records |
| `Contents/Resources/codicon.ttf` | `vendor/codicons/codicon.ttf` (CC BY 4.0), the pixel chrome's icons |
| `Contents/Resources/katex/` | KaTeX 0.19.1's fonts (OFL 1.1) and KaTeX's MIT licence, which also covers the KaTeX-derived layout LeAnTeX compiles into the app; the formulas are laid out in Lean by LeAnTeX, so no KaTeX page, script or style sheet is shipped |
| `Contents/Resources/licenses/` | `vendor/licenses/`: the licence texts of IDEiL and of every third-party component in the bundle, with its index |
| `Contents/Resources/Credits.html` | `mac/Credits.html`, the credits About IDEiL shows, starting with the app's About line (`Ideil.AppIdentity.about`) |
| `Contents/Resources/docs/html-multi` | this manual, built by `scripts/docs-build.sh`; Help ▸ Documentation serves it |
| `Contents/Resources/books/reference` | the Lean Language Reference for 4.36.0, the one bundled book, built offline by `scripts/books-build.sh`; served with the manual |
| `Contents/Resources/library/catalogue.txt` | `mac/library/catalogue.txt`: the Library's rows |
| `Contents/Resources/src/` | the source the app was built from, with its `MANIFEST`; the manual's source links open it read-only |
| `Contents/Info.plist` | `mac/Info.plist` with the version from `Ideil/Core/Version.lean` and the build identity; declares the `.lean` document type and folders, so the app appears under Open With |
| `Contents/Resources/BUILD-INPUTS.json`, `BUILD-OUTPUTS.json` | `scripts/build-manifest.py` (`docs/design/build-manifests.md`): what went into the build and the hash of every file that came out (programs with the signature cut off and the identity slot reset); `bundle-app.sh` checks the signed bundle against both and refuses a binary holding a `/Users/` path other than the Lean toolchain's own. Verify This Build checks the app against them |

The app is signed ad hoc (named signing overrides are refused). It runs
on the Mac that built it; a copy downloaded or built on another Mac is not notarized, so Gatekeeper
refuses its first launch: on recent macOS versions the user allows it in System Settings ▸ Privacy &
Security ▸ Open Anyway, on older ones with a right click and Open (`spctl -a` rejects the bundle either
way).

## What is not inside

The Lean toolchain. Editing, saving and recovery work without elan or Lean. For its own checks,
IDEiL uses Lean 4.36.0 from an explicit `LEAN_SYSROOT`, the matching installation under elan or a
direct installation on an absolute `PATH` entry. The lookup starts no program. An invalid explicit
root stops the lookup. If the required Lean is unavailable, the tab reports why it has no engine.
A project with its own installed foreign toolchain can still use its external server. The supervised
engine checks its shared runtime against the hashes the build recorded. The second check also needs
the recorded `con-leche` program.

The terminal editor. `bundle-app.sh` writes it beside the app (`dist/ideil`, the product build of the
terminal editor, stamped with the same identity), not into it. Beside it are four relative symbolic
links into the bundle: `dist/ideil-engine` to `IDEiL-CAD.app/Contents/MacOS/ideil-engine`,
`dist/ideil-engine-rt` to the launcher, `dist/libideil_engine.dylib` to the engine library and
`dist/lean-libs` to `Contents/Resources/lean-libs`
(`scripts/build-manifest.py beside`). So `dist/ideil` finds the app's worker beside its own executable and
runs the supervised engine with the same worker as the app: one binary, one signature, no second copy.
Links rather than copies: a copy would be a second binary to stamp, sign and keep the same. The links are
outside the bundle, so the bundle's signature does not cover them and they change nothing in it; macOS
checks the signature of the file a link leads to when it starts it. A copy of the `dist` folder (`cp -R`,
the Finder) keeps them. The disk image holds only the app, not the terminal editor. The provenance step of
the bundle (`--provenance-only`, run after every build) checks that each link is relative and leads to the
bundle's own file. Help ▸ Verify This Build checks the program files (`dist/ideil` among them), not
the four links beside it: the links are checked when the bundle is built. When `dist/ideil` is moved away from the app (alone, or with links that then lead
nowhere), it finds no worker: it checks files with the embedded engine, in its own process, and says so once
on the message line when it starts ("Supervised engine unavailable (ideil-engine (the engine worker) not
found beside this program): using the embedded engine. Lean runs inside the editor's own process: one file
is checked at a time (a hidden tab is checked again when shown), the Scratchpad runs no #eval or #cad, no
restart stops a computation that does not end, and a crash in a file's code ends the editor"; `Ideil/UI/EngineBridge/Config.lean` `supervisedFallbackMessage`). The
terminal editor of a checkout (`.lake/build/bin/ideil`) has the worker beside it too.
What a person checks by hand on a real bundle is in `docs/hand-tests/bundled-terminal.md`.

## How a launch works

Finder starts an application with no arguments and delivers the file to open as an Apple Event, which
the Lean `main` and the window never see. The GUI binary handles it itself, on the main thread, before the
Lean thread starts (`c/ideil_gui_cocoa.m`, called from the entry point `ideil_gui_entry`; only when the
binary runs from inside a `.app`):

1. With arguments (`open IDEiL-CAD.app --args f.lean`, or `IDEiL-CAD.app/Contents/MacOS/IDEiL
   --engine external f.lean` from a shell) Cocoa is not started here.
2. Otherwise it runs `NSApplication`. An open-document event (`open -a IDEiL f.lean`, Open With, a
   file or a folder dropped on the Dock tile) arrives through `application:openFiles:` before launching
   finishes. When `applicationDidFinishLaunching:` comes without one, `[NSApp stop:]` ends that run loop.
3. It puts IDEiL's own toolchain's `bin`, `~/.elan/bin` and Homebrew on `PATH` (for the terminal
   panel's shell), changes to the folder (or the file's directory), and starts the Lean `main` with the
   document as its argument, or with none. The native window then finds `NSApplication` already
   finished launching and keeps it.
4. From the first frame on, `c/ideil_gui_open.m` is the handler of the open-documents Apple Event, so a
   document sent to the **running** app (`open -a IDEiL x`, a Dock or Finder drop, Open With) is queued
   and read each frame (`Backend.pollOpen` → `AppMsg.openPaths`): a folder becomes the workspace, a file
   opens as a tab (with no folder open, its project or folder first).
5. In Lean: no argument → the **Welcome** tab (Open Folder…, Open File…, New File, the recent projects
   and files); the workspace root is the working directory, except `/` (a Finder launch): no folder
   until one is opened. A folder argument is the workspace root (its Lake workspace when it is inside
   one). `File ▸ Open Folder…` / `Open File…` show the native `NSOpenPanel`; `File ▸ Open Recent…`,
   `Close Folder` and `View ▸ Welcome` complete the cycle. Workspace trust asks about a folder before
   any of its code runs (the manual's Workspace Trust).

## Menu bar and activation

After the window opens, the app sets the regular activation policy and activates itself, and builds the
menu bar from `IdeilGui/Menu.lean` (`c/ideil_gui_menu.m`): the native application menu, which macOS
titles **IDEiL-CAD** after the bundle's name (About IDEiL, Hide
IDEiL Cmd-H, Hide Others, Show All, Quit IDEiL Cmd-Q), then the shared command menus of
`Ideil/UI/MenuTree.lean` — **File**, **Edit**, **View**, **Go**, **Lean**, **Git**, **Blueprint**,
**Terminal** — the native **Window** menu (Minimize Cmd-M, Zoom, Bring All to Front), and **Help**
(Documentation, Library, Key Reference, Verify This Build, the native About IDEiL; AppKit adds the search
field). AppKit adds Enter Full Screen to View. The manual's Command Reference ("The Menus", generated by
`scripts/docs-reference.sh`) lists every entry with its key and command. Choosing an item closes any open
palette, prompt, popup or the key reference, then runs the command as its key would.

AppKit fires a command item on its key equivalent before the native view sees the key, so such a firing is marked
and turned back into the key itself (`IdeilGui.Menu.eventOf`): the editor sees exactly what it would
without the menu, so Cmd-V in the find bar pastes into the query, Cmd-K chords work, and the terminal
panel gets its keys. Hide, Hide Others and Minimize keep their native key equivalents; Quit IDEiL runs
IDEiL's own quit, which writes the recovery copies and quits without a question (it asks only when a
copy could not be written, when a terminal command is running, or with `askToSaveOnQuit = on`).
`scripts/mac-menu-check.sh [app]` launches the app under the GUI lock and checks the menu bar, View ▸
Toggle Sidebar, File ▸ Save and IDEiL ▸ Quit through real menu clicks.

The GUI then behaves as documented in `IdeilGui/Main.lean`: `IDEIL_ENGINE`,
`IDEIL_CHECKER` and the `#eval` guard apply (`open --env NAME=value ...` passes them through). With
`IDEIL_GUI_STDERR=log` stderr goes to a new `$TMPDIR/ideil-gui-stderr-<pid>.log` (in the private
per-user folder, never the shared `/tmp`; `-<pid>-<n>.log` when the name is taken), removed at exit when
nothing was written; unset, the inherited stderr stays. The per-process files
(`ideil-gui-targets-<pid>.txt`, `ideil-gui-geometry-<pid>.txt`) go at every exit, and at start those of
a dead process older than a day (`Launch.cleanStale`, exact names only).

## In the window

The window is composed like VS Code's floating panels: a 32 pt title row (the `≡` menu, back and
forward, the command center, the layout toggles), the activity bar (Explorer, Search, Source Control
with its badge, Blueprint, Documentation, the gear), the side bar (EXPLORER and OUTLINE), the editor
groups (tab strips with icons, close buttons and dirty dots, breadcrumbs, the text in Menlo 12 with an
18 pt line), the infoview, the panel (Problems, Search, References, Build, Terminal, Scratchpad, …), the
status bar, overlay scroll bars, the quick pick, menus, dialogs, the find widget and notifications, all
drawn in window points by the app's pixel chrome (`IDEIL_PX_CHROME=off` draws the cell grid alone). The
manual's User Guide describes every part; what is specific to the app:

- **HiDPI.** The window is created with `FLAG_WINDOW_HIGHDPI`; the font is loaded at its point size ×
  the window's scale; on a Retina display a cell is 14 × 36 px (7 × 18 pt). Zoom (Cmd-= / Cmd-- /
  View ▸ Reset Zoom) changes the editor font by 1 pt between 6 and 40 pt.
- **Frames.** A frame is drawn only when something changed; frames that follow each other are paced to
  the display's refresh rate (120 Hz on a ProMotion display), and an idle window uses no CPU.
- **Pointer.** An I-beam over text and the find bar, resize arrows over the dividers, a hand over
  buttons and links.
- **Glyphs.** All text is drawn with CoreText. Characters Menlo lacks come from the font CoreText's
  cascade picks for them, as in other Mac apps; a character no font has shows as `?`.
- **Title.** `name — IDEiL`, with ` •` after the name while the active tab has unsaved changes; names
  IDEiL did not write show markers for invisible, bidirectional and control characters.
- **Closing.** The window's close button quits as Cmd-Q does: the unsaved tabs are kept as recovery
  copies, flushed to the disk, and restored with a notice on each tab at the next start.

## Web tabs and the blueprint viewer

Web pages open in tabs of the main window: a native `WKWebView` covers the tab's page area under a
toolbar row `◀ ▶ ⟳ │ path │ Lean │ Open in Browser │ ⧉ Detach`. They behave like other tabs: one per
editor group is shown (two pages side by side in a split), they follow window resizes, and Cmd-W, the
tab's `×` or View ▸ Close Web View close them. While a quick pick, the palette, a menu drawn in the
window or a dialog is open the page is hidden (the overlay is drawn where it was). The manual's Web Tabs
section has the rules for links (what acts after a press in the page, which pages may open files or put
code into the Scratchpad, which addresses open outside IDEiL).

- **Keys with the page focused** (after a click in it): Cmd-C/V/X/A/Z/Shift-Z act on the page; Cmd-F
  opens a find bar at the page's top right; Cmd-W, Cmd-P, Cmd-Shift-P, Cmd-B and the other IDEiL keys
  work as in the editor; Cmd-Q, Cmd-H, Cmd-M go to the menu bar. A click on the editor gives the keys
  back to it.
- **Its own window** (`⧉ Detach`, View ▸ Move Web Page to New Window): the same page (its history and
  scroll) moves into a window with `◀ ▶ ⟳ Lean Dock`; Dock (or View ▸ Dock Web Page) brings it back as a
  tab; closing that window closes the page.
- **Sites IDEiL serves** — this manual and the bundled books (Help ▸ Documentation), a project's
  blueprint (Blueprint ▸ Open), a site generated from a project's build — come from IDEiL's own
  in-process server on loopback, under a random path token and a content policy; a project's site only
  in a folder the user trusts.
- **The terminal `ideil`**: Blueprint: Open shows the site in a standalone viewer window (`ideil-gui
  --viewer <url>`, or `--viewer -` with the address on standard input: one page, `◀ ▶ ⟳ Lean`, Quit
  and Close in its menu bar) when a window server is there (`launchctl managername` is `Aqua`, not over
  ssh); its `Lean` links jump in the terminal. Otherwise (or with `IDEIL_VIEWER=off`) the browser opens
  and the message says why.
- A page that cannot load keeps its address; the message says `Cannot load <path>: <reason> (⟳ tries
  again)` and ⟳ loads it again.

WebKit's helper processes end with the app. `IDEIL_WEB_TRACE=1` logs every view call and page event with
timestamps on stderr (`web <ms> show 1 <url> x y w h`, `done 1 <url>`, `jump 1 lean:decl/…`). Scripted
shots composite the page snapshot at the tab's rect (`ideil_gui_shot_overlay`), so test-build shots show
page content; `scripts/mac-drive.sh webwindow` / `webshot` find a detached page's window or the viewer.

## Privacy prompts and the terminal

macOS asks once per app identity before a process reads `~/Documents`, `~/Desktop`, `~/Downloads`,
removable volumes or network shares ("“IDEiL” would like to access files in your Documents folder").
The shell in the terminal panel runs as part of IDEiL, so a command such as `ls ~/Documents` (or opening
a project there) waits inside `open()` until the prompt is answered: the terminal looks hung and IDEiL
cannot tell (the kernel has not returned yet). The prompt is shown by UserNotificationCenter, sometimes
on another display or behind other windows. Answer it (Ctrl-C in the terminal ends the waiting command);
System Settings ▸ Privacy & Security ▸ Files and Folders lists the grant afterwards. The engine worker is
covered by the same identity, so a project under `~/Documents` can stall the worker too: the status bar
then says `supervised ○ (worker not responding: …)` after `IDEIL_WORKER_HELLO_MS` (10 s).

The grant belongs to the code signature. The local ad hoc signature can change after a
rebuild, so macOS can prompt again. The CAD bundle requires ad hoc signing. Leave
`CODESIGN_IDENTITY` and `IDEIL_SIGN_IDENTITY` unset. Keeping projects outside protected
folders (for example, under `~/src`) avoids this prompt.

## Settings, state and caches

The files are described in the manual's Settings and Files chapter; every file can be moved or switched
off with its `IDEIL_*` variable, and `IDEIL_HOME` moves them all. Each is read only when it is a regular
file within its size, and written to a temporary file of its own, flushed and renamed into place.

- `~/.config/ideil-cad/config`, `theme.conf`, `recent`, `projects`, `commands`, `scratch`, `trust`,
  `sessions/`, `recover/` (the recovery copies, mode 0600).
- `~/Library/Caches/ideil-cad/`: the blueprint freshness records (`blueprint/`), the auto-blueprint data and
  generated sites (`autobp/`), the Library's downloads (`library/`).
- The web tabs' website data (localStorage — a blueprint site's light or dark choice —, cookies, the HTTP
  cache): WebKit's default persistent store under `~/Library/WebKit/<bundle id>/` and
  `~/Library/Caches/<bundle id>/` (`io.github.eric-vergo.ideil-cad`). A run with `IDEIL_CONFIG` or `IDEIL_HOME` set (tests, scripted runs)
  uses a non-persistent store instead, so nothing of an isolated run lands there
  (`c/ideil_gui_webview4.m`); WebKit offers no public API for a store in a chosen folder on macOS.
- The test executables and the harnesses switch all of these off or point them at scratch folders, so
  tests never write under the real home (`scripts/home-leak-check.sh`, `accept.sh`'s home guard).

## Limits

- One window per process. Files opened from the window become tabs; a second document from Finder (or
  `open -a`) goes to the running copy (`open -n` starts a second copy).
- The window, its input and its drawing are AppKit and Metal; the app links no library outside the
  macOS SDK.
- macOS 26 or later (`LSMinimumSystemVersion`): the binary is linked with `-mmacosx-version-min=26.0`.
- Building needs a macOS 26 SDK. The link uses Lean 4.36's bundled `ld64.lld`, which reads the library
  stubs of the macOS 26 SDKs and not those of the macOS 27 SDKs. `macSdk` in `lakefile.lean` links against
  the newest installed SDK that linker reads, from the Command Line Tools' SDK folder
  (`/Library/Developer/CommandLineTools/SDKs`) or that of Xcode in the Applications folder. The choice is
  the same whichever of the two is selected and however the build is started: it reads neither the
  selected developer directory nor `SDKROOT`. For an SDK in another folder, set `IDEIL_MACOS_SDK` to the
  SDK's path and configure again (`lake -R build …`); that variable works for an ordinary build only: a
  bundle or a release is built with a clean environment and takes an SDK of the two folders
  (`docs/design/mac-bundle.md`, "The SDK"). `BUILD-INPUTS.json` records the SDK linked (`sdk`) and the
  compiler with the SDK it compiled against (`compiler`).
- The programs' bytes depend on the system's C compiler and on those SDKs, which are not pinned: a build
  of the same commit on a Mac with another compiler or other SDKs can differ in its executables. The
  proved chapter does not depend on them, and a reader's check compares the chapter, not the executables.
- `Contents/MacOS/IDEiL` and `ideil-engine` each link the Lean toolchain's runtime, elaborator and
  kernel statically.
- Apple Silicon only (`LSArchitecturePriority`), as is the rest of the Mac build.
