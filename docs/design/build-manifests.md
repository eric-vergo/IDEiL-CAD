# Build identity, build manifests, Verify This Build, and a manual that cannot go stale

A reader of IDEiL (or of a result shown in it) needs to know which build they have, what went into it, whether
the copy in front of them is that build, and whether what the manual says about the code is about this code.
IDEiL answers with one build identity stamped into every shipped binary and page, two build manifests in every
bundle, a check of an app against its manifests that runs in the app itself (Help ▸ Verify This Build), the
shipped source with links from the manual into it, and a manual whose references to the code are checked when
it is built.

The parts:

- `Ideil/Core/Version.lean` (`Ideil.identitySlot`, `Ideil.identity?`, `Ideil.versionLine`) and
  `scripts/identity.sh` (`source`, `stamp`, `html`, `srclinks`): the identity and the shipped source.
- `scripts/build-manifest.py` (`inputs`, `outputs`, `check`, `paths`, `normal`): the manifests, the reference
  check, and the check for home paths in binaries.
- `scripts/bundle-app.sh`: the order in which a bundle is assembled, stamped, checked and signed.
- `Ideil/Project/BuildVerify.lean`, `Ideil/UI/VerifyBuild.lean`, `Ideil/UI/RunVerify.lean`, `c/ideil_rtcheck.c`,
  `Ideil/Cli.lean` (`--verify-build`): Verify This Build.
- `Ideil/Project/OwnSource.lean`: links into IDEiL's own source.
- `scripts/api-coverage.sh`, `manual/Manual/ApiMeta.lean`, `manual/Manual/Meta/Roles.lean`,
  `manual/Manual/Meta/Excerpt.lean`, `manual/Manual/Meta/Checks.lean`, `scripts/docs-ratchet.py`,
  `manual/ratchet.tsv`, `manual/tests/RoleChecks.lean`: the generated API reference, excerpts and checked
  roles; `manual/Main.lean`: the manual's source links.
- `lakefile.lean` (`leancPrefixMap`, `guiLinkArgs`): the path mapping of compiled C, and the GUI's link,
  which names system frameworks only.

The user's page is `manual/Manual/ThisBuild.lean` ("This Build"); the manual's own chapter on its checks is
`manual/Manual/Architecture/Docs.lean` ("The Manual and Its Checks"). The security rows are
`docs/SECURITY.md` S-12 (the product and the environment) and S-13 (paths in binaries).

## The problem

1. A build must be identifiable by content, not only by a commit: a tree with uncommitted changes has no commit
   that holds its source.
2. What went into a build (source, toolchain, compilers, SDK, vendored code, settings) must be recorded with the
   build, and what came out must be recorded so that a copy can be checked against it, by the user, with the app
   alone, without Python or the build tools.
3. Stamping the identity into the binaries and signing them must not change what a rebuild from the same inputs
   produces, so that two builds can be compared byte for byte after a defined normalisation.
4. No shipped file may name the builder's home folder or account.
5. The manual names IDEiL's declarations, files, variables and C functions. A renamed one must fail the manual's
   build rather than leave a stale name on a page, and code shown on a page must be the code that is compiled.

## The design

### One build identity

`<version> (commit <12 hex>[-dirty], source <12 hex>, inputs <12 hex>, Lean <version>, <date>)`: the version,
the git commit (12 digits, `-dirty` when a tracked file differs from it or a file of the shipped source is
untracked), the first 12 digits of the SHA-256 of the shipped source's manifest (so a dirty tree's identity
names its actual content), the first 12 digits of the SHA-256 of `BUILD-INPUTS.json`, the toolchain of
`lean-toolchain`, and the build date (UTC; `SOURCE_DATE_EPOCH` when set).

The identity is **not compiled in**. `Ideil.identitySlot` is a 256-byte string literal, the marker
`@ideil-identity@` followed by 240 `#`; `scripts/identity.sh stamp` overwrites those bytes in the copies of the
binaries that go into the app (exactly one slot per binary, checked), before they are signed. `lake build`
therefore writes the same binaries for the same sources whatever the commit: nothing rebuilds for a commit or a
new day, and the test stamps keyed on the binaries (`scripts/tree-stamp.sh`) survive a commit. `--version` of
each program prints `IDEiL <versionLine>`: the identity, or `0.0.1 (development build, not stamped)`.

The same line is written, from one computed value, into the three binaries (`IDEiL`, `ideil-engine`, and the
terminal editor `ideil` written beside the app), `Info.plist` (`IDEiLBuildIdentity`), `Credits.html` (the About
panel), the footer of every manual page and the "This Build" page, and the first line of
`Contents/Resources/src/MANIFEST`. The Proved Properties renderer writes its own footer.
Other pages use `ideil-identity` comment markers in the bundle's copy, so a commit leaves the
manual's build cache intact. `bundle-app.sh --test` fails unless all of them carry the same line.

### The source in the app

`Contents/Resources/src/` (`scripts/identity.sh source`) holds the tracked and untracked-not-ignored Lean
sources of `Ideil/`, `IdeilGui/`, `cadview/` with its package files, the root modules including `CadEntry`, `lakefile.lean`, `lean-toolchain`, `lake-manifest.json`,
`LICENSE`, the C and Objective-C of `c/` and `mac/`, and the proofs package (its Lean files, lakefile, toolchain
and manifest); no tests, docs or manual. It is read-only. `MANIFEST` is `# identity: …` and then
`<sha256>  <bytes>  <path>` per file.

The manual's API reference and excerpts carry links of the form `ideil:source/<path>:<line>:1`. Clicked in a web
tab, such a link opens the file read-only at that line (`Jump.ownSource`), and the status bar says
`[read-only: IDEiL source]`. `OwnSource.locate` finds the tree (`IDEIL_SOURCE`, `off` for no links; else
`Contents/Resources/src` beside the executable; else the checkout three levels above `.lake/build/bin`; a
directory counts only when it holds `Ideil.lean` and `lakefile.lean`). `OwnSource.relOk` admits only a relative
path with no `..` part, not starting with `~`, without backslash or NUL, naming a `.lean`, `.c`, `.m` or `.h`
file, and `OwnSource.resolve` requires the resolved file to lie under the tree once symbolic links are resolved.
A link acts only when the user clicked it (the web view's navigation check). In an ordinary browser the page
shows the location as text: the link is shown only under `html[data-lean-links]`, which IDEiL sets on every page
it shows.

### The two manifests

`scripts/build-manifest.py` writes both into `IDEiL.app/Contents/Resources/` as sorted, indented JSON:

- **`BUILD-INPUTS.json`** (`ideil-build-inputs/2`): the version and flavour (`product` or `test`),
  the effective `components` flags for the manual, books and blueprint generator (a build without
  the manual also omits the books). The generator pins describe the checkout even when the
  generator is omitted. The editor and the reference reader also accept `ideil-build-inputs/1`.
  Only this schema can omit `components`. In that case the file hashes still apply. Both readers
  check any component flags against the manual and Reference index pages and the generator library.
  Assembly uses `check --current` to require the current schema. The record also includes the source
  (commit, tree, dirty flag, the SHA-256 of `src/MANIFEST`'s entry lines, where the manual's Source links point);
  the toolchain (name, `lean --version`, the hashes of its key files, among them the runtime libraries the
  shared-runtime worker loads); the hash of `lake-manifest.json` and the revisions of the Lake packages pinned by
  git; the packages the bundled blueprint generator is built from (the revisions of
  `generator/lake-manifest.json`); the vendored dependencies (KaTeX,
  Codicons, the VS Code theme and the licence texts as tree hashes); the C compiler with the SDK it compiles
  against (`compiler.sdk`, `compiler.sdk_version`, `compiler.sdk_settings_sha256`: the SDK of the selected
  developer directory, by the resolved folder `xcrun --show-sdk-path` names, the `Version` of its
  `SDKSettings.json` and that file's hash; `compiler.sdk_found` is false and the three are empty when `xcrun`
  names no folder, so no other folder stands in for it), the linkers and the SDK the GUI was linked against (`sdk`: the lakefile's choice, read from the
  GUI's link response file, with its version and the hash of its `SDKSettings.json`); the manual (the docs build's fingerprint and the manual's
  `lake-manifest.json` hash); the settings (`SOURCE_DATE_EPOCH`, ad-hoc or named signing, the deployment
  target, and `IDEIL_MACOS_SDK`, the lakefile's override of the link SDK, which is empty in a bundle because
  its programs are built with a clean environment; `SDKROOT` is not recorded: the system's `python3` that
  writes the file gets one from the shim that starts it, so the value would not be the builder's); and the host (macOS version and build, CPU, architecture). The signing
  identity is recorded only as "ad-hoc" or "named identity", never by name.
- **`BUILD-OUTPUTS.json`** (`ideil-build-outputs/1`): `inputs_sha256`; every file of the bundle except
  `_CodeSignature/`, the manual and the manifest itself, with its SHA-256, size and whether it is Mach-O; the
  manual as a file count and one tree hash (the SHA-256 of the sorted lines `<sha256>  <relative path>`, each
  ending in `\n`); the terminal editor beside the app (`extra`); and the normalisation in words.

The CAD field `cad` of the input manifest fixes the local ad hoc signing policy, the target,
identifiers, flags, entitlements and signing tool digest. The output manifest covers
`cad-inventory.json`. This separate record lists the signed helper, both signed plugins,
ordinary modules, library list and external toolchain files by size and raw SHA-256.
The CAD verifier compares these values with the compiled records and the installed files
after the outer signature. Product provenance uses the seal. Test provenance uses
`.cad-phase-a` beside the test bundle to compare the private build's files and normalized
links. See `bundled-libraries.md` for the order of the builds and checks.

**The terminal editor's worker.** Beside the terminal editor are four relative symbolic links into the
bundle (`ideil-engine`, `ideil-engine-rt`, `libideil_engine.dylib`, and the folder `lean-libs` of the
libraries that come with the app; `build-manifest.py beside`), so it runs the app's supervised worker and
offers the app's libraries. Links, not copies: a copy is a second binary to stamp, sign and keep the same
as the bundle's, while a link leaves one binary with one signature, and the manifests already hash the
bundle's file. The links are outside the bundle, so its signature does not cover them; a link that
leads elsewhere, or a copy in its place, is refused by the provenance step (`beside`, run by
`provenance_check`). The disk image holds the app only. A terminal editor moved away from the app finds no
worker and uses the embedded engine, which it says once.

**Normalisation of a Mach-O file**: the bytes before the code signature (`LC_CODE_SIGNATURE`'s `dataoff`),
with that command's `dataoff` and `datasize` and `__LINKEDIT`'s `vmsize` and `filesize` set to zero, and the
240 bytes after `@ideil-identity@` set to `#`. The linker's ad-hoc signature, a re-signed copy and a stamped
identity all give the same hash, so the bundle's executables hash like `.lake/build/bin`'s
(`build-manifest.py check --same`).

**Order in `bundle-app.sh`**: the input manifest with the source; the identity stamped into the pages and
binaries; the Source links rewritten; the product check (`product-build.md`); `BUILD-OUTPUTS.json`; the
signature, which seals both manifests; then `build-manifest.py check` of the signed bundle and the path check.
`--provenance-only` runs the checks on an existing bundle.

**Source links.** The manual is generated with its source links at `<repository>/blob/main`
(`manual/Main.lean`, `defaultSourceUrl`; `IDEIL_MANUAL_SOURCE_URL` sets another address, the empty string none).
`identity.sh srclinks` rewrites the bundle's copy only: the meta tag `ideil-source-url` and every link with that
prefix become `<repository>/blob/<40-digit commit>`. A dirty tree has no commit that holds its source, so its
links stay at `main`, and `BUILD-INPUTS.json` records `manual_source_links: blob/main`. A local docs build's
output is never rewritten.

**No home path.** C objects and the C that Lean generates are compiled with
`-ffile-prefix-map=<toolchain>=/lean` (`leancPrefixMap`, given as `weakLeancArgs`, outside Lake's trace, so it
forces no rebuild), beside the shims' own prefix map. `build-manifest.py paths` refuses a shipped binary that
holds a `/Users/` string unless the toolchain's own libraries (`lib/lean/*.a`) hold the same string; manifest
values are written relative to the tree or as `~/…`, and `check` refuses `/Users/`, the home folder or the
account name as a path part.

**No library outside the SDK.** The GUI links the system's frameworks only (AppKit, Metal, Core Animation,
IOSurface, ImageIO, CoreText, WebKit), so the SDK's version and settings hash name every library it was
built against; `tests/build/provenance.sh` checks that each built GUI binary loads only system libraries
(`otool -L`), and `bundle-app.sh` refuses a binary that names a Homebrew path.

### Verify This Build

**Help ▸ Verify This Build** (both front ends; just above About IDEiL) and `ideil --verify-build [APP]` run one
check, `Ideil.Project.BuildVerify.check`, by the rules of `build-manifest.py check`. The menu item runs it as a
shell job on a task of its own (progress at most every 100 ms; a Cancel flag read between files; Esc cancels)
and shows a modal dialog: progress, then the report. The printed form exits 0 or 1. The product runs the same
code; there is no test hook in it.

The report has seven groups, each "matches", "differs" or "absent", with its first problem in the dialog and
every problem (up to 200 per group, the rest counted) in the printed form:

| Group | Rule |
|---|---|
| Source | the SHA-256 of `src/MANIFEST`'s entry lines is `source.manifest_sha256`, its first 12 digits are the identity's `source`, every listed file has its hash and size |
| Build record | the SHA-256 of `BUILD-INPUTS.json` is `inputs_sha256`, its first 12 digits are the identity's `inputs`, the selected components agree with the app |
| Programs | every Mach-O file has its recorded hash and size after normalisation |
| Other files | every other file has its recorded hash and size; none missing, none extra |
| Manual | the tree hash |
| Terminal editor | the program beside the app: its normalised hash, and the parts normalisation leaves out checked on their own (the identity slot holds exactly the app's identity and its padding, nothing follows the code signature, `codesign --verify --strict` accepts its signature); none beside the app is "absent", not a difference |
| Signature | `/usr/bin/codesign --verify --deep --strict` accepts the app |

One line says that the Lean toolchain's runtime libraries are not part of the app and are checked by the engine
when it starts (`Ideil.Engine.SharedRuntime`), and one says what the check can show (`VerifyBuild.scopeLine`).

**Manifests are untrusted input.** A manifest is read only below 64 MiB (`maxManifestBytes`), after a byte scan
(`scanJson`) that refuses nesting deeper than 16 (`maxDepth`), fractions, exponents and numbers longer than 20
digits, before Lean's JSON parser sees the text; at most 200,000 entries (`maxFiles`); every path relative, at
most 1024 bytes, with no empty, `.` or `..` part and no control character; every extra name a plain file name;
every hash 64 lowercase hex digits. A manifest that breaks a rule is "damaged", with the rule named. **The check
never opens a path a manifest names**: it walks the app with `lstat`, never through a link (a link, a special
file or a folder deeper than 32 levels is reported, not read), and looks each walked file up in the manifest,
so a hostile manifest cannot make it read anything outside the app. The printed report passes every character
through the terminal UI's rule (`Ideil.Term.Screen.safeChar`), so a file name in the app cannot send a control
sequence to a terminal.

**Hashing** uses CommonCrypto through `c/ideil_rtcheck.c` (`ideil_sha256_file`, `ideil_sha256_bytes`); the
identity slot is found with `ideil_bytes_find` (the C library's `memmem`). The marker is read from the program's
own slot, never written as a literal, which would be a second slot in the binary.

**The app is located** from the running program: `X.app` around `Contents/MacOS/<exe>`, else an `IDEiL.app`
beside the program (the terminal editor beside the app it was built with); otherwise "this program is not part
of an app".

### Two builds compared

`tests/build/rebuild-compare.sh` clones the checkout's commit into a scratch folder (local, no network) with
copies of this checkout's Lake packages without their build folders, builds every binary the
bundle ships there under a scratch `HOME`, builds them here, and compares their normalised hashes, naming each
difference. Identical binaries show that the build depends on neither the folder nor the account it ran in.
`--compare A B` compares two build folders.

### The generated API reference

`scripts/api-coverage.sh --update` writes, from `lake exe ideil-doc-check --tsv` (every public declaration with
its kind, line and documented flag), `scripts/layers.txt` and the sources: the part page with the layers bottom
first; one index page per layer; and one page per importable module, with a context line (layer, and the
Architecture chapters that name the module), `{apiModule M}`, then `{apiDecl N}` per public declaration (types
first, then the other definitions, each group in source order). The three executables' roots define `main`,
which the manual cannot import, so their pages are built from the source and the program's `--help` output and
say so. Every generated file carries the licence header and a "GENERATED … Do not edit" line.

The pages name declarations, never their lines or docstrings: `apiDecl` reads the position and the docstring from
the environment when the page is built, so a page changes only when a module or a public declaration appears,
disappears or is renamed. `apiDecl` calls Verso's `{docstring}` block, which fails on an undocumented
declaration. The gate regenerates into a scratch directory and fails on any difference with the committed pages,
and on an undocumented public declaration of a module that is not on the allow-list (`manual/api-allow.txt`;
such a module's declarations are written `{apiDecl N +pending}` and shown with a callout naming what is missing).
Verso links a constant in a signature or a `{name}` role to its `{docstring}` block, so every `{name}` of the
chapters links to the declaration's entry; module names are written `` {api}`Ideil.Core.Buffer` ``, a role that
breaks the build for a module without a page. The theorems of `proofs/` are listed on the page of each module
they are about (`manual/proved.tsv`, `proofs-package.md`).

### Excerpts and checked roles

- **`{declSource N}` and `{declSig N}`** show a declaration of IDEiL as it is in the source, highlighted, with
  the hovers the editor shows, from the code the docs build compiles (`manual/Manual/Meta/Excerpt.lean`).
  Options: `-docstring` leaves the docstring out; `(fields := "…")` keeps a structure's or inductive type's
  header and only the named fields or constructors, each omitted run shown as `…`, an unknown name failing with
  the names it has;
  `declSig` is the signature only, up to the `:=`, `where`, `|` or `deriving` that starts the body (outside
  brackets, so a default argument's `:=` does not end it), without the docstring and attributes. The code comes
  from SubVerso's `highlighted` module facet, which `scripts/docs-build.sh` builds first for every quoted module;
  a page that asks for a module without its JSON records the module's name, and the docs build builds those and
  the manual once more.
- **Why an excerpt cannot go stale.** The element checks, every time the page is built, that the command's text
  is the source file's text at the declaration's range as the environment records it now; an older JSON fails
  with a message to run the docs build. Lake re-elaborates a page only when its source or imports change, so the
  docs build keeps a stamp of what the checked elements and roles read (the highlighted JSONs,
  `docs/FEATURES.md`, `docs/PURITY.md`, the tracked paths, the C sources) and, when it changed, removes Lake's
  traces of the pages that use them, which Lake then elaborates again. The same inputs are in the docs build's
  fingerprint.
- **`{file}`, `{env}`, `{cfun}`** (`manual/Manual/Meta/Roles.lean`): a path tracked by git (asked with a literal
  pathspec; a Lean, C or Objective-C file is linked into IDEiL's source as above, the extensions that
  `OwnSource.relOk` accepts); an `IDEIL_*` variable of the registry in `docs/FEATURES.md`, linked to the
  Environment Variables chapter; a C function named in the purity ledger (`docs/PURITY.md`), linked to its
  definition. Each fails the build when its name does not resolve. `manual/tests/RoleChecks.lean` holds one
  broken use of each element and role, whose errors must be exactly those its `expect:` lines list.
- **The ratchet** (`scripts/docs-ratchet.py`, run by `scripts/docs-coverage.sh`): for the chapters listed in
  `manual/ratchet.tsv`, the number of plain backtick spans that could be a checked role (a registry variable, a
  tracked path, a ledger C function with an underscore in its name, a module with an API page, or a constant IDEiL
  defines, read from the build's `.ilean` files) may not rise; `--update` lowers a count and never raises one.
  Other chapters are counted and reported, not gated.

### Reproducible site output

A blueprint site IDEiL builds is generated with the generator's `--reproducible` flag when the project's
VersoBlueprint has it (`BlueprintCache.generatorFlags`; always for a site from code, `CodeSite.generatorArgs`;
`IDEIL_BLUEPRINT_REPRODUCIBLE=off` leaves it out): no build time, no git metadata of path dependencies, and
source paths in the site's manifest relative to the generator's working directory, so an unchanged page is
byte-identical after a rebuild and a site does not change when the project moves. The site's freshness is
decided by a fingerprint of its inputs, not of the site (`Ideil/Project/BlueprintCache.lean`).

## Alternatives considered

- **Compiling the identity in.** Every commit and every day would rebuild a module and every binary, and the
  binaries of two checkouts of one source would differ. Rejected for the slot stamped into the bundle's copies.
- **Replacing the identity's `source` by the inputs hash.** It would change what `source` means and what
  `identity.sh verify` checks; an added `inputs` field keeps both.
- **Generating the bundle's manual a second time** with commit links. Either it writes into the local output,
  whose freshness fingerprint does not see the variable, or into a second output at the cost of a second
  generation of every page. Rejected for the rewrite of the bundle's copy, which touches only the places the
  generator writes the address.
- **Normalising by removing the signature with a signing tool.** The result depends on which signer wrote the
  signature; the structural cut is the same for any signer and short enough to port to Lean.
- **Patching the toolchain's own build paths out of the binaries** to have no `/Users/` string at all. They name
  no part of the builder's machine, are the same for every build with this toolchain, and patching would make
  the shipped bytes differ from the link's. Rejected: the check allows exactly the strings the toolchain's own
  libraries hold.
- **The path mapping as a traced compiler argument.** Every object of every checkout would compile again for a
  flag that changes no byte of today's objects. Rejected for `weakLeancArgs`.
- **A report tab instead of a dialog** for Verify This Build. The check is short and its answer one verdict; the
  dialog with Cancel is a surface both front ends draw, and the printed form keeps the full list.
- **Hashing in Lean.** Several hundred megabytes take seconds in a Lean SHA-256; the C shim already existed for
  the runtime check. Rejected for CommonCrypto.
- **Opening each path the manifest names**, after checking it. Every check of a path is then a guard against a
  hostile manifest; walking the app and looking walked paths up makes a hostile path harmless by construction.
- **Following symbolic links** as the reference script does. A link in a signed app is unusual, and following it
  reads outside the app. Rejected: a link is a difference.
- **Verifying the signature with Security.framework.** New native code for what `/usr/bin/codesign` answers.
- **Shipping IDEiL's compiled modules** so that the editor could elaborate its own source (hovers, go to
  definition in IDEiL's files). Several hundred megabytes uncompressed, and the bundle is signed and read-only
  where Lake writes traces. Rejected; the source ships as text with read-only links.
- **A committed list of quoted modules** for the excerpts (one more list to keep in sync), running `lake build`
  from inside the manual's build (a nested Lake in the same workspace while the outer one builds), or
  re-elaborating every IDEiL module (hundreds of re-elaborations for a handful of excerpts). Rejected for building
  the facet of the quoted modules first and once more for modules a page asked for.
- **One ratchet total over every chapter.** Any change adding a plain path anywhere would fail the gate.
  Rejected for counts per listed chapter and kind.
- **Taking the manual's repository address from the checkout's git remote** at build time. A build in a copy or a
  bundle step without git would produce other pages. Rejected for a constant in `manual/Main.lean`.

## Measurements

Where a figure below names no machine or no date, it was not recorded.

Verify This Build, on a shared machine under a load average of 12 to 19, `ideil --verify-build`:

| App | Files | Bytes hashed | Warm | Cold | `build-manifest.py check` |
|---|---|---|---|---|---|
| test bundle, no manual or books | 555, and the terminal editor | 405 MB app, 215 MB editor | 1.20 s (1.02 s user) | 2.89 s | not measured |
| the same with the Language Reference (864 files) and the manual (765) | 2,185 | 886 MB normalised | 1.45 s (1.25 s user) | 3.21 s | 0.90 s, without the signature check (`codesign --verify` alone 0.38 s) |

In the terminal editor on the larger app the dialog redrew six times during the 1.5 s check: the check runs
beside the frame loop.

## What is tested and what is proved

- `tests/build/provenance.sh`: the provenance of a bundle without building one: the manifest script's
  self-test (the path check, the normalisation, the manifests); the GUI's system libraries; the
  identity in a scratch clone (a clean tree names the input manifest and its pages' links move to the commit; a
  changed tracked file and an untracked shipped file each make the tree dirty and keep the links at `main`); no
  `/Users/` string but the toolchain's own in the built binaries. `scripts/accept.sh` row `provenance` runs
  `bundle-app.sh --provenance-only` on both bundles.
- `tests/build/verify-build.sh`: Verify This Build on a small test app laid out and signed as the bundle step
  does: a fresh app matches, and a flipped byte in a resource, a program, the shipped source or the manual, a
  missing file, an extra file, a symbolic link, a changed or re-stamped terminal editor, a folder that cannot be
  read, a damaged manifest and a manifest naming a path outside the app are each reported with the file or the
  rule; the reference's check fails on each changed copy too. `scripts/accept.sh` row `verify-build` runs
  `ideil --verify-build` on both fresh bundles and this script.
- `LeanTests/BuildVerify.lean`: the check and the dialog in the stub suite; `tests/pty/test_verify_build.py`:
  the printed form and the dialog in the terminal UI; `LeanTests/Fuzz/Manifest.lean`: fuzz targets for the
  manifest reader and the normalisation.
- `tests/build/rebuild-compare.sh`: the second-folder rebuild.
- `LeanTests/LocalHardening.lean`: no home path in built binaries.
- `LeanTests/OwnSourceLinks.lean`: parsing of `ideil:source` links, the read-only open, the status bar and the
  bounds on a temporary tree with a link pointing outside; `tests/gui/manual_source_links.txt` and, in a bundle,
  `tests/gui/bundle_manual_source.txt`.
- `manual/tests/RoleChecks.lean`: every element and role fails on a broken name with exactly the expected errors.
- `scripts/api-coverage.sh`: the committed API pages are what the generator writes.
- Proved: `relOk_join` and `resolve_within` in `proofs/IdeilProofs/Project/OwnSource.lean` (on a
  platform whose separator is `/`, an accepted link path joined to the tree has no `..` component, and a file
  `resolve` opens had, when checked, a real path below the tree's real path; a link swapped between that check
  and the open is not covered).

## Known limits

1. **The signature is ad hoc.** Verify This Build finds damage and any change made without signing again;
   someone who can change the app and sign it again can record new hashes and make it match. The report says so.
2. **The manual is recorded as one tree hash**, so the check can say only that the manual differs, not which page.
3. **The Lean toolchain is not in the app.** Its runtime libraries are checked by the engine against the build's
   hashes when it starts; the rest of the toolchain is recorded in `BUILD-INPUTS.json` and not checked by Verify
   This Build.
4. **The host is part of the inputs** (macOS version, CPU), so two builds on different hosts have different
   `inputs` hashes although their outputs may be identical.
5. **A dirty tree's source links point at `main`**, which need not hold the shipped source; the identity says
   `-dirty` and the shipped `src/` holds the actual source.
6. **The ratchet gates only the chapters listed**; elsewhere a plain name can still go stale.
