# Images, IDEiL's own pictures, and the manual's figures

Three kinds of picture meet in IDEiL. The **image viewer** opens a picture file in a tab. IDEiL's **own
pictures** (the app icon, the Welcome page's mark, the drawn file icons, the disk image's background) are Lean
values drawn by PILean, a Lean image library, when the app is built, and checked against recorded hashes. The
**manual's figures** (architecture diagrams, annotated screenshots, figures of proved properties) are drawn from
IDEiL's own code and data when the manual is elaborated, so that a picture shows what the code has, and a
figure presented as proved carries a theorem about exactly the values it draws.

Where the parts live:

- The image viewer: `Ideil/UI/Image.lean` (header probing, zoom state), `Ideil/UI/RunImage.lean` (the tab, keys,
  mouse), `Ideil/UI/PxImage.lean` (its chrome in pixels), `Ideil/UI/View/Editor.lean` (`images`, the texture's
  rectangle), `c/ideil_gui_image.c` (decoding and drawing), `Ideil/UI/ImageSource.lean` and
  `Ideil/UI/RunImageSource.lean` (the source record of a PILean picture).
- IDEiL's own pictures: `IdeilArt/` (`Brand.lean`, `Icon.lean`, `Dmg.lean`, `FileIcons.lean`, `Sheets.lean`,
  `Main.lean`: the build tool `ideil-art`, never linked into the app), the build-time targets in `lakefile.lean`
  ("Build-time art"), `tests/art/hashes.txt`, `IdeilGui/FileIconStore.lean`, `Ideil/UI/FileIcons.lean`,
  `Ideil/UI/PxIcons.lean`, `Ideil/UI/PxWelcome.lean`.
- The manual's figures: `manual/Manual/Figures/` (`Pic.lean`, `Data.lean`, `Arch.lean`, `Shots.lean`,
  `Proofs.lean`, `ProofPics.lean`, `Legend.lean`, `Style.lean`) and the chapter
  `manual/Manual/ProvedPictures.lean`; the audit of their labels in `scripts/docs-build.sh` (`figure_audit`).

PILean is pinned in `lakefile.lean` (`require pilean … @ "ce7b010e…"`) and, for the manual's Verso adapter, at the
same revision in `manual/lakefile.lean` (`pilean-verso-manual`); `docs/THIRD-PARTY.md`, "PILean (build time
only)". What a PILean figure's theorem does and does not establish is set out in
`docs/proved/FIGURES.md`; the words IDEiL uses about proofs are in `docs/proved/VOCABULARY.md`.

## The problem

1. A picture file opened from the Explorer or the command line should show as VS Code's image preview shows it,
   with zoom, without blocking the window on a slow or hostile file, and without trusting the file's header.
2. IDEiL's own artwork must be reproducible from source on any build machine, with no committed binaries and no
   font file, and a change to it must be visible to a check.
3. A figure in the manual that shows IDEiL's structure must fail the manual's build when the structure changes
   and the figure does not match it.
4. A figure presented as illustrating a proved property must be tied to a theorem about the very values drawn, so
   that changing the figure breaks the build; a theorem about some function the figure happens to call is not
   enough.

## The design

### The image viewer

Opening a `.png`, `.jpg`, `.jpeg`, `.gif` or `.bmp` file (`Image.isImagePath`, case-insensitive) opens a read-only
tab of kind `DocKind.image info` (one empty buffer line, no engine, no git marks) that shows "checking…" while the
shell reads the file's header in a task (`App.Files.syncImageProbes`, for a command, the command line and the
session alike). `Image.probe?` reads the width, height and format from at most `Image.probeBytes` (128 KiB) without
decoding: the PNG IHDR chunk, GIF's logical screen, BMP's info or core header, and a JPEG marker walk to the first
SOF marker, skipping application segments, fill bytes and restart markers. A truncated, unknown or 0 × 0 header is
`none`, and then the tab closes and the message line says why (an unknown header, a FIFO, a device, a directory, a
link loop). An `.svg` opens as text with "SVG preview is not supported".

The picture is a texture the GUI draws over the editor area's picture rows (`View.images`, `RunImage.imageRect`),
decoded by `c/ideil_gui_image.c` and kept in an 8-picture least-recently-used store that Lean decides
(`IdeilGui.Caches`, `IdeilGui.MaskStore.pictures`); a file that fails to decode is remembered and not retried
every frame. No texture is drawn while an overlay or the key reference covers the
editor, nor while the header is being read, since the texture lies over the cell canvas. The terminal shows a
centred `[image 2×3 PNG]` box; its zoom keys change only the indicator.

- **Zoom** (`Image.steps`, `zoomIn`, `zoomOut`, `zoomReset`; Cmd-= / Cmd-− / Cmd-0, the keys `+` `=` `-` `1` `f`,
  the wheel, the toolbar): from *fit*, zoom in goes to 100 % and zoom out to 75 %, since the Lean side does not
  know the fitted scale (it depends on the cell size in pixels); reset is fit. 1:1 is one image pixel per
  device pixel. Fit upscales a small picture, filtered bilinearly with the texture's edges clamped (without the
  clamp the filter blends an edge with the opposite one). From 300 % the texture is sampled by nearest pixel,
  as VS Code's image preview turns pixelated from a zoom of 3, never in fit.
- **The transparency grid** is VS Code's: 16-point cells from the picture's top left with 8-point squares at
  the top right and bottom left, in grey 20 on a dark editor and 230 on a light one, drawn under the texture
  and only its visible part, so a large zoom stays cheap.
- **Chrome** (`PxImage`): VS Code's image preview has no toolbar of its own (its zoom is a status item), but IDEiL
  keeps its row of controls as VS Code toolbar actions (`screen-full` for fit, `1:1` as a small text action,
  `zoom-in`, `zoom-out`), each standing for its cell button, so the cell rules and the scripts' cells keep
  working. In the pixel chrome the status bar's right side carries VS Code's three entries: the zoom (`Whole
  Image` or `150%`), the dimensions and the file size (`Chrome.statusRightParts`).
- **The source line of a PILean picture**: a PNG, APNG, GIF or SVG that PILean generated names the Lean declaration
  that made it. `ImageSource.read?` finds that record (one uncompressed `iTXt` chunk per field before the first
  `IDAT` with a correct CRC; one GIF comment extension starting `PILean source 1`; one `pilean:source` element of
  PILean's namespace in an SVG), and the tab's bottom rows show the source line: whether a `manifest.json`
  beside the file lists it with the same SHA-256, the fingerprint, then `Generated by "<declaration>" —
  "<file>":<line>`. Everything read is
  untrusted: the input and each value are capped, values carry only characters XML can carry, each key appears at
  most once, `line` and `column` have at most nine digits, a fingerprint is 64 lower-case hexadecimal digits, the
  declaration and each theorem have the shape of a name as Lean writes one (`ImageSource.nameShape`) and each
  trusted library the shape PILean writes (`libraryShape`); anything else is no record. Nothing is followed: a
  press on the source line (or `g`) jumps to the declaration by name inside the open workspace, the same lookup a
  blueprint page's `lean:decl/` link takes. The recorded file, repository and commit are shown, never opened.
  Above the source line, on its own rows, the tab gives the standing the file records (`ImageSource.Standing`),
  as PILean's readers take it: first "Recorded in the file; not checked by IDEiL." (`recordedLead`), then
  PILean's words after its lead "Claimed by the build:" (`ImageSource.claimLead`, `linkedLabel`, `partialLabel`,
  `conditionalLabel`, `uncheckedLabel`, `illustrationLabel`, `refusedIllustrationLabel`, `trustedLead`, copied
  from `PILean/Trust/Figure.lean` and held to it by `LeanTests/ImageStanding.lean`), then the theorems and the
  libraries. It is the file's own claim, worded as the build's, so that the tab never reads as IDEiL's check.

  **File text cannot read as IDEiL's words** (`ImageSource.quoted`, `Standing.pieces`, `sourcePieces`, `lines`;
  `LeanTests/ImageRows.lean`). Every text of the file that a row shows is a quoted field in the form of PILean's
  `Untrusted.quoted`: printable ASCII only, `"` and `\` behind a backslash, every other character as `\u{…}`. So
  a field cannot hold the rows' separator `·`, the dash, the ellipsis or an unescaped `"`, and it ends only at
  its own closing quote. The words that make a statement come before the first field of their row: the
  manifest's verdict starts the source line, and the standing's leads, label and counts come before its first
  theorem. A row is built from pieces and broken only between pieces at the pane's width (the terminal measures
  cells, the GUI points of its text font); a clause of a label is one piece, so no line starts after a `not` or
  a `no`; a piece wider than the pane has a line of its own and is cut at its end with `…`, so every line
  starts at the start of a piece and a field's text is never continued without its opening quote. The fixed
  pieces of the standing are never cut: when they do not fit the rows the tab has for them (five at most, and
  one row stays for the source line), the tab shows none of the standing and starts the source line with
  "Unchecked claim in the file" (`shortStanding`), each prefix of which reads as not checked; a pane narrower
  than that shows its start and nothing else. The source line has three rows at most, and four theorems (and
  four libraries) are named, the rest counted. The picture keeps at least three rows when the tab has them
  (`RunImage.infoBudget`). In the GUI the standing is drawn in the description colour and the source line as a
  link, as VS Code draws a description beside a link. Rejected: marking control and invisible characters and
  leaving the rest of a text as it is (a declaration named like a verdict and a label then read as the tab's own
  words, at any width); a distinct colour alone for file text (the terminal's cells and a copied row do not
  carry it); showing a few Unicode letters of names as they are (a name with other characters than printable
  ASCII reads as escapes, which is the price of a rule with no table of look-alikes; PILean's own tools print
  names the same way); one row cut at the pane's width (at 80 to 120 columns it cut the label or dropped it, and
  the words that say the standing is unchecked came last and were the first to go); splitting a long field over
  lines (the second line would start with file text outside any quote). A record of the present format (`record` is `pilean-record-6`) has
  `linked`, `linked-floating` (as `linked`, and the renderer places some parts of the picture in floating
  point), `partial` or `conditional` with theorems and optionally the libraries the author chose to trust, or
  `illustration` with or without the mark `refused`, and a checker. A record of an older format
  (`pilean-record-5`, `pilean-record-2`, or no key `record`) reads `linked`, `conditional`, `proved` and, in
  `pilean-record-5`, `partial` as `unchecked` ("Theorem
  linked by the author, unchecked under the present rules"), never as linked: its writer checked other things
  than the present rules, so the stronger label would claim a check nobody made. Anything
  else is no record, so no label: `unchecked` written by a file, a standing word IDEiL does not know, an unknown
  record format, `linked-floating` in an older format, a checker, `partial`, trusted libraries or `refused` in
  a format before `pilean-record-5`, a word that only starts as one of the standings (each is compared whole),
  `refused` on a linked figure, malformed lists (rejected: keeping an unknown word as quoted text, because
  PILean's readers refuse such a record and a figure must never show a label PILean would not). The theorems are read from `theorems` or the earlier `proves` (both at once is no
  record): in a file, PILean's list form `[A.b,C.«d e»]` with `%XX` for `%`, `,`, `[`, `]`, the backslash and
  the control characters below U+0020 (U+007F to U+009F in both forms, as they are and escaped; a malformed or needless escape, a character XML
  cannot carry behind an escape, an empty or repeated name is no record), or the older names separated by
  single spaces, none starting with `[` (the key `proves` has this form only); in a manifest, a JSON array of names (`pilean-manifest-9`, `-8`, `-5`, `-4`, `-3`)
  or the older string (`-2`, `-1`), held to the file's list exactly. `LeanTests/ImageStanding.lean` holds the
  readers to PILean's own at the pin: the list reader to `theoremsOfText` and `theoremsOfSpaced` on a set of
  values, the record reader to `PILean.Trust.Source.read?` on every combination of a set of values of the keys
  of a standing and on 60000 generated records as PNG, SVG and GIF, the manifest reader to PILean's
  `Manifest.parse` on 40000 generated manifests. IDEiL gives the same standing or refuses, and it refuses where
  PILean reads in one class only: a declaration, theorem or library without the shape above (PILean's readers
  ask for non-empty text there; IDEiL shows the text, so it asks for the shape). The manifest's standing and checker must equal the file's (otherwise the verdict is
  "source differs from its manifest"), so a manifest cannot hold a figure to another claim than the file makes.
  When the workspace's built blueprint site
  has the figure's page, `Figures/<slug>/index.html` (`figurePage?`, found by the declaration's name), the
  source line has " · p: figure page" after the fingerprint and the key `p` opens that page through Blueprint:
  Open; the page is the site's own
  (standing, code, provenance), and IDEiL computes no verdict of its own on it.
  IDEiL does not depend on PILean for this; the reader is written from PILean's published description of the
  record.
- **One read for the words and the picture.** The probe reads the file once, whole (`readUser`, at most 64 MiB):
  the header, the source record, the SHA-256 and the manifest's verdict all come from those bytes, and the GUI
  decodes its texture from the same bytes, handed to it in memory under the key of their hash
  (`ImageInfo.textureKey`, `ImageStore`, `Caches.picturePutBytes`); the texture cache never reads an image tab's
  file. So "matches its manifest" is always about the picture on screen. Rejected: keying the cache on the
  path with the file's stamp (size, modification time, inode) checked at draw, because the texture would
  still come from a second read that can differ from the hashed one; hashing again in C at load, because it
  adds a second hash implementation to the C layer and a second read. The bytes stay in memory while the tab
  is open (the files' sizes, for the open image tabs).
- **A changed file loses its verdict.** Every 2 s (an interval: the comparison is a task) the shown image tabs'
  files are compared with the stamps their probes saw (`pollImages`, `stat` only); a changed one waits for a
  new probe, with no picture, source line or verdict meanwhile, as a reopened one does. A file that no longer
  reads as a picture keeps its tab, with the reason, until it does again (a generator writing the file is
  caught in the middle). A replacement that keeps both size and modification time is seen only when the file
  is opened again; the tab then still shows the bytes its verdict is about.
- **The manifest is parsed, not matched.** A small bounded JSON reader (`Ideil.UI.ImageManifest`, the UI core
  imports no `Lean.Json`) reads it as PILean's own `pilean-verify` does: nesting, string and integer bounds, no
  repeated key, nothing after the value, every entry checked and no path twice; a malformed one is "invalid
  manifest". "Matches" needs the entry's hash and its source record to equal the bytes' own ("source differs
  from its manifest" otherwise). It reads every format PILean's reader reads (`pilean-manifest-9`, `-8`, `-5`, `-4`
  back to `-1`; PILean's reader refuses `-6` and `-7`, and so does IDEiL), because a project's figures can come
  from an earlier PILean; in every format but `-8` the standings read as in an older record. The files of one
  declaration must record the same standing and checker. In `-8`, `-5` and `-4` it is as strict as PILean's
  reader: a key the format does not have, a checker, trusted libraries or `refused` that are not well formed
  (or a checker in `-5` or `-4`), a malformed record of a motion (its kind, key count, exact
  cycle, check level, stills), files of one declaration that record different motions, or a motion whose files
  are not exactly its key stills make the manifest invalid. The motion is checked, not shown: the image tab's
  row and its verdict do not depend on it (rejected: ignoring the motion keys, which would let a manifest that
  PILean's own reader refuses give "matches its manifest").
- **The lookup stays in the folder by real path.** The manifest is looked for in the folders of the image's
  real path, up to the workspace's real top when the image is in it; an image whose path is in the workspace
  but whose real path is not gets no lookup at all ("manifest not read"), trusted or not (`SECURITY.md` S-31).
  A file outside any open folder is looked up beside it and up to eight folders above, by real path.
- **A pixel budget before decoding.** A header over 16,384 pixels on a side or 64 Mpx in all is refused by the
  probe, so a small file cannot make the GUI allocate gigabytes.

### IDEiL's own pictures, drawn by PILean at build time

Every picture IDEiL ships of its own is a Lean value in `IdeilArt/`, drawn by `ideil-art` with PILean when the
app is built:

```
ideil-art logo OUT.png            the Welcome mark (256 px), also the manual's logo
ideil-art icons OUT.bin           the drawn file icons, the store the GUI reads
ideil-art iconset DIR             icon_16x16.png … icon_512x512@2x.png (iconutil packs them)
ideil-art dmg DIR [--version V] [--arch A]   dmg-background.png (72 dpi) and @2x (144 dpi)
ideil-art check [--record]        the pictures' SHA-256 against tests/art/hashes.txt, and more (below)
ideil-art check --selftest        the check fails on planted changes
```

The output is deterministic: PILean's rasteriser works in integers after a few basic floating-point operations, its
blur is a separable Gaussian with integer weights summing to 2^16, and its PNG writer is a function of its
input, so the same sources give the same bytes on every machine. That makes a hash the simplest and strongest
comparison. The `art-sync` stage of `scripts/qa.sh` builds `ideil-art` and checks the pictures' SHA-256
against `tests/art/hashes.txt`. It checks the icon's margin, face colours and whole-pixel steps, the label
plates' contrast and position, and the lettering's coverage. Its self-test exercises each icon check with
the changes listed under “What is tested and what is proved”. The build generates the pictures on demand.
The system tools pack the containers. `iconutil` packs the icon set into the `.icns` file. `tiffutil` joins
the disk-image pair, for which the PNG writer records a pixel density of 72 or 144 dpi.

A build from source gets the pictures through two default Lake targets, `ideil-art-logo` and `ideil-art-icons`,
which draw `.lake/build/art/logo.png` and `.lake/build/art/file-icons.bin` and draw them again when `ideil-art`
changes; the GUI finds them next to the app or in the build folder (`IdeilGui.Native.logoPath`,
`fileIconsPath`; `IDEIL_LOGO` names another logo, `off` none), and `scripts/docs-build.sh` builds the logo
target before the manual, which reads it for its header and landing banner. `scripts/bundle-app.sh` and
`scripts/dmg-build.sh` call `ideil-art` for the iconset and the disk-image art.

**The brand** (`IdeilArt/Brand.lean`) holds the colours and gradients shared by the icon, the disk-image art
and the manual (`manual/Manual/Style.lean` states the same values). A gradient is an angle in degrees from
vertical and stops: at 0 position 0 is at the top and position 1 at the bottom, a larger angle swings position
1 toward the bottom right; the axis passes through the centre of the box the gradient fills and positions 0 and
1 touch its extreme corners. The tile is light teal (6, 128, 132) at the top left through (20, 72, 110) at 0.45
to navy (10, 16, 48), at 18°; the turnstile's gold runs from (255, 217, 138) to (217, 149, 43) at 198°, on its
own axis through the turnstile's bounding box (light at the bottom, deep at the top).

**The logo** in `IdeilArt/Icon.lean` is a solid turnstile (⊢) on a rounded tile with a soft shadow.
On the 1024-pixel canvas the tile is 824 pixels square with corner radius 185. The front of the turnstile
has two bars 96 pixels thick in a 470-pixel square. The body recedes 92 pixels at 40° above the horizontal
to the right, in oblique parallel projection. The front moves left and down by half the projected depth
to centre the body. An optical shift to the right takes 0.28 of the distance from the front's area
centroid to the centre of its box. There is no vertical lift. The front uses the gold gradient over its
box before alignment. The top faces mix the light gold stop with 45% white and the side faces mix the
deep stop with 38% black in sRGB.

Each size is drawn directly. At 64 pixels and below, the bars' leading edges and each component of
the depth snap to whole pixels. The body moves inward by whole pixels if needed to clear the rim.
At 32 pixels and below, bar ends and widths also snap to whole pixels. The top and side faces use
steps. The minimum depth in each direction is one pixel, or two at 16 pixels when they fit.
The macOS icon set has ten images. The Welcome page shows the 256-pixel logo at 64 points above the
title (`chrome.md`). The manual uses the same file.

**The disk-image art** (`IdeilArt/Dmg.lean`): the mounted disk-image window's background, 640 × 400 points at one
and two pixels a point, as a drafting sheet in the icon's colours (the paper the tile's gradient; a fine grid, a
double border with zone marks, crop marks, registration targets, a gold dimension-style arrow from the app to
Applications labelled DRAG TO INSTALL, a NOTES block, and a title block with the version and architecture the build
ships). The lettering is PILean's single-stroke lettering, so the art needs no font file and is the same on every
build machine; a character without a glyph is an error, and the check asserts that every string the art uses is
covered. The geometry is the contract with the disk-image layout writer (`scripts/dmg-layout.py`): 128-point icons,
14-point labels, IDEiL.app centred at (170, 168) and Applications at (470, 168) in window points; the label plates
are 132 × 24 points, in the luminance at which black and white text have the same contrast, so whichever colour
Finder draws the labels in reads at about 4.6:1.

**The drawn file icons** (`IdeilArt/FileIcons.lean`): one style, shape first (a single bold mark per kind of
file on a 16-unit grid, straight parts two units thick on whole units, so 16 and 32 pixels are crisp; folders
an outline over a translucent fill like the Codicons' folders), one hue per icon at two lightnesses (OKLCH
lightness 0.76 on dark themes and about 0.52 on light ones, each at least 4:1 against the side bar, kept as
8-bit values so the pictures do not depend on a library's trigonometry), and no project's logo copied (the Lean
icon is IDEiL's own turnstile). The bitmaps are drawn at the sizes the chrome needs (16 points at 100 % and 200
%, light and dark) into one file. At start the shell reads it as untrusted input (a regular file, not a link,
capped; every length checked against the bytes that remain, the entries, keys and sides capped; a file that
breaks a rule stores nothing and the glyphs stay), stores each bitmap in the mask store the formulas use, and
`PxIcons.iconOp` draws a `ChromeOp.bitmap` in place of the Codicon glyph when the backing scale is one they
were drawn for and the `fileIcons` setting is not `glyph`. The store evicts its least recently used masks, so
before each frame the shell compares the store's eviction count with the last one it saw and puts evicted icons
back. Light or dark icons follow the editor background's brightness.

### The manual's figures, drawn from the code

Every figure of the manual is a `Pic` (`manual/Manual/Figures/Pic.lean`): a size and a drawing as a function of the
theme's palette, written by the build as two SVG files (light and dark) that the page shows by its theme. The
colours, type and sizes come from one module (`Style.lean`, with the brand's teal and gold), so the diagrams, the
proved-property figures and the screenshot callouts read as one set. Every figure has a text alternative, and
IDEiL's figures compute theirs from the values they draw. The PILean adapter used is the one for Verso's Manual
genre, so the manual needs no blueprint packages.

**What the figures are drawn from** (`Data.lean`). Term elaborators turn IDEiL's structure into literals when the
figure's module is elaborated: `module_imports%` (the imports between IDEiL's modules, from the environment
and, for modules that define `main`, from their source headers; it fails when a module file has neither, so the
graph is never partial), `layer_table%` (the layers and rules of `scripts/layers.txt`), `spawn_sites%` (every
declaration that starts a process, from the reach gate's lists), `callers_of%`, `shot_targets% "name"` (a
screenshot's named targets), `ctor_names% T` and `ctor_samples% T` (a type's constructors with their
docstrings). Lake tracks a module's source and imports only, so `scripts/docs-build.sh` elaborates the figure
modules again when a file these terms read changes.

**The architecture diagrams** (`Arch.lean`) each come with a check that fails the manual's build when the
drawing and the code disagree: the layer graph (every module has a layer, every import goes to its own layer,
one below or an accepted exception: `layerProblems`; imports that skip a layer are counted under the picture,
not drawn), the processes the app starts (every start site drawn under exactly one process and every drawn site
in the lists: `processProblems`), what workspace trust decides (`Trust.permits` over every constructor of
`Effect`), the states of a tab's mark (`TabCheck.mark` and `TabCheck.describe` on every constructor), and the
frame pipeline (every constructor of the backend's `Op`). Adding a constructor, a layer, a module or a start
site changes the picture.

**The annotated screenshots** (`Shots.lean`, `Legend.lean`). The User Guide's screenshots are taken by the scripted
app (`scripts/docs-shots.sh`), which also writes the rectangles of the window's named targets beside each shot
(`manual/static/shots/<name>-<theme>.targets.txt`). An annotated shot is PILean's SVG of numbered callouts,
outlines and an optional veil, laid by the stylesheet over the PNG of the same theme; the callouts are placed
from the recorded rectangles, so when the layout moves a control the next shots move its callout, and a
`#guard` over `shotProblems` fails the build when a callout's target is gone. The legend under the picture
comes from the same list of marks as the callouts. The shots are taken with the status bar hidden, as the app
starts.

### Figures presented as proved: pictures of PILean with the label `linked`

The chapter *Figures of Proved Statements* (`manual/Manual/ProvedPictures.lean`, folder
`Figures-of-Proved-Statements/`, a name that cannot be taken for the release-written `Proved-Properties/`) shows
a concrete instance of a theorem of the proofs package, drawn by calling the function the theorem is about, so the
picture is that function's output (`manual/Manual/Figures/Proofs.lean`). Each figure is a picture of PILean
(`PILean.Picture Rat`: marks with exact rational coordinates in the colour roles of PILean's house style, its
text set by LeAnTeX) made by a drawing function of `manual/Manual/Figures/ProofPics.lean` from named data
(`splitFigure := splitPicture splitStart splitSizes`), and comes with a theorem of the figure's own module,
`<figure>_spec`, of the shape

```lean
theorem splitFigure_spec : splitFigure = splitPicture splitStart splitSizes ∧ figure_pins% splitFigure ∧
    splitStart = … ∧ splitSizes = [520, 720, 960] ∧ P splitStart splitSizes
```

The first conjunct, proved by `rfl`, says which values the figure draws; `figure_pins%` states the value, as the
kernel checked it, of every definition outside Lean's, PILean's and LeAnTeX's libraries that the figure uses (the drawing
function, the data, and the functions of IDEiL it calls), proved by PILean's tactic `figure_pins`; the data are
stated again as they read in the source; the last conjunct applies the proofs package's theorem. `figure_proves`
links each figure and fails the build unless PILean's check gives the class `linked` (`docs/proved/FIGURES.md`,
"The labels and the audit"). All seven are `linked`; the label on each page is the build's claim, and the
manual's build runs PILean's audit on them (below).

**A change to a figure is a reviewed difference, not a build failure.** `figure_pins%` writes the pins again
from the present definitions at each elaboration, so a change to a drawing function or to a function of IDEiL
that leaves the theorem provable passes the build with a new statement on the figure's page; only a datum that
differs from the value the theorem states again, a last conjunct that became false, or a link that PILean no
longer classes as `linked` stops it. The build therefore compares a hash of each linked theorem's statement and
of each pin (`manual/tests/FigureStatements.lean`: `Expr.hash`, which ignores the names of bound variables, so
an edit elsewhere in a module does not move it) with the tracked record `manual/figure-statements.txt` and fails
on a difference until `bash scripts/docs-build.sh --figure-statements` writes the record again; the record
names each pinned definition, so its difference says which definition changed. It is a change detector for a
reviewer, not a proof. Rejected: recording the SHA-256 of each picture file (the file carries its source line
number, so it moves with every edit above the figure, and it does not move for a change that leaves the picture
the same but alters what the theorem pins); recording the printed statement (binder names made by the
elaborator carry positions of their module, and the pretty-printer shortens deep terms); a check at elaboration
(a contributor who changes a pinned function would then fail every build of the manual's library, not only the
manual's gate).

Why `PILean.Picture`. PILean gives a figure a class only when a trusted library draws it from its value. The manual's own
`Pic` type is drawn by an instance of the manual, which PILean does not trust, so under PILean's present rules a
`Pic` figure can only be an illustration. A picture is drawn by PILean's library (its `ToOutputs`; the
Verso adapter at the pinned revision writes no dark file for this type, so a page shows the one picture, on its
own light ground, in both themes), and for this type PILean checks more than for its
other kinds of figure: the kernel decides that no feature of the picture can hide a mark (`Picture.hidden`) and
that every coordinate is exact (`Picture.inexact`), and the build and the audit draw it and require that each
mark changes the pixels. Rejected: `trusting` the manual's own modules (PILean
refuses a clause that names the figure's own package, by design: it checks the author's code, it does not trust
it); keeping the figures as `Pic` illustrations (the chapter would then link no theorem). Rejected also:
`PILean.Diagram.Diagram` (its figures get the label from the statement alone, with none of these checks). The
pictures keep the look of the other figures by PILean's house colours; PILean's contrast
tests cover those colours.

**The renderer's folder.** PILean trusts the site renderer's package only when its modules are inside that
package's folder, which it finds from `lake-manifest.json` under the name the manifest writes,
`«pilean-verso-manual»` with guillemets, while Lake clones the package into `pilean-verso-manual`.
`scripts/docs-build.sh` (`verso_manual_alias`) adds the link `manual/.lake/packages/«pilean-verso-manual»` to that
folder before it builds; the link resolves into the same package, so nothing more is trusted. Rejected: writing
the manifest's name without guillemets (Lake refuses that manifest). When PILean resolves the name itself, the
link is no longer needed.

**The audit in the build.** After the site is written, `scripts/docs-build.sh` (`figure_audit`) builds
`pilean-audit` in the pinned PILean (`.lake/packages/pilean`), copies the current `.olean` files of the build
folders into a scratch folder (APFS clones; the audit refuses a folder that holds a file of an older Lean, and
the root's build folder keeps leftovers), and runs the audit from an empty environment on them with the site's
manifest of figures and its modules. The build fails unless the audit exits 0 (every standing the manifest and
its files record is the one the audit establishes again: no page shows more than the audit gives). The check of
what must be `linked` is tied to what the pages show (`shown_figures`), not to a declaration's name: every
figure block of the chapter's folder must carry a theorem under the label `linked` and have the audit's line
`ok: … linked`, every block of any page with a theorem must have the audit's label, and the chapter's sentence
"All seven pictures of this chapter" must give the number of its blocks; `:::drawn F (proves := T)` is an
error unless `figure_proves` linked `T` to `F`. So an eighth figure with a weaker label, or with none, cannot
stand in that chapter. It runs with `--self-check`:
it is the build's own check with the workspace's PILean, not the reader's audit of "Establish a label yourself".

**The audit's record, and a build in a sandbox.** The audit's line of each figure (`ok: "<figure>" <label>`) is
kept in the tracked file `manual/figure-audit.txt`. Every build of the manual outside a sandbox runs the audit,
requires the site's manifest of figures to give the same lines (declaration and standing of each file), and
fails when they are not the record's; `docs-build.sh --figure-audit` writes the record, to commit with the
change that moved a label. A release builds the manual in phase A's sandbox (`scripts/phase-a.sb`,
`docs/design/proofs-package.md`), and there `pilean-audit` cannot run: it puts its second process in a sandbox
of its own (`/usr/bin/sandbox-exec`), which macOS refuses to a process that is already in one, and it lists
`/Volumes`, which phase A's profile denies. In a sandbox (`in_sandbox`: the system refuses a second one) the
build fails, unless it was given `--audit-record-in-sandbox`, which only the release's step gives
(`release-build.sh`, phase A; `tests/build/phase_a_manual.sh` runs that step). With the option it compares the
site's manifest of figures and the figures the pages show with the record instead, its lines name the record
as their source, and the release prints `figures: audit not run in this build; compared with
manual/figure-audit.txt <SHA-256>` to its output and its log. Without `/usr/bin/sandbox-exec` the build fails
too: it cannot run the audit and cannot tell where it is. So the gates (`gate.sh --manual`, `qa.sh`,
`accept.sh`) and `docs-publish.sh`, which give no option, pass only when the audit ran.
What this establishes, exactly: a release's labels are those of the record, and a label that the record does
not have fails the release's build. A release build does not run the audit, does not establish the standings
again from its own compiled files, and does not check that a build outside a sandbox was made at its commit
or that the record is the audit's for that commit; a commit with a wrong record gives a release with wrong
labels. A label stays the build's claim (`docs/proved/FIGURES.md`); the independent check is the reader's own
audit (`scripts/figure-audit.sh prepare`).
**The audit in a release** is designed and partly built (`docs/design/release-figure-audit.md`): the trusted
comparison of an audit's output with the records, the manifest and the pages (`scripts/release-data.py
figures`) and the folders that the audit reads (`audit-libs`) are in the tree with their plants
(`tests/build/release_figures.sh`); no release runs them, and the comparison takes no output as an audit's
result while the pinned PILean's audit names no layout of figure records. The step that builds the audit in
the sealed directory and runs it is not built, so the paragraph above stays what a release does.
Rejected: opening phase A's profile for the audit (a listing of `/Volumes`, and the audit `--unconfined`: a
wider sandbox for every step of every release, for one check of the build's own); running the audit outside
the sandbox (its first process is code of a package built in phase A); leaving the check out of a release's
build (a page could then show a label that no audit gave).
The copies are made by `scripts/figure-audit.sh`, which also prepares the reader's audit from a new clone and
prints its command without starting it (`docs/proved/FIGURES.md`, "Run the audit yourself"); it is not in the
trusted base, which is the proofs check's and the release's, and it starts no check itself.
Rejected: a gate step outside the manual build (the manifest exists only after the site is generated); running the
audit on the raw build folders (it refuses them for the leftovers); requiring `linked` of the declarations of
one namespace (a figure of another module shown in the chapter passed with any label); a script that starts the
reader's audit (PILean's procedure asks the reader to start the program from a clean shell, not through a
script of the project).

The figures and the theorems they instantiate:

| Figure | What it draws | Theorem (file) |
|---|---|---|
| `splitFigure` | a split view laid out at three sizes | `layout_contentSize`, `layout_inLimits` (`proofs/IdeilProofs/UI/Layout/SplitView.lean`) |
| `cellsFigure` | the window's rectangles for a split editor | `place_split_text_disjoint` (`proofs/IdeilProofs/UI/Layout/Cells.lean`) for the left text area; for the right text area and the border, a part proved in the figure's theorem for its sizes |
| `wheelFigure` | the distance of mouse-wheel events | `distance_notch` (`proofs/IdeilProofs/UI/Wheel.lean`) for the notches without Option; the points of all seven events stated in the figure's theorem (the trackpad and Option rows are examples with no general theorem) |
| `backspaceFigure` | a character typed and taken back with the editor's Backspace, `Indent.backspace`, the function the key runs; the last buffer is written out, and the theorem states that its lines and cursor are the function's, because the kernel cannot compute the function's reading of a string slice and PILean's checks of a picture need a computed value | `insertChar_backspace` (`proofs/IdeilProofs/Edit/Indent.lean`) |
| `deleteRangeFigure` | an insertion and the deletion of the range it filled | `insertInline_deleteRange` (`proofs/IdeilProofs/Core/Buffer.lean`) |
| `permitsFigure` | what each trust permits | `permits_unchecked` (`proofs/IdeilProofs/UI/TrustPolicy.lean`); that trusted permits what restricted permits and more, a part proved in the figure's theorem for its effects |
| `coversFigure` | which paths a trust record covers | `coversOne_iff` (`proofs/IdeilProofs/UI/TrustPolicy.lean`) |

What this establishes, and what it does not:

- The label `linked` says that the theorem has no hypothesis in front of its statement, states the figure as an
  equation whose value is not built from the figure and is written out down to Lean's and PILean's libraries,
  and has a proof from the standard axioms. It says nothing about the other conjuncts: reading `P data` is the
  reader's job, and the caption should not claim more than it.
- The label is the build's claim (PILean's `claimLimitText`); the audit establishes it again from the compiled
  files with Lean's kernel, but does not draw the picture again, read the page, or check the statement a page
  shows, and it relies on PILean's classification rules, which are PILean's code, not the kernel's.
- The theorem is about the Lean values (the layout, the buffer, the trust decision) and the diagram's exact
  marks, never about pixels: the conversion to floating point, the fitting, text, the rasteriser and the browser
  are tested code of PILean and trusted.

IDEiL's own pictures (the icon, the mark, the file icons, the disk-image art) carry no theorems. PILean figures
in a blueprint site follow the same rule; IDEiL's web tab shows their *Source* and *Proved by* lines and opens
either declaration, and `docs/proved/FIGURES.md` describes what a PILean figure's theorem establishes,
including the difference between drawing through exact samples and proving a bound on a function's graph.

## Alternatives considered

- **Probing the header by decoding the image.** Decoding is the C side's work and a header read costs at most
  128 KiB; probing without decoding lets the tab say what the file is before any decoder sees it.
- **Committing the generated pictures.** Rejected: no binary is committed; the build draws them and a hash checks
  them.
- **A pixel comparison for the art check.** A comparison of pixels was needed only while two encoder versions could
  write the same picture differently; PILean's output is a function of its input, so a hash suffices.
- **Resizing the 1024-pixel icon for the small sizes.** Lanczos resizing leaves a light halo on the tile's edge at
  16 pixels (a mean difference of 7.7 levels against the direct drawing); rejected for drawing every size from the
  geometry.
- **System fonts, or a freely licensed font file, for the disk-image lettering.** System fonts differ between macOS
  releases and their licence for distributed art is unclear; a font file would have to be committed. Rejected for
  single-stroke lettering drawn as strokes.
- **File icons replayed as outlines through the formula masks.** They would draw at any scale and tint by
  theme, but they would no longer be drawn by PILean and multi-tone icons would need a mask per tone; the image
  op's texture cache holds eight files. Rejected for bitmaps in the shared mask store.
- **Moving the GUI executables behind the art targets (`needs`).** Rejected for two default targets the GUI
  finds by path.
- **The Blueprint adapter for the manual's figures.** It would bring the blueprint packages into the manual's
  build; rejected for PILean's Manual-genre adapter, split out so that both adapters share their code.
- **Drawing callouts into new pixels, or embedding the PNG in the SVG.** The first doubles every screenshot in the
  bundle and letters the callouts in PILean's strokes instead of the manual's face; the second is larger still.
  Rejected for an SVG laid over the shot.
- **Callout coordinates written in the figure modules.** A layout change would leave callouts pointing at nothing;
  rejected for the recorded target rectangles and the `#guard`.
- **Computing the diagrams at generation time from the files.** The figure's fingerprint would not cover what it
  shows; rejected for term elaborators.
- **Module-level dependency graphs.** Hundreds of nodes; rejected for the layer graph with counted skips.
- **Accepting a theorem about any function a figure calls as its proof link.** Rejected: such a theorem does
  not pin the figure.
- **Status glyphs as text in the verdict picture.** PILean refuses an SVG whose text its lettering cannot draw; the
  marks are drawn as small shapes.

## Measurements

Where a figure below names no machine or no date, it was not recorded.

- **Drawn file icons in the side bar** (the side bar's ops for a 5,000-file tree, 400 scroll positions, three
  rounds, load about 6 on a 24-core machine): codicon glyphs 1,165, 1,190 and 1,182 µs a frame; drawn icons
  1,180, 1,177 and 1,191 µs. No measurable change. The C side draws one textured quad either way; not measured
  in the running app.
- **The logo's contrast** at the centre of the front's box in the 1024-pixel image (pixel 500, 542)
  is 5.88:1 by the WCAG formula. The gold is (236, 183, 91) and the tile beneath it is (19, 64, 102).
- **Small sizes** have bars two pixels thick at 16 pixels and three at 32. At both sizes each top
  has two rows of light gold and each side has two columns of dark gold.

## What is tested and what is proved

- The image viewer: `LeanTests/ImageViewer.lean` (the probes on every format, truncated and unknown headers, sizes,
  steps, the tab, keys, mouse, commands, the terminal's box, `View.images`, the stub's draw lines, pointer shapes),
  `LeanTests/ImageSource.lean` (the source record and its limits), `tests/scenarios/81_image_tab.txt`,
  `tests/scenarios/image_source_line.txt`, `tests/gui/image_mouse.txt`, `tests/gui/image_preview.txt`,
  `tests/gui/image_source.txt`; fixtures in `tests/fixtures/img/`.
- `ideil-art check` checks the hashes of IDEiL's pictures, the label plates and glyphs, and the
  decoded icons. The rim and exterior must match the bare tile and shadow at every size. The check
  samples all six faces at 256 and 1024 pixels. At 16 and 32 it counts rows and columns of depth on
  each bar and checks for blends. `ideil-art check --selftest` changes a pixel and a hash, removes a
  picture, tries a missing glyph, paints on and beyond the rim, swaps tone fractions, removes a top
  row and blends a pixel. Both commands run in `art-sync`. `LeanTests/FileIconsDrawn.lean` checks
  the mapping, drawing and store parser with its limits. `LeanTests/WelcomeLogo.lean` checks the
  mark's placement and the rows' mapping with and without it.
- The manual's figures: the manual's build itself (`scripts/docs-build.sh`): the `#guard` over `shotProblems`,
  `layerProblems` and `processProblems`, the term elaborators that fail on a partial import graph, and the
  `<figure>_spec` theorems with the `proves :=` links, which fail to elaborate when a figure changes in a way its
  equation no longer describes.
- Proved: the theorems of the table above, each in its file under `proofs/`, instantiated at the drawn values
  by the `<figure>_spec` theorems of `manual/Manual/Figures/Proofs.lean`. Nothing about the image viewer or the
  art is proved.

## Known limits

1. **The viewer probes headers in Lean but decodes in C**: which of the probed formats a given file decodes to a
   texture depends on the decoder linked into the app; a file that probes but does not decode shows its toolbar and
   status line over an empty picture area.
2. **No panning, no SVG preview, no Ctrl-wheel zoom**, and no checkerboard outside the picture's own rectangle.
3. **The art check samples the face colours** at interior points. Hashes also cover the entire
   image. A deliberate change to a picture needs `ideil-art check --record`.
4. **The container tools are the system's** (`iconutil`, `tiffutil`), so the `.icns` and the disk-image TIFF are
   packed outside PILean.
5. **A figure's proof link checks names and axioms, not meaning.** The theorem must be read to know what the figure
   illustrates; the drawing functions, the SVG writer and the browser are trusted.
6. **The logo's contrast measurement covers one point.** The tile and front both have gradients.
   The contrast at the centre does not give a lower bound for the rest of the mark.
