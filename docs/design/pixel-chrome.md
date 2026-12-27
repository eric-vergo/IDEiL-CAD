# Pixel chrome

The GUI draws two layers: a monospace cell canvas, which the reducer writes as it writes the terminal's
screen, and the **pixel chrome**, drawing operations in window points (cards, borders, the UI font's
text, icons, shadows, sub-point glyphs and rules) that the backend replays over and under the canvas.
This note covers the foundation of that layer: the `ChromeOp` family and its sub-point primitive, the
backend interface, the native drawing interface under it (`c/ideil_r.h`), the UI font's measurement, the
fonts, text rasterised through CoreText, anti-aliased rounded shapes and shadows, rendering at 1× and the
2× offscreen frame for scripted runs,
and the part of the theme designer's drawing that rests on the same rules. How the canvas is cut into
tiles and placed in VS Code's cards is `split-view-layout.md`; the chrome as a whole is `chrome.md`.

Where it lives: `Ideil/Term/Screen.lean` (`ChromeOp`, `Screen.chrome`, `Screen.tiles`, `translate`),
`IdeilGui/Backend.lean` (the backend interface), `IdeilGui/Render.lean` (sending the ops),
`IdeilGui/Lower.lean` (the native backend's store of the ops and their lowering to primitives),
`IdeilGui/Prim.lean` (the primitives and their bytes),
`IdeilGui/Stub.lean` (the stub backend's log), `Ideil/UI/UiText.lean` (`UiMetrics`),
`Ideil/UI/Layout/Px.lean` (`PxGeom`, `PxTile`, `PxLayout`), `Ideil/UI/PxChrome.lean` (the status bar
and the frame's painters), `Ideil/UI/PxFrame.lean` (the composed frame), `Ideil/UI/Codicon.lean`
(icon names), `Ideil/UI/TexMath.lean` (formulas as ops), and in C `c/ideil_gui_pxplay.c` (the bridge
that draws the frame's primitives, the glyph faces), `c/ideil_gui_ct.m` (CoreText glyphs), `IdeilGui/Atlas.lean`, `IdeilGui/MaskStore.lean`,
`IdeilGui/CacheState.lean`, `IdeilGui/Caches.lean` and `IdeilGui/TexCmd.lean` (the glyph atlas and the
texture stores, decided in Lean), `IdeilGui/LowerText.lean` (UI text, Codicons and cell runs as quads
of the atlas), `c/ideil_gui_raster.c` (CoreText's masks and metrics for Lean's atlas),
`c/ideil_gui_imgmem.c` (the texture table and the executor of Lean's texture commands),
`c/ideil_gui_monotext.c` (the editor font's em and metrics), `c/ideil_gui_runq.c` (the queue of the
cell runs' primitives), `c/ideil_gui_scale.c` (the 2× offscreen frame),
`c/ideil_gui.h` (`ideil_gui_dpi`), `IdeilGui/Shot.lean` (the shots' PNG files), and the drawing
interface `c/ideil_r.h` with its Metal backend `c/ideil_r_metal*` (`docs/design/native-view.md`: the
record, the primitives' vertices, the shaders, the textures and readbacks); the reach gate's rule
(`LeanTests/Reach/CObjects.lean`, `isDrawSymbol`).

## The problem

1. VS Code's chrome is proportional text, icons, rounded cards and shadows at device-pixel precision;
   a cell grid cannot draw it.
2. Layout and hit testing run in the pure reducer, so text widths must be known without IO, and the
   drawn width must equal the measured width, or ellipses and hit targets drift.
3. Text must have VS Code's weight, optical size and spacing on macOS.
4. Pixel scrolling, translated scenes (the theme designer's preview) and formula layout need positions
   finer than a point and positions left of or above the window.
5. The terminal UI and the stub backend must be unaffected, and tests must be deterministic.
6. Scripted runs and goldens must give the same pixels on a 1× and a 2× display.

## The design

### Operations in window points

`Screen.chrome : Array ChromeOp` sits beside the cell grid, the decorations, images and web views of a
`Screen`. Coordinates are window points with a top-left origin (HiDPI scaling is the backend's); colours
carry an alpha (255 opaque). The constructors (`Ideil/Term/Screen.lean`):

| Op | What it draws |
|---|---|
| `rect`, `stroke`, `line` | a filled rectangle with rounded corners, an outline inside the rectangle (as CSS borders), a line centred on its path |
| `text` | a run in the UI font at an em `size`, its line box's top-left at (x, y); weight ≥ 600 is bold |
| `icon` | a Codicon, `size` points square |
| `clip`, `unclip` | a clip intersected with the one in force, and its end |
| `tiles` | the marker where the canvas tiles (`Screen.tiles`) are drawn: ops before it go under the tiles (the cards' backgrounds), ops after it over them |
| `shadow` | CSS's `box-shadow: 0 0 blur color` around a rounded rectangle |
| `image` | a PNG stretched into a rectangle, mipmapped, in op order |
| `rule`, `glyph`, `tile`, `shift`, `bitmap` | the sub-point ops (below) |

`IdeilGui.Render.plan` sends the chrome like the decorations: a clear and every op, only when the array
differs from the previous frame's or on a full repaint. The native backend keeps the ops in a Lean store
(`IdeilGui.Lower.Store`: room for 4,096 ops at the start, up to 262,144 ops and 16 MiB of text, an op past
them counted as dropped), lowers them to the drawing interface's primitives when they change, and the C
side draws the primitives every frame with an 8-deep intersected clip stack (the frame as primitives,
below). The terminal renderer and `Screen.diff` ignore every GUI-only part of a `Screen`.

**The backend interface** (`IdeilGui/Backend.lean`): drawing UI text, measuring it, the advances of a
character set, rectangles, rounded rectangles, outlines, lines, icons, clips, glyph faces
(`Backend.glyphFace`), the window's size in points, the pointer's point, and `resolveColor` (a theme
colour and an alpha to `0xRRGGBBAA`; colours reach C resolved and alpha blends there). Every member has
a no-op default, so the terminal is untouched. The stub backend logs each call as a line (`ui text <x>
<y> <size> <weight> <rrggbbaa> "…"`, `ui round … r<radius>`, `ui shift …` and so on), which is how the
tests read what a frame draws.

### The native drawing interface

Every C and Objective-C file of the GUI draws through one header, `c/ideil_r.h`, and through nothing
else. Its implementation is the Metal backend, a static archive (`c/ideil_r_metal*`, `ideil_r_metal_a`,
linked into both GUI builds; `docs/design/native-view.md`, "The Metal backend"). The reach gate refuses
an import of a Metal symbol by any other object (the backend's `ideil_m_*` functions, which give out
its device, queue and window texture, count as Metal symbols), and an import of raylib, GLFW or OpenGL by any object
at all, with plants that must be reported and the Metal plant read as the backend's object as its
control. The window, the input and the timing are not part of it: `c/ideil_gui_nwin.m` and
`c/ideil_gui_ninput.m` call AppKit for them; the Objective-C files find the window through
`ideil_gui_nswindow`.

The primitives: a textured quad (`ideil_r_quad`: a source rectangle of a texture into a destination,
tinted), a filled rectangle, a line (a segment widened into a quadrilateral, which the chrome's `line` op
needs because its lines may be diagonal), an anti-aliased rounded box (`ideil_r_sdf`: fill, outline
inside or shadow outside), a stack of clip rectangles, targets (the window, a texture drawn into, at a
scale: the 2× frame), textures (new, update, sampling, free), readbacks (a target or the window into an
image, the window into an IOSurface for the live layer), the frame's begin, flush and present, the
window's size, and the decoder of images in memory. The PNG files of the shots are written in Lean
(`IdeilGui.Shot`, PILean's encoder) from the readbacks' pixels. Its invariants are written
in the header: the main thread; coordinates in the current target's units from its top-left; colours as
`0xRRGGBBAA` with straight alpha, blended on all four channels on the encoded values, so a target's alpha
falls below one under a translucent draw and the window is opaque; the rasterisation (no anti-aliasing
but the boxes', pixel centres, texel centres, mirroring by a negative source size, a line's square
ends); primitives queued in call order, a readback seeing only what was flushed; the backend owning
every texture from its creation to its free and keeping it while the GPU needs it; clips met with the
clip below, eight kept, a push past eight clipping without being kept.

The header holds no policy: the op decoding, the snapping to device pixels and the clip balance are
Lean's (`IdeilGui.Lower`), the glyph atlas and the caches the C callers'. A square outline is lowered as
four rectangles (`Lower.outline`: the top and bottom full width, the sides between them), in 32-bit
floats. The header also states the rules of order a backend cannot learn from the calls alone: one clip stack for every target, empty at each change of target and
at the frame's start; targets do not nest; a run of boxes holds no change of target, readback or
present; the present does not flush; a texture or target that fails to be made is NULL. The Metal
backend draws the bytes the goldens hold, the same bytes an OpenGL backend (raylib and rlgl) draws for
the same calls (measured: `docs/measurements/metal-goldens.md`); its vertices, scissor and shader hold no policy
of their own. The cell decorations' rounded boxes, which only the cells-only window
(`IDEIL_PX_CHROME=off`) draws, are the interface's anti-aliased boxes, as the pixel chrome draws the
same decorations.

The interface is the seam a port of the GUI cuts at: another backend implements the header, the reach
rule names its objects, and no other file changes. A backend's texture coordinates are top-left for
every texture.

### Measurement in the reducer

Layout and hit testing are pure, so text widths come from a table, not from IO. `State.uiMetrics :
UiMetrics` holds, for each face of `UiMetrics.faceKeys` (11, 12 and 13 points, regular and bold), the
line box and the advance of each character of `UiMetrics.chars` (ASCII, Latin-1, the chrome's symbols
and what Lean source shows in lists drawn in the UI font: Greek, sub- and superscripts and similar), in
hundredths of a point. The GUI shell asks the backend once (`IdeilGui.uiMetricsOf`), and again when the
backing scale changes. The C side draws text with exactly those advances and no kerning, so
`UiMetrics.width` is the drawn width and `UiMetrics.ellipsize` cuts a text to a width in points that the
drawing honours. A character outside the table, or a face not in it (the terminal, the stub, the tests),
gets the fixed rule `defaultAdvance` (0.55 em, a wide character 1 em, a line box of 1.2 em), so tests
are deterministic. A character is measured as the GUI draws it (`Screen.safeChar`: a bidirectional
control or an invisible character as its marker). Widths are hundredths of a point rather than whole
points because glyph advances are fractional (half-point steps at 2×), and sums of rounded widths drift.

**Points and cells meet in one place.** Every pixel painter draws a part of the window over the cells
that part stands for, and a pointer event's point is mapped to the cell it stands for by the frame's hit
map (`VM.Hit.Map`, `IdeilGui.Loop.remapMouse`), so the reducer's cell rules for presses, the wheel and
the pointer shape are the same in both front ends. A pure hit function over the same placement the
drawing uses answers points where an element has no cell of its own (the status bar: `PxChrome.hitCol`
maps a point of the band to the cell column `RunChrome.statusHit` reads). `PxGeom` (the window in points,
the editor cell in hundredths of a point, the backing scale in percent) is measured by the shell every
frame into `State.pxGeom`, which is `none` in the terminal and in stub tests that do not opt in.

### Fonts

| Use | Font | Size |
|---|---|---|
| editor | Menlo (the configured editor font file), its bold face for bold tokens | 12 points, line height 18 (`round(size × 1.5)`), VS Code's macOS defaults |
| editor symbols Menlo lacks (`⊢ ∀ ℕ ⟨⟩` …) | CoreText's cascade (`CTFontCreateForString`) | the cell's |
| UI | the system font, `[NSFont systemFontOfSize:weight:]` (VS Code's `-apple-system`), weights 400, 600 (VS Code's semibold), 700 | 11, 12, 13 points |
| icons | Codicons (`vendor/codicons/codicon.ttf`, `docs/THIRD-PARTY.md`) | per op |
| formulas | KaTeX's twenty fonts as glyph faces 3 and up (`TexMath.faces`) | per formula |

Sizes are ems, as in CSS. The editor cell is whole canvas pixels; zoom (Cmd-= and Cmd--; Reset Zoom from the
menu or the palette) steps one
point between 6 and 40 with the line height following. Codicon names map to code points through
`Ideil/UI/Codicon.lean`, generated by `scripts/gen-codicons.py`; when the font is missing the chrome draws
text stand-ins.

### Text through CoreText

All text and the Codicons are rasterised by CoreText (`c/ideil_gui_ct.m`) one glyph at a time into a
shared atlas that Lean keeps (`IdeilGui.Atlas`, below) and drawn from it. The system font at the em size lets CoreText
pick the optical size and the size's tracking, as a browser's `-apple-system` does. Each glyph is drawn
black on white with font smoothing in an RGB bitmap, and its coverage is 255 minus the green channel; the
atlas holds white with that alpha, and text is tinted when drawn. This keeps the smoothed stems' weight
on any background (the same technique Skia uses). Each glyph's origin is on a whole device pixel, with no
subpixel positioning; the pen advances by the exact advance in points, so the rounding does not
accumulate. Advances are one-character `CTLine` widths, which include the size's tracking; there is no
kerning, so `UiMetrics` stays exact. Glyphs are cached per code point, size, weight and font (8,192
entries in four 1024 × 1024 pages, all dropped and refilled when full). The editor's cell glyphs come
from the same atlas as font 1 (`c/ideil_gui_monotext.c`): a glyph wider than its cells is rasterised at
the size that fits, a narrower one centred, the line box centred in the cell. CoreText is the only text
renderer: a code point no font of the cascade has is drawn as `?`, and the reach gate refuses an object
that imports another library's text functions, such as raylib's (`LeanTests/Reach/CObjects.lean`,
`isForeignSymbol`).

An opened font file stays open for the next glyph (`c/ideil_gui_ct.m`, `base`): opening it costs ten times
the drawing of a glyph and more, and the open font also remembers which font of the cascade has a character. At most 64 fonts
are kept, each at its size and weight, and the one opened first goes when another is needed, so zoom steps do not add
up. A new file for a font lets its open ones go. Only the main thread reaches them, so there is no lock. The system
font is asked for each time: AppKit keeps it.

The grid is fixed by the line height (`round(1.5 em)`, 18 at 12 points) and the cell width,
`IdeilGui.cellAdvance` of the editor font's design numbers from CoreText (units per em, the `hhea`
ascent minus descent, the advance of `M`): the em becomes a pixel height `h = round(em × (ascent −
descent) / upm)`, the advance is truncated to whole pixels at a raster height of `h` (`2h` below 24) and
scaled back to `h`, all in 32-bit floats. For Menlo that is 7 pixels at 12 points at 1× and 14 at 2×.
The alternative, CoreText's advance rounded up (`ceil(em × advance / upm)`), gives 8 and 15 pixels: a
wider grid that would move every cell of every golden and every recorded frame, for no gain in the
glyphs, which are centred in their cells either way. The quantised width is the grid the goldens and
the frame digests record; `LeanTests/GuiFeatures.lean` pins it for Menlo and SF Mono at seven ems.


### The atlas and the texture caches in Lean

The caches decide in Lean; the native side rasterises, decodes and carries out commands.

- **The packer** (`IdeilGui.Atlas.Shelf.place`): a shelf packer per 1024 × 1024 gray-and-alpha page. A
  page fills shelf by shelf from its top and each shelf from its left, one texel clear to the right of and
  below each glyph; a glyph past the shelf's end starts a shelf below its tallest glyph, one past the
  page's end starts a page, and one past the fourth page, or past 8,192 glyphs in the table, drops every
  page and glyph (the queued draws flushed first). The goldens hold its pixels (14 of 14 at 0 differing
  pixels). Proved (`IdeilProofs.Gui.Atlas`): a placed rectangle lies inside
  the page, and placing keeps the page's rectangles pairwise without overlap.
- **The glyph table** (`IdeilGui.Atlas.Cache`): code point and key (font, size, weight, packed as the C
  side packs them) to the page's texture id, the rectangle, the bitmap's offsets and the advance, with
  hit, miss and reset counts. The advance stays the bits of CoreText's 32-bit float, so Lean passes it
  through unchanged.
- **The stores** (`IdeilGui.MaskStore.Store`): least-recently-used stores by key, one for the formulas'
  masks (2,048 masks, 64 MiB, a mask at most 16 MiB) and one for pictures (8 pictures: the image tabs and
  the chrome's picture files). A put, a test and a draw are uses. Proved (`IdeilProofs.Gui.MaskStore`): a
  put keeps a store within its byte cap and its count cap.
- **Texture ids and commands** (`IdeilGui.TexCmd`): Lean names every texture with a 32-bit id (2 to
  4,095, freed ids reused; 1 is the cell canvas, `TexCmd.canvasId`, which `Ids` never hands out) and
  writes each decision as a command: make, fill a rectangle, free, sample, clamp, flush. The executor
  (`c/ideil_gui_imgmem.c`) carries them out in order and keeps the table from an id to its texture of
  `c/ideil_r.h`. There is no name index and no glyph table in C: a primitive names its texture by id.

**One route, from the Lean thread.** Every glyph, UI text, Codicon, mask, picture file and image-tab
picture is lowered in Lean to a `quad` of its texture, with final device coordinates
(`IdeilGui.LowerText`, `IdeilGui.Lower`), from the caches' view (`CacheState.View`: the glyph table, the
text metrics, the id and size of each mask and picture, a generation). Before the chrome or a cell run is
lowered, Lean collects what the view lacks (`Lower.chromeNeeds`, `LowerText.runNeeds`; a wide fallback
glyph needs a second size, a code point no font has needs `?`, so the run loops at most four rounds),
CoreText rasterises all the missing glyphs in one main-thread call (`c/ideil_gui_raster.c`), Lean places
them and runs the commands in a second call. When that call empties the atlas (its pages or its table are
full), every glyph the view held goes with it, so the chrome's needs are read again from the new view and
given again (`Lower.Needs.supply`, at most four rounds); otherwise the chrome would be lowered without the
glyphs it held before and its bytes kept until the next change of the caches. The drawing code on the main thread never asks the Lean
thread for anything, so there is no hand-over between the threads, no timeout and no missing-glyph
fallback. UI-text measurement (`UiMetrics`) and the glyph-face advances are computed in Lean from the same
table (`Caches.uiMeasure`, `uiAdvances`, `glyphAdvance`), so measure and draw agree by construction.
Every change of the view bumps its generation (`View.bump`): every change of the caches is an operation
(`CacheState.Op`, `OpGet`) carried out by `run` or `runGet`, proved to keep the view or make a larger
generation), and the chrome and image-tab memos are keyed by it. What is proved: each change keeps the view
or makes a larger generation (`IdeilProofs.Gui.Caches.run_view`, `runGet_view`), and the bytes a store sends
are the bytes of its parts for the view it is given, which a view of a larger generation keeps valid
(`IdeilProofs.Gui.Lower.frame_bytes`, `valid_of_gen_lt`). What is tested, not proved: that the frame is
lowered with the current view (`Native.sendFrame` reads it from `Caches.view` just before), so that cached
bytes name no freed or reused texture id; the GUI suites and the goldens draw with it. A use (`State.touch`)
changes only the eviction order, not the view. Each frame notes the masks and pictures it draws as uses, in draw order
(`Store.drawn`, memoised by the ops' and images' generations).

Alternatives rejected: keeping the C glyph table filled ahead by Lean (two tables to keep in step, and the
lookup stays in C); asking per glyph from the drawing thread (the launch paid one hand-off per glyph, about
+30 ms); a hash map for the view's tables (the reference is shared between threads, so each insert copies
the whole bucket array; a tree copies one path, and a lowering's misses are added in one batch).

**The stores' order.** The mask store keeps its textures in a balanced tree by key and its order of use in
a second tree by use tick (`MaskStore.Store.order`), so a use is two path copies and the least recently
used texture is the first key, not a scan of 2,048 entries.

### The sub-point primitive

Five constructors take **signed coordinates in hundredths of a point**:

| Op | Drawn by the native backend |
|---|---|
| `rule x y w h color` | each edge on the nearest device pixel; a rule of non-zero size at least one device pixel thick, as browsers draw borders |
| `glyph x y ch face size color mirror` | the atlas's glyph, its baseline origin on the nearest device pixel; `mirror` reflects it in the vertical through the origin (TeX's `\reflectbox`) |
| `tile col row cols rows x y` | a block of the canvas at that origin, in op order, so a clip in force cuts it |
| `shift dx dy op` | any op moved; for a whole-point drawing op the store moves the next op, any other op is moved in its own fields (`Render.drawChrome`), so the clip stack never sees a moved scissor |
| `bitmap key x y w h color` | a stored mask (white with coverage as alpha, `Backend.memPut`) tinted and drawn at its pixel size |

Faces: 0 the UI font, 1 the editor font, 2 the Codicons, 3 to 31 a font file given with
`Backend.glyphFace` (`ChromeOp.faceFile`, `faceLimit`); a face without a file draws in the UI font.

`ChromeOp.translateSub dx dy` (hundredths) and `ChromeOp.translate dx dy` (whole points) cover every
constructor: an op whose `bounds` end at or before the window's left or top edge is dropped; one partly
outside is kept for the clip to cut; a whole-point op moved by whole points to where its `Nat` fields can
hold it keeps its constructor (so a translated scene compares equal to the scene built in place),
otherwise it is wrapped in `shift`; `shift` offsets add up and unwrap again; a `clip` is never dropped,
so its `unclip` still pairs with it (it moves to the whole points that hold the moved rectangle, cut at
the window's top and left edges, empty when nothing is left); `unclip` and the `tiles` marker stay.
`ChromeOp.bounds` may overstate an op's extent (a text run as 2 em a character, a glyph 4 em from its
origin) and never understates it; a `tile` has no bounds and is never dropped.

Choices, each between real alternatives:

- **Hundredths of a point, not 1/64 point.** UI text is already measured in hundredths (`UiMetrics`, the
  cell size × 100), so a position computed from advances needs no conversion, and both units hold a half
  point (a device pixel at 2×) exactly. LeAnTeX's scaled points (1/655360 em) convert with one rounding:
  at 14.52 points to the em the error is at most 0.005 point.
- **Signed coordinates on the new ops only.** The whole-point ops keep `Nat` fields, so no existing
  producer changes, and reach negative positions through `shift`.
- **A tile as an op**, not two more numbers in the flat `Screen.tiles` array: an op has a clip and an
  order for free, and pixel scrolling needs both (`scrolling.md`).
- **One `shift` wrapper** instead of a signed twin of every whole-point op, which would double the family
  and every match on it; the wrapper also covers constructors added later.
- **Device-pixel snapping.** Positions finer than a device pixel would blur atlas glyphs and make a thin
  rule one or two pixels thick depending on where it falls; a glyph's size is rounded to whole device
  pixels, since the atlas is keyed by it.

**Formulas as ops** (`Ideil/UI/TexMath.lean`). For a formula at an em of `E` hundredths of a point with
its baseline origin at (`X`, `Y`), a length `v` of LeAnTeX's display list (scaled points of the em) is
`s(v) = round(v × E / 655360)` hundredths. A glyph item becomes `.glyph (X + s x) (Y + s y) ch
(faceFile + i) (s size) c` with `mirror` set inside a mirrored range, where `i` is the face's index among
KaTeX's twenty fonts; a rule becomes `.rule`; each line's items are offset by the line's baseline; the
display list's paths become `.bitmap` masks that `Ideil.Core.PathFill` fills at device pixels, each
mask's rectangle snapped to whole device pixels as a browser snaps an element's box, with the formula's
origin on a whole device pixel so a mask's key is the same wherever the formula is drawn. Item colours
are read as CSS colours; an item without one, or with one a browser does not know, takes the ink
(`Color.default`). See `math-renderer.md`.

### Anti-aliased rounded shapes and shadows

VS Code's corners are a browser's exact arcs with one device pixel of coverage anti-aliasing, and its
shadows are CSS blurs. IDEiL draws every rounded op with one fragment shader (`c/ideil_r_metal_msl.c`,
`ideil_r_sdf`)
that evaluates the rounded box's signed distance `d` per device pixel: coverage `clamp(0.5 − d)` for a
fill, the band `−thick < d < 0` for an outline (inside the rectangle, as CSS borders are), and for a
shadow `½ erfc(d / σ√2)` with σ = blur / 2 (CSS's blur radius is 2σ), outside the box only. A shape's box
travels in its four vertices (the offset from its centre as the texture coordinate; the half size, the
radius and the thickness packed into the normal), so each shape is one quad. The same shader draws every
other primitive (a texture times a colour), so one pipeline draws a run of primitives and nothing is
flushed between a shape and the text beside it (`ideil_r_sdf_end` closes the run). Square rectangles
and lines are the interface's rectangles and lines (crisp at whole points), and a square outline is four
of its rectangles. The overlays use VS Code's shadow parameters (the quick pick and dialogs a 20-point blur,
the find widget and notifications 12, the context menu 8 with a 2-point spread). A frame's primitives
go to the GPU as one vertex buffer per flush (`native-view.md`).

### 1× rendering and the 2× offscreen frame

`ideil_gui_dpi()` (`c/ideil_gui.h`) is the one source of the backing scale, used wherever C needs it
(window set-up, the cell size, the UI text, the reported DPI). `IDEIL_GUI_SCALE=1` makes it 1 and gives
the window a backing store of one pixel a point (`c/ideil_gui_nwin.m`), so every part of the shell agrees
on one scale; at 1× card borders and separators are one pixel and the CoreText text is rasterised at 1×.

`IDEIL_GUI_SCALE=2` pins the scale to 2 on any display. On a 1× backing the canvas is made at twice the
window's points and the frame is composed into a 2× target of the drawing interface at scale 2 (the
pass's units are half pixels, the transform a Retina viewport applies), a pending shot is read from
that target, and the target is drawn onto the window at half size (`c/ideil_gui_scale.c`). The
interface's clip rectangles are set in the target's pixels and the shape shader undoes the scale for its
boxes (`c/ideil_r_metal_rec.c`, `c/ideil_r_metal_prim.c`). On a 2× backing the
variable changes nothing else. The scripted launchers (`scripts/gui-drive.sh`, `scripts/reference-shots.sh`,
`tests/gui/golden.sh`) set `IDEIL_GUI_SCALE=2` before their extra environment, so a scripted run gives a
Retina display's image on any display and the goldens compare on either; `golden.sh` fails on a shot that
is not 2,880 pixels wide, and a pixel probe that prints no number fails. Interactive launches set
nothing and run at the display's own scale. Web views over the window are composited into shots by Lean
at the pixel rectangle the scale gives.

### The frame as primitives

The native backend keeps a frame's stored layers in Lean (`Lower.withStore` over it):
the chrome ops as `Lower.PxOp`, the cell decorations as `Lower.DecoOp`, the tiles, the tile shift of the
test hook, the cursor and the glyph faces that have a font file. `Lower.Store.frame` turns them into one
`ByteArray` per frame, for the geometry that `ideil_gui_begin` reports (the window's width in points, the
canvas's and the cell's size in pixels), and `ideil_gui_frame_set` hands it to the C side, which holds it
until the next one. `ideil_gui_compose` walks it (`c/ideil_gui_pxplay.c`) between the frame's start (and
the 2× target, when there is one) and the shot. The parts, in their order of draw: the chrome before the
first `tiles` marker (only when an op comes before it), the canvas (tile by tile, at most 64 tiles, or
whole at the origin), the decorations, the image tabs' layer, the chrome after the marker, the cursor.

The encoding is 32-bit little-endian words: a code, the fields (`IdeilGui.arity` of them), and for text,
an image path or a mask key the byte count and the bytes with a zero at the end; a float is its bits. The
codes are 0 `rect` (x y w h, rgba), 1 `quad` (texture id, source box, destination box, rgba), 2 `line`
(x0 y0 x1 y1 thick, rgba), 3 `sdf` (box, radius, thickness, rgba, kp), 4 `sdfEnd`, 5 `clipPush` (box),
6 `clipPop`, 7 `text` (x y, size, weight, rgba, kp, bytes), 8 `icon` (code point, x y, size, rgba, kp),
9 `glyph` (code point, face, raster size, atlas scale, origin in device pixels, mirror, kp, rgba),
10 `image` (box, path bytes), 11 `mask` (x y, rgba, kp, key bytes), 12 `images` (points per canvas pixel).
A texture is an opaque id (1: the cell canvas); the C side keeps the id-to-handle table. The bridge stops
at a short or unknown primitive, and calls nothing but the drawing interface.

Snapping is exact (`Lower.snap`): a coordinate in hundredths of a point times the canvas width over
`100 ×` the window width, to the nearest integer, a tie up (toward the larger pixel). It places a rule's
four edges (at least one device pixel apart), a glyph's origin and a canvas block's top-left. A tie
goes the same way at every position, so a whole-pixel move moves every edge by the same number of
pixels (`snap_add`) and a rule keeps its width wherever it lies. The rejected alternative, a tie away
from zero (C's `roundf`), moves an edge at a tie by one more pixel when the coordinate is negative (a
rule or a tile partly left of or above the window); the two rules differ only past the window's edge,
and the 14 goldens are the same to the pixel under both. At a fractional scale (1.25×, 1.75×) a coordinate can fall exactly between
two pixels; no rule makes that exact, and the tie goes up for both edges, so the width stays the
rounded width. Every other
float is computed in 32-bit floats in the order the C replay computed it, so the 14 goldens stay at 0
differing pixels. Each part is balanced: an unclip without a clip of its part is dropped, and the clips a
part leaves open are popped at its end, where the C replay reset the stack. A part never has more than the
eight clips the C side keeps (`clipKept`) pushed: a clip nested deeper pops the top and pushes its
intersection with the top (`Box.meet`, the C side's arithmetic), and its unclip pops that and pushes the top
again. Letting the C side count the pushes it does not keep was the other choice; it would only report a
frame drawn wrong, where the lowering draws it right.

The chrome, the decorations and the tiles are lowered again only when they or the geometry change
(`Lower.Memo`, keyed by a change counter of each store, the geometry and the faces); the cursor and the
assembly of the parts' bytes are per frame.

Every primitive is one call of `c/ideil_r.h`; the bridge does no arithmetic but the decoding. The image
tabs (fit or scale, centred, VS Code's transparency grid, clipped) are lowered in Lean too
(`Lower.lowerImages`, memoised by the images' generation, the view's generation and the clear colour);
an image tab's sampling (pixelated from 300 %) is a texture command when the tab is drawn.

### The theme designer on the pixel layer

The theme designer (`theme-designer.md`) is laid out and driven in cells in every front end; with pixel
chrome `Ideil/UI/PxThemeEd.lean` draws its parts in the UI font over exactly the cells they stand for:
toolbar buttons, page pills with their counts, the slot list with colour chips and ratios, the card under
the selected row as a widget with its controls as small buttons (two rows of cells, so each control is
clickable through its cell), the OKLCH strips (`PxPicker`), the tray and the hint row. Because every part
covers its own cells, presses, the wheel and the pointing hand keep the cell rules, and the terminal and
the GUI share one reducer path; the cost is rows one cell high (18 points at the default font) rather than
VS Code's 22. A press on an OKLCH strip sets the component at that point from the cell's fraction
(`Mouse.frac`), and the colour is brought into sRGB by `Color.gamutMap`. The list scrolls by points on
`RowScroll` (`scrolling.md`), and a press in it reads the drawn row from the event's point in the
designer's own press arm. The preview's named targets (`theme.preview:<region>`) come from the scene's
region table, never from decoding the drawn pixels, so no end-to-end check is circular. Counts and
contrast ratios are computed once per frame, not per pill or row.

## Alternatives considered

- **Cells for the chrome** (box-drawing characters, cell-high rows): cannot draw VS Code's chrome.
- **Measurement through IO in the reducer**: the reducer is pure; the table is fetched once.
- **Kerning**: the drawn width would differ from the measured width.
- **stb_truetype for the UI and editor text**: IDEiL's text must match macOS's own rendering of the
  system font (its smoothing, its optical sizes, its bold and semibold instances) and draw the editor's
  bold face rather than a doubled glyph, which CoreText provides. A second renderer also cost a set of
  font atlases at every start and every zoom, which the CoreText path never read; without them a
  hidden launch is about 25 ms shorter and the GUI's resident set 21 to 25 MB smaller
  ([`docs/measurements/text-renderer.md`](../measurements/text-renderer.md)). There is no fallback
  renderer.
- **Subpixel glyph positioning**: glyphs from the atlas would blur; whole device pixels with exact pen
  advances keep the error under a quarter point at 2× without accumulating.
- **1/64 point units, signed twins of the whole-point ops, sub-point fields in `Screen.tiles`** (see the
  sub-point primitive).
- **Anti-aliased fractional rule edges**: a half-point fraction bar would be a grey two-pixel band.
- **A graphics library's calls spread over the C files**: a port would touch every file that draws, and
  no gate could tell a drawing file from a windowing one. One header with one backend leaves a port one
  archive to replace, and the reach rule keeps it so.
- **A library's shapes in the interface** (outlines, rounded fans, polygons): each would be a primitive
  a backend must copy pixel for pixel. The interface has the primitives the frame needs; a square
  outline is four rectangles in its caller, and the one shape no primitive draws, the cells-only
  window's hard-edged rounded box, is the anti-aliased box that the pixel chrome draws.
- **The caches in C** (the atlas, the glyph table, the mask store and the picture cache): the policy a
  second backend would have to copy, out of reach of the proofs. A native backend carries out commands
  and holds two lookup tables.
- **Glyphs resolved before the frame**: Lean would have to compute every glyph key the C replay asks for
  (the sizes are 32-bit float arithmetic of the replay, the wide-glyph fallback depends on an advance),
  and a page drop in the middle of a frame would lose the glyphs of ops already sent. The ask keeps the
  replay's own keys exact.
- **Lean called on the main thread**: the main thread is not a Lean thread, and Lean objects would be
  touched by two threads; the ask runs the answer on the waiting Lean thread instead.
- **Masks uploaded on their first draw**: each mask's pixels would stay in memory until it is drawn; the
  commands make the texture at the put, and the store counts the same bytes.
- **PNG files in the interface**: the decoder of pictures sits in the backend with the textures (ImageIO);
  the shots' PNG files are written in Lean by PILean's encoder, so no backend has to write them.
- **The op store and its replay in C** (one FFI call per op, the replay's decoding, snapping and clip
  reset in C): the policy a second backend would have to copy. The lowering in Lean is pure, tested on
  the stub backend and proved about; the C side is a bridge a Metal executor replaces without policy.
- **Snapping in 32-bit floats** (`roundf(x × kp)` on a float of the hundredths, as the replay did):
  identical at every tie of a single coordinate, but a rule's far edge `roundf((x + w) × kp)` can round
  a float sum that misses an exact tie the other way; exact integers make the rule's width depend on the
  coordinates only, and let `snap` be proved monotone. No golden pixel changed.
- **One primitive list per part, sent separately**: more FFI calls and copies for no gain; the parts
  are cached as bytes and joined once a frame.
- **The targets and clears in the list**: the 2× target and the shots read back between them stay in
  `ideil_gui_compose`, which keeps the readback and the test hook out of the list.
- **The theme designer in its own point geometry** with a point-to-cell map: every press and wheel rule
  would need a second path, and the hit map would change.

## Measurements

Where a figure below names no machine or no date, it was not recorded.

- **Text width**: a 38-character breadcrumb is 513 device pixels of ink in VS Code 1.145.2 at 2× and 520
  with CoreText at 13 points in IDEiL (a 2 % difference, from the tracking table and kerning).
- **Glyph cost**: the first frame rasterises about 150 glyphs (about 3 ms); a keystroke frame rasterises
  none.
- **The sub-point golden** (`tests/gui/golden/half_tile.png`, 2×, every canvas tile half a point off with
  the test hook `IDEIL_GUI_TILE_SHIFT=50,50`): the editor tile equals the unshifted shot moved by exactly
  one device pixel right and down (3,646,346 of 3,646,928 pixels; the rest are overlays drawn over the
  tiles, which do not move); a 0.3-point rule at y 700.5 covers exactly device row 1401 and a 1.25-point
  one rows 1409 to 1411. The reference differs from `reference_1_project` by 1.9 % of its pixels (20.7 % in the
  worst 64-point tile), so the comparison catches a tile drawn on the whole point.
- **The 2× offscreen frame**: on a 2560 × 1440 display at 1×, the goldens compared at 0 differing pixels
  with `IDEIL_GUI_SCALE=2`; the 1× shots of the same scenes differ from the goldens by 6.5 to 15.5 ‰ of
  their pixels, all of them glyph pixels (text rasterised at one pixel a point).
- **The frame lowered in Lean** ([`docs/measurements/frame-primitives.md`](../measurements/frame-primitives.md)):
  the 14 goldens at 0 differing pixels; a typing frame's begin to flush 1.28 to 1.84 ms against 1.22
  to 1.83 ms with the op store in C, a 120 Hz notch stream's 0.87 to 1.26 ms against 0.74 to 1.06 ms,
  the runs of one build as far apart as the builds.
- **The caches in Lean** ([`docs/measurements/texture-caches.md`](../measurements/texture-caches.md)): the
  typing and scrolling frames as before within the spread of runs; an ask of the Lean thread for a glyph
  7.7 µs, about 20 ms over the 2,600 glyphs of a launch; about 2 MB more peak resident set on a math
  document.
- **The theme designer's pixel ops**: 0.20 ms per pointer move (median, load average 12) with the counts
  and ratios computed once a frame (0.52 ms when they are recomputed for every pill and row).

## What is tested and what is proved

The proofs that touch this layer: `IdeilProofs.UI.Layout.Rect.pxContains_iff` and
`pxContains_of_isEmpty` (`proofs/IdeilProofs/UI/Layout/Rect.lean`), about rectangles, and
`IdeilProofs.Term.Screen.translate_zero` (moving an op that is not a `shift` and not wholly outside the window
by (0, 0) gives it back). About the frame's primitives (`proofs/IdeilProofs/Gui/Lower.lean`,
`proofs/IdeilProofs/Gui/Prim.lean`): `snap_mono` and `snapH_mono` (snapping is monotone), `snap_mul` (a
value on the grid stays), `snap_add` (a move by whole pixels moves the snapped coordinate by as many),
`lowerChrome_balanced` and `parts_balanced` (every clip a lowered frame pushes is popped, a pop never finds
the stack empty, a push never finds the eight clips the C side keeps), `encode_data` and `decode_encode` (the bytes are the spec's and read back to the
primitives), `frame_bytes` and `frame_balanced` (the bytes `Store.frame` sends, cached parts included, are
the bytes of the store's parts, for a store that is `Valid`), and the theorems that the empty store and
every change of the store keep it `Valid` (`valid_empty`, `frame_valid`, `push_valid` and the others,
`valid_of_gen_lt` for a view of a later generation). That every change of the caches' view makes a larger
generation is proved (`proofs/IdeilProofs/Gui/Caches.lean`): every change of the caches is a value of the
closed types `CacheState.Op` and `CacheState.OpGet`, whose fields are plain data, carried out by
`CacheState.run` and `CacheState.runGet`; `run_view` and `runGet_view` state for every operation and every
state that the view after it is the same view or one of a larger generation, proved by cases from one lemma
per operation of `CacheState.State` (`glyphs_view`, `clearAtlas_view`, `freeDropped_view`, `picturePut_view`,
`maskPut_view`, `metricsPut_view`, `setMono_view`, `setIcons_view`; `touch_view`, `touchAll_view` and the
other uses leave the view as it is); `valid_of_run` and `valid_of_runGet` carry a valid store across such a
change. The reference that holds the caches (`Caches.state`) is private and starts as `IO.mkRef {}`; each
use of it is `state.modify (run op)`, `state.modifyGet (runGet op)` or a read bound to a name that only the
projections `State.view`, `State.atlas` and `State.masks` take; other modules read the view through
`Caches.view`. The proofs check decides these rules exactly on the elaborated declarations of the shipped
GUI (`ProofsCheck.guarded`, `guardFaults`): the three forms, the exact initializer, no name of the state's
module that can make or hold a state outside it but the type, the interpreters and the projections, the
operations' fields read from their constructors' types, and the exact statements of the two theorems. Its
self-test plants each rule's failure (`tests/fixtures/proofs/ProofsPlanted/`), and the design and its limits
(C code, IR given to the compiler directly, the compiled code) are in `docs/design/proofs-package.md`
("The gate", limit 7). The interpreters are `@[inline]`, so a write compiles to the operation's call with
no value of `Op` made. `LeanTests/TextureCaches.lean` checks the generation on scripted runs and
that the interpreters give what the operations give.
Nothing about the pixels drawn is proved.

- `LeanTests/PixelChromeBase.lean`: the stub's log line for every primitive, `PxLayout`'s invariants at
  1280 × 800, 1920 × 1200 and 200 %, the mouse in points, the status bar's pieces, ops and hit targets
  (in points the same items as in cells).
- `LeanTests/SubPoint.lean`: every sub-point op's backend call with its signed hundredths, `shift`,
  `translate` over one sample of every constructor (their number read from the environment at compile
  time, so a constructor added without a sample fails), `bounds`, a TeX fraction's display list as ops,
  the terminal's cell diff unchanged by chrome, the 32-bit limits.
- `LeanTests/PixelChrome.lean`, `LeanTests/PixelHitPath.lean`: composed frames and the hit path, pinned
  by digest.
- `LeanTests/FramePrimitives.lean`: frames drawn on the stub backend with the native backend's store,
  lowered at 2× and 1×: ties and negatives of `snap`, a rule, a glyph and a canvas block of the sub-point
  sample on their device pixels, stray clips balanced, real frames (two windows and every scene) decoded and
  balanced within the clips the C side keeps, ten nested clips drawn each in its own clip on a model of the
  C side's stack, the bytes against the parts, a frame with unchanged ops not lowered again.
- `LeanTests/ThPixel.lean`, `tests/gui/theme_mouse.txt`: the designer's pixel chrome and its targets.
- `tests/gui/golden.sh` with `tests/gui/golden/`, including `half_tile.png`: whole windows compared
  pixel by pixel at 2×; `tests/gui/reference_1x.txt`: a run at 1×.

## Known limits

- Glyphs sit on whole device pixels: a position finer than a device pixel is rounded, at most a quarter
  point at 2× and half a point at 1×.
- No kerning in the UI font.
- Rules are at least one device pixel thick, so a rule thinner than a device pixel is drawn thicker than
  its size.
- `ChromeOp.bounds` overstates text and glyph extents, so an op slightly outside the window can be kept
  for the clip rather than dropped.
- A glyph of a font-file face (3 to 31) on screen is exercised by the formula paths and the goldens that
  show formulas; the stub tests pin the calls for every face.
- At 1× text is rasterised at one pixel a point, so 1× shots are not comparable with the 2× goldens;
  scripted runs use the 2× offscreen frame for that reason.
- The theme designer's rows are one cell high, not VS Code's 22 points.
- The drawing interface's quads, rectangles and lines are the GPU's rasterisation by pixel centres: the
  backend is compared with the goldens, not proved equal to them.
- A texture freed while a queued draw still uses it is the caller's error (the atlas flushes before it
  drops its pages); the interface does not check it.
