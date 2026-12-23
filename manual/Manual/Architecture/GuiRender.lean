/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Manual.Figures.Arch
import Manual.Figures.Legend
import VersoManual
import Manual.Meta
import IdeilGui.Keys
import IdeilGui.Compose
import Ideil.UI.Composition
import IdeilGui.Mouse
import IdeilGui.Render
import IdeilGui.Palette
import IdeilGui.Loop
import IdeilGui.Caches

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open IdeilManual

#doc (Manual) "GUI Rendering and Input" =>
%%%
tag := "arch-gui-render"
htmlSplit := .never
%%%

This chapter tells how a {name}`Ideil.Term.Screen` becomes pixels in the window. It also tells how
the keys and mouse events of the window become the events of the reducer. The two directions are
split in the same way. The decisions are pure Lean, and the tests check them on the stub backend.
The C and Objective-C side only draws what it gets told, and packs what it gets into plain words.

# From a Screen to Backend Calls
%%%
tag := "arch-gui-render-plan"
%%%

{name}`IdeilGui.plan` calculates the calls of a frame from the previous screen and the new one. The
cell grid goes through the same diff as the output of the terminal
({ref "arch-term-ansi"}[Terminal Output]):

* IDEiL splits each changed run at style changes. Thus one `drawRun` covers a maximal stretch of
  equal style.
* A wide glyph gets its own run after its blank continuation cell. Thus IDEiL paints the
  background of the continuation before the glyph that goes over it.
* IDEiL sends the stored layers (decorations, images, pixel chrome, tiles) completely: a clear,
  then each item. It sends them only when they are different from those of the previous frame.

{name}`IdeilGui.frame` makes the calls. The plan is pure. Thus the stub suite fixes exactly what
each frame sends.

:::drawn IdeilManual.Figures.Arch.framePicture
A frame from the reducer's state to the window. The calls are the constructors of
{name}`IdeilGui.Op`.
:::

```lean (name := guiPlanEx)
open Ideil.Term IdeilGui in
#eval do
  let a := (Screen.blank 10 1).putStr 0 0 "x := 1"
  let b := a.putStr 0 5 "2"
  for (op : Op) in plan (some a) b do
    if let .run c r t _ := op then
      IO.println s!"run at {c},{r}: {t.quote}"
```

```leanOutput guiPlanEx
run at 4,0: " "
run at 5,0: "2"
run at 6,0: " "
```

One cell changed, and IDEiL draws three. The ink of a glyph can go past its cell (a `●`, a wide
symbol in a narrow cell). Thus, in a diff, IDEiL also paints again the unchanged neighbors on the
two sides of a run. The old glyph then leaves no sliver.

# Drawing
%%%
tag := "arch-gui-render-draw"
%%%

The native side keeps the cells in a persistent offscreen canvas, the texture that the diff of the
plan assumes. The other layers stay in Lean ({name}`IdeilGui.Lower.Store`). At the end of each
frame, Lean lowers them to the primitives of the drawing interface
({ref "arch-gui-render-lower"}[The Frame as Primitives]). The native side draws the primitives in
`endFrame`, in this order:

1. the pixel chrome under the tiles
2. the canvas, either completely or tile by tile at the points that the pixel layout gives
   ({ref "arch-ui-chrome-layout"}[Units and the Composed Layout])
3. the decorations
4. the images
5. the pixel chrome over the tiles
6. the cursor.

Small C or Objective-C files hold the texture caches. They draw through the drawing interface
({ref "arch-gui-render-native"}[The Drawing Interface]):

* *Cell glyphs* come from a CoreText atlas of the editor font, with CoreText's own font
  cascade. Thus IDEiL draws a character that Menlo does not have (`∀`, `⟨`, CJK) from a fallback
  font, centered in its cell. IDEiL draws a code point that no font has as `?`. CoreText is the
  only text renderer of the app. Lean lowers each run of cells to primitives
  ({name}`IdeilGui.LowerText.runPrims`): the background, a quad of the atlas for each glyph, and
  the underline. The native side keeps the bytes in a queue and draws them before its next job
  ({file}`c/ideil_gui_runq.c`). The width of a cell comes from the design numbers of the editor
  font ({name}`IdeilGui.cellAdvance`).

  IDEiL rasterizes a glyph the first time that it draws it. Immediately after the first frame, the
  loop makes the backend rasterize printable ASCII and the symbols that Lean source uses most. This
  is {name}`IdeilGui.warmGlyphSet`, regular and bold, and costs about 0.1 s one time. Thus the first
  frame of a file draws from the atlas.
* *The pixel chrome* is a store of operations in window points ({name}`IdeilGui.Lower.Store`).
  IDEiL lowers it to primitives when it changes, and the native side draws them each frame
  ({file}`c/ideil_gui_pxplay.c`). The store has space for {name}`Ideil.UI.Draw.opStore`
  operations at the start. It gets more space when a frame must have more, up to
  {name}`Ideil.UI.PxFrame.opMax` operations and {name}`Ideil.UI.PxFrame.poolMax` bytes of text. A
  composed frame always fits.

  If an operation finds no space, IDEiL counts it, and never draws half of it
  ({name IdeilGui.Backend.chromeStats}`Backend.chromeStats`, the probe key `store` of the scripted
  GUI: `ops N pool B dropped D cut C`). {name}`Ideil.UI.PxFrame.screen` leaves out whole formulas
  past the space of the store, and counts them in
  {name Ideil.Term.Screen.formulasCut}`Screen.formulasCut`. It never leaves out the chrome.

  A fragment shader draws rounded rectangles, strokes and soft shadows. It evaluates the signed
  distance of the rounded box for each device pixel, so corners are anti-aliased at any radius. The
  box of a shape is in its own four vertices. Its offset from the center is the texture coordinate.
  The half size, the radius and the thickness are the normal. Thus the shader uses no setting for
  each shape.

  The shader also draws each other primitive of the frame: a texture times a color. Thus one
  pipeline draws a run of primitives, and no flush occurs between a shape and the text next to it.
  A texture change only starts a new draw in the same command buffer. The flush copies all
  vertices of the frame into one vertex buffer. The shader is in the backend of the drawing
  interface ({file}`c/ideil_r_metal_msl.c`).

  UI text comes from the same CoreText atlas. Lean lowers it glyph by glyph to quads on whole
  device pixels, with exactly the advances that it measured for the layout
  ({name}`IdeilGui.LowerText.textFold`;
  {ref "arch-ui-chrome-ops"}[The Chrome as Operations]). Icons are glyphs of the Codicons font,
  also from this atlas.
* *Images* are of two kinds:

  * files (an image tab, or a picture file of the chrome), kept as textures in a store of eight
    pictures
  * the masks of the paths of the formulas. IDEiL fills them in Lean, and keeps them as textures
    under a key. It evicts them, least recently used first, past 64 MB or 2048 entries. It refuses
    a mask over 16 MB. {name IdeilGui.Backend.memStats}`Backend.memStats` reads the counts of the
    store (the probe `masks`).

  Lean decides what the two stores keep
  ({ref "arch-gui-render-caches"}[The Glyph Atlas and the Texture Stores]).

  The drawn file icons ({api}`IdeilGui.FileIconStore`) are masks of this kind. The GUI loads the
  file `file-icons.bin` into the store. The program `ideil-art` ({file}`IdeilArt/Main.lean`, which
  draws with PILean) writes this file at build time. The GUI puts back an icon that the store
  evicted. The map from a name to an icon is data in {api}`Ideil.UI.FileIcons`.

  The stub backend keeps its masks in a store of {api}`IdeilGui.MaskStore` too. IDEiL draws a mask
  tinted, in operation order (a quad of its texture, from
  {name Ideil.Term.ChromeOp.bitmap}`ChromeOp.bitmap`), at its own pixel size. Its top-left corner is
  on the nearest device pixel.

# The Palette and the Title Bar
%%%
tag := "arch-gui-render-palette"
%%%

Lean resolves the colors. {name}`Ideil.UI.ThemePalette.ofTheme` takes twenty words from the theme.
These are the default text and background, the cursor, the decoration line and the sixteen ANSI
colors. The background is also the clear color of the window. `present` sends them when they change.

A role that the theme leaves at the default of the terminal falls back to a built-in constant. The
palette is defined in the UI core, so that the theme designer resolves a frame as the backend draws
it ({name}`Ideil.Term.Screen.resolve`). {api}`IdeilGui.Palette` exports it again for the shell.

The window keeps the native macOS title bar, made transparent and full-size. Thus IDEiL draws its
own title row of 32 points under the traffic lights. {file}`c/ideil_gui_titlebar.m` decides a press
on that row, in this order:

1. In the resize margin of AppKit, IDEiL leaves the press to AppKit, which resizes. In this margin,
   the frame view of the window answers its own hit test. The margin is about 2 points inside the
   top edge, and more at the corners.
2. On one of the controls of IDEiL, or on a traffic light, it is a press. The controls are the
   rectangles that {name}`Ideil.UI.PxTitle.noDrag` sends each frame.
3. In all other places, it moves the window. A double press zooms or minimizes the window, as the
   system setting says.

The appearance of the window follows the theme. Thus a light theme gets a light title bar.
`IDEIL_TITLEBAR=native` restores the standard title bar.

# The Drawing Interface
%%%
tag := "arch-gui-render-native"
%%%

The C and Objective-C files of the GUI draw through one header, {file}`c/ideil_r.h`. Only the
backend calls the drawing functions. The backend is Metal, linked as one archive:
{file}`c/ideil_r_metal.m`, {file}`c/ideil_r_metal_enc.m`, {file}`c/ideil_r_metal_read.m`,
{file}`c/ideil_r_metal_tex.m`, {file}`c/ideil_r_metal_rec.c`, {file}`c/ideil_r_metal_prim.c` and
{file}`c/ideil_r_metal_msl.c`, in both builds of the GUI.

The PNG files of the shots are not in the interface. The C side reads the pixels back and keeps
them ({file}`c/ideil_gui_win.c`), and {api}`IdeilGui.Shot` writes them with the PNG encoder of
PILean. The interface has these primitives:

* a quad: a rectangle of a texture drawn into a rectangle, with a tint
* a filled rectangle, and a line of a given width
* a rounded box with anti-aliased edges: filled, an outline inside, or a soft shadow outside
* a stack of clip rectangles
* targets: the window, or a texture that IDEiL draws into, at a scale (the 2× frame)
* textures: make, update, set the sampling, free
* readbacks: a target or the window into an image in memory, and the window into an IOSurface
* the start, the flush and the present of a frame, and the size of the window
* images in memory: decode a picture, free its pixels.

The header states the rules that each backend must keep:

* All calls are on the main thread, except the images in memory.
* Coordinates are in the units of the current target, from its top-left corner.
* Colors are `0xRRGGBBAA` with straight alpha. A draw blends all four channels, on the encoded
  values. The window is opaque.
* Quads, rectangles and lines have no anti-aliasing. The centers of the pixels and of the texels
  decide the result.
* Draws are queued in the order of the calls. A readback sees only what was flushed.
* The backend owns each texture until it is freed. The caller flushes before a free, and the
  backend keeps the texture until the GPU does not use it.
* A texture or a target that the backend cannot make is `NULL`. A decoder does not decode an image
  that has more than 2^26 pixels.
* A clip is the intersection with the clip below it. The stack keeps eight clips.
* The clip stack is one for all targets. It is empty at each change of target and at the start of
  a frame.
* Targets do not nest. From a target, the next target is the window.
* A run of rounded boxes has no change of target, readback or present in it.
* The present does not flush. It shows what the last flush sent.

The interface holds no policy. Lean lowers the operations and snaps them to device pixels
({api}`IdeilGui.Lower`). Lean also keeps the glyph atlas and the caches. Lean draws a square
outline as four rectangles, in 32-bit floats. The window in cells only
(`IDEIL_PX_CHROME=off`) draws its rounded decorations as the boxes of the interface, as the pixel
chrome does.

The reach gate ({ref "arch-testing-gates"}[Gates]) refuses an import of a Metal symbol by an object
outside the backend, and an import of raylib, GLFW or OpenGL by any object. The functions of the
backend that give its Metal objects ({cfun}`ideil_m_device` and the other `ideil_m_` functions)
are Metal symbols for this rule. A Metal plant in the object that draws the frame's primitives must
be refused. The same plant in the object of the backend must not be refused. A plant that gets the
device with {cfun}`ideil_m_device` and sends it a message must be refused in an object outside the
backend. A plant of raylib, GLFW and OpenGL must be refused in both objects.

The Metal backend records each call as vertices in one array. It groups them in draws (one texture,
one sampler, one scissor) and in passes (one target). The flush copies the array into one vertex
buffer and encodes all passes in one command buffer. One fragment shader draws all primitives. It is
written in the Metal Shading Language, and IDEiL compiles it when the backend starts. The window's
frame goes into a texture, and the present copies that texture into the drawable of the layer. The
present does not wait. The pace waits after it, for the next tick of the display link
({ref "arch-gui-loop"}[The Frame Loop] has the pace). The
layer has no color space, thus macOS shows the theme's values as they are, without a color match.
The golden images are the bytes of this backend, except the time that the check card of the status
bar shows (the comparison masks it). The design note {file}`docs/design/native-view.md` and the
records {file}`docs/measurements/metal-goldens.md` and {file}`docs/measurements/metal-colour.md`
have the details.

# The Frame as Primitives
%%%
tag := "arch-gui-render-lower"
%%%

The native backend keeps the stored layers of a frame in Lean ({name}`IdeilGui.Lower.withStore`):
the operations of the pixel chrome, the decorations, the tiles and the cursor. At the end of the
frame, {name}`IdeilGui.Lower.Store.frame` lowers them to primitives ({api}`IdeilGui.Prim`) and
gives their bytes. Each primitive is one call of the drawing interface: a rectangle, a texture
quad, a line, a rounded box, the end of a run of boxes, or a clip push or pop. A glyph, the glyphs
of UI text, a Codicon, a mask, a picture file and the pictures of the image tabs are quads of their
textures ({api}`IdeilGui.LowerText`). Lean reads the glyph table, the text metrics and the
textures of the masks and pictures from the view of the caches
({name}`IdeilGui.CacheState.View`). A texture is an opaque number from
{api}`IdeilGui.TexCmd`. The C side changes the number into its handle. The number 1 is the cell
canvas, and the caches never give it out.

The encoding is a list of 32-bit words, little-endian ({name}`IdeilGui.encode`). A primitive is
its code, then the words of its fields. A primitive with text, a path or a key then has the count
of its bytes and the bytes, with a zero at the end. A coordinate is the bits of a 32-bit float. The
C side ({file}`c/ideil_gui_pxplay.c`) reads the bytes and makes one call for each primitive. It
does no arithmetic other than the decoding. It stops at a primitive that is short or unknown.

Lean puts these coordinates on device pixels: the edges of a rule, the origin of a glyph and the
top-left of a block of the canvas. {name}`IdeilGui.Lower.snap` gives the nearest whole device
pixel with exact integer arithmetic, and a tie goes to the larger pixel at every position. Thus a
move by whole pixels moves each edge by the same number of pixels. The device pixels for each
point are the ratio of the canvas width to the window width. The start of the frame
({name}`IdeilGui.Native.rlBegin`) gives this geometry. The other coordinates are 32-bit floats,
calculated in the same order as the C side calculated them before. Thus the golden images are the
same to the pixel.

Each part of a frame pops each clip that it pushes. A pop without a clip of the part is dropped.
At the end of a part, a pop closes each clip that is open. Thus the clip stack of the C side is
empty after each part, and at each change of target.

The store lowers the chrome, the decorations, the tiles and the image tabs again only when they
change, when the geometry changes, or (for the chrome and the image tabs) when the generation of
the view of the caches changes ({name}`IdeilGui.Lower.Memo`). The plan of the renderer sends the
chrome only when it changes ({ref "arch-gui-render-plan"}[From a Screen to Backend Calls]). Thus
a frame with the same chrome uses the bytes of the last frame. Lean lowers only the cursor again.

These theorems are about the lowering ({ref "proved-properties"}[Proved Properties]):

* `IdeilProofs.Gui.Lower.snap_mono`: snapping is monotone. Thus an edge does not pass the
  edge after it.
* `IdeilProofs.Gui.Lower.parts_balanced`: the primitives of a lowered frame pop each clip
  that they push. At no point do they have more than eight clips pushed, which is the number of
  clips that the C side keeps ({name}`IdeilGui.clipKept`). A clip that the chrome nests deeper
  than eight replaces the top clip with its intersection with the top. Its unclip puts the top
  back.
* `IdeilProofs.Gui.Lower.frame_bytes`: the bytes that the store sends are the bytes of the parts
  of its layers and of the view of the caches, also when the store takes some parts from its
  cache. The theorem is true for each store that the backend can make
  (`IdeilProofs.Gui.Lower.Valid`). A new view keeps a store valid when the view has a larger
  generation (`IdeilProofs.Gui.Lower.valid_of_gen_lt`). These two theorems hold for each view
  that the store gets. They do not prove that the GUI gives the store the current view. They
  also do not prove that the view names only live textures. The GUI suites and the goldens test
  these properties. Each change of the caches is an operation, a value of
  {name}`IdeilGui.CacheState.Op` or {name}`IdeilGui.CacheState.OpGet`. The fields of an
  operation are plain data: an operation cannot hold a state or a function. The function
  {name}`IdeilGui.CacheState.run` or {name}`IdeilGui.CacheState.runGet` does the
  operation. One theorem for each of these functions says that each operation keeps the view or
  makes a larger generation (`IdeilProofs.Gui.Caches.run_view`,
  `IdeilProofs.Gui.Caches.runGet_view`). The reference that holds the caches starts as the empty
  state. The module {api}`IdeilGui.Caches` writes the reference only with `run op` or
  `runGet op`. A read gives the state only to the projections of its view, its atlas and its
  masks. In a frame, {name}`IdeilGui.Native.sendFrame` writes the caches one time between its read
  of the view and the hand-off of the bytes. That write is `run (.touchAll u)`, and
  `IdeilProofs.Gui.Caches.run_touchAll_view` proves that it keeps the view. The proofs check
  examines each declaration of the two builds of the GUI. It fails when a declaration breaks a
  rule. The rules are about the reference, its exact private name and its initializer. They are
  also about the three forms of use, with the standard instances of `IO`. Other rules control the
  names that other modules can use, the declarations that can keep a state and the casts of a
  state. Near the state, the check refuses compiled code of a declaration's own and `unsafe` code.
  The module of the state and the module of the reference must hold exactly the declarations of
  two lists in the check. Thus the C functions of the caches are in their own module,
  {api}`IdeilGui.CacheNative`. The last rules control the fields of the operations and the exact
  statements of the two theorems. Code with compiled code of its own cannot use a type of the
  content of the caches. Each `extern` binds a C function that a file under {file}`c/` defines.
  The process that gives the verdict runs no code of the modules that it examines. The check does
  not read C code, except for the name of the reference. The check also does not compare the
  compiled code with a new compilation.
* `IdeilProofs.Gui.Lower.frame_balanced`: thus the bytes that the GUI sends for a frame are the
  bytes of a list of primitives that pops each clip that it pushes, with at most eight clips
  pushed at a time.
* `IdeilProofs.Gui.Prim.decode_encode`: the decoder in Lean gives back the primitives that
  the encoder wrote.

# The Glyph Atlas and the Texture Stores
%%%
tag := "arch-gui-render-caches"
%%%

Lean decides which glyphs, masks and pictures the GUI keeps as textures, and where. The native side
does three things only: CoreText rasterizes a glyph ({file}`c/ideil_gui_raster.c`), the image
decoders decode a picture, and an executor ({file}`c/ideil_gui_imgmem.c`) does the texture
commands of Lean in their order.

* The glyph atlas ({api}`IdeilGui.Atlas`) has at most four pages of 1024 by 1024 texels. A shelf
  packer puts each glyph on the last page. A page fills shelf by shelf from its top, and a shelf
  fills from its left. One texel stays clear to the right of each glyph and below it. When a glyph
  does not fit on the fourth page, or the table holds 8192 glyphs, IDEiL drops all pages and
  glyphs and fills the atlas again.
* The glyph table keeps, for each code point, font, size and weight, the page, the rectangle, the
  offsets of the bitmap and the advance. It counts its hits and misses.
* The texture stores ({api}`IdeilGui.MaskStore`) keep the masks of the formulas and the pictures.
  Each store evicts the least recently used texture first. A put, a test and a draw are uses. The
  textures and their order of use are balanced trees. Thus a use changes one path of each tree,
  and the least recently used texture is the first key of the order.
* Lean names each texture with a number from 2 to 4095 ({api}`IdeilGui.TexCmd`). The number 1 is
  the cell canvas. Each decision is a command: make a texture, fill a rectangle of it, free it, set
  its sampling, flush the queued draws.

Before Lean lowers the chrome or a run of cells, it finds the glyphs, text metrics and picture
files that the view does not hold ({name}`IdeilGui.Lower.chromeNeeds`,
{name}`IdeilGui.LowerText.runNeeds`). It gets them in two calls of the main thread
({api}`IdeilGui.Caches`): CoreText rasterizes all the missing glyphs in one call, then Lean places
them and the main thread does the commands. Then Lean lowers from the view. The drawing on the main
thread never asks the Lean thread for a glyph or a picture. After each frame, Lean records the
masks and pictures that the frame draws as uses, in their order of draw.

The proofs show that the packer never puts two glyphs of a page on the same texel and that each
glyph is inside its page ({ref "proved-IdeilProofs.Gui.Atlas"}[the packer]). They also show that a
put keeps a store in its limits of bytes and of textures
({ref "proved-IdeilProofs.Gui.MaskStore"}[the stores]).

# The 2× Offscreen Frame
%%%
tag := "arch-gui-render-2x"
%%%

The golden images that the GUI tests compare against were recorded on a Retina display. Text
rasterized at one pixel for each point does not match text rendered at two. For scripted runs on a
1× display, `IDEIL_GUI_SCALE=2` makes the backend behave as on a Retina display:

* It makes the fonts, the glyph atlases and the cell size at two times the scale.
* It composes the frame into a target of the drawing interface at two times the points of the
  window.
* It reads a pending screenshot from that target.
* It draws the target onto the window at half size.

Formulas, whose masks are filled at the backing scale, follow it. The scripted launchers set it. A
real launch never does.

# Keys and Characters
%%%
tag := "arch-gui-render-keys"
%%%

An editor must get each character and each edge. A paste typed by a tool, or a fast typist during a
slow frame, sends many characters in one frame. A press and its release in one frame, a trackpad
tap, are two edges.

Thus the native view ({file}`c/ideil_native_queue.c`) keeps each key press and character in one ring
buffer, in the order in which they came, and each event of the pointer in a queue of its own
({file}`c/ideil_native_pointer.c`), in the order of the system and with its place and time. Thus
IDEiL never changes the order of a key and the characters around it. The Lean side reads the ring
one time each frame as words ({name}`IdeilGui.Keys.decodeEvents`). A character event holds its code
point. A key event holds the key number (the numbering of GLFW, {api}`IdeilGui.NativeKeys`), and
bits for Ctrl, Shift, Alt and Cmd.

Cmd also sets the Ctrl bit, so that the bindings written for Ctrl match Cmd. The Cmd bit lets the
key map tell them apart where the macOS app is different
({ref "arch-ui-keymap"}[The Key Map]).

```lean (name := guiKeysEx)
open Ideil.Term IdeilGui in
#eval do
  let words := #[Keys.charBit ||| 0x61,
    83 ||| Keys.ctrlBit ||| Keys.cmdBit,
    83 ||| Keys.ctrlBit]
  for (e : Event) in Keys.decodeEvents words do
    if let .key k m := e then
      IO.println s!"{reprStr k} ctrl={m.ctrl} cmd={m.cmd}"
```

```leanOutput guiKeysEx
Ideil.Term.Key.char 'a' ctrl=false cmd=false
Ideil.Term.Key.ctrl 's' ctrl=true cmd=true
Ideil.Term.Key.ctrl 's' ctrl=true cmd=false
```

macOS composes characters with Option, and a dead key leaves an accent pending. Option and the
grave-accent key (the toggle of the terminal panel) can thus change the next letter into `à`.
{name}`IdeilGui.Keys.undoDeadGrave` undoes what the dead key left.

The ring also holds the messages of an input method, each with bit 31, which no key word and no
character word has ({ref "arch-gui-marked-text"}[Marked Text]). {name}`IdeilGui.Compose.decode`
takes them out before {name}`IdeilGui.Keys.decodeEvents` reads the words. The text that an input
method composes is drawn with the cells: {name}`Ideil.UI.Composition.apply` writes it into the row
of the caret before {name Ideil.UI.PxFrame.screen}`PxFrame.screen` places the tiles. Its two
underlines are decorations ({name}`Ideil.Term.Deco.hline`, the thick one under the selected part),
which the frame draws as chrome.

# The Mouse and the Pointer
%%%
tag := "arch-gui-render-mouse"
%%%

The mouse hooks keep each edge and each scroll event in their own ring, with three words for each
event:

* a header: the kind (press, release, drag, motion, the four wheel directions), the button, the
  modifiers, and the size of a wheel step in hundredths
* the position in canvas pixels, in two words.

{name}`IdeilGui.Mouse.decode` changes pixels into cells. With pixel chrome, the shell keeps the
point, and the hit map of the frame tells which cell it stands for
({ref "arch-ui-chrome-hit"}[The Hit Map]). Motion arrives as a drag without a button, which is the
hover event of the reducer. It arrives only when the pointer moved to a different cell, except when
a real drag is in the same batch.

```lean (name := guiMouseEx)
open Ideil.Term IdeilGui in
#eval do
  -- a wheel step up, 1.5 steps, Shift held
  let wheel : UInt32 :=
    (3 : UInt32) ||| ((150 : UInt32) <<< 8) ||| 32
  let words := #[0, 105, 47, wheel, 0, 0]
  for (m : Mouse) in Mouse.decode 10 20 words do
    IO.println s!"{reprStr m.kind} at {m.col},{m.row} \
      shift={m.mods.shift} amount={m.amount}"
```

```leanOutput guiMouseEx
Ideil.Term.MouseKind.press at 10,2 shift=false amount=0
Ideil.Term.MouseKind.wheelUp at 0,0 shift=true amount=150
```

{name}`IdeilGui.shapeAt` calculates the shape of the pointer from the state and the cell under the
pointer. It is an arrow, a text beam over text, a hand over a button or a link, or a resize cursor
over a border. IDEiL sends it when it changes. The shared loop counts double clicks
({ref "arch-ui-shell-loop"}[The Loop]), so they behave as in the terminal.

# Testing
%%%
tag := "arch-gui-render-tests"
%%%

The plan, the lowering to primitives, the key and mouse decoders and the palette are pure, and the
stub suite fixes them. It fixes the decoders word for word. `FramePrimitives` draws frames as the
native backend draws them, on the stub backend with a store, and checks the snapping, the clips,
the bytes and the cache. It also draws glyphs, UI text, a Codicon, a mask and a run of cells from
a view with known glyphs, and checks where each quad goes. The log of the stub backend shows each
call that a frame makes.
The golden images and pixel probes of the GUI scripts check the drawing itself
({ref "arch-gui-testing"}[Testing the GUI]). The in-process input injection tests the native hooks
with real AppKit events. The stub suite runs the packer, the glyph table, the order of eviction
and the store of pictures on fixed runs, and reads their texture commands back. It also checks
that the texture numbers never give out the number of the cell canvas.

# Modules
%%%
tag := "arch-gui-render-modules"
%%%

: {api}`IdeilGui.Render`

  A screen, or its change from the last screen, as backend calls.

: {api}`IdeilGui.Prim`, {api}`IdeilGui.Lower`, {api}`IdeilGui.LowerText`

  The primitives of a frame and their bytes; the stored layers lowered to them; the glyphs of UI
  text, the Codicons and the cell runs as quads of the atlas.

: {api}`IdeilGui.Palette`

  The colors of the backend from the theme (exported again from {api}`Ideil.UI.ThemePalette`).

: {api}`IdeilGui.Keys`, {api}`IdeilGui.Mouse`

  The native key, character and mouse words, decoded into the events of the reducer.

: {api}`IdeilGui.Atlas`, {api}`IdeilGui.MaskStore`, {api}`IdeilGui.CacheState`

  The glyph atlas and the texture stores, and the state that holds them with the texture numbers.

: {api}`IdeilGui.TexCmd`, {api}`IdeilGui.Caches`

  The texture commands, and the caches of the window that give a lowering the glyphs, metrics
  and pictures that it needs.

: {api}`IdeilGui.Pass3D`, {api}`IdeilGui.Pass3DCamera`

  The 3D pass: its commands and their bytes, and the camera's matrices and the meshes recentered
  in 64-bit floats. A draw puts a mesh with a depth buffer into a 3D target, which a frame shows as
  a texture ({file}`docs/design/pass3d.md`, {file}`c/ideil_r_3d.h`).

: {api}`IdeilGui.Pass3DMeshes`, {api}`IdeilGui.Pass3DNative`

  The meshes that the GPU holds for the 3D pass (at most 8 and 256 MiB, the least recently used
  let go first, and a mesh that cannot be held not sent again), and the pass's native calls.

: {api}`IdeilGui.CadGpu`

  The CAD view uploads the mesh of a new scene once. A camera move sends only a draw with
  new matrices. The view shows the result as a picture. If the pass cannot draw the mesh,
  the view gives the reason and asks the CAD worker for a picture.
