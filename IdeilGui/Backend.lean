/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Ndof.Input
import Ideil.Term.Screen
import Ideil.Term.Input
import Ideil.UI.Event
import Ideil.UI.UiText

/-!
# The GUI backend interface

What a window must do for the GUI shell. It draws a grid of fixed-size character cells, and the
stored layers over it (decorations, images, pixel chrome, web views, rendered formulas). It reports
keys, mouse events, menu choices and documents. These modules use the interface:

* `IdeilGui.Render` changes a `Screen` (or the change from the last one) into calls on a
  `Backend`;
* `IdeilGui.Loop` drives one frame after another;
* `IdeilGui.Native` is the macOS window;
* `IdeilGui.Stub` records each call as a log line for the tests.

The default of a field is what a backend without that feature does. Examples are no clipboard, no
menu bar, no pixel chrome, no web views and no math.

## Implementation notes

The canvas is persistent. Cells that a frame does not draw again keep their content, so the
renderer sends only the cells that changed. When the backend loses the canvas (a resize, a zoom,
new fallback fonts), `beginFrame` returns `true` and the renderer paints everything again. The
layers are also stored. Each layer is replaced fully (`decoClear`, `imageClear`, `chromeClear`
followed by the items of the frame), and replayed over each frame.

Units: cells for the grid, the cursor and the decorations. Window points for the pixel chrome, the
web views and the title bar (the backend does the HiDPI scaling). Colors are `0xRRGGBBAA`, with
alpha blending.
-/

namespace IdeilGui

open Ideil.Term

/-- The shapes of the mouse pointer. The number (`code`) is that of the native side. -/
inductive CursorShape
  /-- The arrow. -/
  | default
  /-- The text I-beam. -/
  | ibeam
  /-- The horizontal resize arrows (pane borders). -/
  | resizeEW
  /-- The pointing hand (buttons, links, tabs). -/
  | pointingHand
  /-- The vertical resize arrows: over the panel header, whose drag resizes the panel. -/
  | resizeNS
deriving Repr, BEq, Inhabited

/-- The native side's number of a pointer shape. -/
def CursorShape.code : CursorShape → UInt32
  | .default => 0 | .ibeam => 1 | .resizeEW => 2 | .pointingHand => 3 | .resizeNS => 4

/-- The shape's name in the stub's log (`cursor-shape <name>`). -/
def CursorShape.name : CursorShape → String
  | .default => "default" | .ibeam => "ibeam" | .resizeEW => "resize-ew" | .pointingHand =>
      "pointing-hand"
  | .resizeNS => "resize-ns"

/-- A drawing backend: a window of character cells with stored layers, and its input. -/
structure Backend where
  /-- Open the window: `cols × rows` cells of about `cellW × cellH` points (the real cell size
  comes from the font metrics, `fontMetrics`). -/
  init : (cols rows cellW cellH : Nat) → (title : String) → IO Unit
  /-- Start a frame. `true`: the canvas was reset, repaint every cell. -/
  beginFrame : IO Bool
  /-- Draw `text` (one codepoint per cell) at (col, row), background included. -/
  drawRun : (col row : Nat) → (text : String) → (style : Style) → IO Unit
  /-- Shows the cursor at (col, row) in this frame. If the frame does not call it, the cursor is
  hidden. -/
  drawCursor : (col row : Nat) → IO Unit
  /-- Finishes the frame and presents it. The native backend then waits for the next refresh of the
  display (a tick of its display link), or without a link until one refresh interval passed after
  the previous frame. -/
  endFrame : IO Unit
  /-- Keys after the last call, in the `Key` vocabulary of the terminal UI. -/
  pollEvents : IO (Array Key)
  /-- True if the user clicked the close button of the window (edge-triggered: one time for each
  click). -/
  shouldClose : IO Bool
  /-- Current size in cells, `(cols, rows)`. -/
  size : IO (Nat × Nat)
  /-- Brings the app and its window to the front (a quit that must ask after a close request of the
  system). It does nothing in a background instance (`IDEIL_GUI_BACKGROUND=1`). -/
  bringForward : IO Unit := pure ()
  /-- Closes the window and frees what the backend holds. This is the last call. -/
  shutdown : IO Unit
  /-- Keys after the last call, with modifiers. This is what the loop reads. -/
  pollInput : IO (Array Event) := do return (← pollEvents).map (Event.key · {})
  /-- Mouse events after the last call, in cells (and, with pixel chrome, in window points). -/
  pollMouse : IO (Array Mouse) := pure #[]
  /-- The system clipboard. It is `none` when empty or not available. -/
  getClipboard : IO (Option String) := pure none
  /-- Put text on the system clipboard. -/
  setClipboard : String → IO Unit := fun _ => pure ()
  /-- Window title. -/
  setTitle : String → IO Unit := fun _ => pure ()
  /-- The pointer shape (the loop calls it only when the shape changes). -/
  setCursorShape : CursorShape → IO Unit := fun _ => pure ()
  /-- The cell under the mouse pointer, last known (`none`: never seen). -/
  pointer : IO (Option (Nat × Nat)) := pure none
  /-- The current cell size in canvas pixels × 100 (from the font's metrics). -/
  fontMetrics : IO (Nat × Nat) := pure (1000, 2000)
  /-- Loads the font again at `px` points (× the DPI scale). The result is the new cell size, as for
  `fontMetrics`. The canvas is reset, so the caller paints everything again. -/
  setFontSize : (px : Nat) → IO (Nat × Nat) := fun _ => pure (1000, 2000)
  /-- The window's DPI scale in percent (100 = 1x, 200 = Retina). -/
  dpiScale : IO Nat := pure 100
  /-- Forget the stored decorations. -/
  decoClear : IO Unit := pure ()
  /-- Stores one decoration. The backend draws all stored ones over each frame. -/
  drawDeco : Deco → IO Unit := fun _ => pure ()
  /-- Builds the macOS menu bar from `IdeilGui.Menu.encode` (one time, after `init`). -/
  buildMenu : Array String → IO Unit := fun _ => pure ()
  /-- The ids (`IdeilGui.Menu.flat` indices) of the menu items chosen after the last call. -/
  pollMenu : IO (Array Nat) := pure #[]
  /-- Start listening for multi-axis devices. Only the product can open devices. -/
  startNdof : IO Unit := pure ()
  /-- Stop listening and discard queued reports. -/
  stopNdof : IO Unit := pure ()
  /-- Read device changes and input since the last call. -/
  pollNdof : IO (Array Ndof.Input) := pure #[]
  /-- Runs the commands of the 3D pass `cmds` (`IdeilGui.Pass3D.encode`) on the main thread, in
  order, before the frame whose quad shows their target is composed. The result has one code for
  each command that the native side read (`IdeilGui.Pass3D.answers`: 0 done, 1 refused,
  2 unavailable); a command after one that it could not read has no code. The default has no 3D
  pass and gives no code, which `IdeilGui.Pass3D.answers` reads as refused. -/
  pass3d : (cmds : ByteArray) → IO (Array UInt32) := fun _ => pure #[]
  /-- True when the 3D pass can draw: a Metal device, and its shaders compiled (once, at the first
  call). When false, every upload and draw of `pass3d` is answered unavailable and every free
  done, and the CAD view shows its picture of the CPU instead. The default is false, beside the
  default `pass3d`, which answers nothing (every command read as refused). -/
  pass3dReady : IO Bool := pure false
  /-- The texture id of the 3D target `key` of `w × h` pixels, and whether this call made it (its
  pixels are then undefined until a draw of `pass3d` fills them): the target held under `key` at
  that size, else a new one in its place. A frame shows it as a picture of the key `key`
  (`drawImage`). `(0, false)` when none can be made; the default makes none. -/
  pass3dTarget : (key : String) → (w h : Nat) → IO (UInt32 × Bool) := fun _ _ _ => pure (0, false)
  /-- The 3D target `key` let go, with its texture (nothing when there is none). -/
  pass3dTargetFree : (key : String) → IO Unit := fun _ => pure ()
  /-- `false` lets the loop skip a frame in which nothing changed (the native backend). The stub
  and a running script say `true`, so each tick is a frame. -/
  frameWanted : IO Bool := pure true
  /-- Rasterizes the glyphs of the editor for these code points before their first draw (the
  native backend). The stub has no glyphs. -/
  warmGlyphs : String → IO Unit := fun _ => pure ()
  /-- Waits at most `ms` for input, and does not consume it. The result is `true` when some came
  (the `gatherInput` of the next step takes it). -/
  idle : (ms : Nat) → IO Bool := fun _ => pure false
  /-- The event poll of the window system, the first call of each loop step. These things occur in
  it:
  * the input after the last poll goes to the queues that `pollInput` and `pollMouse` drain;
  * events for native views (the scroll of a web page) are dispatched;
  * a window resize inside it draws live frames (`setLiveHook`). -/
  gatherInput : IO Unit := pure ()
  /-- The window's light / dark appearance (the macOS title bar follows the theme). -/
  setAppearance : (light : Bool) → IO Unit := fun _ => pure ()
  /-- The appearance of the system: `some true` when light (a theme can follow it). It is `none`
  where it cannot be read. -/
  systemLight : IO (Option Bool) := pure none
  /-- The native Open Folder (`folder`) or Open File panel, which starts in `startDir` (modal). The
  result is the chosen path, or `none` when canceled. -/
  pickPath : (folder : Bool) → (startDir : String) → IO (Option String) := fun _ _ => pure none
  /-- True if native dialogs exist. With `false`, IDEiL uses the path prompt of the reducer instead
  (the native backend with `IDEIL_GUI_NO_DIALOGS=1`, scripted runs). -/
  hasDialogs : IO Bool := pure false
  /-- The paths of the documents sent to the running app after the last call. They come from
  `open -a`, or a drop on the Dock or the Finder (the open-documents Apple Event). -/
  pollOpen : IO (Array String) := pure #[]
  /-- Forget the stored images. -/
  imageClear : IO Unit := pure ()
  /-- Stores the draw of one image file. The backend draws all stored ones over each frame. -/
  drawImage : ImageDraw → IO Unit := fun _ => pure ()
  /-- Shows the web view of tab `id` over the rect `x y w h` (window points, top-left origin). The
  first call creates it and loads `url`. Later calls only move it (navigation: `webViewLoad`). -/
  webViewShow : (id : Nat) → (url : String) → (x y w h : Nat) → IO Unit := fun _ _ _ _ _ _ =>
    pure ()
  /-- Hide tab `id`'s web view (its tab is not shown, or an overlay covers it). -/
  webViewHide : (id : Nat) → IO Unit := fun _ => pure ()
  /-- The holes in the web view of tab `id` (rects in window points, flattened). The pixel overlays
  there show through (`PxChrome.overlayRects`). With `modal` (a menu, the quick pick, a dialog),
  the page also releases the keyboard. -/
  webViewHoles : (id : Nat) → (rects : Array Nat) → (modal : Bool) → IO Unit := fun _ _ _ => pure ()
  /-- Destroy tab `id`'s web view (and its window when detached). -/
  webViewClose : (id : Nat) → IO Unit := fun _ => pure ()
  /-- Load `url` in tab `id`'s web view. -/
  webViewLoad : (id : Nat) → (url : String) → IO Unit := fun _ _ => pure ()
  /-- `back`, `forward`, `reload`, `focus` (the page takes the keys) and `blur`. Also `main` (the
  editor window takes the keys) and `refocus` (the page takes them back after an overlay). -/
  webViewGo : (id : Nat) → (verb : String) → IO Unit := fun _ _ => pure ()
  /-- Move tab `id`'s web view into its own window titled `title` (created with `url` if new). -/
  webViewDetach : (id : Nat) → (title url : String) → IO Unit := fun _ _ _ => pure ()
  /-- Take tab `id`'s web view out of its window (the next `webViewShow` puts it in the main
  one). -/
  webViewDock : (id : Nat) → IO Unit := fun _ => pure ()
  /-- Write the page of tab `id` as a PNG at `path` (`false`: none, hidden or failed). -/
  webViewSnapshot : (id : Nat) → (path : String) → IO Bool := fun _ _ => pure false
  /-- The events of the web tabs after the last call, as `kind\tid\targ` lines (`nav`, `done`,
  `title`, `fail`, `jump`, `dock`, `closed`). -/
  webViewPoll : IO (Array String) := pure #[]
  /-- Runs the script `js` in the page of tab `id`. `tag` names it in the stub log. The users are
  the blueprint freshness banner and the reload that keeps the scroll (`RunBlueprintFresh`). -/
  webViewEval : (id : Nat) → (tag js : String) → IO Unit := fun _ _ _ => pure ()
  -- Pixel chrome. Coordinates and sizes in window points (HiDPI scaling is the backend's),
  -- colours `0xRRGGBBAA` (alpha blends). The draw calls are stored like the decorations and
  -- replayed over every frame after the cells, decorations and images, until the next
  -- `chromeClear`.
  /-- This backend draws pixel chrome (the GUI shell then lays the status bar out in points). -/
  pixelChrome : Bool := false
  /-- Forget the stored chrome ops. -/
  chromeClear : IO Unit := pure ()
  /--  The op store as the chrome sent after the last `chromeClear` left it (the native backend's
  `IdeilGui.Lower.Store`). It has its entries, its pool bytes and the ops that it dropped because it
  had no room. The default is none. -/
  chromeStats : IO (Nat × Nat × Nat) := pure (0, 0, 0)
  /-- `text` in the UI font (SF Pro), em `size` points, with the line box top-left at (x, y). A
  `weight` ≥ 600 is bold. -/
  drawUiText :
    (x y : Nat) → (text : String) → (size : Nat) → (color : UInt32) → (weight : Nat) → IO Unit :=
    fun _ _ _ _ _ _ => pure ()
  /-- Width of `text` in the UI font, in hundredths of a point (what `drawUiText` advances). -/
  measureUiText : (text : String) → (size weight : Nat) → IO Nat :=
    fun t size _ => return t.foldl (fun a c => a + Ideil.UI.UiMetrics.defaultAdvance size c) 0
  /-- `Ideil.UI.UiMetrics` for one face: the line box height, then the advance of each character
  of `chars` (hundredths of a point). Default: the fixed rule of `UiMetrics.defaultAdvance`. -/
  uiAdvances : (chars : String) → (size weight : Nat) → IO (Array Nat) :=
    fun cs size _ =>
      return #[size * 120] ++ cs.toList.toArray.map (Ideil.UI.UiMetrics.defaultAdvance size)
  /-- A filled rectangle. -/
  drawRectPx : (x y w h : Nat) → (color : UInt32) → IO Unit := fun _ _ _ _ _ => pure ()
  /-- A filled rectangle with corners of `radius` points, anti-aliased. -/
  drawRoundRectPx : (x y w h radius : Nat) → (color : UInt32) → IO Unit := fun _ _ _ _ _ _ =>
    pure ()
  /-- A (rounded, `radius` 0: square) rectangle's outline, `thick` points inside the rect. -/
  strokeRectPx : (x y w h radius thick : Nat) → (color : UInt32) → IO Unit := fun _ _ _ _ _ _ _ =>
    pure ()
  /-- A line from (`x0`, `y0`) to (`x1`, `y1`), `thick` points wide. -/
  drawLinePx : (x0 y0 x1 y1 thick : Nat) → (color : UInt32) → IO Unit := fun _ _ _ _ _ _ => pure ()
  /-- Codicon `codepoint` (`Ideil.UI.Codicon`), `size` points square, top-left at (x, y). -/
  drawIcon : (codepoint x y size : Nat) → (color : UInt32) → IO Unit := fun _ _ _ _ _ => pure ()
  /-- Clip the following chrome ops to the rect (intersected with the clip in force) until
  `unclipPx`. -/
  clipPx : (x y w h : Nat) → IO Unit := fun _ _ _ _ => pure ()
  /-- End the innermost `clipPx`. -/
  unclipPx : IO Unit := pure ()
  /-- True if the Codicons font was found. -/
  iconsAvailable : IO Bool := pure false
  /-- The window size in points. -/
  windowPt : IO (Nat × Nat) := pure (0, 0)
  /-- The height in points of the status band under the cell grid (0: none, the status bar is the
  last cell row). `size` then counts the band as the last row. -/
  setStatusBand : (pt : Nat) → IO Unit := fun _ => pure ()
  /-- The pointer in window points, last known. -/
  pointerPt : IO (Option (Nat × Nat)) := pure none
  /-- A scripted move put the pointer at this point. `pointerPt` answers it until a real pointer
  event comes, so the hover stays where the script moved it. -/
  setPointerPt : Option (Nat × Nat) → IO Unit := fun _ => pure ()
  /-- True if the window moved or changed size under a still pointer that is now outside its content
  (no motion event comes then). A read clears it. The hover point is dropped. -/
  pointerLeft : IO Bool := pure false
  /-- A `Color` with `alpha` as `0xRRGGBBAA` (`fg`: a text color, else a fill, for `.default`). It
  is in `IO` because the native backend resolves `default` and the 16 colors through the palette
  of the theme.
  -/
  resolveColor : (c : Color) → (alpha : Nat) → (fg : Bool) → IO UInt32 := fun c a _ =>
    pure <| match c with
    | .rgb r g b =>
        (r.toUInt32 <<< 24) ||| (g.toUInt32 <<< 16) ||| (b.toUInt32 <<< 8) ||| (min a 255).toUInt32
    | _ => (min a 255).toUInt32
  -- The composed window.
  /-- Where the cell tiles go among the chrome ops (`ChromeOp.tiles`): the ops before it are drawn
  under the tiles. -/
  chromeTilesMark : IO Unit := pure ()
  /-- The canvas tile by tile (`Screen.tiles`: 6 numbers for each tile, or empty for the full canvas
  at the origin), kept until the next call. -/
  setTiles : Array Nat → IO Unit := fun _ => pure ()
  /-- The text cursor at a window point this frame (instead of `drawCursor`'s cell). -/
  drawCursorPt : (x y : Nat) → IO Unit := fun _ _ => pure ()
  /-- Where the candidate window of the input method goes: `x y w h` in window points
  (`Ideil.UI.Composition.rect?`), and the text before the editor's caret that the input method
  reads (`Ideil.UI.Composition.before`), with the number of the view's text messages whose text
  the editor took less the other moves of the caret (`Ideil.UI.Composition.count`). The loop calls
  it when the place or the text changes, and after a step with typed text, a replacement, a
  composition or a move of the caret (`Shell.imeDue`); in a frame without a place for the candidate
  window, with the last place and the empty text (`Ideil.UI.Composition.push?`). -/
  setImeRect : (x y w h : Nat) → (before : String) → (taken : Nat) → IO Unit :=
    fun _ _ _ _ _ _ => pure ()
  /-- The grid that the point layout derives for the window, and the points that the window has
  other than those `cols × rows` cells. A scripted `resize` in cells sizes the window from the
  extras. It sizes the window again when the layout derives a different grid (a pane opened), so
  the grid of the script stays. -/
  setGrid : (cols rows extraW extraH : Nat) → IO Unit := fun _ _ _ _ => pure ()
  /-- The lines of the named targets (`Ideil.UI.PxTargets.lines`), for `scripts/mac-drive.sh
  target`. The loop calls it only when `wantsTargets` says that a driver reads them. -/
  setTargets : Array String → IO Unit := fun _ => pure ()
  /-- True if a driver reads the named targets. This is a scripted run of the test build
  (`IdeilGui.Script.wrap` with steps). It is also an instance of the test build that takes
  in-process presses from outside (the `guiInject` hook, `scripts/mac-drive.sh`). When false, the
  loop does not force the lines of the hit map and does not call `setTargets`. Thus the product
  writes no targets file and uses no time on it. -/
  wantsTargets : IO Bool := pure false
  -- The title bar and the window.
  /-- The left inset of the unified title bar for the traffic lights (points, or 0 for the native
  title bar or full screen). -/
  titleInset : IO Nat := pure 0
  /-- The title row's controls (x y w h points each, flattened): presses there are IDEiL's,
  elsewhere on the row they drag the window. -/
  setTitleNoDrag : Array Nat → IO Unit := fun _ => pure ()
  /-- True if the window is the key window (VS Code's shell turns `titleBar.inactiveBackground` when
  not). -/
  windowFocused : IO Bool := pure true
  /-- Size the window to `w × h` points (a restored session's window). -/
  setWindowPt : Nat → Nat → IO Unit := fun _ _ => pure ()
  /-- A soft shadow (`ChromeOp.shadow`): rect, corner radius, blur (points), color `0xRRGGBBAA`. -/
  shadowPx : (x y w h radius blur : Nat) → (color : UInt32) → IO Unit := fun _ _ _ _ _ _ _ =>
    pure ()
  /-- The PNG `path` stretched into the rect (points), mipmapped (`ChromeOp.image`). -/
  drawImagePx : (path : String) → (x y w h : Nat) → IO Unit := fun _ _ _ _ _ => pure ()
  /-- The PNG of the logo mark for the Welcome page (`UiMetrics.logo`). Empty means none. -/
  logoPath : IO String := pure ""
  /-- The store file of the drawn file icons (`IdeilGui.FileIconStore`). Empty means none, and the
  glyphs stay. -/
  fileIconsPath : IO String := pure ""
  -- Sub-point ops (`ChromeOp.rule`, `glyph`, `tile`, `shift`): coordinates in hundredths of a
  -- point, signed. Stored and replayed like the other chrome ops.
  /-- A filled rectangle `w × h` at (x, y), each edge on the nearest device pixel and at least one
  device pixel thick when not empty (`ChromeOp.rule`). -/
  drawRuleSub : (x y : Int) → (w h : Nat) → (color : UInt32) → IO Unit := fun _ _ _ _ _ => pure ()
  /-- A line from (x0, y0) to (x1, y1), `thick` wide (`ChromeOp.seg`). -/
  drawSegSub : (x0 y0 x1 y1 : Int) → (thick : Nat) → (color : UInt32) → IO Unit :=
    fun _ _ _ _ _ _ => pure ()
  /-- Character `ch` of glyph face `face` at an em of `size`, with its baseline origin at (x, y) on
  the nearest device pixel. It is `mirror`ed in the vertical through the origin (`ChromeOp.glyph`).
  -/
  drawGlyphSub : (x y : Int) → (ch : Char) → (face size : Nat) → (mirror : Bool) →
      (color : UInt32) → IO Unit := fun _ _ _ _ _ _ _ => pure ()
  /-- The canvas cells `cols × rows` from (`col`, `row`), with their top-left at (x, y) on the
  nearest device pixel. They are drawn in op order under the clip in force (`ChromeOp.tile`). -/
  drawTileSub : (col row cols rows : Nat) → (x y : Int) → IO Unit := fun _ _ _ _ _ _ => pure ()
  /-- The next chrome op, a whole-point drawing op (`ChromeOp.wholePt`), is drawn moved by
  (`dx`, `dy`) (`ChromeOp.shift`). -/
  shiftPx : (dx dy : Int) → IO Unit := fun _ _ => pure ()
  /-- Glyph face `face` (`ChromeOp.faceFile` up to `faceLimit - 1`) is the font file at `path` (its
  first face for a collection). An empty path takes it back, and a face without a file draws in
  the UI font. -/
  glyphFace : (face : Nat) → (path : String) → IO Unit := fun _ _ => pure ()
  /-- The advance of `ch` as `drawGlyphSub` draws it in glyph face `face`, in hundred-thousandths of
  an em. The font is that of the face. For a character that the font does not have, it is the font
  that the cascade of the system picks. The result is `none` when no font has it. The default
  is none (formulas keep the stand-in of KaTeX). -/
  glyphAdvance : (face : Nat) → (ch : Char) → IO (Option Nat) := fun _ _ => pure none
  /--  The mask stored under `key`, tinted `color` and drawn at its own pixel size, in op order
  (`ChromeOp.bitmap`). Its top-left is at (x, y) on the nearest device pixel. -/
  drawBitmapSub : (key : String) → (x y : Int) → (color : UInt32) → IO Unit := fun _ _ _ _ =>
    pure ()
  /-- Store the RGBA pixels `px` (`w × h`, row by row) under `key`, drawn at `dpi` percent device
  pixels a point (a rendered formula's path mask, `Screen.formulas`). -/
  memPut : (key : String) → (px : ByteArray) → (w h dpi : Nat) → IO Unit := fun _ _ _ _ _ =>
    pure ()
  /-- True if the backend holds the image `key`. It evicts the least recently used images when it
  goes past its budget. -/
  memHas : (key : String) → IO Bool := fun _ => pure false
  /-- The masks that the mask store holds, their bytes, and the masks evicted and refused after the
  start (`IdeilGui.MaskStore.Store.stats`). These are the `masks` of the probe. -/
  memStats : IO (Nat × Nat × Nat × Nat) := pure (0, 0, 0, 0)
  /-- The text baseline of the editor row below the top of the cell, in hundredths of a device
  pixel. The baseline of an inline formula goes there. It is 0 when unknown. -/
  monoBase : IO Nat := pure 0
  -- Rendered math and the palette.
  /-- The directory of the KaTeX fonts (`KaTeX_Main-Regular.woff2`, …). IDEiL draws the formulas
  that LeAnTeX lays out in these fonts (`""`: none, and the glyphs use the UI font instead). -/
  mathFonts : IO String := pure ""
  /-- The palette of the theme (`IdeilGui.Palette`, `0xRRGGBBAA` words), set before a frame when it
  changed. The words are default text, default background (the clear color), cursor and
  decoration line, then the 16 ANSI colors. -/
  setPalette : Array UInt32 → IO Unit := fun _ => pure ()
  -- Live resize.
  /-- Ends a live frame (`Loop.liveResize`, drawn from inside a window resize). It presents what was
  drawn at the current size of the window. It does not gather input (no event poll), and does not
  do the frame wait. -/
  drawOnly : IO Unit := pure ()
  /-- Installs the live frame. The backend runs it from inside a window resize, when the frame of
  the loop waits in `gatherInput`. Examples are the live-resize loop of AppKit, the zoom animation,
  full screen, and a display with a different scale. -/
  setLiveHook : IO Unit → IO Unit := fun _ => pure ()

/-- The editor font's default em size in points (VS Code on macOS: Menlo 12). -/
def editorFontPt : Nat := 12
/-- The editor's line height in points for an em of `pt` points: `round(pt × 1.5)` (VS Code's 18
for 12). -/
def lineHeightPt (pt : Nat) : Nat := (pt * 3 + 1) / 2
/-- VS Code's status bar height in points (`StatusbarPart.HEIGHT`). -/
def statusBarPt : Nat := 22

/-- A signed number as a 32-bit word in two's complement. This is how the native backend gives the
coordinates of the sub-point ops to C, which reads them back as `int32_t`. A number outside the
range of the word is held at its nearest end. It is never wrapped back into the window.
`ChromeOp.fitSub` keeps the coordinates well inside the range before they get here. -/
def subWord (v : Int) : UInt32 :=
  let v := max (-2147483648) (min 2147483647 v)
  UInt32.ofNat (v % 4294967296).toNat

/-- The editor cell's width × 100 in device pixels for an em of `em` device pixels. The font's
numbers are `upm` (units per em), `height` (the `hhea` ascent minus descent) and `adv` (the advance
of `M`), in font units. The em becomes a pixel height `h = round(em × height / upm)`. The advance
is taken in whole pixels (truncated) at a raster height of `h` (`2h` when `h < 24`) and then scaled
back to `h`. Every step is in 32-bit floats, with C's conversions. For Menlo (2048, 2384, 1233)
this gives 7 pixels at an em of 12 and 14 pixels at 24. When a number is 0, the width is 0.6 em. -/
def cellAdvance (em upm height adv : Nat) : Nat :=
  if em == 0 || upm == 0 || height == 0 || adv == 0 then em * 60 else
  let fs := (em.toFloat32 * (height.toFloat32 / upm.toFloat32) + 0.5).toUInt32.toNat
  let raster := if fs < 24 then 2 * fs else fs
  let px := (adv.toFloat32 * (raster.toFloat32 / height.toFloat32)).toUInt32.toNat
  (px.toFloat32 * (fs.toFloat32 / raster.toFloat32) * 100 + 0.5).toUInt32.toNat

/-- Whole pixels from metrics × 100 (`fontMetrics`), rounded up so glyphs never overlap. -/
def cellOf (m : Nat × Nat) : Nat × Nat := (max 1 ((m.1 + 99) / 100), max 1 ((m.2 + 99) / 100))

end IdeilGui
