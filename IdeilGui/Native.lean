/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import IdeilGui.Backend
import IdeilGui.Keys
import IdeilGui.Compose
import IdeilGui.Mouse
import IdeilGui.Script
import Ideil.Term.Ansi
import IdeilGui.Palette
import IdeilGui.Probe
import Ideil.Core.Path
import Ideil.Rt.TestHooks
import Ideil.UI.App.ImageStore
import IdeilGui.Lower
import IdeilGui.Caches
import IdeilGui.Shot
import IdeilGui.NativeKeys
import IdeilGui.FrameTrace
import IdeilGui.Pace
import IdeilGui.Pass3DNative
import IdeilGui.Ndof.Native

/-!
# The native backend

The macOS window behind `ideil-gui`: AppKit's window and view (`c/ideil_native_*`,
`c/ideil_gui_nwin.m`, `c/ideil_gui_ninput.m`) and the Metal backend of the drawing interface
`c/ideil_r.h` (`c/ideil_r_metal*`). The module has these parts:

* the `@[extern]` bindings to the C and Objective-C files under `c/` (each listed with its exports
  in `docs/PURITY.md`);
* the state that the backend keeps between calls;
* `backend`, the `IdeilGui.Backend` that the frame loop draws on.

Only `ideil-gui` links the native objects. The tests run the same loop on `IdeilGui.Stub`, which
makes each `Backend` field record a log line. Thus nothing here runs under test.

## Main definitions

* `rlInit` … `rlWindowFocused`: the native calls, one for each C export.
* `backend`: the native `Backend` (cells, decorations, images, pixel chrome, web views, the fonts
  of the formulas).
* `driver`: the `IdeilGui.Script.Driver` of a scripted run in the real window (shots, resizes, the
  geometry file, page queries).

## Implementation notes

**Threads.** AppKit and the window must have the main thread of the process. But the runtime of
Lean runs the Lean `main` on a second thread (`c/ideil_gui_main.c`). Each binding is called from
that Lean thread. A C function that touches AppKit or Metal runs that part as a job on the main
thread, and waits for it. Thus the calls stay in program order.

A few calls touch only C state, and run on the calling thread. These are `rlFrameSet`,
`rlMenuPoll`, `rlWvPoll` and `rlOpenPoll` after its first call. The first call
installs the open-documents handler on the main thread. During a live window resize, the main
thread asks the waiting Lean thread for a frame (`rlLiveSet`). The main thread reads the bytes of
the frame (`rlFrameSet`) only inside the jobs of `rlEnd` and `rlPresentOnly`, while the Lean thread
waits, and changes no reference count. No other Lean object leaves the Lean thread.

**Units.** The canvas, the cells and the raw positions of the mouse are in device pixels (render
pixels: points × the DPI scale, `rlDpiScale`). The window, the pixel chrome, the web views and the
title bar are in points. The editor font's em is points × the scale, and the cell width comes from
the font's design numbers (`cellFor`).

**Drawing.** The C side draws the cells into a persistent offscreen canvas (the texture that the
diff of the renderer assumes). The other layers are stored here (`lowerStore`): the pixel chrome,
the decorations, the tiles and the cursor. At the end of the frame, `IdeilGui.Lower` lowers them to
primitives with their device pixels (`sendFrame`), and in `rlEnd` the C side draws the canvas and
the primitives onto the window, with the image tabs among them. Colors are resolved here, in
Lean, as `0xRRGGBBAA`. The palette of the theme (`IdeilGui.Palette`, `Backend.setPalette`) gives the
default text and background and the clear color. It also gives the cursor, the decoration line and
the 16 ANSI colors.

## References

* `docs/PURITY.md`: each C and Objective-C file and its exports.
* `docs/design/live-resize.md`: the live resize and its threads.
* `docs/design/math-renderer.md`: the formulas that LeAnTeX lays out, in the fonts of KaTeX.
* `docs/design/pixel-chrome.md`: the 2x offscreen frame (`IDEIL_GUI_SCALE=2`).
-/

namespace IdeilGui.Native

open Ideil.Term

/-! ### The frame (`c/ideil_gui_nwin.m`, `c/ideil_gui_frame.c`, `c/ideil_gui_live.m`,
`c/ideil_gui_idle.m`) -/

/-- Opens the window: `cols × rows` cells of `cellW × cellH` points, the editor font `font` (a
`.ttf` / `.ttc` path) at `fs` points × the DPI scale, titled `title`. Main thread. The caller then
reads the font's metrics and sets the real cell size (`rlSetCell`). -/
@[extern "ideil_gui_init"]
opaque rlInit (cols rows cellW cellH fs : UInt32) (title : @& String) (font : @& String) : IO Unit
/-- Gives the native view its key map (`NativeKeys.encode`): a key press becomes the key word of its
key number through it, and a key that the map does not hold gives no key word. Called once, after
`rlInit`. Main thread. -/
@[extern "ideil_gui_set_keys"] opaque rlSetKeys (map : @& ByteArray) : IO Unit
/-- Starts a frame on the canvas. The result is six words. The first is 1 when the canvas was made
again. This occurs when the render size changed, when fallback glyph fonts were loaded, or when a
live frame drew in between. The caller then paints each cell again. The others are the geometry
that the frame is lowered for (`Lower.Geom`): the window's width in points, the canvas's width and
height and the cell's width and height in canvas pixels. Main thread. -/
@[extern "ideil_gui_begin"] opaque rlBegin : IO (Array UInt32)
/-- The primitives of a run of cells (`Caches.runBytes`), drawn into the canvas on the main thread
before its next job, in the order sent (`c/ideil_gui_runq.c`). -/
@[extern "ideil_gui_run_prims"] opaque rlRunPrims (b : @& ByteArray) : IO Unit
/-- The frame's primitives (`IdeilGui.encode` of `Lower.Store.frame`), drawn by the next `rlEnd` or
`rlPresentOnly` (`c/ideil_gui_pxplay.c`). The C side holds the bytes until the next call. It is
called from the Lean thread only, and the bytes are read inside the main-thread jobs for which that
thread waits. -/
@[extern "ideil_gui_frame_set"] opaque rlFrameSet (b : ByteArray) : IO Unit
/-- Ends the frame. It composes the canvas and the frame's primitives (`rlFrameSet`) onto the
window, and presents it. Then it waits for the pace (`c/ideil_gui_pace.c`): with the display link
(`rlPaceLink`), until the next refresh of the display; else until one refresh interval of the
display of the window passed after the previous frame. It does not poll the events. Main
thread. -/
@[extern "ideil_gui_end"] opaque rlEnd : IO Unit
/-- The event poll of the window (`c/ideil_gui_nwin.m`). AppKit dispatches the queued events to
the native view, which fills the key, button and scroll queues (`c/ideil_native_queue.c`), and to
the web views. A live resize runs inside it. Main thread. -/
@[extern "ideil_gui_poll_events"] opaque rlPollEvents : IO Unit
/-- Ends a live frame. It composes and presents like `rlEnd`, but does not wait for the pace
(`c/ideil_gui_live.m`). The next frame paints the full canvas again. Main thread. -/
@[extern "ideil_gui_present_only"] opaque rlPresentOnly : IO Unit
/-- Installs `f` as the live frame (`c/ideil_gui_live.m`). A window resize can run inside the event
poll of `rlPollEvents`. Then the main thread asks the Lean thread, which waits for that poll, to
run `f`. The drawing calls of `f` then run on the main thread as usual. It is called from the Lean
thread that runs the loop, and the closure is kept. -/
@[extern "ideil_gui_live_set"] opaque rlLiveSet (f : IO Unit) : IO Unit
/-- Waits up to `ms` milliseconds for a Cocoa event, and does not take it from the queue
(`c/ideil_gui_idle.m`). Thus the poll of the next step (`rlPollEvents`) still sees it. The result
is `true` when an event waits. The wait runs on the main thread (`ideil_gui_on_main`). These end it
early: a main-thread call of a different thread, an event of a web view, and a live-resize request
(`ideil_gui_wake`). -/
@[extern "ideil_gui_idle"] opaque rlIdle (ms : UInt32) : IO Bool
/-- Ends a running `rlIdle` immediately (`c/ideil_gui_pace.c`, `ideil_gui_wake`). Thus the next step
of the loop polls and draws what changed: an engine answer that came when the loop was idle. Any
thread. -/
@[extern "ideil_gui_wake_loop"] opaque rlWake : IO Unit
/-- The switch of the pace (`c/ideil_gui_link.m`). It gives the rules of the link's pace
(`Pace.Rules.words`: the pause count, the window of the phase, the cap of the wait) to
`c/ideil_gui_refresh.c`. With `want`, it starts the display link of the window's view (of the main
display when the window is on no screen), and `rlEnd` then waits for its ticks. The result is
`true` when the link runs. Else (`want` is false, or there is no display) the pace is the timer of
`c/ideil_gui_pace.c`. It is called one time, after `rlInit`. Main thread. -/
@[extern "ideil_gui_pace_link"] opaque rlPaceLink (want : Bool) (pause window cap : UInt32) :
    IO Bool
/-- The application's appearance, light (Aqua) or dark (Dark Aqua), so the title bar follows the
theme (`c/ideil_gui_idle.m`). Main thread. -/
@[extern "ideil_gui_set_appearance"] opaque rlSetAppearance (light : Bool) : IO Unit
/-- True if the appearance of the system is light (`c/ideil_gui_appear.c`: the `AppleInterfaceStyle`
of the global preferences, read only). Any thread. -/
@[extern "ideil_gui_system_light"] opaque rlSystemLight : IO Bool
/-- The key and character events after the last call, in arrival order, packed as `IdeilGui.Keys`
decodes them, each with the modifiers of its event, and the input method's messages among them
(`IdeilGui.Compose`). Main thread. -/
@[extern "ideil_gui_poll"] opaque rlPoll : IO (Array UInt32)
/-- Where the input method's candidate window goes: `x y w h` in window points from the top-left
(`c/ideil_gui_ninput.m`, `Ideil.UI.Composition.rect?`), and the text before the editor's caret that
the input method reads (`Ideil.UI.Composition.before`), and the number of the view's text messages
whose text the editor took less the other moves of the caret (`Ideil.UI.Composition.count`, modulo
2³²). Main thread. -/
@[extern "ideil_gui_set_ime_rect"]
opaque rlSetImeRect (x y w h : UInt32) (before : @& String) (taken : UInt32) : IO Unit
/-- True if the close button of the window was pressed after the last call (the window does not
close by itself). Main thread. -/
@[extern "ideil_gui_should_close"] opaque rlShouldClose : IO Bool
/-- Makes the app a regular app in front, its window key (`c/ideil_gui_nwin.m`); nothing in a
background instance. Main thread. -/
@[extern "ideil_gui_activate"] opaque rlActivate : IO Unit
/-- The render size in device pixels (`c/ideil_gui_win.c`). The caller divides it by the cell size
to get the grid. Main thread. -/
@[extern "ideil_gui_size"] opaque rlRenderSize : IO (UInt32 × UInt32)
/-- Unloads every texture and font and closes the window. Main thread. -/
@[extern "ideil_gui_close"] opaque rlClose : IO Unit
/-- Asks for a shot's pixels (`c/ideil_gui_win.c`). With `canvas = false`, they are the window
framebuffer of this frame (cells, decorations, cursor, at render resolution), read back when `rlEnd`
composes it. With `true`, they are the canvas texture now (the cells only,
`IDEIL_GUI_SHOT_CANVAS=1`). `rlShotTake` then gives them. Main thread. -/
@[extern "ideil_gui_shot"] opaque rlShot (canvas : Bool) : IO Unit
/-- The pixels of the last shot (`IdeilGui.Shot.ofKept` reads them), or an empty array when there
are none; they are given once. Main thread. -/
@[extern "ideil_gui_shot_take"] opaque rlShotTake : IO ByteArray

/-! ### Input, clipboard, title (`c/ideil_gui_ninput.m`, `c/ideil_gui_nwin.m`) -/

/-- The mouse events after the last call, three words each, as `IdeilGui.Mouse` decodes them, with
the position in device pixels. Main thread. -/
@[extern "ideil_gui_mouse"] opaque rlMouse : IO (Array UInt32)
/-- The clipboard as UTF-8 text. The result is `""` when it is empty or holds no text. Main thread.
-/
@[extern "ideil_gui_clipboard_get"] opaque rlClipboardGet : IO String
/-- Puts `text` on the clipboard. Main thread. -/
@[extern "ideil_gui_clipboard_set"] opaque rlClipboardSet (text : @& String) : IO Unit
/-- The window's title. Main thread. -/
@[extern "ideil_gui_set_title"] opaque rlSetTitle (title : @& String) : IO Unit
/-- The window's DPI scale in percent (100 = 1x, 200 = Retina or `IDEIL_GUI_SCALE=2`). Main
thread. -/
@[extern "ideil_gui_dpi_scale"] opaque rlDpiScale : IO UInt32
/-- The pointer shape, `CursorShape.code` (an unknown code is the default arrow). Main thread. -/
@[extern "ideil_gui_set_cursor"] opaque rlSetCursor (kind : UInt32) : IO Unit

/-! ### Fonts and cells (`c/ideil_gui_monotext.c`, `c/ideil_gui_win.c`) -/

/-- The editor font's numbers for the cell: four words, the em in device pixels, then the font's
units per em, its `hhea` ascent minus descent and the advance of `M`, in font units (from CoreText,
`c/ideil_gui_ct.m`). The last three are 0 when CoreText has no such numbers. `cellAdvance` makes the
cell width from them. Main thread. -/
@[extern "ideil_gui_font_units"] opaque rlFontUnits : IO (Array UInt32)
/-- Sets the editor font's em to `px` device pixels (zoom). Then `rlFontUnits` gives the numbers at
that em. Main thread. -/
@[extern "ideil_gui_set_font_size"] opaque rlSetFontSize (px : UInt32) : IO Unit
/-- Sets the cell size (`cw × ch` device pixels). With `cols > 0`, it also resizes the window to
`cols × rows` cells plus `band` points under them (the pixel status bar). The canvas is cleared,
and the caller paints everything again. Main thread. -/
@[extern "ideil_gui_set_cell"] opaque rlSetCell (cw ch cols rows band : UInt32) : IO Unit

/-! ### Pixel chrome (`c/ideil_gui_pxplay.c`, `c/ideil_gui_icons.c`)

The chrome is stored in Lean (`Lower.Store`) and drawn as the frame's primitives (`rlFrameSet`).
Colors are `0xRRGGBBAA`. -/

/-- Makes glyph face `face` (3 to 31) the font file at `path`, `""`: none
(`c/ideil_gui_pxplay.c`). Main thread. -/
@[extern "ideil_gui_glyph_face"] opaque rlGlyphFace (face : UInt32) (path : @& String) : IO Unit
/-- The editor row's text baseline below the cell's top, in hundredths of a device pixel
(`c/ideil_gui_monotext.c`). Main thread. -/
@[extern "ideil_gui_mono_base_x100"] opaque rlMonoBase : IO UInt32
/-- Loads the Codicons font from `path`. The result is `false` for an empty path or a missing file.
Then the shell draws text instead of icons. Main thread. -/
@[extern "ideil_gui_icons_load"] opaque rlIconsLoad (path : @& String) : IO Bool

/-! ### The composed window (`c/ideil_gui_win.c`, `c/ideil_gui_image.c`) -/

/-- Resizes the window to `w × h` points. The canvas is cleared, and the caller paints everything
again. Main thread. -/
@[extern "ideil_gui_set_window"] opaque rlSetWindow (w h : UInt32) : IO Unit

/-! ### Menus and panels (`c/ideil_gui_menu.m`, `c/ideil_gui_open.m`) -/

/-- Builds the full macOS menu bar from the lines of `IdeilGui.Menu.encode`, and replaces the
previous one. Main thread. -/
@[extern "ideil_gui_menu_build"] opaque rlMenuBuild (items : @& Array String) : IO Unit
/-- The ids of the menu items fired after the last call, in order (bit 16: fired from its key
equivalent, `IdeilGui.Menu.keyFlag`). Reads a locked queue. Any thread. -/
@[extern "ideil_gui_menu_poll"] opaque rlMenuPoll : IO (Array Nat)
/-- The native Open Folder (`folder`) or Open File panel, which starts in `startDir`. It runs as a
modal panel on the main thread, and the Lean thread waits. The result is the chosen path, or `""`
when canceled. -/
@[extern "ideil_gui_pick_path"] opaque rlPickPath (folder : Bool) (startDir : @& String) : IO String
/-- The paths of the documents sent to the running app after the last call. They come from
`open -a IDEiL x`, or a drop on the Dock or the Finder (the open-documents Apple Event). The first
call installs the event handler. Any thread. -/
@[extern "ideil_gui_open_poll"] opaque rlOpenPoll : IO (Array String)

/-! ### Web tabs (`c/ideil_gui_webview*.m`, `c/ideil_gui_webeval.m`, `c/ideil_gui_webtest.m`)

One `WKWebView` for each tab id. Rectangles are in window points from the top-left. -/

/-- Shows tab `id` docked in the main window at `x y w h` points. The first call makes the view and
loads `url`. Main thread. -/
@[extern "ideil_gui_webview_show"]
opaque rlWvShow (id : UInt32) (url : @& String) (x y w h : UInt32) : IO Unit
/-- Hides docked tab `id`. The editor gets the keys back. Main thread. -/
@[extern "ideil_gui_webview_hide"] opaque rlWvHide (id : UInt32) : IO Unit
/-- Holes in the view of tab `id` where the pixel overlays of IDEiL are (`rects`: x y w h for each
hole, points). With `modal` 1, the editor also takes the keys back. Empty means no holes. Main
thread. -/
@[extern "ideil_gui_webview_holes"]
opaque rlWvHoles (id : UInt32) (rects : @& Array Nat) (modal : UInt32) : IO Unit
/-- Destroys tab `id`'s view and, when detached, its window. Main thread. -/
@[extern "ideil_gui_webview_close"] opaque rlWvClose (id : UInt32) : IO Unit
/-- Loads `url` in tab `id`. Main thread. -/
@[extern "ideil_gui_webview_load"] opaque rlWvLoad (id : UInt32) (url : @& String) : IO Unit
/-- The navigation and focus of tab `id`:

* `back`, `forward`, `reload`, `focus`, `blur`;
* `main`: raise the editor window and give it the keys;
* `refocus`: the page takes the keys back after an overlay.

Main thread. -/
@[extern "ideil_gui_webview_go"] opaque rlWvGo (id : UInt32) (verb : @& String) : IO Unit
/-- Runs the script `js` in tab `id`'s page (a tab without a view: nothing). Main thread. -/
@[extern "ideil_gui_webview_eval"] opaque rlWvEval (id : UInt32) (js : @& String) : IO Unit
/-- A test hook. It runs the page query `js` (a JavaScript expression or a native `@verb`,
`IdeilGui.WebTest`) in tab `id`. The answer comes later as the event
`evalr\t<id>\t<tag>\t<answer>`. Main thread. -/
@[extern "ideil_gui_webview_query"] opaque rlWvQuery (id : UInt32) (tag js : @& String) : IO Unit
/-- A test hook (the `c/ideil_gui_testhooks.c` of the test build). The stand-in of the product does
nothing. In one call, it queues these items for tab `id`:

* `n` lines that the script of a page can cause in bulk;
* then a press in its page and a jump to `link`.

Thus no frame drains the web queue between them. -/
@[extern "ideil_gui_webview_flood"] opaque rlWvFlood (id n : UInt32) (link : @& String) : IO Unit
/-- Moves tab `id` into its own window titled `title`. When the window is new, it is made and loads
`url`. When the tab is already detached, the window is raised. Main thread. -/
@[extern "ideil_gui_webview_detach"] opaque rlWvDetach (id : UInt32) (title url : @& String) :
    IO Unit
/-- Takes tab `id` out of its window. The next `rlWvShow` docks it in the main window. Main thread.
-/
@[extern "ideil_gui_webview_dock"] opaque rlWvDock (id : UInt32) : IO Unit
/-- Writes the page of tab `id` as a PNG at `path` (point size). The result is `false` when the tab
has no visible view or the snapshot failed. Waits at most 3 s. Main thread. -/
@[extern "ideil_gui_webview_snapshot"] opaque rlWvSnapshot (id : UInt32) (path : @& String) :
    IO Bool
/-- The queued events of the web views after the last call, as `kind\tid\targ` lines in order. Reads
a synchronized queue. Any thread. -/
@[extern "ideil_gui_webview_poll"] opaque rlWvPoll : IO (Array String)
/-- The event loop of the viewer mode (`ideil-gui --viewer`, no editor window). It runs the Cocoa
event loop for `ms` milliseconds, and starts the application on the first call. Main thread. -/
@[extern "ideil_gui_webview_pump"] opaque rlWvPump (ms : UInt32) : IO Unit

/-! ### The backend's state -/

/-- The stored layers of the frame (chrome, decorations, tiles, cursor) and their lowered parts
(`Lower.Store`). Only the Lean thread uses it. -/
initialize lowerStore : IO.Ref Lower.Store ← IO.mkRef {}

/-- The geometry of the frame, from its `rlBegin`. -/
initialize frameGeom : IO.Ref Lower.Geom ← IO.mkRef {}

/-- Changes the store of the frame (`lowerStore`) in place. -/
def store (f : Lower.Store → Lower.Store) : IO Unit := lowerStore.modify f

/-- The frame's primitives handed to the C side (`rlFrameSet`), lowered from the store for the
geometry of the frame and the caches' view, after the caches got what the chrome needs; the masks
and pictures that the frame draws are noted as uses. -/
def sendFrame : IO Unit := do
  let g ← frameGeom.get
  Caches.ensure ((← lowerStore.get).needs g (← Caches.view))
  let v ← Caches.view
  let (b, u) ← lowerStore.modifyGet fun s =>
    let (b, s) := s.frame g v
    let (u, s) := s.drawn
    ((b, u), s)
  Caches.touchDrawn u
  rlFrameSet b

/-- A full-window shot requested in this frame, by path. The shown web pages are drawn into it after
`endFrame`. -/
initialize shotPending : IO.Ref (Option String) ← IO.mkRef none

/-- The cell size in device pixels (from the font metrics), to change mouse pixels into cells. -/
initialize cellSize : IO.Ref (Nat × Nat) ← IO.mkRef (10, 20)
/-- The cell under the pointer, from the last mouse batch. -/
initialize pointerCell : IO.Ref (Option (Nat × Nat)) ← IO.mkRef none
/-- The pointer in window points, from the last mouse batch. -/
initialize pointerPoint : IO.Ref (Option (Nat × Nat)) ← IO.mkRef none
/-- Set when the window moved or changed size under a still pointer that is now outside it.
`Backend.pointerLeft` reads and clears it. -/
initialize pointerLeftRef : IO.Ref Bool ← IO.mkRef false
/-- The status band's height in points (0: the status bar is the last cell row). -/
initialize bandPt : IO.Ref Nat ← IO.mkRef 0
/-- The points that the composed layout adds to the cell grid (`Backend.setGrid`). It is `none`
until the first composed frame. -/
initialize gridExtra : IO.Ref (Option (Nat × Nat)) ← IO.mkRef none
/-- The grid that a script asked for with `resize <cols> <rows>`, and a count. The count is the
number of times that the window was sized for that grid after the layout last had it. It is `none`
without one. It is also `none` after the script sizes the window in points. -/
initialize scriptGrid : IO.Ref (Option (Nat × Nat × Nat)) ← IO.mkRef none
/-- The targets file's last lines (the file is written only when they change). -/
initialize targetsRef : IO.Ref (Array String) ← IO.mkRef #[]

/-- This instance takes in-process presses from outside (the `guiInject` hook of the test build). It
is `none` until IDEiL first asks. -/
initialize drivenRef : IO.Ref (Option Bool) ← IO.mkRef none
/-- A scripted `resize <cols> <rows>` that came before the first composed frame, when the extras of
the layout are not known yet. It is applied after they are known. -/
initialize pendingResize : IO.Ref (Option (Nat × Nat)) ← IO.mkRef none

/-- The named-targets file `$TMPDIR/ideil-gui-targets-<pid>.txt`, which
`scripts/mac-drive.sh target` reads. -/
def targetsPath : IO String := do
  let dir := (← IO.getEnv "TMPDIR").getD "/tmp"
  let dir := Ideil.Core.Path.withSlash dir
  return s!"{dir}ideil-gui-targets-{← IO.Process.getPID}.txt"
/-- The geometry file `$TMPDIR/ideil-gui-geometry-<pid>.txt` of scripted runs (`driver`). -/
def geometryPath : IO String := do
  let dir := Ideil.Core.Path.withSlash ((← IO.getEnv "TMPDIR").getD "/tmp")
  return s!"{dir}ideil-gui-geometry-{← IO.Process.getPID}.txt"

/-- This process's files in `$TMPDIR` (the targets and the geometry file) removed: at the
backend's shutdown, before a failed `expect` exits, and before `main` exits. -/
def removeProcessFiles : IO Unit := do
  for p in [← targetsPath, ← geometryPath] do
    try IO.FS.removeFile p catch _ => pure ()

/-- The palette of the theme (`IdeilGui.Palette.ofTheme`, or `Palette.legacy` until the loop sets
it). -/
initialize paletteRef : IO.Ref (Array UInt32) ← IO.mkRef Palette.legacy
/-- The clear color (the editor background of the theme), `0xRRGGBBAA` (`c/ideil_gui_win.c`). The
cursor's color is kept in the frame's store (`Lower.Store.cursorColor`). Main thread. -/
@[extern "ideil_gui_set_colors"] opaque rlSetColors (clear : UInt32) : IO Unit
/-- The left inset of the unified title bar for the traffic lights, in points. It is 0 with the
native title bar or in full screen (`c/ideil_gui_titlebar.m`). Main thread. -/
@[extern "ideil_gui_title_inset"] opaque rlTitleInset : IO UInt32
/-- The controls of IDEiL in the title row (x y w h points for each rectangle). A press there goes
to IDEiL. A press in a different place on the row drags the window. Main thread. -/
@[extern "ideil_gui_title_nodrag"] opaque rlTitleNoDrag (rects : @& Array Nat) : IO Unit
/-- True if the window is the key window. Main thread. -/
@[extern "ideil_gui_window_focused"] opaque rlWindowFocused : IO Bool

/-- True if the window is drawn focused. This is `rlWindowFocused`, except in the test build. There,
a scripted run (the `guiScript` hook) counts as focused, for repeatable shots. The `guiUnfocused`
hook asks for the inactive look (`Ideil.Rt.TestHooks`). -/
def windowFocused : IO Bool := do
  if ← Ideil.Rt.TestHooks.flag .guiUnfocused then return false
  if ((← Ideil.Rt.TestHooks.get .guiScript).filter (!·.isEmpty)).isSome then return true
  rlWindowFocused
/-- The title-row rectangles last sent to `rlTitleNoDrag` (sent again only when they change). -/
initialize noDragRef : IO.Ref (Array Nat) ← IO.mkRef #[]

/-- The bundled Codicons font. It is the first of these:

* `IDEIL_CODICONS` (`off`: none);
* next to the app (`IDEiL-CAD.app/Contents/Resources/codicon.ttf`);
* in the source tree (`vendor/codicons/codicon.ttf` from `.lake/build/bin`).

The result is `""` when none is found. -/
def codiconPath : IO String := do
  if let some p ← IO.getEnv "IDEIL_CODICONS" then return if p == "off" then "" else p
  let exe ← IO.appPath
  let dir := exe.parent.getD "."
  for c in
    [dir / ".." / "Resources" / "codicon.ttf",
    dir / ".." / ".." / ".." / "vendor" / "codicons" / "codicon.ttf"] do
    if ← c.pathExists then return c.toString
  return ""

/-- The logo mark of the Welcome page, found as for `codiconPath`. It is the first of these:

* `IDEIL_LOGO` (`off`: none);
* next to the app (`IDEiL-CAD.app/Contents/Resources/logo.png`);
* in the build folder (`.lake/build/art/logo.png`, drawn by the Lake target `ideil-art-logo`,
  from `.lake/build/bin`). -/
def logoPath : IO String := do
  if let some p ← IO.getEnv "IDEIL_LOGO" then return if p == "off" then "" else p
  let dir := (← IO.appPath).parent.getD "."
  for c in [dir / ".." / "Resources" / "logo.png", dir / ".." / "art" / "logo.png"] do
    if ← c.pathExists then return c.toString
  return ""

/-- The store of the drawn file icons (`IdeilGui.FileIconStore`), found as for `logoPath`. It is the
first of these:

* `IDEIL_FILE_ICONS` (`off`: none);
* next to the app (`IDEiL-CAD.app/Contents/Resources/file-icons.bin`);
* in the build folder (`.lake/build/art/file-icons.bin`, the Lake target `ideil-art-icons`). -/
def fileIconsPath : IO String := do
  if let some p ← IO.getEnv "IDEIL_FILE_ICONS" then return if p == "off" then "" else p
  let dir := (← IO.appPath).parent.getD "."
  for c in [dir / ".." / "Resources" / "file-icons.bin", dir / ".." / "art" / "file-icons.bin"] do
    if ← c.pathExists then return c.toString
  return ""

/-- The directory of the KaTeX fonts, in which IDEiL draws the formulas of LeAnTeX. It is found as
for `codiconPath`:

* `katex/fonts` next to the app (`IDEiL-CAD.app/Contents/Resources/katex/fonts`);
* in the source tree (`vendor/katex/fonts` from `.lake/build/bin`).

The result is `""` when there is none. -/
def mathFontsDir : IO String := do
  let dir := (← IO.appPath).parent.getD "."
  for c in [dir / ".." / "Resources" / "katex", dir / ".." / ".." / ".." / "vendor" / "katex"] do
    if ← (c / "fonts" / "KaTeX_Main-Regular.woff2").pathExists then return (c / "fonts").toString
  return ""

/-- With `IDEIL_WEB_TRACE=1`, each web view call and event on stderr as
`web <monotonic ms> <kind>\t<arg>` (the GUI smoke test's check, the load times). -/
def webTrace (l : String) : IO Unit := do
  if (← IO.getEnv "IDEIL_WEB_TRACE") == some "1" then IO.eprintln s!"web {← IO.monoMsNow} {l}"

/-! ### Colors and decorations -/

/-- The default text color of palette `p` (`IdeilGui.Palette` layout). -/
def defaultFg (p : Array UInt32) : UInt32 := p.getD 0 (Palette.legacy.getD 0 0)
/-- The default background of palette `p`, also the clear color of the window. -/
def defaultBg (p : Array UInt32) : UInt32 := p.getD 1 (Palette.legacy.getD 1 0)

/-- `c` as `0xRRGGBBAA`:

* `default` is `dflt`;
* the 16 colors and `idx` 0–15 are the ANSI colors of the theme;
* a higher `idx` is the xterm 6×6×6 cube and gray ramp;
* `rgb` is as it is. -/
def rgba (p : Array UInt32) (c : Color) (dflt : UInt32) : UInt32 :=
  Palette.word (p.extract 4 20) c dflt

/-- `(fg, bg, flags)` of a cell style for `rlRun`, with `reverse` swapped. In the flags, bit 0 is
bold and bit 1 is underline (italic is not drawn). -/
def resolve (p : Array UInt32) (s : Style) : UInt32 × UInt32 × UInt32 :=
  let fg := rgba p s.fg (defaultFg p)
  let bg := rgba p s.bg (defaultBg p)
  let (fg, bg) := if s.reverse then (bg, fg) else (fg, bg)
  (fg, bg, (if s.bold then 1 else 0) ||| (if s.underline then 2 else 0))

/-- The C side's number of a decoration edge. -/
def edgeCode : Edge → UInt32
  | .top => 0 | .bottom => 1 | .left => 2 | .right => 3

/-- The color of the decoration line when a `Deco` says `default`: the `chrome.borderLine` of the
theme. -/
def decoDefault (p : Array UInt32) : UInt32 := p.getD 3 (Palette.legacy.getD 3 0)

/-- `Deco` as the stored decoration of the frame (`Lower.DecoOp`), in cells:

* kind 0: a horizontal line (row, col, length, edge);
* kind 1: a vertical line (col, row, length, edge);
* kind 2: a box;
* kind 3: a filled box (x, y, w, h, corner radius in points).

In the flags, bit 0 is thick, and bit 1 is the top corners only. -/
def packDeco (p : Array UInt32) : Deco → Lower.DecoOp
  | .hline r c n e col t =>
      ⟨0, r.toUInt32, c.toUInt32, n.toUInt32, edgeCode e, 0, rgba p col (decoDefault p),
      if t then 1 else 0⟩
  | .vline c r n e col t =>
      ⟨1, c.toUInt32, r.toUInt32, n.toUInt32, edgeCode e, 0, rgba p col (decoDefault p),
      if t then 1 else 0⟩
  | .box x y w h col rad cs => ⟨2, x.toUInt32, y.toUInt32, w.toUInt32, h.toUInt32, rad.toUInt32,
      rgba p col (decoDefault p), if cs == .top then 2 else 0⟩
  | .boxFill x y w h col rad => ⟨3, x.toUInt32, y.toUInt32, w.toUInt32, h.toUInt32, rad.toUInt32,
      rgba p col (defaultBg p), 0⟩

/-! ### Cells and the window size -/

/-- The cell in device pixels for the editor font at `pt` points. The width is `cellAdvance` of the
font's numbers `u` (`rlFontUnits`), rounded up to whole pixels. The height is the line height
`lineHeightPt pt` × the DPI scale. -/
def cellFor (pt : Nat) (u : Array UInt32) : IO (Nat × Nat) := do
  let k := (← rlDpiScale).toNat
  let n (i : Nat) := (u.getD i 0).toNat
  let (w, _) := cellOf (cellAdvance (n 0) (n 1) (n 2) (n 3), 0)
  return (w, max 1 (lineHeightPt pt * k / 100))

/-- The window's cell rows for the reducer's `rows`: one fewer when the status bar is the pixel
band under the grid. -/
def gridRowsOf (rows : Nat) : IO Nat := do
  return if (← bandPt.get) > 0 then rows - min rows 1 else rows

/-- Resizes the window to `cols × rows` cells at the current cell size. With the composed layout,
the window is the one that the layout uses for that grid. The grid follows the window, so the
window gets the points of that many cells and what the layout has next to them. Before the first
composed frame of a pixel-chrome window, the request waits for the layout (`pendingResize`). -/
def resizeCells (cols rows : Nat) : IO Unit := do
  let (cw, ch) ← cellSize.get
  match ← gridExtra.get with
  | some (ew, eh) =>
    let k := max 1 (← rlDpiScale).toNat
    let (w, h) := (cols * cw * 100 / k + ew, rows * ch * 100 / k + eh)
    rlSetWindow w.toUInt32 h.toUInt32
  | none =>
    if (← bandPt.get) > 0 then pendingResize.set (some (cols, rows))
    else
      rlSetCell cw.toUInt32 ch.toUInt32 cols.toUInt32
          (← gridRowsOf rows).toUInt32 (← bandPt.get).toUInt32

/-! ### The backend -/

/-- The native backend. `font` is the path of the `.ttf` or `.ttc` of the editor font (empty:
Menlo), with the built-in fallback fonts after it. `chrome` turns on the pixel chrome.
`IDEIL_PX_CHROME=off` at start turns it off, and then the status bar is a cell row. -/
def backend (font : String := "") (chrome : Bool := true) : Backend := Lower.withStore lowerStore {
  init cols rows cw ch title := do
    let font := if font.isEmpty then "/System/Library/Fonts/Menlo.ttc" else font
    rlInit cols.toUInt32 rows.toUInt32 cw.toUInt32 ch.toUInt32 editorFontPt.toUInt32 title font
    rlSetKeys NativeKeys.encode
    -- the pace: the display link, or the timer with `IDEIL_GUI_PACE=timer`
    let (pause, window, cap) := ({} : Pace.Rules).words
    FrameTrace.paceLine
      (← rlPaceLink ((← IO.getEnv "IDEIL_GUI_PACE") != some "timer") pause window cap)
    let (w, h) ← cellFor editorFontPt (← rlFontUnits)
    cellSize.set (w, h)
    if chrome then bandPt.set statusBarPt
    Caches.setIcons (← rlIconsLoad (← codiconPath))
    Caches.refreshMono
    -- the test hook `guiTileShift`: `dx,dy` in hundredths of a point
    if let some v ← Ideil.Rt.TestHooks.get .guiTileShift then
      if let [a, b] := (v.splitOn ",").map (·.trimAscii.toString.toInt?) then
        if let (some dx, some dy) := (a, b) then store ({ · with shift := (dx, dy) })
    rlSetCell w.toUInt32 h.toUInt32 cols.toUInt32
        (← gridRowsOf rows).toUInt32 (← bandPt.get).toUInt32
  beginFrame := do
    let v ← rlBegin
    let n (i : Nat) : Nat := (v.getD i 0).toNat
    frameGeom.set { sw := n 1, gw := n 2, gh := n 3, cw := n 4, ch := n 5 }
    store (·.begin)
    return n 0 != 0
  drawRun c r t st := do
    let (fg, bg, fl) := resolve (← paletteRef.get) st
    -- Flags bit 3: a lone double-width character (CJK; `Render.splitRun` sends each as its own
    -- run), drawn across two cells.
    let wide := match t.toList with | [ch] => Ideil.Term.charWidth ch == 2 | _ => false
    let g ← frameGeom.get
    rlRunPrims (← Caches.runBytes g.cw g.ch c r t fg bg (fl ||| if wide then 8 else 0))
  drawCursor _ _ := pure ()  -- `Lower.withStore` keeps the cursor
  endFrame := do
    sendFrame
    rlEnd
    -- A window shot is written, then gets each shown web page's snapshot at its rectangle: the
    -- window's framebuffer does not contain the native views.
    if let some p ← shotPending.modifyGet (·, none) then
      discard <| Shot.save p (← rlShotTake)
      let k := (← rlDpiScale).toNat
      let px (v : Nat) : Nat := v * k / 100
      -- the window shot as drawn, for the pages' holes (an overlay's box: the window shows there)
      let gl := s!"{p}.gl.png"
      let holes ← Probe.webHoles.get
      let shown ← Probe.webShown.get
      let anyHole := holes.any fun (i, hs) => !hs.isEmpty && shown.any (·.1 == i)
      if anyHole then try IO.FS.writeBinFile gl (← IO.FS.readBinFile p) catch _ => pure ()
      for (i, x, y, w, h) in shown do
        let tmp := s!"{p}.web{i}.png"
        if ← rlWvSnapshot i.toUInt32 tmp then
          discard <| Shot.overlay p tmp false (px x) (px y) (px w) (px h)
          try IO.FS.removeFile tmp catch _ => pure ()
          let hs := ((holes.find? (·.1 == i)).map (·.2)).getD #[]
          for j in [0:hs.size / 4] do
            -- the hole's part inside the page
            let (hx, hy) := (max x hs[4 * j]!, max y hs[4 * j + 1]!)
            let (ex, ey) := (min (x + w) (hs[4 * j]! + hs[4 * j + 2]!),
              min (y + h) (hs[4 * j + 1]! + hs[4 * j + 3]!))
            if hx < ex && hy < ey then
              discard <| Shot.overlay p gl true (px hx) (px hy) (px (ex - hx)) (px (ey - hy))
      if anyHole then try IO.FS.removeFile gl catch _ => pure ()
  drawOnly := do sendFrame; rlPresentOnly
  setLiveHook := rlLiveSet
  frameWanted := pure false
  warmGlyphs := Caches.warm
  idle ms := rlIdle ms.toUInt32
  gatherInput := rlPollEvents
  setAppearance := rlSetAppearance
  systemLight := return some (← rlSystemLight)
  pollEvents := return Keys.decode (← rlPoll)
  shouldClose := rlShouldClose
  bringForward := rlActivate
  size := do
    let (w, h) ← rlRenderSize
    let (cw, ch) ← cellSize.get
    -- The status band, in device pixels, counts as the last row.
    let band := (← bandPt.get) * (← rlDpiScale).toNat / 100
    return (w.toNat / max cw 1,
        if band > 0 then (h.toNat - min h.toNat band) / max ch 1 + 1 else h.toNat / max ch 1)
  shutdown := do
    rlClose
    removeProcessFiles
  pollInput := return Compose.decode (← rlPoll)
  setImeRect x y w h t n := rlSetImeRect x.toUInt32 y.toUInt32 w.toUInt32 h.toUInt32 t n.toUInt32
  pollMouse := do
    let (cw, ch) ← cellSize.get
    -- The C side's marker: the window moved under a still pointer, which is now outside it.
    let (words, left) := Mouse.takeLeft (← rlMouse)
    if left then
      pointerPoint.set none
      pointerLeftRef.set true
    -- Points for the pixel chrome; a pointer in the status band is on the status row.
    let k := (← rlDpiScale).toNat
    let (_, rh) ← rlRenderSize
    let band := (← bandPt.get) * k / 100
    let rows :=
      if band > 0 then (rh.toNat - min rh.toNat band) / max ch 1 + 1 else rh.toNat / max ch 1
    let ms :=
      Mouse.decodePt cw ch k
        (if band > 0 then some (rh.toNat - min rh.toNat band, rows - 1) else none) words
    if let some m := ms.back? then
      pointerCell.set (some (m.col, m.row))
      pointerPoint.set m.pt
    else if let some p := Mouse.pointerOf cw ch words then pointerCell.set (some p)
    return ms
  getClipboard := do
    let t ← rlClipboardGet
    return if t.isEmpty then none else some t
  setClipboard t := rlClipboardSet t
  setTitle t := rlSetTitle t
  setCursorShape c := rlSetCursor c.code
  pointer := pointerCell.get
  -- The cell in use (the line height follows the em, not the font's own metrics).
  fontMetrics := do let (w, h) ← cellSize.get; return (w * 100, h * 100)
  setFontSize px := do
    let k := (← rlDpiScale).toNat
    -- `px` is the em in points; the font is loaded at device pixels.
    rlSetFontSize (px * k / 100).toUInt32
    Caches.refreshMono
    let (w, h) ← cellFor px (← rlFontUnits)
    cellSize.set (w, h)
    rlSetCell w.toUInt32 h.toUInt32 0 0 0
    return (w * 100, h * 100)
  dpiScale := return (← rlDpiScale).toNat
  decoClear := store (·.decoClear)
  drawDeco d := do let p ← paletteRef.get; store (·.deco (packDeco p d))
  buildMenu items := rlMenuBuild items
  pollMenu := rlMenuPoll
  startNdof := discard (Ndof.native 1)
  stopNdof := discard (Ndof.native 2)
  pollNdof := Ndof.unpack <$> Ndof.native 0
  pass3d := Pass3DNative.rlPass3d
  pass3dReady := Pass3DNative.rlPass3dReady
  pass3dTarget := Caches.targetEnsure
  pass3dTargetFree := Caches.targetDrop
  pickPath folder dir := do
    let p ← rlPickPath folder dir
    return if p.isEmpty then none else some p
  hasDialogs := return !(← Ideil.Rt.TestHooks.flag .guiNoDialogs)
  pollOpen := rlOpenPoll
  imageClear := store (·.setImages #[])
  drawImage d := do
    let stored ← Caches.pictureHas d.key
    -- the picture is decoded from the bytes the probe hashed (`ImageStore`), never read again
    unless stored do
      if let some b ← Ideil.UI.ImageStore.find? d.key then
        let ext := "." ++ ((d.key.splitOn ".").getLast?.getD "png")
        Caches.picturePutBytes d.key ext b
    -- VS Code pixelates a picture from 300 %
    Caches.pictureFilter d.key
      (if d.scalePct % 32768 ≥ 300 then TexCmd.point else TexCmd.bilinear)
    store fun s => s.setImages (s.images.push
      { key := d.key, x := d.x, y := d.y, w := d.w, h := d.h,
        square? := d.square?, scale := d.scalePct % 32768 ||| if d.pt then 0x8000 else 0 })
  mathFonts := mathFontsDir
  webViewShow i url x y w h := do
    webTrace s!"show\t{i}\t{url}\t{x} {y} {w} {h}"
    Probe.webShown.modify fun a => (a.filter (·.1 != i)).push (i, x, y, w, h)
    rlWvShow i.toUInt32 url x.toUInt32 y.toUInt32 w.toUInt32 h.toUInt32
  webViewHide i :=
    do webTrace s!"hide\t{i}"; Probe.webShown.modify (·.filter (·.1 != i)); rlWvHide i.toUInt32
  webViewHoles i hs m := do
    Probe.webHoles.modify fun a => (a.filter (·.1 != i)).push (i, hs)
    rlWvHoles i.toUInt32 hs (if m then 1 else 0)
  webViewClose i := do
    webTrace s!"close\t{i}"; Probe.webShown.modify (·.filter (·.1 != i))
    Probe.webHoles.modify (·.filter (·.1 != i)); rlWvClose i.toUInt32
  webViewLoad i url := do webTrace s!"load\t{i}\t{url}"; rlWvLoad i.toUInt32 url
  webViewGo i v := do webTrace s!"go\t{i}\t{v}"; rlWvGo i.toUInt32 v
  webViewDetach i t url :=
    do
      webTrace s!"detach\t{i}"; Probe.webShown.modify (·.filter (·.1 != i))
      rlWvDetach i.toUInt32 t url
  webViewDock i := do webTrace s!"dock\t{i}"; rlWvDock i.toUInt32
  webViewEval i tag js := do webTrace s!"eval\t{i}\t{tag}"; rlWvEval i.toUInt32 js
  webViewSnapshot i p := rlWvSnapshot i.toUInt32 p
  webViewPoll := do
    let ls ← rlWvPoll
    for l in ls do webTrace l; Probe.noteWebLine l
    -- The answers to a script's page queries stay in the shell (`IdeilGui.Probe`).
    return ls.filter (!·.startsWith "evalr\t")
  pixelChrome := chrome
  measureUiText t size wt := Caches.uiMeasure t size wt
  uiAdvances cs size wt := Caches.uiAdvances cs size wt
  iconsAvailable := return !(← codiconPath).isEmpty
  memPut k px w h _ := Caches.memPut k px w h
  memHas k := Caches.memHas k
  memStats := Caches.memStats
  monoBase := return (← rlMonoBase).toNat
  glyphFace f p := do rlGlyphFace f.toUInt32 p; Caches.clearAtlas
  glyphAdvance f ch := Caches.glyphAdvance f ch.toNat
  logoPath := logoPath
  fileIconsPath := fileIconsPath
  windowPt := do
    let (w, h) ← rlRenderSize
    let k := max 1 (← rlDpiScale).toNat
    return (w.toNat * 100 / k, h.toNat * 100 / k)
  setStatusBand pt := bandPt.set pt
  pointerPt := pointerPoint.get
  setPointerPt p := pointerPoint.set p
  pointerLeft := pointerLeftRef.modifyGet fun l => (l, false)
  resolveColor c a fg := do  -- `default` and the 16 colours from the theme's palette
    let p ← paletteRef.get
    return (rgba p c (if fg then defaultFg p else defaultBg p) &&& 0xFFFFFF00) |||
      (min a 255).toUInt32
  titleInset := return (← rlTitleInset).toNat
  windowFocused := windowFocused
  setWindowPt w h := rlSetWindow w.toUInt32 h.toUInt32
  setTitleNoDrag rs := do
    if rs == (← noDragRef.get) then return
    noDragRef.set rs
    rlTitleNoDrag rs
  setGrid cols rows w h := do
    gridExtra.set (some (w, h))
    if let some (c, r) ← pendingResize.modifyGet (·, none) then resizeCells c r
    else if let some (c, r, tries) ← scriptGrid.get then
      -- a script's grid: when a pane opened and the layout derives another one, the window is
      -- sized for the script's again (a few times at most: the window has a smallest size)
      if (c, r) == (cols, rows) then
        if tries != 0 then scriptGrid.set (some (c, r, 0))
      else if tries < 4 then
        scriptGrid.set (some (c, r, tries + 1))
        resizeCells c r
  -- an instance driven in-process from outside (the test build's `guiInject` hook: the guarded
  -- driver's `itap`, `targets`, `target`) has a reader of the named targets as a scripted run
  -- has; the hook is read once
  wantsTargets := do
    if let some d ← drivenRef.get then return d
    let d := ((← Ideil.Rt.TestHooks.get .guiInject).filter (!·.isEmpty)).isSome
    drivenRef.set (some d)
    return d
  setTargets ls := do
    if ls == (← targetsRef.get) then return
    targetsRef.set ls
    -- Written whole, then renamed over the old file: a reader never sees half of it.
    let p ← targetsPath
    let tmp := p ++ ".tmp"
    try IO.FS.writeFile tmp ("\n".intercalate ls.toList ++ "\n"); IO.FS.rename tmp p catch _ =>
      pure ()
  setPalette p := do
    paletteRef.set p
    let cursor := p.getD 2 (Palette.legacy.getD 2 0)
    store ({ · with cursorColor := cursor, clear := defaultBg p })
    rlSetColors (defaultBg p) }

/-! ### Scripted runs -/

/-- The window geometry for `scripts/mac-drive.sh cell`:
`cellW cellH cols rows dpi renderW renderH band`. The values are these:

* the cell and render size in device pixels;
* `dpi` in percent, so points = pixels × 100 / dpi;
* `band`, the height of the status band in points, whose row is the last (0: none). -/
def geometryLine : IO String := do
  let (cw, ch) ← cellSize.get
  let (w, h) ← rlRenderSize
  let band := (← bandPt.get)
  let bandPx := band * (← rlDpiScale).toNat / 100
  let rows := if band > 0 then (h.toNat - min h.toNat bandPx) / max ch 1 + 1 else h.toNat / max ch 1
  return s!"{cw} {ch} {w.toNat / max cw 1} {rows} {(← rlDpiScale).toNat} {w} {h} {band}"

/-- The named targets of the frame that a shot `png` shows, written next to it as
`<png without .png>.targets.txt`. The first line is `#window <w> <h>` (the size of the picture in
points). Then come the lines of the targets file (`name x y w h` in points). The annotated
screenshots of the manual place their callouts from it. Nothing is written when the frame recorded
no targets. -/
def writeShotTargets (png : String) : IO Unit := do
  let ls ← targetsRef.get
  if ls.isEmpty then return
  let (w, h) ← rlRenderSize
  let dpi := max 1 (← rlDpiScale).toNat
  let stem := if png.endsWith ".png" then (png.dropEnd 4).toString else png
  let head := s!"#window {w.toNat * 100 / dpi} {h.toNat * 100 / dpi}"
  try IO.FS.writeFile (stem ++ ".targets.txt") ("\n".intercalate (head :: ls.toList) ++ "\n")
  catch _ => pure ()

/-- The `IdeilGui.Script` driver of the real window. It has these parts:

* full-window PNGs with the shown web pages drawn in, each with its named targets next to it
  (`writeShotTargets`). With the `guiShotCanvas` hook of the test build, it is the canvas. A
  relative path is taken in the folder of the `guiShotDir` hook, when that is set.
* `resize`, in cells or points;
* the geometry file `$TMPDIR/ideil-gui-geometry-<pid>.txt` (`geometryLine`);
* the page queries of `expect` and `web` steps.

A failed `expect` exits the process. -/
def driver : IO Script.Driver := do
  let canvas ← Ideil.Rt.TestHooks.flag .guiShotCanvas
  let shotDir := (← Ideil.Rt.TestHooks.get .guiShotDir).getD ""
  let place (p : String) : String :=
    if shotDir.isEmpty || p.startsWith "/" then p else (System.FilePath.mk shotDir / p).toString
  let shot (p : String) : IO Unit := do
    rlShot canvas
    if canvas then discard <| Shot.save p (← rlShotTake)
    writeShotTargets p
    unless canvas do shotPending.set (some p)  -- the web pages are drawn in after `endFrame`
  return { shot := fun p => shot (place p), shotBeforeEnd := !canvas,
           resize := fun c r => do scriptGrid.set (some (c, r, 0)); resizeCells c r,
           resizePt := fun w h => do scriptGrid.set none; rlSetWindow w.toUInt32 h.toUInt32,
           geometry := some (← geometryPath, geometryLine), atExit := removeProcessFiles,
           probe := Probe.probe fun i tag js => rlWvQuery i.toUInt32 tag js,
           web := fun i tag js => rlWvQuery i.toUInt32 tag js, exitOnFail := true,
           flood := fun i n link => rlWvFlood i.toUInt32 n.toUInt32 link,
           stepBegins := Probe.bump }

end IdeilGui.Native
