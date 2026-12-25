/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Backend
import IdeilGui.Ndof.Replay
import IdeilGui.MaskStore
import IdeilGui.Mouse
import IdeilGui.Pass3D
import Ideil.Core.Hex

/-!
# The recording backend

The `Backend` on which the tests run the GUI shell (`ideil-gui-test`). It has no window and no
native code. Each drawing call is added to a log as a line of text (`run 6 0 "def" fg=std 4`,
`deco clear`, `ui rect …`, `webview show …`). Thus a test makes assertions on the calls that a
frame makes. The input calls read what the test put in the refs of the record.

## Main definitions

* `Rec`: the log and the refs that a test feeds. The refs are keys, events, mouse, clipboard, size,
  close button, menu ids, panel answers, documents, web events and the pointer.
* `new`: a new record for a `cols × rows` window.
* `backend`: the `Backend` over a record. `take`: the log until now, cleared.

## Implementation notes

The cell of the stub is 0.6 × 1.25 em of the font size (`metricsAt`), × the DPI scale.
`setFontSize` calculates `size` again from the pixel size `pixRef` of the window and that cell, and
marks the canvas lost. The close button is edge-triggered like that of the native window: a read
clears it.
`pixelChrome` and `hasDialogs` keep their defaults (off). A test that uses them overrides the
field.
-/

namespace IdeilGui.Stub

open Ideil.Term

/-- The stub's log and the refs that feed its input calls. -/
structure Rec where
  /-- The log, one line for each drawing call (`take` returns and clears it). -/
  log : IO.Ref (Array String)
  /-- The keys `pollEvents` returns, and `pollInput` before `events`. -/
  keys : IO.Ref (Array Key)
  /-- What `size` reports, in cells. -/
  sizeRef : IO.Ref (Nat × Nat)
  /-- Set: the next `beginFrame` reports a reset canvas (logged `begin lost`). -/
  lostRef : IO.Ref Bool
  /-- The close button: set, the next `shouldClose` is `true` and clears it. -/
  closeRef : IO.Ref Bool
  /-- Events `pollInput` returns after the keys. -/
  events : IO.Ref (Array Event)
  /-- The mouse events `pollMouse` returns. -/
  mouseRef : IO.Ref (Array Mouse)
  /-- Recorded pointer records in device pixels, as the native view's queue gives them.
  `pollMouse` returns their events after those of `mouseRef`. -/
  recsRef : IO.Ref (Array Mouse.Rec)
  /-- The clipboard. `setClipboard` sets it and logs `clip set "…"`. -/
  clipRef : IO.Ref (Option String)
  /-- The font size in points (`setFontSize px` sets it and logs `font <px>`). -/
  fontRef : IO.Ref Nat
  /-- The DPI scale in percent. -/
  dpiRef : IO.Ref Nat
  /-- The window's size in pixels (`windowPt` is this ÷ the DPI scale). -/
  pixRef : IO.Ref (Nat × Nat)
  /-- The cell under the mouse (`pointer`). -/
  pointerRef : IO.Ref (Option (Nat × Nat))
  /-- Menu ids that `pollMenu` returns (as if chosen in the menu bar). `buildMenu` logs `menu build
  N` (N entries). -/
  menuRef : IO.Ref (Array Nat)
  /-- The reports and device changes for the next poll. -/
  ndofRef : IO.Ref (Array Ndof.Input)
  /-- What the Open Folder or Open File panel answers (`none`: canceled). `pickPath` logs
  `pick folder <dir>` or `pick file <dir>`. The stub has no dialogs unless a test sets
  `hasDialogs := pure true` on the backend. -/
  pickRef : IO.Ref (Option String)
  /-- The paths `pollOpen` returns (as if sent with `open -a`). -/
  openRef : IO.Ref (Array String)
  /-- The event lines of the web tabs that `webViewPoll` returns (`kind\tid\targ`). The `webView*`
  calls log `webview show <id> <url> <x> <y> <w> <h>`, `webview hide <id>`, … -/
  wvRef : IO.Ref (Array String)
  /-- The pointer in window points (`pointerPt`). The chrome calls log these lines:
  * `ui clear`, `ui text <x> <y> <size> <weight> <color> "…"`, `ui rect <x> <y> <w> <h> <color>`;
  * `ui round …  r<radius>`, `ui stroke … r<radius> t<thick>`;
  * `ui line <x0> <y0> <x1> <y1> t<thick> <color>`,
    `ui icon <hex code point> <x> <y> <size> <color>`;
  * `ui clip <x> <y> <w> <h>`, `ui unclip`.

  The sub-point ops log in hundredths of a point, as given:
  * `ui rule <x> <y> <w> <h> <color>`;
  * `ui glyph <x> <y> <hex code point> f<face> s<size> <color>` (with ` mirror` added when
    mirrored);
  * `ui tile <col> <row> <cols> <rows> <x> <y>`, `ui shift <dx> <dy>`;
  * `glyph face <face> <path>`.

  Colors are 8 hex digits. -/
  ptRef : IO.Ref (Option (Nat × Nat))
  /-- The status band's height in points (`setStatusBand` sets it and logs `ui band <pt>`). -/
  bandRef : IO.Ref Nat
  /-- Each palette that `setPalette` got (`IdeilGui.Palette` layout). It is not logged, so the draw
  logs do not depend on the theme. -/
  palRef : IO.Ref (Array (Array UInt32))
  /-- The masks that `memPut` stored, in the model of the C store (`IdeilGui.MaskStore`: its
  eviction and refusals). `memHas` and `memStats` answer from it. `memPut` logs
  `mem put <key> <w> <h> <dpi>`, and `drawBitmapSub` logs `ui bitmap <x> <y> <key> <color>`. -/
  memRef : IO.Ref MaskStore.Store
  /-- What the 3D pass holds, in the model of the C side's checks (`IdeilGui.Pass3D.Model`):
  `pass3d` answers from it each whole command before the first that is not (as the C side does),
  and logs `3d <bytes in hex>`, the commands as they were sent. A test names its 3D targets in it
  (`targets`), and sets `ready := false` in it for a machine without the pass. -/
  gpuRef : IO.Ref Pass3D.Model
  /-- The 3D targets that `pass3dTarget` made, as (key, texture id, width, height), each also among
  the targets of `gpuRef`. `pass3dTarget` logs `3d target <key> <w> <h> <id>` when it makes one,
  and `pass3dTargetFree` logs `3d target free <key>`. -/
  targetRef : IO.Ref (Array (String × UInt32 × Nat × Nat))

/-- A color as the log writes it (`std 4`, `rgb 1 2 3`). -/
def colorStr : Color → String
  | .default => "default"
  | .std n => s!"std {n}"
  | .bright n => s!"bright {n}"
  | .idx n => s!"idx {n}"
  | .rgb r g b => s!"rgb {r} {g} {b}"

/-- A style as the log writes it: the non-default parts, space-separated (`fg=std 4 bold`). -/
def styleStr (s : Style) : String :=
  let parts := (if s.fg != .default then [s!"fg={colorStr s.fg}"] else []) ++
    (if s.bg != .default then [s!"bg={colorStr s.bg}"] else []) ++
    (if s.bold then ["bold"] else []) ++ (if s.italic then ["italic"] else []) ++
    (if s.underline then ["underline"] else []) ++
    (if s.reverse then ["reverse"] else [])
  " ".intercalate parts

/-- An edge as the log writes it. -/
def edgeStr : Edge → String
  | .top => "top" | .bottom => "bottom" | .left => "left" | .right => "right"

/-- A decoration's log line: `deco hline <row> <col> <len> <edge> <color>` (`thick` appended when
set), `deco vline <col> <row> <len> …`, `deco box <x> <y> <w> <h> <color> r<radius> <all|top>`,
`deco fill <x> <y> <w> <h> <color> r<radius>`. -/
def decoStr : Deco → String
  | .hline r c n e col t =>
      s!"deco hline {r} {c} {n} {edgeStr e} {colorStr col}" ++ (if t then " thick" else "")
  | .vline c r n e col t =>
      s!"deco vline {c} {r} {n} {edgeStr e} {colorStr col}" ++ (if t then " thick" else "")
  | .box x y w h col rad cs =>
    s!"deco box {x} {y} {w} {h} {colorStr col} r{rad} " ++
      (match cs with | .all => "all" | .top => "top")
  | .boxFill x y w h col rad => s!"deco fill {x} {y} {w} {h} {colorStr col} r{rad}"

/-- A fresh record for a `cols × rows` window at the default font size and a 1x scale. -/
def new (cols rows : Nat) : IO Rec := do
  return { log := ← IO.mkRef #[], keys := ← IO.mkRef #[], sizeRef := ← IO.mkRef (cols, rows),
           lostRef := ← IO.mkRef false, closeRef := ← IO.mkRef false, events := ← IO.mkRef #[],
           mouseRef := ← IO.mkRef #[], recsRef := ← IO.mkRef #[], clipRef := ← IO.mkRef none,
           fontRef := ← IO.mkRef editorFontPt,
           -- the 12 point cell: 8 × 15 pixels
           dpiRef := ← IO.mkRef 100, pixRef := ← IO.mkRef (cols * 8, rows * 15),
           pointerRef := ← IO.mkRef none, menuRef := ← IO.mkRef #[], pickRef := ← IO.mkRef none,
           openRef := ← IO.mkRef #[], wvRef := ← IO.mkRef #[], ptRef := ← IO.mkRef none,
           bandRef := ← IO.mkRef 0, ndofRef := ← IO.mkRef #[],
           palRef := ← IO.mkRef #[], memRef := ← IO.mkRef {}, gpuRef := ← IO.mkRef {},
           targetRef := ← IO.mkRef #[] }

/-- Load a recording for the next poll. A refused recording clears the queue. -/
def replayNdof (r : Rec) (path : System.FilePath) : IO Bool := do
  let recording ← Ndof.Replay.load path
  r.ndofRef.set ((recording.map Ndof.Replay.inputs).getD #[])
  return recording.isSome

/-- The bytes `b` as hex digits, two a byte, in order (the `3d` lines of the log). -/
def hexBytes (b : ByteArray) : String :=
  b.foldl (fun s x => s ++ Ideil.Core.Hex.hexLower x.toNat 2) ""

/-- `0xRRGGBBAA` as 8 hex digits. -/
def hex8 (c : UInt32) : String :=
  Ideil.Core.Hex.hexLower c.toNat 8

/-- The stub's font metrics (× 100 pixels) at `px` points and `dpi`%: 0.6 em wide, 1.25 em high. -/
def metricsAt (px dpi : Nat) : Nat × Nat := (px * 60 * dpi / 100, px * 125 * dpi / 100)

/-- The advance of the stub for a character that a glyph face does not have, in hundred-thousandths
of an em. It is an em for a wide character, else 0.6 em (`glyphAdvance`, logged
`glyph advance <face> <hex>`). -/
def stubAdvance (ch : Char) : Nat := if Ideil.Term.charWidth ch == 2 then 100000 else 60000

/-- The recording backend over `r`. -/
def backend (r : Rec) : Backend where
  init cols rows cw ch title := r.log.modify (·.push s!"init {cols} {rows} {cw} {ch} {title}")
  beginFrame := do
    let lost ← r.lostRef.modifyGet fun l => (l, false)
    r.log.modify (·.push (if lost then "begin lost" else "begin"))
    return lost
  drawRun c row t st :=
    let s := styleStr st
    r.log.modify (·.push (s!"run {c} {row} {repr t}" ++ (if s.isEmpty then "" else " " ++ s)))
  drawCursor c row := r.log.modify (·.push s!"cursor {c} {row}")
  endFrame := r.log.modify (·.push "end")
  pollEvents := r.keys.modifyGet fun ks => (ks, #[])
  shouldClose := r.closeRef.modifyGet fun c => (c, false)
  bringForward := r.log.modify (·.push "bring forward")
  size := r.sizeRef.get
  shutdown := r.log.modify (·.push "shutdown")
  warmGlyphs cps := r.log.modify (·.push s!"warm {cps.length}")
  pollInput := do
    let ks ← r.keys.modifyGet fun ks => (ks, #[])
    let es ← r.events.modifyGet fun es => (es, #[])
    return ks.map (Event.key · {}) ++ es
  pollMouse := do
    let ms ← r.mouseRef.modifyGet fun ms => (ms, #[])
    let recs ← r.recsRef.modifyGet fun rs => (rs, #[])
    let dpi ← r.dpiRef.get
    let (cw, ch) := cellOf (metricsAt (← r.fontRef.get) dpi)
    return ms ++ Mouse.decodeRecs cw ch dpi none recs
  getClipboard := r.clipRef.get
  setClipboard t := do
    r.clipRef.set (some t)
    r.log.modify (·.push s!"clip set {repr t}")
  setTitle t := r.log.modify (·.push s!"title {t}")
  setCursorShape c := r.log.modify (·.push s!"cursor-shape {c.name}")
  pointer := r.pointerRef.get
  fontMetrics := return metricsAt (← r.fontRef.get) (← r.dpiRef.get)
  setFontSize px := do
    r.fontRef.set px
    r.log.modify (·.push s!"font {px}")
    let m := metricsAt px (← r.dpiRef.get)
    let (cw, ch) := cellOf m
    let (w, h) ← r.pixRef.get
    r.sizeRef.set (w / cw, h / ch)
    r.lostRef.set true
    return m
  dpiScale := r.dpiRef.get
  decoClear := r.log.modify (·.push "deco clear")
  drawDeco d := r.log.modify (·.push (decoStr d))
  buildMenu items := r.log.modify (·.push s!"menu build {items.size}")
  pollMenu := r.menuRef.modifyGet fun ms => (ms, #[])
  startNdof := r.log.modify (·.push "ndof start")
  stopNdof := do
    r.log.modify (·.push "ndof stop")
    r.ndofRef.set #[]
  pollNdof := do
    r.log.modify (·.push "ndof poll")
    r.ndofRef.modifyGet fun inputs => (inputs, #[])
  pickPath folder dir := do
    r.log.modify (·.push s!"pick {if folder then "folder" else "file"} {dir}")
    r.pickRef.get
  pollOpen := r.openRef.modifyGet fun ps => (ps, #[])
  imageClear := r.log.modify (·.push "image clear")
  drawImage d := r.log.modify (·.push s!"image {d.path} {d.x} {d.y} {d.w} {d.h} s{d.scalePct}")
  webViewShow i url x y w h := r.log.modify (·.push s!"webview show {i} {url} {x} {y} {w} {h}")
  webViewHide i := r.log.modify (·.push s!"webview hide {i}")
  webViewHoles i hs m := r.log.modify (·.push s!"webview holes {i} {hs} {m}")
  webViewClose i := r.log.modify (·.push s!"webview close {i}")
  webViewLoad i url := r.log.modify (·.push s!"webview load {i} {url}")
  webViewGo i v := r.log.modify (·.push s!"webview go {i} {v}")
  webViewDetach i t _ := r.log.modify (·.push s!"webview detach {i} {t}")
  webViewDock i := r.log.modify (·.push s!"webview dock {i}")
  webViewSnapshot i p := do r.log.modify (·.push s!"webview snapshot {i} {p}"); return false
  webViewPoll := r.wvRef.modifyGet fun l => (l, #[])
  webViewEval i tag _ := r.log.modify (·.push s!"webview eval {i} {tag}")
  chromeClear := r.log.modify (·.push "ui clear")
  drawUiText x y t size col wt :=
    r.log.modify (·.push s!"ui text {x} {y} {size} {wt} {hex8 col} {repr t}")
  drawRectPx x y w h col := r.log.modify (·.push s!"ui rect {x} {y} {w} {h} {hex8 col}")
  drawRoundRectPx x y w h rad col :=
    r.log.modify (·.push s!"ui round {x} {y} {w} {h} {hex8 col} r{rad}")
  strokeRectPx x y w h rad t col :=
    r.log.modify (·.push s!"ui stroke {x} {y} {w} {h} {hex8 col} r{rad} t{t}")
  shadowPx x y w h rad bl col :=
    r.log.modify (·.push s!"ui shadow {x} {y} {w} {h} {hex8 col} r{rad} b{bl}")
  drawLinePx x0 y0 x1 y1 t col :=
    r.log.modify (·.push s!"ui line {x0} {y0} {x1} {y1} t{t} {hex8 col}")
  drawIcon cp x y size col :=
    r.log.modify (·.push s!"ui icon {String.ofList (Nat.toDigits 16 cp)} {x} {y} {size} {hex8 col}")
  clipPx x y w h := r.log.modify (·.push s!"ui clip {x} {y} {w} {h}")
  unclipPx := r.log.modify (·.push "ui unclip")
  drawImagePx p x y w h := r.log.modify (·.push s!"ui image {x} {y} {w} {h} {p}")
  drawSegSub x0 y0 x1 y1 t col :=
    r.log.modify (·.push s!"ui seg {x0} {y0} {x1} {y1} t{t} {hex8 col}")
  drawRuleSub x y w h col := r.log.modify (·.push s!"ui rule {x} {y} {w} {h} {hex8 col}")
  drawGlyphSub x y ch face size m col :=
    r.log.modify (·.push (s!"ui glyph {x} {y} {String.ofList (Nat.toDigits 16 ch.toNat)} \
      f{face} s{size} {hex8 col}" ++ if m then " mirror" else ""))
  drawTileSub c row cs rs x y := r.log.modify (·.push s!"ui tile {c} {row} {cs} {rs} {x} {y}")
  shiftPx dx dy := r.log.modify (·.push s!"ui shift {dx} {dy}")
  glyphFace f p := r.log.modify (·.push s!"glyph face {f} {p}")
  glyphAdvance f ch := do
    r.log.modify (·.push s!"glyph advance {f} {String.ofList (Nat.toDigits 16 ch.toNat)}")
    return some (stubAdvance ch)
  drawBitmapSub k x y col := r.log.modify (·.push s!"ui bitmap {x} {y} {k} {hex8 col}")
  memPut k px w h dpi := do
    let n := w * h * 4
    r.memRef.modify (·.put k n (px.size ≥ n && n > 0))
    r.log.modify (·.push s!"mem put {k} {w} {h} {dpi}")
  memHas k := r.memRef.modifyGet (·.has k)
  memStats := return (← r.memRef.get).stats
  windowPt := do
    let (w, h) ← r.pixRef.get
    let d := max (← r.dpiRef.get) 1
    return (w * 100 / d, h * 100 / d)
  setStatusBand pt := do r.bandRef.set pt; r.log.modify (·.push s!"ui band {pt}")
  pointerPt := r.ptRef.get
  setPointerPt p := r.ptRef.set p
  setPalette p := r.palRef.modify (·.push p)
  chromeTilesMark := r.log.modify (·.push "ui tiles-here")
  setTiles ts := r.log.modify (·.push s!"tiles {ts.size / 6}")
  drawCursorPt x y := r.log.modify (·.push s!"cursor-pt {x} {y}")
  setImeRect x y w h t n := r.log.modify (·.push s!"ime-rect {x} {y} {w} {h} {n} {t}")
  pass3d cmds := do
    r.log.modify (·.push s!"3d {hexBytes cmds}")
    r.gpuRef.modifyGet fun st => Id.run do
      let mut st := st
      let mut out : Array UInt32 := #[]
      for c in Pass3D.decodePrefix cmds do
        let (a, st') := st.run c
        st := st'
        out := out.push a.code
      return (out, st)
  pass3dReady := return (← r.gpuRef.get).ready
  pass3dTarget key w h := do
    let ts ← r.targetRef.get
    if let some (_, i, _, _) := ts.find? fun (k, _, tw, th) => k == key && tw == w && th == h then
      return (i, false)
    let i : UInt32 := ts.foldl (fun m (_, j, _, _) => max m j) 100 + 1
    let old := (ts.filter (·.1 == key)).map (·.2.1)
    r.targetRef.set ((ts.filter (·.1 != key)).push (key, i, w, h))
    r.gpuRef.modify fun g => { g with targets := (g.targets.filter (!old.contains ·)).push i }
    r.log.modify (·.push s!"3d target {key} {w} {h} {i}")
    return (i, true)
  pass3dTargetFree key := do
    let ts ← r.targetRef.get
    if let some (_, i, _, _) := ts.find? (·.1 == key) then
      r.targetRef.set (ts.filter (·.1 != key))
      r.gpuRef.modify fun g => { g with targets := g.targets.filter (· != i) }
      r.log.modify (·.push s!"3d target free {key}")
  -- A live frame ends with `live frame <w> <h>` (the window in points), not `end`.
  drawOnly := do
    let (w, h) ← r.pixRef.get
    let d := max (← r.dpiRef.get) 1
    r.log.modify (·.push s!"live frame {w * 100 / d} {h * 100 / d}")

/-- Return the log and clear it. -/
def take (r : Rec) : IO (Array String) := r.log.modifyGet fun l => (l, #[])

end IdeilGui.Stub
