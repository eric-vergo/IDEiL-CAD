/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Backend
import Ideil.Rt.TestHooks
import Ideil.Core.PathFill
import Ideil.UI.PxFrame
import IdeilGui.MaskStore
import IdeilGui.FileIconStore

/-!
# A screen as backend calls

How a frame gets to the backend. `Screen.diff` (shared with the `Ansi.frame` of the terminal) gives
the changed runs of each row. Each run is split at style changes, so one `drawRun` call covers a
maximal stretch of equal style. A run with `eol` (clear to end of line) is followed by a blank run
up to the right edge.

In a diff, `plan` also paints again the unchanged cell on each side of a changed run. This is the
left cell, and the right cell when the run does not clear to the end of the line. The reason is
that the ink of a glyph can go past its cell (`●`, wide symbols), and the old sliver must go.

The stored layers (decorations, images, pixel chrome, tiles) are sent fully, a clear and then each
item. This occurs only when they are different from those of the previous frame. On a repaint they
are always sent, and the tiles are sent when there are any. `plan` is pure, so the stub tests fix
the calls. `frame` makes them, after it fills the masks of the formulas of the frame that the
backend does not hold (`fillMasks`). A frame that sends its chrome notes what the op store holds
and dropped (`noteStore`). This gives the `store` of the probe, and a count over the run. The stub
suite makes sure that this count stays 0.

The masks of a frame have a bound for any formulas:

* a mask over `Ideil.UI.TexMath.maskMaxPx` is never filled;
* a frame takes at most half the mask store (`frameMaskBytes`, `frameMasks`);
* a frame fills at most `fillFramePx` pixels itself;
* a frame leaves a mask over `fillSyncPx` to a background task (at most `fillTasksMax` at the same
  time).

A mask that is not filled yet draws nothing, but the glyphs and rules of the formula are drawn. Then
`frame` answers that a different frame is wanted. -/

namespace IdeilGui

open Ideil.Term

/-- One backend draw call. -/
inductive Op where
  /-- Draw `text` from cell (`col`, `row`) in `style` (`Backend.drawRun`). -/
  | run (col row : Nat) (text : String) (style : Style)
  /-- The text cursor at a cell. -/
  | cursor (col row : Nat)
  /-- Forget the stored decorations (always followed by the frame's `deco`s). -/
  | decoClear
  /-- Store one decoration. -/
  | deco (d : Deco)
  /-- Forget the stored images (always followed by the frame's `image`s). -/
  | imageClear
  /-- Store one image. -/
  | image (d : ImageDraw)
  /-- Forget the stored chrome ops (always followed by the frame's `chrome`s). -/
  | chromeClear
  /-- Store one chrome op. -/
  | chrome (c : ChromeOp)
  /-- The canvas tiles (sent when they change). -/
  | tiles (ts : Array Nat)
  /-- The cursor at a window point. -/
  | cursorPt (x y : Nat)
deriving Repr, BEq, Inhabited

/-- Splits a run of cells that starts at `col` into pieces of the same style. A wide glyph gets its
own pieces: first the blank continuation cell (`col + 1`), then the 1-codepoint glyph run. Thus the
backend paints the background of the continuation before the glyph that goes over it. Else
continuation cells are skipped. -/
def splitRun (row col : Nat) (cells : Array Cell) : Array Op := Id.run do
  let mut out : Array Op := #[]
  let mut i := 0
  while i < cells.size do
    let cell := cells[i]!
    let st := cell.style
    if cell.cont then
      -- a stray continuation (its glyph is outside the run): paint it blank
      out := out.push (.run (col + i) row " " st)
      i := i + 1
    else if charWidth cell.ch == 2 then
      let contSt := match cells[i + 1]? with
        | some c => if c.cont then c.style else st
        | none => st
      out := out.push (.run (col + i + 1) row " " contSt)
      out := out.push (.run (col + i) row (String.singleton cell.ch) st)
      i := i + (if (cells[i + 1]?.map (·.cont)).getD false then 2 else 1)
    else
      let mut j := i
      let mut text := ""
      while j < cells.size && cells[j]!.style == st && !cells[j]!.cont &&
          charWidth cells[j]!.ch != 2 do
        text := text.push cells[j]!.ch
        j := j + 1
      out := out.push (.run (col + i) row text st)
      i := j
  return out

/-- The draw calls that change `prev` into `scr` (`none`: paint everything again). -/
def plan (prev : Option Screen) (scr : Screen) : Array Op := Id.run do
  let ups := match prev with
    | some p => Screen.diff p scr
    | none => Screen.full scr
  let mut out : Array Op := #[]
  for u in ups do
    match u with
    | .run row col cells eol =>
      -- The old glyph's ink may also have reached the left neighbour (a `●`
      -- is wider than its cell): repaint that unchanged cell first
      if prev.isSome && col > 0 && !(scr.get row (col - 1)).cont &&
          charWidth (scr.get row (col - 1)).ch != 2 then
        out := out ++ splitRun row (col - 1) #[scr.get row (col - 1)]
      out := out ++ splitRun row col cells
      let endCol := col + cells.size
      if eol && endCol < scr.cols then
        out :=
          out.push (.run endCol row (String.ofList (List.replicate (scr.cols - endCol) ' ')) {})
      -- A glyph's ink can overhang into the cell on its right (`●`, wide symbols); when a cell
      -- is repainted, repaint its unchanged right neighbour too, so the old glyph's sliver goes
      -- (only in a diff: a full repaint covers every cell anyway)
      else if prev.isSome && endCol < scr.cols && !(scr.get row endCol).cont then
        out := out ++ splitRun row endCol #[scr.get row endCol]
  -- The cells outside the grid (`Screen.extra`), every frame, after the grid's; where the
  -- previous frame had others, the grid's own cells are painted back there first
  if let some p := prev then
    for (row, col, cells) in p.extra do
      if !scr.extra.any fun (r, c, cs) => r == row && c == col && cs.size == cells.size then
        out := out ++ splitRun row col ((scr.cells.getD row #[]).extract col (col + cells.size))
  for (row, col, cells) in scr.extra do out := out ++ splitRun row col cells
  -- The backend keeps the decorations and replays them every frame; resend on change. A full
  -- repaint (`prev = none`: zoom, Ctrl-B's layout change, a lost canvas) always clears them,
  -- since the backend may still hold the previous frame's lines.
  if (match prev with | some p => p.decos != scr.decos | none => true) then
    out := out.push .decoClear
    for d in scr.decos do out := out.push (.deco d)
  -- images likewise (the backend keeps and replays them)
  if (match prev with | some p => p.images != scr.images | none => true) then
    out := out.push .imageClear
    for d in scr.images do out := out.push (.image d)
  -- the pixel chrome likewise
  if (match prev with | some p => p.chrome != scr.chrome | none => true) then
    out := out.push .chromeClear
    for c in scr.chrome do out := out.push (.chrome c)
  -- the tiles likewise
  if (match prev with | some p => p.tiles != scr.tiles | none => !scr.tiles.isEmpty) then
    out := out.push (.tiles scr.tiles)
  match scr.cursorPt with
  | some (x, y) => out := out.push (.cursorPt x y)
  | none =>
    if let some (r, c) := scr.cursor then
      out := out.push (.cursor c r)
  return out

/-- True if `scr` draws what `p` drew. That is, these are the same: cells, cells outside the grid,
decorations, images, chrome, tiles, caret and web views. The number of formulas is also the same
(the masks of a formula follow its cells). This is not a cost of each frame. The loop asks only for
a frame that background work alone asked for. -/
def sameScreen (p scr : Screen) : Bool :=
  (Screen.diff p scr).isEmpty && p.extra == scr.extra && p.decos == scr.decos &&
    p.images == scr.images && p.chrome == scr.chrome && p.tiles == scr.tiles &&
    p.cursor == scr.cursor && p.cursorPt == scr.cursorPt && p.webs == scr.webs &&
    p.formulas.size == scr.formulas.size

/-- One chrome op that is not a `shift`, as backend calls, with its color resolved by the backend.
-/
def drawOp (b : Backend) : ChromeOp → IO Unit
  | .rect x y w h col r a => do
    let c ← b.resolveColor col a false
    if r == 0 then b.drawRectPx x y w h c else b.drawRoundRectPx x y w h r c
  | .stroke x y w h col t r a => do b.strokeRectPx x y w h r t (← b.resolveColor col a false)
  | .line x0 y0 x1 y1 col t a => do b.drawLinePx x0 y0 x1 y1 t (← b.resolveColor col a false)
  | .text x y t size col wt a => do  -- markers for bidirectional and invisible characters
    b.drawUiText x y (Ideil.Term.Screen.safeText t) size (← b.resolveColor col a true) wt
  | .icon cp x y size col a => do b.drawIcon cp x y size (← b.resolveColor col a true)
  | .clip x y w h => b.clipPx x y w h
  | .unclip => b.unclipPx
  | .tiles => b.chromeTilesMark
  | .shadow x y w h col r blur a => do b.shadowPx x y w h r blur (← b.resolveColor col a false)
  | .image p x y w h => b.drawImagePx p x y w h
  | .seg x0 y0 x1 y1 col t a => do
    b.drawSegSub x0 y0 x1 y1 t (← b.resolveColor col a false)
  | .rule x y w h col a => do b.drawRuleSub x y w h (← b.resolveColor col a false)
  | .glyph x y ch face size col m a => do
    b.drawGlyphSub x y ch face size m (← b.resolveColor col a true)
  | .tile c r cs rs x y => b.drawTileSub c r cs rs x y
  | .bitmap k x y _ _ col a => do b.drawBitmapSub k x y (← b.resolveColor col a true)
  | .shift .. => pure ()

/-- One chrome op as backend calls. First its sub-point coordinates are brought to where the signed
32-bit words of the back end hold them (`ChromeOp.fitSub`). An op past them draws nothing anywhere,
and is dropped. A `shift` of a whole-point drawing op becomes `shiftPx` before it. Any other op
under a `shift` is moved in its own fields (`ChromeOp.translateSub`, then `fitSub` again). It is
dropped when that puts it fully outside the window. -/
def drawChrome (b : Backend) (op : ChromeOp) : IO Unit :=
  match ChromeOp.fitSub op with
  | none => pure ()
  | some op =>
  match ChromeOp.unshift op with
  | (0, 0, o) => drawOp b o
  | (dx, dy, o) =>
    if o.wholePt then do b.shiftPx dx dy; drawOp b o
    else ((ChromeOp.translateSub dx dy o).bind ChromeOp.fitSub).forM (drawOp b)

/-- A sample of the sub-point ops at half points, in the empty lower part of the editor of a
1440 × 900 point window. It has these items:

* rules one and three device pixels thick at 2x;
* glyphs of the UI font (one mirrored), of the editor font and of the Codicons;
* a text and a rounded rectangle under a `shift`;
* a block of the canvas under a clip.

The test hook `guiSubptSample` (`IDEIL_GUI_SUBPT_SAMPLE=1`, test build only) adds it to the chrome
of each frame (the sub-point golden, `tests/gui/golden_half_tile_mouse.txt`). -/
def subPointSample : Array ChromeOp :=
  let ink : Color := .rgb 255 200 40
  let (ui, ed, icons) := (ChromeOp.faceUi, ChromeOp.faceEditor, ChromeOp.faceIcons)
  #[.rule 90050 70050 5000 30 ink, .rule 90050 70450 5000 125 ink,
    .glyph 90050 73050 'A' ui 2400 ink, .glyph 96050 73050 'R' ui 2400 ink true,
    .glyph 97050 73050 'x' ed 1300 ink, .glyph 98550 73050 '\uEA60' icons 1600 ink,
    .shift 50 50 (.text 900 740 "shifted" 13 ink), .shift 50 (-50) (.rect 1000 700 40 20 ink 4),
    .clip 1050 700 60 40, .tile 0 0 8 2 105050 70050, .unclip]

/-- The test hook `guiSubptSample`, read one time. It is `none` before the first frame, because the
test build installs its hook table in `main`, after the modules are initialized. -/
initialize subPointSampleRef : IO.Ref (Option Bool) ← IO.mkRef none

/-- True if the test hook `guiSubptSample` is `1` (`subPointSample`). It is read one time. -/
def subPointSampleOn : IO Bool := do
  if let some on ← subPointSampleRef.get then return on
  let on ← Ideil.Rt.TestHooks.flag .guiSubptSample
  subPointSampleRef.set (some on)
  return on

/-- `scr` with `subPointSample` after its chrome when `on`. -/
def withSample (on : Bool) (scr : Screen) : Screen :=
  if on then { scr with chrome := scr.chrome ++ subPointSample } else scr

/-- The most pixels of masks a frame fills itself (a first mask always). -/
def fillFramePx : Nat := 262144

/-- The largest mask that a frame fills itself, in pixels. A background task fills a larger one
(`maskTasks`), and the first frame after the task ends draws it. -/
def fillSyncPx : Nat := 65536

/-- The most background fills at the same time. -/
def fillTasksMax : Nat := 2

/-- The most bytes of masks that one frame draws: half the mask store. Thus the puts of a frame
never evict a mask that it draws. They evict the least recently used masks, and the other half is
older. -/
def frameMaskBytes : Nat := MaskStore.capBytes / 2

/-- The most masks one frame draws: half the mask store's entries (as `frameMaskBytes`). -/
def frameMasks : Nat := MaskStore.entries / 2

/-- The masks that the last frame drew, and the counts of the store after it (`Backend.memStats`:
entries, bytes, evictions, refusals). Those masks are still stored when the counts are unchanged:
no eviction, and the same store. A backend made later in the process starts with different
counts. -/
initialize masksShown : IO.Ref (Std.HashSet String × (Nat × Nat × Nat × Nat)) ←
  IO.mkRef ({}, (0, 0, 0, 0))

/-- The masks that background tasks fill now: key ↦ the width, height and backing scale of the mask.
Each also has the task that fills it (`none` when its path does not parse). -/
initialize maskTasks : IO.Ref (Std.HashMap String (Nat × Nat × Nat × Task (Option ByteArray))) ←
  IO.mkRef {}

/-- Mask `m` filled (`Ideil.Core.PathFill.fill`), as RGBA pixels. The result is `none` when its view
box or path does not parse. -/
def fillMask (m : MaskSpec) : Option ByteArray := do
  let (minX, minY, vbW, vbH) ← Ideil.Core.PathFill.parseViewBox m.viewBox
  let v : Ideil.Core.PathFill.Viewport :=
    { minX, minY, vbW, vbH, x := m.vx, y := m.vy, w := m.vw, h := m.vh, aspect := m.aspect,
      mirror := m.mirror }
  Ideil.Core.PathFill.fill m.data v m.w m.h

/-- The masks of the formulas of `scr` (`MaskSpec`) that the backend possibly does not hold, filled
and stored (`Backend.memPut`). These rules apply:

* only the first `frameMasks` of them in `frameMaskBytes`, each at most `Ideil.UI.TexMath.maskMaxPx`
  (`TexMath.fillable`), and a larger one is not filled;
* a mask that the last frame drew counts as stored when the counts of the store are as that frame
  left them (`masksShown`);
* the frame fills a mask that the backend does not have, if the mask is at most `fillSyncPx` pixels
  and the frame filled under `fillFramePx`. Else a background task fills it, and the first frame
  after the task ends stores it.
* a path that does not parse stores nothing, and its op draws nothing.

The result is `true` when a mask of the frame is not stored yet, so a different frame is wanted. -/
def fillMasks (b : Backend) (scr : Screen) : IO Bool := do
  let (shown, st0) ← masksShown.get
  let tasks ← maskTasks.get
  -- the frame's masks, each once, within its share of the store
  let mut want : Array MaskSpec := #[]
  let mut keys : Std.HashSet String := {}
  let mut bytes := 0
  for d in scr.formulas do
    for m in d.masks do
      if keys.contains m.key || !Ideil.UI.TexMath.fillable m then continue
      let n := m.w * m.h * 4
      if want.size ≥ frameMasks || bytes + n > frameMaskBytes then continue
      keys := keys.insert m.key
      want := want.push m
      bytes := bytes + n
  if want.isEmpty && tasks.isEmpty then
    if !shown.isEmpty then masksShown.set ({}, st0)
    return false
  -- the background fills that ended: stored when the frame draws them
  let mut tasks := tasks
  let mut put := false
  for (k, (w, h, dpi, t)) in tasks.toArray do
    if ← IO.hasFinished t then
      tasks := tasks.erase k
      if keys.contains k then
        if let some px := t.get then
          b.memPut k px w h dpi
          put := true
  -- the last frame's masks are still stored while the store's counts are as that frame left them
  let st ← b.memStats
  MaskStore.last.set st
  let shown := if st == st0 then shown else {}
  let mut spent := 0
  let mut later : Std.HashSet String := {}
  for m in want do
    if shown.contains m.key then continue
    if tasks.contains m.key then
      later := later.insert m.key
      continue
    if ← b.memHas m.key then continue
    let px := m.w * m.h
    if px ≤ fillSyncPx then
      if spent > 0 && spent + px > fillFramePx then
        later := later.insert m.key
        continue
      spent := spent + px
      if let some p := fillMask m then
        b.memPut m.key p m.w m.h m.dpi
        put := true
    else
      if tasks.size < fillTasksMax then
        tasks := tasks.insert m.key
          (m.w, m.h, m.dpi, Task.spawn (prio := .dedicated) fun _ => fillMask m)
      later := later.insert m.key
  maskTasks.set tasks
  let st ← if put then do
      let st ← b.memStats
      MaskStore.last.set st
      pure st
    else pure st
  masksShown.set (keys.filter (!later.contains ·), st)
  return !later.isEmpty

/-- Waits for every background mask fill to end (a test's next frame then stores them). -/
def waitMaskTasks : IO Unit := do
  for (_, (_, _, _, t)) in (← maskTasks.get).toArray do
    let _ ← IO.wait t

/-- The pool bytes that `ops` take in the op store. Each text, image or mask op copies a string
there (a text as `drawOp` sends it), with its terminating zero. -/
def poolUse (ops : Array ChromeOp) : Nat :=
  ops.foldl (init := 0) fun n op =>
    match (ChromeOp.unshift op).2.2 with
    | .text _ _ t .. => n + (Ideil.Term.Screen.safeText t).utf8ByteSize + 1
    | .image path .. => n + path.utf8ByteSize + 1
    | .bitmap key .. => n + key.utf8ByteSize + 1
    | _ => n

/-- The op store after the last frame that sent its chrome: entries, pool bytes, ops dropped. -/
initialize storeLast : IO.Ref (Nat × Nat × Nat) ← IO.mkRef (0, 0, 0)

/-- The ops dropped from the op store over the whole run (the stub suite fails unless it is 0). -/
initialize storeDropped : IO.Ref Nat ← IO.mkRef 0

/-- After the chrome of `scr` was sent: the entries, pool bytes and dropped ops of the store, as the
backend reports them (`Backend.chromeStats`). Else they are as a store of
`Ideil.UI.PxFrame.opMax` entries and `poolMax` bytes holds them. They are kept in `storeLast`, and
the dropped ones are added to `storeDropped`. -/
def noteStore (b : Backend) (scr : Screen) : IO Unit := do
  let use := Ideil.UI.PxFrame.storeUse scr.chrome
  let bytes := poolUse scr.chrome
  let (n, pb, dropC) ← b.chromeStats
  -- what a store of the C sizes drops: the entries past its last, all of them past the pool's
  let over := if bytes > Ideil.UI.PxFrame.poolMax then use
    else use - min use Ideil.UI.PxFrame.opMax
  let dropped := max dropC over
  storeLast.set (if n == 0 && pb == 0 then (use, bytes, dropped) else (n, pb, dropped))
  if dropped > 0 then storeDropped.modify (· + dropped)

/-- Draw one frame of `scr` on `b`, given the frame presented last. `live` ends it
with `drawOnly` (a frame drawn from inside a window resize: no pace wait) instead of `endFrame`.
`true` when a mask of the frame is not filled yet (`fillMasks`): another frame is wanted. -/
def frame (b : Backend) (prev : Option Screen) (scr : Screen) (live : Bool := false) : IO Bool := do
  let on ← subPointSampleOn
  let (prev, scr) := (prev.map (withSample on), withSample on scr)
  let later ← fillMasks b scr
  FileIconStore.ensure b
  let lost ← b.beginFrame
  -- a repaint without decorations still has to drop the ones the backend keeps
  if lost && scr.decos.isEmpty && prev.any (!·.decos.isEmpty) then b.decoClear
  if lost && scr.images.isEmpty && prev.any (!·.images.isEmpty) then b.imageClear
  if lost && scr.chrome.isEmpty && prev.any (!·.chrome.isEmpty) then b.chromeClear
  let ops := plan (if lost then none else prev) scr
  for op in ops do
    match op with
    | .run c r t st => b.drawRun c r t st
    | .cursor c r => b.drawCursor c r
    | .decoClear => b.decoClear
    | .deco d => b.drawDeco d
    | .imageClear => b.imageClear
    | .image d => b.drawImage d
    | .chromeClear => b.chromeClear
    | .chrome c => drawChrome b c
    | .tiles ts => b.setTiles ts
    | .cursorPt x y => b.drawCursorPt x y
  if ops.any (· matches .chromeClear) then noteStore b scr
  if live then b.drawOnly else b.endFrame
  return later

end IdeilGui
