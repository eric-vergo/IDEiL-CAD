/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.ThemeEditor.Import
import Ideil.UI.RowScroll

/-!
# The theme designer's keys and mouse

Keys when the designer has the focus (before the key map, which never sees them):

- `1`–`9`, `[` `]`: pages. `↑` `↓`: rows of the page. `Enter` opens the card of the selection, and a
  second `Enter` opens the color picker on it. `Esc` stops the steps, closes the card, else closes
  the tab;
- `v`: hides the list column (wide), or swaps the list for the preview (narrow);
- `t` / `T`: step through the regions of the preview in the order of reading, and the probe line
  follows. `Enter` selects the region that the step reached. `b`: the background of the probed
  element instead of its foreground (or the other channel of the selected slot);
- `r` resets the slot to its rule, and `p` pins or unpins it. `l` links it to the value that it
  follows (or unlinks it), and `g` goes to that value ("go to source");
- `f` fixes the worst failing pair of the selected value. It changes only the lightness, never a
  pin, and uses the other side of the surface when its own side cannot reach the target. `a` fixes
  each failing pair on the page in the same way;
- `z` / `Z` undo / redo, `s` / `S` next / previous scene, `Ctrl-S` save;
- `c`: the color-blindness view, which IDEiL does not have yet;
- `m`: the Mode switch. The other mode is shown and edited, live (generated from this mode the first
  time). `o` generates the other mode again from this mode. `M` follows the macOS appearance with
  this pair, or stops. `P` is the Pair view, the scene in the two modes side by side;
- `i` / `u` toggle italic / underline, and `d` / `D` set the foreground / background to the default
  color.

A mouse press does these actions:

* on a toolbar button, it runs it;
* on a page pill, it shows the page;
* on a row, it selects it (two presses open its card);
* on the preview, it selects what paints the element there (two presses open its card);
* on a seed chip, it selects the seed;
* on one of the controls of the card, it runs it (and its close button closes the card);
* in the GUI, on one of the OKLCH strips of the card, it sets that component of the color, and its
  `◂ ▸` nudge it.

In the color picker, a press acts there, and outside it a press closes it. Pointer motion over the
preview moves the probe line to the element under it. The wheel scrolls the list and turns the
values of the picker.

Each message of the designer goes to its hint row. It raises no toast.
-/

namespace Ideil.UI

namespace ThemeEditor

open Ideil.Core Ideil.Term ThemePreview ThemeRules

/-- A `boxW`-wide box that hangs from row `ay` (column `ax`) of the area `a`, below or above the row
(`Hover.place`). It is the full box when 14 rows are free there, else the compact box. When not even
that fits, it is in the area over the row, cut to the area. -/
def placeBox (a : Rect) (ax ay : Nat) : Rect :=
  if a.isEmpty || ay < a.y || ay ≥ a.y + a.h then {} else
  let below := a.y + a.h - (ay + 1)
  let above := ay - a.y
  let free := max below above
  let h := if free ≥ ColorPicker.boxH then ColorPicker.boxH else ColorPicker.compactH
  if free ≥ h then Hover.place a ax ay ColorPicker.boxW h else
  let w := min ColorPicker.boxW a.w
  let x := min (max ax a.x) (a.x + a.w - w)
  let h := min h a.h
  let y := if above ≥ below then a.y else a.y + a.h - h
  ⟨x, y, w, h⟩

/-- The box of the open picker: in the list column (and its divider), over the full height of the
designer, hanging from the selected row. -/
def pickerRect (s : State) (l : Layout) : Option Rect :=
  if s.cur.kind != .themeEditor then none else
  s.cur.themeEd.picker.map fun _ =>
    let rg := s.themeRegions l
    let a := rg.area
    let x := if rg.list.isEmpty then a.x else rg.list.x
    let col : Rect := ⟨x, a.y, min a.w (max rg.list.w (listCols + 1)), a.h⟩
    let y := (selRowY? s rg).getD col.y
    placeBox col col.x y

end ThemeEditor

namespace State

open Ideil.Core Ideil.Term ThemeEditor ThemeRules
open ThemePreview (Selection paintSlot? failing)

/-- The selected slot (a seed's anchor slot). -/
def selectedSlot (s : State) : ThemeSlot := s.cur.themeEd.sel.slotOf

/-- Selects slot `sl` (the cursor line of the buffer). -/
def selectSlotOf (s : State) (sl : ThemeSlot) : State :=
  let i := (ThemeSlot.all.findIdx? (· == sl)).getD 0
  (s.setBuf (s.buf.setCursor ⟨i, 0⟩)).setAnchor none

/-- Selects `sel`. Its page is shown, the view of the wheel is dropped, and the cursor of the buffer
follows. -/
def select (s : State) (sel : Selection) : State :=
  let te := s.cur.themeEd
  let page := pageOf sel
  let s := s.setThemeEd
    { te with sel, page, wheelTop? := none, cardOpen := te.cardOpen && page == te.page }
  s.selectSlotOf sel.slotOf

/-- `Enter` on the Check page: the selected failure's ink on its page, with its card. -/
def showFailureValue (s : State) : State :=
  match failureAt? s.cur.themeEd s.cur.themeEd.checkSel with
  | some (f, _, _) =>
    match f.ink? with
    | some (k, inkBg) =>
      let s := s.select (.slot k (if inkBg then .bg else .fg))
      s.setThemeEd { s.cur.themeEd with cardOpen := true, hint := s!"{f.inkName}: its value" }
    | none => s.hintMsg s!"{f.inkName}: no slot holds this colour"
  | none => s

/-- A press on Check page row `row?` at column `dx` of the list column (`w` wide). The lines of a
failure select it (two presses show its value), its `[Fix]` button fixes it, and a control runs. -/
def checkPress (s : State) (row? : Option Row) (dx w clicks : Nat) : State × Array Cmd :=
  match row? with
  | some (.check i) =>
    let s := s.selectCheck i
    if clicks ≥ 2 then (s.showFailureValue, #[]) else (s, #[])
  | some (.checkOn i) =>
    let (bw, bx) := fixButton w
    if bx ≤ dx && dx < bx + bw && fixable s.cur.themeEd i then s.fixCheck i
    else
      let s := s.selectCheck i
      if clicks ≥ 2 then (s.showFailureValue, #[]) else (s, #[])
  | some .controls =>
    match (controls s.cur.themeEd).find? fun (x, l, _) => x ≤ dx && dx < x + l.length with
    | some (_, _, .depth) => (s.stepDepth, #[])
    | some (_, _, .fixAll) => s.fixAll
    | some (_, _, .fit) => s.fitToTheme
    | none => (s, #[])
  | _ => (s, #[])

/-- The first row of page `tb` the filter keeps that holds a selection. -/
def firstKept? (te : ThemeEditorState) (tb : ThemeSlot.Tab) : Option Selection :=
  (selectableIn te tb)[0]? >>= fun i => (pageRows te tb)[i]? >>= Row.sel?

/-- Shows page `tb`, and selects its first row (of those that the filter keeps) unless the selection
is on it and shown. -/
def showPage (s : State) (tb : ThemeSlot.Tab) : State :=
  let te := s.cur.themeEd
  let s := s.setThemeEd { te with page := tb, cardOpen := false, wheelTop? := none, hint := "" }
  let te := s.cur.themeEd
  if tb == .check then s.setThemeEd { te with checkSel := 0 } else
  if pageOf te.sel == tb && (selRow? te tb).isSome then s else
  match firstKept? te tb with
  | some sel => s.select sel
  | none => s

/-- Moves the selection by `d` selectable rows on the page (of those that the filter keeps). From a
selection that the filter hides, it moves to the first row down, or to the last row up. -/
def moveRow (s : State) (d : Int) : State :=
  let te := s.cur.themeEd
  if te.page == .check then s.moveCheck d else
  let idx := selectableIn te te.page
  if idx.isEmpty then s else
  let n := Int.ofNat idx.size
  let j := match (selRow? te te.page).bind fun r => idx.findIdx? (· == r) with
    | some cur => (max 0 (min (n - 1) (Int.ofNat cur + d))).toNat
    | none => if d > 0 then 0 else idx.size - 1
  match (pageRows te te.page)[idx[j]!]? >>= Row.sel? with
  | some sel =>
    let s := s.select sel
    s.setThemeEd { s.cur.themeEd with step? := none, probe? := none, hint := "" }
  | none => s

/-- Steps `d` regions through the visible scene, and the probe line follows. -/
def stepPreview (s : State) (d : Int) : State :=
  let te := s.cur.themeEd
  match te.preview with
  | none => s.hintMsg "The preview is not shown (v shows it)"
  | some c =>
    if c.frame.cols == 0 then s.hintMsg "The preview is not shown (v shows it)" else
    let steps := c.map.steps
    if steps.isEmpty then s.hintMsg "Nothing to step through" else
    let n := steps.size
    let i := match te.step? with
      | none => if d ≥ 0 then 0 else n - 1
      | some i => ((Int.ofNat i + d) % Int.ofNat n).toNat
    let (b, _) := steps[i]!
    s.setThemeEd { te with step? := some i, probe? := some (b.x, b.y), probeBg := false,
                           hint := s!"Region {i + 1} of {n}" }

/-- Selects what paints scene cell (`x`, `y`) of the preview (`bgSide`: its background). When the
map job decodes the map of the preview, the press is kept and made when the map arrives
(`pickPending`). -/
def selectAtCell (s : State) (x y : Nat) (bgSide : Bool := false) : State :=
  let te := s.cur.themeEd
  let s := s.setThemeEd { te with probe? := some (x, y), probeBg := bgSide, step? := none,
                                  pickWant? := none }
  match markAt? s x y with
  | none =>
    if (cache? s).any (·.mapPending) then
      s.setThemeEd { s.cur.themeEd with pickWant? := some (x, y, bgSide) } else s
  | some mark =>
    match pick? mark bgSide with
    | some sel =>
      let s := s.select sel
      s.hintMsg s!"{sel.name} — from the preview"
    | none => s.hintMsg s!"{probeText s x y}: not part of the theme"

/-- The press on the preview that was kept when its map was in the decode. It is made now, because
the map arrived (`AppMsg.themeMap`). Nothing occurs when the map is still pending. -/
def pickPending (s : State) : State :=
  match s.cur.themeEd.pickWant? with
  | some (x, y, b) =>
    if s.cur.kind != .themeEditor || (cache? s).any (·.mapPending) then s else
    s.selectAtCell x y b
  | none => s

/-- The value that the selection follows: the value drawn where the probed element is drawn in its
color. Else it is the link of the recipe or of the rule, else the color of the editor for a default
color.
-/
def sourceOfSel? (s : State) : Option Selection :=
  let te := s.cur.themeEd
  match te.sel with
  | .seed _ => none
  | .slot k ch =>
    let fromProbe : Option Selection := do
      let (x, y) ← te.probe?
      let mark ← markAt? s x y
      let p := if te.probeBg || mark.fg?.isNone then mark.bg else mark.fg?.getD mark.bg
      if paintSlot? p != some (k, ch) then none
      let (k', ch') ← drawnSlot? p.drawn
      if k' == k && ch' == ch then none
      some (.slot k' ch')
    let fromRecipe : Option Selection :=
      te.recipe?.bind fun r => (r.follows k).head?.map fun t => .slot t ch
    let st := s.themeSpec.get k
    let v := if ch == .fg then st.fg else st.bg
    let fromDefault : Option Selection :=
      if v == .default && k != .editor then some (.slot .editor ch) else none
    fromProbe <|> fromRecipe <|> fromDefault

/-- `g`: select the value the selection follows. -/
def goSource (s : State) : State :=
  match s.sourceOfSel? with
  | some sel =>
    let name := s.cur.themeEd.sel.name
    (s.select sel).hintMsg s!"{name} follows {sel.name}"
  | none => s.hintMsg s!"{s.cur.themeEd.sel.name} does not follow another value"

/-- `r`: reset the selected slot to its rule. -/
def resetSel (s : State) : State × Array Cmd :=
  match s.cur.themeEd.sel with
  | .seed _ => (s.hintMsg "r resets a slot to its rule; a seed has no rule", #[])
  | .slot k _ =>
    match s.recipeNow? with
    | none => (s.queueEdit (.reset k) s!"{k.key}: reset", #[])
    | some r =>
      let (s, c) := s.applyEdit r (.reset k)
      (s.hintMsg s!"{k.key}: reset to its rule ({sourceOf s k})", c)

/-- `p`: pins the selected slot, or unpins it. -/
def pinSel (s : State) : State × Array Cmd :=
  match s.cur.themeEd.sel with
  | .seed _ => (s.hintMsg "p pins a slot", #[])
  | .slot k _ =>
    match s.recipeNow? with
    | none => (s.queueEdit (.togglePin k) s!"{k.key}: pin", #[])
    | some r =>
      let pinned := r.isPinned k
      let (s, c) := s.applyEdit r (.togglePin k)
      (s.hintMsg s!"{k.key}: {if pinned then "unpinned" else "pinned (Fix never moves it)"}", c)

/-- `l`: link the selected slot to the value it follows, or unlink it. -/
def linkSel (s : State) : State × Array Cmd :=
  match s.cur.themeEd.sel with
  | .seed _ => (s.hintMsg "l links a slot", #[])
  | .slot k _ =>
    let to? := s.sourceOfSel?.map (·.slotOf)
    match s.recipeNow? with
    | none => (s.queueEdit (.toggleLink k to?) s!"{k.key}: link", #[])
    | some r =>
      match r.linkOf? k with
      | some t =>
        let (s, c) := s.applyEdit r (.toggleLink k none)
        (s.hintMsg s!"{k.key}: no longer linked to {t.key}", c)
      | none =>
        match to? with
        | some t =>
          if (r.link? k t).isNone then
            (s.hintMsg s!"{k.key}: a link to {t.key} would make a cycle", #[]) else
          let (s, c) := s.applyEdit r (.toggleLink k (some t))
          (s.hintMsg s!"{k.key}: linked to {t.key}", c)
        | none => (s.hintMsg s!"{k.key} follows no other value to link to", #[])

/-- `f`: on the Check page, fixes the selected failure. On other pages, fixes the worst failure of
the selected value (`fixFailure`). It changes only the lightness of the ink, on the channel that is
really drawn, never a pin. -/
def fixSel (s : State) : State × Array Cmd :=
  if s.cur.themeEd.page == .check then s.fixCheck s.cur.themeEd.checkSel else s.fixSelected

/-- `a`: fix every failure on the page (`fixAll`). -/
def fixPage (s : State) : State × Array Cmd := s.fixAll

/-- Shows the scene `d` steps on from the shown scene. -/
def stepScene (s : State) (d : Int) : State :=
  let te := s.cur.themeEd
  let ids := Scene.Id.all
  let i := (ids.findIdx? (· == te.scene)).getD 0
  let j := ((Int.ofNat i + d) % Int.ofNat ids.size).toNat
  let sc := ids.getD j .workbench
  s.setThemeEd { te with scene := sc, probe? := none, step? := none,
                         hint := s!"Scene {j + 1} of {ids.size}: {sc.key}" }

/-- `b`: the probed element's other side, or the selected slot's other channel. -/
def toggleSide (s : State) : State :=
  let te := s.cur.themeEd
  match te.probe? with
  | some (x, y) => s.selectAtCell x y (!te.probeBg)
  | none =>
    match te.sel with
    | .slot k ch =>
      let ch' := if ch == .fg then Paint.Channel.bg else .fg
      if (ch' == .fg && !k.paints.usesFg) then s.hintMsg s!"{k.key} draws no foreground" else
      s.select (.slot k ch')
    | .seed _ => s

/-- Opens the picker on the selection (`f`: which color of a slot). -/
def openPicker (s : State) (f : PickField) : State × Array Cmd :=
  let te := s.cur.themeEd
  let s := s.setThemeEd { te with wheelTop? := none, step? := none }
  let te := s.cur.themeEd
  let snap := s.themeSnap
  let p := match te.sel with
    | .seed sd =>
      let rgb := ((s.seedRgb? sd).map fun c => (c.r.toNat, c.g.toNat, c.b.toNat)).getD (0, 0, 0)
      let sl := sd.anchor.1
      { Picker.ofColor sl .fg { fg := ColorPicker.colorOf rgb } rgb with
          label := s!"{sd.label} seed" }
    | .slot sl _ =>
      -- a background-only slot has no foreground to pick
      let f := if sl.bgOnly then .bg else f
      let dflt := match f with
        | .fg => ColorPicker.rgbOfColor s.theme.editor.fg (212, 212, 212)
        | .bg => ColorPicker.rgbOfColor s.theme.editor.bg (30, 30, 30)
      Picker.ofColor sl f (s.themeSpec.get sl) dflt
  -- a seed's picker is named after the seed, not the slot it is read from
  let name := if p.label.isEmpty then p.slot.key else p.label
  (s.setThemeEd { te with picker := some p, specAtOpen? := some s.themeSpec,
                          undo := te.undo.push snap, redo := #[],
                          hint := s!"{name}: pick a colour (Tab next field, Enter applies, \
                            Esc restores)" }, #[])

/-- Applies one picker step: the color, live. When the picker closes with the theme as it was, the
name and history of the theme go back as they were. -/
def pickerStep (s : State) (st : Picker.Step) (dragging : Bool := false) : State × Array Cmd :=
  let te := s.cur.themeEd
  let sel := te.sel
  let sl := (te.picker.map (·.slot)).getD s.selectedSlot
  let name := match te.picker with
    | some p => if p.label.isEmpty then sl.key else p.label
    | none => sl.key
  -- the colour first, while the picker is open (its edits share the entry it opened)
  let (s, c) := match st.style?, sel with
    | some style, .seed sd =>
      match ThemeRules.rgbOf? style.fg with
      | some rgb => s.setSeedColor sd rgb
      | none => (s, #[])
    | some style, _ => s.setSlotStyle sl style
    | none, _ => (s, #[])
  let s := s.setThemeEd
    { s.cur.themeEd with picker := st.picker?, flagsCol := st.flagsCol, dragging }
  if st.picker?.isSome then (s, c) else
  let te := s.cur.themeEd
  match te.specAtOpen? with
  | none => (s, c)
  | some sp0 =>
    let s := s.setThemeEd { te with specAtOpen? := none }
    -- unchanged: the same styles and the same design (a seed whose users are all pinned changes
    -- no style, but it is an edit)
    let design (r? : Option ThemeRecipe) :=
      r?.map fun r => { r with nameDark := "", nameLight := "" }
    if s.themeSpec.styles == sp0.styles && te.pending.isEmpty &&
        design te.recipe? == design (te.undo.back?.bind (·.recipe?)) then
      -- unchanged: the theme, its recipe and the history as before the picker opened
      match te.undo.back? with
      | some sn =>
        let s := s.restoreSnap sn
        let te := s.cur.themeEd
        (s.setThemeEd { te with undo := te.undo.pop, hint := s!"{name}: unchanged" },
          c.push .redraw)
      | none => (s, c)
    else (s.hintMsg "", c)

/-- Toggles flag `j` (the indices of `ColorPicker.flagOf`) of the selected slot, live. -/
def toggleSlotFlag (s : State) (j : Nat) : State × Array Cmd :=
  let sl := s.selectedSlot
  s.setSlotStyle sl (ColorPicker.toggleFlag (s.themeSpec.get sl) j)

/-- Opens the theme designer tab (or switches to it). -/
def openThemeEditor (s : State) : State × Array Cmd :=
  let (s, c0) := s.toGroupWith (·.kind == .themeEditor)  -- in the group that has it
  match s.docs.findIdx? (·.kind == .themeEditor) with
  | some i =>
    let (s, c) := s.switchTab i
    let s := { s with focus := .editor }
    (s.setThemeEd { s.cur.themeEd with wheelTop? := none }, c0 ++ c)
  | none =>
    let te : ThemeEditorState :=
      { atOpen? := some s.themeSnap, hint := "Color Theme: 1-9 pages, Enter a card, Esc closes" }
    let doc : EditorDoc :=
      { buf := Buffer.ofLines (ThemeSlot.all.map (·.key)),
        doc := { path := "<Color Theme>", displayName := "Color Theme" },
        readOnly := true, kind := .themeEditor, gitHunks := some #[], themeEd := te }
    let s := s.modifyDoc fun x => { x with undo := x.undo.breakGroup }
    let s := { s with docs := s.docs.push doc, active := s.docs.size, focus := .editor }
    (s.selectSlotOf (Selection.seed .background).slotOf, #[.docSwitched])

/-- The filter set to `q`, live. Each page lists the rows that it keeps (`pageRows`), and the pills
count them. The list goes back to the selection (or its top). A selection that the filter hides
moves to the first row that the filter keeps on the page (when it keeps one). Thus the keys act on a
row that the user sees. The probe line follows the selection. -/
def setFilter (s : State) (q : String) (typing : Bool) : State :=
  let te := s.cur.themeEd
  let s := s.setThemeEd
    { te with filter := q, filtering := typing, wheelTop? := none, cardOpen := false,
              hint := if q.isEmpty && !typing then "Filter cleared" else "" }
  let te := s.cur.themeEd
  if te.page == .check || (selRow? te te.page).isSome then s else
  match firstKept? te te.page with
  | some sel =>
    let s := s.select sel
    s.setThemeEd { s.cur.themeEd with step? := none, probe? := none }
  | none => s

/-- A key when the filter takes input: text is added, Backspace removes it, and Esc clears the
filter. Enter and the arrows end the input (the filter stays, and an arrow moves on the list). -/
def filterKey (s : State) (k : Key) (m : Mods) : State :=
  let te := s.cur.themeEd
  match k with
  | .char c => if m.ctrl || m.alt || c.toNat < 32 then s else s.setFilter (te.filter.push c) true
  | .paste t =>
    s.setFilter (te.filter ++ String.ofList (t.toList.filter fun c => c.toNat ≥ 32)) true
  | .backspace => s.setFilter (te.filter.dropEnd 1).toString true
  | .esc => s.setFilter "" false
  | .enter | .tab => s.setThemeEd { te with filtering := false }
  | .up | .down =>
    (s.setThemeEd { te with filtering := false }).moveRow (if k == .up then -1 else 1)
  | _ => s

/-- The keys of the theme designer (before the key map). `none` means not the designer, or a key
that it leaves to the usual handlers (Ctrl chords, function keys). -/
def themeEditorKey (s : State) (k : Key) (m : Mods) : Option (State × Array Cmd) :=
  if s.focus != .editor || s.cur.kind != .themeEditor || s.overlay.isSome || s.mode != .normal then
    none else
  let te := s.cur.themeEd
  match te.picker with
  | some p =>
    if k == .ctrl 's' then some s.saveThemeEd else
    (p.key te.flagsCol k m).map s.pickerStep
  | none =>
    -- an imported theme in the preview: Enter accepts, Esc cancels, viewing keys only
    if let some r := s.importKey? k m then some r else
    -- the filter takes the typed text (Ctrl-S still saves)
    if te.filtering && k != .ctrl 's' then some (s.filterKey k m, #[]) else
    let plain := !m.ctrl && !m.alt
    let s := s.setThemeEd { te with hint := "" }
    let te := s.cur.themeEd
    let pure' (s : State) : Option (State × Array Cmd) := some (s, #[])
    match k with
    | .ctrl 's' => some s.saveThemeEd
    | .esc =>
      if te.step?.isSome then pure' (s.setThemeEd { te with step? := none })
      else if te.cardOpen then pure' (s.setThemeEd { te with cardOpen := false })
      else if !te.filter.isEmpty then pure' (s.setFilter "" false)
      else some (s.closeTabNow s.active)
    | .enter =>
      match te.step?, te.probe? with
      | some _, some (x, y) =>
        let s := s.selectAtCell x y te.probeBg
        pure' (s.setThemeEd { s.cur.themeEd with step? := none })
      | _, _ =>
        if te.page == .check then pure' s.showFailureValue else
        if te.cardOpen then some (s.openPicker (match te.sel with
          | .slot _ .bg => .bg | _ => .fg))
        else pure' (s.setThemeEd { te with cardOpen := true })
    | .up | .down =>
      if m.ctrl || m.alt || m.shift then none else
      pure' (s.moveRow (if k == .up then -1 else 1))
    | .char c =>
      if !plain then none else
      if '1' ≤ c && c ≤ '9' then
        pure' (s.showPage (ThemeSlot.Tab.all.getD (c.toNat - '1'.toNat) .palette)) else
      match c with
      | '[' | ']' =>
        let n := ThemeSlot.Tab.all.size
        let i := pageIndex te.page
        pure' (s.showPage (ThemeSlot.Tab.all.getD ((i + (if c == ']' then 1 else n - 1)) % n)
          .palette))
      | 'v' =>
        let s := s.setThemeEd { te with swapped := !te.swapped, probe? := none, step? := none }
        pure' (s.hintMsg (if s.cur.themeEd.swapped then "v: the preview takes the list's place"
          else "v: the list is back"))
      | 't' => pure' (s.stepPreview 1)
      | 'T' => pure' (s.stepPreview (-1))
      | 'b' => pure' s.toggleSide
      | 'g' => pure' s.goSource
      | 'r' => some s.resetSel
      | 'p' => some s.pinSel
      | 'l' => some s.linkSel
      | 'f' => some s.fixSel
      | 'a' => some s.fixPage
      | 'z' => some s.undoTheme
      | 'Z' => some s.redoTheme
      | 's' => pure' (s.stepScene 1)
      | 'S' => pure' (s.stepScene (-1))
      | 'c' => pure' (s.hintMsg "c: the colour-blindness view is not available")
      | 'C' => some s.stepContrast
      | '/' => pure' (s.setFilter te.filter true)
      | 'q' => pure' s.stepDepth
      | 'F' => some s.fitToTheme
      | 'm' => some s.switchMode
      | 'M' => some s.toggleFollow
      | 'o' => some s.generateOther
      | 'P' => some s.togglePair
      | 'I' => some (s.importThemePick)
      | 'E' => some (s.exportThemePrompt)
      | 'i' => some (s.toggleSlotFlag 1)
      | 'u' => some (s.toggleSlotFlag 2)
      | 'd' | 'D' =>
        let sl := s.selectedSlot
        let st := s.themeSpec.get sl
        some (s.setSlotStyle sl (if c == 'd' then { st with fg := .default }
          else { st with bg := .default }))
      | _ => none
    | _ => none

/-- Sets OKLCH component `k` of the color of the selection to `v`, live (a strip of the card). -/
def setComp (s : State) (k : Comp) (v : Float) : State × Array Cmd :=
  match selRgb? s with
  | none => (s.hintMsg s!"{s.cur.themeEd.sel.name}: not an explicit colour", #[])
  | some c =>
    let o := Ideil.Core.Color.Rgb.ofOkLch (k.set c.toOkLch v)
    let (s, cmds) := match s.cur.themeEd.sel with
      | .seed sd => s.setSeedColor sd o
      | .slot sl ch =>
        let st := s.themeSpec.get sl
        s.setSlotStyle sl
          (if ch == Paint.Channel.fg then { st with fg := ofRgb o } else { st with bg := ofRgb o })
    let hue := k == Comp.h
    (s.hintMsg s!"{k.label} {compText (k.get o.toOkLch) hue} · {colorText (ofRgb o)}", cmds)

/-- A press on the card at its row `dy` and column `dx` (`frac`: where in the cell, in hundredths).
It acts on the controls of its last row, the close button at the end of its title, and in the GUI
the strips. -/
def cardPress (s : State) (r : Rect) (dx dy frac : Nat) : State × Array Cmd :=
  let te := s.cur.themeEd
  if dy == 0 && dx + 2 ≥ r.w then (s.setThemeEd { te with cardOpen := false }, #[]) else
  if dy + (cardRows te.sel).size ≥ r.h then
    let fromEnd := r.h - 1 - dy
    match (cardActions te.sel).find? fun (e, x, w, _) => e == fromEnd && x ≤ dx && dx < x + w with
    | some (_, _, _, a) =>
      match a with
      | .colour => s.openPicker (if te.sel matches .slot _ .bg then .bg else .fg)
      | .reset => s.resetSel
      | .pin => s.pinSel
      | .link => s.linkSel
      | .source => (s.goSource, #[])
      | .fix => s.fixSel
      | .close => (s.setThemeEd { te with cardOpen := false }, #[])
    | none => (s, #[])
  else
  match Comp.all.find? (·.row == dy), s.frontEnd == .gui, selRgb? s with
  | some k, true, some c =>
    let (x0, n, minus, plus) := stripCols r.w
    let v := k.get c.toOkLch
    if dx == minus then s.setComp k (v - k.step)
    else if dx == plus then s.setComp k (v + k.step)
    else if x0 ≤ dx && dx < x0 + n && n > 0 then
      s.setComp k (k.top * ((dx - x0).toFloat + frac.toFloat / 100) / n.toFloat)
    else (s, #[])
  | _, _, _ => (s, #[])

/-- Pointer motion over the preview (no button): the probe line follows it. `none` elsewhere. -/
def themeEditorMotion (s : State) (m : Mouse) : Option (State × Array Cmd) := do
  let te := s.cur.themeEd
  if te.dragging || m.button != .none then none
  let (x, y) ← previewAt? s m.col m.row m.pt
  if te.probe? == some (x, y) && !te.probeBg && te.step?.isNone then some (s, #[]) else
  some (s.setThemeEd { te with probe? := some (x, y), probeBg := false, step? := none }, #[])

/-- The screen row that a pointer at host cell (`col`, `row`) and window point `pt?` stands for in
the list column. With pixel chrome and the list scrolled by part of a row, it is the drawn row under
the point (`RowScroll.rowAt`). The row shown in part under the last whole row is `list.y + list.h`.
Else it is the row of the cell. -/
def listRowAt (s : State) (rg : Regions) (col row : Nat) (pt? : Option (Nat × Nat))
    (l : Layout) : Nat :=
  let sub := listSub s rg
  match pt?, l.px with
  | some (_, y), some px =>
    if sub == 0 || !rg.list.contains col row then row else
    let (_, y0) := px.cellPt px.tiles rg.list.x rg.list.y
    rg.list.y + min rg.list.h (RowScroll.rowAt y0 (listRowPt s) sub y)
  | _, _ => row

/-- The screen row a press in the list column stands for (`listRowAt` of the event). -/
def listPressRow (s : State) (rg : Regions) (m : Mouse) (l : Layout) : Nat :=
  listRowAt s rg m.col m.row m.pt l

/-- `s` after a press on the list of `te` (the designer before the press). The view of the wheel is
kept where it is drawn when the page stays and no card opened. The pressed row is drawn, and the
lists of VS Code do not scroll on a press. A card that opens, or a different page, is shown from its
follow rule (`listTop`). -/
def holdListView (s : State) (te : ThemeEditorState) : State :=
  let te' := s.cur.themeEd
  if te.wheelTop?.isNone || te'.page != te.page || (te'.cardOpen && !te.cardOpen) then s else
  s.setThemeEd { te' with wheelTop? := te.wheelTop?, wheelSub := te.wheelSub }

/-- A press on the designer outside the picker (`pre`: the commands that close the picker). -/
def themeEditorPress (s : State) (m : Mouse) (pre : Array Cmd) : State × Array Cmd :=
  let l := layout s
  let rg := s.themeRegions l
  let te := s.cur.themeEd
  -- a press in the list column: the drawn row (the list may be scrolled by part of a row)
  let inList := rg.list.contains m.col m.row
  let lrow := listPressRow s rg m l
  -- the preview: select what paints the element
  match previewAt? s m.col m.row m.pt l with
  | some (x, y) =>
    let s := s.selectAtCell x y
    let s := if m.clicks ≥ 2 && !importing s then
      s.setThemeEd { s.cur.themeEd with cardOpen := true } else s
    (s, pre)
  | none =>
  if rg.toolbar.contains m.col m.row then
    let dx := m.col - rg.toolbar.x
    match (tools s rg.toolbar.w).find? fun (x, label, _) =>
        x ≤ dx && dx < x + label.length with
    | some (_, _, .undo) => let (s, c) := s.undoTheme; (s, pre ++ c)
    | some (_, _, .redo) => let (s, c) := s.redoTheme; (s, pre ++ c)
    | some (_, _, .accept) => let (s, c) := s.acceptImport; (s, pre ++ c)
    | some (_, _, .cancel) =>
      let (s, c) := if importing s then s.cancelImport else s.cancelTheme; (s, pre ++ c)
    | some (_, _, .save) => let (s, c) := s.saveThemeEd; (s, pre ++ c)
    | none =>
      match (headerCtls s rg.toolbar.w).find? fun (x, w, _) => x ≤ dx && dx < x + w with
      | some (_, _, .mode md) =>
        if md == shownMode s then (s, pre) else let (s, c) := s.switchMode; (s, pre ++ c)
      | some (_, _, .follow) => let (s, c) := s.toggleFollow; (s, pre ++ c)
      | some (_, _, .contrast) => let (s, c) := s.stepContrast; (s, pre ++ c)
      | none => (s, pre)
  -- an imported theme in the preview: only the toolbar and the page pills act
  else if importing s && !rg.pages.contains m.col m.row then (s.importPressHint, pre)
  else if rg.pages.contains m.col m.row then
    let dx := m.col - rg.pages.x
    let (fw, ft) := filterField s rg.pages.w
    -- the filter (from the row's second cell): its `×` clears it, the rest takes typing
    if 1 ≤ dx && dx < 1 + fw && !importing s then
      if ft.endsWith " ×" && dx + filterClearW s ≥ 1 + fw then (s.setFilter "" false, pre)
      else (s.setFilter te.filter true, pre) else
    match (pills s rg.pages.w).find? fun (x, w, _) => x ≤ dx && dx < x + w with
    | some (_, _, tb) => (s.showPage tb, pre)
    | none => (s, pre)
  else if let some cr := (cardRect? s rg).filter fun cr => inList && cr.contains m.col lrow then
    let (s, c) := s.cardPress cr (m.col - cr.x) (lrow - cr.y) m.frac
    (s, pre ++ c)
  else if inList && te.page == .check then
    let (s, c) := s.checkPress ((pageRows te te.page)[listTop s rg + (lrow - rg.list.y)]?)
      (m.col - rg.list.x) rg.list.w m.clicks
    (s.holdListView te, pre ++ c)
  else if inList then
    match (pageRows te te.page)[listTop s rg + (lrow - rg.list.y)]? >>= Row.sel? with
    | some sel =>
      let same := sel == te.sel
      let s := s.select sel
      let te' := s.cur.themeEd
      let s := s.setThemeEd
        { te' with step? := none, probe? := none,
                   cardOpen := te'.cardOpen || (m.clicks ≥ 2 && same) }
      (s.holdListView te, pre)
    | none => (s, pre)
  else if rg.tray.contains m.col m.row then
    let dx := m.col - rg.tray.x
    let row := m.row - rg.tray.y
    let hit := (chips rg.tray.w).find? fun (r, x, sd) =>
      r == row && x ≤ dx && dx < x + sd.label.length + 3
    match hit with
    | some (_, _, sd) => (s.select (.seed sd), pre)
    | none =>
      match pairCtl rg.tray.w with
      | some (px, label) =>
        if row == 2 && px ≤ dx && dx < px + label.length then
          let (s, c) := s.togglePair; (s, pre ++ c) else (s, pre)
      | none => (s, pre)
  else (s, pre)

/-- The mouse on the theme designer tab. The value is `none` in other places. -/
def themeEditorMouse (s : State) (m : Mouse) : Option (State × Array Cmd) :=
  if s.cur.kind != .themeEditor || s.overlay.isSome || s.mode != .normal then none else
  let l := layout s
  let a := area l
  let rg := s.themeRegions l
  let te := s.cur.themeEd
  match m.kind with
  | .wheelUp | .wheelDown =>
    -- over the picker it adjusts the colour; over the list it scrolls it; the preview is fixed
    if !a.contains m.col m.row then none else
    match te.picker, pickerRect s l with
    | some _, some r =>
      if r.contains m.col m.row then
        -- a spinner: one step per notch's worth of travel (`Wheel.notchU`), Option unscaled
        let (d, s) := s.wheelRows .picker m Wheel.notchU (fast := false)
        let one (acc : State × Array Cmd) (_ : Nat) : State × Array Cmd :=
          let (s, c) := acc
          match s.cur.themeEd.picker with
          | some p =>
            match p.wheel s.cur.themeEd.flagsCol (m.col - r.x) (m.row - r.y) (d < 0)
                m.mods.shift with
            | some st => let (s, c') := s.pickerStep st; (s, c ++ c')
            | none => (s, c)
          | none => (s, c)
        some ((List.range d.natAbs).foldl one (s, #[]))
      else some (s, #[])  -- the picker hangs from the selected row: the list stays
    | _, _ =>
      if !rg.list.contains m.col m.row then some (s, #[]) else
      let rs := pageRows te te.page
      let h := max rg.list.h 1
      let top := listTop s rg
      let maxTop := rs.size - min rs.size h
      -- with pixel chrome by points over the rows (VS Code's lists scroll by pixels), in the
      -- terminal by rows
      if s.pxGeom.isSome then
        let sub := listSub s rg
        let (d, s) := s.wheelRows .themeList m Wheel.unitsPerPt
        let (t, sub) := RowScroll.move (fun _ => listRowPt s) maxTop top sub d
        some (s.setThemeEd { s.cur.themeEd with wheelTop? := some t, wheelSub := sub }, #[]) else
      let (d, s) := s.wheelRows .themeList m (s.wheelUnit (some Wheel.themeRowPt))
      some (s.setThemeEd { s.cur.themeEd with wheelTop? := some (wheelTo top d maxTop) }, #[])
  | .release => if te.dragging then some (s.setThemeEd { te with dragging := false }, #[]) else none
  | .pinch => none
  | .wheelLeft | .wheelRight => if a.contains m.col m.row then some (s, #[]) else none
  | .drag =>
    if !te.dragging then s.themeEditorMotion m else
    match te.picker, pickerRect s l with
    | some p, some r =>
      -- clamp to the box so a drag past the edge pins the extreme
      let rx := min (max m.col (r.x + 1)) (r.x + 2 * ColorPicker.gridCols) - r.x
      let ry := min (max m.row r.y) (r.y + r.h - 1) - r.y
      let ry := if p.focus == .hueStrip then ColorPicker.hueRow else
        min (max ry ColorPicker.gridRow) (ColorPicker.gridRow + ColorPicker.gridRows - 1)
      let rx := if p.focus == .hueStrip then min rx ColorPicker.hueCells else rx
      some (match p.press te.flagsCol rx ry (drag := true) with
        | some st => s.pickerStep st (dragging := true)
        | none => (s, #[]))
    | _, _ => some (s, #[])
  | .press =>
    if m.button != .left || !a.contains m.col m.row then none else
    let s := { s with focus := .editor }
    let s := s.setThemeEd { s.cur.themeEd with hint := "" }
    -- the picker first: a press inside it acts there, outside it closes it (keeping the colour)
    match te.picker, pickerRect s l with
    | some p, some r =>
      if r.contains m.col m.row then
        match p.press te.flagsCol (m.col - r.x) (m.row - r.y) (shift := m.mods.shift) with
        | some st =>
          let drag := st.picker?.any fun q => q.focus == .hueStrip || q.focus == .slGrid
          some (s.pickerStep st (dragging := drag))
        | none => some (s, #[])
      else
        let (s', c) :=
          s.pickerStep { picker? := none, flagsCol := te.flagsCol, style? := some p.current }
        some (s'.themeEditorPress m c)
    | _, _ => some (s.themeEditorPress m #[])

/-- `AppMsg.themeImported`: an imported VS Code color theme shows in the preview of the designer
until it is accepted or canceled. The designer is first opened, or switched to. A file that cannot
be imported gives one message and changes nothing. -/
def themeImportedMsg (s : State) (p : System.FilePath) (r? : Option (ThemeSpec × ThemeImportReport))
    (err : String) : State × Array Cmd :=
  match r? with
  | none =>
    let name := String.ofList ((p.fileName.getD p.toString).toList.filter fun c =>
      c.toNat ≥ 0x20 && !Ideil.Core.Invisible.isFlagged c)
    (s.themeSay s!"Cannot import {name}: {err}", #[])
  | some (sp, rep) =>
    let (s, c) := if s.cur.kind == .themeEditor then (s, #[]) else s.openThemeEditor
    let (s, c2) := s.startImport sp rep
    (s, c ++ c2)

end State

namespace ThemeEditor

/-- The commands of the theme designer. `saveTheme` applies only when the designer is the active
tab. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .openThemeEditor => some s.openThemeEditor
  | .resetTheme => some (s.applyTheme s.darkPreset)
  | .saveTheme =>
    if s.cur.kind != .themeEditor then none
    else if importing s then some (s.hintMsg "Accept the imported theme first (Enter)", #[])
    else some s.saveThemeEd
  | .themeFollowMac => some s.followMacCmd
  | .importVsCodeTheme => some s.importThemePick
  | .exportVsCodeTheme => some s.exportThemePrompt
  | _ => none

end ThemeEditor

end Ideil.UI
