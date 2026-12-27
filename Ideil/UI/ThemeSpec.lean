/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.ThemeSlot
import Ideil.UI.ThemeVsCode
import Ideil.UI.Theme
import Ideil.Term.Ansi
import Ideil.Core.Hex
import Ideil.Core.KeyValue

/-!
# Theme specs

A `ThemeSpec` is a theme as data: a `Style` for each `ThemeSlot`, a name and the GUI corner radius.
`Theme.ofSpec sp caps` builds the `Theme` structure with which the views draw. The fields with
function values (`token`, `diag`, `messageFg`) become lookups. Colors are quantized with
`Ansi.quantize` for terminals with 16 or 256 colors.

The presets:

* `darkPlus`, the terminal default. It is *projected* from `Theme.dark` by `ofTheme`, so
  `Theme.ofSpec .darkPlus {}` equals `Theme.dark` field for field.
* `darkPlusGui` (`Theme.gui`, the Dark+ chrome of the GUI = `darkPlus` plus `guiOverlay`).
* `dark16` (`Theme.dark16`).
* `light` (Light+ of VS Code).

Slots for which `Theme` has no field take their dark values from `darkExtras`.

`dark2026` (the **Dark 2026** of VS Code, the GUI default), `darkModern` and `light2026` are built
from the generated VS Code tables (`Ideil/UI/ThemeVsCode.lean`, `ofRows`). Each slot has the color
that VS Code shows for that role. Alpha colors are blended in advance onto the base of the slot
(`ThemeVsCode.blend`).

`dark2026Term` is the variant for the terminal (the truecolor default). It puts the token, semantic
and editor-overlay colors of Dark 2026 on the structure of `darkPlus`. That structure has the
terminal's own editor colors, reverse-video bars, and the 16 ANSI colors for diagnostics.

For the older presets, the slots outside the original 74 (`ThemeVsCode.Row.new`) come from Dark+ and
Light+ of VS Code (`darkPlusVsRows`, `lightPlusVsRows`). The exceptions are `editor.cursor` and
`terminal.ansi*`, which keep the GUI's own constants (`legacyGui`). Thus Dark+, Light+ and the
16-color theme keep their colors.

The text format (`toLines`, `ofLines`, `docs/THEMES.md`):

* one `key = value` on each line, and `#` starts a comment line;
* `name = Dark+`, `radius = 6`, and a style for each slot: `token.keyword = #569CD6 bold`,
  `editor.selection = fg:default bg:#264F78`, `chrome.status = reverse`;
* colors are `#rrggbb`, `idx:N`, `std:N`, `bright:N` and `default`. A bare color is the foreground.
  The flags are `bold italic underline reverse`.

Unknown keys and words are ignored. Missing slots keep the style of the base spec (`darkPlus`).
`ofLines (toLines sp) == sp` for each complete spec.
-/

namespace Ideil.UI

open Ideil.Term

/-- A theme as data: its name, a style per slot and the GUI corner radius. -/
structure ThemeSpec where
  /-- The theme's name (the Color Theme list, `name =` in the file). -/
  name : String := "Dark+"
  /-- The styles of the slots. A slot that is not listed has the default style. -/
  styles : Array (ThemeSlot × Style) := #[]
  /-- The GUI decorations' corner radius in points (`radius =` in the file). -/
  radiusPx : Nat := 6
deriving Repr, BEq, Inhabited

namespace ThemeSpec

/-- The slot's style, if the spec has one. -/
def get? (sp : ThemeSpec) (sl : ThemeSlot) : Option Style :=
  (sp.styles.find? (·.1 == sl)).map (·.2)

/-- Replace (or add) a slot's style. -/
def set (sp : ThemeSpec) (sl : ThemeSlot) (st : Style) : ThemeSpec :=
  match sp.styles.findIdx? (·.1 == sl) with
  | some i => { sp with styles := sp.styles.set! i (sl, st) }
  | none => { sp with styles := sp.styles.push (sl, st) }

/-- `set` for each pair, in order. -/
def overlay (sp : ThemeSpec) (xs : Array (ThemeSlot × Style)) : ThemeSpec :=
  xs.foldl (fun sp (sl, st) => sp.set sl st) sp

/-- True if every slot has exactly one style, in `ThemeSlot.all` order. -/
def isComplete (sp : ThemeSpec) : Bool :=
  sp.styles.map (·.1) == ThemeSlot.all

/-- What `Theme` (the structure) holds for a slot, or `none` for the slots for which it has no
field. -/
def themeSlot? (t : Theme) : ThemeSlot → Option Style
  | .editor => t.editor
  | .gutter => t.gutter
  | .gutterCurrent => t.gutterCurrent
  | .currentLineBg => some { bg := t.currentLineBg }
  | .selection => t.selection
  | .trailingWsBg => some { bg := t.trailingWsBg }
  | .bracketMatchBg => some { bg := t.bracketMatchBg }
  | .findMatchBg => some { bg := t.findMatchBg }
  | .findCurrentBg => some { bg := t.findCurrentBg }
  | .abbrevFg => some { fg := t.abbrevFg }
  | .tokKeyword => t.token .keyword
  | .tokHashCommand => t.token .hashCommand
  | .tokComment => t.token .comment
  | .tokDocComment => t.token .docComment
  | .tokString => t.token .string
  | .tokInterp => t.token .interp
  | .tokChar => t.token .char
  | .tokNumber => t.token .number
  | .tokAttribute => t.token .attribute
  | .tokSorry => t.token .sorry
  | .tokSymbol => t.token .symbol
  | .tokIdent => t.token .ident
  | .tokText => t.token .text
  | .semFunction => t.token .function
  | .semVariable => t.token .variable
  | .semProperty => t.token .property
  | .tabBar => t.tabBar
  | .tabActive => t.tabActive
  | .tabActiveBg => some { bg := t.tabActiveBg }
  | .tabInactiveBg => some { bg := t.tabInactiveBg }
  | .tabUnderline => some { fg := t.tabUnderline }
  | .border => t.border
  | .borderLine => some { fg := t.borderLine }
  | .header => t.header
  | .dim => t.dim
  | .status => t.status
  | .confirm => t.confirm
  | .popup => t.popup
  | .popupSel => t.popupSel
  | .promptBorder => t.promptBorder
  | .helpBorder => t.helpBorder
  | .sidebar => some { bg := t.sidebarBg }
  | .panelHeader => t.panelHeader
  | .panelSel => t.panelSel
  | .panelError => t.panelError
  | .panelEdge => some { fg := t.panelEdge }
  | .findEdge => some { fg := t.findEdge }
  | .diagError => t.diag .error
  | .diagWarning => t.diag .warning
  | .diagInfo => t.diag .info
  | .msgError => some { fg := t.messageFg .error }
  | .msgWarning => some { fg := t.messageFg .warning }
  | .msgInfo => some { fg := t.messageFg .info }
  | .progress => t.progress
  | .lensError => t.lens .error
  | .lensWarning => t.lens .warning
  | .lensInfo => t.lens .info
  | .success => t.success
  | .infoStale => t.infoStale
  | .breadcrumbFg => t.breadcrumbFg
  | .indentGuide => t.indentGuide
  | sl => t.slots[sl.index]?

private def hex (v : Nat) : Color :=
  .rgb (v / 65536 % 256).toUInt8 (v / 256 % 256).toUInt8 (v % 256).toUInt8

-- VS Code tables -> styles --------------------------------------------------------

/-- The bytes of `#RRGGBB` or `#RRGGBBAA`, or otherwise `none`. -/
def hexBytes? (t : String) : Option (Array Nat) :=
  match t.toList with
  | '#' :: cs =>
    if cs.length != 6 && cs.length != 8 then none else
    let rec go : List Char → Option (List Nat)
      | a :: b ::
        rest => do
        return ((← Ideil.Core.Hex.hexVal? a) * 16 + (← Ideil.Core.Hex.hexVal? b)) :: (← go rest)
      | [] => some []
      | _ => none
    (go cs).map (·.toArray)
  | _ => none

/-- A VS Code color blended in advance onto `base` (`#RRGGBB`). With the alpha byte `a`, each
channel is `(c·a + b·(255 − a) + 127) / 255`. An opaque color stays as it is (upper case). This is
the same function as the `blend_hex` of `scripts/gen-theme-vscode.py` (a unit test checks the
generated `fgOut` and `bgOut` against it). -/
def _root_.Ideil.UI.ThemeVsCode.blend (c base : String) : String :=
  match hexBytes? c, hexBytes? base with
  | some #[r, g, b, a], some bs =>
    let ch (x k : Nat) := Ideil.Core.Hex.hexByteUpper ((x * a + k * (255 - a) + 127) / 255)
    "#" ++ ch r (bs.getD 0 0) ++ ch g (bs.getD 1 0) ++ ch b (bs.getD 2 0)
  | some #[r, g, b], _ => Ideil.Core.Hex.rgbHexUpper r g b
  | _, _ => c

/-- The style of a row: the blended colors (`""` means the default) and the flags. -/
def _root_.Ideil.UI.ThemeVsCode.Row.style (r : ThemeVsCode.Row) : Style :=
  let col (h : String) : Color := match hexBytes? h with
    | some #[x, y, z] => .rgb x.toUInt8 y.toUInt8 z.toUInt8
    | _ => .default
  let fl := r.flags.splitOn " "
  { fg := col r.fgOut, bg := col r.bgOut, bold := fl.contains "bold",
    italic := fl.contains "italic",
    underline := fl.contains "underline" }

/-- The row of a slot. -/
def _root_.Ideil.UI.ThemeVsCode.rowOf? (rows : Array ThemeVsCode.Row) (sl : ThemeSlot) :
    Option ThemeVsCode.Row :=
  rows.find? (·.slot == sl)

/-- One color of a table row for the docs: `—` (none), `#RRGGBB`, or `#RRGGBBAA → #RRGGBB` (the
blended value that the preset uses). -/
def _root_.Ideil.UI.ThemeVsCode.colorCell (raw out : String) : String :=
  if raw.isEmpty then "—" else if raw.length == 9 then s!"`{raw}` → `{out}`" else s!"`{raw}`"

/-- The table of a preset in `docs/THEMES.md`, with one row for each slot: key, VS Code keys,
values, sources and flags. The docs hold it between `<!-- <name> table begin/end -->` markers, and a
unit test compares them. Thus the docs cannot drift from the presets. -/
def _root_.Ideil.UI.ThemeVsCode.markdown (rows : Array ThemeVsCode.Row) : String :=
  let k (s : String) := if s.isEmpty then "—" else s!"`{s}`"
  let src (a b : String) := if a.isEmpty && b.isEmpty then "—" else
    (if a.isEmpty then "—" else a) ++ " / " ++ (if b.isEmpty then "—" else b)
  let head :=
    "| key | VS Code fg / bg | fg | bg | flags | from (fg / bg) |\n|---|---|---|---|---|---|\n"
  head ++ String.join (rows.toList.map fun r =>
    s!"| `{r.slot.key}`{if r.new then " (extra)" else ""} | {k r.fgKey} / {k r.bgKey} | " ++
    s!"{ThemeVsCode.colorCell r.fg r.fgOut} | {ThemeVsCode.colorCell r.bg r.bgOut} | " ++
    s!"{if r.flags.isEmpty then "—" else r.flags} | {src r.fgSrc r.bgSrc} |\n")

/-- The GUI's own constants, which the older presets keep for the slots outside the original 74
that the back end reads. These are the yellow cursor and the palette similar to xterm (the table of
`IdeilGui.Native`). -/
def legacyGui : ThemeSlot → Option Style
  | .cursor => some { fg := hex 0xFFC800 }
  | .ansiBlack => some { fg := hex 0x1E1E1E } | .ansiRed => some { fg := hex 0xCD3131 }
  | .ansiGreen => some { fg := hex 0x0DBC79 } | .ansiYellow => some { fg := hex 0xE5E510 }
  | .ansiBlue => some { fg := hex 0x2472C8 } | .ansiMagenta => some { fg := hex 0xBC3FBC }
  | .ansiCyan => some { fg := hex 0x11A8CD } | .ansiWhite => some { fg := hex 0xE5E5E5 }
  | .ansiBrightBlack => some { fg := hex 0x767676 } | .ansiBrightRed => some { fg := hex 0xF14C4C }
  | .ansiBrightGreen =>
    some { fg := hex 0x23D18B } | .ansiBrightYellow => some { fg := hex 0xF5F543 }
  | .ansiBrightBlue =>
    some { fg := hex 0x3B8EEA } | .ansiBrightMagenta => some { fg := hex 0xD670D6 }
  | .ansiBrightCyan => some { fg := hex 0x29B8DB } | .ansiBrightWhite => some { fg := hex 0xFFFFFF }
  | _ => none

/-- The style of an older preset for a slot outside the original 74: `legacyGui`, or otherwise the
row of VS Code. -/
def extraSlotStyle (rows : Array ThemeVsCode.Row) (sl : ThemeSlot) : Style :=
  (legacyGui sl).getD ((ThemeVsCode.rowOf? rows sl).map (·.style) |>.getD {})

/-- The dark values of the slots that `ofTheme` does not read from a `Theme` (`themeSlot?` gives
`none`). These are the values of Dark+ of VS Code, except the values of the terminal panel, which
follow the panel. -/
def darkExtras : ThemeSlot → Style
  | .indentGuide => { fg := hex 0x404040 }
  | .currentLineBorder => { fg := hex 0x282828 }
  | .borderActive => { fg := hex 0x3794FF }
  | .commandBar => { fg := hex 0xCCCCCC, bg := hex 0x3C3C3C }
  | .accent => { fg := hex 0x3794FF }
  | .breadcrumbFg => { fg := hex 0xA9A9A9 }
  | .success => { fg := hex 0x89D185 }
  | .infoGoal => { fg := Color.cyan, bold := true }
  | .infoTurnstile => { bold := true }
  | .infoCase => { bold := true }
  | .infoStale => { fg := Color.gray }
  | .gitAdded => { fg := hex 0x81B88B }
  | .gitModified => { fg := hex 0xE2C08D }
  | .gitDeleted => { fg := hex 0xC74E39 }
  | .diffAddedBg => { bg := hex 0x373D29 }
  | .diffRemovedBg => { bg := hex 0x4B1818 }
  -- the terminal panel keeps the panel's and the editor's colours (in the terminal UI, the
  -- terminal's own)
  | .terminal | .terminalCursor | .terminalSelectionBg => {}
  -- the side bar's section headers in its own colours (Dark+'s are transparent)
  | .sectionHeader => {}
  | sl => extraSlotStyle ThemeVsCode.darkPlusVsRows sl

/-- The same for a 16-color terminal. -/
def extras16 : ThemeSlot → Style
  | .indentGuide | .currentLineBorder | .breadcrumbFg | .infoStale => { fg := Color.gray }
  | .borderActive | .accent => { fg := Color.blue }
  | .commandBar => { reverse := true }
  | .success | .gitAdded => { fg := Color.green }
  | .gitDeleted => { fg := .bright 1 }
  | .gitModified => { fg := Color.yellow }
  | .diffAddedBg => { bg := Color.green }
  | .diffRemovedBg => { bg := Color.red }
  | .gitTreeAdded | .gitTreeUntracked => { fg := Color.green }
  | .gitTreeModified => { fg := Color.yellow }
  | .gitTreeDeleted | .gitTreeConflict => { fg := .bright 1 }
  | .gitTreeIgnored => { fg := Color.gray }
  | .diffAddedTextBg => { bg := .bright 2 }
  | .diffRemovedTextBg => { bg := .bright 1 }
  | sl => darkExtras sl

/-- A complete spec from a `Theme` structure (and `extras` for the slots it has no field for). -/
def ofTheme (t : Theme) (name : String) (extras : ThemeSlot → Style := darkExtras) : ThemeSpec :=
  { name, radiusPx := t.radiusPx,
    styles := ThemeSlot.all.map fun sl => (sl, (themeSlot? t sl).getD (extras sl)) }

/-- The Dark+ of the terminal (`Theme.dark`: the terminal's own editor colors, the 16 ANSI
colors for diagnostics, reverse-video bars). -/
def darkPlus : ThemeSpec := ofTheme Theme.dark "Dark+"

/-- The GUI's Dark+ (`Theme.gui`): `darkPlus` with the GUI chrome (`guiOverlay`). -/
def darkPlusGui : ThemeSpec := ofTheme Theme.gui "Dark+"

/-- The slots where the GUI's Dark+ differs from the terminal's. -/
def guiOverlay : Array (ThemeSlot × Style) :=
  darkPlusGui.styles.filter fun (sl, st) => darkPlus.get? sl != some st

/-- `Theme.dark16`: ANSI token colors picked by hand. -/
def dark16 : ThemeSpec := ofTheme Theme.dark16 "Dark (16 colours)" extras16

/-- Light+ of VS Code. Each slot is explicit (no terminal-default colors), so the theme reads the
same on any terminal background. -/
def light : ThemeSpec := { (darkPlus.overlay #[
    (.editor, { fg := hex 0x000000, bg := hex 0xFFFFFF }),
    (.gutter, { fg := hex 0x237893 }),
    (.gutterCurrent, { fg := hex 0x0B216F, bold := true }),
    (.currentLineBg, { bg := hex 0xF3F3F3 }),
    (.selection, { bg := hex 0xADD6FF }),
    (.trailingWsBg, { bg := hex 0xFFD7D7 }),
    (.bracketMatchBg, { bg := hex 0xDCE8DC }),
    (.findMatchBg, { bg := hex 0xF8CDAA }),
    (.findCurrentBg, { bg := hex 0xA8AC94 }),
    (.abbrevFg, { fg := hex 0x0000FF }),
    (.indentGuide, { fg := hex 0xD3D3D3 }),
    (.currentLineBorder, { fg := hex 0xEEEEEE }),
    (.tokKeyword, { fg := hex 0x0000FF, bold := true }),
    (.tokHashCommand, { fg := hex 0xAF00DB, bold := true }),
    (.tokComment, { fg := hex 0x008000, italic := true }),
    (.tokDocComment, { fg := hex 0x008000 }),
    (.tokString, { fg := hex 0xA31515 }),
    (.tokInterp, { fg := hex 0x0000FF }),
    (.tokChar, { fg := hex 0xA31515 }),
    (.tokNumber, { fg := hex 0x098658 }),
    (.tokAttribute, { fg := hex 0xAF00DB }),
    (.tokSorry, { fg := hex 0xCD3131, bold := true }),
    (.semFunction, { fg := hex 0x795E26 }),
    (.semVariable, { fg := hex 0x001080 }),
    (.semProperty, { fg := hex 0x267F99 }),
    (.tabBar, { fg := hex 0x616161, bg := hex 0xF3F3F3 }),
    (.tabActive, { fg := hex 0x333333, bg := hex 0xFFFFFF, bold := true }),
    (.tabActiveBg, { bg := hex 0xFFFFFF }),
    (.tabInactiveBg, { bg := hex 0xF3F3F3 }),
    (.tabUnderline, { fg := hex 0x005FB8 }),
    (.border, { fg := hex 0xCECECE }),  -- E5E5E5 vanished on F3F3F3
    (.borderLine, { fg := hex 0xCECECE }),
    (.borderActive, { fg := hex 0x005FB8 }),
    (.header, { fg := hex 0x000000, bold := true }),
    (.dim, { fg := hex 0x6F6F6F }),
    (.status, { fg := hex 0xFFFFFF, bg := hex 0x007ACC }),
    (.confirm, { fg := hex 0x895503, bold := true }),
    (.popup, { fg := hex 0x000000, bg := hex 0xF3F3F3 }),
    (.popupSel, { fg := hex 0xFFFFFF, bg := hex 0x0060C0 }),
    (.promptBorder, { fg := hex 0x000000, bold := true }),
    (.helpBorder, { fg := hex 0x000000, bold := true }),
    (.commandBar, { fg := hex 0x000000, bg := hex 0xFFFFFF }),
    (.accent, { fg := hex 0x005FB8 }),
    (.breadcrumbFg, { fg := hex 0x616161 }),
    (.success, { fg := hex 0x388A34 }),
    (.sidebar, { bg := hex 0xF3F3F3 }),
    (.infoGoal, { fg := hex 0x267F99, bold := true }),
    (.infoHyp, { fg := hex 0x000000 }),
    (.infoTurnstile, { fg := hex 0x000000, bold := true }),
    (.infoCase, { fg := hex 0x795E26, bold := true }),
    (.infoStale, { fg := hex 0xA0A0A0 }),
    (.panelHeader, { fg := hex 0x000000, bg := hex 0xF3F3F3, bold := true }),
    (.panelSel, { fg := hex 0x000000, bg := hex 0xE4E6F1 }),
    (.panelError, { fg := hex 0xE51400 }),
    (.panelEdge, { fg := hex 0xCECECE }),
    (.findEdge, { fg := hex 0xCECECE }),
    (.progress, { fg := hex 0xB86E00 }),
    (.diagError, { fg := hex 0xE51400, underline := true }),
    (.diagWarning, { fg := hex 0xBF8803, underline := true }),
    (.diagInfo, { fg := hex 0x1A85FF, underline := true }),
    (.msgError, { fg := hex 0xE51400 }),
    (.msgWarning, { fg := hex 0xBF8803 }),
    (.msgInfo, { fg := hex 0x1A85FF }),
    (.lensError, { fg := hex 0xC72E0F, italic := true }),
    (.lensWarning, { fg := hex 0x9A6E00, italic := true }),
    (.lensInfo, { fg := hex 0x1A85FF, italic := true }),
    (.gitAdded, { fg := hex 0x587C0C }),
    (.gitModified, { fg := hex 0x895503 }),
    (.gitDeleted, { fg := hex 0xAD0707 }),
    (.diffAddedBg, { bg := hex 0xE6F2CA }),
    (.diffRemovedBg, { bg := hex 0xFFCCCC })] |>.overlay
    -- the new slots from VS Code's Light+
    (ThemeSlot.all.filter (fun sl => ThemeVsCode.lightPlusVsRows.any fun r => r.slot == sl && r.new)
      |>.map fun sl => (sl, extraSlotStyle ThemeVsCode.lightPlusVsRows sl))) with name := "Light+" }

/-- True if VS Code draws the border of the current line with the table `rows`. That is, the theme
gives the line no background (or a transparent one), or defines the border itself (`!lineHighlight
|| lineHighlight.isTransparent() || theme.defines(lineHighlightBorder)` of VS Code). -/
def _root_.Ideil.UI.ThemeVsCode.drawsLineBorder (rows : Array ThemeVsCode.Row) : Bool :=
  let bg := ((ThemeVsCode.rowOf? rows .currentLineBg).map (·.bg)).getD ""
  let src := ((ThemeVsCode.rowOf? rows .currentLineBorder).map (·.fgSrc)).getD ""
  bg.isEmpty || bg.length == 9 && bg.endsWith "00" || src != "reg"

/-- A complete spec from a generated VS Code table (a slot without a row gets `{}`). The border of
the current line is unset where VS Code does not draw it (`ThemeVsCode.drawsLineBorder`). -/
def ofRows (name : String) (rows : Array ThemeVsCode.Row) : ThemeSpec :=
  { name, radiusPx := 6,
    styles := ThemeSlot.all.map fun sl =>
      if sl == .currentLineBorder && !ThemeVsCode.drawsLineBorder rows then (sl, {}) else
      (sl, ((ThemeVsCode.rowOf? rows sl).map (·.style)).getD {}) }

/-- The Dark 2026 of VS Code (`2026-dark.json`), the GUI default. -/
def dark2026 : ThemeSpec := ofRows "Dark 2026" ThemeVsCode.dark2026Rows

/-- The Dark Modern of VS Code (`dark_modern.json`). -/
def darkModern : ThemeSpec := ofRows "Dark Modern" ThemeVsCode.darkModernRows

/-- The Light 2026 of VS Code (`2026-light.json`). -/
def light2026 : ThemeSpec := ofRows "Light 2026" ThemeVsCode.light2026Rows

/-- The slots that the Dark 2026 of the terminal takes from `dark2026`: the colors on the editor
text. The bars, borders, popups and diagnostics keep the terminal styles of `darkPlus`. -/
def termOverlaySlots : Array ThemeSlot := #[
  .selection, .trailingWsBg, .bracketMatchBg, .findMatchBg, .findCurrentBg, .abbrevFg, .indentGuide,
  .tokKeyword, .tokHashCommand, .tokComment, .tokDocComment, .tokString, .tokInterp, .tokChar,
  .tokNumber, .tokAttribute, .tokSorry, .tokSymbol, .tokIdent, .tokText,
  .semFunction, .semVariable, .semProperty,
  .accent, .borderActive, .breadcrumbFg, .success, .progress, .lensError, .lensWarning, .lensInfo,
  .gitAdded, .gitModified, .gitDeleted, .diffAddedBg, .diffRemovedBg]

/-- The terminal's Dark 2026 (the truecolour default, `State.darkPreset`). -/
def dark2026Term : ThemeSpec :=
  { darkPlus.overlay (termOverlaySlots.map fun sl => (sl, dark2026.get? sl |>.getD {})) with
    name := "Dark 2026" }

/-- The style of the slot, or the style of `darkPlus` when the spec has none. -/
def get (sp : ThemeSpec) (sl : ThemeSlot) : Style :=
  (sp.get? sl).getD ((darkPlus.get? sl).getD {})

/-- The style of each slot of `darkPlus`, at the `ThemeSlot.index` of the slot (calculated one
time). -/
def darkPlusTable : Array Style :=
  let n := ThemeSlot.all.foldl (fun m sl => max m (sl.index + 1)) 0
  ThemeSlot.all.foldl (init := Array.replicate n {}) fun t sl =>
    t.set! sl.index ((darkPlus.get? sl).getD {})

/-- The style of each slot at its `ThemeSlot.index` (`table sp` at `sl.index` is `sp.get sl`). It is
built in one pass over the styles of the spec. Thus a pass that asks for many slots costs one lookup
each, instead of one scan of the styles each. The first style that a slot has wins, as `get?` finds
it. -/
def table (sp : ThemeSpec) : Array Style :=
  sp.styles.foldr (init := darkPlusTable) fun (sl, st) t => t.set! sl.index st

/-- Slot `sl`'s style from a `table` (the default style past its end, which no slot reaches). -/
@[inline] def Table.get (t : Array Style) (sl : ThemeSlot) : Style := t.getD sl.index {}

/-- Every slot, in `ThemeSlot.all` order (missing ones from `darkPlus`). -/
def complete (sp : ThemeSpec) : ThemeSpec :=
  { sp with styles := ThemeSlot.all.map fun sl => (sl, sp.get sl) }

-- Text format -------------------------------------------------------------------------------

/-- A color in the text format (`#rrggbb`, `idx:N`, `std:N`, `bright:N`, `default`). -/
def colorStr : Color → String
  | .default => "default"
  | .std n => s!"std:{n}"
  | .bright n => s!"bright:{n}"
  | .idx n => s!"idx:{n}"
  | .rgb r g b => Ideil.Core.Hex.rgbHexUpper r.toNat g.toNat b.toNat

/-- `#rrggbb`, `idx:N`, `std:N`, `bright:N`, `default`. -/
def parseColor? (t : String) : Option Color :=
  match t.toList with
  | ['#', a, b, c, d, e, f] => do
    let v ← [a, b, c, d, e, f].foldlM
      (fun acc ch => return acc * 16 + (← Ideil.Core.Hex.hexVal? ch)) 0
    return hex v
  | _ =>
    if t == "default" then some .default else
    -- numbers out of range are refused
    match t.splitOn ":" with
    | ["std", n] => (n.toNat?.filter (· < 8)).map .std
    | ["bright", n] => (n.toNat?.filter (· < 8)).map .bright
    | ["idx", n] => (n.toNat?.filter (· < 256)).map .idx
    | _ => none

/-- `#569CD6 bold`, `fg:default bg:#264F78` or `reverse`, and `default` for the empty style. -/
def styleStr (st : Style) : String :=
  let fg := if st.fg != .default then [colorStr st.fg]
    else if st.bg != .default then ["fg:default"] else []
  let bg := if st.bg != .default then ["bg:" ++ colorStr st.bg] else []
  let flags := (if st.bold then ["bold"] else []) ++ (if st.italic then ["italic"] else []) ++
    (if st.underline then ["underline"] else []) ++ (if st.reverse then ["reverse"] else [])
  let parts := fg ++ bg ++ flags
  if parts.isEmpty then "default" else " ".intercalate parts

/-- The inverse of `styleStr`. Unknown words are ignored. -/
def parseStyle (t : String) : Style :=
  (t.splitOn " ").foldl (init := {}) fun st w =>
    match w with
    | "" => st
    | "bold" => { st with bold := true }
    | "italic" => { st with italic := true }
    | "underline" => { st with underline := true }
    | "reverse" => { st with reverse := true }
    | _ =>
      if w.startsWith "fg:" then
        match parseColor? (String.ofList (w.toList.drop 3)) with
        | some c => { st with fg := c } | none => st
      else if w.startsWith "bg:" then
        match parseColor? (String.ofList (w.toList.drop 3)) with
        | some c => { st with bg := c } | none => st
      else match parseColor? w with
        | some c => { st with fg := c } | none => st

/-- `parseStyle` that refuses the whole value when a word is not a flag or a valid color. Then the
slot keeps its old style. -/
def parseStyle? (t : String) : Option Style :=
  (t.splitOn " ").foldlM (init := ({} : Style)) fun st w =>
    match w with
    | "" => some st
    | "bold" => some { st with bold := true }
    | "italic" => some { st with italic := true }
    | "underline" => some { st with underline := true }
    | "reverse" => some { st with reverse := true }
    | _ =>
      if w.startsWith "fg:" then
        (parseColor? (String.ofList (w.toList.drop 3))).map fun c => { st with fg := c }
      else if w.startsWith "bg:" then
        (parseColor? (String.ofList (w.toList.drop 3))).map fun c => { st with bg := c }
      else (parseColor? w).map fun c => { st with fg := c }

/-- The file's lines: `name`, `radius`, then every slot in `ThemeSlot.all` order. -/
def toLines (sp : ThemeSpec) : Array String :=
  #[s!"name = {sp.name}", s!"radius = {sp.radiusPx}"] ++
    ThemeSlot.all.map fun sl => s!"{sl.key} = {styleStr (sp.get sl)}"

private def trim (s : String) : String := s.trimAscii.toString

/-- Parse the file's lines over `base` (complete): unknown keys and malformed values are
ignored, missing slots keep `base`'s style. -/
def ofLines (ls : Array String) (base : ThemeSpec := darkPlus) : ThemeSpec :=
  (Ideil.Core.KeyValue.dropBom ls).foldl (init := base.complete) fun sp l =>
    let l := trim l
    if Ideil.Core.KeyValue.isSkipped l then sp else
    match Ideil.Core.KeyValue.splitKV? l with
    | some (k, v) =>
      if k == "name" then { sp with name := v }
      else if k == "radius" then match v.toNat? with
        | some n => { sp with radiusPx := n } | none => sp
      else match ThemeSlot.ofKey? k with
        | some sl => sp.set sl (parseStyle v)
        | none => sp
    | none => sp

/-- `ofLines` that also returns the (1-based) numbers of the lines that it ignored. These are lines
with no `=`, an unknown key, a bad `radius`, or a style with an unknown word or a bad color. Such a
slot keeps the style of `base`. -/
def ofLinesReport (ls : Array String) (base : ThemeSpec := darkPlus) : ThemeSpec × Array Nat :=
  (Ideil.Core.KeyValue.dropBom ls).zipIdx.foldl (init := (base.complete, #[])) fun (sp, bad)
    (l, i) =>
    let l := trim l
    if Ideil.Core.KeyValue.isSkipped l then (sp, bad) else
    match Ideil.Core.KeyValue.splitKV? l with
    | some (k, v) =>
      if k == "name" then ({ sp with name := v }, bad)
      else if k == "radius" then match v.toNat? with
        | some n => ({ sp with radiusPx := n }, bad) | none => (sp, bad.push (i + 1))
      else match ThemeSlot.ofKey? k, parseStyle? v with
        | some sl, some st => (sp.set sl st, bad)
        | _, _ => (sp, bad.push (i + 1))
    | none => (sp, bad.push (i + 1))

/-- The spec of a theme file's text over `base`, with the numbers of the lines it ignored. -/
def ofTextReport (t : String) (base : ThemeSpec := darkPlus) : ThemeSpec × Array Nat :=
  ofLinesReport (Ideil.Core.KeyValue.lines t) base

/-- `toLines` as one string (the contents of the file), with a newline at the end. -/
def toText (sp : ThemeSpec) : String := Ideil.Core.KeyValue.render (toLines sp)

/-- The spec of a theme file's text (a line with a bad value is ignored as a whole). -/
def ofText (t : String) (base : ThemeSpec := darkPlus) : ThemeSpec :=
  (ofTextReport t base).1

/-- The one message about a file's ignored lines (`none`: every line read). -/
def badLinesMessage (file : String) (bad : Array Nat) : Option String :=
  bad[0]?.map fun first =>
    s!"{file}: {bad.size} line{if bad.size == 1 then "" else "s"} ignored (first: line {first})"

end ThemeSpec

namespace Theme

/-- The `Theme` for a spec on a terminal with `caps` (truecolor `{}`: the colors do not change). -/
def ofSpec (sp : ThemeSpec) (caps : Ansi.Caps := {}) : Theme :=
  let q (st : Style) : Style :=
    if caps.full then
      st else { st with fg := Ansi.quantize caps st.fg, bg := Ansi.quantize caps st.bg }
  -- `ThemeSpec.get` for every slot from one pass over the styles (the first entry of a slot wins)
  let at_ : Array (Option Style) := sp.styles.foldl (init := ThemeSlot.all.map fun _ => none)
    fun a (sl, st) => if (a.getD sl.index none).isSome then a else a.set! sl.index (some st)
  let g (sl : ThemeSlot) : Style := q (match at_.getD sl.index none with
    | some st => st
    | none => sp.get sl)
  -- on 16 colours a light border can quantise to the pane background itself
  -- (Light+'s `#CECECE` → `std:7` on `std:7`): such a line takes a grey that differs from it
  let paneBgs := [(g .editor).bg, (g .sidebar).bg]
  let edgeFg (c : Color) : Color :=
    if caps.has256 || c == .default || !paneBgs.contains c then c
    else if c == .std 0 || c == .bright 0 then .std 7 else .bright 0
  let edge (sl : ThemeSlot) : Style := let st := g sl; { st with fg := edgeFg st.fg }
  let toks : Array Style := #[g .tokText, g .tokComment, g .tokDocComment, g .tokString,
    g .tokInterp, g .tokChar, g .tokNumber, g .tokKeyword, g .tokHashCommand, g .tokAttribute,
    g .tokSorry, g .tokIdent, g .tokSymbol, g .semVariable, g .semProperty, g .semFunction]
  let kindIdx : Ideil.Lang.Lex.Kind → Nat
    | .text => 0 | .comment => 1 | .docComment => 2 | .string => 3 | .interp => 4 | .char => 5
    | .number => 6 | .keyword => 7 | .hashCommand => 8 | .attribute => 9 | .sorry => 10
    | .ident => 11 | .symbol => 12 | .variable => 13 | .property => 14 | .function => 15
  let dE := g .diagError
  let dW := g .diagWarning
  let dI := g .diagInfo
  let mE := (g .msgError).fg
  let mW := (g .msgWarning).fg
  let mI := (g .msgInfo).fg
  let lE := g .lensError
  let lW := g .lensWarning
  let lI := g .lensInfo
  { editor := g .editor
    gutter := g .gutter
    gutterCurrent := g .gutterCurrent
    currentLineBg := (g .currentLineBg).bg
    selection := g .selection
    tabBar := g .tabBar
    tabActive := g .tabActive
    border := edge .border
    header := g .header
    dim := g .dim
    status := g .status
    confirm := g .confirm
    diag := fun | .error => dE | .warning => dW | .info => dI
    messageFg := fun | .error => mE | .warning => mW | .info => mI
    token := fun k => toks[kindIdx k]!
    trailingWsBg := (g .trailingWsBg).bg
    bracketMatchBg := (g .bracketMatchBg).bg
    findMatchBg := (g .findMatchBg).bg
    findCurrentBg := (g .findCurrentBg).bg
    abbrevFg := (g .abbrevFg).fg
    popup := g .popup
    popupSel := g .popupSel
    promptBorder := g .promptBorder
    panelHeader := g .panelHeader
    panelSel := g .panelSel
    panelError := g .panelError
    helpBorder := g .helpBorder
    borderLine := (edge .borderLine).fg
    tabActiveBg := (g .tabActiveBg).bg
    tabInactiveBg := (g .tabInactiveBg).bg
    tabUnderline := (g .tabUnderline).fg
    panelEdge := (edge .panelEdge).fg
    findEdge := (edge .findEdge).fg
    radiusPx := sp.radiusPx
    sidebarBg := (g .sidebar).bg
    progress := g .progress
    lens := fun | .error => lE | .warning => lW | .info => lI
    borderActive := g .borderActive
    commandBar := g .commandBar
    accent := g .accent
    success := g .success
    infoStale := g .infoStale
    gitAdded := g .gitAdded
    gitModified := g .gitModified
    gitDeleted := g .gitDeleted
    diffAddedBg := (g .diffAddedBg).bg
    diffRemovedBg := (g .diffRemovedBg).bg
    breadcrumbFg := g .breadcrumbFg
    indentGuide := g .indentGuide
    -- the Markdown preview's styles, from existing slots
    mdHeading := { g .tokKeyword with bold := true }
    mdEmph := { g .tokAttribute with italic := true }
    mdCode := g .tokString
    mdLink := { g .accent with underline := true }
    mdQuote := g .dim
    mdRule := { fg := (edge .borderLine).fg }
    slots := ThemeSlot.all.map g }

end Theme

/-- `c` with the colors of `base` for those of its two colors that are the default. -/
@[inline] def _root_.Ideil.Term.Cell.fillDefaults (c : Cell) (base : Style) : Cell :=
  let st := c.style
  if st.fg != .default && st.bg != .default then c else
  { c with style := { st with
      fg := if st.fg == .default then base.fg else st.fg
      bg := if st.bg == .default then base.bg else st.bg } }

/-- `row` with `Cell.fillDefaults base` in each cell from `i` on. `o` is what `c` gives, for the
last cell `c` that was filled: an equal cell gets the object `o` itself, and a cell of equal style
gets the style object of `o`. Thus the blanks of a row are one object, and so is the style of a run:
they are made, compared (`Screen.diff`) and freed one time. -/
def fillRow (base : Style) (row : Array Cell) (i : Nat) (c o : Cell) : Array Cell :=
  if h : i < row.size then
    let c' := row[i]
    if c'.same c then fillRow base (row.set i o) (i + 1) c o else
    let o' := if c'.style.same c.style then { c' with style := o.style } else c'.fillDefaults base
    fillRow base (row.set i o') (i + 1) c' o'
  else row
termination_by row.size - i

/-- A theme with explicit editor colors (`light`) paints them into each cell left at the terminal
default. Thus no pane shows the background of the terminal (or the dark background of the GUI). For
`editor := {}` (the Dark+ presets), this does nothing. -/
def _root_.Ideil.Term.Screen.fillDefaults (scr : Screen) (base : Style) : Screen :=
  if base.fg == .default && base.bg == .default then scr else
  let o := Cell.blank.fillDefaults base
  { scr with cells := scr.cells.map fun row => fillRow base row 0 Cell.blank o }

/-- The slot with which a lexer or semantic kind is drawn: the inverse of the `t.token kind` rows of
`ThemeSpec.themeSlot?`. A unit test checks it against `Theme.token`. It is exhaustive, with no
wildcard. A new `Lex.Kind` must name its slot here. -/
def ThemeSlot.ofToken : Ideil.Lang.Lex.Kind → ThemeSlot
  | .text => .tokText
  | .comment => .tokComment
  | .docComment => .tokDocComment
  | .string => .tokString
  | .interp => .tokInterp
  | .char => .tokChar
  | .number => .tokNumber
  | .keyword => .tokKeyword
  | .hashCommand => .tokHashCommand
  | .attribute => .tokAttribute
  | .sorry => .tokSorry
  | .ident => .tokIdent
  | .symbol => .tokSymbol
  | .variable => .semVariable
  | .property => .semProperty
  | .function => .semFunction

end Ideil.UI
