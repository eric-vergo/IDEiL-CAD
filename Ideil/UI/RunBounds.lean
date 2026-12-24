/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.RunMenu
import Ideil.UI.RunPick
import Ideil.UI.State.CadLayout
import Ideil.UI.Debounce

/-!
# Boundaries, command bar, UI config

* **Borders**: a left press on the border of the sidebar or the infoview starts a resize drag
  (`State.hitAt`). In the GUI, the hit takes one more cell on each side (`Layout.hit … wide`). The
  motion and the release go to the drag code of `mouseEvent`, which also serves the panel header. A
  double click on a border (or the panel header) resets that size. The sizes are sidebar 28,
  infoview 40, and for the panel rows the panel's own rule. This module does not change the
  resize by keys.
* **Command bar** (`RunCore.commandBarMouse`): `◀` and `▶` go back and forward. The center box opens
  quick open, and the glyphs toggle the sidebar, the panel and the infoview.
* **UI config** (`~/.config/ideil-cad/config`, `Ideil/Project/Config.lean`): `State.uiConfig` is
  what IDEiL will save. `configKick` (after each event, `State.update`) sends
  `Cmd.io (.saveConfig cfg)` 2 s after the last change, or at once when the app quits.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace State

/-- The sidebar width a double click on its border restores (columns). -/
def defaultSidebarWidth : Nat := 28
/-- The infoview width a double click on its border restores (columns). -/
def defaultInfoWidth : Nat := 40

/-- The config that the state will save. The panes are those of the ordinary window, also while the
CAD layout is on. -/
def uiConfig (s : State) : UIConfig :=
  let s := s.ordinary
  let (sp, pts) := s.savedPanes
  { s.configSaved with
    sidebarWidth := sp.sidebarWidth, infoWidth := sp.infoWidth,
    panelRows := sp.panelRows, sidebar := some s.prefs.sidebar,
    panePts := pts,
    -- an infoview that opened by itself keeps the saved choice
    infoview := if s.infoAuto && s.prefs.infoview then
      s.configSaved.infoview else some s.prefs.infoview,
    splitWidth := sp.splitWidth,
    webFrame := s.web.frame?,  -- written back as it was read
    -- written once toggled away from what the file said (default on)
    blueprintAutoRebuild := if s.bpAuto.enabled == s.configSaved.blueprintAutoRebuild.getD true
      then s.configSaved.blueprintAutoRebuild else some s.bpAuto.enabled,
    -- math preview: written once toggled away from what the file said (default on)
    -- `IDEIL_MATH_PREVIEW` is for the run: the stored value stays
    mathPreview :=
      if s.mathOverride || s.mathPreview == s.configSaved.mathPreview.getD mathPreviewDefault
      then s.configSaved.mathPreview else some s.mathPreview
    spaceMouse := s.spaceMouseChoice.orElse fun _ => s.configSaved.spaceMouse
    -- smooth scrolling: written once toggled away from what the file said (default off)
    smoothScrolling := if s.smoothScroll == s.configSaved.smoothScrolling.getD false
      then s.configSaved.smoothScrolling else some s.smoothScroll
    -- the paste warning: written once changed from what the file said (default auto)
    enableMultiLinePasteWarning :=
      if s.pasteWarning == s.configSaved.enableMultiLinePasteWarning.getD .auto
      then s.configSaved.enableMultiLinePasteWarning else some s.pasteWarning
    -- the status bar: written once toggled away from what the launch began with (the file's
    -- value, else the default)
    statusBarVisible := if s.prefs.statusBar == s.statusBarStart
      then s.configSaved.statusBarVisible else some s.prefs.statusBar
    -- following the macOS appearance: written once switched away from the file's value (default
    -- off), with the theme for each appearance once known by a name (`ThemeFollow.choiceName?`)
    autoDetectColorScheme :=
      if s.themeFollow.on == s.configSaved.autoDetectColorScheme.getD false
      then s.configSaved.autoDetectColorScheme else some s.themeFollow.on
    preferredDarkColorTheme :=
      (ThemeFollow.choiceName? s.themeFollow.dark .dark s.themeCustom?).orElse
        fun _ => s.configSaved.preferredDarkColorTheme
    preferredLightColorTheme :=
      (ThemeFollow.choiceName? s.themeFollow.light .light s.themeCustom?).orElse
        fun _ => s.configSaved.preferredLightColorTheme }

/-- The rule to follow the macOS appearance at start-up. If the theme file follows the appearance
(`#@ follow = on`, a pair), this is its own rule. Otherwise, it is the switch of the config, with
the remembered theme for each appearance. A name that stands for no theme keeps the default, Dark
2026 or Light 2026. -/
def followOfConfig (s : State) (c : UIConfig) : ThemeFollow :=
  if s.themeFollow.on then s.themeFollow else
  let pick (n? : Option String) (d : ThemeChoice) : ThemeChoice :=
    (n?.bind (ThemeFollow.choiceOfName? · s.themeCustom?)).getD d
  { on := c.autoDetectColorScheme.getD false,
    dark := pick c.preferredDarkColorTheme s.themeFollow.dark,
    light := pick c.preferredLightColorTheme s.themeFollow.light }

/-- Starts from a config read at start-up. `none` means `IDEIL_CONFIG=off`, and nothing is saved.
`some none` means that there is no file yet. -/
def withConfig (s : State) (cfg? : Option (Option UIConfig)) : State :=
  match cfg? with
  | none => s
  -- each shell keeps its pane defaults
  | some none => { s with configOn := true, configSaved := {} }
  | some (some raw) =>
    -- out-of-range values are clamped; `configSaved` keeps what the file said, so
    -- a clamped value is written back by the next debounced save
    let c := raw.clamp
    let s := { s with prefs := { s.prefs with
      sidebarWidth := max Layout.minSidebarWidth c.sidebarWidth,
      infoWidth := max Layout.minInfoWidth c.infoWidth, panelRows := c.panelRows,
      sidebar := c.sidebar.getD s.prefs.sidebar, infoview := c.infoview.getD s.prefs.infoview,
      splitWidth := c.splitWidth,
      -- the points when the file has them (`syncPanePts` checks them against the cells)
      sidebarPt := c.panePts.sidebar.getD 0, infoPt := c.panePts.info.getD 0,
      panelPt := c.panePts.panel.getD 0, splitPt := c.panePts.split.getD 0 } }
    { s with configOn := true, configSaved := raw, web := { s.web with frame? := raw.webFrame },
             bpAuto := { s.bpAuto with enabled := raw.blueprintAutoRebuild.getD true },
             mathPreview := raw.mathPreview.getD mathPreviewDefault,
             smoothScroll := raw.smoothScrolling.getD false,
             pasteWarning := raw.enableMultiLinePasteWarning.getD .auto,
             themeFollow := s.followOfConfig raw }

/-- True if the status bar shows at start-up. This is the `statusBarVisible` of the settings file,
or otherwise the default `dflt`. With `none` (the product), the status bar is hidden. The test build
has the `IDEIL_STATUS_BAR=on|off` hook, which the suites set to `on`. -/
def statusBarAtLaunch (cfg : Option Bool) (dflt : Option String) : Bool :=
  cfg.getD (dflt == some "on")

/-- `s` with the status bar as it shows at start-up (`statusBarAtLaunch`), kept as the value with
which `uiConfig` compares. -/
def withStatusBar (s : State) (dflt : Option String) : State :=
  let on := statusBarAtLaunch s.configSaved.statusBarVisible dflt
  { s with prefs := { s.prefs with statusBar := on }, statusBarStart := on }

/-- `(commandBar, commandBarMinCols)` for `IDEIL_COMMAND_BAR` (an `on`/`off` override) and the
shell. The bar is on in the GUI. In the terminal, it is on in windows of 100 columns or more, for
any value of `IDEIL_CHROME`. -/
def barPrefs (bar : Option String) (gui : Bool) : Bool × Nat :=
  match bar with
  | some "on" => (true, 0)
  | some "off" => (false, 0)
  | _ => if gui then (true, 0) else (true, 100)

/-- `s` with the command bar preferences of `barPrefs`. -/
def withBar (s : State) (bar : Option String) : State :=
  let (on, n) := barPrefs bar s.isGui
  { s with prefs := { s.prefs with commandBar := on, commandBarMinCols := n } }

/-- True if the VS Code chrome is on. `IDEIL_CHROME=on|off` forces it. Otherwise, the `chrome` of
the UI config decides, and otherwise the shell (on in the GUI, off in the terminal). -/
def chromeOn (env : Option String) (cfg : Option Bool) (gui : Bool) : Bool :=
  match env with
  | some "on" => true
  | some "off" => false
  | _ => cfg.getD gui

/-- `prefs.chrome` from `chromeOn` (each part on or off). -/
def withChrome (s : State) (env : Option String) : State :=
  { s with prefs :=
             { s.prefs with chrome := ChromePrefs.all
                              (chromeOn env s.configSaved.chrome s.isGui) } }

/-- The settings of `c` that a user switches, without the pane sizes, which follow the window. These
are the side bar, the infoview, the automatic rebuild of the blueprint and the math preview. Also
smooth scroll, the macOS appearance rule, the status bar and the paste warning's `never`. -/
def switched (c : UIConfig) : List (Option Bool) :=
  [c.sidebar, c.infoview, c.blueprintAutoRebuild, c.mathPreview, c.smoothScrolling, c.spaceMouse,
    c.autoDetectColorScheme, c.statusBarVisible,
    c.enableMultiLinePasteWarning.map (· == .never)]

/-- The milliseconds between the last change and the save. -/
def configDebounceMs : Nat := 2000

/-- The debounced save of the UI config. A changed config is kept with the time when it was first
seen in that shape. When it stays the same for `configDebounceMs` (or the app quits), it is saved.
Without a settings folder, there is no config file. Then the first change tells one time that IDEiL
keeps settings only until it quits. -/
def configKick (s : State) (quitting : Bool := false) : State × Array Cmd :=
  if !s.configOn then
    -- no settings folder: the first change of a setting says, once, that it lasts for this run
    -- (the settings the user switches; pane sizes also follow the window, so they do not count)
    if s.settingsNote.isEmpty || s.settingsSaid.contains "Settings are" then (s, #[]) else
    let cfg := s.uiConfig
    match s.settingsBase? with
    | none => ({ s with settingsBase? := some cfg }, #[])
    | some b =>
      if switched b == switched cfg then (s, #[]) else
      match s.noSettingsNote "Settings are" with
      | some (m, s) => (s.withMessage m, #[])
      | none => (s, #[])
  else
  let cfg := s.uiConfig
  match Debounce.decide (cfg == s.configSaved) s.configPending? cfg s.nowMs configDebounceMs
    quitting with
  | .idle => (s, #[])
  | .clearPending => ({ s with configPending? := none }, #[])
  | .wait p => ({ s with configPending? := some p }, #[])
  | .save => ({ s with configSaved := cfg, configPending? := none }, #[.io (.saveConfig cfg)])

/-- `AppMsg.configSaved`: no message when the save worked. -/
def configSavedMsg (s : State) (ok : Bool) (path : String := "~/.config/ideil-cad/config") :
    State × Array Cmd :=
  if ok then (s, #[]) else
  -- no file: no settings folder (said once), or the config switched off (`IDEIL_CONFIG=off`)
  if path.isEmpty then
    match s.noSettingsNote "Settings are" with
    | some (m, s) => s.say m
    | none => (s, #[])
  else s.say s!"Could not write the UI config ({path})"

/-- True if a drag on a border is in progress. -/
def resizing (s : State) : Bool :=
  match s.drag with
  | some .sidebarBorder | some .infoBorder | some .panelHeader => true
  | _ => false

/-- Presses on the borders (wide in the GUI), double-click resets, and the motion and release of a
resize drag. The value `none` means the usual handler. The body selection of the terminal panel
never starts here, only the header row and the two border columns. -/
def boundaryMouse (s : State) (m : Mouse) : Option (State × Array Cmd) :=
  if s.mode != .normal || s.overlay.isSome then none else
  match m.kind with
  | .drag | .release => if s.resizing then some (s.mouseEvent m) else none
  | .press =>
    if m.button != .left || m.mods.ctrl || m.mods.shift then none else
    let reset (p : LayoutPrefs) : State × Array Cmd :=
      ({ s with prefs := p, drag := none }.clampScroll, #[.redraw])
    match s.hitAt m.col m.row with
    | some .sidebarBorder =>
      some (if m.clicks ≥ 2 then reset { s.prefs with sidebarWidth := defaultSidebarWidth }
        else ({ s with drag := some .sidebarBorder }, #[]))
    | some .infoBorder =>
      some (if m.clicks ≥ 2 then reset { s.prefs with infoWidth := defaultInfoWidth }
        else ({ s with drag := some .infoBorder }, #[]))
    | some .panelHeader =>
      if m.clicks == 2 then some (reset { s.prefs with panelRows := none }) else none
    | _ => none
  | _ => none

end State

namespace RunCore

/-- A left press on the command bar (`run` is `Command.run`), or `none` in other places. When the
quick pick is open in the bar, a press on the center box keeps it. In other places on the bar, the
press first closes it. -/
def commandBarMouse (run : Command → State → State × Array Cmd) (s : State) (m : Mouse) :
    Option (State × Array Cmd) :=
  if s.mode != .normal || m.kind != .press || m.button != .left then none else
  let l := layout s
  let pick := match s.overlay with | some (.quickPick _) => true | _ => false
  if !(s.overlay.isNone || pick) then none else
  match l.barHit? m.col m.row with
  | none => if l.commandBar.contains m.col m.row then some (s, #[]) else none
  | some h =>
    if pick && h == .centre then some (s, #[]) else
    let s := { s with overlay := none }
    -- a glyph of a pane that is on but collapsed for lack of room says so and
    -- leaves the preference alone
    let tight (m : String) : State × Array Cmd := s.say m
    some <| match h with
      | .back => run .back s
      | .forward => run .forward s
      | .centre => run .quickOpen s
      | .menu => (s.openMenuBar m.col m.row, #[])  -- the `≡` menu
      | .sidebar =>
        if s.prefs.sidebar && l.sidebar.isEmpty then
          tight
            s!"Sidebar hidden: it needs a window at least {Layout.sidebarMinCols} columns \
              wide with room for the editor (now {s.cols})"
        else run .toggleSidebar s
      | .infoview =>
        if s.prefs.infoview && l.infoview.isEmpty then
          tight (if s.cur.kind == .themeEditor then "The infoview is hidden on the Color Theme tab"
            else if s.cur.kind == .welcome then "The infoview is hidden on the Welcome tab"
            else if s.cur.kind.isDiff then "The infoview is hidden on diff tabs"
            else
              s!"Infoview hidden: it needs a window at least {s.goalsMinCols} columns \
                wide (now {s.cols})")
        else run .toggleInfoview s
      | .panel =>
        if s.build.visible && l.panel.isEmpty then
          tight s!"Panel hidden: it needs a window at least 12 rows high (now {s.rows})"
        else if s.build.visible then s.hidePanel else run .problems s

end RunCore

end Ideil.UI
