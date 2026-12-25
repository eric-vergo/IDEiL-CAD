/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Menu
import Ideil.UI.Config

/-!
# Feature registry dump

The feature registry as data, for `scripts/feature-coverage.sh` (`lake exe ideil-features`). One
tab-separated line per registered feature, read straight from the tables that dispatch them, so
the coverage matrix (`docs/FEATURES.md`) cannot drift from the code:

* `command <key> <title> <flags>`: every `Command.all` entry (`Command.key`, the palette title;
  flags `gui` = `Command.guiOnly`, `hidden` = `Command.hidden`, `-` otherwise);
* `menu <Menu> <Title> <target> <shell>`: every entry of the macOS menu bar
  (`IdeilGui.Menu.flatWithMenu`: the native `IDEiL` / `Window` menus and the shared tree) and the
  terminal-only rows of `Ideil.UI.MenuTree` (`tuiOnly`); `target` is the command key or
  `native:<selector>`, `shell` `gui`, `tui` or `both`;
* `key <label> <command> <scope> <shell> <app> <tui>`: every binding of `KeyMap.table` and of
  `KeyMap.chords` (chord labels already carry the `Ctrl-K` prefix), deduplicated on label and
  command, then `<app label>` (`KeyMap.appLabel`, `-` when the macOS app does not have it) and
  `tui` / `-` (the terminal has it);
* `config <key>`: every key `UIConfig.toLines` writes for a config with every optional field set.

Not a default target (only the coverage script builds it).
-/

open Ideil.UI

private def scopeName : Scope → String
  | .any => "any" | .editor => "editor" | .sidebar => "sidebar"
  | .row => "row"

/-- Prints the registry, one tab-separated line per feature. -/
def main : IO Unit := do
  for c in Command.all do
    let flags := if c.hidden then "hidden" else if c.guiOnly then "gui" else "-"
    IO.println s!"command\t{c.key}\t{c.title}\t{flags}"
  -- the macOS menu bar (separators skipped); an entry of the shared tree that the terminal's
  -- menu also lists (not GUI-only) is `both`
  for (m, e) in IdeilGui.Menu.flatWithMenu do
    if e.title.isEmpty then continue
    let target := match e.cmd with
      | some c => c.key
      | none => s!"native:{e.native}"
    let inTree := (MenuTree.entries m).any fun d => d.title == e.title
    let shell := match e.cmd with
      | some c => if inTree && !c.guiOnly then "both" else "gui"
      | none => "gui"
    IO.println s!"menu\t{m}\t{e.title}\t{target}\t{shell}"
  for (m, es) in MenuTree.menus do
    for d in es do
      if d.tuiOnly && !d.title.isEmpty then
        IO.println s!"menu\t{m}\t{d.title}\t{(d.cmd.map Command.key).getD "-"}\ttui"
  let mut seen : Array (String × String) := #[]
  let all := KeyMap.table ++ KeyMap.chords
  for b in all do
    let label := b.label
    if seen.contains (label, b.cmd.key) then continue
    seen := seen.push (label, b.cmd.key)
    -- every row of this label and command (a macOS-only row and the terminal's row can share
    -- them, as Go to Line's `Ctrl-G`): the label in the macOS app (`-`: not there), whether the
    -- terminal has it, and `gui` only when every such row is
    let same := all.filter fun x => x.label == label && x.cmd == b.cmd
    let app := ((same.filterMap KeyMap.appLabel)[0]?).getD "-"
    let tui := if same.any fun x => !x.gui && x.inShell false then "tui" else "-"
    IO.println s!"key\t{label}\t{b.cmd.key}\t{scopeName b.scope}\t\
      {if same.all (·.gui) then "gui" else "both"}\t{app}\t{tui}"
  let base : UIConfig := {}
  let full : UIConfig :=
    { base with panelRows := some 1, sidebar := some true, infoview := some true }
  let full : UIConfig := { full with chrome := some true, splitWidth := 1 }
  let full : UIConfig := { full with webFrame := some (0, 0, 1, 1) }
  let full : UIConfig := { full with blueprintAutoRebuild := some true }
  let full : UIConfig := { full with spaceMouse := some true }
  let full : UIConfig :=
    { full with rings := #[some "", some "", some ""]
                ringLook := ringLookKeys.map fun (_, f) => (f, 1) }
  let full : UIConfig := { full with mathPreview := some true, askToSaveOnQuit := some true }
  let full : UIConfig := { full with statusBarVisible := some true, fileIcons := some "drawn" }
  let full : UIConfig := { full with enableMultiLinePasteWarning := some .never }
  let full : UIConfig :=
    { full with panePts := { sidebar := some 1, info := some 1, panel := some 1, split := some 1 } }
  for l in full.toLines do
    IO.println s!"config\t{((l.splitOn " = ").headD l)}"
