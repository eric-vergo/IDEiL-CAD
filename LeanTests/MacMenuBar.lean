/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Stub
import IdeilGui.Loop
import IdeilGui.Menu
import LeanTests.Support.Check
import LeanTests.Support.TempDir
import LeanTests.Support.Events
import Ideil.UI.Panel

/-!
# macOS menu bar tests

Checks of the macOS menu bar (`docs/design/keys-and-menus.md`), run from
`LeanTests/Gui.lean`'s `main`: the menu table, `keySpec`, `encode`, the `AppMsg.command`
reducer arm and the stub backend's `buildMenu` / `pollMenu`.
-/

namespace MacMenuBar

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check withTempDir)

private def idOf (c : Command) : Nat := (Menu.flat.findIdx? (·.cmd == some c)).getD 0

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  -- the table: titled entries run a command or a native selector; every key label resolves
  let bad := Menu.flat.filter fun e =>
    if e.title.isEmpty then e.cmd.isSome || !e.native.isEmpty else
    (e.cmd.isNone && e.native.isEmpty) || (!e.label.isEmpty && Menu.keySpec e.label == "" &&
      !(e.label.contains ' ') && !(System.Platform.isOSX && e.label.startsWith "Ctrl-"))
  check "menus: every entry has a title and an action, every key resolves" bad.isEmpty
    s!"{bad.map (·.title)}"
  check "menus: App, File, Edit, View, Go, Lean, Part, Git, Blueprint, Terminal, Window, Help"
    (Menu.menus.map (·.1) ==
        #["IDEiL", "File", "Edit", "View", "Go", "Lean", "Part", "Git", "Blueprint", "Terminal",
          "Window", "Help"]) ""
  -- The File menu's layout (Open File / Folder / Recent, Close Folder; Go keeps Go to File…),
  -- Revert File, the Explorer group, Copy Path / Reveal in Sidebar, Close Other Tabs (Quit is the
  -- TUI's only)
  let fileTitles :=
      ((Menu.menus.find? (·.1 == "File")).map fun (_, es) => es.map (·.title)).getD #[]
  check "menus: File = New File, New Part…, Open File…, Open Folder…, …, Close Folder, —, Save, …"
    (fileTitles == #["New File", "New Part…", "Open File…", "Open Folder…", "Open Recent…",
      "Close Folder", "", "Save", "Save All", "Revert File", "Export STEP…",
      "Export for Printing…", "", "Explorer: New File…", "Explorer: New Folder…",
      "Explorer: Rename…", "Explorer: Delete…", "Explorer: Refresh", "", "Copy Path",
      "Reveal in Sidebar", "", "Restore from Recovery Copy", "", "Close Tab", "Close Other Tabs"] &&
     (Menu.flatWithMenu.any fun (m, e) => m == "Go" && e.cmd == some .quickOpen)) s!"{fileTitles}"
  check "menus: Quit runs Command.quit (IDEiL's confirmation), not terminate:"
    ((Menu.flat.find? (·.title == "Quit IDEiL")).bind (·.cmd) == some .quit) ""
  -- keySpec: modifier digit (1 Cmd, 2 Shift, 4 Option) then the key equivalent
  let ks := #[("Cmd-S", "1s"), ("Cmd-Shift-P", "3p"), ("Cmd-Alt-F", "5f"), ("Cmd--", "1-"),
    ("Cmd-=", "1="), ("F8", "0"), ("Shift-F8", "2"), ("F12", "0"),
    ("Alt-Left", "4"), ("Cmd-Shift-Enter", "3\r"), ("Cmd-K Cmd-P", ""), ("Esc b", ""),
    ("Cmd-Alt-H", "5h")]
  let wrong := ks.filter fun (l, w) => Menu.keySpec l != w
  check "mac menu: keySpec renders each menu label's key"
      wrong.isEmpty s!"{wrong.map fun (l, _) => (l, Menu.keySpec l)}"
  check "keySpec: keys macOS owns get none" (!System.Platform.isOSX || Menu.keySpec "Ctrl-H" == "")
      ""
  if System.Platform.isOSX then
    check "keyEquiv: Save is Cmd-S, Replace Cmd-Alt-F, Palette Cmd-Shift-P"
      (Menu.keyEquiv .save == "Cmd-S" && Menu.keyEquiv .findReplace == "Cmd-Alt-F" &&
       Menu.keyEquiv .palette == "Cmd-Shift-P") s!"{Menu.keyEquiv .findReplace}"
  -- encode: one line per entry, `menu\ttitle\tkeyspec\tid`
  let enc := Menu.encode
  let saveLine := enc[idOf .save]?.getD ""
  check "encode: one line per entry, ids are indices, natives name their selector"
    (enc.size == Menu.flat.size && enc.all (fun l => (l.splitOn "\t").length == 4) &&
     saveLine == s!"File\tSave\t{Menu.keySpec (Menu.keyEquiv .save)}\t{idOf .save}" &&
     enc.any (·.endsWith "\thide:")) saveLine
  -- the reducer: AppMsg.command saves; with the palette open it closes it first
  let ed : EditorDoc :=
      { doc := { path := "/tmp/menu-a.lean", dirty := true }, buf := Buffer.ofString "x" }
  let dirty : State := { docs := #[ed], cols := 120, rows := 30 }
  let (_, c1) := update dirty (.app (.command .save))
  check "mac menu: the save command message saves the file" (c1.contains .save) s!"{repr c1}"
  let (p, _) := update dirty (.key (.ctrl 'p') { ctrl := true, shift := true })
  let (q, _) := update p (.app (.command .toggleSidebar))
  check "a menu command closes the open palette, then runs"
    (p.overlay.isSome && q.overlay.isNone && q.prefs.sidebar != p.prefs.sidebar) ""
  let (h, _) := update dirty (.key (.fn 1) {})
  let (h2, _) := update { h with mode := .help } (.app (.command .gotoLine))
  check "a menu command leaves the key reference first" (h2.mode == .normal && h2.overlay.isSome) ""
  -- the loop: `run` builds the menu once; pollMenu ids become commands (zoom too)
  withTempDir fun tmp => do
    IO.FS.writeFile (tmp / "m.lean") "def m := 1\n"
    let r ← Stub.new 60 12
    r.closeRef.set true
    discard <| IdeilGui.run (Stub.backend r) #[tmp / "m.lean"]
    let builds := (← Stub.take r).filter (·.startsWith "menu build")
    check "menu build N logged once" (builds == #[s!"menu build {Menu.flat.size}"]) s!"{builds}"
    let r ← Stub.new 120 30
    let b := Stub.backend r
    let st ← initialState #[tmp / "m.lean"] "" 120 30
    let st := { st with isGui := true, prefs := { st.prefs with sidebar := true } }.ensureVisible
    r.menuRef.set #[idOf .toggleSidebar, 9999]
    let some sh ← step b {} { st } | check "menu step" false ""; return
    check "pollMenu: Toggle Sidebar from the menu (unknown ids ignored)" (!sh.st.prefs.sidebar) ""
    r.menuRef.set #[idOf .zoomIn]
    let some sh ← step b {} sh | check "menu zoom step" false ""; return
    check "pollMenu: View > Zoom In reloads the font" (sh.fontPx == 13 && (← r.fontRef.get) == 13)
        s!"{sh.fontPx}"

end MacMenuBar
