/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import IdeilGui.Stub
import IdeilGui.Loop
import IdeilGui.Menu
import IdeilGui.Script
import IdeilGui.Mouse
import Ideil.UI.MenuTree
import LeanTests.Support.Check
import LeanTests.Support.Events
import LeanTests.Support.Fixtures
import LeanTests.Support.Mouse
import Ideil.UI.Panel

/-!
# Menus by mouse and key

Menus everywhere, run from `LeanTests/Gui.lean`'s `main`: the macOS bar's layout
(`IdeilGui/Menu.lean` from `Ideil/UI/MenuTree.lean`), the coverage rule (every `Command` is in a
menu or a context menu, or on the exemption list below), the terminal's command-bar default, the
`≡` button and its two-level menu (geometry, mouse, keys, the parent level, the small-screen clip),
the status bar's right-press panel menu, and the cells of `tests/gui/menus_mouse.txt` and
`tests/scenarios/94_tui_menus.txt`.
-/

namespace MenusMouse

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (guiDocs Check evs keys)
open LeanTests.Support.Mouse (click mouse)

private def doc (p : String) (text : String) : EditorDoc :=
  { buf := Buffer.ofString text, doc := { path := p, existed := true, displayName := p } }
private def menu? (s : State) : Option ContextMenu :=
  match s.overlay with | some (.contextMenu m) => some m | _ => none
private def menuTitles (s : State) : List String :=
    ((menu? s).map fun m => m.items.toList.map (·.title)).getD []
private def menuRect (s : State) : Rect := ((menu? s).map (·.rect)).getD {}
private def menuSel (s : State) : Nat := ((menu? s).map (·.sel)).getD 999
private def parentSel (s : State) : Option Nat := (menu? s).bind fun m => m.parent?.map (·.sel)
/-- The cell of menu row `title` (its first text column). -/
private def menuCell (s : State) (title : String) : Nat × Nat :=
  match menu? s with
  | some m =>
    match m.items.findIdx? (·.title == title) with
    | some i => (m.rect.x + 2, m.rect.y + i)
    | none => (0, 0)
  | none => (0, 0)
private def titlesOf (name : String) : Array String := (MenuTree.guiEntries name).map (·.title)
private def tuiTitles (name : String) : Array String := (MenuTree.items false name).map (·.title)

/-- The terminal at its defaults (no `IDEIL_COMMAND_BAR`, no `IDEIL_CHROME`): the bar is on at 100+
columns. A project `/p` with `Main.lean` (the scenario's file). -/
def tui (cols := 120) (rows := 40) : State :=
  let s : State := { docs := #[doc "/p/Main.lean" "def main : IO Unit := pure ()\n"], cols, rows }
  let s := { s with tree := FileTree.ofRoot "/p" "/" }
  ((s.withBar none).withChrome none).ensureVisible

/-- The GUI the script runs at: 140×40, the sidebar, the command bar and the chrome on. -/
def gui (cols := 140) (rows := 40) : State :=
  guiDocs #[doc "/w/ok.lean" "theorem t : True := trivial\n"] cols rows

/-- The commands reachable from a context menu (`ContextMenu.for*`, every variant with its options
on): `.command c` rows and the tab menu's `.tabThen _ c` rows. -/
def ctxItems (isGui : Bool) : Array MenuItem :=
  ContextMenu.forText true true isGui true (quickFix := true) (markdown := true) ++
  ContextMenu.forTree "/w/a.lean" false isGui ++ ContextMenu.forTree "/w" true isGui ++
      ContextMenu.forTreeEmpty isGui "/w" ++
  ContextMenu.forTab 0 true isGui true (markdown := true) (path := some "/w/a.lean") ++
  ContextMenu.forPanel (some 0) ++ ContextMenu.forTerminal isGui true ++
      ContextMenu.forInfoview isGui ++
  ContextMenu.forBar isGui ++ ContextMenu.forPalette (some ("t", "k")) ++
  ContextMenu.forStatusFile 0 "/w/a.lean" isGui true ++ ContextMenu.forStatusBranch isGui ++
  ContextMenu.forStatusCheck "c" isGui ++ ContextMenu.forGitHunk 0 isGui ++
  ContextMenu.forCrumbFile "/w/a.lean" #[] isGui ++ ContextMenu.forStatusPanel isGui ++
  ContextMenu.forCad true isGui (bodies := true)

private def ctxCommands : Array Command :=
  (ctxItems true ++ ctxItems false).filterMap fun it =>
    match it.action with | .command c => some c | .tabThen _ c => some c | _ => none

/-- The commands with no menu entry, each with its one-word reason: `cursor` / `editing` (the
word motions and deletions: typing's own), `focus` (a click on a pane), `drag` (a border drag),
`mouse` (the right button itself), `hidden` (a prompt's accept, `Command.hidden`), `button` (a
panel's or the theme editor's own button). -/
def exempt : Array (Command × String) := #[
  (.manageMenu, "the activity bar gear's menu itself"),
  (.wordLeft, "cursor"), (.wordRight, "cursor"), (.deleteWordLeft, "editing"),
  (.deleteWordRight, "editing"),
  (.copyLineUp, "editing (VS Code's Selection menu, which IDEiL has not)"),
  (.indentLines, "editing"), (.outdentLines, "editing"),
  (.focusNext, "focus"), (.focusPrev, "focus"),
  (.sidebarNarrower, "drag"), (.sidebarWider, "drag"), (.infoviewWider, "drag"),
  (.infoviewNarrower, "drag"),
  (.contextMenu, "mouse"),
  (.acceptPathPick, "hidden"), (.treeOpAccept, "hidden"),
  (.panelTabsMore, "hidden: the panel header's overflow button"),
  (.scratchRun, "button"), (.scratchClear, "button"), (.scratchHistory, "button"),
  (.resetTheme, "button"),
  (.blueprintAutoRebuildToggle, "palette; the blueprint status item's menu while stale"),
  -- the Search tab's header
  (.searchToggleCase, "button"), (.searchToggleWord, "button"), (.searchToggleRegex, "button"),
  (.toggleMathPreview, "palette (an experimental setting)"),
  (.toggleSpaceMouse, "palette (a CAD setting)"),
  (.cadSelectFeature, "palette"),
  (.cadTurnLeft, "button in the corner of the picture"),
  (.cadTurnRight, "button in the corner of the picture"),
  (.cadZoomIn, "button in the corner of the picture"),
  (.cadZoomOut, "button in the corner of the picture"),
  (.cadFeatureReconnect, "palette; the button of the dialog that Delete Feature opens"),
  (.cadFormDrop, "palette; the button of the dialog that asks about an open form"),
  (.cadLoftKind, "palette; Quick Fix… at the call has the same choices"),
  (.toggleSmoothScrolling, "palette (a setting, as VS Code's editor.smoothScrolling)"),
  (.trustManage, "palette; the restricted-mode banner's Trust…"),
  (.trustGrant, "hidden: the trust prompt's Trust button"),
  (.cadRibbonMore, "hidden: the overflow button of the CAD layout's ribbon"),
  (.libraryAccept, "hidden: the Library dialogs' accept button"),
  (.showEngineWorkers, "palette; the engine status item's hover shows the same list"),
  (.showRecentMessages, "palette; a press on the terminal's message line; the toast's hover"),
  (.blueprintExtract, "palette; the generated site's entry point is Blueprint: Open"),
  (.blueprintCodeSite, "palette; Blueprint: Open opens it in a project without a Verso blueprint"),
  (.blueprintScaffold, "palette; it writes a new folder, from the generated site it reads"),
  (.blueprintMigrateComparator, "palette; a refused generation's message line names it"),
  (.changeEol, "palette; the status bar's LF / CRLF item (VS Code has no menu entry for it)"),
  (.cadRing 0, "mouse"), (.cadRing 1, "mouse"), (.cadRing 2, "mouse")] ++
  -- the parts and sketch mode of a CAD view; the view's own menu has those that are ready
  Command.all.filterMap fun c =>
    if (c.isCadSelect || c.isCadSketch || c matches .cadLoft _) && !ctxCommands.contains c then
      some (c, "palette, in a CAD view") else none

/-- The menus of the terminal's `≡` menu: those that have an entry for it. -/
private def tuiMenus : List String := ((MenuTree.topItems false).map (·.title)).toList

private def part1 (check : Check) : IO Unit := do
  -- 1. the bar and the tree
  check "bar: IDEiL, File, Edit, View, Go, Lean, Part, Git, Blueprint, Terminal, Window, Help"
    (Menu.menus.map (·.1) ==
        #["IDEiL", "File", "Edit", "View", "Go", "Lean", "Part", "Git", "Blueprint", "Terminal",
          "Window", "Help"]) s!"{Menu.menus.map (·.1)}"
  check "tree: the command menus in bar order"
      (MenuTree.names ==
        #["File", "Edit", "View", "Go", "Lean", "Part", "Git", "Blueprint", "Terminal", "Help"]) ""
  check
      "Lean = Build Project, Cancel Build, Restart Engine | Quick Fix…, Show Hover, Rename \
            Symbol | Comparator: Audit, Compare With… | Scratchpad"
    (titlesOf "Lean" ==
        #["Build Project", "Cancel Build", "Restart Engine", "", "Quick Fix…", "Show Hover",
          "Rename Symbol", "",
      "Comparator: Audit", "Compare With…", "", "Scratchpad"]) s!"{titlesOf "Lean"}"
  check "Git = Commit…, Stash, Refresh | Diff with HEAD"
      (titlesOf "Git" == #["Commit…", "Stash", "Refresh", "", "Diff with HEAD"])
      s!"{titlesOf "Git"}"
  check "Terminal = New Shell, Kill Shell, Toggle Terminal"
      (titlesOf "Terminal" == #["New Shell", "Kill Shell", "Toggle Terminal"]) ""
  check
      "Blueprint = Build, Build and Serve, Stop Server | Open, Open in Web View, Open in \
            Browser, Reveal in Blueprint | Ready to Prove, Sorry Tracker"
    (titlesOf "Blueprint" ==
        #["Build", "Rebuild (force)", "Build and Serve", "Stop Server", "", "Open",
          "Open in Web View", "Open in Browser", "Reveal in Blueprint", "", "Ready to Prove",
          "Sorry Tracker"]) ""
  let edit := titlesOf "Edit"
  check
      "Edit: Replace One / All, Toggle Match Case, Run Last Search Again, Duplicate / Move \
            Line, Trigger Completion; no Quick Fix"
    (["Replace One", "Replace All", "Find: Toggle Match Case", "Run Last Search Again",
          "Duplicate Line", "Move Line Up", "Move Line Down", "Trigger Completion"].all
          edit.contains &&
     !edit.contains "Quick Fix…") s!"{edit}"
  let view := titlesOf "View"
  check
      "View: Pin / Unpin Infoview, Error Lens, Unicode Abbreviations, Scrollbars, the theme \
            group, the image commands, the split group; no Build"
    (["Pin / Unpin Infoview", "Error Lens", "Unicode Abbreviations", "Scrollbars", "Color Theme…",
          "Color Theme Editor", "Save Theme", "Dark+ Theme",
      "Dark Theme (16 Colours)", "Light+ Theme", "Custom Theme (theme.conf)", "Change Language \
            Mode…", "Image: Fit to Window", "Image: Actual Size",
      "Welcome", "Split Editor Right", "Join Editors", "Focus First Editor Group", "Focus Second \
            Editor Group", "Focus Other Editor Group",
      "Move Tab to Other Group", "Open to the Side", "Open URL in Web View…", "Close Web \
            View"].all view.contains &&
     !view.contains "Build Project" && !view.contains "Cancel Build" &&
     !view.contains "Redraw Screen") s!"{view}"
  let go := titlesOf "Go"
  check "Go: Find All References; Diff with HEAD moved to Git"
      (go.contains "Find All References" && !go.contains "Git: Diff with HEAD" &&
        go.contains "Go to File…") s!"{go}"
  let file := titlesOf "File"
  check
      "File: Revert File, the Explorer group, Copy Path, Reveal in Sidebar, Close Other Tabs; \
            no Quit in the bar (the app menu has it)"
    (["Revert File", "Explorer: New File…", "Explorer: New Folder…", "Explorer: Rename…",
          "Explorer: Delete…", "Explorer: Refresh", "Copy Path",
      "Reveal in Sidebar", "Close Other \
            Tabs"].all file.contains && !file.contains "Quit") s!"{file}"
  -- separators: never first, last or doubled in the bar's menus; titles unique per menu
  let tidy := MenuTree.names.all fun n =>
    let ts := titlesOf n
    ts.back? != some "" && ts[0]? != some "" &&
    (List.range ts.size).all (fun i => !(ts[i]? == some "" && ts[i + 1]? == some "")) &&
    (ts.filter (· != "")).toList.eraseDups.length == (ts.filter (· != "")).size
  check "bar menus: no leading / trailing / double separators, unique titles" tidy ""
  -- the terminal's rows: no separators, no GUI-only commands, Quit / Redraw Screen there (and not
  -- in the GUI's)
  check "≡ File ends with Quit (TUI), the bar's does not"
      ((tuiTitles "File").back? == some "Quit" && !(tuiTitles "File").contains "" &&
    !((MenuTree.items true "File").map (·.title)).contains "Quit") s!"{tuiTitles "File"}"
  check
      "≡ View (TUI): no Zoom / Scrollbars / Web View, ends with Redraw Screen; the GUI's has \
            Zoom and no Redraw"
    (!(tuiTitles "View").contains "Zoom In" && !(tuiTitles "View").contains "Scrollbars" &&
        !(tuiTitles "View").contains "Close Web View" &&
     (tuiTitles "View").back? == some "Redraw Screen" &&
     ((MenuTree.items true "View").map (·.title)).contains "Zoom In" &&
     !((MenuTree.items true "View").map (·.title)).contains "Redraw Screen") s!"{tuiTitles "View"}"
  check "≡ rows run their command"
      ((MenuTree.items false "Git").map (·.action) ==
        #[.command .gitCommit, .command .gitStash, .command .gitRefresh, .command .gitDiffHead]) ""
  check "≡ top level: one submenu row per menu; Part has nothing for the terminal"
      ((MenuTree.topItems true).map (·.action) == MenuTree.names.map (.submenu ·) &&
        (MenuTree.topItems false).map (·.title) == MenuTree.names.filter (· != "Part")) ""
  -- the encoded bar: ids are indices, the new menus' commands resolve
  let idOf (c : Command) : Nat := (Menu.flat.findIdx? (·.cmd == some c)).getD 0
  check
      "encode: one line per entry; Git ▸ Stash, Terminal ▸ New Shell, Lean ▸ Scratchpad resolve"
    (Menu.encode.size == Menu.flat.size && Menu.commandOf (idOf .gitStash) == some .gitStash &&
        Menu.commandOf (idOf .newTerminal) == some .newTerminal &&
     Menu.commandOf (idOf .scratchpad) == some .scratchpad &&
     (Menu.encode[idOf .gitStash]?.getD "").startsWith "Git\tStash\t") ""
  check "Script.parse: menu Lean Restart Engine / Git Refresh / Terminal New Shell"
    ((Script.parse
          "menu Lean Restart Engine\nmenu Git Refresh\nmenu Terminal New Shell\n").toOption.any
          (·.size == 3)) ""
  -- 2. coverage: every command is in the tree or a context menu, or exempt with a reason
  let covered (c : Command) : Bool := MenuTree.commands.contains c || ctxCommands.contains c
  let missing := Command.all.filter fun c => !covered c && !(exempt.any (·.1 == c))
  check "coverage: every Command is in a menu or a context menu, or on the exemption list"
      missing.isEmpty s!"missing: {missing.map (·.title)}"
  let stale := exempt.filter fun (c, _) => covered c
  check "coverage: no exempt command has a menu entry (the list stays honest)" stale.isEmpty
      s!"stale: {stale.map (·.1.title)}"
  check "coverage: every exempt command exists and has a reason"
      (exempt.all fun (c, r) => Command.all.contains c && !r.isEmpty) ""
  check "coverage: the hidden commands are exempt"
      (Command.all.all fun c => !c.hidden || exempt.any (·.1 == c)) ""
  check "coverage: the tree's commands are all listable (`Command.all`)"
      (MenuTree.commands.all Command.all.contains) ""
  -- 3. toggleScrollbars
  check "toggleScrollbars: GUI only, titled"
      (Command.toggleScrollbars.guiOnly && Command.toggleScrollbars.title ==
        "View: Toggle Scrollbars" && Command.all.contains .toggleScrollbars) ""
  let g := gui
  let (g1, _) := evs g [.app (.command .toggleScrollbars)]
  let (g2, _) := evs g1 [.app (.command .toggleScrollbars)]
  check "toggleScrollbars: off then on again (the chrome part)"
      (g.prefs.chrome.scrollbars && !g1.prefs.chrome.scrollbars && g1.message == "Scrollbars off" &&
        g2.prefs.chrome.scrollbars && !g1.scrollbarsOn) g1.message
  let (t1, _) := evs tui [.app (.command .toggleScrollbars)]
  check "toggleScrollbars in the terminal: a message, nothing changes"
      (t1.message.startsWith "Scrollbars are drawn in the GUI only" && t1.prefs.chrome ==
        tui.prefs.chrome) t1.message

private def part2 (check : Check) : IO Unit := do
  -- 4. the terminal's command-bar default
  check
      "barPrefs: the terminal gets the bar at 100+ columns whatever IDEIL_CHROME says; off \
            still disables; the GUI unchanged"
    (State.barPrefs none false == (true, 100) &&
     State.barPrefs (some "off") false == (false, 0) &&
     State.barPrefs (some "on") false == (true, 0) &&
     State.barPrefs none true == (true, 0) && State.barPrefs (some "off") true ==
     (false, 0)) ""
  let t := tui
  let l := layout t
  check "TUI 120×40 by default: the bar on row 0, the text one row lower"
      (l.commandBar == ⟨0, 0, 120, 1⟩ && l.text.y == 1 && !t.prefs.chrome.statusItems)
      s!"{repr l.commandBar}"
  check "TUI 99×40 / 80×24: no bar"
      ((layout (tui 99 40)).commandBar.isEmpty && (layout (tui 80 24)).commandBar.isEmpty) ""
  -- 5. the `≡` button
  check "bar hits: ◀ 0..2, ▶ 3..4, ≡ 5..7, the box from its x"
      (l.barHit? 1 0 == some .back && l.barHit? 4 0 == some .forward && l.barHit? 5 0 ==
        some .menu &&
    l.barHit? 6 0 == some .menu && l.barHit? 7 0 == some .menu && l.barHit? 8 0 == none &&
    l.barHit? l.barBox.x 0 == some .centre && Layout.barMenuCol == 6) ""
  let scr := render t 120 40
  check "draw: ` ◀ ▶  ≡` on row 0, the box with `Main.lean — p`"
      ((scr.rowText 0).startsWith " ◀ ▶  ≡" && ((scr.rowText 0).splitOn "Main.lean — p").length > 1)
      (scr.rowText 0)
  let (m1, _) := evs t (click 6 0)
  check "≡ press: the menu names on rows 1..9 at x 6, width 11, from the bar"
      (menuTitles m1 == tuiMenus && menuRect m1 == ⟨6, 1, 11, 9⟩ &&
    ((menu? m1).map (·.«from»)) == some .commandBar && (menu? m1).any (·.parent?.isNone))
    s!"{repr (menuRect m1)} {menuTitles m1}"
  let scr1 := render m1 120 40
  check "draw: the rows read `File` … `Terminal`; `≡` in accent"
      ((scr1.rowText 1).startsWith "   1   File" &&
        ((scr1.rowText 8).splitOn "Terminal").length > 1 &&
    (scr1.get 0 6).ch == '≡' && (scr1.get 0 6).style != (scr.get 0 6).style) (scr1.rowText 1)
  -- the Lean row opens its submenu beside the parent (x 17, from row 5), the parent kept with Lean
  -- selected
  let leanCell := menuCell m1 "Lean"
  check "≡ Lean row cell (8, 5)" (leanCell == (8, 5)) s!"{leanCell}"
  let (m2, _) := evs m1 (click leanCell.1 leanCell.2)
  check "submenu Lean: the TUI rows, x 17 y 5, parent sel 4 kept drawn"
      (menuTitles m2 == (tuiTitles "Lean").toList && (menuRect m2).x == 17 && (menuRect m2).y ==
        5 &&
    (menuRect m2).h == 9 && parentSel m2 == some 4 && ((menu? m2).map (·.parentRect)) ==
    some (⟨6, 1, 11, 9⟩ : Rect)) s!"{repr (menuRect m2)} {menuTitles m2}"
  let scr2 := render m2 120 40
  check
      "draw: the parent and the submenu side by side (`Lean` then `Build Project` on row 5), \
            `Restart Engine` on row 7"
    (((scr2.rowText 5).splitOn "Lean").length > 1 &&
        ((scr2.rowText 5).splitOn "Build Project").length > 1 &&
        ((scr2.rowText 7).splitOn "Restart Engine").length > 1 &&
     scr2.cursor.isNone) (scr2.rowText 7)
  let reCell := menuCell m2 "Restart Engine"
  check "Restart Engine cell (19, 7)" (reCell == (19, 7)) s!"{reCell}"
  let (m3, c3) := evs m2 (click reCell.1 reCell.2)
  check "a submenu row runs its command and closes everything"
      (m3.overlay.isNone && c3.contains .restartEngine && m3.message == "Restarting engine")
      s!"{repr c3}"
  -- a press on another parent row switches the submenu; the GUI's motion over a parent row too
  let gitCell := menuCell m1 "Git"
  let (m4, _) := evs m2 (click gitCell.1 gitCell.2)
  check "a press on the parent's Git row: the Git submenu (parent sel 5)"
      (menuTitles m4 == (tuiTitles "Git").toList && parentSel m4 == some 5 && (menuRect m4).y == 6)
      s!"{menuTitles m4}"
  let (m5, _) := evs m2 [mouse .drag gitCell.1 gitCell.2 .none]
  check "motion over the parent's Git row (GUI pointer) switches too"
      (menuTitles m5 == (tuiTitles "Git").toList && parentSel m5 == some 5) ""
  let (m5b, _) := evs m5 [mouse .drag ((menuRect m5).x + 2) ((menuRect m5).y + 2) .none]
  check "motion over a submenu row selects it" (menuSel m5b == 2 && parentSel m5b == some 5)
      s!"{menuSel m5b}"
  -- `≡` again closes (and nothing reopens); a press outside closes and acts
  let (m6, _) := evs m2 (click 6 0)
  check "≡ while open: closes" (m6.overlay.isNone) ""
  let (m6b, _) := evs m6 (click 6 0)
  check "≡ once more: reopens" ((menu? m6b).isSome) ""
  let (m7, _) := evs m2 (click 60 20)
  check "a press outside closes the menu (the press acts: the cursor moved)"
      (m7.overlay.isNone && m7.buf.cur != t.buf.cur) ""
  -- keys: Down ×4, Right opens Lean, Down ×2, Enter runs; Left goes back; Right from a plain row:
  -- the next menu; Esc closes
  let (k1, _) := keys m1 [.down, .down, .down, .down]
  check "keys: Down ×4 selects Lean" (menuSel k1 == 4 && (menu? k1).any (·.parent?.isNone))
      s!"{menuSel k1}"
  let (k2, _) := keys k1 [.right]
  check "keys: Right opens the Lean submenu"
      (menuTitles k2 == (tuiTitles "Lean").toList && parentSel k2 == some 4 && menuSel k2 == 0) ""
  let (k3, c3k) := keys k2 [.down, .down, .enter]
  check "keys: Down ×2, Enter runs Restart Engine"
      (k3.overlay.isNone && c3k.contains .restartEngine) s!"{repr c3k}"
  let (k4, _) := keys k2 [.left]
  check "keys: Left goes back to the parent level with Lean selected"
      (menuTitles k4 == tuiMenus && menuSel k4 == 4 &&
        (menu? k4).any (·.parent?.isNone)) ""
  let (k5, _) := keys k2 [.right]
  check "keys: Right on a plain row: the next menu (Git)"
      (menuTitles k5 == (tuiTitles "Git").toList && parentSel k5 == some 5) ""
  let (k5b, _) := keys k5 [.left, .right]
  check "keys: Left then Right reopens Git" (menuTitles k5b == (tuiTitles "Git").toList) ""
  let (k6, _) := keys k2 [.esc]
  check "keys: Esc closes everything" (k6.overlay.isNone) ""
  let (k7, _) := keys m1 [.left]
  check "keys: Left on the top level is swallowed (the cursor stays)"
      (menuTitles k7 == tuiMenus && k7.buf.cur == t.buf.cur) ""
  let (k8, _) := keys k2 [.endKey]
  check "keys: End selects the last row (Scratchpad)" (menuSel k8 == 8) s!"{menuSel k8}"
  let (k9, _) := keys m1 [.enter]
  check "keys: Enter on a menu name opens it (File)"
      (menuTitles k9 == (tuiTitles "File").toList && parentSel k9 == some 0) ""
  -- placement: the right edge, the clipped small screen
  let rr := t.submenuRect ⟨108, 1, 11, 8⟩ 0 (MenuTree.items false "Git")
  check "submenuRect at the right edge: to the parent's left" (rr.x + rr.w == 108 && rr.y == 1)
      s!"{repr rr}"
  let small := tui 120 12
  let (s1, _) := evs small (click 6 0)
  let (s2, _) := evs s1 (click (menuCell s1 "View").1 (menuCell s1 "View").2)
  -- The box is clipped to the screen but keeps every item: it scrolls
  check
      "120×12: the View submenu is clipped to the screen (12 rows from row 0) and scrolls"
      ((menuRect s2) == ⟨17, 0, (menuRect s2).w, 12⟩ &&
    (menuTitles s2).length == (tuiTitles "View").size && (tuiTitles "View").size > 12 &&
    ((menu? s2).map (·.overflow)) == some true) s!"{repr (menuRect s2)}"
  -- the GUI: the pointer is a hand over `≡`; the GUI rows keep Zoom
  let g := gui
  check "GUI pointer: a hand over ≡"
      (shapeAt g 6 0 == .pointingHand && shapeAt g 9 0 == .default) ""
  let (g1, _) := evs g (click 6 0)
  let (g2, _) := evs g1 (click (menuCell g1 "View").1 (menuCell g1 "View").2)
  check "GUI ≡ View: Zoom In there, no Redraw Screen"
      ((menuTitles g2).contains "Zoom In" && !(menuTitles g2).contains "Redraw Screen" &&
        (menuRect g2).x == 17) s!"{menuTitles g2}"

private def part3 (check : Check) : IO Unit := do
  -- 6. the status bar's right press: the panel menu, both bars
  let t := tui
  let (p1, _) := evs t (click 9 39 .right)
  check
      "status right press (TUI, plain bar, at 9): Problems / Build / Terminal / Search / Audit \
            / Sorries / Scratchpad / Key Reference above the bar"
    (menuTitles p1 ==
        ["Problems", "Build", "Terminal", "Search", "Audit", "Sorries", "Scratchpad",
          "Key Reference"] &&
     menuRect p1 == ⟨9, 31, (menuRect p1).w, 8⟩ && ((menu? p1).map (·.«from»)) == some .status)
     s!"{repr (menuRect p1)} {menuTitles p1}"
  let scrP := render p1 120 40
  check
      "draw: the panel menu's rows above the bar (`Problems` on row 31, `Key Reference` on row \
            38)"
    ((scrP.rowText 31).startsWith "          Problems" &&
        (scrP.rowText 38).startsWith "          Key Reference") (scrP.rowText 31)
  let (p2, _) := evs p1 (click (menuCell p1 "Problems").1 (menuCell p1 "Problems").2)
  check "panel menu: Problems shows the panel on its tab"
      (p2.overlay.isNone && p2.build.visible && p2.panel.tab == .problems &&
        !(layout p2).panel.isEmpty) ""
  let (p2b, _) := evs p2 (click 10 39 .right)
  let (p2c, _) := evs p2b (click (menuCell p2b "Problems").1 (menuCell p2b "Problems").2)
  check "panel menu: Problems again keeps it shown (no toggle off)"
      (p2c.build.visible && p2c.panel.tab == .problems && p2c.focus == .panel) ""
  let (p3, _) := evs p1 (click (menuCell p1 "Build").1 (menuCell p1 "Build").2)
  check "panel menu: Build shows the Build tab"
      (p3.build.visible && p3.panel.tab == .build && p3.focus == .panel) ""
  let (p4, _) := evs p1 (click (menuCell p1 "Terminal").1 (menuCell p1 "Terminal").2)
  check "panel menu: Terminal shows the terminal tab (Toggle Terminal)"
      (p4.build.visible && p4.panel.tab == .terminal) ""
  let (p5, _) := evs p1 (click (menuCell p1 "Scratchpad").1 (menuCell p1 "Scratchpad").2)
  check "panel menu: Scratchpad shows the scratch tab"
      (p5.build.visible && p5.panel.tab == .scratch) ""
  let (p6, _) := evs p1 (click (menuCell p1 "Key Reference").1 (menuCell p1 "Key Reference").2)
  check "panel menu: Key Reference opens the key reference" (p6.mode == .help) ""
  let (p7, _) := evs p1 (click (menuCell p1 "Search").1 (menuCell p1 "Search").2)
  check "panel menu: Search shows the Search tab" (p7.build.visible && p7.panel.tab == .search)
      ""
  let (p8, _) := evs p1 (click (menuCell p1 "Sorries").1 (menuCell p1 "Sorries").2)
  check "panel menu: Sorries shows the Sorries tab"
      (p8.build.visible && p8.panel.tab == .sorries) ""
  let (p10, _) := evs p1 (click (menuCell p1 "Audit").1 (menuCell p1 "Audit").2)
  check "panel menu: Audit shows its tab" (p10.panel.tab == .audit && p10.build.visible) ""
  let (p11, _) := evs p1 [.key .esc {}]
  check "panel menu: Esc closes it" (p11.overlay.isNone) ""
  -- the chrome bar (GUI) and the small terminal (80×24, no bar)
  let g := gui
  let (q1, _) := evs g (click 60 39 .right)
  check "status right press (GUI, chrome bar) at (60, 39): the same menu, rows 31..38 at x 60"
      (menuTitles q1 == menuTitles p1 && menuRect q1 == ⟨60, 31, (menuRect q1).w, 8⟩)
      s!"{repr (menuRect q1)}"
  let small := tui 80 24
  let (r1, _) := evs small (click 10 23 .right)
  let (r2, _) := evs r1 (click (menuCell r1 "Problems").1 (menuCell r1 "Problems").2)
  -- Without the bar the menu has a first row `Menu ▸` (the menu tree)
  check "80×24 (no bar): the status menu is the mouse path to the panel"
      (menuTitles r1 == "Menu" :: menuTitles p1 && r2.build.visible && r2.panel.tab == .problems)
      s!"{menuTitles r1}"
  -- a status item's left press is unchanged (the file item's own menu)
  let (u1, _) := evs g (click 60 39)
  check "a left press on the chrome bar's items keeps its own meaning"
      (menuTitles u1 != menuTitles p1) ""

private def part4 (check : Check) : IO Unit := do
  -- 7. the GUI script `tests/gui/menus_mouse.txt` (140×40): its named targets, and the same
  -- presses on the cell GUI's cells replayed through `update`
  let script ← IO.FS.readFile "tests/gui/menus_mouse.txt"
  let has (step : String) : Bool := (script.splitOn ("\n" ++ step ++ "\n")).length > 1
  let pin (name : String) (step : String) : IO Unit :=
      check s!"script: {name}: `{step}`" (has step) "not in tests/gui/menus_mouse.txt"
  let g := gui
  pin "≡" "mouse press @title.menu"
  let (g1, _) := evs g (click 6 0)
  let leanCell := menuCell g1 "Lean"
  pin "the Lean row" "mouse press @menu.item:Lean"
  let (g2, _) := evs g1 (click leanCell.1 leanCell.2)
  let reCell := menuCell g2 "Restart Engine"
  pin "Restart Engine" "mouse press @menu.item:Restart_Engine"
  let (g3, c3) := evs g2 (click reCell.1 reCell.2)
  check "script: ≡ → Lean → Restart Engine restarts"
      (g3.overlay.isNone && c3.contains .restartEngine) ""
  pin "Git ▸ Refresh from the bar" "menu Git Refresh"
  pin "Terminal ▸ New Shell from the bar" "menu Terminal New Shell"
  let (g4, c4) := evs g3 [.app (.command .newTerminal)]
  check "script: Terminal ▸ New Shell shows the terminal tab and spawns"
      (g4.panel.tab == .terminal && g4.build.visible && c4.any fun c =>
        match c with | .io (.spawnShell ..) => true | _ => false) s!"{repr c4}"
  pin "status bar right press" "mouse press @status:problems right"
  let (g5, _) := evs g4 (click 60 39 .right)
  let buildCell := menuCell g5 "Build"
  pin "Build" "mouse press @menu.item:Build"
  let (g6, _) := evs g5 (click buildCell.1 buildCell.2)
  check "script: the panel menu's Build shows the Build tab"
      (g6.panel.tab == .build && g6.build.visible && g6.overlay.isNone) ""
  let steps := (Script.parse script).toOption.getD #[]
  -- (`expect` and `probe` read the state: no input)
  check "script: parses, mouse-only steps, checked by expect"
      (steps.size > 10 && (script.splitOn "\nexpect ").length > 6 &&
      (script.splitOn "\n").all fun ln =>
    let w := (ln.trimAscii.toString.splitOn " ").head!
    w.isEmpty || w.startsWith "#" ||
    ["wait", "move", "mouse", "menu", "resize", "shot", "quit", "expect", "probe"].contains w)
    (match Script.parse script with | .ok st => s!"{st.size} steps" | .error e => e)
  -- 8. the pty scenario `tests/scenarios/94_tui_menus.txt` (120×40, the defaults): its 1-based
  -- cells
  let scn ← IO.FS.readFile "tests/scenarios/94_tui_menus.txt"
  let hasL (step : String) : Bool := (scn.splitOn ("\n" ++ step ++ "\n")).length > 1
  let pinS (name : String) (step : String) : IO Unit :=
      check s!"pty: {name}: `{step}`" (hasL step) "not in tests/scenarios/94_tui_menus.txt"
  let t := tui
  pinS "≡ (0-based 6 0)" "click 7 1"
  let (t1, _) := evs t (click 6 0)
  let lc := menuCell t1 "Lean"
  pinS "the Lean row" s!"click {lc.1 + 1} {lc.2 + 1}"
  let (t2, _) := evs t1 (click lc.1 lc.2)
  let sc := menuCell t2 "Scratchpad"
  pinS "Scratchpad" s!"click {sc.1 + 1} {sc.2 + 1}"
  let (t3, _) := evs t2 (click sc.1 sc.2)
  check "pty: Lean ▸ Scratchpad shows the scratch tab"
      (t3.panel.tab == .scratch && t3.build.visible && t3.overlay.isNone) ""
  pinS "status right press" "click 10 40 right"
  let (t4, _) := evs t3 (click 9 39 .right)
  let pc := menuCell t4 "Problems"
  pinS "Problems" s!"click {pc.1 + 1} {pc.2 + 1}"
  let (t5, _) := evs t4 (click pc.1 pc.2)
  check "pty: the panel menu's Problems" (t5.panel.tab == .problems && t5.build.visible) ""
  check "pty: the scenario runs at the defaults (unenv IDEIL_COMMAND_BAR) and reads the ≡ row"
      (hasL "unenv IDEIL_COMMAND_BAR" && (scn.splitOn "≡").length > 1) ""
  let scr1 := render t1 120 40
  let scr2 := render t2 120 40
  check
      "pty: the rows the scenario expects (row 1 `   1   File      IO Unit := pure ()`, row 5 \
            `Lean  Build Project`, row 13 `Scratchpad`)"
    ((scr1.rowText 1).startsWith "   1   File      IO Unit := pure ()" &&
        (scr1.rowText 5).startsWith "       Lean" &&
        (scr1.rowText 8).startsWith "       Terminal" &&
     (scr2.rowText 5).startsWith "       Lean       Build Project" &&
     (scr2.rowText 13).startsWith "                  Scratchpad")
     s!"{scr1.rowText 1}|{scr2.rowText 5}|{scr2.rowText 13}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  part1 check; part2 check; part3 check; part4 check

end MenusMouse
