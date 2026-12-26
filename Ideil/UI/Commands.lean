/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Core.CadOps
import Ideil.UI.CadReady
import Ideil.UI.CadLoftKind
import Ideil.UI.CadSketchKind

/-!
# Commands

The closed list of editor commands. Each key binding (`Ideil.UI.KeyMap`), the command palette and
the key reference name a `Command`. `Command.run` does what a command does
(`Ideil/UI/Run.lean`, which tries the handlers of `Ideil/UI/RunCore.lean` and of the other `Run*`
modules in turn). This file imports only two modules that import nothing, so that `State` can refer
to commands (the `onAccept` of `QuickPick.Mode.input`).
-/

namespace Ideil.UI

/-- An editor command. The docstring of a constructor gives its palette title (`Command.title`),
or tells what the command does. The comments above a group tell what the group does. -/
inductive Command where
  /-- File: Save. -/
  | save
  /-- Quit. -/
  | quit
  /-- Undo. -/
  | undo
  /-- Redo. -/
  | redo
  /-- Redraw Screen. -/
  | redraw
  /-- Lean: Restart Engine. -/
  | restartEngine
  /-- Lean: Build Project (lake build). -/
  | build
  /-- Cut. -/
  | cut
  /-- Copy. -/
  | copy
  /-- Paste. -/
  | paste
  /-- Select All. -/
  | selectAll
  /-- Find. -/
  | find
  /-- Replace. -/
  | findReplace
  /-- Find Next. -/
  | findNext
  /-- Find Previous. -/
  | findPrev
  /-- Replace One. -/
  | replaceOne
  /-- Replace All. -/
  | replaceAll
  /-- Go to Line… -/
  | gotoLine
  /-- Show All Commands. -/
  | palette
  /-- Go to File… -/
  | quickOpen
  /-- Go to Symbol in File… -/
  | outline
  /-- Help: Key Reference. -/
  | help
  /-- Toggle Line Comment. -/
  | toggleComment
  /-- Fold. -/
  | fold
  /-- Unfold. -/
  | unfold
  /-- Toggle Fold. -/
  | toggleFold
  /-- Fold All. -/
  | foldAll
  /-- Unfold All. -/
  | unfoldAll
  /-- Lean Text / Rows: the file as rows, or as plain text. -/
  | toggleRows
  /-- Duplicate Line. -/
  | duplicateLine
  /-- Move Line Up. -/
  | moveLineUp
  /-- Move Line Down. -/
  | moveLineDown
  /-- Cursor Word Left. -/
  | wordLeft
  /-- Cursor Word Right. -/
  | wordRight
  /-- Delete Word Left. -/
  | deleteWordLeft
  /-- Delete Word Right. -/
  | deleteWordRight
  /-- Next Problem. -/
  | nextDiag
  /-- Previous Problem. -/
  | prevDiag
  /-- View: Problems. -/
  | problems
  /-- View: Toggle Sidebar. -/
  | toggleSidebar
  /-- Focus Next Pane. -/
  | focusNext
  /-- Lean: Toggle Infoview. -/
  | toggleInfoview
  /-- Infoview: Pin/Unpin. -/
  | pinInfoview
  /-- Go to Definition. -/
  | gotoDefinition
  /-- Go Back. -/
  | back
  /-- Go Forward. -/
  | forward
  /-- Show Hover. -/
  | hover
  /-- Find All References. -/
  | references
  /-- Rename Symbol. -/
  | rename
  /-- Trigger Completion. -/
  | completion
  /-- File: New File. -/
  | newFile
  /-- Close Tab. -/
  | closeTab
  /-- Next Tab. -/
  | nextTab
  /-- Previous Tab. -/
  | prevTab
  /-- Reveal in Sidebar. -/
  | revealInSidebar
  /-- Sidebar: Refresh. -/
  | refreshTree
  /-- View: Zoom In. -/
  | zoomIn
  /-- View: Zoom Out. -/
  | zoomOut
  /-- View: Reset Zoom. -/
  | zoomReset
  /-- Toggle Unicode Abbreviations. -/
  | toggleAbbrev
  -- Save all (`Cmd.saveAll`), the focus backwards (Shift-F6), the sidebar's width
  -- (Ctrl-Shift-Left / Right).
  /-- File: Save All. -/
  | saveAll
  /-- Focus Previous Pane. -/
  | focusPrev
  /-- Sidebar: Narrower. -/
  | sidebarNarrower
  /-- Sidebar: Wider. -/
  | sidebarWider
  /-- Replaces the buffer with its crash-recovery copy (`Ideil.Project.Recovery`). -/
  | restoreRecovery
  -- The context menu at the cursor (Shift-F10), close the other tabs, copy the active file's path.
  /-- Show Context Menu. -/
  | contextMenu
  /-- Close Other Tabs. -/
  | closeOtherTabs
  /-- File: Copy Path. -/
  | copyPath
  -- The Color Theme quick pick, save the theme file, the presets (Dark+ is the shell's own variant,
  -- `State.darkPreset`), the theme file's spec.
  /-- Preferences: Color Theme… -/
  | colorTheme
  /-- Preferences: Save Theme. -/
  | saveTheme
  /-- Preferences: Dark 2026 Theme (Reset). -/
  | resetThemeDark
  /-- Preferences: Light Theme. -/
  | themeLight
  /-- Preferences: Dark 16-Colour Theme. -/
  | themeDark16
  /-- Preferences: Custom Theme (theme.conf). -/
  | themeCustom
  -- Show / hide (and focus) the terminal panel; kill its shell.
  /-- View: Toggle Terminal. -/
  | toggleTerminal
  /-- Terminal: Kill Shell. -/
  | killTerminal
  -- The infoview's width from the keyboard (Ctrl-Alt-Left / Right).
  /-- Infoview: Wider. -/
  | infoviewWider
  /-- Infoview: Narrower. -/
  | infoviewNarrower
  /-- Shows or hides the error lens (palette only). -/
  | toggleErrorLens
  /-- View: Toggle Panel (the Cmd-J of VS Code). It hides the panel, or shows it on its tab. -/
  | togglePanel
  /-- The Manage menu of the activity bar gear, next to the gear (as in VS Code). -/
  | manageMenu
  -- Project-wide search and replace (the panel's Search tab).
  /-- Search: Find in Files… -/
  | findInFiles
  /-- Search: Replace in Files… -/
  | replaceInFiles
  -- Git (palette only).
  /-- Git: Commit… -/
  | gitCommit
  /-- Git: Stash. -/
  | gitStash
  /-- Git: Refresh. -/
  | gitRefresh
  -- The side-by-side diff against HEAD / another file, the Comparator audit.
  /-- Git: Diff with HEAD. -/
  | gitDiffHead
  /-- Compare: Active File with… -/
  | compareWith
  /-- Comparator: Audit Challenge vs Solution. -/
  | comparatorAudit
  -- The theme editor tab; reset the theme to the shell's Dark+ (from the editor).
  /-- Preferences: Color Theme Editor. -/
  | openThemeEditor
  /-- Preferences: Reset Theme. -/
  | resetTheme
  /-- The code actions of the cursor line (Alt-Enter, or Ctrl-. or Cmd-. in the GUI). -/
  | quickFix
  /-- Reloads the active file from disk, and discards its changes. -/
  | revertFile
  -- Open Folder / Open File (native dialog, else the path prompt), the recent projects and files,
  -- the Welcome tab, close the workspace folder; `acceptPathPick` is the path prompt's Enter
  -- (palette-hidden, `hidden`).
  /-- File: Open Folder… -/
  | openFolder
  /-- File: Open File… -/
  | openFileDialog
  /-- File: Open Recent… -/
  | openRecent
  /-- View: Welcome. -/
  | showWelcome
  /-- File: Close Folder. -/
  | closeWorkspace
  /-- Open Path. -/
  | acceptPathPick
  -- An image tab's zoom: fit to the area, 1:1.
  /-- Image: Fit to Window. -/
  | imageFit
  /-- Image: Actual Size. -/
  | imageActual
  -- The language pick (`RunLang`); `setLanguage n` is its accept (the language's `Lang.name`; not
  -- in the palette).
  /-- Change Language Mode. -/
  | changeLanguage
  /-- Change Language Mode: `<language>`. -/
  | setLanguage (name : String)
  -- The pick of the end-of-line sequence (`RunEol`); `setEol crlf` is its accept (not in the
  -- palette).
  /-- Change End of Line Sequence. -/
  | changeEol
  /-- Change End of Line Sequence: `LF` (`false`) or `CRLF` (`true`). -/
  | setEol (crlf : Bool)
  /-- Clears the recently used commands of the palette (`State.commandMru`). -/
  | clearCommandMru
  -- The Markdown preview of the active Markdown tab (`RunMarkdown`).
  /-- Markdown: Open Preview. -/
  | mdPreview
  /-- Markdown: Open Preview to the Side. -/
  | mdPreviewSide
  -- The CAD view of the active Lean tab's solids (`RunCad`).
  /-- CAD: Open CAD View to the Side. -/
  | cadViewSide
  /-- CAD: Front View. -/
  | cadFront
  /-- CAD: Top View. -/
  | cadTop
  /-- CAD: Right View. -/
  | cadRight
  /-- CAD: Isometric View. -/
  | cadIso
  /-- CAD: Back View. -/
  | cadBack
  /-- CAD: Left View. -/
  | cadLeft
  /-- CAD: Bottom View. -/
  | cadBottom
  /-- CAD: Change the Loft's Kind… (the choices at the cursor's call of `Loft.through`). -/
  | cadLoftKind
  /-- Gives the loft shown in a CAD view the kind `k`: its call in the document is rewritten. -/
  | cadLoft (k : Cad.LoftKind)
  /-- CAD: Fit View. -/
  | cadFit
  /-- CAD: Refresh View (asks the CAD worker again). -/
  | cadRefresh
  /-- CAD: Stop Drawing. What is drawn stays, and Refresh View goes on. -/
  | cadStop
  /-- Turn SpaceMouse input on or off for all CAD views. -/
  | toggleSpaceMouse
  -- The parts of a CAD view (`RunCadSelect`).
  /-- CAD: Reveal Source of Selection. -/
  | cadRevealSource
  -- The features of a part (`RunFeatureOps`).
  /-- Opens the form of a new feature by the operation `id` of `Ideil.Core.Cad.Ops.table`. -/
  | cadOperation (id : String)
  /-- Part: Edit Feature… -/
  | cadFeatureEdit
  /-- Part: Rename Feature… -/
  | cadFeatureRename
  /-- Part: Suppress or Unsuppress Feature. -/
  | cadFeatureSuppress
  /-- Part: Insert After This Step…: asks for an operation, whose feature goes below this one. -/
  | cadInsertAfter
  /-- Part: Move Feature Up: above the feature before it. -/
  | cadFeatureUp
  /-- Part: Move Feature Down: below the feature after it. -/
  | cadFeatureDown
  /-- Part: Delete Feature. -/
  | cadFeatureDelete
  /-- Part: Delete Feature and Reconnect. Those that use the feature take its input. -/
  | cadFeatureReconnect
  /-- Part: Drop the Values of the Open Form, and go on to the form that was asked for. -/
  | cadFormDrop
  /-- CAD: Show the Part up to This Feature. -/
  | cadShowUpTo
  /-- CAD: Show the Whole Part. -/
  | cadShowWhole
  /-- CAD: Select This Feature in the View. -/
  | cadSelectFeature
  /-- CAD: Select What the Source Here Makes. -/
  | cadRevealInView
  /-- CAD: Clear Selection. -/
  | cadClearSelection
  /-- CAD: Select Next Part under the Pointer. -/
  | cadSelectNext
  /-- CAD: Fit Selection. -/
  | cadFitSelection
  -- The camera of a CAD view in steps, as its keys move it (`RunCadCamera`).
  /-- CAD: Turn View Left. -/
  | cadTurnLeft
  /-- CAD: Turn View Right. -/
  | cadTurnRight
  /-- CAD: Zoom In. -/
  | cadZoomIn
  /-- CAD: Zoom Out. -/
  | cadZoomOut
  -- The bodies of a part in a CAD view (`RunCadBodies`).
  /-- CAD: Hide Body. -/
  | cadHideBody
  /-- CAD: Show Only This Body. -/
  | cadOnlyBody
  /-- CAD: Show All Bodies. -/
  | cadAllBodies
  /-- CAD: Show or Hide a Body… -/
  | cadBodies
  /-- CAD: Change Body Color… -/
  | cadBodyColor
  -- The rings of a CAD view (`RunRing`).
  /-- CAD: Open Ring 1, 2 or 3, at the pointer. -/
  | cadRing (i : Fin 3)
  -- Sketch mode of a CAD view (`RunSketch`).
  /-- CAD: Sketch Mode. -/
  | cadSketchMode
  /-- Sketch: Select, or draw an entity. -/
  | cadSketchTool (t : Cad.SketchTool)
  /-- Sketch: add a constraint to what is selected. -/
  | cadConstrain (k : Cad.ConstraintKind)
  /-- Sketch: Delete Selection. -/
  | cadSketchDelete
  /-- Sketch: Change Number. -/
  | cadSketchDimension
  /-- Sketch: Mark or Unmark as Construction. -/
  | cadSketchMark
  /-- Sketch: Change Plane… -/
  | cadSketchPlane
  /-- Sketch: Finish Sketch. -/
  | cadSketchFinish
  -- The split editor (`RunSplit`): split right, join, focus a group, move the active tab to the
  -- other group, open the active tab to the side.
  /-- View: Split Editor Right. -/
  | splitEditor
  /-- View: Join Editors. -/
  | joinEditors
  /-- View: Focus First Editor Group. -/
  | focusGroup1
  /-- View: Focus Second Editor Group. -/
  | focusGroup2
  /-- View: Focus Other Editor Group. -/
  | focusOtherGroup
  /-- View: Move Tab to Other Group. -/
  | moveTabToOther
  /-- View: Open to the Side. -/
  | openToSide
  /-- Opens the tabs of the session of the current folder again (`RunSession`). -/
  | restoreSession
  -- Web views (`RunWeb`): a URL prompt that opens the URL in a new web tab; close the active
  -- web tab.
  /-- View: Open URL in Web View… -/
  | openUrlInWebView
  /-- View: Close Web View. -/
  | closeWebView
  -- The Verso blueprint (`RunBlueprint`): build, build and serve, stop the server, open (the reader
  -- tab), open the served site in a web tab or the browser; cancel the running build.
  /-- Blueprint: Build. -/
  | blueprintBuild
  /-- Blueprint: Build and Serve. -/
  | blueprintServe
  /-- Blueprint: Stop Server. -/
  | blueprintStop
  /-- Blueprint: Open. -/
  | blueprintOpen
  /-- Blueprint: Open in Web View. -/
  | blueprintOpenWeb
  /-- Blueprint: Open in Browser. -/
  | blueprintOpenBrowser
  /-- Blueprint: Extract from Code (`RunAutoBlueprint`): the declarations from the build. -/
  | blueprintExtract
  /-- Blueprint: Open Site Generated from Code (`RunCodeSite`). It opens the site generated from the
  build of the project, also for a project that has a Verso blueprint. -/
  | blueprintCodeSite
  /-- Blueprint: Create from Code (`RunScaffold`). It writes a Verso blueprint from the generated
  site into a new folder next to the library of the project. -/
  | blueprintScaffold
  /-- Blueprint: Migrate Comparator Layout… (`RunComparatorMigrate`). The generator moves a
  single-challenge Comparator layout into `Comparator/Main/`. IDEiL shows the moves first, and
  makes them only when the user confirms them. -/
  | blueprintMigrateComparator
  /-- Build: Cancel. -/
  | buildCancel
  /-- The hosted documentation page of the identifier at the cursor (`RunDocs`). -/
  | openDocs
  -- The scratchpad panel (`RunScratch`): show it, run / clear / pick from the history (the panel's
  -- `[Run] [Clear] [History]` buttons); `scratchFill t` is the history pick's accept (puts `t` in
  -- the input; not in the palette).
  /-- Lean: Scratchpad. -/
  | scratchpad
  /-- Scratchpad: Run. -/
  | scratchRun
  /-- Scratchpad: Clear. -/
  | scratchClear
  /-- Scratchpad: History… -/
  | scratchHistory
  /-- Scratchpad: Use `<text>`. -/
  | scratchFill (text : String)
  /-- The `[Aa]` of the find bar (match case on, off or smart). Alt-C in the bar does it too. -/
  | findToggleCase
  -- The Explorer's New File… / New Folder… / Rename… / Delete… (the selected tree row, else the
  -- active file; `RunTreeOps`); `treeOpAccept` is the name prompt's Enter (hidden).
  /-- Explorer: New File… -/
  | treeNewFile
  /-- Explorer: New Folder… -/
  | treeNewFolder
  /-- Explorer: Rename… -/
  | treeRename
  /-- Explorer: Delete… -/
  | treeDelete
  /-- Explorer: Accept Name. -/
  | treeOpAccept
  -- The panel header's `[+]` (a fresh shell) and `[⟳]` on the Search tab (the last search again).
  /-- Terminal: New Shell. -/
  | newTerminal
  /-- Search: Run Last Search Again. -/
  | searchAgain
  -- `blueprintWorkQueue` ("Blueprint: Ready to Prove": the site's own page in a web tab) and the
  -- project-wide sorry tracker (the Sorries tab; the command re-scans, so it is also its
  -- `[Refresh]`).
  /-- Blueprint: Ready to Prove. -/
  | blueprintWorkQueue
  /-- Lean: Sorry Tracker. -/
  | sorryTracker
  /-- Shows or hides the GUI scrollbars (`ChromePrefs.scrollbars`, in the View menu). -/
  | toggleScrollbars
  -- Web tabs (`RunWebTab`): move the active web page into its own window / dock the last one back;
  -- `blueprintReveal`: the blueprint node of the declaration at the cursor (`RunWebJump`).
  /-- View: Move Web Page to New Window. -/
  | webDetach
  /-- View: Dock Web Page. -/
  | webDock
  /-- Blueprint: Reveal in Blueprint. -/
  | blueprintReveal
  -- The other VS Code presets (`resetThemeDark` is the built-in default: Dark 2026 in the GUI and
  -- on a truecolour terminal).
  /-- Preferences: Dark+ Theme. -/
  | themeDarkPlus
  /-- Preferences: Dark Modern Theme. -/
  | themeDarkModern
  /-- Preferences: Light 2026 Theme. -/
  | themeLight2026
  -- Build the blueprint whatever its fingerprint says (`RunBlueprintFresh`); turn rebuild-on-save
  -- (the `blueprintAutoRebuild` setting) on or off.
  /-- Blueprint: Rebuild (force). -/
  | blueprintRebuildForce
  /-- Blueprint: Toggle Rebuild on Save. -/
  | blueprintAutoRebuildToggle
  -- The find bar's `[ab]` (whole word) and `[.*]` (regular expression); the same three toggles for
  -- Find in Files (the Search tab's header; the search runs again).
  /-- Find: Toggle Whole Word. -/
  | findToggleWord
  /-- Find: Toggle Regular Expression. -/
  | findToggleRegex
  /-- Search: Toggle Match Case. -/
  | searchToggleCase
  /-- Search: Toggle Whole Word. -/
  | searchToggleWord
  /-- Search: Toggle Regular Expression. -/
  | searchToggleRegex
  /-- Sets the inline math preview (the `mathPreview` setting) to on or off. -/
  | toggleMathPreview
  /-- Sets smooth scrolling (the `smoothScrolling` setting, the `editor.smoothScrolling` of VS Code)
  to on or off. -/
  | toggleSmoothScrolling
  -- The Help menu: the IDEiL manual in a web tab (`RunHelp`; the terminal: the standalone viewer,
  -- else the browser), and the product line with the version. The key reference is `help`
  -- (`helpKeys`).
  /-- Help: Documentation. -/
  | helpDocs
  /-- Help: Proved Properties: the first page of the manual's Proved Properties chapter, which a
  release writes from the verdict of its sealed build (`RunHelp.provedPage`). -/
  | helpProved
  /-- Help: About IDEiL. -/
  | helpAbout
  /-- Help: Verify This Build. It checks the app against its build manifests, with progress and
  Cancel, and shows the result for each group in a dialog (`Ideil/UI/RunVerify.lean`). -/
  | helpVerifyBuild
  /-- Copy Line Up. It copies the lines of the cursor above themselves, and the cursor stays on the
  upper copy (the `editor.action.copyLinesUpAction` of VS Code). Duplicate Line is Copy Line Down.
  -/
  | copyLineUp
  /-- Indent Line. It indents the lines of the cursor by one unit (the `indentLines` of VS Code). -/
  | indentLines
  /-- Outdent Line. It outdents the lines of the cursor by one unit (the `outdentLines` of VS Code).
  -/
  | outdentLines
  -- Workspace trust (`RunTrust`): the prompt for the restricted subjects; `trustGrant` is the
  -- prompt's **Trust** (hidden: it records the subjects the prompt names).
  /-- Workspace: Manage Trust… -/
  | trustManage
  /-- Workspace: Trust (the button of the prompt). -/
  | trustGrant
  /-- Lean: Show Engine Workers. It shows the workers kept for the open documents and their memory.
  It shows them on the message line, and in the GUI in the hover of the engine item. -/
  | showEngineWorkers
  /-- Notifications: Show Recent Messages. It shows, in a dialog, the recent messages that the
  message line or a toast showed, the newest first, each in full. The message line cuts a
  message that is too long for its rows, and the next message can replace one immediately. -/
  | showRecentMessages
  -- IDEiL's own presets, derived from its theme recipe (`ThemeRecipe.ideil`).
  /-- Preferences: IDEiL Dark Theme. -/
  | themeIdeilDark
  /-- Preferences: IDEiL Light Theme. -/
  | themeIdeilLight
  /-- Preferences: Follow macOS Appearance. It uses the dark theme while the system is dark, and the
  light theme while it is light (on or off, GUI only). -/
  | themeFollowMac
  /-- Preferences: Import VS Code Color Theme…. It reads a VS Code color theme file, and shows it in
  the preview of the theme designer until the user accepts or cancels it. -/
  | importVsCodeTheme
  /-- Preferences: Export Color Theme for VS Code…. It writes the theme in use as a VS Code color
  theme file. -/
  | exportVsCodeTheme
  -- The Library (`RunLibrary`): the tab; `libraryAccept` is its dialogs' accept (hidden).
  /-- Help: Library: the Lean books and games, with Get, Update and Remove. -/
  | libraryOpen
  /-- The accept of the Library dialog: Accept and Get, Update, Remove (the button of the dialog).
    -/
  | libraryAccept
  /-- Go to Symbol in Workspace…. It opens quick open with `#`, which lists the declarations of the
  full workspace (`RunSymbols`). -/
  | workspaceSymbols
  /-- View: Toggle Status Bar Visibility (the `statusBarVisible` setting, the
  `workbench.statusBar.visible` of VS Code). The menu item is View > Status Bar. -/
  | toggleStatusBar
  /-- View: Open Web Page in Browser. It opens the page of the active web tab in the system browser
  (Open in Browser of the full toolbar). The slim row of IDEiL's own sites has it only in
  the menus. -/
  | webOpenBrowser
  /-- The overflow button (`...`) of the panel header. It opens the menu of the tabs that do not fit
  (`PxPanel.more?`). It is an internal step of the button, and is never in the palette. -/
  | panelTabsMore
  -- The CAD layout (`Ideil.UI.RunCadLayout`)
  /-- View: CAD Layout. It switches the window between its ordinary layout and the CAD layout. -/
  | cadLayout
  /-- CAD: Lean Text. In the CAD layout, it gives the text of the part more room, or takes it back.
  -/
  | cadLeanText
  /-- File: New Part… It asks for a name, writes a new part there and opens it in the CAD layout. -/
  | cadNewPart
  /-- File: Export STEP… It writes the solid of the CAD view to a STEP file. -/
  | cadExportStep
  /-- File: Export for Printing… It opens the form for the STL or 3MF files of the solid of the CAD
  view. -/
  | cadExportPrint
  /-- The overflow button of the ribbon. It opens the menu of the commands that do not fit. It is an
  internal step of the button, and is never in the palette. -/
  | cadRibbonMore
deriving Repr, BEq, Inhabited

namespace Command

/-- Each command, in palette order (the order of the inductive). -/
def all : Array Command := #[
  save, quit, undo, redo, redraw, restartEngine, build,
  cut, copy, paste, selectAll,
  find, findReplace, findNext, findPrev, replaceOne, replaceAll,
  gotoLine, palette, quickOpen, outline, help,
  toggleComment, fold, unfold, toggleFold, foldAll, unfoldAll, toggleRows,
  duplicateLine, moveLineUp, moveLineDown,
  wordLeft, wordRight, deleteWordLeft, deleteWordRight,
  nextDiag, prevDiag, problems, toggleSidebar, focusNext, toggleInfoview, pinInfoview,
  gotoDefinition, back, forward, hover, references, rename, completion,
  newFile, closeTab, nextTab, prevTab,
  revealInSidebar, refreshTree, zoomIn, zoomOut, zoomReset, toggleAbbrev,
  saveAll, focusPrev, sidebarNarrower, sidebarWider, restoreRecovery,
  contextMenu, closeOtherTabs, copyPath,
  colorTheme, saveTheme, resetThemeDark, themeLight, themeDark16, themeCustom,
  toggleTerminal, killTerminal,
  infoviewWider, infoviewNarrower,
  toggleErrorLens,
  togglePanel, manageMenu,
  findInFiles, replaceInFiles,
  gitCommit, gitStash, gitRefresh,
  gitDiffHead, compareWith, comparatorAudit,
  openThemeEditor, resetTheme,
  quickFix,
  revertFile,
  openFolder, openFileDialog, openRecent, showWelcome, closeWorkspace, acceptPathPick,
  imageFit, imageActual,
  changeLanguage,
  changeEol,
  clearCommandMru,
  mdPreview, mdPreviewSide,
  cadViewSide, cadFront, cadTop, cadRight, cadIso, cadBack, cadLeft, cadBottom,
  cadLoftKind, cadLoft .smooth, cadLoft .straight, cadLoft .leastTwist, cadLoft .byDirection,
  cadLoft .byHand, cadLoft .inOrder, cadLoft .starting, cadLoft .lowerFree, cadLoft .lowerSquare,
  cadLoft .upperFree, cadLoft .upperSquare, cadFit,
  cadRefresh, cadStop, toggleSpaceMouse,
  cadShowUpTo, cadShowWhole, cadSelectFeature,
  cadRevealSource, cadRevealInView, cadClearSelection, cadSelectNext, cadFitSelection,
  cadTurnLeft, cadTurnRight, cadZoomIn, cadZoomOut,
  cadHideBody, cadOnlyBody, cadAllBodies, cadBodies, cadBodyColor,
  cadRing 0, cadRing 1, cadRing 2,
  cadSketchMode, cadSketchTool .select, cadSketchTool (.draw .point), cadSketchTool (.draw .line),
  cadSketchTool (.draw .segment), cadSketchTool .run, cadSketchTool (.draw .circle),
  cadSketchTool (.draw .arc), cadSketchTool .arc3, cadSketchTool .rectangle,
  cadSketchTool .centreRectangle, cadSketchTool .take,
  cadConstrain .fix, cadConstrain .coincident, cadConstrain .distance, cadConstrain .distanceTo,
  cadConstrain .radius, cadConstrain .angle, cadConstrain .parallel, cadConstrain .perpendicular,
  cadConstrain .horizontal, cadConstrain .vertical, cadConstrain .equalLength,
  cadConstrain .equalRadius, cadConstrain .onLine, cadConstrain .onCircle, cadConstrain .tangent,
  cadConstrain .touches,
  cadSketchDelete, cadSketchDimension, cadSketchMark, cadSketchPlane, cadSketchFinish,
  splitEditor, joinEditors, focusGroup1, focusGroup2, focusOtherGroup, moveTabToOther, openToSide,
  restoreSession,
  openUrlInWebView, closeWebView,
  blueprintBuild, blueprintServe, blueprintStop, blueprintOpen, blueprintOpenWeb,
    blueprintOpenBrowser, buildCancel,
  openDocs,
  scratchpad, scratchRun, scratchClear, scratchHistory,
  findToggleCase,
  treeNewFile, treeNewFolder, treeRename, treeDelete, treeOpAccept, newTerminal, searchAgain,
  blueprintWorkQueue, sorryTracker,
  toggleScrollbars,
  webDetach, webDock, blueprintReveal,
  themeDarkPlus, themeDarkModern, themeLight2026,
  blueprintRebuildForce, blueprintAutoRebuildToggle,
  findToggleWord, findToggleRegex, searchToggleCase, searchToggleWord, searchToggleRegex,
  toggleMathPreview, toggleSmoothScrolling,
  helpDocs, helpProved, helpAbout, helpVerifyBuild,
  copyLineUp, indentLines, outdentLines,
  trustManage, trustGrant,
  showEngineWorkers, showRecentMessages,
  themeIdeilDark, themeIdeilLight, themeFollowMac,
  importVsCodeTheme, exportVsCodeTheme,
  blueprintExtract,
  libraryOpen, libraryAccept,
  blueprintCodeSite,
  blueprintScaffold, blueprintMigrateComparator,
  workspaceSymbols,
  toggleStatusBar, webOpenBrowser, panelTabsMore,
  cadLayout, cadLeanText, cadNewPart, cadExportStep, cadExportPrint, cadRibbonMore,
  cadFeatureEdit, cadFeatureRename, cadFeatureSuppress, cadInsertAfter, cadFeatureUp,
  cadFeatureDown, cadFeatureDelete, cadFeatureReconnect, cadFormDrop]
  ++ Core.Cad.Ops.table.map fun o => cadOperation o.id

/-- True if the command acts on the parts selected in a CAD view. -/
def isCadSelect : Command → Bool
  | cadRevealSource | cadRevealInView | cadClearSelection | cadSelectNext | cadFitSelection => true
  | _ => false

/-- True if the command opens a ring. -/
def isCadRing : Command → Bool
  | cadRing _ => true
  | _ => false

/-- True if the command is one of sketch mode. -/
def isCadSketch : Command → Bool
  | cadSketchMode | cadSketchTool _ | cadConstrain _ | cadSketchDelete | cadSketchDimension
  | cadSketchMark | cadSketchPlane | cadSketchFinish => true
  | _ => false

/-- True if the command makes or changes a feature of a part. -/
def isCadFeature : Command → Bool
  | cadOperation _ | cadFeatureEdit | cadFeatureRename | cadFeatureSuppress | cadFeatureDelete
  | cadInsertAfter | cadFeatureUp | cadFeatureDown | cadFeatureReconnect | cadFormDrop => true
  | _ => false

/-- True if the command is one of the CAD layout. -/
def isCadLayout : Command → Bool
  | cadLayout | cadLeanText | cadNewPart | cadExportStep | cadExportPrint | cadRibbonMore => true
  | _ => false

/-- True if the command is one that only the GUI shell can do (the palette hides these commands in
the terminal). -/
def guiOnly : Command → Bool
  | zoomIn | zoomOut | zoomReset => true
  | openUrlInWebView | closeWebView => true
  | blueprintOpenWeb => true
  | toggleScrollbars => true  -- the terminal draws no scrollbars
  | toggleSpaceMouse => true
  | toggleSmoothScrolling => true  -- the terminal scrolls by rows
  | webDetach | webDock | webOpenBrowser => true  -- web tabs are GUI only
  | panelTabsMore => true  -- the pixel panel's overflow button
  | manageMenu => true  -- the activity bar's gear
  -- the CAD view draws its picture and edges in the GUI window
  | cadViewSide | cadFront | cadTop | cadRight | cadIso | cadFit | cadRefresh | cadStop => true
  | cadBack | cadLeft | cadBottom => true
  | cadLoft _ => true
  | cadHideBody | cadOnlyBody | cadAllBodies | cadBodies | cadBodyColor => true
  | cadShowUpTo | cadShowWhole | cadSelectFeature => true
  | c => c.isCadSelect || c.isCadRing || c.isCadSketch || c.isCadLayout || c.isCadFeature

/-- True if the palette never lists the command: an internal step of a prompt, or a command of the
CAD view that is not complete yet (`Cad.Ready`). -/
def hidden : Command → Bool
  | acceptPathPick => true
  | setLanguage _ => true  -- a pick's accept, never in the palette or its MRU
  | setEol _ => true  -- a pick's accept, never in the palette or its MRU
  | scratchFill _ => true  -- the history pick's accept
  | treeOpAccept => true  -- the name prompt's accept
  | trustGrant => true  -- the trust prompt's button
  | libraryAccept => true  -- the Library dialog's button
  | panelTabsMore => true  -- the panel's overflow button
  | cadRibbonMore => true  -- the ribbon's overflow button
  | c => (c.isCadSelect && !Cad.Ready.select) || (c.isCadRing && !Cad.Ready.ring) ||
      (c.isCadSketch && !Cad.Ready.sketch)

/-- The title in the palette and the key reference. -/
def title : Command → String
  | save => "File: Save"
  | quit => "Quit"
  | undo => "Undo"
  | redo => "Redo"
  | redraw => "Redraw Screen"
  | restartEngine => "Lean: Restart Engine"
  | build => "Lean: Build Project (lake build)"
  | cut => "Cut"
  | copy => "Copy"
  | paste => "Paste"
  | selectAll => "Select All"
  | find => "Find"
  | findReplace => "Replace"
  | findNext => "Find Next"
  | findPrev => "Find Previous"
  | replaceOne => "Replace One"
  | replaceAll => "Replace All"
  | gotoLine => "Go to Line…"
  | palette => "Show All Commands"
  | quickOpen => "Go to File…"
  | outline => "Go to Symbol in File…"
  | help => "Help: Key Reference"
  | toggleComment => "Toggle Line Comment"
  | fold => "Fold"
  | unfold => "Unfold"
  | toggleFold => "Toggle Fold"
  | foldAll => "Fold All"
  | unfoldAll => "Unfold All"
  | toggleRows => "Lean Text / Rows"
  | duplicateLine => "Duplicate Line"
  | moveLineUp => "Move Line Up"
  | moveLineDown => "Move Line Down"
  | wordLeft => "Cursor Word Left"
  | wordRight => "Cursor Word Right"
  | deleteWordLeft => "Delete Word Left"
  | deleteWordRight => "Delete Word Right"
  | nextDiag => "Next Problem"
  | prevDiag => "Previous Problem"
  | problems => "View: Problems"
  | toggleSidebar => "View: Toggle Sidebar"
  | focusNext => "Focus Next Pane"
  | toggleInfoview => "Lean: Toggle Infoview"
  | pinInfoview => "Infoview: Pin/Unpin"
  | gotoDefinition => "Go to Definition"
  | back => "Go Back"
  | forward => "Go Forward"
  | hover => "Show Hover"
  | references => "Find All References"
  | rename => "Rename Symbol"
  | completion => "Trigger Completion"
  | newFile => "File: New File"
  | closeTab => "Close Tab"
  | nextTab => "Next Tab"
  | prevTab => "Previous Tab"
  | revealInSidebar => "Reveal in Sidebar"
  | refreshTree => "Sidebar: Refresh"
  | zoomIn => "View: Zoom In"
  | zoomOut => "View: Zoom Out"
  | zoomReset => "View: Reset Zoom"
  | toggleAbbrev => "Toggle Unicode Abbreviations"
  | saveAll => "File: Save All"
  | focusPrev => "Focus Previous Pane"
  | sidebarNarrower => "Sidebar: Narrower"
  | sidebarWider => "Sidebar: Wider"
  | restoreRecovery => "File: Restore from Recovery Copy"
  | contextMenu => "Show Context Menu"
  | closeOtherTabs => "Close Other Tabs"
  | copyPath => "File: Copy Path"
  | colorTheme => "Preferences: Color Theme…"
  | saveTheme => "Preferences: Save Theme"
  | resetThemeDark => "Preferences: Dark 2026 Theme (Reset)"  -- the built-in default
  | themeLight => "Preferences: Light Theme"
  | themeDark16 => "Preferences: Dark 16-Colour Theme"
  | themeCustom => "Preferences: Custom Theme (theme.conf)"
  | toggleTerminal => "View: Toggle Terminal"
  | killTerminal => "Terminal: Kill Shell"
  | infoviewWider => "Infoview: Wider"
  | infoviewNarrower => "Infoview: Narrower"
  | toggleErrorLens => "View: Toggle Error Lens"
  | togglePanel => "View: Toggle Panel"
  | manageMenu => "Manage…"
  | findInFiles => "Search: Find in Files…"
  | replaceInFiles => "Search: Replace in Files…"
  | gitCommit => "Git: Commit…"
  | gitStash => "Git: Stash"
  | gitRefresh => "Git: Refresh"
  | gitDiffHead => "Git: Diff with HEAD"
  | compareWith => "Compare: Active File with…"
  | comparatorAudit => "Comparator: Audit Challenge vs Solution"
  | openThemeEditor => "Preferences: Color Theme Editor"
  | resetTheme => "Preferences: Reset Theme"
  | quickFix => "Quick Fix…"
  | revertFile => "File: Revert File"
  | openFolder => "File: Open Folder…"
  | openFileDialog => "File: Open File…"
  | openRecent => "File: Open Recent…"
  | showWelcome => "View: Welcome"
  | closeWorkspace => "File: Close Folder"
  | acceptPathPick => "Open Path"
  | imageFit => "Image: Fit to Window"
  | imageActual => "Image: Actual Size"
  | changeLanguage => "Change Language Mode"
  | setLanguage n => s!"Change Language Mode: {n}"
  | changeEol => "Change End of Line Sequence"
  | setEol c => s!"Change End of Line Sequence: {if c then "CRLF" else "LF"}"
  | clearCommandMru => "Palette: Clear Recently Used"
  | mdPreview => "Markdown: Open Preview"
  | mdPreviewSide => "Markdown: Open Preview to the Side"
  | cadViewSide => "CAD: Open CAD View to the Side"
  | cadFront => "CAD: Front View"
  | cadTop => "CAD: Top View"
  | cadRight => "CAD: Right View"
  | cadIso => "CAD: Isometric View"
  | cadBack => "CAD: Back View"
  | cadLeft => "CAD: Left View"
  | cadBottom => "CAD: Bottom View"
  | cadLoftKind => "CAD: Change the Loft's Kind…"
  | cadLoft k => s!"Loft: {k.word}"
  | cadFit => "CAD: Fit View"
  | cadRefresh => "CAD: Refresh View"
  | cadStop => "CAD: Stop Drawing"
  | toggleSpaceMouse => "CAD: Toggle SpaceMouse"
  | cadShowUpTo => "CAD: Show the Part up to This Feature"
  | cadShowWhole => "CAD: Show the Whole Part"
  | cadSelectFeature => "CAD: Select This Feature in the View"
  | cadRevealSource => "CAD: Reveal Source of Selection"
  | cadOperation id => s!"Part: {((Core.Cad.Ops.find? id).map (·.title)).getD id}…"
  | cadFeatureEdit => "Part: Edit Feature…"
  | cadFeatureRename => "Part: Rename Feature…"
  | cadFeatureSuppress => "Part: Suppress or Unsuppress Feature"
  | cadInsertAfter => "Part: Insert After This Step…"
  | cadFeatureUp => "Part: Move Feature Up"
  | cadFeatureDown => "Part: Move Feature Down"
  | cadFeatureDelete => "Part: Delete Feature"
  | cadFeatureReconnect => "Part: Delete Feature and Reconnect"
  | cadFormDrop => "Part: Drop the Values of the Open Form"
  | cadRevealInView => "CAD: Select What the Source Here Makes"
  | cadClearSelection => "CAD: Clear Selection"
  | cadSelectNext => "CAD: Select Next Part under the Pointer"
  | cadFitSelection => "CAD: Fit Selection"
  | cadTurnLeft => "CAD: Turn View Left"
  | cadTurnRight => "CAD: Turn View Right"
  | cadZoomIn => "CAD: Zoom In"
  | cadZoomOut => "CAD: Zoom Out"
  | cadHideBody => "CAD: Hide Body"
  | cadOnlyBody => "CAD: Show Only This Body"
  | cadAllBodies => "CAD: Show All Bodies"
  | cadBodies => "CAD: Show or Hide a Body…"
  | cadBodyColor => "CAD: Change Body Color…"
  | cadRing i => s!"CAD: Open Ring {i.val + 1}"
  | cadSketchMode => "CAD: Sketch Mode"
  | cadSketchTool .select => "Sketch: Select"
  | cadSketchTool (.draw k) => s!"Sketch: Draw {k.word}"
  | cadSketchTool .run => "Sketch: Draw Run of Segments"
  | cadSketchTool .arc3 => "Sketch: Draw Arc through Three Points"
  | cadSketchTool .rectangle => "Sketch: Draw Rectangle"
  | cadSketchTool .centreRectangle => "Sketch: Draw Centre Rectangle"
  | cadSketchTool .take => "Sketch: Take Edge of the Part"
  | cadConstrain k => s!"Sketch: Constrain {k.word}"
  | cadSketchDelete => "Sketch: Delete Selection"
  | cadSketchDimension => "Sketch: Change Number"
  | cadSketchMark => "Sketch: Mark or Unmark as Construction"
  | cadSketchPlane => "Sketch: Change Plane…"
  | cadSketchFinish => "Sketch: Finish Sketch"
  | cadLayout => "View: CAD Layout"
  | cadLeanText => "CAD: Lean Text"
  | cadNewPart => "File: New Part…"
  | cadExportStep => "File: Export STEP…"
  | cadExportPrint => "File: Export for Printing…"
  | cadRibbonMore => "CAD: More Commands of the Ribbon"
  | splitEditor => "View: Split Editor Right"
  | joinEditors => "View: Join Editors"
  | focusGroup1 => "View: Focus First Editor Group"
  | focusGroup2 => "View: Focus Second Editor Group"
  | focusOtherGroup => "View: Focus Other Editor Group"
  | moveTabToOther => "View: Move Tab to Other Group"
  | openToSide => "View: Open to the Side"
  | restoreSession => "View: Reopen Session Tabs"
  | openUrlInWebView => "View: Open URL in Web View…"
  | closeWebView => "View: Close Web View"
  | blueprintBuild => "Blueprint: Build"
  | blueprintServe => "Blueprint: Build and Serve"
  | blueprintStop => "Blueprint: Stop Server"
  | blueprintOpen => "Blueprint: Open"
  | blueprintOpenWeb => "Blueprint: Open in Web View"
  | blueprintExtract => "Blueprint: Extract from Code"
  | blueprintCodeSite => "Blueprint: Open Site Generated from Code"
  | blueprintScaffold => "Blueprint: Create from Code"
  | blueprintMigrateComparator => "Blueprint: Migrate Comparator Layout…"
  | libraryOpen => "Help: Library"
  | libraryAccept => "Library: Accept"
  | workspaceSymbols => "Go to Symbol in Workspace…"
  | toggleStatusBar => "View: Toggle Status Bar Visibility"
  | webOpenBrowser => "View: Open Web Page in Browser"
  | panelTabsMore => "Panel: More Tabs…"
  | blueprintOpenBrowser => "Blueprint: Open in Browser"
  | buildCancel => "Build: Cancel"
  | openDocs => "Go: Open Documentation"
  | scratchpad => "Lean: Scratchpad"
  | scratchRun => "Scratchpad: Run"
  | scratchClear => "Scratchpad: Clear"
  | scratchHistory => "Scratchpad: History…"
  | scratchFill t => s!"Scratchpad: Use {t}"
  | findToggleCase => "Find: Toggle Match Case"
  | treeNewFile => "Explorer: New File…"
  | treeNewFolder => "Explorer: New Folder…"
  | treeRename => "Explorer: Rename…"
  | treeDelete => "Explorer: Delete…"
  | treeOpAccept => "Explorer: Accept Name"
  | newTerminal => "Terminal: New Shell"
  | searchAgain => "Search: Run Last Search Again"
  | blueprintWorkQueue => "Blueprint: Ready to Prove"  -- the site's page
  | sorryTracker => "Lean: Sorry Tracker"
  | toggleScrollbars => "View: Toggle Scrollbars"
  | webDetach => "View: Move Web Page to New Window"
  | themeDarkPlus => "Preferences: Dark+ Theme"
  | themeDarkModern => "Preferences: Dark Modern Theme"
  | themeLight2026 => "Preferences: Light 2026 Theme"
  | webDock => "View: Dock Web Page"
  | blueprintReveal => "Blueprint: Reveal in Blueprint"
  | blueprintRebuildForce => "Blueprint: Rebuild (force)"
  | blueprintAutoRebuildToggle => "Blueprint: Toggle Rebuild on Save"
  | findToggleWord => "Find: Toggle Whole Word"
  | findToggleRegex => "Find: Toggle Regular Expression"
  | searchToggleCase => "Search: Toggle Match Case"
  | searchToggleWord => "Search: Toggle Whole Word"
  | searchToggleRegex => "Search: Toggle Regular Expression"
  | toggleMathPreview => "Lean: Toggle Math Preview"
  | toggleSmoothScrolling => "View: Toggle Smooth Scrolling"
  | helpDocs => "Help: Documentation"
  | helpProved => "Help: Proved Properties"
  | helpAbout => "Help: About IDEiL"
  | helpVerifyBuild => "Help: Verify This Build"
  | copyLineUp => "Copy Line Up"
  | indentLines => "Indent Line"
  | outdentLines => "Outdent Line"
  | trustManage => "Workspace: Manage Trust…"
  | trustGrant => "Workspace: Trust"
  | showEngineWorkers => "Lean: Show Engine Workers"
  | showRecentMessages => "Notifications: Show Recent Messages"
  | themeIdeilDark => "Preferences: IDEiL Dark Theme"
  | themeIdeilLight => "Preferences: IDEiL Light Theme"
  | themeFollowMac => "Preferences: Follow macOS Appearance"
  | importVsCodeTheme => "Preferences: Import VS Code Color Theme…"
  | exportVsCodeTheme => "Preferences: Export Color Theme for VS Code…"

/-- The stable name of the command for `~/.config/ideil-cad/commands`. It is its constructor name
(`save`, `openThemeEditor`), from `Repr` (`Ideil.UI.Command.save`). A command with arguments
(`setLanguage "Lean 4"`) keeps only its name. The commands of the CAD view with an argument have a
name for each (`cadRing1`, `cadSketchSelect`, `cadDrawPoint`, `cadConstrainFix`, `cadLoftSmooth`,
`cadBlock`).
The name is unique over `all` (a unit test fixes this). -/
def key (c : Command) : String :=
  let last (r : String) : String :=
    let head := (r.splitOn " ").headD r
    (head.splitOn ".").getLastD head
  match c with
  | cadRing i => s!"cadRing{i.val + 1}"
  | cadSketchTool .select => "cadSketchSelect"
  | cadSketchTool .run => "cadDrawRun"
  | cadSketchTool .arc3 => "cadDrawArc3"
  | cadSketchTool .rectangle => "cadDrawRectangle"
  | cadSketchTool .centreRectangle => "cadDrawCentreRectangle"
  | cadSketchTool .take => "cadSketchTake"
  | cadSketchTool (.draw k) => "cadDraw" ++ (last (repr k).pretty).capitalize
  | cadLoft k => "cadLoft" ++ (last (repr k).pretty).capitalize
  | cadConstrain k => "cadConstrain" ++ (last (repr k).pretty).capitalize
  | cadOperation id => "cad" ++ id.capitalize
  | _ => last (repr c).pretty

/-- The command of `key` in `all` (`none`: unknown or not listable). -/
def ofKey? (k : String) : Option Command := all.find? (·.key == k)

/-- True if the command never goes into the recently used list. These commands are:

* the commands that carry an argument (`setLanguage`, `setEol`: the accept of a pick, not in
  `all`);
* `clearCommandMru` itself;
* `palette` (View ▸ Command Palette…) and `quit`. These two are always at the top of the list
  from the menu bar, and a repeat does not help them.

The `hidden` commands are also not in the list. -/
def noMru : Command → Bool
  | setLanguage _ | setEol _ | clearCommandMru | palette | quit => true
  -- panel buttons, a pick's accept
  | scratchFill _ | scratchRun | scratchClear | scratchHistory => true
  | treeOpAccept => true
  | trustGrant => true
  | libraryAccept => true
  | _ => false

/-- The Key Reference of the Help menu (the key reference overlay, `Mode.help`). It is the same
command as `help`, under the name of the Help menu. -/
@[match_pattern] abbrev helpKeys : Command := help

/-- The message of a command that no handler of `Command.handlers` takes. -/
def notAvailable (c : Command) : String := "Not available yet: " ++ c.title

end Command

end Ideil.UI
