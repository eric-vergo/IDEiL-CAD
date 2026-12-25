/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunCore
import Ideil.UI.RunPanel
import Ideil.UI.RunEdit
import Ideil.UI.RunInfoview
import Ideil.UI.RunTree
import Ideil.UI.RunNav
import Ideil.UI.RunMenu
import Ideil.UI.RunTheme
import Ideil.UI.RunTerminal
import Ideil.UI.RunBounds
import Ideil.UI.RunSearch
import Ideil.UI.RunGit
import Ideil.UI.RunDiff
import Ideil.UI.ThemeEditor
import Ideil.UI.RunChrome
import Ideil.UI.RunDisk
import Ideil.UI.RunWorkspace
import Ideil.UI.RunImage
import Ideil.UI.RunLang
import Ideil.UI.RunEol
import Ideil.UI.RunMru
import Ideil.UI.RunMarkdown
import Ideil.UI.RunCad
import Ideil.UI.RunCadLayout
import Ideil.UI.RunCadExport
import Ideil.UI.RunCadPrint
import Ideil.UI.RunCadSelect
import Ideil.UI.RunCadBodies
import Ideil.UI.RunCadFeatures
import Ideil.UI.RunLoft
import Ideil.UI.RunFeatureOps
import Ideil.UI.RunRowDrag
import Ideil.UI.RunRing
import Ideil.UI.RunSketch
import Ideil.UI.RunSplit
import Ideil.UI.RunBackup
import Ideil.UI.RunWeb
import Ideil.UI.RunBlueprint
import Ideil.UI.RunWebJump
import Ideil.UI.RunBlueprintFresh
import Ideil.UI.RunTrust
import Ideil.UI.RunDocs
import Ideil.UI.RunScratch
import Ideil.UI.RunDialog
import Ideil.UI.RunFold
import Ideil.UI.RunMouse
import Ideil.UI.RunSorries
import Ideil.UI.RunTexMacros
import Ideil.UI.RunHelp
import Ideil.UI.RunLibrary
import Ideil.UI.RunComparatorMigrate
import Ideil.UI.RunVerify
import Ideil.UI.RunCodeSite
import Ideil.UI.RunLexAhead
import Ideil.UI.RunSymbols
import Ideil.UI.Panel
import Ideil.UI.Search

/-!
# How a command runs

`Command.run c s` asks each handler of `Command.handlers` in turn. The first handler that returns
`some` wins. A command that no handler makes reports "Not available yet: <title>" in the status
line.

A command family is in its own `Ideil/UI/Run<Area>.lean`, with
`def handle (c : Command) (s : State) : Option (State × Array Cmd)`. It matches only its own
constructors (`| _ => none` for the rest). It is imported here and added to `handlers` (one line),
so `Commands.lean` and `RunCore.lean` do not change.

Handlers earlier in the list have precedence. A family that overrides a core behavior comes before
`RunCore.handle`. Examples are the next and previous diagnostic of `RunPanel`, and the zoom of the
image tab.

## Main definitions

* `CommandHandler`: the shape of the `handle` of a family.
* `Command.handlers`: the families, highest precedence first.
* `Command.run`: one command, and the two follow-up steps that all commands share. These steps read
  again the tabs whose file changed on disk, and do a search again after an undo.
* `Command.available`: a family makes a command.
-/
namespace Ideil.UI

/-- A command handler: `none` when it does not make the command. -/
abbrev CommandHandler := Command → State → Option (State × Array Cmd)

namespace Command

/-- The handler `h` of commands of a CAD view: what they say replaces the last such notice
(`State.noticed`). -/
def inCad (h : CommandHandler) : CommandHandler := fun c s =>
  (h c s).map fun (s', cs) => (s'.noticed s, cs)

/-- The handlers of the command families, highest precedence first. -/
def handlers : List CommandHandler := [
  RunPanel.handle,  -- find, panel tabs, next / previous diagnostic (before core), back / forward
  RunFold.handle,  -- folded lines, the rows of the CAD layout
  RunEdit.handle,  -- editing operations, the abbreviation toggle
  RunInfoview.handle,  -- pin, toggle (auto-show off), the infoview's width when focused
  RunGit.handle,  -- git commands; F5 refreshes git too (before RunTree)
  RunTree.handle,  -- quick open, the sidebar's commands, F6 reveal (before core)
  RunNav.handle,  -- definition, hover, references, rename, outline (before core), completion
  RunSymbols.handle,  -- Go to Symbol in Workspace…
  RunMenu.handle,  -- the context menu (Shift-F10), Close Other Tabs, Copy Path
  RunChrome.handle,  -- the panel's overflow menu
  ThemeEditor.handle,  -- the theme editor tab (its Save before RunTheme's)
  RunTheme.handle,  -- Color Theme…, Save Theme, the presets
  -- toggle / kill the terminal panel's shell, Terminal: New Shell
  RunTerminal.handle,
  -- find / replace in files, Search: Run Last Search Again
  RunSearch.handle,
  RunDiff.handle,  -- diff with HEAD / another file, the Comparator audit
  RunFeatureOps.handle,  -- the features of a part: new ones, their forms, changes
  RunCadFeatures.handle,  -- the features of a part in its picture
  inCad RunLoft.handle,  -- the kind of the loft in a CAD view (before Quick Fix)
  CodeActions.handle,  -- Quick Fix… (Alt-Enter; GUI Ctrl-. / Cmd-.)
  RunDisk.handle,  -- File: Revert File
  RunWorkspace.handle,  -- Open Folder / File / Recent, Welcome, Close Folder
  RunImage.handle,  -- the image tab's zoom (before core's zoom)
  RunLang.handle,  -- Change Language Mode
  RunEol.handle,  -- Change End of Line Sequence
  RunMru.handle,  -- Palette: Clear Recently Used
  RunMarkdown.handle,  -- Markdown: Open Preview (to the Side)
  inCad RunCadCamera.handle,  -- the steps of the camera
  inCad RunCad.handle,  -- CAD: Open CAD View to the Side, the views and Fit
  inCad RunCadBodies.handle,  -- CAD: the bodies of a part
  inCad RunCadSelect.handle,  -- CAD: the selection and its source
  inCad RunRing.handle,  -- CAD: the rings
  inCad RunSketch.handle,  -- CAD: sketch mode
  RunCadExport.handle,  -- File: Export STEP…
  RunCadPrint.handle,  -- File: Export for Printing…
  RunCadLayout.handle,  -- View: CAD Layout, its ribbon, New Part
  RunSplit.handle,  -- the split editor
  RunWeb.handle,  -- Open URL in Web View, Close Web View
  -- a project without a Verso blueprint: its generated site (before the Verso blueprint's)
  RunCodeSite.handle,
  RunWebTab.handle, RunWebJump.handle,  -- web tabs; Blueprint: Open (web tab), Reveal
  RunBlueprintFresh.handle,  -- Blueprint: Rebuild (force), Toggle Rebuild on Save
  -- Blueprint: Build / Build and Serve / Stop / Open…, Build: Cancel
  RunBlueprint.handle,
  RunDocs.handle,  -- Go: Open Documentation
  RunScratch.handle,  -- Lean: Scratchpad, the panel's Run / Clear / History
  RunTreeOps.handle,  -- Explorer: New File… / New Folder… / Rename… / Delete…
  RunSorries.handle,  -- Lean: Sorry Tracker
  RunHelp.handle,  -- Help: Documentation, About IDEiL
  RunTrust.handle,  -- Workspace: Manage Trust…, the trust prompt's Trust
  RunAutoBlueprint.handle,  -- Blueprint: Extract from Code
  RunScaffold.handle,  -- Blueprint: Create from Code
  RunComparatorMigrate.handle,  -- Blueprint: Migrate Comparator Layout…
  RunLibrary.handle,  -- Help: Library, the Library dialogs' accept
  RunVerify.handle,  -- Help: Verify This Build
  RunCore.handle]

/-- The state after command `c`, and the effects to run. This comes from the first handler that
makes the command, or it is the "Not available yet" status message. In the CAD layout, the command
acts on the column that it is for (`RunCadLayout.routed`). -/
def run (c : Command) (s : State) : State × Array Cmd := RunCadLayout.routed c (one c) s
where
  /-- One command on the focused tab. -/
  one (c : Command) (s : State) : State × Array Cmd :=
  match handlers.findSome? (· c s) with
  | some (s, cs) =>
    -- F5, a diff or an audit first re-reads the tabs whose file changed on disk
    if RunDisk.wantsCheck c then (s, #[Cmd.checkDisk true] ++ cs) else
    -- An undo / redo (e.g. of a Replace in Files) while the Search tab shows its
    -- hits searches again, so the list never shows lines that are gone
    if (c == .undo || c == .redo) && cs.contains .docChanged && s.panel.tab == .search &&
        s.build.visible && !s.search.query.isEmpty && s.search.running.isNone &&
        s.search.pendingReplace.isNone then
      let (s', cs') := s.startSearch s.search.query
      (s', cs ++ cs')
    else (s, cs)
  | none => s.say c.notAvailable

/-- True if a handler makes `c` in state `s`. -/
def available (c : Command) (s : State) : Bool := (handlers.findSome? (· c s)).isSome

end Command

end Ideil.UI
