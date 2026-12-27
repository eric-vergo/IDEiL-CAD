/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.Support.Units
import LeanTests.AccessibleText
import LeanTests.AppIdentity
import LeanTests.AttrMath
import LeanTests.AutoBlueprintUi
import LeanTests.BannerSlots
import LeanTests.BlueprintBuild
import LeanTests.BlueprintFreshness
import LeanTests.Books
import LeanTests.BoundsCommandBar
import LeanTests.BufferSplit
import LeanTests.BuildVerify
import LeanTests.BundledLibs
import LeanTests.CadBodies
import LeanTests.CadCavities
import LeanTests.CadForm
import LeanTests.CadFrame
import LeanTests.CadFresh
import LeanTests.CadHoles
import LeanTests.CadInput
import LeanTests.CadKernel
import LeanTests.CadLabels
import LeanTests.CadLayoutUI
import LeanTests.CadLoad
import LeanTests.CadMesh
import LeanTests.CadPick
import LeanTests.CadPicture
import LeanTests.CadPointer
import LeanTests.CadPreview
import LeanTests.CadPrint
import LeanTests.CadProgress
import LeanTests.CadSave
import LeanTests.CadScene
import LeanTests.CadSelect
import LeanTests.CadTree
import LeanTests.CadView
import LeanTests.CadViewGpu
import LeanTests.CellLayout
import LeanTests.CellPagesPixel
import LeanTests.CheckedWords
import LeanTests.CheckerSource
import LeanTests.ChromePolish
import LeanTests.ClosedRows
import LeanTests.CodeFolding
import LeanTests.CodeSiteStatements
import LeanTests.CodeSiteUi
import LeanTests.CommandMru
import LeanTests.ComparatorMigrate
import LeanTests.ComparatorSearchRegressions
import LeanTests.ConfigDirectory
import LeanTests.Dark2026Theme
import LeanTests.DialogLayout
import LeanTests.DialogsMouse
import LeanTests.DocsBooks
import LeanTests.DocsButton
import LeanTests.EditDiff
import LeanTests.EditorFileRegressions
import LeanTests.EngineInputs
import LeanTests.EngineItemSwitch
import LeanTests.EngineStartMessages
import LeanTests.ExportCurrent
import LeanTests.FarJump
import LeanTests.FeatureForms
import LeanTests.FeatureGaps
import LeanTests.FeatureJson
import LeanTests.FeatureOps
import LeanTests.FeatureOps.Copies
import LeanTests.FeatureOps.Dressed
import LeanTests.FeatureOps.Parts
import LeanTests.FeatureOps.Sketches
import LeanTests.FeatureWrite
import LeanTests.FileIconsDrawn
import LeanTests.FindAndSearch
import LeanTests.FindHelpViewModels
import LeanTests.FindLarge
import LeanTests.FindReferences
import LeanTests.FolderArg
import LeanTests.FollowAppearance
import LeanTests.FormPicks
import LeanTests.FramePace
import LeanTests.FramePrimitives
import LeanTests.FrameTrace
import LeanTests.GlyphWarm
import LeanTests.GoalTiming
import LeanTests.GoalsWhileChecking
import LeanTests.GuiFeatures
import LeanTests.GuiFlowHarness
import LeanTests.GuiScriptHarness
import LeanTests.HeaderKeys
import LeanTests.HelpMenuDocsServer
import LeanTests.HiddenBarSignals
import LeanTests.HiddenTabsPublish
import LeanTests.HostileFolder
import LeanTests.HotExit
import LeanTests.IdleFrames
import LeanTests.ImageRows
import LeanTests.ImageSource
import LeanTests.ImageStanding
import LeanTests.ImageViewer
import LeanTests.InlineCompose
import LeanTests.InteractionLeftovers
import LeanTests.InvisibleChars
import LeanTests.JobStart
import LeanTests.JsonNesting
import LeanTests.KeepArguments
import LeanTests.KeptShots
import LeanTests.KeyChordRegressions
import LeanTests.KeySequenceRegressions
import LeanTests.LakefileDefaults
import LeanTests.LargeFileChrome
import LeanTests.LargeFileEdits
import LeanTests.LeanOutline
import LeanTests.Library
import LeanTests.LibraryPointer
import LeanTests.LineEndings
import LeanTests.ListSliders
import LeanTests.LiveResize
import LeanTests.LocalHardening
import LeanTests.LoftMode
import LeanTests.LongLine
import LeanTests.LookupPermit
import LeanTests.MacAppKeys
import LeanTests.MacKeysRegressions
import LeanTests.MacMenuBar
import LeanTests.MarkdownPreview
import LeanTests.MathCost
import LeanTests.MathEdges
import LeanTests.MathPreviewModel
import LeanTests.MathRendered
import LeanTests.MathTypingRegressions
import LeanTests.MathlibDocs
import LeanTests.MenuTerminalRegressions
import LeanTests.MenusMouse
import LeanTests.MessageCaret
import LeanTests.MessageCut
import LeanTests.NativeKeys
import LeanTests.NoSettingsFolder
import LeanTests.OpaqueTimes
import LeanTests.OutlineHelpScratch
import LeanTests.OutlineSash
import LeanTests.OwnFiles
import LeanTests.OwnSourceLinks
import LeanTests.PaletteEngineRegressions
import LeanTests.PaneMath
import LeanTests.PaneScroll
import LeanTests.PanelOverflow
import LeanTests.ParityHarness
import LeanTests.PartRows
import LeanTests.Pass3D
import LeanTests.PathPromptRegressions
import LeanTests.PendingFrames
import LeanTests.PerTypeLanguages
import LeanTests.PixelChrome
import LeanTests.PixelChromeBase
import LeanTests.PixelHitPath
import LeanTests.PixelScroll
import LeanTests.PlaceholderMenuRegressions
import LeanTests.PointLayout
import LeanTests.PointerEvents
import LeanTests.PrintedNames
import LeanTests.ProcSample
import LeanTests.ProductBuild
import LeanTests.ProjectSettings
import LeanTests.PxEmbed
import LeanTests.QuickOpenChromeRegressions
import LeanTests.QuickPickMouse
import LeanTests.QuitFromDialog
import LeanTests.QuitRule
import LeanTests.ReadyToProve
import LeanTests.RegexEngine
import LeanTests.ReplaceInFilesDialog
import LeanTests.RepoHardening
import LeanTests.ResidentBuilds
import LeanTests.ResizeMonotonic
import LeanTests.ResizeScroll
import LeanTests.Rings
import LeanTests.RingsMouse
import LeanTests.RowWords
import LeanTests.SafeSave
import LeanTests.SameFileRegressions
import LeanTests.Scaffold
import LeanTests.ScratchpadPanel
import LeanTests.ScrollbarPoints
import LeanTests.ScrollbarsTabsMouse
import LeanTests.SearchOnType
import LeanTests.SearchScale
import LeanTests.ServeHardening
import LeanTests.ServePolicy
import LeanTests.SessionFolderRegressions
import LeanTests.SessionPoints
import LeanTests.SessionRestore
import LeanTests.SettingsFiles
import LeanTests.SharedHelpers
import LeanTests.SharedSettingsFolder
import LeanTests.SiteGenerator
import LeanTests.SketchAcceptance
import LeanTests.SketchChecks
import LeanTests.SketchDrag
import LeanTests.SketchFeatures
import LeanTests.SketchFile
import LeanTests.SketchMode
import LeanTests.SketchOutlines
import LeanTests.SketchPlanes
import LeanTests.SketchRefusals
import LeanTests.SketchSolids
import LeanTests.SketchSolve
import LeanTests.SketchStates
import LeanTests.SketchSteps
import LeanTests.SmartCase
import LeanTests.SmoothScroll
import LeanTests.SorryTracker
import LeanTests.SpaceMouse
import LeanTests.SpaceMouseCamera
import LeanTests.SplitEditor
import LeanTests.SplitView
import LeanTests.StatusBarHidden
import LeanTests.StayRestricted
import LeanTests.StringSequences
import LeanTests.SubPoint
import LeanTests.SymbolTiming
import LeanTests.SymlinkOperations
import LeanTests.SymlinkScanDeleteDialogs
import LeanTests.TabCheckStates
import LeanTests.TabMarkCost
import LeanTests.TabStripRegressions
import LeanTests.TargetsFile
import LeanTests.TermToolchain
import LeanTests.TerminalPasteWarning
import LeanTests.TerminalUntrustedText
import LeanTests.TestEntryPoints
import LeanTests.TexBackend
import LeanTests.TexMacros
import LeanTests.TextureCaches
import LeanTests.ThBudget
import LeanTests.ThCheck
import LeanTests.ThColor
import LeanTests.ThCompose
import LeanTests.ThDesigner
import LeanTests.ThDraw
import LeanTests.ThFile
import LeanTests.ThFixes
import LeanTests.ThHeader
import LeanTests.ThImport
import LeanTests.ThPair
import LeanTests.ThPixel
import LeanTests.ThProv
import LeanTests.ThRecipe
import LeanTests.ThRecipeJobs
import LeanTests.ThScenes
import LeanTests.ThTermColors
import LeanTests.ThemeDesignerMouse
import LeanTests.ThemeDesignerRegressions
import LeanTests.ThemeSampleMarks
import LeanTests.TimingGuard
import LeanTests.ToolchainCommitRegressions
import LeanTests.TreeWalks
import LeanTests.TrustFixes
import LeanTests.TrustPrompt
import LeanTests.TrustRecords
import LeanTests.TypedBreaks
import LeanTests.UndoSteps
import LeanTests.UnsavedQuestions
import LeanTests.UnsavedWork
import LeanTests.UserFileOpen
import LeanTests.VerdictCurrency
import LeanTests.VerdictOracle
import LeanTests.ViewConsistency
import LeanTests.VisibleDefects
import LeanTests.VisualPolish
import LeanTests.WebCommands
import LeanTests.WebGate
import LeanTests.WebJumpTrust
import LeanTests.WebLinkSource
import LeanTests.WebPageRegressions
import LeanTests.WebSlimRow
import LeanTests.WebTabLinks
import LeanTests.WebTabs
import LeanTests.WebToolbarKeyRegressions
import LeanTests.WelcomeLogo
import LeanTests.WelcomeTab
import LeanTests.Wheel
import LeanTests.WindowResizeDrag
import LeanTests.WorkspaceSymbols
import LeanTests.WorkspaceTrust

/-!
# The stub suite's units

The test units of `ideil-gui-test` (`LeanTests/Gui.lean`'s `main` runs `all`). Each line `f … ck` or
`f … r` below is one unit (`LeanTests/Support/Units.lean`): a new test module adds its line here,
anywhere in the list, and runs `python3 -I scripts/gen-registry.py`, which writes the imports
above. The file is merged with git's `union` driver, so two branches that each add a unit merge
without a conflict; `python3 -I scripts/gen-registry.py --check` (a static check) fails on a unit
listed twice or an import out of step.
-/

namespace LeanTests.StubUnits

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Result Check)

-- one `do` block of every module's run: deeper than the default limit
set_option maxRecDepth 1024 in
/-- Run the stub suite's units with the result counter `r` and the check callback `ck`;
`coreChecks` is the suite's own unit, the checks of `LeanTests/Gui.lean`. -/
def all (r : IO.Ref Result) (ck : Check) (coreChecks : IO.Ref Result → IO Unit) :
    IO Unit := units% do
  coreChecks r  -- the checks of `LeanTests/Gui.lean`
  GuiFeatures.run ck  -- GUI layer checks (LeanTests/GuiFeatures.lean)
  MacKeysRegressions.run ck  -- LeanTests/MacKeysRegressions.lean
  NativeKeys.run ck  -- the native view's key map (LeanTests/NativeKeys.lean)
  AccessibleText.run ck  -- logical source text and editing (LeanTests/AccessibleText.lean)
  InlineCompose.run ck  -- the input method's composition (LeanTests/InlineCompose.lean)
  TypedBreaks.run ck  -- a line break or tab typed outside a key event (LeanTests/TypedBreaks.lean)
  MacMenuBar.run ck  -- macOS menu bar (LeanTests/MacMenuBar.lean)
  MenuTerminalRegressions.run ck  -- LeanTests/MenuTerminalRegressions.lean
  BoundsCommandBar.run ck  -- boundaries, command bar, UI config (LeanTests/BoundsCommandBar.lean)
  QuickOpenChromeRegressions.run ck  -- LeanTests/QuickOpenChromeRegressions.lean
  ComparatorSearchRegressions.run ck  -- LeanTests/ComparatorSearchRegressions.lean
  ThemeDesignerRegressions.run ck  -- LeanTests/ThemeDesignerRegressions.lean
  EditorFileRegressions.run ck  -- LeanTests/EditorFileRegressions.lean
  KeySequenceRegressions.run ck  -- LeanTests/KeySequenceRegressions.lean
  QuickPickMouse.run ck  -- the quick pick and the mouse (LeanTests/QuickPickMouse.lean)
  WelcomeTab.run ck  -- the Welcome tab, Open Folder / File / Recent, the workspace switch
  ImageViewer.run ck  -- the image viewer (LeanTests/ImageViewer.lean)
  PerTypeLanguages.run ck  -- per-type languages (LeanTests/PerTypeLanguages.lean)
  LineEndings.run ck  -- one end-of-line sequence per document (LeanTests/LineEndings.lean)
  CommandMru.run ck  -- recently used commands in the palette (LeanTests/CommandMru.lean)
  MarkdownPreview.run ck  -- the Markdown preview and hover markdown
  SplitEditor.run ck  -- the split editor (LeanTests/SplitEditor.lean)
  SessionRestore.run ck  -- session restore per project (LeanTests/SessionRestore.lean)
  ThemeDesignerMouse.run ck  -- mouse control on the colour theme page
  PathPromptRegressions.run ck  -- LeanTests/PathPromptRegressions.lean
  SameFileRegressions.run ck  -- LeanTests/SameFileRegressions.lean
  PlaceholderMenuRegressions.run ck  -- LeanTests/PlaceholderMenuRegressions.lean
  PaletteEngineRegressions.run ck  -- LeanTests/PaletteEngineRegressions.lean
  SessionFolderRegressions.run ck  -- LeanTests/SessionFolderRegressions.lean
  WebCommands.run ck  -- the web window (LeanTests/WebCommands.lean)
  WebTabs.run ck  -- web tabs, jumps, Reveal, the site server (LeanTests/WebTabs.lean)
  PixelChromeBase.run ck  -- pixel chrome foundation (LeanTests/PixelChromeBase.lean)
  PixelChromeBase.timing ck
  TabMarkCost.timing ck  -- a timing unit: the marks of a 20-tab window read no text
  HiddenTabsPublish.run ck  -- the rows of hidden tabs and the engines' index: the states
  HiddenTabsPublish.timing ck  -- a timing unit: the rows of 40,000 hidden tabs, the engines' index
  PixelChrome.run ck  -- the chrome rebuild (LeanTests/PixelChrome.lean)
  LeanTests.PointerEvents.run ck  -- the pointer's records, trail, phases, pinch and script steps
  VisualPolish.run ck
  PixelChrome.tabs ck
  PixelChrome.side ck
  PixelChrome.crumbs ck
  PixelChrome.panel ck
  PixelChrome.scroll ck
  PixelChrome.pick ck
  PixelChrome.menus ck
  PixelChrome.find ck
  PixelChrome.overlays ck
  PixelChrome.toastWrap ck  -- a long build message's toast at every width
  PixelChrome.toastTwoNames ck  -- a quit message naming two items wraps inside its toast
  ChromePolish.run ck
  CellPagesPixel.run ck
  CellPagesPixel.infoTiming ck  -- a timing unit
  InteractionLeftovers.run ck
  WelcomeLogo.run ck
  Dark2026Theme.run ck  -- Dark 2026 (LeanTests/Dark2026Theme.lean)
  -- blueprint build / serve / cancel, the panel button row (LeanTests/BlueprintBuild.lean)
  BlueprintBuild.run ck
  MathlibDocs.run ck  -- Mathlib docs lookup (LeanTests/MathlibDocs.lean)
  ScratchpadPanel.run ck  -- the scratchpad (LeanTests/ScratchpadPanel.lean)
  Books.run ck  -- Open in Scratchpad from a book's code block (LeanTests/Books.lean)
  DialogsMouse.run ck  -- dialogs, popups, find bar (LeanTests/DialogsMouse.lean)
  ScrollbarsTabsMouse.run ck  -- scrollbars, gutter, status, tabs, panel, tree
  MenusMouse.run ck  -- menus everywhere (LeanTests/MenusMouse.lean)
  SorryTracker.run ck  -- the sorry tracker (LeanTests/SorryTracker.lean)
  -- Ready to Prove, the manifest fallback, nothing left of the reader (LeanTests/ReadyToProve.lean)
  ReadyToProve.run ck
  BlueprintFreshness.run ck  -- blueprint freshness (LeanTests/BlueprintFreshness.lean)
  BlueprintFreshness.realTiming ck  -- a timing unit: the real projects, when there
  LeanOutline.run ck  -- the Lean outline everywhere (LeanTests/LeanOutline.lean)
  LeanOutline.timing ck  -- a timing unit
  FeatureGaps.run ck  -- the feature matrix's gap tests (LeanTests/FeatureGaps.lean)
  WebPageRegressions.run ck  -- LeanTests/WebPageRegressions.lean
  TabStripRegressions.run ck  -- LeanTests/TabStripRegressions.lean
  MathPreviewModel.run ck  -- the inline math preview's model (LeanTests/MathPreviewModel.lean)
  MathPreviewModel.timing ck  -- a timing unit: the timing stage runs it
  MathRendered.run ck  -- rendered math (LeanTests/MathRendered.lean)
  MathRendered.timing ck  -- a timing unit
  -- a timing unit: a 500,001-line file against a 5,001-line one, its keystrokes and far jumps
  FarJump.timingWithKeys ck
  -- a timing unit: line breaks, undo and scrolling in 500,001 lines of 70 characters
  LargeFileEdits.run ck  -- the states: each sequence and each whole-text operation keeps the text
  LargeFileEdits.timing ck
  -- a timing unit: a 500,001-line file of declarations with the chrome on, by the caret's line
  LargeFileChrome.run ck
  LargeFileChrome.timing ck
  FindLarge.run ck
  FindLarge.timing ck  -- a timing unit: keys into the find bar over 500,001 lines
  ResidentBuilds.run ck  -- resident blueprint builds (LeanTests/ResidentBuilds.lean)
  GuiScriptHarness.run ck  -- the scripted-GUI assertion harness (LeanTests/GuiScriptHarness.lean)
  GuiScriptHarness.statusProblems ck
  GuiScriptHarness.sessionWeb ck
  GuiScriptHarness.statusLang ck
  GuiScriptHarness.statusLang ck 1280 800
  GuiScriptHarness.statusLang ck 1280 800 true
  GuiScriptHarness.panelPills ck
  GuiScriptHarness.panelPills ck 1440 900
  GuiScriptHarness.findClose ck
  -- regex engine, find toggles, web targets, external links
  RegexEngine.run ck
  RegexEngine.timing ck  -- a timing unit
  FindAndSearch.run ck
  FindAndSearch.scanTiming ck  -- a timing unit
  LiveResize.run ck  -- live resize
  MathTypingRegressions.run ck  -- typing in formulas, panes, web views
  WebToolbarKeyRegressions.run ck  -- web toolbars, the regex budget, macOS keys
  MacAppKeys.run ck  -- the macOS app's keys
  WebTabLinks.run ck  -- the web tab's links
  OwnSourceLinks.run ck  -- links into IDEiL's own source, the build identity
  ThemeSampleMarks.run ck  -- the small rows
  HelpMenuDocsServer.run ck  -- keyed servers, the Help menu
  ServeHardening.run ck  -- who may read through the site server (LeanTests/ServeHardening.lean)
  ServePolicy.run ck  -- the content policy of every response of the site server
  RepoHardening.run ck  -- an opened folder's git config, toolchain name, .gitignore
  RepoHardening.globTiming ck  -- a timing unit: the pathological glob
  LeanTests.WebGate.run ck  -- what a web page may make IDEiL do; the toolbar's location
  LocalHardening.run ck  -- a child's long line, an LSP header, controls, recovery copies, the build
  LocalHardening.lineTiming ck  -- a timing unit: a 15 MiB line
  LeanTests.SafeSave.run ck  -- a save never writes over a file it has not seen
  LeanTests.HotExit.run ck  -- durable recovery copies, the restore at start, quit without a prompt
  LeanTests.UnsavedWork.run ck  -- quit asks about tabs without a copy; dirty deletes ask
  LeanTests.QuitRuleChecks.run ck  -- every quit route names unsaved text before it is lost
  LeanTests.SharedSettingsFolder.run ck  -- recovery copies in a settings folder two computers share
  LeanTests.TimingGuard.run ck  -- the timing stage's load guard reads the load before and after
  LeanTests.OpaqueTimes.run ck  -- a measured time cannot be compared outside the bound helper
  LeanTests.WorkspaceTrust.run ck  -- what an opened folder may make IDEiL run (workspace trust)
  LeanTests.TrustPrompt.run ck  -- the trust prompt and the restricted-mode banner
  LeanTests.InvisibleChars.run ck  -- bidirectional and invisible characters shown, Problems row
  LeanTests.ProductBuild.run ck  -- the product honours no test hook; the test build does
  LeanTests.TreeWalks.run ck  -- one set of rules for every tree walk; .git never reached
  LeanTests.LakefileDefaults.run ck  -- a lakefile's default targets, read from its code
  LeanTests.TrustRecords.run ck  -- trust records as agreed, git's subject, the terminal title
  LeanTests.OwnFiles.run ck  -- the Lean files that the user made here need no question
  LeanTests.TrustFixes.run ck  -- the banner's colours, the close request, Stop Trusting, names
  QuitFromDialog.run ck  -- the quit key while a dialog is open quits
  LeanTests.UnsavedQuestions.run ck  -- asking again never answers a question about unsaved work
  GuiFlowHarness.run ck  -- the flows' harness: target offsets, a quit step with a dialog open
  SharedHelpers.run ck  -- the shared production helpers
  ConfigDirectory.run ck  -- one settings directory for every per-user file
  LeanTests.AppIdentity.run ck  -- the app's own names and the folders and bundles named after them
  ToolchainCommitRegressions.run ck  -- toolchain files and commits
  WindowResizeDrag.run ck  -- window resizing
  WindowResizeDrag.fillTiming ck  -- a timing unit
  KeyChordRegressions.run ck  -- unbound chords on the macOS key table
  PixelHitPath.run ck  -- the hit path and the frame, pinned over a matrix of states
  FindHelpViewModels.run ck  -- the find bar's and the key reference's view models
  FrameTraceTests.run ck  -- the frame trace's lines
  ResizeScroll.run ck  -- the editor's scroll kept on a resize
  FindReferences.run ck  -- references wait for the checked file; the other built modules
  WheelTests.run ck  -- one size-aware wheel path for every surface
  SplitViewTests.run ck  -- VS Code's split-view layout, its properties
  PointLayout.run ck  -- the GUI's point-first layout: resizes, sashes, the derived cells
  LeanTests.SubPoint.run ck  -- the sub-point chrome ops and `ChromeOp.translate`
  PxEmbed.run ck  -- composed frames embedded in the composed frame
  PixelScroll.run ck  -- pixel scrolling in the editor
  PaneScroll.run ck  -- pixel scrolling in the panes, the lists and the other tab kinds
  SmoothScrollTests.run ck  -- the smooth-scrolling setting and its eases
  LeanTests.SpaceMouse.run ck  -- controller sessions and recordings
  LeanTests.SpaceMouseCamera.run ck  -- CAD view input, the two drawing paths and the switch
  ViewConsistency.run ck  -- a changed view drawn in its normal form, presses on it
  TargetsFile.run ck  -- the named-targets file: written for a scripted run only
  IdleFrames.run ck  -- an idle window: a background frame showing what is shown is not drawn
  LongLine.run ck  -- very long lines: what is drawn and done past the render limit
  BufferSplit.run ck  -- the buffer's line cut on ASCII and other lines: the edits, the work
  UndoSteps.run ck  -- the undo history of changes: against the snapshots it replaced, the cost
  GlyphWarm.run ck  -- the editor's common glyphs rasterised once after the first frame
  FramePrimitives.run ck  -- the frame lowered to primitives: snapping, clips, bytes, cache
  LongLine.timing ck  -- very long lines: each frame kind within the budget (a timing unit)
  JobStart.timing ck  -- a job's starting frame does not do its work (a timing unit)
  OutlineHelpScratch.run ck  -- the outline, the key reference, the scratchpad by points
  CellLayoutTests.run ck  -- the terminal's layout on the split views, in cells
  SessionPoints.run ck  -- sessions in points: the old form, the split's ratio
  SearchScaleTests.run ck  -- search box and pickers at scale
  SearchOnTypeTests.run ck  -- Find in Files searches 300 ms after the last key
  FramePace.run ck  -- the frame loop's pace decision and its event poll
  ParityHarness.run ck  -- the parity runner's script step and probe
  AttrMath.run ck  -- comments inside attributes: colour and the math preview
  LeanTests.TexBackend.run ck  -- the math preview drawn by LeAnTeX
  LeanTests.PaneMath.run ck  -- formulas in hovers and the infoview, the panes' layout cache
  LeanTests.PaneMath.scrollTiming ck  -- a timing unit: a scrolled frame's cost and the length
  LeanTests.MathEdges.run ck  -- the math preview at its edges (formulas where they meet the window)
  LeanTests.MathCost.run ck  -- what looking at a formula may cost
  LeanTests.TextureCaches.run ck  -- the glyph atlas's packer and the texture stores' LRU
  LeanTests.KeptShots.run ck  -- the kept pixels of a shot read as an image (IdeilGui.Shot)
  LeanTests.MathCost.linearTiming ck  -- a timing unit: work linear in its input
  LeanTests.MathCost.costTiming ck  -- a timing unit: what looking at a formula costs in wall time
  DocsButton.run ck  -- the activity bar's Documentation item
  LeanTests.AutoBlueprintUi.run ck  -- Blueprint: Extract from Code
  LeanTests.CodeSiteUi.run ck  -- the generated blueprint site
  LeanTests.Scaffold.run ck  -- Blueprint: Create from Code
  LeanTests.ComparatorMigrate.run ck  -- Blueprint: Migrate Comparator Layout…
  LeanTests.CheckedWords.run ck  -- what each mark says was checked: labels, audit, help link
  LeanTests.SiteGenerator.run ck  -- the generator IDEiL runs and what it printed
  LeanTests.Library.run ck  -- the Library: catalogue, page, Get / Update / Remove, trust on Get
  LeanTests.Library.cancelTiming ck  -- a timing unit: Cancel's latency
  LeanTests.DocsBooks.run ck  -- the bundled books in Help: Documentation and the Library
  LeanTests.SymlinkOperations.run ck  -- symbolic links in removal, the Trash fallback, tree walks
  LeanTests.SymlinkScanDeleteDialogs.run ck  -- links in the scan, shown names, delete dialogs
  LeanTests.GoalTiming.run ck  -- when the infoview asks for the goals after cursor moves
  LeanTests.GoalsWhileChecking.runAll ck  -- goals while the file is checked
  LeanTests.TermToolchain.run ck  -- the toolchain the terminal panel's lean and lake find
  LeanTests.FollowAppearance.run ck  -- Follow macOS Appearance kept across launches
  LeanTests.StayRestricted.reducer ck  -- a remembered Stay restricted: the prompt and Manage Trust
  LeanTests.StayRestricted.disk ck  -- a remembered Stay restricted: the file, tampered files
  ThColor.run ck  -- the colour core: OKLab, gamut mapping, WCAG contrast, the solver
  ThRecipe.run ck  -- theme rules and recipes: derive, Fit, the #@ lines, the IDEiL presets
  ThFile.run ck  -- the recipe in theme.conf: reader, writer, hostile #@ lines
  ThScenes.run ck  -- the theme designer's sample scenes
  ThProv.runAll ck  -- paint provenance: guards, codes and the quick presets' probes
  ThProv.runTiming ck  -- a timing unit (IDEIL_THEME_NO_TIMING=1 leaves it out)
  LeanTests.WebJumpTrust.run ck  -- jumps out of web tabs into files, trusted and restricted
  LeanTests.WebLinkSource.run ck  -- where a page comes from: its links, Open in Scratchpad, schemes
  ThDesigner.run ck  -- the preview-first theme designer in cells
  ThDesigner.runAll ck  -- the designer: pointing, reach, counts, Fix
  ThDesigner.runTiming ck  -- a timing unit (IDEIL_THEME_NO_TIMING=1 leaves it out)
  ThTermColors.run ck  -- the terminal's colours: query, parser, decoder, scoring
  ThTermColors.runAll ck  -- dark16 measured against the terminal's answered colours
  ThRecipeJobs.run ck  -- the designer's recipe: its job, the theme file, Fix
  ThRecipeJobs.runScenes ck  -- f on terminal.black, a on every page
  ThPixel.runAll ck  -- the designer's pixel chrome: pointing, hover, outlines, mouse
  ThCompose.runAll ck  -- the preview composed into the window: embed, guard, caps, palette
  ThDraw.runAll ck  -- the slots the views started drawing
  ThRecipeJobs.runTiming ck  -- a timing unit (IDEIL_THEME_NO_TIMING=1 leaves it out)
  ThPixel.runTiming ck  -- a timing unit (IDEIL_THEME_NO_TIMING=1 leaves it out)
  ThCompose.runTiming ck  -- a timing unit (IDEIL_THEME_NO_TIMING=1 leaves it out)
  ThCheck.run ck  -- the Check page's keys, depth steps, no colour-blindness simulation
  ThCheck.runAll ck  -- the Check page: the list, Fix, Fix all, depth, the presets, the mouse
  ThCheck.runTiming ck  -- a timing unit (IDEIL_THEME_NO_TIMING=1 leaves it out)
  ThPair.run ck  -- the light and dark pair: generation, the #@ lines, the Mode switch
  ThPair.runAll ck  -- the Pair view and following the macOS appearance, on the scenes
  ThPair.runTiming ck  -- a timing unit (IDEIL_THEME_NO_TIMING=1 leaves it out)
  LeanTests.CodeSiteStatements.run ck  -- generated sites' statements; declarations after a rebuild
  ThImport.run ck  -- VS Code colour theme import and export, the import preview
  ThHeader.run ck  -- the designer's header at every width, Filter, Contrast, exactness
  ThBudget.timing ck  -- a timing unit: the designer's budgets at both window sizes
  ThFixes.run ck  -- the designer's fixes: undo, filter, reach, controls, contrast, import, jobs
  ThFixes.shellTiming ck  -- a timing unit: the slow keys through the shell
  WorkspaceSymbols.run ck  -- Go to Symbol in Workspace: the index, the picker, the bridge
  WorkspaceSymbols.timing ck  -- a timing unit: ranking an answer on the main thread
  LeanTests.SmartCase.run ck  -- smart case and the capitals outside ASCII
  LeanTests.ReplaceInFilesDialog.run ck  -- Replace in Files: Replace and Cancel, the disk
  LeanTests.SymbolTiming.run ck  -- when Go to Symbol in Workspace asks and shows
  BuildVerifyTests.run ck  -- Help: Verify This Build: the command, the dialog, the check
  LeanTests.MessageCaret.run ck  -- the message and the caret drawn once
  LeanTests.MessageCut.run ck  -- a message cut to its rows never leaves its positive half alone
  LeanTests.EngineStartMessages.run ck  -- what an engine says while it starts
  LeanTests.LookupPermit.run ck  -- a running Lake lookup asks its own permit
  LeanTests.NoSettingsFolder.run ck  -- a launch without a settings folder
  -- string control sequences in the input are never keys
  LeanTests.StringSequences.run ck
  LeanTests.SettingsFiles.run ck  -- the settings folder's bounded reader and safe writer
  -- theme files and terminal input end; the pointer over the Library page
  LeanTests.LibraryPointer.run ck
  LeanTests.VisibleDefects.run ck  -- small visible defects: presses, outlines, scroll bars, marks
  LeanTests.StatusBarHidden.run ck  -- the status bar hidden by default; the tabs' check state
  LeanTests.OutlineSash.run ck  -- the OUTLINE section at any height: its sash in points
  LeanTests.ResizeMonotonic.run ck  -- pane edges stay or follow the window's bottom by points
  LeanTests.PanelOverflow.run ck  -- the panel's overflow menu for the tabs that do not fit
  LeanTests.WebSlimRow.run ck  -- the slim row of IDEiL's own sites; external pages keep the address
  LeanTests.MathEdges.noDrops ck  -- no frame of the run dropped an op from the op store
  LeanTests.JsonNesting.run ck  -- IDEiL's nesting cap on the JSON it reads from a project
  LeanTests.FolderArg.run ck  -- the folder argument as DIR/, DIR/., ./DIR: the same keys
  ScrollbarPoints.run ck  -- scroll bars by points; presses against what is drawn
  LeanTests.ListSliders.run ck  -- one list slider model: quick pick, Library page, designer list
  LeanTests.DialogLayout.run ck  -- every pixel dialog's body wrapped whole, at both window sizes
  LeanTests.EngineItemSwitch.run ck  -- the engine item in the tick of a tab switch
  LeanTests.BannerSlots.run ck  -- the restricted-mode banner reads an imported theme's banner keys
  LeanTests.TestEntryPoints.run ck  -- every test module's run / timing is run by a gate
  LeanTests.ImageSource.run ck  -- the source line of images PILean generated
  LeanTests.ImageStanding.run ck  -- the standing a figure's file and manifest record
  LeanTests.ImageRows.run ck  -- the image tab's rows: quoted file texts, broken into lines
  LeanTests.UserFileOpen.run ck  -- opening FIFOs, devices, link loops, huge files
  PendingFrames.run ck  -- a frame pending work asks for is drawn, also when idle
  LeanTests.HiddenBarSignals.run ck  -- a search's end and a stale site, with the bar hidden
  LeanTests.ProcSample.run ck  -- a gone worker sampled without ps; a session's tree ended
  LeanTests.ProcSample.liveness ck  -- the process probe and the removals that rest on it
  LeanTests.ClosedRows.run ck  -- selections and edits over closed rows, what a header says
  LeanTests.HeaderKeys.run ck  -- the keys at the header of a row, open or closed
  LeanTests.CodeFolding.run ck  -- folded lines and rows against plain models and a plain tab
  EditDiff.run ck  -- the editor against a model of its text (differential)
  TexMacrosTest.run ck  -- a project's TeX macros in the editor's formulas
  LeanTests.CheckerSource.run ck
  LeanTests.TabCheckStates.run ck  -- every engine, kernel and check state of a tab
  LeanTests.FileIconsDrawn.run ck  -- drawn file icons: the mapping, the op, the setting, the store
  LeanTests.VerdictCurrency.run ck  -- a positive mark only for a current verdict
  LeanTests.ProjectSettings.run ck  -- a project's settings reach into the packages it has on disk
  LeanTests.EngineInputs.run ck  -- the inputs an engine lists for its check
  LeanTests.EngineInputs.toolchainRealPaths ck  -- a file is the toolchain's by its real path
  LeanTests.TerminalUntrustedText.paste ck  -- a paste cannot end itself or send an escape
  LeanTests.TerminalUntrustedText.notice ck  -- a folder name in the terminal shows its markers
  LeanTests.TerminalPasteWarning.rule ck  -- a paste of more lines asks first, as in VS Code
  LeanTests.TerminalPasteWarning.question ck  -- the question, its preview and its buttons
  LeanTests.TerminalPasteWarning.dontAsk ck  -- Do not ask me again sets the setting to never
  LeanTests.PrintedNames.blueprintStatus ck  -- names in --blueprint-status as pictures
  LeanTests.PrintedNames.recoveryMessages ck  -- names in the recovery messages as pictures
  LeanTests.PrintedNames.internalError ck  -- an internal error's file name as pictures
  LeanTests.VerdictOracle.run ck  -- a positive mark against ground truth, through the real loop
  LeanTests.HostileFolder.run ck  -- links in a hostile folder never lead its readers out
  LeanTests.CadKernel.run ck  -- the pinned CAD kernel: exact volumes, areas and refusals
  LeanTests.CadMesh.run ck  -- triangles with a stated bound: closed forms, loops, counterexamples
  LeanTests.CadHoles.run ck  -- plates with rows and grids of holes, covered once and closed
  LeanTests.CadMesh.timing ck  -- a timing unit: a ball cut close to its pole in 40,000 triangles
  LeanTests.CadScene.run ck  -- the CAD scene format: round trips, golden files, each refusal
  LeanTests.Pass3D.run ck  -- the 3D pass on the stub: commands read back, residency, matrices
  LeanTests.CadView.run ck  -- the CAD view: picture, edges, versions, refusals, labels
  LeanTests.Rings.run ck  -- the rings: strokes, places, icons, drawing, settings
  LeanTests.RingsMouse.run ck  -- the rings over a CAD view: gestures through the reducer
  LeanTests.CadLoad.run ck  -- the CAD view: a coarse scene, then the settled one
  LeanTests.CadPicture.run ck  -- the picture of the CAD layout: grid, axes, buttons, light
  LeanTests.CadViewGpu.run ck  -- the CAD view on the 3D pass: one upload, draws, fallbacks, label
  LeanTests.CadBodies.run ck  -- a part of several bodies: show, hide, color, merge, picture
  LeanTests.CadBodies.gestures ck  -- the same with leancad's scenes: points, clicks, commands
  LeanTests.CadPick.run ck  -- the part under the pointer: a cube by hand, edges, the box tree
  LeanTests.CadSelect.run ck  -- a selected part after an edit: followed or given up
  LeanTests.CadPointer.run ck  -- mouse and trackpad in the CAD view; the selection and its source
  LeanTests.FormPicks.run ck  -- edges and faces by name, and what answers a refusal
  LeanTests.CadForm.run ck  -- the form of an operation: keys, pointer and picks
  LeanTests.CadPreview.run ck  -- the preview of an operation in the picture
  LeanTests.CadPreview.written ck  -- the preview with the real writer: a hole, refusals, `sorry`
  LeanTests.CadProgress.run ck  -- a part whose bodies come one after the other: Stop, limit, OK
  LeanTests.CadInput.run ck  -- the CAD view's camera, layers, colours and worker messages
  LeanTests.CadFrame.run ck  -- a CAD picture's frame against its pixels; a refused solid
  LeanTests.BundledLibs.run ck  -- the libraries that come with the app: list, folders, rules
  LeanTests.SketchSteps.run ck  -- the sketcher's construction steps in exact numbers
  LeanTests.SketchSolve.run ck  -- sample sketches solved exactly; the budget on number size
  LeanTests.SketchRefusals.run ck  -- each refusal of the sketch planner and solver, with its reason
  LeanTests.SketchChecks.run ck  -- the sketch solver's exact check of each constraint and choice
  LeanTests.SketchAcceptance.run ck  -- independent checks of sketch values
  LeanTests.SketchDrag.run ck  -- approximate sketch fits and drag previews
  LeanTests.SketchStates.run ck  -- what is fixed, free or in conflict in a sketch; places
  LeanTests.SketchFile.run ck  -- `#sketch` in a file, the worker's answers, the time of a move
  LeanTests.SketchFile.messages ck  -- `#sketch` in a file: messages, places, answers
  LeanTests.SketchMode.run ck  -- sketch mode: gestures, drags, the frame
  LeanTests.SketchMode.gestures ck  -- sketch mode by clicks and keys: the text
  LeanTests.SketchPlanes.run ck  -- the planes of sketches: text, frames, the pointer
  LeanTests.FeatureWrite.run ck  -- the features of a part: made, changed, undone; the table
  LeanTests.FeatureWrite.changes ck  -- the features of a part in a document: made, undone
  LeanTests.FeatureForms.run ck  -- a form changes what was changed in it and nothing else
  LeanTests.KeepArguments.run ck  -- an argument written by hand outlives a change of the operation
  LeanTests.LoftMode.run ck  -- the kind of a loft: the ring, the menu, the text, the undo
  LeanTests.LoftMode.gestures ck  -- the kind of a loft by the ring and the menu: the text
  LeanTests.PartRows.run ck  -- the part up to a feature, the states, the linked selection
  LeanTests.PartRows.gestures ck  -- the part up to a feature, in a document
  LeanTests.FeatureJson.run ck  -- the features of a part as JSON, as the CAD worker derives it
  LeanTests.CadFresh.run ck  -- body marks and the sources of selected faces
  LeanTests.CadFresh.gestures ck  -- selected rows, edits, late answers and restarts
  LeanTests.CadTree.run ck  -- the rows of the CAD layout and its picture: one selection, the states
  LeanTests.CadTree.gestures ck  -- rows and picture pressed: the selection, the words
  LeanTests.RowWords.run ck  -- the words of the rows, a long volume, names, plain words
  LeanTests.RowWords.stepWords ck  -- the words of the rows of steps that a file has
  LeanTests.FeatureOps.run ck  -- a part made by clicks: forms, rows, keys, the undo
  LeanTests.FeatureOps.parts ck  -- a part by clicks, from the first solid to the last undo
  LeanTests.FeatureOps.idle ck  -- the words of steps that do nothing
  LeanTests.FeatureOps.copies ck  -- copies, the order of the rows, rows that are dragged
  LeanTests.FeatureOps.sketches ck  -- sketches, and bodies split by them
  LeanTests.FeatureOps.dressed ck  -- edges and faces picked for rounds, chamfers, shells, drafts
  LeanTests.FeatureOps.tips ck  -- parts whose edges end in a point
  LeanTests.CadSave.run ck  -- a part is saved while its picture, a row or a form has the keyboard
  LeanTests.CadLayoutUI.run ck  -- the CAD layout: on and off, its ribbon, New Part
  LeanTests.CadPrint.run ck  -- the exports: closed surfaces, STL, 3MF and STEP, the form
  LeanTests.ExportCurrent.run ck  -- an export is of one text, one session and one request
  LeanTests.CadCavities.run ck  -- printing cavities, point contacts and refinement
  LeanTests.CadLabels.run ck  -- labels and the bodies to which they apply
  LeanTests.SketchFeatures.run ck  -- sketches as features: planes, turns, holes, cuts
  LeanTests.SketchOutlines.run ck  -- picks on a sketch with several outlines after a change
  LeanTests.SketchSolids.run ck  -- sketches to solids to exact volumes

end LeanTests.StubUnits
