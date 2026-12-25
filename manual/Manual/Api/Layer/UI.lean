/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta
import Manual.Api.Ideil.UI.AccessibleText
import Manual.Api.Ideil.UI.AppMsg
import Manual.Api.Ideil.UI.BackupText
import Manual.Api.Ideil.UI.BlueprintFresh
import Manual.Api.Ideil.UI.BuildPanel
import Manual.Api.Ideil.UI.CadBodies
import Manual.Api.Ideil.UI.CadBodyColor
import Manual.Api.Ideil.UI.CadCamera
import Manual.Api.Ideil.UI.CadColor
import Manual.Api.Ideil.UI.CadDiff
import Manual.Api.Ideil.UI.CadDrawn
import Manual.Api.Ideil.UI.CadFeatures
import Manual.Api.Ideil.UI.CadFill
import Manual.Api.Ideil.UI.CadInput
import Manual.Api.Ideil.UI.CadLayer
import Manual.Api.Ideil.UI.CadLayoutState
import Manual.Api.Ideil.UI.CadLinks
import Manual.Api.Ideil.UI.CadLoad
import Manual.Api.Ideil.UI.CadLoftKind
import Manual.Api.Ideil.UI.CadPane
import Manual.Api.Ideil.UI.CadPart
import Manual.Api.Ideil.UI.CadPick
import Manual.Api.Ideil.UI.CadPreview
import Manual.Api.Ideil.UI.CadPrint
import Manual.Api.Ideil.UI.CadReady
import Manual.Api.Ideil.UI.CadSelect
import Manual.Api.Ideil.UI.CadSketch
import Manual.Api.Ideil.UI.CadSketchKind
import Manual.Api.Ideil.UI.CadWords
import Manual.Api.Ideil.UI.CellFind
import Manual.Api.Ideil.UI.CellHelp
import Manual.Api.Ideil.UI.Chrome
import Manual.Api.Ideil.UI.CodeActions
import Manual.Api.Ideil.UI.Codicon
import Manual.Api.Ideil.UI.ColorPicker
import Manual.Api.Ideil.UI.CommandRows
import Manual.Api.Ideil.UI.Commands
import Manual.Api.Ideil.UI.ComparatorText
import Manual.Api.Ideil.UI.Completion
import Manual.Api.Ideil.UI.Composition
import Manual.Api.Ideil.UI.Config
import Manual.Api.Ideil.UI.ContextMenu
import Manual.Api.Ideil.UI.Debounce
import Manual.Api.Ideil.UI.DeclStatus
import Manual.Api.Ideil.UI.Dialog
import Manual.Api.Ideil.UI.Diff
import Manual.Api.Ideil.UI.DisplayMap
import Manual.Api.Ideil.UI.DocsUrl
import Manual.Api.Ideil.UI.Draw.Embed
import Manual.Api.Ideil.UI.Draw.Frame
import Manual.Api.Ideil.UI.EngineReport
import Manual.Api.Ideil.UI.EngineWorkers
import Manual.Api.Ideil.UI.Event
import Manual.Api.Ideil.UI.FileIcons
import Manual.Api.Ideil.UI.FileTree
import Manual.Api.Ideil.UI.Find
import Manual.Api.Ideil.UI.FoldRanges
import Manual.Api.Ideil.UI.Folding
import Manual.Api.Ideil.UI.Form.Basic
import Manual.Api.Ideil.UI.Form.Geo
import Manual.Api.Ideil.UI.Form.TextField
import Manual.Api.Ideil.UI.FormAnswer
import Manual.Api.Ideil.UI.FormEdit
import Manual.Api.Ideil.UI.FormFix
import Manual.Api.Ideil.UI.FormHost
import Manual.Api.Ideil.UI.FormOp
import Manual.Api.Ideil.UI.FormPick
import Manual.Api.Ideil.UI.FormPlace
import Manual.Api.Ideil.UI.Fuzzy
import Manual.Api.Ideil.UI.FuzzyScore
import Manual.Api.Ideil.UI.Git
import Manual.Api.Ideil.UI.Highlight
import Manual.Api.Ideil.UI.Hover
import Manual.Api.Ideil.UI.HoverFlow
import Manual.Api.Ideil.UI.HoverItems
import Manual.Api.Ideil.UI.IconGap
import Manual.Api.Ideil.UI.Image
import Manual.Api.Ideil.UI.ImageManifest
import Manual.Api.Ideil.UI.ImageSource
import Manual.Api.Ideil.UI.Infoview
import Manual.Api.Ideil.UI.KeyMap
import Manual.Api.Ideil.UI.Layout
import Manual.Api.Ideil.UI.Layout.Cells
import Manual.Api.Ideil.UI.Layout.Points
import Manual.Api.Ideil.UI.Layout.Px
import Manual.Api.Ideil.UI.Layout.Rect
import Manual.Api.Ideil.UI.Layout.SplitView
import Manual.Api.Ideil.UI.LexAhead
import Manual.Api.Ideil.UI.Library
import Manual.Api.Ideil.UI.LibraryState
import Manual.Api.Ideil.UI.ListSlider
import Manual.Api.Ideil.UI.Markdown
import Manual.Api.Ideil.UI.MarkdownState
import Manual.Api.Ideil.UI.MathView
import Manual.Api.Ideil.UI.MenuTree
import Manual.Api.Ideil.UI.Nav
import Manual.Api.Ideil.UI.Ndof
import Manual.Api.Ideil.UI.Outline
import Manual.Api.Ideil.UI.OutlineLean
import Manual.Api.Ideil.UI.OwnFiles
import Manual.Api.Ideil.UI.Paint.Decode
import Manual.Api.Ideil.UI.Paint.Pairs
import Manual.Api.Ideil.UI.Paint.Probe
import Manual.Api.Ideil.UI.Paint.Types
import Manual.Api.Ideil.UI.Panel
import Manual.Api.Ideil.UI.PanelRows
import Manual.Api.Ideil.UI.PasteWarning
import Manual.Api.Ideil.UI.PickKind
import Manual.Api.Ideil.UI.PxBegin
import Manual.Api.Ideil.UI.PxCad
import Manual.Api.Ideil.UI.PxCadPreview
import Manual.Api.Ideil.UI.PxCadSelect
import Manual.Api.Ideil.UI.PxChrome
import Manual.Api.Ideil.UI.PxCorner
import Manual.Api.Ideil.UI.PxCrumbs
import Manual.Api.Ideil.UI.PxDialog
import Manual.Api.Ideil.UI.PxDiff
import Manual.Api.Ideil.UI.PxFind
import Manual.Api.Ideil.UI.PxForm
import Manual.Api.Ideil.UI.PxFrame
import Manual.Api.Ideil.UI.PxGutter
import Manual.Api.Ideil.UI.PxHelp
import Manual.Api.Ideil.UI.PxHover
import Manual.Api.Ideil.UI.PxIcons
import Manual.Api.Ideil.UI.PxImage
import Manual.Api.Ideil.UI.PxInfo
import Manual.Api.Ideil.UI.PxInfoBody
import Manual.Api.Ideil.UI.PxLibrary
import Manual.Api.Ideil.UI.PxMenu
import Manual.Api.Ideil.UI.PxPanel
import Manual.Api.Ideil.UI.PxPanelList
import Manual.Api.Ideil.UI.PxPick
import Manual.Api.Ideil.UI.PxPicker
import Manual.Api.Ideil.UI.PxPlanes
import Manual.Api.Ideil.UI.PxRibbon
import Manual.Api.Ideil.UI.PxRing
import Manual.Api.Ideil.UI.PxRows
import Manual.Api.Ideil.UI.PxScroll
import Manual.Api.Ideil.UI.PxSide
import Manual.Api.Ideil.UI.PxSketch
import Manual.Api.Ideil.UI.PxTabs
import Manual.Api.Ideil.UI.PxTargets
import Manual.Api.Ideil.UI.PxThemeEd
import Manual.Api.Ideil.UI.PxThemeSample
import Manual.Api.Ideil.UI.PxTitle
import Manual.Api.Ideil.UI.PxTrust
import Manual.Api.Ideil.UI.PxWeb
import Manual.Api.Ideil.UI.PxWelcome
import Manual.Api.Ideil.UI.QuickPick
import Manual.Api.Ideil.UI.QuitRule
import Manual.Api.Ideil.UI.Reduce
import Manual.Api.Ideil.UI.Ribbon
import Manual.Api.Ideil.UI.Ring
import Manual.Api.Ideil.UI.RingIcons
import Manual.Api.Ideil.UI.RingSets
import Manual.Api.Ideil.UI.RowHeaders
import Manual.Api.Ideil.UI.RowScroll
import Manual.Api.Ideil.UI.Run
import Manual.Api.Ideil.UI.RunAutoBlueprint
import Manual.Api.Ideil.UI.RunBackup
import Manual.Api.Ideil.UI.RunBlueprint
import Manual.Api.Ideil.UI.RunBlueprintFresh
import Manual.Api.Ideil.UI.RunBounds
import Manual.Api.Ideil.UI.RunCad
import Manual.Api.Ideil.UI.RunCadBodies
import Manual.Api.Ideil.UI.RunCadCamera
import Manual.Api.Ideil.UI.RunCadExport
import Manual.Api.Ideil.UI.RunCadFeatures
import Manual.Api.Ideil.UI.RunCadLayout
import Manual.Api.Ideil.UI.RunCadPreview
import Manual.Api.Ideil.UI.RunCadPrint
import Manual.Api.Ideil.UI.RunCadSelect
import Manual.Api.Ideil.UI.RunCadTree
import Manual.Api.Ideil.UI.RunChrome
import Manual.Api.Ideil.UI.RunCodeSite
import Manual.Api.Ideil.UI.RunComparatorMigrate
import Manual.Api.Ideil.UI.RunCore
import Manual.Api.Ideil.UI.RunDialog
import Manual.Api.Ideil.UI.RunDiff
import Manual.Api.Ideil.UI.RunDisk
import Manual.Api.Ideil.UI.RunDocs
import Manual.Api.Ideil.UI.RunEdit
import Manual.Api.Ideil.UI.RunEol
import Manual.Api.Ideil.UI.RunFeature
import Manual.Api.Ideil.UI.RunFeatureOps
import Manual.Api.Ideil.UI.RunFold
import Manual.Api.Ideil.UI.RunForm
import Manual.Api.Ideil.UI.RunGit
import Manual.Api.Ideil.UI.RunHelp
import Manual.Api.Ideil.UI.RunImage
import Manual.Api.Ideil.UI.RunImageSource
import Manual.Api.Ideil.UI.RunInfoview
import Manual.Api.Ideil.UI.RunLang
import Manual.Api.Ideil.UI.RunLexAhead
import Manual.Api.Ideil.UI.RunLibrary
import Manual.Api.Ideil.UI.RunLoft
import Manual.Api.Ideil.UI.RunMarkdown
import Manual.Api.Ideil.UI.RunMenu
import Manual.Api.Ideil.UI.RunMouse
import Manual.Api.Ideil.UI.RunMru
import Manual.Api.Ideil.UI.RunNav
import Manual.Api.Ideil.UI.RunPanel
import Manual.Api.Ideil.UI.RunPick
import Manual.Api.Ideil.UI.RunRing
import Manual.Api.Ideil.UI.RunRowDrag
import Manual.Api.Ideil.UI.RunScaffold
import Manual.Api.Ideil.UI.RunScratch
import Manual.Api.Ideil.UI.RunSearch
import Manual.Api.Ideil.UI.RunSketch
import Manual.Api.Ideil.UI.RunSmooth
import Manual.Api.Ideil.UI.RunSorries
import Manual.Api.Ideil.UI.RunSplit
import Manual.Api.Ideil.UI.RunSymbols
import Manual.Api.Ideil.UI.RunTerminal
import Manual.Api.Ideil.UI.RunTexMacros
import Manual.Api.Ideil.UI.RunTheme
import Manual.Api.Ideil.UI.RunTree
import Manual.Api.Ideil.UI.RunTreeOps
import Manual.Api.Ideil.UI.RunTrust
import Manual.Api.Ideil.UI.RunVerify
import Manual.Api.Ideil.UI.RunWeb
import Manual.Api.Ideil.UI.RunWebJump
import Manual.Api.Ideil.UI.RunWebTab
import Manual.Api.Ideil.UI.RunWorkspace
import Manual.Api.Ideil.UI.Scene
import Manual.Api.Ideil.UI.Scene.Build
import Manual.Api.Ideil.UI.Scene.Completion
import Manual.Api.Ideil.UI.Scene.Dialog
import Manual.Api.Ideil.UI.Scene.Diff
import Manual.Api.Ideil.UI.Scene.Hover
import Manual.Api.Ideil.UI.Scene.Id
import Manual.Api.Ideil.UI.Scene.Markdown
import Manual.Api.Ideil.UI.Scene.Menu
import Manual.Api.Ideil.UI.Scene.Search
import Manual.Api.Ideil.UI.Scene.Split
import Manual.Api.Ideil.UI.Scene.Terminal
import Manual.Api.Ideil.UI.Scene.Workbench
import Manual.Api.Ideil.UI.Scratch
import Manual.Api.Ideil.UI.Scrollbar
import Manual.Api.Ideil.UI.Search
import Manual.Api.Ideil.UI.SearchHit
import Manual.Api.Ideil.UI.Session
import Manual.Api.Ideil.UI.SessionText
import Manual.Api.Ideil.UI.SketchBar
import Manual.Api.Ideil.UI.SketchDraw
import Manual.Api.Ideil.UI.SketchEdit
import Manual.Api.Ideil.UI.SketchPlane
import Manual.Api.Ideil.UI.SketchShape
import Manual.Api.Ideil.UI.SmoothScroll
import Manual.Api.Ideil.UI.Sorries
import Manual.Api.Ideil.UI.State
import Manual.Api.Ideil.UI.State.Access
import Manual.Api.Ideil.UI.State.Blueprint
import Manual.Api.Ideil.UI.State.CadLayout
import Manual.Api.Ideil.UI.State.Cmd
import Manual.Api.Ideil.UI.State.Doc
import Manual.Api.Ideil.UI.State.Engine
import Manual.Api.Ideil.UI.State.Fold
import Manual.Api.Ideil.UI.State.Frame
import Manual.Api.Ideil.UI.State.Groups
import Manual.Api.Ideil.UI.State.Layout
import Manual.Api.Ideil.UI.State.Math
import Manual.Api.Ideil.UI.State.Nav
import Manual.Api.Ideil.UI.State.Problems
import Manual.Api.Ideil.UI.State.Record
import Manual.Api.Ideil.UI.State.TabCheck
import Manual.Api.Ideil.UI.State.TabStrip
import Manual.Api.Ideil.UI.Terminal
import Manual.Api.Ideil.UI.TexMath
import Manual.Api.Ideil.UI.Theme
import Manual.Api.Ideil.UI.ThemeCheck
import Manual.Api.Ideil.UI.ThemeCheck.Depth
import Manual.Api.Ideil.UI.ThemeEditor
import Manual.Api.Ideil.UI.ThemeEditor.Card
import Manual.Api.Ideil.UI.ThemeEditor.Check
import Manual.Api.Ideil.UI.ThemeEditor.Edit
import Manual.Api.Ideil.UI.ThemeEditor.Header
import Manual.Api.Ideil.UI.ThemeEditor.Import
import Manual.Api.Ideil.UI.ThemeEditor.Keys
import Manual.Api.Ideil.UI.ThemeEditor.Layout
import Manual.Api.Ideil.UI.ThemeEditor.List
import Manual.Api.Ideil.UI.ThemeEditor.Pages
import Manual.Api.Ideil.UI.ThemeEditor.Preview
import Manual.Api.Ideil.UI.ThemeEditor.Tray
import Manual.Api.Ideil.UI.ThemeImportReport
import Manual.Api.Ideil.UI.ThemePalette
import Manual.Api.Ideil.UI.ThemePreview.Cache
import Manual.Api.Ideil.UI.ThemePreview.Kick
import Manual.Api.Ideil.UI.ThemeRecipe
import Manual.Api.Ideil.UI.ThemeRules
import Manual.Api.Ideil.UI.ThemeSlot
import Manual.Api.Ideil.UI.ThemeSpec
import Manual.Api.Ideil.UI.ThemeVsCode
import Manual.Api.Ideil.UI.TrustPolicy
import Manual.Api.Ideil.UI.TrustPrompt
import Manual.Api.Ideil.UI.TrustState
import Manual.Api.Ideil.UI.UiText
import Manual.Api.Ideil.UI.Update
import Manual.Api.Ideil.UI.VM.CellHit
import Manual.Api.Ideil.UI.VM.Find
import Manual.Api.Ideil.UI.VM.Help
import Manual.Api.Ideil.UI.VM.Hit
import Manual.Api.Ideil.UI.VM.Types
import Manual.Api.Ideil.UI.VerifyBuild
import Manual.Api.Ideil.UI.View
import Manual.Api.Ideil.UI.View.Bars
import Manual.Api.Ideil.UI.View.Editor
import Manual.Api.Ideil.UI.View.Overlays
import Manual.Api.Ideil.UI.View.Panes
import Manual.Api.Ideil.UI.View.StatusBar
import Manual.Api.Ideil.UI.WebPolicy
import Manual.Api.Ideil.UI.Welcome
import Manual.Api.Ideil.UI.Wheel
import Manual.Api.Ideil.UI.WorkspaceSymbols

-- GENERATED by `bash scripts/api-coverage.sh --update` from `lake exe ideil-doc-check --tsv`,
-- scripts/layers.txt and the sources. Do not edit: regenerate.

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "The UI Core" =>
%%%
tag := "api-layer-ui"
shortTitle := "UI"
%%%

The UI layer: the UI core: state, reducer, commands, key maps, views, pixel chrome (pure). Its
modules, with the title of each module's docstring:

* {ref "api-Ideil.UI.AccessibleText"}[`Ideil.UI.AccessibleText`] — Source text for accessibility
* {ref "api-Ideil.UI.AppMsg"}[`Ideil.UI.AppMsg`] — Async shell answers
* {ref "api-Ideil.UI.BackupText"}[`Ideil.UI.BackupText`] — Recovery copy text
* {ref "api-Ideil.UI.BlueprintFresh"}[`Ideil.UI.BlueprintFresh`] — Blueprint freshness: the data of
  the reducer
* {ref "api-Ideil.UI.BuildPanel"}[`Ideil.UI.BuildPanel`] — Build panel
* {ref "api-Ideil.UI.CadBodies"}[`Ideil.UI.CadBodies`] — The bodies of a CAD view
* {ref "api-Ideil.UI.CadBodyColor"}[`Ideil.UI.CadBodyColor`] — The colors of bodies in the text of a
  document
* {ref "api-Ideil.UI.CadCamera"}[`Ideil.UI.CadCamera`] — The camera of a CAD view
* {ref "api-Ideil.UI.CadColor"}[`Ideil.UI.CadColor`] — The colours of a CAD view
* {ref "api-Ideil.UI.CadDiff"}[`Ideil.UI.CadDiff`] — What differs between two scenes of a part
* {ref "api-Ideil.UI.CadDrawn"}[`Ideil.UI.CadDrawn`] — What is drawn for a CAD view
* {ref "api-Ideil.UI.CadFeatures"}[`Ideil.UI.CadFeatures`] — The features of a CAD view, and how a
  feature, the picture and the text find each other
* {ref "api-Ideil.UI.CadFill"}[`Ideil.UI.CadFill`] — Marked faces over the picture of the CPU
* {ref "api-Ideil.UI.CadInput"}[`Ideil.UI.CadInput`] — The order of the layers of a CAD view
* {ref "api-Ideil.UI.CadLayer"}[`Ideil.UI.CadLayer`] — The pointer over the picture of a CAD view
* {ref "api-Ideil.UI.CadLayoutState"}[`Ideil.UI.CadLayoutState`] — The CAD layout: what the state
  keeps
* {ref "api-Ideil.UI.CadLinks"}[`Ideil.UI.CadLinks`] — Which source text made a part
* {ref "api-Ideil.UI.CadLoad"}[`Ideil.UI.CadLoad`] — Coarse and settled scenes
* {ref "api-Ideil.UI.CadLoftKind"}[`Ideil.UI.CadLoftKind`] — The kinds of a loft
* {ref "api-Ideil.UI.CadPane"}[`Ideil.UI.CadPane`] — The state of a CAD view
* {ref "api-Ideil.UI.CadPart"}[`Ideil.UI.CadPart`] — The parts of a scene as a CAD view keeps them
* {ref "api-Ideil.UI.CadPick"}[`Ideil.UI.CadPick`] — The part under the pointer
* {ref "api-Ideil.UI.CadPreview"}[`Ideil.UI.CadPreview`] — The preview of an operation, in the state
* {ref "api-Ideil.UI.CadPrint"}[`Ideil.UI.CadPrint`] — What Export for Printing asks and says
* {ref "api-Ideil.UI.CadReady"}[`Ideil.UI.CadReady`] — Which parts of the CAD view are complete
* {ref "api-Ideil.UI.CadSelect"}[`Ideil.UI.CadSelect`] — The selection of a CAD view
* {ref "api-Ideil.UI.CadSketch"}[`Ideil.UI.CadSketch`] — A sketch in a CAD view
* {ref "api-Ideil.UI.CadSketchKind"}[`Ideil.UI.CadSketchKind`] — The kinds of things in a sketch
* {ref "api-Ideil.UI.CadWords"}[`Ideil.UI.CadWords`] — What is pointed at and selected in a CAD
  view, in words
* {ref "api-Ideil.UI.CellFind"}[`Ideil.UI.CellFind`] — The find bar in cells
* {ref "api-Ideil.UI.CellHelp"}[`Ideil.UI.CellHelp`] — The key reference in cells
* {ref "api-Ideil.UI.Chrome"}[`Ideil.UI.Chrome`] — VS Code chrome: the pure parts
* {ref "api-Ideil.UI.CodeActions"}[`Ideil.UI.CodeActions`] — Code actions in the UI
* {ref "api-Ideil.UI.Codicon"}[`Ideil.UI.Codicon`] — Codicons name → code point
  (generated, do not edit)
* {ref "api-Ideil.UI.ColorPicker"}[`Ideil.UI.ColorPicker`] — Color picker
* {ref "api-Ideil.UI.CommandRows"}[`Ideil.UI.CommandRows`] — The commands of a Lean file as rows
* {ref "api-Ideil.UI.Commands"}[`Ideil.UI.Commands`] — Commands
* {ref "api-Ideil.UI.ComparatorText"}[`Ideil.UI.ComparatorText`] — What IDEiL says about Comparator
  files outside the layout of the generator
* {ref "api-Ideil.UI.Completion"}[`Ideil.UI.Completion`] — Completion popup
* {ref "api-Ideil.UI.Composition"}[`Ideil.UI.Composition`] — The input method's composition in the
  editor
* {ref "api-Ideil.UI.Config"}[`Ideil.UI.Config`] — UI config
* {ref "api-Ideil.UI.ContextMenu"}[`Ideil.UI.ContextMenu`] — Context menus
* {ref "api-Ideil.UI.Debounce"}[`Ideil.UI.Debounce`] — Debounced saves
* {ref "api-Ideil.UI.DeclStatus"}[`Ideil.UI.DeclStatus`] — Declaration status and audit: the UI
  mirror
* {ref "api-Ideil.UI.Dialog"}[`Ideil.UI.Dialog`] — Shared dialog
* {ref "api-Ideil.UI.Diff"}[`Ideil.UI.Diff`] — Tab kinds, diff documents and the Comparator audit:
  pure data
* {ref "api-Ideil.UI.DisplayMap"}[`Ideil.UI.DisplayMap`] — The display map of the editor
  (inline math preview)
* {ref "api-Ideil.UI.DocsUrl"}[`Ideil.UI.DocsUrl`] — Hosted documentation URLs
* {ref "api-Ideil.UI.Draw.Embed"}[`Ideil.UI.Draw.Embed`] — The theme designer's preview as an
  embedded frame
* {ref "api-Ideil.UI.Draw.Frame"}[`Ideil.UI.Draw.Frame`] — The window's frame
* {ref "api-Ideil.UI.EngineReport"}[`Ideil.UI.EngineReport`] — What the engine reports about the
  active document
* {ref "api-Ideil.UI.EngineWorkers"}[`Ideil.UI.EngineWorkers`] — Engine workers, as the user sees
  them
* {ref "api-Ideil.UI.Event"}[`Ideil.UI.Event`] — Events
* {ref "api-Ideil.UI.FileIcons"}[`Ideil.UI.FileIcons`] — Drawn file icons: the set and the mapping
* {ref "api-Ideil.UI.FileTree"}[`Ideil.UI.FileTree`] — File tree
* {ref "api-Ideil.UI.Find"}[`Ideil.UI.Find`] — Find and replace bar
* {ref "api-Ideil.UI.FoldRanges"}[`Ideil.UI.FoldRanges`] — The ranges that a file can fold
* {ref "api-Ideil.UI.Folding"}[`Ideil.UI.Folding`] — What a tab folds
* {ref "api-Ideil.UI.Form.Basic"}[`Ideil.UI.Form.Basic`] — The form of an operation
* {ref "api-Ideil.UI.Form.Geo"}[`Ideil.UI.Form.Geo`] — The geometry of a form
* {ref "api-Ideil.UI.Form.TextField"}[`Ideil.UI.Form.TextField`] — A text field of one line
* {ref "api-Ideil.UI.FormAnswer"}[`Ideil.UI.FormAnswer`] — What becomes of the answer of a form
* {ref "api-Ideil.UI.FormEdit"}[`Ideil.UI.FormEdit`] — Between the text of a feature and the form of
  its operation
* {ref "api-Ideil.UI.FormFix"}[`Ideil.UI.FormFix`] — What answers a refusal
* {ref "api-Ideil.UI.FormHost"}[`Ideil.UI.FormHost`] — What holds a form
* {ref "api-Ideil.UI.FormOp"}[`Ideil.UI.FormOp`] — The form of an operation of the table
* {ref "api-Ideil.UI.FormPick"}[`Ideil.UI.FormPick`] — A click on an edge or a face, as a thing
  picked
* {ref "api-Ideil.UI.FormPlace"}[`Ideil.UI.FormPlace`] — Where a form stands
* {ref "api-Ideil.UI.Fuzzy"}[`Ideil.UI.Fuzzy`] — Fuzzy matching
* {ref "api-Ideil.UI.FuzzyScore"}[`Ideil.UI.FuzzyScore`] — The fuzzy score of VS Code, for the
  workspace symbols
* {ref "api-Ideil.UI.Git"}[`Ideil.UI.Git`] — Git marks: the pure side
* {ref "api-Ideil.UI.Highlight"}[`Ideil.UI.Highlight`] — Syntax-highlight cache
* {ref "api-Ideil.UI.Hover"}[`Ideil.UI.Hover`] — Hover peek
* {ref "api-Ideil.UI.HoverFlow"}[`Ideil.UI.HoverFlow`] — The contents of the pixel hover, laid out
* {ref "api-Ideil.UI.HoverItems"}[`Ideil.UI.HoverItems`] — The laid-out contents of the pixel hover
* {ref "api-Ideil.UI.IconGap"}[`Ideil.UI.IconGap`] — Icon–label gaps
* {ref "api-Ideil.UI.Image"}[`Ideil.UI.Image`] — Images: header probe and the zoom state
* {ref "api-Ideil.UI.ImageManifest"}[`Ideil.UI.ImageManifest`] — The manifest next to a generated
  image
* {ref "api-Ideil.UI.ImageSource"}[`Ideil.UI.ImageSource`] — The source record of a generated image
* {ref "api-Ideil.UI.Infoview"}[`Ideil.UI.Infoview`] — Infoview
* {ref "api-Ideil.UI.KeyMap"}[`Ideil.UI.KeyMap`] — Key map
* {ref "api-Ideil.UI.Layout"}[`Ideil.UI.Layout`] — Layout (re-export)
* {ref "api-Ideil.UI.Layout.Cells"}[`Ideil.UI.Layout.Cells`] — Layout
* {ref "api-Ideil.UI.Layout.Points"}[`Ideil.UI.Layout.Points`] — The point-first layout of the GUI
* {ref "api-Ideil.UI.Layout.Px"}[`Ideil.UI.Layout.Px`] — The pixel layout's types
* {ref "api-Ideil.UI.Layout.Rect"}[`Ideil.UI.Layout.Rect`] — Rectangles
* {ref "api-Ideil.UI.Layout.SplitView"}[`Ideil.UI.Layout.SplitView`] — The split view: VS Code's
  layout of a row or a column of panes
* {ref "api-Ideil.UI.LexAhead"}[`Ideil.UI.LexAhead`] — The catch-up of the lexer, outside the frame
* {ref "api-Ideil.UI.Library"}[`Ideil.UI.Library`] — The Library tab
* {ref "api-Ideil.UI.LibraryState"}[`Ideil.UI.LibraryState`] — The Library: its catalog, what is
  downloaded, and the view of the reducer
* {ref "api-Ideil.UI.ListSlider"}[`Ideil.UI.ListSlider`] — The overlay slider of a list in points
* {ref "api-Ideil.UI.Markdown"}[`Ideil.UI.Markdown`] — Markdown rendering
* {ref "api-Ideil.UI.MarkdownState"}[`Ideil.UI.MarkdownState`] — Markdown preview tab state
* {ref "api-Ideil.UI.MathView"}[`Ideil.UI.MathView`] — Rendered math: hovers, targets and counts
* {ref "api-Ideil.UI.MenuTree"}[`Ideil.UI.MenuTree`] — The menu tree
* {ref "api-Ideil.UI.Nav"}[`Ideil.UI.Nav`] — Navigation stack and navigation answers
* {ref "api-Ideil.UI.Ndof"}[`Ideil.UI.Ndof`] — State of a multi-axis controller
* {ref "api-Ideil.UI.Outline"}[`Ideil.UI.Outline`] — Outline of a file without an engine
* {ref "api-Ideil.UI.OutlineLean"}[`Ideil.UI.OutlineLean`] — Syntactic Lean outline
* {ref "api-Ideil.UI.OwnFiles"}[`Ideil.UI.OwnFiles`] — The Lean files that the app wrote itself: the
  record
* {ref "api-Ideil.UI.Paint.Decode"}[`Ideil.UI.Paint.Decode`] — Paint provenance: the decode
* {ref "api-Ideil.UI.Paint.Pairs"}[`Ideil.UI.Paint.Pairs`] — Paint provenance: the pairs
* {ref "api-Ideil.UI.Paint.Probe"}[`Ideil.UI.Paint.Probe`] — Paint provenance: the probe specs
* {ref "api-Ideil.UI.Paint.Types"}[`Ideil.UI.Paint.Types`] — Paint provenance: the types
* {ref "api-Ideil.UI.Panel"}[`Ideil.UI.Panel`] — Bottom panel with tabs
* {ref "api-Ideil.UI.PanelRows"}[`Ideil.UI.PanelRows`] — The shown rows of the panel lists
* {ref "api-Ideil.UI.PasteWarning"}[`Ideil.UI.PasteWarning`] — The multi-line paste warning of the
  terminal panel
* {ref "api-Ideil.UI.PickKind"}[`Ideil.UI.PickKind`] — Path pick kinds
  (Open Folder, Open File, a color theme to import or export)
* {ref "api-Ideil.UI.PxBegin"}[`Ideil.UI.PxBegin`] — The buttons in the picture of an empty part
* {ref "api-Ideil.UI.PxCad"}[`Ideil.UI.PxCad`] — The edges of a CAD view in pixels
* {ref "api-Ideil.UI.PxCadPreview"}[`Ideil.UI.PxCadPreview`] — What lies over the picture of a
  preview
* {ref "api-Ideil.UI.PxCadSelect"}[`Ideil.UI.PxCadSelect`] — The selection of a CAD view in pixels
* {ref "api-Ideil.UI.PxChrome"}[`Ideil.UI.PxChrome`] — Pixel chrome: the status bar and the chrome
  of the frame
* {ref "api-Ideil.UI.PxCorner"}[`Ideil.UI.PxCorner`] — The corners of the picture of the CAD layout
* {ref "api-Ideil.UI.PxCrumbs"}[`Ideil.UI.PxCrumbs`] — The breadcrumbs in pixels
* {ref "api-Ideil.UI.PxDialog"}[`Ideil.UI.PxDialog`] — Dialogs and the message toast in pixels
* {ref "api-Ideil.UI.PxDiff"}[`Ideil.UI.PxDiff`] — The chrome of the diff tab in pixels
* {ref "api-Ideil.UI.PxFind"}[`Ideil.UI.PxFind`] — The find and replace widget in pixels
* {ref "api-Ideil.UI.PxForm"}[`Ideil.UI.PxForm`] — The form in pixels
* {ref "api-Ideil.UI.PxFrame"}[`Ideil.UI.PxFrame`] — The composed GUI frame
* {ref "api-Ideil.UI.PxGutter"}[`Ideil.UI.PxGutter`] — The marks of the gutter in pixels
* {ref "api-Ideil.UI.PxHelp"}[`Ideil.UI.PxHelp`] — The key reference in pixels
* {ref "api-Ideil.UI.PxHover"}[`Ideil.UI.PxHover`] — The popups of the editor in pixels
* {ref "api-Ideil.UI.PxIcons"}[`Ideil.UI.PxIcons`] — File and symbol icons
* {ref "api-Ideil.UI.PxImage"}[`Ideil.UI.PxImage`] — The chrome of the image tab in pixels
* {ref "api-Ideil.UI.PxInfo"}[`Ideil.UI.PxInfo`] — The header of the infoview in pixels
* {ref "api-Ideil.UI.PxInfoBody"}[`Ideil.UI.PxInfoBody`] — The body of the infoview in pixels
* {ref "api-Ideil.UI.PxLibrary"}[`Ideil.UI.PxLibrary`] — The Library tab in pixels
* {ref "api-Ideil.UI.PxMenu"}[`Ideil.UI.PxMenu`] — Context menus in pixels
* {ref "api-Ideil.UI.PxPanel"}[`Ideil.UI.PxPanel`] — The panel header and the Problems list in
  pixels
* {ref "api-Ideil.UI.PxPanelList"}[`Ideil.UI.PxPanelList`] — The list tabs of the panel in pixels
* {ref "api-Ideil.UI.PxPick"}[`Ideil.UI.PxPick`] — The quick pick in pixels
* {ref "api-Ideil.UI.PxPicker"}[`Ideil.UI.PxPicker`] — The color picker of the theme editor in
  pixels
* {ref "api-Ideil.UI.PxPlanes"}[`Ideil.UI.PxPlanes`] — The planes that a form can take, in pixels
* {ref "api-Ideil.UI.PxRibbon"}[`Ideil.UI.PxRibbon`] — The ribbon of the CAD layout in pixels
* {ref "api-Ideil.UI.PxRing"}[`Ideil.UI.PxRing`] — A ring in pixels
* {ref "api-Ideil.UI.PxRows"}[`Ideil.UI.PxRows`] — The rows of the CAD layout in pixels
* {ref "api-Ideil.UI.PxScroll"}[`Ideil.UI.PxScroll`] — Overlay scrollbars and sashes in pixels
* {ref "api-Ideil.UI.PxSide"}[`Ideil.UI.PxSide`] — The activity bar and the side bar in pixels
* {ref "api-Ideil.UI.PxSketch"}[`Ideil.UI.PxSketch`] — A sketch in pixels
* {ref "api-Ideil.UI.PxTabs"}[`Ideil.UI.PxTabs`] — The editor tab strips in pixels
* {ref "api-Ideil.UI.PxTargets"}[`Ideil.UI.PxTargets`] — Named mouse targets
* {ref "api-Ideil.UI.PxThemeEd"}[`Ideil.UI.PxThemeEd`] — The theme designer on the pixel layer
* {ref "api-Ideil.UI.PxThemeSample"}[`Ideil.UI.PxThemeSample`] — The preview of the theme designer
  on the pixel layer
* {ref "api-Ideil.UI.PxTitle"}[`Ideil.UI.PxTitle`] — The title bar (the command bar row) in pixels
* {ref "api-Ideil.UI.PxTrust"}[`Ideil.UI.PxTrust`] — The restricted-mode banner in pixels
* {ref "api-Ideil.UI.PxWeb"}[`Ideil.UI.PxWeb`] — The toolbar of the web tab in pixels
* {ref "api-Ideil.UI.PxWelcome"}[`Ideil.UI.PxWelcome`] — The Welcome tab in pixels
* {ref "api-Ideil.UI.QuickPick"}[`Ideil.UI.QuickPick`] — QuickPick
* {ref "api-Ideil.UI.QuitRule"}[`Ideil.UI.QuitRule`] — The quit rule: unsaved text is never lost
  without a word
* {ref "api-Ideil.UI.Reduce"}[`Ideil.UI.Reduce`] — Reducer building blocks
* {ref "api-Ideil.UI.Ribbon"}[`Ideil.UI.Ribbon`] — The ribbon of the CAD layout, as data
* {ref "api-Ideil.UI.Ring"}[`Ideil.UI.Ring`] — Rings of commands over a CAD view
* {ref "api-Ideil.UI.RingIcons"}[`Ideil.UI.RingIcons`] — The drawn icons of the rings
* {ref "api-Ideil.UI.RingSets"}[`Ideil.UI.RingSets`] — What the rings hold
* {ref "api-Ideil.UI.RowHeaders"}[`Ideil.UI.RowHeaders`] — The headers of the rows on screen
* {ref "api-Ideil.UI.RowScroll"}[`Ideil.UI.RowScroll`] — Scroll positions by points over rows
* {ref "api-Ideil.UI.Run"}[`Ideil.UI.Run`] — How a command runs
* {ref "api-Ideil.UI.RunAutoBlueprint"}[`Ideil.UI.RunAutoBlueprint`] — Blueprint: Extract from Code
* {ref "api-Ideil.UI.RunBackup"}[`Ideil.UI.RunBackup`] — The restore of unsaved buffers, and a quit
  without the save prompt
* {ref "api-Ideil.UI.RunBlueprint"}[`Ideil.UI.RunBlueprint`] — Blueprint build, serve and cancel
* {ref "api-Ideil.UI.RunBlueprintFresh"}[`Ideil.UI.RunBlueprintFresh`] — Blueprint freshness in the
  reducer
* {ref "api-Ideil.UI.RunBounds"}[`Ideil.UI.RunBounds`] — Boundaries, command bar, UI config
* {ref "api-Ideil.UI.RunCad"}[`Ideil.UI.RunCad`] — CAD view tabs: open, follow the document, the
  worker's answers, keys and mouse
* {ref "api-Ideil.UI.RunCadBodies"}[`Ideil.UI.RunCadBodies`] — The bodies of a part in its CAD view
* {ref "api-Ideil.UI.RunCadCamera"}[`Ideil.UI.RunCadCamera`] — The camera of a CAD view: the pointer
  and the keys
* {ref "api-Ideil.UI.RunCadExport"}[`Ideil.UI.RunCadExport`] — Export STEP
* {ref "api-Ideil.UI.RunCadFeatures"}[`Ideil.UI.RunCadFeatures`] — The features of a CAD view: its
  answers, the part up to a feature, and the three-way selection
* {ref "api-Ideil.UI.RunCadLayout"}[`Ideil.UI.RunCadLayout`] — The CAD layout, the reducer side
* {ref "api-Ideil.UI.RunCadPreview"}[`Ideil.UI.RunCadPreview`] — The preview of an operation
* {ref "api-Ideil.UI.RunCadPrint"}[`Ideil.UI.RunCadPrint`] — Export for Printing
* {ref "api-Ideil.UI.RunCadSelect"}[`Ideil.UI.RunCadSelect`] — The selection of a CAD view: the
  pointer, the keys and the commands
* {ref "api-Ideil.UI.RunCadTree"}[`Ideil.UI.RunCadTree`] — The rows of the CAD layout and its
  picture
* {ref "api-Ideil.UI.RunChrome"}[`Ideil.UI.RunChrome`] — VS Code chrome: presses and the symbols
  request
* {ref "api-Ideil.UI.RunCodeSite"}[`Ideil.UI.RunCodeSite`] — The generated blueprint site in the
  reducer
* {ref "api-Ideil.UI.RunComparatorMigrate"}[`Ideil.UI.RunComparatorMigrate`] — Blueprint: Migrate
  Comparator Layout…
* {ref "api-Ideil.UI.RunCore"}[`Ideil.UI.RunCore`] — Core command handlers
* {ref "api-Ideil.UI.RunDialog"}[`Ideil.UI.RunDialog`] — Dialogs, the key reference and the popups
  by mouse
* {ref "api-Ideil.UI.RunDiff"}[`Ideil.UI.RunDiff`] — Diff tabs and the Comparator audit: the reducer
* {ref "api-Ideil.UI.RunDisk"}[`Ideil.UI.RunDisk`] — Files changed on disk, New File, Save As
* {ref "api-Ideil.UI.RunDocs"}[`Ideil.UI.RunDocs`] — Find the Mathlib docs
* {ref "api-Ideil.UI.RunEdit"}[`Ideil.UI.RunEdit`] — Command handlers for edits
* {ref "api-Ideil.UI.RunEol"}[`Ideil.UI.RunEol`] — End-of-line conversion
* {ref "api-Ideil.UI.RunFeature"}[`Ideil.UI.RunFeature`] — The features of a part, changed in the
  document
* {ref "api-Ideil.UI.RunFeatureOps"}[`Ideil.UI.RunFeatureOps`] — Solids and features by commands
* {ref "api-Ideil.UI.RunFold"}[`Ideil.UI.RunFold`] — Folding: the commands and the mouse
* {ref "api-Ideil.UI.RunForm"}[`Ideil.UI.RunForm`] — The form of an operation: keys, pointer and
  picks
* {ref "api-Ideil.UI.RunGit"}[`Ideil.UI.RunGit`] — Git marks and commands: the reducer
* {ref "api-Ideil.UI.RunHelp"}[`Ideil.UI.RunHelp`] — The Help menu: the manual, the key reference,
  About
* {ref "api-Ideil.UI.RunImage"}[`Ideil.UI.RunImage`] — Image tabs: open, zoom, keys and mouse
* {ref "api-Ideil.UI.RunImageSource"}[`Ideil.UI.RunImageSource`] — The source line of the image tab
* {ref "api-Ideil.UI.RunInfoview"}[`Ideil.UI.RunInfoview`] — Infoview commands, mouse and keys
* {ref "api-Ideil.UI.RunLang"}[`Ideil.UI.RunLang`] — Change Language Mode
* {ref "api-Ideil.UI.RunLexAhead"}[`Ideil.UI.RunLexAhead`] — Ask for the catch-up of the lexer and
  use it
* {ref "api-Ideil.UI.RunLibrary"}[`Ideil.UI.RunLibrary`] — The Library tab: how it opens, its
  buttons, the dialogs and the answers of the shell
* {ref "api-Ideil.UI.RunLoft"}[`Ideil.UI.RunLoft`] — The kind of a loft, changed from its CAD view
* {ref "api-Ideil.UI.RunMarkdown"}[`Ideil.UI.RunMarkdown`] — Markdown preview tabs: open, live
  refresh, keys and mouse
* {ref "api-Ideil.UI.RunMenu"}[`Ideil.UI.RunMenu`] — Context menus: the reducer side
* {ref "api-Ideil.UI.RunMouse"}[`Ideil.UI.RunMouse`] — Mouse on scrollbars, gutter, tab strip,
  breadcrumbs, panel and outline
* {ref "api-Ideil.UI.RunMru"}[`Ideil.UI.RunMru`] — Recently used commands in the palette
* {ref "api-Ideil.UI.RunNav"}[`Ideil.UI.RunNav`] — Navigation through the engine
* {ref "api-Ideil.UI.RunPanel"}[`Ideil.UI.RunPanel`] — Find bar, panel tabs, diagnostics navigation,
  back and forward
* {ref "api-Ideil.UI.RunPick"}[`Ideil.UI.RunPick`] — The quick pick and the mouse
* {ref "api-Ideil.UI.RunRing"}[`Ideil.UI.RunRing`] — The rings over a CAD view: the reducer side
* {ref "api-Ideil.UI.RunRowDrag"}[`Ideil.UI.RunRowDrag`] — A feature dragged to another place
* {ref "api-Ideil.UI.RunScaffold"}[`Ideil.UI.RunScaffold`] — Blueprint: Create from Code
* {ref "api-Ideil.UI.RunScratch"}[`Ideil.UI.RunScratch`] — Scratchpad: reducer
* {ref "api-Ideil.UI.RunSearch"}[`Ideil.UI.RunSearch`] — Find and Replace in Files: reducer
* {ref "api-Ideil.UI.RunSketch"}[`Ideil.UI.RunSketch`] — Sketch mode of a CAD view: the pointer, the
  keys and the commands
* {ref "api-Ideil.UI.RunSmooth"}[`Ideil.UI.RunSmooth`] — Smooth scroll in the reducer
* {ref "api-Ideil.UI.RunSorries"}[`Ideil.UI.RunSorries`] — Sorry tracker: the reducer side
* {ref "api-Ideil.UI.RunSplit"}[`Ideil.UI.RunSplit`] — Split editor
* {ref "api-Ideil.UI.RunSymbols"}[`Ideil.UI.RunSymbols`] — Go to Symbol in Workspace
* {ref "api-Ideil.UI.RunTerminal"}[`Ideil.UI.RunTerminal`] — Integrated terminal: reducer
* {ref "api-Ideil.UI.RunTexMacros"}[`Ideil.UI.RunTexMacros`] — The TeX macros of a project: the
  reducer side
* {ref "api-Ideil.UI.RunTheme"}[`Ideil.UI.RunTheme`] — Theme commands
* {ref "api-Ideil.UI.RunTree"}[`Ideil.UI.RunTree`] — Sidebar file tree and quick open: the reducer
  side
* {ref "api-Ideil.UI.RunTreeOps"}[`Ideil.UI.RunTreeOps`] — Explorer: New File…, New Folder…, Rename…
  and Delete…
* {ref "api-Ideil.UI.RunTrust"}[`Ideil.UI.RunTrust`] — Workspace trust: the checks, the answers of
  the prompt, the mouse of the banner
* {ref "api-Ideil.UI.RunVerify"}[`Ideil.UI.RunVerify`] — Help: Verify This Build, the reducer side
* {ref "api-Ideil.UI.RunWeb"}[`Ideil.UI.RunWeb`] — Open URL in Web View
* {ref "api-Ideil.UI.RunWebJump"}[`Ideil.UI.RunWebJump`] — Web tab jumps, the blueprint in a web
  tab, Reveal in Blueprint
* {ref "api-Ideil.UI.RunWebTab"}[`Ideil.UI.RunWebTab`] — Web tabs
* {ref "api-Ideil.UI.RunWorkspace"}[`Ideil.UI.RunWorkspace`] — Open Folder, Open File, Open Recent
  and the workspace switch
* {ref "api-Ideil.UI.Scene"}[`Ideil.UI.Scene`] — The sample scenes of the theme designer
* {ref "api-Ideil.UI.Scene.Build"}[`Ideil.UI.Scene.Build`] — Building sample scenes
* {ref "api-Ideil.UI.Scene.Completion"}[`Ideil.UI.Scene.Completion`] — The completion scene
* {ref "api-Ideil.UI.Scene.Dialog"}[`Ideil.UI.Scene.Dialog`] — The dialog scene
* {ref "api-Ideil.UI.Scene.Diff"}[`Ideil.UI.Scene.Diff`] — The diff scene
* {ref "api-Ideil.UI.Scene.Hover"}[`Ideil.UI.Scene.Hover`] — The hover scene
* {ref "api-Ideil.UI.Scene.Id"}[`Ideil.UI.Scene.Id`] — Scene identities, sizes and frame digests
* {ref "api-Ideil.UI.Scene.Markdown"}[`Ideil.UI.Scene.Markdown`] — The Markdown scene
* {ref "api-Ideil.UI.Scene.Menu"}[`Ideil.UI.Scene.Menu`] — The menu scene
* {ref "api-Ideil.UI.Scene.Search"}[`Ideil.UI.Scene.Search`] — The search scene
* {ref "api-Ideil.UI.Scene.Split"}[`Ideil.UI.Scene.Split`] — The split scene
* {ref "api-Ideil.UI.Scene.Terminal"}[`Ideil.UI.Scene.Terminal`] — The terminal scene
* {ref "api-Ideil.UI.Scene.Workbench"}[`Ideil.UI.Scene.Workbench`] — The workbench scene
* {ref "api-Ideil.UI.Scratch"}[`Ideil.UI.Scratch`] — Scratchpad: the pure state and its drawing
* {ref "api-Ideil.UI.Scrollbar"}[`Ideil.UI.Scrollbar`] — Scrollbars
* {ref "api-Ideil.UI.Search"}[`Ideil.UI.Search`] — Search and replace in the whole project: the pure
  side
* {ref "api-Ideil.UI.SearchHit"}[`Ideil.UI.SearchHit`] — Hits of the project search and sorry hits
* {ref "api-Ideil.UI.Session"}[`Ideil.UI.Session`] — Session restore for each project, the reducer
  side
* {ref "api-Ideil.UI.SessionText"}[`Ideil.UI.SessionText`] — Session file text
* {ref "api-Ideil.UI.SketchBar"}[`Ideil.UI.SketchBar`] — The row of tools over a sketch
* {ref "api-Ideil.UI.SketchDraw"}[`Ideil.UI.SketchDraw`] — Gestures of sketch mode that write
  several statements
* {ref "api-Ideil.UI.SketchEdit"}[`Ideil.UI.SketchEdit`] — The changes that sketch mode writes into
  the source
* {ref "api-Ideil.UI.SketchPlane"}[`Ideil.UI.SketchPlane`] — The planes of sketches in a CAD view
* {ref "api-Ideil.UI.SketchShape"}[`Ideil.UI.SketchShape`] — A sketch on the screen: its curves,
  what is under the pointer, and its words
* {ref "api-Ideil.UI.SmoothScroll"}[`Ideil.UI.SmoothScroll`] — Smooth scroll: the ease of a scroll
  to its target
* {ref "api-Ideil.UI.Sorries"}[`Ideil.UI.Sorries`] — Sorry tracker for the whole project: the pure
  side
* {ref "api-Ideil.UI.State"}[`Ideil.UI.State`] — Editor state (re-export)
* {ref "api-Ideil.UI.State.Access"}[`Ideil.UI.State.Access`] — State accessors
* {ref "api-Ideil.UI.State.Blueprint"}[`Ideil.UI.State.Blueprint`] — Blueprint mirror
* {ref "api-Ideil.UI.State.CadLayout"}[`Ideil.UI.State.CadLayout`] — The CAD layout on the state
* {ref "api-Ideil.UI.State.Cmd"}[`Ideil.UI.State.Cmd`] — Shell commands
* {ref "api-Ideil.UI.State.Doc"}[`Ideil.UI.State.Doc`] — Documents and engine updates
* {ref "api-Ideil.UI.State.Engine"}[`Ideil.UI.State.Engine`] — Applying engine updates
* {ref "api-Ideil.UI.State.Fold"}[`Ideil.UI.State.Fold`] — The caret in a tab that hides lines
* {ref "api-Ideil.UI.State.Frame"}[`Ideil.UI.State.Frame`] — Frame preparation
* {ref "api-Ideil.UI.State.Groups"}[`Ideil.UI.State.Groups`] — Editor groups, the verdict of a tab,
  and tab names
* {ref "api-Ideil.UI.State.Layout"}[`Ideil.UI.State.Layout`] — State layout and scrolling
* {ref "api-Ideil.UI.State.Math"}[`Ideil.UI.State.Math`] — Math preview state
* {ref "api-Ideil.UI.State.Nav"}[`Ideil.UI.State.Nav`] — Navigation requests
* {ref "api-Ideil.UI.State.Problems"}[`Ideil.UI.State.Problems`] — Problems rows and the outline's
  empty text
* {ref "api-Ideil.UI.State.Record"}[`Ideil.UI.State.Record`] — Editor state record
* {ref "api-Ideil.UI.State.TabCheck"}[`Ideil.UI.State.TabCheck`] — A Lean tab's check state
* {ref "api-Ideil.UI.State.TabStrip"}[`Ideil.UI.State.TabStrip`] — Tab strip metrics
* {ref "api-Ideil.UI.Terminal"}[`Ideil.UI.Terminal`] — Integrated terminal: state and drawing
* {ref "api-Ideil.UI.TexMath"}[`Ideil.UI.TexMath`] — Rendered math laid out in Lean
* {ref "api-Ideil.UI.Theme"}[`Ideil.UI.Theme`] — Theme
* {ref "api-Ideil.UI.ThemeCheck"}[`Ideil.UI.ThemeCheck`] — The contrast check
* {ref "api-Ideil.UI.ThemeCheck.Depth"}[`Ideil.UI.ThemeCheck.Depth`] — The contrast check at a
  reduced color depth, and the step of the Check page
* {ref "api-Ideil.UI.ThemeEditor"}[`Ideil.UI.ThemeEditor`] — The theme designer tab
* {ref "api-Ideil.UI.ThemeEditor.Card"}[`Ideil.UI.ThemeEditor.Card`] — The theme designer's card
* {ref "api-Ideil.UI.ThemeEditor.Check"}[`Ideil.UI.ThemeEditor.Check`] — The theme designer's Check
  page
* {ref "api-Ideil.UI.ThemeEditor.Edit"}[`Ideil.UI.ThemeEditor.Edit`] — The theme designer's edits
* {ref "api-Ideil.UI.ThemeEditor.Header"}[`Ideil.UI.ThemeEditor.Header`] — The theme designer's
  header
* {ref "api-Ideil.UI.ThemeEditor.Import"}[`Ideil.UI.ThemeEditor.Import`] — The theme designer's
  import preview
* {ref "api-Ideil.UI.ThemeEditor.Keys"}[`Ideil.UI.ThemeEditor.Keys`] — The theme designer's keys and
  mouse
* {ref "api-Ideil.UI.ThemeEditor.Layout"}[`Ideil.UI.ThemeEditor.Layout`] — The theme designer's
  regions
* {ref "api-Ideil.UI.ThemeEditor.List"}[`Ideil.UI.ThemeEditor.List`] — The theme designer's list
  column
* {ref "api-Ideil.UI.ThemeEditor.Pages"}[`Ideil.UI.ThemeEditor.Pages`] — The theme designer's pages
* {ref "api-Ideil.UI.ThemeEditor.Preview"}[`Ideil.UI.ThemeEditor.Preview`] — The theme designer's
  preview
* {ref "api-Ideil.UI.ThemeEditor.Tray"}[`Ideil.UI.ThemeEditor.Tray`] — The theme designer's tray and
  hint row
* {ref "api-Ideil.UI.ThemeImportReport"}[`Ideil.UI.ThemeImportReport`] — What an imported VS Code
  color theme gave
* {ref "api-Ideil.UI.ThemePalette"}[`Ideil.UI.ThemePalette`] — The palette of the GUI from the theme
* {ref "api-Ideil.UI.ThemePreview.Cache"}[`Ideil.UI.ThemePreview.Cache`] — The theme designer's
  preview cache
* {ref "api-Ideil.UI.ThemePreview.Kick"}[`Ideil.UI.ThemePreview.Kick`] — Filling the theme
  designer's preview cache
* {ref "api-Ideil.UI.ThemeRecipe"}[`Ideil.UI.ThemeRecipe`] — Theme recipes
* {ref "api-Ideil.UI.ThemeRules"}[`Ideil.UI.ThemeRules`] — Theme rules
* {ref "api-Ideil.UI.ThemeSlot"}[`Ideil.UI.ThemeSlot`] — Theme slots
* {ref "api-Ideil.UI.ThemeSpec"}[`Ideil.UI.ThemeSpec`] — Theme specs
* {ref "api-Ideil.UI.ThemeVsCode"}[`Ideil.UI.ThemeVsCode`] — VS Code colors of the theme slots
* {ref "api-Ideil.UI.TrustPolicy"}[`Ideil.UI.TrustPolicy`] — Workspace trust: what an opened folder
  can make IDEiL run
* {ref "api-Ideil.UI.TrustPrompt"}[`Ideil.UI.TrustPrompt`] — The trust prompt and the
  restricted-mode banner
* {ref "api-Ideil.UI.TrustState"}[`Ideil.UI.TrustState`] — Workspace trust: the levels, the subjects
  of a check and the view of the reducer
* {ref "api-Ideil.UI.UiText"}[`Ideil.UI.UiText`] — UI font metrics
* {ref "api-Ideil.UI.Update"}[`Ideil.UI.Update`] — Reducer
* {ref "api-Ideil.UI.VM.CellHit"}[`Ideil.UI.VM.CellHit`] — The cell front end's hit map
* {ref "api-Ideil.UI.VM.Find"}[`Ideil.UI.VM.Find`] — The find bar's view model
* {ref "api-Ideil.UI.VM.Help"}[`Ideil.UI.VM.Help`] — The key reference's view model
* {ref "api-Ideil.UI.VM.Hit"}[`Ideil.UI.VM.Hit`] — The GUI's hit map
* {ref "api-Ideil.UI.VM.Types"}[`Ideil.UI.VM.Types`] — View-model types
* {ref "api-Ideil.UI.VerifyBuild"}[`Ideil.UI.VerifyBuild`] — Verify This Build: the report and its
  text
* {ref "api-Ideil.UI.View"}[`Ideil.UI.View`] — View
* {ref "api-Ideil.UI.View.Bars"}[`Ideil.UI.View.Bars`] — Tab bar, breadcrumbs and command bar
* {ref "api-Ideil.UI.View.Editor"}[`Ideil.UI.View.Editor`] — Editor area
* {ref "api-Ideil.UI.View.Overlays"}[`Ideil.UI.View.Overlays`] — Overlays
* {ref "api-Ideil.UI.View.Panes"}[`Ideil.UI.View.Panes`] — Side panes and the split editor
* {ref "api-Ideil.UI.View.StatusBar"}[`Ideil.UI.View.StatusBar`] — Status bar and message line
* {ref "api-Ideil.UI.WebPolicy"}[`Ideil.UI.WebPolicy`] — What the page of a web tab can make IDEiL
  do, and how its location is shown
* {ref "api-Ideil.UI.Welcome"}[`Ideil.UI.Welcome`] — The Welcome tab
* {ref "api-Ideil.UI.Wheel"}[`Ideil.UI.Wheel`] — The wheel: one path from a scroll event to a scroll
  distance
* {ref "api-Ideil.UI.WorkspaceSymbols"}[`Ideil.UI.WorkspaceSymbols`] — Go to Symbol in Workspace:
  the request and its answer

{include 1 Manual.Api.Ideil.UI.AccessibleText}

{include 1 Manual.Api.Ideil.UI.AppMsg}

{include 1 Manual.Api.Ideil.UI.BackupText}

{include 1 Manual.Api.Ideil.UI.BlueprintFresh}

{include 1 Manual.Api.Ideil.UI.BuildPanel}

{include 1 Manual.Api.Ideil.UI.CadBodies}

{include 1 Manual.Api.Ideil.UI.CadBodyColor}

{include 1 Manual.Api.Ideil.UI.CadCamera}

{include 1 Manual.Api.Ideil.UI.CadColor}

{include 1 Manual.Api.Ideil.UI.CadDiff}

{include 1 Manual.Api.Ideil.UI.CadDrawn}

{include 1 Manual.Api.Ideil.UI.CadFeatures}

{include 1 Manual.Api.Ideil.UI.CadFill}

{include 1 Manual.Api.Ideil.UI.CadInput}

{include 1 Manual.Api.Ideil.UI.CadLayer}

{include 1 Manual.Api.Ideil.UI.CadLayoutState}

{include 1 Manual.Api.Ideil.UI.CadLinks}

{include 1 Manual.Api.Ideil.UI.CadLoad}

{include 1 Manual.Api.Ideil.UI.CadLoftKind}

{include 1 Manual.Api.Ideil.UI.CadPane}

{include 1 Manual.Api.Ideil.UI.CadPart}

{include 1 Manual.Api.Ideil.UI.CadPick}

{include 1 Manual.Api.Ideil.UI.CadPreview}

{include 1 Manual.Api.Ideil.UI.CadPrint}

{include 1 Manual.Api.Ideil.UI.CadReady}

{include 1 Manual.Api.Ideil.UI.CadSelect}

{include 1 Manual.Api.Ideil.UI.CadSketch}

{include 1 Manual.Api.Ideil.UI.CadSketchKind}

{include 1 Manual.Api.Ideil.UI.CadWords}

{include 1 Manual.Api.Ideil.UI.CellFind}

{include 1 Manual.Api.Ideil.UI.CellHelp}

{include 1 Manual.Api.Ideil.UI.Chrome}

{include 1 Manual.Api.Ideil.UI.CodeActions}

{include 1 Manual.Api.Ideil.UI.Codicon}

{include 1 Manual.Api.Ideil.UI.ColorPicker}

{include 1 Manual.Api.Ideil.UI.CommandRows}

{include 1 Manual.Api.Ideil.UI.Commands}

{include 1 Manual.Api.Ideil.UI.ComparatorText}

{include 1 Manual.Api.Ideil.UI.Completion}

{include 1 Manual.Api.Ideil.UI.Composition}

{include 1 Manual.Api.Ideil.UI.Config}

{include 1 Manual.Api.Ideil.UI.ContextMenu}

{include 1 Manual.Api.Ideil.UI.Debounce}

{include 1 Manual.Api.Ideil.UI.DeclStatus}

{include 1 Manual.Api.Ideil.UI.Dialog}

{include 1 Manual.Api.Ideil.UI.Diff}

{include 1 Manual.Api.Ideil.UI.DisplayMap}

{include 1 Manual.Api.Ideil.UI.DocsUrl}

{include 1 Manual.Api.Ideil.UI.Draw.Embed}

{include 1 Manual.Api.Ideil.UI.Draw.Frame}

{include 1 Manual.Api.Ideil.UI.EngineReport}

{include 1 Manual.Api.Ideil.UI.EngineWorkers}

{include 1 Manual.Api.Ideil.UI.Event}

{include 1 Manual.Api.Ideil.UI.FileIcons}

{include 1 Manual.Api.Ideil.UI.FileTree}

{include 1 Manual.Api.Ideil.UI.Find}

{include 1 Manual.Api.Ideil.UI.FoldRanges}

{include 1 Manual.Api.Ideil.UI.Folding}

{include 1 Manual.Api.Ideil.UI.Form.Basic}

{include 1 Manual.Api.Ideil.UI.Form.Geo}

{include 1 Manual.Api.Ideil.UI.Form.TextField}

{include 1 Manual.Api.Ideil.UI.FormAnswer}

{include 1 Manual.Api.Ideil.UI.FormEdit}

{include 1 Manual.Api.Ideil.UI.FormFix}

{include 1 Manual.Api.Ideil.UI.FormHost}

{include 1 Manual.Api.Ideil.UI.FormOp}

{include 1 Manual.Api.Ideil.UI.FormPick}

{include 1 Manual.Api.Ideil.UI.FormPlace}

{include 1 Manual.Api.Ideil.UI.Fuzzy}

{include 1 Manual.Api.Ideil.UI.FuzzyScore}

{include 1 Manual.Api.Ideil.UI.Git}

{include 1 Manual.Api.Ideil.UI.Highlight}

{include 1 Manual.Api.Ideil.UI.Hover}

{include 1 Manual.Api.Ideil.UI.HoverFlow}

{include 1 Manual.Api.Ideil.UI.HoverItems}

{include 1 Manual.Api.Ideil.UI.IconGap}

{include 1 Manual.Api.Ideil.UI.Image}

{include 1 Manual.Api.Ideil.UI.ImageManifest}

{include 1 Manual.Api.Ideil.UI.ImageSource}

{include 1 Manual.Api.Ideil.UI.Infoview}

{include 1 Manual.Api.Ideil.UI.KeyMap}

{include 1 Manual.Api.Ideil.UI.Layout}

{include 1 Manual.Api.Ideil.UI.Layout.Cells}

{include 1 Manual.Api.Ideil.UI.Layout.Points}

{include 1 Manual.Api.Ideil.UI.Layout.Px}

{include 1 Manual.Api.Ideil.UI.Layout.Rect}

{include 1 Manual.Api.Ideil.UI.Layout.SplitView}

{include 1 Manual.Api.Ideil.UI.LexAhead}

{include 1 Manual.Api.Ideil.UI.Library}

{include 1 Manual.Api.Ideil.UI.LibraryState}

{include 1 Manual.Api.Ideil.UI.ListSlider}

{include 1 Manual.Api.Ideil.UI.Markdown}

{include 1 Manual.Api.Ideil.UI.MarkdownState}

{include 1 Manual.Api.Ideil.UI.MathView}

{include 1 Manual.Api.Ideil.UI.MenuTree}

{include 1 Manual.Api.Ideil.UI.Nav}

{include 1 Manual.Api.Ideil.UI.Ndof}

{include 1 Manual.Api.Ideil.UI.Outline}

{include 1 Manual.Api.Ideil.UI.OutlineLean}

{include 1 Manual.Api.Ideil.UI.OwnFiles}

{include 1 Manual.Api.Ideil.UI.Paint.Decode}

{include 1 Manual.Api.Ideil.UI.Paint.Pairs}

{include 1 Manual.Api.Ideil.UI.Paint.Probe}

{include 1 Manual.Api.Ideil.UI.Paint.Types}

{include 1 Manual.Api.Ideil.UI.Panel}

{include 1 Manual.Api.Ideil.UI.PanelRows}

{include 1 Manual.Api.Ideil.UI.PasteWarning}

{include 1 Manual.Api.Ideil.UI.PickKind}

{include 1 Manual.Api.Ideil.UI.PxBegin}

{include 1 Manual.Api.Ideil.UI.PxCad}

{include 1 Manual.Api.Ideil.UI.PxCadPreview}

{include 1 Manual.Api.Ideil.UI.PxCadSelect}

{include 1 Manual.Api.Ideil.UI.PxChrome}

{include 1 Manual.Api.Ideil.UI.PxCorner}

{include 1 Manual.Api.Ideil.UI.PxCrumbs}

{include 1 Manual.Api.Ideil.UI.PxDialog}

{include 1 Manual.Api.Ideil.UI.PxDiff}

{include 1 Manual.Api.Ideil.UI.PxFind}

{include 1 Manual.Api.Ideil.UI.PxForm}

{include 1 Manual.Api.Ideil.UI.PxFrame}

{include 1 Manual.Api.Ideil.UI.PxGutter}

{include 1 Manual.Api.Ideil.UI.PxHelp}

{include 1 Manual.Api.Ideil.UI.PxHover}

{include 1 Manual.Api.Ideil.UI.PxIcons}

{include 1 Manual.Api.Ideil.UI.PxImage}

{include 1 Manual.Api.Ideil.UI.PxInfo}

{include 1 Manual.Api.Ideil.UI.PxInfoBody}

{include 1 Manual.Api.Ideil.UI.PxLibrary}

{include 1 Manual.Api.Ideil.UI.PxMenu}

{include 1 Manual.Api.Ideil.UI.PxPanel}

{include 1 Manual.Api.Ideil.UI.PxPanelList}

{include 1 Manual.Api.Ideil.UI.PxPick}

{include 1 Manual.Api.Ideil.UI.PxPicker}

{include 1 Manual.Api.Ideil.UI.PxPlanes}

{include 1 Manual.Api.Ideil.UI.PxRibbon}

{include 1 Manual.Api.Ideil.UI.PxRing}

{include 1 Manual.Api.Ideil.UI.PxRows}

{include 1 Manual.Api.Ideil.UI.PxScroll}

{include 1 Manual.Api.Ideil.UI.PxSide}

{include 1 Manual.Api.Ideil.UI.PxSketch}

{include 1 Manual.Api.Ideil.UI.PxTabs}

{include 1 Manual.Api.Ideil.UI.PxTargets}

{include 1 Manual.Api.Ideil.UI.PxThemeEd}

{include 1 Manual.Api.Ideil.UI.PxThemeSample}

{include 1 Manual.Api.Ideil.UI.PxTitle}

{include 1 Manual.Api.Ideil.UI.PxTrust}

{include 1 Manual.Api.Ideil.UI.PxWeb}

{include 1 Manual.Api.Ideil.UI.PxWelcome}

{include 1 Manual.Api.Ideil.UI.QuickPick}

{include 1 Manual.Api.Ideil.UI.QuitRule}

{include 1 Manual.Api.Ideil.UI.Reduce}

{include 1 Manual.Api.Ideil.UI.Ribbon}

{include 1 Manual.Api.Ideil.UI.Ring}

{include 1 Manual.Api.Ideil.UI.RingIcons}

{include 1 Manual.Api.Ideil.UI.RingSets}

{include 1 Manual.Api.Ideil.UI.RowHeaders}

{include 1 Manual.Api.Ideil.UI.RowScroll}

{include 1 Manual.Api.Ideil.UI.Run}

{include 1 Manual.Api.Ideil.UI.RunAutoBlueprint}

{include 1 Manual.Api.Ideil.UI.RunBackup}

{include 1 Manual.Api.Ideil.UI.RunBlueprint}

{include 1 Manual.Api.Ideil.UI.RunBlueprintFresh}

{include 1 Manual.Api.Ideil.UI.RunBounds}

{include 1 Manual.Api.Ideil.UI.RunCad}

{include 1 Manual.Api.Ideil.UI.RunCadBodies}

{include 1 Manual.Api.Ideil.UI.RunCadCamera}

{include 1 Manual.Api.Ideil.UI.RunCadExport}

{include 1 Manual.Api.Ideil.UI.RunCadFeatures}

{include 1 Manual.Api.Ideil.UI.RunCadLayout}

{include 1 Manual.Api.Ideil.UI.RunCadPreview}

{include 1 Manual.Api.Ideil.UI.RunCadPrint}

{include 1 Manual.Api.Ideil.UI.RunCadSelect}

{include 1 Manual.Api.Ideil.UI.RunCadTree}

{include 1 Manual.Api.Ideil.UI.RunChrome}

{include 1 Manual.Api.Ideil.UI.RunCodeSite}

{include 1 Manual.Api.Ideil.UI.RunComparatorMigrate}

{include 1 Manual.Api.Ideil.UI.RunCore}

{include 1 Manual.Api.Ideil.UI.RunDialog}

{include 1 Manual.Api.Ideil.UI.RunDiff}

{include 1 Manual.Api.Ideil.UI.RunDisk}

{include 1 Manual.Api.Ideil.UI.RunDocs}

{include 1 Manual.Api.Ideil.UI.RunEdit}

{include 1 Manual.Api.Ideil.UI.RunEol}

{include 1 Manual.Api.Ideil.UI.RunFeature}

{include 1 Manual.Api.Ideil.UI.RunFeatureOps}

{include 1 Manual.Api.Ideil.UI.RunFold}

{include 1 Manual.Api.Ideil.UI.RunForm}

{include 1 Manual.Api.Ideil.UI.RunGit}

{include 1 Manual.Api.Ideil.UI.RunHelp}

{include 1 Manual.Api.Ideil.UI.RunImage}

{include 1 Manual.Api.Ideil.UI.RunImageSource}

{include 1 Manual.Api.Ideil.UI.RunInfoview}

{include 1 Manual.Api.Ideil.UI.RunLang}

{include 1 Manual.Api.Ideil.UI.RunLexAhead}

{include 1 Manual.Api.Ideil.UI.RunLibrary}

{include 1 Manual.Api.Ideil.UI.RunLoft}

{include 1 Manual.Api.Ideil.UI.RunMarkdown}

{include 1 Manual.Api.Ideil.UI.RunMenu}

{include 1 Manual.Api.Ideil.UI.RunMouse}

{include 1 Manual.Api.Ideil.UI.RunMru}

{include 1 Manual.Api.Ideil.UI.RunNav}

{include 1 Manual.Api.Ideil.UI.RunPanel}

{include 1 Manual.Api.Ideil.UI.RunPick}

{include 1 Manual.Api.Ideil.UI.RunRing}

{include 1 Manual.Api.Ideil.UI.RunRowDrag}

{include 1 Manual.Api.Ideil.UI.RunScaffold}

{include 1 Manual.Api.Ideil.UI.RunScratch}

{include 1 Manual.Api.Ideil.UI.RunSearch}

{include 1 Manual.Api.Ideil.UI.RunSketch}

{include 1 Manual.Api.Ideil.UI.RunSmooth}

{include 1 Manual.Api.Ideil.UI.RunSorries}

{include 1 Manual.Api.Ideil.UI.RunSplit}

{include 1 Manual.Api.Ideil.UI.RunSymbols}

{include 1 Manual.Api.Ideil.UI.RunTerminal}

{include 1 Manual.Api.Ideil.UI.RunTexMacros}

{include 1 Manual.Api.Ideil.UI.RunTheme}

{include 1 Manual.Api.Ideil.UI.RunTree}

{include 1 Manual.Api.Ideil.UI.RunTreeOps}

{include 1 Manual.Api.Ideil.UI.RunTrust}

{include 1 Manual.Api.Ideil.UI.RunVerify}

{include 1 Manual.Api.Ideil.UI.RunWeb}

{include 1 Manual.Api.Ideil.UI.RunWebJump}

{include 1 Manual.Api.Ideil.UI.RunWebTab}

{include 1 Manual.Api.Ideil.UI.RunWorkspace}

{include 1 Manual.Api.Ideil.UI.Scene}

{include 1 Manual.Api.Ideil.UI.Scene.Build}

{include 1 Manual.Api.Ideil.UI.Scene.Completion}

{include 1 Manual.Api.Ideil.UI.Scene.Dialog}

{include 1 Manual.Api.Ideil.UI.Scene.Diff}

{include 1 Manual.Api.Ideil.UI.Scene.Hover}

{include 1 Manual.Api.Ideil.UI.Scene.Id}

{include 1 Manual.Api.Ideil.UI.Scene.Markdown}

{include 1 Manual.Api.Ideil.UI.Scene.Menu}

{include 1 Manual.Api.Ideil.UI.Scene.Search}

{include 1 Manual.Api.Ideil.UI.Scene.Split}

{include 1 Manual.Api.Ideil.UI.Scene.Terminal}

{include 1 Manual.Api.Ideil.UI.Scene.Workbench}

{include 1 Manual.Api.Ideil.UI.Scratch}

{include 1 Manual.Api.Ideil.UI.Scrollbar}

{include 1 Manual.Api.Ideil.UI.Search}

{include 1 Manual.Api.Ideil.UI.SearchHit}

{include 1 Manual.Api.Ideil.UI.Session}

{include 1 Manual.Api.Ideil.UI.SessionText}

{include 1 Manual.Api.Ideil.UI.SketchBar}

{include 1 Manual.Api.Ideil.UI.SketchDraw}

{include 1 Manual.Api.Ideil.UI.SketchEdit}

{include 1 Manual.Api.Ideil.UI.SketchPlane}

{include 1 Manual.Api.Ideil.UI.SketchShape}

{include 1 Manual.Api.Ideil.UI.SmoothScroll}

{include 1 Manual.Api.Ideil.UI.Sorries}

{include 1 Manual.Api.Ideil.UI.State}

{include 1 Manual.Api.Ideil.UI.State.Access}

{include 1 Manual.Api.Ideil.UI.State.Blueprint}

{include 1 Manual.Api.Ideil.UI.State.CadLayout}

{include 1 Manual.Api.Ideil.UI.State.Cmd}

{include 1 Manual.Api.Ideil.UI.State.Doc}

{include 1 Manual.Api.Ideil.UI.State.Engine}

{include 1 Manual.Api.Ideil.UI.State.Fold}

{include 1 Manual.Api.Ideil.UI.State.Frame}

{include 1 Manual.Api.Ideil.UI.State.Groups}

{include 1 Manual.Api.Ideil.UI.State.Layout}

{include 1 Manual.Api.Ideil.UI.State.Math}

{include 1 Manual.Api.Ideil.UI.State.Nav}

{include 1 Manual.Api.Ideil.UI.State.Problems}

{include 1 Manual.Api.Ideil.UI.State.Record}

{include 1 Manual.Api.Ideil.UI.State.TabCheck}

{include 1 Manual.Api.Ideil.UI.State.TabStrip}

{include 1 Manual.Api.Ideil.UI.Terminal}

{include 1 Manual.Api.Ideil.UI.TexMath}

{include 1 Manual.Api.Ideil.UI.Theme}

{include 1 Manual.Api.Ideil.UI.ThemeCheck}

{include 1 Manual.Api.Ideil.UI.ThemeCheck.Depth}

{include 1 Manual.Api.Ideil.UI.ThemeEditor}

{include 1 Manual.Api.Ideil.UI.ThemeEditor.Card}

{include 1 Manual.Api.Ideil.UI.ThemeEditor.Check}

{include 1 Manual.Api.Ideil.UI.ThemeEditor.Edit}

{include 1 Manual.Api.Ideil.UI.ThemeEditor.Header}

{include 1 Manual.Api.Ideil.UI.ThemeEditor.Import}

{include 1 Manual.Api.Ideil.UI.ThemeEditor.Keys}

{include 1 Manual.Api.Ideil.UI.ThemeEditor.Layout}

{include 1 Manual.Api.Ideil.UI.ThemeEditor.List}

{include 1 Manual.Api.Ideil.UI.ThemeEditor.Pages}

{include 1 Manual.Api.Ideil.UI.ThemeEditor.Preview}

{include 1 Manual.Api.Ideil.UI.ThemeEditor.Tray}

{include 1 Manual.Api.Ideil.UI.ThemeImportReport}

{include 1 Manual.Api.Ideil.UI.ThemePalette}

{include 1 Manual.Api.Ideil.UI.ThemePreview.Cache}

{include 1 Manual.Api.Ideil.UI.ThemePreview.Kick}

{include 1 Manual.Api.Ideil.UI.ThemeRecipe}

{include 1 Manual.Api.Ideil.UI.ThemeRules}

{include 1 Manual.Api.Ideil.UI.ThemeSlot}

{include 1 Manual.Api.Ideil.UI.ThemeSpec}

{include 1 Manual.Api.Ideil.UI.ThemeVsCode}

{include 1 Manual.Api.Ideil.UI.TrustPolicy}

{include 1 Manual.Api.Ideil.UI.TrustPrompt}

{include 1 Manual.Api.Ideil.UI.TrustState}

{include 1 Manual.Api.Ideil.UI.UiText}

{include 1 Manual.Api.Ideil.UI.Update}

{include 1 Manual.Api.Ideil.UI.VM.CellHit}

{include 1 Manual.Api.Ideil.UI.VM.Find}

{include 1 Manual.Api.Ideil.UI.VM.Help}

{include 1 Manual.Api.Ideil.UI.VM.Hit}

{include 1 Manual.Api.Ideil.UI.VM.Types}

{include 1 Manual.Api.Ideil.UI.VerifyBuild}

{include 1 Manual.Api.Ideil.UI.View}

{include 1 Manual.Api.Ideil.UI.View.Bars}

{include 1 Manual.Api.Ideil.UI.View.Editor}

{include 1 Manual.Api.Ideil.UI.View.Overlays}

{include 1 Manual.Api.Ideil.UI.View.Panes}

{include 1 Manual.Api.Ideil.UI.View.StatusBar}

{include 1 Manual.Api.Ideil.UI.WebPolicy}

{include 1 Manual.Api.Ideil.UI.Welcome}

{include 1 Manual.Api.Ideil.UI.Wheel}

{include 1 Manual.Api.Ideil.UI.WorkspaceSymbols}
