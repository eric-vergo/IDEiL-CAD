/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.CadLayoutState
import Ideil.UI.CadPreview
import Ideil.UI.ContextMenu
import Ideil.UI.Dialog
import Ideil.UI.Form.Basic
import Ideil.UI.PasteWarning
import Ideil.UI.TexMath
import Ideil.UI.HoverItems
import Ideil.UI.QuickPick
import Ideil.UI.Scratch
import Ideil.UI.State.Doc
import Ideil.UI.Terminal
import Ideil.UI.UiText
import Ideil.UI.Wheel
import Ideil.UI.SmoothScroll
import Ideil.UI.RowScroll
import Ideil.UI.TrustState
import Ideil.UI.LibraryState
import Ideil.UI.VerifyBuild
import Ideil.UI.FileTree
import Ideil.UI.Find
import Ideil.UI.Panel
import Ideil.UI.Search
import Ideil.UI.QuitRule
import Ideil.UI.Ring

/-!
# Editor state record

The `State` record that the reducer transforms, and the small records and modes that it holds:
`Mode`, `Drag`, `Overlay`, `WebState`, `SiteOpen`, `SiteState`, `TreeOp`, `SorryState`,
`QuoteOf`. The documents, groups, navigation and blueprint types that it holds come from the modules
next to it that it imports. The accessors and updates of each subsystem are in the modules that
import it.

## Implementation notes

`State` is one flat record. The fields of all subsystems are side by side, grouped under `--`
headings by subsystem, each with the module of its reducer. The reducer is pure. The shells change
the state only through these functions:

* `Ideil.UI.update`: events, with `Event.tick` for the clock and `Event.app` for job answers;
* `State.applyEngineUpdate`: the results of the engine bridge.

The GUI shell sets some fields before a frame (pixel geometry, metrics, the pointer), and their
docstrings say so. Times are in ms on the clock of the shell, `nowMs`.

## References

* `docs/design/pixel-chrome.md`, `docs/design/chrome.md`: the pixel chrome.
* `docs/design/scrolling.md`: tab strips, scrollbars, toasts, tooltips.
* `docs/design/math-renderer.md`, `docs/design/math-renderer.md`: the math preview.
-/

namespace Ideil.UI

open Ideil.Core

/-- A modal state of the editor that takes the keys before the panes. -/
inductive Mode where
  /-- The edit mode: keys go to the focused pane or the overlay. -/
  | normal
  /-- A quit asks first (`State.quitAsks`). The quit dialog waits for its own buttons (Enter on the
  selected one, Ctrl-S for Save All) or Esc; no quit request answers it (`State.quitDialogOpen`). -/
  | confirmQuit
  /-- The key reference is shown (F1). `State.helpScroll` is its first row. -/
  | help
  /-- The question before the close of the dirty tab `i`. Its own buttons and Esc answer it, and
  neither Ctrl-W nor the `×` of the tab. -/
  | confirmClose (i : Nat)
deriving Repr, BEq, Inhabited

/-- A mouse drag in progress (press on a border, motion, release). -/
inductive Drag where
  /-- The border between the sidebar and the editor. -/
  | sidebarBorder
  /-- The border between the editor and the infoview. -/
  | infoBorder
  /-- The bottom panel's header (its height). -/
  | panelHeader
  /-- Text selection with the left button. -/
  | select
  /-- The split editor's border. -/
  | splitBorder
  /-- The user drags tab `i` of the focused group (to reorder it, or to drop it on the other group).
  -/
  | tab (i : Nat)
  /-- The user drags a scrollbar thumb (`State.sbGrab?` holds the grab offset). -/
  | scrollbar (p : Layout.ScrollPane)
  /-- The sash between the tree of the side bar and its OUTLINE section (its height in points).
  `grab` is the points between the pointer and the top of the section when the press took the sash.
  -/
  | outlineSash (grab : Nat)
deriving Repr, BEq, Inhabited

/-- What is open above the panes and captures the keys. -/
inductive Overlay where
  /-- The shared dialog (`Ideil/UI/Dialog.lean`, `Ideil/UI/RunDialog.lean`). -/
  | prompt (d : Dialog)
  /-- Palette, quick open, outline, go to line, input prompts. -/
  | quickPick (q : QuickPickState)
  /-- A right-click / Shift-F10 menu (`Ideil/UI/RunMenu.lean`). -/
  | contextMenu (m : ContextMenu)
deriving Repr, BEq, Inhabited

/-- The state of Open URL in Web View. Pages open in web tabs (`State.webTabs`). There is no
separate web window. -/
structure WebState where
  /-- The UI config's `webFrame` (a former web window's frame), kept as read so it is written
  back. -/
  frame? : Option (Nat × Nat × Nat × Nat) := none
  /-- `IDEIL_WEB_TEST_URL` (tests only): what Open URL in Web View's prompt starts with. -/
  testUrl : String := ""
  /-- `IDEIL_WEB_EXTERNAL=tab` (a test hook): a link to another site loads in the tab
  instead of the system browser. -/
  externalInTab : Bool := false
deriving Repr, BEq, Inhabited

/-- What a blueprint open waits for (the build, then the site server). -/
structure SiteOpen where
  /-- Open in the browser instead of a web tab. -/
  browser : Bool := false
  /-- The node to show: (page relative to the site, anchor). -/
  reveal? : Option (String × String) := none
  /-- True if `AppJob.serveSite` was sent. -/
  serveAsked : Bool := false
  /-- Build and Serve: serve only, open nothing. -/
  serveOnly : Bool := false
  /-- The message after the site is open, instead of the opening message (the build message of the
  generated site). -/
  note? : Option String := none
deriving Repr, BEq, Inhabited

/-- The in-process site server (`Project.Serve`, `AppMsg.siteServed`). -/
structure SiteState where
  /-- The directory served (`""`: none). -/
  dir : String := ""
  /-- Its URL when it runs. -/
  url? : Option String := none
  /-- A blueprint open that waits for the build or the server (`Ideil/UI/RunWebJump.lean`). -/
  pending? : Option SiteOpen := none
  /-- A blueprint open that was refused in restricted mode. It runs again after the folder is
  trusted (`Ideil/UI/RunTrust.lean`). -/
  afterTrust? : Option SiteOpen := none
  /-- Blueprint: Extract from Code, refused in restricted mode. It runs after the folder is trusted
  (`Ideil/UI/RunAutoBlueprint.lean`). -/
  extractAfterTrust : Bool := false
  /-- The URL of the manual after Help: Documentation served it. Its web tab is the tab whose `site`
  is this URL. -/
  docsUrl? : Option String := none
  /-- The page below the URL of the documentation to show after the server answers. `""` is its
  root, and `reference/` is used when the **Open** of the Library asked for a bundled book. -/
  docsPage : String := ""
  /-- The bundled books served with the manual, by their path below `docsUrl?` (`reference`). Only
  their pages can put code into the Scratchpad (`WebSource.book`). -/
  docsBooks : List String := []
  /-- What each served blueprint site says of its marks, by its URL, most recent first (eight at
  most). A site is a written blueprint or a site generated from code. It is read from the record of
  the site itself when the site was served (`AppMsg.siteServed`). -/
  marks : List (String × SiteMarks) := []
deriving Repr, BEq, Inhabited

/-- The generated blueprint site of a project without a Verso blueprint
(`Ideil/UI/RunCodeSite.lean`). -/
structure CodeSiteView where
  /-- The project root the fields below are about (`""`: none yet). -/
  root : String := ""
  /-- If that project has a Verso blueprint, after the shell answered. -/
  verso? : Option Bool := none
  /-- True if a check was sent for `root` (its answer not in yet). -/
  checking : Bool := false
  /-- The generated site's pages (`""`: none known). -/
  dir : String := ""
  /-- True if a generation runs. -/
  generating : Bool := false
  /-- True if a generation is wanted after the running generation ends. A check found the site
  stale, or a Build or Rebuild (force) came when the generation ran. -/
  again : Bool := false
  /-- True if the wanted generation reads each module again (a Rebuild (force) came when a
  generation ran). -/
  againForce : Bool := false
  /-- An open that waits for the check, the generation or the server. -/
  pending? : Option SiteOpen := none
  /-- An open that was refused in restricted mode. It runs after the folder is trusted. -/
  afterTrust? : Option SiteOpen := none
  /-- Why the shown site is out of date, when it is generated again. -/
  stale? : Option SiteStale := none
  /-- True if the Lake build ran at the last update (its end asks for a check). -/
  buildSeen : Bool := false
  /-- A Reveal in Blueprint waits for its node in the generated site. -/
  revealing : Bool := false
  /-- The open that waits asked for the generated site, also if there is a Verso blueprint. -/
  forced : Bool := false
  /-- Tabs reloaded after a generation whose scroll position is put back on their next load. -/
  restore : Array Nat := #[]
  /-- The running generation reads each module again (Rebuild (force)). -/
  genForce : Bool := false
  /-- The generation waits for a different running generation of the project (named). It is asked
  again at `retryAt`, until it starts or Build: Cancel stops the wait. -/
  waiting? : Option String := none
  /-- When a generation that waits is asked again (`State.nowMs`). -/
  retryAt : Nat := 0
  /-- It is possible that a saved file is a source of the informal statements of the site. The site
  is checked at this time (`State.nowMs`), unless a different save comes first. -/
  saveCheckAt? : Option Nat := none
  /-- The source files of the Comparator challenges of the project, as the last check of the shell
  named them. A save of one asks for a check, because no build of the default targets builds it
  again. -/
  challengeSrcs : Array String := #[]
deriving Repr, BEq, Inhabited

/-- A tree operation that asks for a name first (`Explorer: New File… / New Folder… /
Rename…`). -/
inductive TreeOpKind
  /-- New File… in a directory. -/
  | newFile
  /-- New Folder… in a directory. -/
  | newFolder
  /-- Rename… of a file or directory. -/
  | rename
deriving Repr, BEq, Inhabited

/-- The tree operation whose name prompt is open: what it is and the path it acts on. -/
structure TreeOp where
  /-- Which operation. -/
  kind : TreeOpKind
  /-- The directory a new entry goes in, or the path renamed. -/
  path : System.FilePath
deriving Repr, BEq, Inhabited

/-- The sorry tracker (`Ideil/UI/Sorries.lean`, `Ideil/UI/RunSorries.lean`). -/
structure SorryState where
  /-- The rows shown (disk hits merged with the open buffers, `Sorries.mergeSorries`). -/
  rows : Array AuditRow := #[]
  /-- True if a scan answered at least one time (the status item shows `? 0 sorries` only then). -/
  scanned : Bool := false
  /-- True if a scan job is in flight. -/
  pending : Bool := false
  /-- True if the tracker was opened: saves and F5 re-scan, the rows follow the buffers. -/
  wanted : Bool := false
  /-- The last scan's disk hits (merged again with the buffers on every save). -/
  disk : Array SorryHit := #[]
  /-- The root the disk hits are for. -/
  root : String := ""
deriving Repr, Inhabited

/-- What a text of the message line that quotes a confirmed CAD result was written for
(`State.settleQuote`). -/
structure QuoteOf where
  /-- The text. -/
  text : String
  /-- The identity of the tab (`EditorDoc.uid`). -/
  uid : Nat
  /-- The edit generation of the text of the tab (`EditorDoc.editGen`). -/
  gen : Nat
  /-- The messages of the tab (`EditorDoc.diagnostics`). -/
  diags : Array Diag
deriving Repr, Inhabited

/-- The row of a feature under the left button. -/
structure RowDrag where
  /-- The tab. -/
  uid : Nat
  /-- The key of the row. -/
  key : String
  /-- The place of the press, in points; in cells for a mouse that gives no points. -/
  start : Nat × Nat
  /-- True when the pointer has left the place of the press: the press is a drag, no click. -/
  moved : Bool := false
  /-- Where the feature lands when the button goes up: the key of a row, and true for below it. -/
  over? : Option (String × Bool) := none
  deriving Repr, BEq, Inhabited

/-- The full state of the editor UI. The pure reducer (`Ideil.UI.update`) transforms it, and the
views draw it. The shells hold one, and they run the commands that each step returns. -/
structure State where
  /-- The open documents of the focused editor group. Invariant: it is not empty (when the last tab
  closes, an untitled tab is left). -/
  docs : Array EditorDoc := #[{}]
  /-- The index of the active tab in `docs`. -/
  active : Nat := 0
  /-- The terminal size in cells (the cell grid of the GUI). The reducer uses it for pages and
  scrolls. -/
  cols : Nat := 80
  /-- Terminal height in cells. -/
  rows : Nat := 24
  /-- The modal state (quit or close confirmation, the key reference). -/
  mode : Mode := .normal
  /-- The text that the input method of the GUI composes (empty: none). The GUI shows it at the
  editor's caret, and the input method commits it or ends it (`Event.compose`). -/
  composition : Ideil.Term.Composition := {}
  /-- Transient message for the message line (overrides the diagnostic). -/
  message : String := ""
  /-- The short forms of recent messages, `(message, short form)`, the newest last, at most
  `State.shortsMax`. A message whose meaning depends on a qualification is shown in this form when
  it does not fit fully, with the qualification first (`State.withMessageShort`, `State.shortOf?`).
  -/
  messageShorts : Array (String × String) := #[]
  /-- The recent messages that were not empty, the newest last, at most `State.recentMax`. They are
  kept after the message line is cleared or replaced, for Notifications: Show Recent Messages
  (`State.noteRecentMessage`). -/
  recentMessages : Array String := #[]
  /-- When each of `recentMessages` was added (`State.nowMs`), in the same order. -/
  recentTimes : Array Nat := #[]
  /-- Pane visibility and sizes (the goals pane is `prefs.infoview`). -/
  prefs : LayoutPrefs := {}
  /-- Which pane gets the keys. -/
  focus : Focus := .editor
  /-- An open prompt or popup. It captures the keys. -/
  overlay : Option Overlay := none
  /-- First row of the infoview body shown. -/
  infoScroll : Nat := 0
  /-- The mouse drag in progress. -/
  drag : Option Drag := none
  /-- The resolved colors (`Theme.ofSpec themeSpec caps`). -/
  theme : Theme := Theme.dark
  /-- The status bar's engine item (`EngineUpdate.engineLabel`). -/
  engineLabel : String := "engine: off"
  /-- What the active engine cannot do: features and the messages that say so
  (`EngineUpdate.engineRefusals`, `engineRefusal?`). -/
  engineRefusals : Array (String × String) := #[]
  /-- The engine workers kept for the open documents (`EngineUpdate.workers`). -/
  engineWorkers : Array EngineWorker := #[]
  /-- The status bar's verified re-check item (`EngineUpdate.checkLabel`). -/
  checkLabel : String := "check: -"
  /-- What the engine item says, as data (`EngineUpdate.engineRun`). Tabs and the colors of the
  status bar read it. -/
  engineRun : EngineRun := .none
  /-- Why the engine checks the active document again (`EngineUpdate.recheckWhy`; `""`: no such
  check runs). It is a reason, never a mark: no check state is derived from it. -/
  recheckWhy : String := ""
  /-- A counter of the moments at which the build products of the followed tab's check are to be
  looked at again in full, at once (`State.wantInputs`): the window came back to the front, or a
  file was saved. The engine bridge compares it with the value it last saw, and asks the engine in
  front about every input in its next round (`EngineBridge.askInputs`). Several moves before that
  round give one round. -/
  inputsWanted : Nat := 0
  /-- What the check item says, as data (`EngineUpdate.checkRun`). -/
  checkRun : CheckRun := .none
  /-- What the engines say of the open documents, as the engine bridge last published it. It comes
  from `EngineUpdate.board`, and `State.applyEngineUpdate` replaces it as a whole and is the only
  writer. Each mark of a tab, of the gutter and of the check item of the status bar is derived from
  it when drawn (`State.verdictOf`). -/
  board : Board := Board.empty
  /-- The next tab identity to give (`EditorDoc.uid`, `State.withUids`). -/
  nextUid : Nat := 1
  /-- Bottom build pane: the `lake build` output, the panel's visibility and height. -/
  build : BuildPanel := {}
  /-- Internal clipboard: the fallback for Ctrl-V when the platform has none (TUI). -/
  clipboard : String := ""
  /-- Shell clock (`Event.tick`), in ms. -/
  nowMs : Nat := 0
  -- Commands, key map, quick pick
  /-- A pending chord prefix (`Ctrl-K`). The next key clears it. -/
  chord? : Option Ideil.Term.Key := none
  /-- First row of the key reference (`Mode.help`) shown. -/
  helpScroll : Nat := 0
  /-- (GUI) The points of the first shown row of the key reference that the wheel scrolled out above
  its list. This is below the 22 points of a row. The pixel page scrolls by points, as the Keyboard
  Shortcuts list of VS Code does. It is 0 in the terminal and after a key. -/
  helpSub : Nat := 0
  -- Find bar, panel tabs, diagnostics navigation, back and forward
  /-- The find / replace bar, when open (`Ideil/UI/Find.lean`). -/
  find? : Option FindState := none
  /-- The last query, for F3 with the bar closed and for the next Ctrl-F. -/
  findLast : String := ""
  /-- The search of the find bar that runs in a task (`AppJob.findSearch`), by its job number. Thus
  `findKick` stops it when the bar closes or a newer search replaces it. -/
  findTask : Option Nat := none
  /-- The tabs of the bottom panel and their selections (`Ideil/UI/Panel.lean`). `build` keeps the
  output, the visibility and the height. -/
  panel : PanelState := {}
  /-- Back / forward (`Ideil/UI/Nav.lean`). -/
  nav : NavStack := {}
  /-- The diagnostic F8 / Shift-F8 last went to (cursor there, index): equal starts in order. -/
  diagLast : Option (Pos × Nat) := none
  /-- Unicode abbreviations on (`toggleAbbrev`, "Toggle unicode abbreviations"). -/
  abbrevEnabled : Bool := true
  -- File tree sidebar, quick open, recent files
  /-- The file tree of the sidebar (`Ideil/UI/FileTree.lean`). Its width is `prefs.sidebarWidth`. -/
  tree : FileTree := {}
  /-- The workspace scan for quick open: paths relative to `tree.root` (`none` means not scanned).
  -/
  scan : Option (Array String) := none
  /-- True if the scan stopped at its cap (20 000 files). -/
  scanTruncated : Bool := false
  /-- True if a workspace scan job is in flight. -/
  scanPending : Bool := false
  /-- Recently opened files, newest first (absolute, `~/.config/ideil-cad/recent`). -/
  recent : Array System.FilePath := #[]
  -- Engine-backed navigation (`Ideil/UI/RunNav.lean`)
  /-- The latest navigation request (the bridge starts each id one time). -/
  navReq? : Option NavRequest := none
  /-- The id the next navigation request gets. -/
  navNextId : Nat := 1
  /-- Answers that wait for the next `.tick`. -/
  navInbox : Array NavAnswer := #[]
  /-- The hover box, when shown. -/
  hover? : Option HoverState := none
  /-- The completion popup, when shown. -/
  completion? : Option CompletionState := none
  /-- A completion request in flight: its id and the component start it completes. -/
  completionPending? : Option (Nat × Pos) := none
  /-- The text of the quick-pick input that was accepted last (the new name of a rename). -/
  pickAccepted? : Option String := none
  /-- GUI: where the mouse rests (col, row, from what time in ms) and if its hover was asked. -/
  mouseRest? : Option (Nat × Nat × Nat) := none
  /-- The hover for the current `mouseRest?` was asked (one time for each rest). -/
  mouseHoverAsked : Bool := false
  /-- True if IDEiL runs in the GUI shell (`IdeilGui/Loop.lean` sets it). The palette and the find
  bar show the keys of the GUI, and GUI-only commands are listed. -/
  isGui : Bool := false
  /-- True if the UI config file is in use (`IDEIL_CONFIG` not `off`). -/
  configOn : Bool := false
  /-- What the UI config file holds (last read or saved). -/
  configSaved : UIConfig := {}
  /-- A choice made with the SpaceMouse command, active even before the settings save. -/
  spaceMouseChoice : Option Bool := none
  /-- A config change that waits for its debounced save: the config, and when it was seen (ms). -/
  configPending? : Option (UIConfig × Nat) := none
  /-- True if the infoview is shown because it opened by itself (first goals), not by the user: the
  UI config keeps the user's last choice. -/
  infoAuto : Bool := false
  /-- True if the last command was a jump (go to definition / line / problem / symbol, back /
  forward). `ensureVisible` centers the cursor line when it is off screen. The next key or mouse
  event clears it. -/
  centerJump : Bool := false
  -- The theme as data (`Ideil/UI/RunTheme.lean`)
  /-- The theme as data. `theme` is `Theme.ofSpec themeSpec caps` (`State.setTheme`). -/
  themeSpec : ThemeSpec := ThemeSpec.darkPlus
  /-- The color depth of the shell (`App.run` detects it, and the GUI is truecolor). -/
  caps : Ideil.Term.Ansi.Caps := {}
  /-- The colors that the terminal answered at start-up (`Ideil.Term.ColorQuery`): the default
  foreground, the default background and the 16 palette entries, as palette words. An entry with no
  answer is 0. The value is `none` when nothing was answered (and always in the GUI). The theme
  designer measures the colors of the terminal itself against them (the `term?` of
  `Paint.Pair.ratio`). -/
  termColors? : Option (Array UInt32) := none
  /-- The theme file's spec, when one was read (the "Custom (theme.conf)" entry). -/
  themeCustom? : Option ThemeSpec := none
  /-- The start theme from `IDEIL_THEME` / the file. `none` means the built-in Dark+ of the shell.
  -/
  themeStart? : Option ThemeSpec := none
  /-- Following the macOS appearance, and the theme for each appearance
  (`Ideil/UI/ThemeEditor/Edit.lean`, `State.followSystem`). -/
  themeFollow : ThemeFollow := {}
  /-- GUI: the appearance of the system that was last read (`some true` means light). It is `none`
  before the first read, and in the terminal, which does not read it. -/
  sysLight? : Option Bool := none
  /-- The terminal panel (`Ideil/UI/Terminal.lean`, reducer `RunTerminal.lean`). -/
  term : TerminalState := {}
  /-- The error lens (the first line of the most severe diagnostic of a line, after its text).
  `IDEIL_ERROR_LENS=off` starts with it off, and "View: Toggle Error Lens" toggles it. -/
  errorLens : Bool := true
  /-- Where the box of the pending goal hover of the infoview hangs. This is the infoview row (as
  `render` indexes it) and the cell column in the pane. -/
  goalHoverAnchor? : Option (Nat × Nat) := none
  /-- Git marks (`Ideil/UI/Git.lean`, reducer `RunGit.lean`). -/
  git : GitState := {}
  -- Diff view and Comparator audit (`Ideil/UI/RunDiff.lean`)
  /-- "Compare: Active File with…" waits for the user to choose the other file. The value is the
  path of the active file. -/
  compareFrom? : Option System.FilePath := none
  /-- A Comparator audit that collects the declarations of the two files. -/
  comparator? : Option ComparatorRun := none
  /-- Audit answers per file and text version. -/
  auditCache : Array AuditCacheEntry := #[]
  /-- The two answers that the rows of the Audit tab were made of. -/
  auditOf : Array AuditCacheEntry := #[]
  /-- The reason that the rows of the Audit tab give why the pass does not stand now (`none`: they
  are of a pass that stands, or of no pass). -/
  auditSaid? : Option String := none
  /-- The largest navigation answer id handled. The automatic code-action request waits for
  the slot: it never replaces a request that has not been answered yet. -/
  navAnswered : Nat := 0
  /-- The latest request id and the time it was first seen: a request without an answer frees
  the slot after `CodeActions.slotTimeoutMs`. -/
  navSeenAt : Nat × Nat := (0, 0)
  /-- The latest Find All References request. Its answer is taken also after automatic requests took
  the slot, because the bridge keeps a references request until the file is checked. -/
  refsReqId : Nat := 0
  -- Go to Symbol in Workspace (`Ideil/UI/RunSymbols.lean`)
  /-- The newest workspace symbol search. The bridge answers each id one time (the newest when more
  than one came when one ran) through `EngineUpdate.wsSymbols`. -/
  wsSymReq? : Option WsRequest := none
  /-- The query box of Find in Files: the text last seen there and the time (`nowMs`) that it last
  changed. After it stayed for `Search.typeDelayMs`, the search runs (`State.searchTypeTick`). -/
  searchTyped? : Option (String × Nat) := none
  /-- True if the sidebar's OUTLINE section is unfolded (`prefs.chrome.outlineSection`). -/
  outlineOpen : Bool := true
  /-- A single press on the Explorer row of this file opened it. When the file arrives, the keyboard
  focus stays in the tree (as in VS Code). Thus F2 renames the file and the arrows move in the tree.
  -/
  treeFocusFor : Option System.FilePath := none
  /-- Explorer deletes go to the Trash (`Project.Tree.trashAvailable`). -/
  trashOn : Bool := false
  /-- The height of the panel before `⤢` maximized it. -/
  panelRowsPrev : Option (Option Nat) := none
  /-- True if the "project config changed" notice was shown (one time in each session). -/
  projectConfigNoticed : Bool := false
  /-- Recently opened workspace folders, newest first (`~/.config/ideil-cad/projects`). -/
  recentProjects : Array System.FilePath := #[]
  /-- What the open path prompt picks (`acceptPathPick` reads it). -/
  pathPickKind : PickKind := .folder
  /-- `$HOME` at the start of the app, for a `~` typed in the path prompt (`""`: none). -/
  homeDir : System.FilePath := ""
  /-- Why there is no settings folder (`Project.ConfigDir.noDirWhy`: `HOME is not set`, …). It is
  `""` when there is one. The features that keep something there tell the user (`noSettingsNote`).
  -/
  settingsNote : String := ""
  /-- The features that said one time that they keep nothing past the run (`noSettingsNote`). -/
  settingsSaid : Array String := #[]
  /-- With no settings folder: the settings as the first event found them (each shell adjusts its
  defaults after the start state is made). A change of a setting is measured against them
  (`configKick`). The value is `none` before that. -/
  settingsBase? : Option UIConfig := none
  -- The palette's recently used commands (`Ideil/UI/RunMru.lean`)
  /-- The recently used command keys (`Command.key`), newest first, at most 10. -/
  commandMru : Array String := #[]
  /-- True if the MRU is persisted (`~/.config/ideil-cad/commands` in use, off in the tests). -/
  mruOn : Bool := false
  -- Split editor (`Ideil/UI/RunSplit.lean`)
  /-- The editor group that is not focused (`focusGroup` swaps it with `docs`/`active`). -/
  other? : Option EditorGroup := none
  /-- 0 means that the focused group is the left group, and 1 the right group. -/
  activeGroup : Nat := 0
  /-- This state draws the inactive group (`State.inactiveLook`): `layout` takes the infoview
  rule from the focused group's tab, so both groups get the same geometry. -/
  drawingOther : Bool := false
  /-- True if a dragged tab (`Drag.tab`) is over the other group (the drop target is highlighted).
  -/
  splitDropHover : Bool := false
  -- Recovery copies and quitting without the save prompt (`Ideil/UI/RunBackup.lean`)
  /-- True if recovery copies are kept at all (a recovery folder is named, `IDEIL_RECOVERY` not
  `off`). Then a start and an Open Folder restore the root's copies. -/
  recoveryOn : Bool := false
  /-- Recovery copies can be written now. This is true when `recoveryOn` is set, the folder was
  writable at the start, and the last copy write succeeded. The shell keeps it current. A quit then
  keeps the copies, and does not ask (`quitAsks`). -/
  backupsOn : Bool := false
  /-- The quit that ran keeps the unsaved buffers' copies for the next start (no save prompt).
  Else it discards the unsaved changes the quit dialog named. The shell acts on `quitNamed`, which
  says the same: this flag is true exactly when the quit started without naming anything. -/
  quitKeeps : Bool := false
  /-- The quit dialog for unsaved items that got no recovery copy is open, or was answered
  (`State.uncopiedQuit`). -/
  quitUncopiedAsked : Bool := false
  /-- What the open (or last answered) quit dialog named, recorded when it opened
  (`QuitRule.Named`). A quit acts on this record: it removes the copies of what the record names,
  and requires a current copy of everything else (`QuitRule.mustName`). The empty record names
  nothing (a quit that keeps every unsaved buffer). -/
  quitNamed : QuitRule.Named := {}
  /-- The quit already told the user which recovery copies it could not remove
  (`State.removeFailedQuit`). The next quit command clears it. -/
  quitRemoveTold : Bool := false
  /-- Copies this state restored, for the shell to take as its own (removed on save, close, a
  quit that discards). -/
  restoredCopies : Array String := #[]
  -- Session restore per project (`Ideil/UI/Session.lean`)
  /-- True if sessions are persisted (`~/.config/ideil-cad/sessions` in use, off in the tests). -/
  sessionOn : Bool := false
  /-- The session last saved or restored for the current root. -/
  sessionSaved : Option Session := none
  /-- A changed session and when it was first seen in that shape (the 2 s debounce). -/
  sessionPending? : Option (Session × Nat) := none
  /-- The session as restored (or first saved) for this root: `View: Reopen Session Tabs`. -/
  sessionRestored? : Option Session := none
  /-- The scroll lines of restored tabs that are not opened yet (absolute path, line). The
  `openFile` of the shell applies one when it opens that path (`State.takeSessionScroll`). -/
  sessionScrolls : Array (String × Nat) := #[]
  /-- The restored tabs of the right editor group that are still to arrive (absolute paths, in
  order). The first that arrives splits the editor (`takeSessionGroup`). -/
  sessionRight : Array String := #[]
  /-- A window size (points) that the GUI shell applies one time (session restore). -/
  windowWant : Option (Nat × Nat) := none
  -- Open URL in Web View (`Ideil/UI/RunWeb.lean`)
  /-- The state of Open URL in Web View. -/
  web : WebState := {}
  -- Blueprint build and serve (`Ideil/UI/RunBlueprint.lean`)
  /-- The blueprint mirror (`EngineUpdate.blueprint`). -/
  blueprint : BlueprintState := {}
  -- Documentation lookup (`Ideil/UI/RunDocs.lean`)
  /-- The documentation site (`""`: `DocsUrl.docsBase`). `IDEIL_DOCS_BASE` (tests) overrides it. -/
  docsBase : String := ""
  -- Scratchpad (`Ideil/UI/Scratch.lean`, `Ideil/UI/RunScratch.lean`)
  /-- The scratchpad's input, history and results. -/
  scratch : ScratchState := {}
  -- Dialogs, popups, find bar (`Ideil/UI/RunDialog.lean`)
  /-- The cell of the last `Drag.select` motion (drag-select auto-scroll on the tick). -/
  dragAt? : Option (Nat × Nat) := none
  /-- The pointer of a selection drag: the press, then its last motion (its point and the part of
  its cell). A wheel turn during the drag places the caret under it again (`dragAfterWheel`). -/
  dragMouse? : Option Ideil.Term.Mouse := none
  -- Scrollbars, gutter, status, tabs, panel, tree (`Ideil/UI/RunMouse.lean`, `RunTreeOps.lean`)
  /-- The row offset inside the thumb where a scrollbar drag grabbed it. -/
  sbGrab? : Option Nat := none
  /-- (GUI) The points below the top of the drawn thumb where a scrollbar drag grabbed it, with
  pixel chrome (`PxScroll.press`). The drag keeps that point of the thumb under the pointer. -/
  sbGrabPt? : Option Nat := none
  /-- (GUI) A slider drawn over a popup, a page or a section, dragged by the point pass of the GUI
  shell (`PxScroll.overlayEvents`). It has its kind (`PxScroll.Overlay.code`), and the points below
  the top of its thumb where it was grabbed. -/
  overlayDrag? : Option (Nat × Nat) := none
  /-- The tab strip scrolled by the wheel / `‹ ›`: (first tab shown, the active tab when set). It is
  ignored after the active tab changed. -/
  tabFirst? : Option (Nat × Nat) := none
  /-- The OUTLINE section scrolled by the wheel (first symbol row). `none` means at its first
  symbol. -/
  outlineScroll? : Option Nat := none
  /-- (GUI) The points of the first symbol row of the OUTLINE section that the wheel scrolled out
  above its rows. This is below the 22 points of a row, when `outlineScroll?` is set. The Outline
  view of VS Code scrolls by pixels. It is read through `Chrome.outlineSub`, and it is 0 in the
  terminal. -/
  outlineSub : Nat := 0
  /-- The tree operation whose name prompt is open (`treeOpAccept` reads it). -/
  treeOp? : Option TreeOp := none
  /-- A `Revert hunk` that waits for the HEAD text of the file (`AppMsg.gitShown`): the file and the
  0-based buffer line of the hunk. -/
  revertHunk? : Option (System.FilePath × Nat) := none
  -- Sorry tracker (`Ideil/UI/RunSorries.lean`)
  /-- The sorry tracker's rows and scan state. -/
  sorries : SorryState := {}
  -- Web tabs (`Ideil/UI/RunWebTab.lean`)
  /-- The in-process site server, and a blueprint open that waits for it
  (`Ideil/UI/RunWebJump.lean`). -/
  site : SiteState := {}
  /-- Every live web tab, docked (a `DocKind.web` tab in a group) or detached (its own window). -/
  webTabs : Array WebTab := #[]
  /-- The next web tab id (ids are never used again in a run). -/
  webNext : Nat := 1
  -- Workspace trust (`Ideil/UI/RunTrust.lean`)
  /-- The trust of the workspace root and the active Lean file, as the shell last answered. -/
  trust : TrustView := {}
  -- The Library (`Ideil/UI/RunLibrary.lean`)
  /-- The catalog, downloads, running download and selection of the Library page. -/
  library : LibraryView := {}
  -- The generated blueprint site (`Ideil/UI/RunCodeSite.lean`)
  /-- The generated site of a project without a Verso blueprint: its pages, a running generation,
  and an open that waits for it. -/
  codeSite : CodeSiteView := {}
  -- Pixel chrome
  /-- The pixel geometry of the window (the GUI shell sets it in each frame). `none` means cells
  only (the terminal, and the stub tests that do not ask for pixel chrome). -/
  pxGeom : Option PxGeom := none
  /-- The UI font's width table (`Backend.uiAdvances`, filled by the GUI shell). -/
  uiMetrics : UiMetrics := {}
  /-- The pointer in window points, for the hover states of the pixel chrome. The GUI shell sets it.
  It is `none` outside the window and in the terminal. -/
  hoverPt : Option (Nat × Nat) := none
  -- Blueprint freshness (`Ideil/UI/RunBlueprintFresh.lean`)
  /-- Rebuild on save, the build queue, and the records of reloads. -/
  bpAuto : BpAuto := {}
  -- Tab strips, scrollbars, toasts, tooltips
  /-- Pixel chrome: the tab strip of the focused group is scrolled by this many points, with the
  active tab that it was scrolled for. A different active tab is revealed from there
  (`pxTabScroll`). -/
  tabScrollPx? : Option (Nat × Nat) := none
  /-- The cell size (points × 100) at which the pane sizes were last synced (`syncPanePts`, 0:
  never). -/
  paneCell : Nat × Nat := (0, 0)
  /-- Pixel chrome: the automatic height of the panel in points, as the first panel size of VS Code.
  It is a third of the height of the window, taken one time at the first layout with a window
  geometry (`syncPanePts`). It is kept when the window changes. The value 0 means not taken yet. A
  height set by hand (`panelRows`) replaces it. It is not saved. -/
  panelAutoPt : Nat := 0
  /-- A sash drag of the pixel chrome that is in progress (the border of the side bar, the infoview,
  the panel or the split). It has the drag of the split view (`SplitView.dragStart`) and the
  position of the sash in points when the drag started. The first motion of the drag sets it, and
  its release clears it. -/
  sash? : Option (SplitView.Drag × Nat) := none
  /-- The window point (points) of the last press, from which a sash drag that it starts is
  measured. The sash of VS Code measures from where the pointer was pressed. The value is `none`
  without a point (the terminal, scripted cells). -/
  pressPt? : Option (Nat × Nat) := none
  /-- Scrollbar sliders that fade out (the 800 ms `fade` of VS Code): the pane, and when its slider
  stopped to show (`State.nowMs` clock). They are dropped when the fade ends. -/
  sliderFades : Array (Layout.ScrollPane × Nat) := #[]
  /-- The scrollbar thumb of the tab strip is dragged (that of the GUI shell, `PxTabs.thumbDrag`).
  It has the strip (0 for the focused group, 1 for the other group). It also has the x of the
  pointer and the offset of the strip at the press. -/
  tabThumbDrag? : Option (Nat × Nat × Nat) := none
  /-- A scrollbar of a tab strip that fades out (the 800 ms `fade` of VS Code): the strip, and when
  the pointer left it. -/
  tabBarFade? : Option (Nat × Nat) := none
  /-- Older messages that still show as toasts above the current message (VS Code stacks its
  notifications): the text and when it was replaced (`nowMs`). `PxDialog.noteMessage` keeps it. -/
  toastStack : Array (String × Nat) := #[]
  /-- The message the toasts last saw (`PxDialog.noteMessage`). -/
  toastSeen : String := ""
  /-- When `toastSeen` was first shown. -/
  toastSeenAt : Nat := 0
  /-- The last message that a command of a CAD view wrote (`State.noticed`). While it is the
  message, the next such message takes its place in the toasts and does not push it up. -/
  cadNotice : String := ""
  /-- True when `toastSeen` is a notice of a CAD view (`cadNotice`). -/
  toastSeenCad : Bool := false
  /-- What the text of the message line was written for, while it quotes a confirmed CAD result
  (`State.settleQuote`). -/
  quoteOf? : Option QuoteOf := none
  /-- When the pointer last moved (`nowMs`, for the hover delay of the tooltips). -/
  hoverSince : Nat := 0
  /-- The tooltip for the current pointer rest was drawn. -/
  tooltipShown : Bool := false
  /-- The Search / References files collapsed in the tree of the panel (the pixel chrome of the
  GUI). The cell list keeps each row. -/
  listCollapsed : Array System.FilePath := #[]
  -- Math preview (`State/Math.lean`)
  /-- The inline math preview (`mathPreview` in the UI config, Lean: Toggle Math Preview). TeX in
  comments, Markdown and Verso text is drawn rendered when the caret is outside it. The app starts
  with `State.mathPreviewDefault` (on). A bare `State` (the states of the tests) has it off. -/
  mathPreview : Bool := false
  /-- The formulas LeAnTeX laid out, by `TexMath.key`: filled by `prepareFrame` for the formulas on
  screen and the Markdown previews', at most `State.texKeep` of them. -/
  texCache : Std.HashMap String TexMath.Entry := {}
  /-- The advances of characters that the faces of KaTeX do not have, measured by the shell in the
  font that draws them (`State.texMeasured`). The formulas are laid out with them. -/
  texAdv : TexMath.Advances := {}
  /-- The project's TeX macros the formulas are laid out with, and the job that reads them
  (`Ideil.UI.RunTexMacros`). -/
  texMacros : TexMath.ProjectMacros := {}
  /-- Bumped when the formulas are laid out again (advances measured, `State.texMeasured`): the
  Markdown preview, the infoview and the hover lay their rows out again. -/
  mathGen : Nat := 0
  -- The hover's layout cache (`Ideil/UI/HoverFlow.lean`)
  /-- (GUI) The laid-out contents of the open hover and what they were laid out for
  (`prepareFrame`). `PxHover.hoverGeo?` takes them when they fit. -/
  hoverFlow : Option (PxHover.FlowKey × PxHover.Flow) := none
  /-- `IDEIL_MATH_PREVIEW` set `mathPreview` for this run only: the UI config keeps the stored
  value (cleared by the toggle command, a choice of the user). -/
  mathOverride : Bool := false
  /-- The directory of the source of IDEiL itself that was last opened from a manual link
  (`AppMsg.ownSourceFound`, empty: none yet). The status bar names a read-only tab under it. -/
  ownSourceRoot : String := ""
  -- The wheel (`Ideil/UI/Wheel.lean`; `Reduce.lean` `State.wheelRows`)
  /-- The wheel's classifier and the remainder carried for the surface that took the last
  event. -/
  wheel : WheelState := {}
  /-- The first row of the Welcome page as the wheel left it, and the item selected then
  (`Welcome.top`). It is kept when that item stays selected or the selected row is in view. `none`
  means that the page follows the selection. -/
  welcomeTop? : Option (Nat × Nat) := none
  /-- (GUI) The points of the first shown row of the Welcome page that the wheel scrolled out
  (`Welcome.subShown`). This is below the height of the row (`Welcome.advancePt`), when
  `welcomeTop?` is the first row of the page. -/
  welcomeSub : Nat := 0
  /-- The visibility of the status bar that the start of the app began with (`State.withStatusBar`).
  The UI config writes `statusBarVisible` after the bar is toggled away from it. -/
  statusBarStart : Bool := true
  -- Smooth scrolling (`Ideil/UI/SmoothScroll.lean`, `RunSmooth.lean`)
  /-- The `smoothScrolling` setting (the `editor.smoothScrolling` of VS Code, Preferences: Toggle
  Smooth Scrolling). With pixel chrome, a wheel notch eases to the target over 125 ms. In the
  editor, a key or a jump that scrolls also eases. It is off unless switched on. -/
  smoothScroll : Bool := false
  /-- The `enableMultiLinePasteWarning` setting (the
  `terminal.integrated.enableMultiLinePasteWarning` of VS Code): when a paste of more than one line
  into the terminal panel asks first (`PasteWarning`). It is `auto` unless the config file or *Do
  not ask me again* set it. -/
  pasteWarning : MultiLinePaste := .auto
  /-- The eases in progress (`SmoothScroll.SmoothState`). -/
  smooth : SmoothScroll.SmoothState := {}
  -- Verify This Build (`Ideil/UI/RunVerify.lean`)
  /-- The id of the last check, and if it still runs (its answers name the id). -/
  verify : VerifyBuild.RunState := {}
  -- Background jobs of a tab (the lexer's catch-up, a large file's outline tasks)
  /-- The last number given to a background job of a tab (`State.nextJob`). It is never given twice
  in a run, so only the tab that asked for an answer takes it. A tab closed and opened again under
  the same path, or a reused `untitled-1.lean`, counts its text versions from 0 again. -/
  jobSeq : Nat := 0
  -- The rings of a CAD view (`Ideil/UI/RunRing.lean`)
  /-- The ring that is open, or the press that may open one. It is not an `overlay`: the solid stays
  visible behind it. -/
  ring : Option Ring.Open := none
  -- The form of an operation (`Ideil/UI/RunForm.lean`)
  /-- The open form. It is not an `overlay`: the picture and the text stay live beside it. -/
  form? : Option Form := none
  /-- The answer of the last form that closed or was applied, until something takes it
  (`State.formAnswered`). -/
  formAnswer? : Option Form.Answer := none
  -- The preview of the form in the picture (`Ideil/UI/RunCadPreview.lean`)
  /-- The sketch that the picture shows while a line of it is picked as an axis. -/
  axisPeek? : Option Form.AxisPeek := none
  /-- The feature in the picture whose edges or faces a form picks. -/
  inputPeek? : Option Form.InputPeek := none
  /-- What OK would make of the open form, and what of it the picture shows. -/
  trial? : Option Cad.Trial := none
  -- The features of a part (`Ideil/UI/RunFeatureOps.lean`)
  /-- A command on the features of the document that waits until its text is read. The next key or
  press drops it. -/
  partWait? : Option (System.FilePath × Command) := none
  /-- The command that wants to open a form while another one has values that are not written: it
  runs when the user drops them. -/
  formNext? : Option Command := none
  /-- The feature below which the next form of a new feature writes, by its whole name. -/
  partAfter? : Option String := none
  /-- A feature that was written and that the picture is to show, by its whole name, as soon as the
  text of the document is read. -/
  partNew? : Option (System.FilePath × String) := none
  /-- The row of a feature that the left button holds, to take it to another place
  (`Ideil/UI/RunRowDrag.lean`). -/
  rowDrag? : Option RowDrag := none
  -- The CAD layout (`Ideil/UI/RunCadLayout.lean`)
  /-- The CAD layout of the window, and the ordinary window kept while it is on. -/
  cadLayout : CadLayout := {}
deriving Inhabited

end Ideil.UI
