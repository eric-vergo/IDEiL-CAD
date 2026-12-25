/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Stub
import IdeilGui.Loop
import IdeilGui.Menu
import IdeilGui.Keys
import LeanTests.Support.Check
import LeanTests.Support.Events
import LeanTests.Support.Fixtures

/-!
# Keys the macOS app advertises

The keys the macOS app advertises are the keys that run there (`docs/design/keys-and-menus.md`).
Every binding the app shows (`KeyMap.appLabel`) is typed as the app receives it (Cmd for a
`Cmd-` label, the Control key for a `control` row) and must reach its command through the key
map, never be taken first by the macOS text keys (`Update.macTextKey`); then the chosen keys one
by one in the GUI editor, the Explorer and the terminal state, the menu key equivalents, the key
reference's legend. Run from `LeanTests/Gui.lean`'s `main`.
-/

namespace MacAppKeys

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check)

/-- The event the macOS app gets for binding `b`: a `Ctrl-` label is Cmd there (`Mods.cmd` with
`ctrl`), except the Control-key rows and the keys macOS keeps (`KeyMap.macOwned`). -/
def macEvent (b : Binding) : Key × Mods :=
  let viaCtrl := b.mods.ctrl || (match b.key with | .ctrl _ => true | _ => false)
  let cmd := viaCtrl && !b.control && !KeyMap.macOwned b.label
  (b.key, { b.mods with ctrl := viaCtrl, cmd })

/-- The focus a binding is tried in. -/
def focusOf : Scope → Focus
  | .editor | .any | .row => .editor
  | .sidebar => .sidebar

private def base : State :=
  let s := LeanTests.Support.guiDocs
      #[{ doc := { path := "/w/a.lean" }, buf :=
            Buffer.ofString "def a := 1\n  def bb := 22\ndef c := 3\n" },
    { doc := { path := "/w/b.lean" }, buf := Buffer.ofString "b\n" }]
  s

private def shadowChecks (check : Check) : IO Unit := do
  if !System.Platform.isOSX then return
  let mut bad : Array String := #[]
  for b in KeyMap.table do
    let some l := KeyMap.appLabel b | continue
    let (k, m) := macEvent b
    let s := { base with focus := focusOf b.scope }
    -- the keys of a closed row are looked up before all others, in a table of their own
    if b.scope == .row then
      if KeyMap.lookupRow (.key k m) true != some b.cmd then bad := bad.push s!"{l} (row)"
    else if (s.macTextKey k m).isSome then bad := bad.push s!"{l} (macTextKey)"
    else if KeyMap.lookup s.focus (.key k m) true != some b.cmd then
      -- an earlier row with the same key wins (it is then that row's label the app shows first)
      let first := KeyMap.lookup s.focus (.key k m) true
      if !(KeyMap.table.any fun b' =>
          b'.cmd == first.getD .quit && (KeyMap.appLabel b') == some l) then
        bad := bad.push s!"{l} → {repr first}"
  check "every key the macOS app shows reaches its command (no text key takes it first)"
    bad.isEmpty s!"{bad}"
  -- the terminal: every terminal label still looks up to its command
  let tuiBad := KeyMap.table.filter fun b => !b.gui && b.inShell false &&
    !(KeyMap.lookup (focusOf b.scope) (.key b.key b.mods) false == some b.cmd)
  check "every terminal key still reaches its command" tuiBad.isEmpty
      s!"{tuiBad.map (·.label)}"

private def labelChecks (check : Check) : IO Unit := do
  if !System.Platform.isOSX then return
  let g := KeyMap.guiKeysFor
  check
      "shown keys: Cursor Word Left / Right are Option-Left / Right (Alt- in the app's \
            labels)"
    (g .wordLeft == #["Alt-Left"] && g .wordRight == #["Alt-Right"])
        s!"{g .wordLeft} {g .wordRight}"
  check "shown keys: Delete Word Left / Right are Option-Backspace / Option-Delete"
    (g .deleteWordLeft == #["Alt-Backspace"] && g .deleteWordRight == #["Alt-Delete"])
        s!"{g .deleteWordLeft} {g .deleteWordRight}"
  check "shown keys: Move Line Up / Down are Option-Up / Down"
    (g .moveLineUp == #["Alt-Up"] && g .moveLineDown == #["Alt-Down"])
        s!"{g .moveLineUp} {g .moveLineDown}"
  check
      "shown keys: Go Back is Control-minus (the menu's key; Cmd-O opens a file), Go \
            Forward Control-Shift-minus"
    (g .back == #["Ctrl--"] && g .forward == #["Ctrl-Shift--"]) s!"{g .back} {g .forward}"
  check "shown keys: Sidebar Narrower / Wider have none in the app (VS Code has none)"
    (g .sidebarNarrower == #[] && g .sidebarWider == #[]) s!"{g .sidebarNarrower}"
  check "the terminal keeps its keys"
    (KeyMap.tuiKeysFor .wordLeft == #["Ctrl-Left", "Esc b"] && KeyMap.tuiKeysFor .back ==
        #["Alt-Left", "Ctrl-O"] &&
     KeyMap.tuiKeysFor .sidebarNarrower == #["Ctrl-Shift-Left"] && KeyMap.tuiKeysFor .moveLineUp ==
     #["Alt-Up", "Ctrl-Shift-Up"])
    s!"{KeyMap.tuiKeysFor .wordLeft} {KeyMap.tuiKeysFor .back}"
  check
      "the menu: Go Back's key equivalent is Control (bit 3) and minus; Zoom Out keeps \
            Cmd-minus"
    (Menu.keySpec (Menu.keyEquiv .back) == "8-" && Menu.keySpec (Menu.keyEquiv .forward) == ":-" &&
     Menu.keySpec (Menu.keyEquiv .zoomOut) == "1-" && Menu.keySpec "Ctrl-Space" == "")
    s!"{Menu.keySpec (Menu.keyEquiv .back)} {Menu.keySpec (Menu.keyEquiv .forward)} \
          {Menu.keySpec (Menu.keyEquiv .zoomOut)}"
  let backId := (Menu.flat.zipIdx.find? fun (e, _) => e.cmd == some .back).map (·.2)
  let ev := backId.bind fun i => Menu.eventOf (i + Menu.keyFlag)
  check "the menu's Control-minus comes back as the Control key (no Cmd)"
    (ev == some (.key (.char '-') { ctrl := true })) s!"{repr ev}"
  let help := KeyMap.helpLines true
  check
      "the app's key reference: Control-1..9 switch tabs (Option-<digit> types a character)"
    (help.any (·.startsWith "Ctrl-1..9 ") && !(help.any (·.startsWith "Alt-1..9")) &&
     (KeyMap.helpLines false).any (·.startsWith "Alt-1..9")) ""

private def behaviourChecks (check : Check) : IO Unit := do
  if !System.Platform.isOSX then return
  let at_ (s : State) (l c : Nat) : State := s.setBuf (s.buf.setCursor ⟨l, c⟩)
  let k (s : State) (key : Key) (m : Mods) : State := (update s (.key key m)).1
  let p (s : State) := (s.buf.cursor.line, s.buf.cursor.col)
  let cmd : Mods := { ctrl := true, cmd := true }
  let alt : Mods := { alt := true }
  let s0 := at_ base 1 8
  check "Option-Left / Right move by word (the key map's row now)"
    (p (k s0 .left alt) == (1, 6) && p (k s0 .right alt) == (1, 11))
        s!"{p (k s0 .left alt)} {p (k s0 .right alt)}"
  let ws := k s0 .left { alt with shift := true }
  check "Option-Shift-Left selects by word" (p ws == (1, 6) && ws.anchor == some ⟨1, 8⟩) ""
  check "Cmd-Left / Right still go to the line's start / end"
    (p (k s0 .left cmd) == (1, 2) && p (k s0 .right cmd) == (1, 14)) ""
  let sb := k s0 .left { cmd with shift := true }
  check "Cmd-Shift-Left selects to the line's start; the side bar keeps its width"
    (p sb == (1, 2) && sb.anchor == some ⟨1, 8⟩ && sb.prefs.sidebarWidth == s0.prefs.sidebarWidth)
        ""
  let mu := k s0 .up alt
  check "Option-Up moves the line up"
      (mu.buf.getLine 0 == "  def bb := 22" && p mu == (0, 8)) (mu.buf.getLine 0)
  let su := k s0 .up { cmd with shift := true }
  check "Cmd-Shift-Up selects to the top (does not move the line)"
    (su.buf.getLine 0 == "def a := 1" && p su == (0, 0)) ""
  let dw := k s0 .backspace alt
  check "Option-Backspace deletes the word left" (dw.buf.getLine 1 == "  def  := 22")
      (dw.buf.getLine 1)
  let dl := k s0 .backspace cmd
  check "mac keys: Cmd-Backspace deletes to the line's start in the editor"
      (dl.buf.getLine 1 == " := 22")
      (dl.buf.getLine 1)
  -- Go Back / Forward: Control-minus from the editor and from the Explorer
  let jumped := (s0.gotoLocation { path := "/w/a.lean", selection := (⟨2, 4⟩, ⟨2, 4⟩) }).1
  let back := k jumped (.char '-') { ctrl := true }
  check "Control-minus goes back (editor)" (p jumped == (2, 4) && p back == (1, 8))
      s!"{p jumped} {p back}"
  let fwd := k back (.char '-') { ctrl := true, shift := true }
  check "mac keys: Control-Shift-minus goes forward in the location history"
      (p fwd == (2, 4)) s!"{p fwd}"
  let backT := k { jumped with focus := .sidebar } (.char '-') { ctrl := true }
  check "Control-minus goes back from the Explorer" (p backT == (1, 8)) s!"{p backT}"
  check "Cmd-minus stays Zoom Out (the shell's zoom keys)"
    (KeyMap.lookup .editor (.key (.char '-') cmd) true == some .zoomOut &&
     KeyMap.lookup .editor (.key (.char '-') { ctrl := true }) true == some .back) ""
  check "Option-Left in the Explorer is not Go Back in the app"
    (KeyMap.lookup .sidebar (.key .left alt) true == none &&
        KeyMap.lookup .sidebar (.key .left alt) false == some .back) ""
  -- Control-<digit>: tab n
  let t2 := k base (.char '2') { ctrl := true }
  check "Control-2 switches to the second tab" (t2.active == 1) s!"{t2.active}"
  let t9 := k base (.char '9') { ctrl := true }
  check "Control-9 with two tabs says so" (t9.active == 0 && t9.message == "No tab 9")
      t9.message
  let c3 := k base (.char '3') cmd
  check "mac keys: Cmd-3 types no character" (c3.buf.lines == base.buf.lines) ""
  let cmd2 := k base (.char '2') cmd
  check "Cmd-2 stays Focus Second Group (a second group is made)"
      (cmd2.active == base.active || cmd2.isSplit) ""
  check "the GUI decodes Control-3..9 (KEY_THREE..KEY_NINE with Ctrl)"
    (Keys.ofKeyCode 51 true == some (.char '3') && Keys.ofKeyCode 57 true == some (.char '9') &&
        Keys.ofKeyCode 55 false == none) ""
  -- the terminal UI keeps its keys
  let t : State :=
      at_ (State.ofDoc
        { doc := { path := "/w/a.lean" }, buf := Buffer.ofString "def a := 1\n  def bb := 22\n" }
        120 30) 1 8
  check "the terminal: Ctrl-Left by word, Alt-Left is Go Back"
    (p (k t .left { ctrl := true }) == (1, 6) && p (k t .left alt) == (1, 8)) ""

/-- The find bar's field takes the macOS field keys (Cmd-Left moved the editor's caret before). -/
def findBarChecks (check : Check) : IO Unit := do
  if !System.Platform.isOSX then return
  let k (s : State) (key : Key) (m : Mods) : State := (update s (.key key m)).1
  let cmd : Mods := { ctrl := true, cmd := true }
  let alt : Mods := { alt := true }
  let s0 := (update base (.key (.ctrl 'f') cmd)).1
  let s1 := "foo bar".foldl (fun s c => k s (.char c) {}) s0
  let fq (s : State) := s.find?.map fun f => (f.query, f.cursor)
  check "mac keys: the find bar receives typed text with its cursor"
      (fq s1 == some ("foo bar", 7)) s!"{fq s1}"
  check "find bar: Option-Left by word, Cmd-Left to the start, Cmd-Right to the end"
    (fq (k s1 .left alt) == some ("foo bar", 4) && fq (k s1 .left cmd) == some ("foo bar", 0) &&
     fq (k (k s1 .left cmd) .right cmd) == some ("foo bar", 7))
     s!"{fq (k s1 .left alt)} {fq (k s1 .left cmd)}"
  check "find bar: Cmd-Left leaves the editor's caret alone"
    ((k s1 .left cmd).buf.cursor == s1.buf.cursor) ""
  check "find bar: Option-Backspace deletes a word, Cmd-Backspace to the start"
    (fq (k s1 .backspace alt) == some ("foo ", 4) && fq (k (k s1 .left alt) .backspace cmd) ==
        some ("bar", 0))
    s!"{fq (k s1 .backspace alt)} {fq (k (k s1 .left alt) .backspace cmd)}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  shadowChecks check
  labelChecks check
  behaviourChecks check
  findBarChecks check

end MacAppKeys
