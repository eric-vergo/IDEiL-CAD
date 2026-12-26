/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Stub
import IdeilGui.Keys
import IdeilGui.Loop
import IdeilGui.Menu
import IdeilGui.Render
import LeanTests.Support.Check
import LeanTests.Support.Events
import Ideil.UI.Panel
import LeanTests.Support.Said

/-!
# Regression checks: quit and close prompts, chords, terminal selection

Regression checks for the quit and close prompts, the `Cmd-K Cmd-P` chord, the dead-key backtick,
terminal selection and its context menu, the infoview's width keys and tab boxes, run from
`LeanTests/Gui.lean`'s `main` on pure state (the reducer, the menu decoding, the key decoder).
-/

namespace MenuTerminalRegressions

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check evs)

private def menuId (c : Command) : Nat :=
  ((Menu.flat.toList.zipIdx.find? fun (e, _) => e.cmd == some c).map (·.2)).getD 0

private def rtrim (t : String) : String := String.ofList
  (t.toList.reverse.dropWhile (· == ' ')).reverse

/-- The regression checks of the module. -/
def run (check : Check) : IO Unit := do
  let gcmd : Mods := { ctrl := true, cmd := System.Platform.isOSX }
  let mk (n : String) (dirty : Bool) : EditorDoc :=
    { doc := { path := s!"/w/{n}", dirty },
      buf := Buffer.ofString "theorem t : True := by\n  trivial" }
  let dirtyGui : State := { docs := #[mk "a.lean" true], cols := 120, rows := 30, isGui := true }
  -- Cmd-Q goes through the app menu (a key equivalent): it comes back as the key. A quit request
  -- never answers the quit question: a second Cmd-Q, Quit chosen again with the mouse and a second
  -- Ctrl-Q in the TUI leave it open; its Discard (Tab, Enter) quits
  let qKey := Menu.eventOf (menuId .quit ||| Menu.keyFlag)
  check "menu key equivalent Cmd-Q is the key again"
    (qKey == some (.key (.ctrl 'q') gcmd)) s!"{repr qKey}"
  let (q2, c2) := evs dirtyGui [qKey.get!, qKey.get!]
  check "GUI: Cmd-Q twice on a dirty tab leaves the quit question open"
    (!c2.contains .quit && q2.mode == .confirmQuit && q2.dialog?.isSome)
    s!"{q2.message} {repr c2}"
  let (_, cd) := evs q2 [.key .tab {}, .key .enter {}]
  check "GUI: … and its Discard quits" (cd.contains .quit) s!"{repr cd}"
  let mq := Menu.eventOf (menuId .quit)
  let (m2, cm) := evs dirtyGui [mq.get!, mq.get!]
  check "GUI: IDEiL > Quit chosen twice leaves the quit question open"
    (mq == some (.app (.command .quit)) && !cm.contains .quit && m2.dialog?.isSome) s!"{repr cm}"
  let (t1, tc1) := evs { dirtyGui with isGui := false } [.key (.ctrl 'q'), .key (.ctrl 'q')]
  let (t0, _) := evs { dirtyGui with isGui := false } [.key (.ctrl 'q')]
  check "TUI: Ctrl-Q prompts, Ctrl-Q again leaves the question open"
    (t0.mode == .confirmQuit && !tc1.contains .quit && t1.mode == .confirmQuit &&
      t1.dialog?.isSome) t0.message
  -- the close prompt: Close Tab again from the menu (mouse) asks and closes nothing
  let two : State := { docs := #[mk "a.lean" true, mk "b.lean" false], cols := 120, rows := 30,
                       isGui := true }
  let mw := Menu.eventOf (menuId .closeTab)
  let (w2, _) := evs two [mw.get!, mw.get!]
  check "GUI: File > Close Tab twice on a dirty tab asks and does not close"
    (w2.docs.size == 2 && w2.dialog?.isSome) s!"{w2.docs.size}"
  -- Cmd-K then Cmd-P (Go to File's key equivalent) is a chord, not Go to File; in the macOS
  -- app it is not bound (VS Code's is another command), elsewhere it pins the infoview
  let pKey := Menu.eventOf (menuId .quickOpen ||| Menu.keyFlag)
  let clean : State := { docs := #[mk "a.lean" false], cols := 120, rows := 30, isGui := true }
  let (k2, _) := evs clean [.key (.ctrl 'k') gcmd, pKey.get!]
  check "GUI: Cmd-K Cmd-P is a chord, not Go to File"
    (k2.overlay.isNone && k2.cur.info.pinned.isSome == !KeyMap.macGui true)
    s!"{repr pKey} {k2.message}"
  let (k3, _) := evs clean [pKey.get!]
  check "GUI: Cmd-P alone still opens Go to File" (k3.overlay.isSome) ""
  let (k4, _) := evs { clean with isGui := false } [.key (.ctrl 'k'), .key (.ctrl 'p')]
  check "TUI: Ctrl-K Ctrl-P pins (unchanged)" k4.cur.info.pinned.isSome k4.message
  -- Option-` (key event with Alt) and its dead-key backtick in the same frame: one toggle
  let ag := Keys.decodeEvents #[96 ||| Keys.altBit, 96 ||| Keys.charBit]
  check "Alt-` drops the composed backtick of the same frame"
    (ag == #[.key (.char '`') { alt := true }]) s!"{repr ag}"
  let plain := Keys.decodeEvents #[96 ||| Keys.charBit]
  check "a plain backtick still types" (plain == #[.key (.char '`') {}]) s!"{repr plain}"
  -- drag-select in the terminal body, Cmd-C copies, output clears, menu Copy / Paste
  let s0 : State := { State.ofDoc { buf := Buffer.ofString "def a := 1" } 80 24 with isGui := true }
  let (s, _) := evs s0 [.key (.char '`') { alt := true }, .app (.ptySpawned 1 true ""),
    .app (.ptyOutput 1 ⟨"copyme  \r\nsecond line\r\n$ ".toUTF8⟩)]
  -- body rows 15..21, x 0..79: drag from (0, 15) to (1, 16) = "copyme" and "se"
  let (sd, _) := evs s [.mouse { kind := .press, button := .left, col := 0, row := 15 },
    .mouse { kind := .drag, button := .left, col := 1, row := 16 },
    .mouse { kind := .release, button := .left, col := 1, row := 16 }]
  check "terminal menu: a drag in the terminal selects its text"
      (Terminal.selText sd.term == "copyme\nse")
    s!"{repr (Terminal.selText sd.term)}"
  let (sc, cc) := update sd (.key (.ctrl 'c') { ctrl := true, cmd := true })
  check "terminal Cmd-C copies the selection"
    (cc == #[.setClipboard "copyme\nse"] && sc.clipboard == "copyme\nse") s!"{repr cc}"
  let scr := render sd 80 24
  let selBg := (scr.cells.getD 15 #[]).getD 2 default
  check "terminal selection drawn in the selection colour"
    (selBg.style.bg == sd.theme.selection.bg && ((scr.cells.getD 17 #[]).getD 0 default).style.bg !=
      sd.theme.selection.bg) ""
  let (so, _) := update sd (.app (.ptyOutput 1 ⟨"x".toUTF8⟩))
  check "terminal output clears the selection" (Terminal.selRange so.term).isNone ""
  let (sk, _) := update sd (.key (.char 'x') {})
  check "terminal key clears the selection" (Terminal.selRange sk.term).isNone ""
  let (cmS, _) := update sd (.mouse { kind := .press, button := .right, col := 5, row := 18 })
  let titles := match cmS.overlay
    with | some (.contextMenu m) => m.items.toList.map (fun (it : MenuItem) => it.title) | _ => []
  check "terminal context menu: Copy, Paste, Kill Shell"
    (titles.take 3 == ["Copy", "Paste", "Kill Shell"]) s!"{titles}"
  let (_, cp) := update s (.app (.command .paste))
  let (_, cv) := update s (.key (.paste "ls") {})
  check "terminal Paste: asks for the clipboard, the text goes to the shell"
    (cp.contains .requestPaste && cv == #[.io (.ptyInput 1 ⟨"ls".toUTF8⟩)]) s!"{repr cv}"
  -- a header drag that passes over the body is not a selection
  let (sh, _) := evs s [.mouse { kind := .press, button := .left, col := 3, row := 14 },
    .mouse { kind := .drag, button := .left, col := 3, row := 16 }]
  check "terminal: a header drag selects nothing" (Terminal.selRange sh.term).isNone ""
  -- the GUI key reference shows the GUI keys
  let gl := KeyMap.helpLines true
  let want := if System.Platform.isOSX then "Cmd-S" else "Ctrl-S"
  check "GUI key reference lists GUI keys"
    (gl.any (·.startsWith want) && KeyMap.helpLines.any (·.startsWith "Ctrl-S")) ""
  -- Ctrl-Alt-Left / Right change the infoview width (the terminal; in the macOS app they are
  -- the previous / next editor, as VS Code's Cmd-Option-Left / Right)
  check "Ctrl-Alt-Left / Right bound to the infoview width"
    (KeyMap.lookup .editor (.key .left { ctrl := true, alt := true }) == some .infoviewWider &&
     KeyMap.lookup .editor (.key .right { ctrl := true, alt := true }) == some .infoviewNarrower) ""
  let iv : State := { clean with prefs := { clean.prefs with infoview := true }, isGui := false }
  let (iw, _) := update iv (.key .left { ctrl := true, alt := true })
  let (inn, _) := update iv (.key .right { ctrl := true, alt := true })
  check "infoview wider / narrower by 2"
    (iw.prefs.infoWidth == iv.prefs.infoWidth + 2 && inn.prefs.infoWidth + 2 == iv.prefs.infoWidth)
    s!"{iv.prefs.infoWidth} {iw.prefs.infoWidth} {inn.prefs.infoWidth}"
  -- a read-only tab's infoview title follows the cursor
  let roDoc : EditorDoc := { (mk "Function.lean" false) with readOnly := true }
  let roDoc := { roDoc with buf := (Buffer.ofString "a\nb\nc").setCursor ⟨2, 1⟩ }
  let ro : State := { docs := #[roDoc], cols := 120, rows := 30 }
  check "read-only tab: infoview title at the cursor" (ro.infoState.pos == ⟨2, 1⟩) ""
  -- no check mark beside unsaved edits or errors
  let ck : State := { clean with checkLabel := "check: con-leche ✓ 26 (70 ms)" }
  -- (the engine finished this text and the re-check accepted it: the label's tick needs both, and
  -- a text read from the file)
  let finished (s : State) : State := LeanTests.Support.saidActive s fun d _ =>
    { engine := some (.ready, d.editGen), check := some (.accepted, d.editGen) }
  check "check badge: no ✓ for a tab with no acknowledged file"
    (((checkShown (finished ck)).splitOn "✓").length == 1) (checkShown (finished ck))
  let ck : State := finished (LeanTests.Support.acknowledged ck)
  let ckB : State := LeanTests.Support.saidActive ck fun d v =>
    { v with engine := some (.busy, d.editGen) }
  let ckG : State := LeanTests.Support.saidActive ck fun d v =>
    { v with check := some (.accepted, d.editGen + 1) }
  let ckD : State := ck.modifyDoc fun d => { d with doc := { d.doc with dirty := true } }
  let dg : Diag :=
    { start := ⟨0, 0⟩, stop := ⟨0, 1⟩, severity := .error, message := "unexpected identifier" }
  let ckE : State := ck.modifyDoc fun d => { d with diagnostics := #[dg] }
  check "check badge: ✓ when clean, not when dirty or with errors"
    (checkShown ck == ck.checkLabel && checkShown ckD == "check: - (unsaved)" &&
     checkShown ckE == "check: con-leche partial 26 (70 ms)")
       s!"{checkShown ckD} / {checkShown ckE}"
  check "check badge: no ✓ while the engine checks again or for another version of the text"
    (checkShown ckB == checkNotConfirmed && checkShown ckG == checkTextChanged)
    s!"{checkShown ckB} / {checkShown ckG}"
  -- every check mark a label can carry counts as its tick: a checker's reason or a name with one
  -- is not shown as it is while the rule of the tick does not hold
  let marks := ["✓", "✓✓", "✔", "✅", "☑", "🗸", "🗹"]
  let rej : State := LeanTests.Support.saidActive ck fun d _ =>
    { engine := some (.ready, d.editGen), check := some (.rejected "x", d.editGen) }
  let shown := marks.map fun m => checkShown { rej with checkLabel := s!"check: rejected: a{m}" }
  check "check badge: a label with any tick glyph (a checker's reason, a name) is not shown as \
      it is unless the rule of the tick holds"
    (marks.all (fun m => hasTick s!"check: rejected: a{m}") && !hasTick "check: rejected: √x" &&
     shown.all (· == checkNotConfirmed) &&
     marks.all fun m => !(tickGlyphs.any fun c =>
       (checkShown { ckE with checkLabel := s!"check: a {m} 2" }).contains c)) s!"{shown}"
  -- a wrapped goal continues under its text, right of `⊢ `
  let g : UIGoal :=
    { hyps := #[], type := "(if Nat.nth Nat.Prime (k + 1) % 4 = 3 then 1 else 0) = 1 ↔ Nat.nth",
      goalPrefix := "⊢ " }
  let st : Infoview.InfoviewState := { goals := { goals := #[g] } }
  let rows := (Infoview.build st Theme.dark 40).1.map fun r =>
    rtrim (String.ofList (r.toList.map (·.ch)))
  let gi := rows.findIdx? (·.contains '⊢')
  check "wrapped goal indents to the ⊢ text"
    (match gi with
     | some i => (rows.getD (i + 1) "").startsWith "       " && !(rows.getD (i + 1) "").startsWith
                  "        "
     | none => false) s!"{rows}"
  -- temporary directories are not recent files
  check "recent: temp paths dropped"
    (Ideil.Project.Tree.isTempPath none "/tmp/ideil-app.Ftl2eE/ok.lean" &&
     Ideil.Project.Tree.isTempPath none "/private/tmp/work/lp/A.lean" &&
     Ideil.Project.Tree.isTempPath (some "/var/folders/xy/T/") "/var/folders/xy/T/a.lean" &&
     !Ideil.Project.Tree.isTempPath (some "/var/folders/xy/T/") "/Users/me/proj/A.lean" &&
     !Ideil.Project.Tree.isTempPath none "/tmpfoo/A.lean") ""
  -- with `›` shown, the active tab's box stops before it
  let manyDocs := (List.range 11).toArray.map (fun i => mk s!"file{i}_long_name.lean" false)
  let many : State := { docs := manyDocs, active := 10, cols := 60, rows := 30, isGui := true,
                        theme := Theme.gui }
  let l := layout many
  let (_, more, _) := many.tabBarItems l.tabBar.w
  let boxes := (decorations many l).filterMap
    fun | .box x y w _ _ _ _ => if y == l.tabBar.y then some (x + w) else none | _ => none
  check "active tab box ends before the › marker"
    (!more || boxes.all (· ≤ l.tabBar.x + l.tabBar.w - 1)) s!"more={more} {boxes} w={l.tabBar.w}"
  let many2 := { many with active := 0 }
  let (_, more2, _) := many2.tabBarItems (layout many2).tabBar.w
  let boxes2 := (decorations many2 (layout many2)).filterMap fun
    | .box x y w _ _ _ _ => if y == (layout many2).tabBar.y then some (x + w) else none | _ => none
  check "first tab active, › shown: the box stops before it"
    (more2 && boxes2.all (· ≤ (layout many2).tabBar.x + (layout many2).tabBar.w - 1)) s!"{boxes2}"
  -- a running command makes Quit ask, and the prompt says so
  let busy := clean.setTerm { clean.term with alive := true, busy := true }
  let (b1, bc1) := update busy (.key (.ctrl 'q') gcmd)
  let (b2, bc2) := update b1 (.key (.ctrl 'q') gcmd)
  let (_, bc3) := update b2 (.key .tab {})
  let (_, bc4) := update (update b2 (.key .tab {})).1 (.key .enter {})
  check "quit asks while a terminal command runs"
    (b1.mode == .confirmQuit && bc1.isEmpty &&
      (b1.message.splitOn "running in the terminal").length == 2 &&
     !bc2.contains .quit && !bc3.contains .quit && bc4.contains .quit) b1.message
  let (nb, nbc) := update (clean.setTerm { clean.term with alive := true }) (.key (.ctrl 'q') gcmd)
  check "quit without a running command does not ask"
    (nbc.contains .quit && nb.mode == .normal) ""
  -- at a tiny size the message covers no more rows than the editor keeps
  let tinyDoc : EditorDoc :=
    { (mk "big.lean" false) with buf := Buffer.ofString "a\nb\nc\nd\ne\nf" }
  let longMsg :=
    "50001 lines > IDEIL_EMBEDDED_MAX_LINES=10000: using the external engine (no kernel check)"
  let tiny : State := { docs := #[tinyDoc], cols := 30, rows := 7, message := longMsg }
  let lt := layout tiny
  let tscr := render tiny 30 7
  let pieces := wrapLine 30 longMsg
  let covered := (List.range 7).filter fun r =>
    pieces.any fun p => !p.isEmpty && rtrim (tscr.rowText r) == rtrim p
  check "tiny window: the message keeps to half the editor"
    (covered.length ≥ 1 && covered.length ≤ (lt.text.h + 1) / 2)
    s!"text.h={lt.text.h} covered={covered} {(List.range 7).map tscr.rowText}"

end MenuTerminalRegressions
