/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Stub
import IdeilGui.Keys
import IdeilGui.Loop
import IdeilGui.Render
import Ideil.UI.EngineBridge
import LeanTests.Support.TempDir
import LeanTests.Support.Check
import LeanTests.Support.Events
import Ideil.UI.Panel

/-!
# Regression checks: engine choice, GUI keys, quit prompt and repaint

Regression checks for the engine kind of a project on another toolchain, the GUI's replace,
completion and refresh keys, the sidebar's edge line, the quit prompt, the find bar's reopened
query and the completion popup's Enter, run from `LeanTests/Gui.lean`'s `main` on the recording
backend.
-/

namespace MacKeysRegressions

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check withTempDir)

/-- The regression checks of the module. -/
def run (check : Check) : IO Unit := do
  withTempDir fun tmp => do
    -- a project on another toolchain goes to the external engine for embedded and
    -- supervised; on IDEiL's own toolchain nothing changes
    let other := tmp / "other"
    IO.FS.createDirAll (other / "P")
    IO.FS.writeFile (other / "lakefile.lean") "package other\n"
    IO.FS.writeFile (other / "lean-toolchain") "leanprover/lean4:v4.99.0\n"
    IO.FS.writeFile (other / "P" / "A.lean") "def a := 1\n"
    let mine := tmp / "mine"
    IO.FS.createDirAll mine
    IO.FS.writeFile (mine / "lakefile.lean") "package mine\n"
    IO.FS.writeFile (mine / "lean-toolchain") (Ideil.Project.ideilToolchain ++ "\n")
    IO.FS.writeFile (mine / "A.lean") "def a := 1\n"
    for k in [EngineKind.embedded, .supervised] do
      let (k1, m1) ← EngineBridge.kindFor { kind := k } (other / "P" / "A.lean")
      -- the guard says nothing: the bridge's banner says it once per project
      check s!"kindFor: foreign toolchain, {k.name} → external"
        (k1 == .external && m1 == "") m1
      let (k2, m2) ← EngineBridge.kindFor { kind := k } (mine / "A.lean")
      check s!"kindFor: IDEiL's toolchain keeps {k.name}" (k2 == k && m2 == "") m2
    let (k3, _) ← EngineBridge.kindFor { kind := .external } (other / "P" / "A.lean")
    check "kindFor: external stays external" (k3 == .external) ""
    -- Replace is Ctrl-Alt-F (Cmd-Alt-F) in the GUI, the first key the find bar names;
    -- completion is shown as Ctrl-Space, never Cmd-Space; F5 from the editor
    let dec := Keys.decodeEvents
    let ctrlAltF := dec #[70 ||| Keys.ctrlBit ||| Keys.altBit]
    check "Ctrl-Alt-F decodes to Replace"
      (ctrlAltF.map (KeyMap.lookup .editor) == #[some .findReplace]) s!"{repr ctrlAltF}"
    let rk := KeyMap.guiKeysFor .findReplace
    check "GUI replace key: Ctrl-Alt-F first, no Cmd-H"
      (rk[0]? == some (if System.Platform.isOSX then "Cmd-Alt-F" else "Ctrl-Alt-F") &&
       !rk.contains "Cmd-H") s!"{rk}"
    let ck := KeyMap.guiKeysFor .completion
    check "GUI completion key: Ctrl-Space, not Cmd-Space" (ck == #["Ctrl-Space"]) s!"{ck}"
    check "macOS-owned keys keep Ctrl-"
      (KeyMap.macLabel "Ctrl-Space" == "Ctrl-Space" && KeyMap.macLabel "Ctrl-H" == "Ctrl-H" &&
       KeyMap.macLabel "Ctrl-S" == "Cmd-S" && KeyMap.macLabel "Ctrl-Shift-P" == "Cmd-Shift-P") ""
    let f5 := dec #[294]
    check "F5 refreshes from the editor and the infoview"
      (f5.map (KeyMap.lookup .editor) == #[some .refreshTree] &&
       f5.map (KeyMap.lookup .infoview) == #[some .refreshTree]) s!"{repr f5}"
    -- Ctrl-B with one tab and no infoview drops the sidebar's edge line
    let nf := tmp / "nav.lean"
    IO.FS.writeFile nf "def a := 1\n"
    let ns ← initialState #[nf] "" 100 24
    let ns :=
      { ns with isGui := true, theme := Theme.gui,
                prefs := { ns.prefs with sidebar := true } }.ensureVisible
    let rec_ ← Stub.new 100 24
    let rb := Stub.backend rec_
    let some sh ← step rb {} { st := ns } | check "step" false ""; return
    let log0 ← Stub.take rec_
    rec_.keys.set #[.ctrl 'b']
    let some sh ← step rb {} sh | check "step 2" false ""; return
    let some _ ← step rb {} sh | check "step 3" false ""; return
    let log1 ← Stub.take rec_
    -- the side bar's edge: the vertical line down its last column, as long as the side bar; the
    -- cursor line's outline keeps its own two one-row edges
    let sb := (layout ns.prepareFrame).sidebar
    let edgeCol := s!"deco vline {sb.x + sb.w - 1} "
    check "Ctrl-B clears the sidebar's edge line"
      (sb.w > 0 && sb.h > 1 && log0.any (·.startsWith s!"{edgeCol}{sb.y} {sb.h} ") &&
       log1.contains "deco clear" && !log1.any (·.startsWith edgeCol))
         s!"{sb.x} {sb.w} {sb.h} / {log0.filter (·.startsWith "deco")} / \
           {log1.filter (·.startsWith "deco")}"
    -- the quit prompt names the dirty files (all of them when two, else how many: the dialog lists
    -- each) and Ctrl-S saves all; the GUI on macOS names Cmd keys
    let mk (n : String) : EditorDoc :=
      { doc := { path := tmp / n, dirty := true }, buf := Buffer.ofString "x" }
    let qs : State := { docs := #[mk "a.lean", mk "b.lean", mk "c.lean", mk "d.lean"], cols := 120,
                        rows := 24 }
    let (q1, _) := update qs (.key (.ctrl 'q') { ctrl := true })
    check "quit prompt names the files"
      (q1.mode == .confirmQuit && q1.message ==
        "Unsaved changes in 4 items, listed in the dialog. Ctrl-S saves all, Tab and Enter \
          discard, Esc cancels" &&
        (q1.dialog?.map (·.body)) == some #["Unsaved changes in these 4 items:", "  a.lean",
          "  b.lean", "  c.lean", "  d.lean"]) s!"{q1.message} {(q1.dialog?.map (·.body))}"
    let (q2, c2) := update q1 (.key (.ctrl 's') { ctrl := true })
    check "Ctrl-S in the quit prompt saves all, then quits when each save succeeded"
      (q2.mode == .normal && c2 == #[.saveAll, .quitIfSaved]) s!"{repr c2}"
    let gq := (update { qs with isGui := true } (.key (.ctrl 'q') { ctrl := true })).1
    let gw := (update { qs with isGui := true } (.key (.ctrl 'w') { ctrl := true })).1
    let want (k : String) := if System.Platform.isOSX then s!"Cmd-{k}" else s!"Ctrl-{k}"
    check "GUI prompts name Cmd keys on macOS"
      ((gq.message.splitOn s!"{want "S"} saves all, Tab and Enter discard").length == 2 &&
       gw.message.endsWith "Enter saves, Tab and Enter discard, Esc cancels")
         s!"{gq.message} / {gw.message}"
    -- the sidebar-too-narrow message follows resizes and is never shown as its tail
    let s80 : State := { docs := #[mk "a.lean"], cols := 80, rows := 24 }
    let (t1, _) := update s80 (.key (.ctrl 'b') { ctrl := true })
    let (t2, _) := update t1 (.resize 140 40)
    let (t3, _) := update t1 (.resize 40 12)
    let scr := render t3 40 12
    let rowsTxt := (List.range 12).map scr.rowText
    check "sidebar message: shown at 80, cleared at 140"
      (t1.message == "Sidebar needs at least 100 columns (now 80)" && t2.message == "") t2.message
    check "sidebar message at 40x12: its start is shown, not its tail"
      (t3.message == "Sidebar needs at least 100 columns (now 40)" &&
       rowsTxt.any (·.startsWith "Sidebar needs"))
      s!"{rowsTxt}"
    -- a repainted cell also repaints its right neighbour (the old glyph's overhang)
    let old := (Screen.blank 10 1).putStr 0 0 "a●x" {}
    let new := (Screen.blank 10 1).putStr 0 0 "a x" {}
    let pr ← Stub.new 10 1
    let _ ← frame (Stub.backend pr) (some old) new
    let plog ← Stub.take pr
    check "repaint covers both neighbours of a changed cell"
      (plog.any (·.startsWith "run 0 0 \"a\"") && plog.any (·.startsWith "run 1 0 \" \"") &&
        plog.any (·.startsWith "run 2 0 \"x\"")) s!"{plog}"
    -- usability: Ctrl-F reopening on the last query selects it; typing replaces it
    let fs0 : State :=
      { docs := #[{ doc := { path := tmp / "f.lean" }, buf := Buffer.ofString "exact apply" }],
                         cols := 80, rows := 24, findLast := "exact" }
    let (fs1, _) := update fs0 (.key (.ctrl 'f') { ctrl := true })
    let (fs2, _) := update fs1 (.key (.char 'a') {})
    let (fs3, _) := update fs1 (.key .endKey {})
    let (fs4, _) := update fs3 (.key (.char 'X') {})
    check "find: reopened query is selected, typing replaces it"
      ((fs1.find?.map (·.selectAll)) == some true && (fs2.find?.map (·.query)) == some "a" &&
       (fs4.find?.map (·.query)) == some "exactX")
         s!"{fs2.find?.map (·.query)} {fs4.find?.map (·.query)}"
    -- usability: Enter on an untouched popup whose item is the typed word: newline
    let cb := (Buffer.ofString "Nat").setCursor ⟨0, 3⟩
    let cbase : State := { docs := #[{ doc := { path := tmp / "c.lean" }, buf := cb }], cols := 80,
                           rows := 24 }
    let cs0 : State := { cbase with
      completion? := CompletionState.make #[{ label := "Nat" }, { label := "Nat.succ" }] ⟨0, 0⟩ cb }
    let (ce, _) := update cs0 (.key .enter {})
    let (cd, _) := update cs0 (.key .down {})
    let (cd2, _) := update cd (.key .enter {})
    let (ct, _) := update cs0 (.key .tab {})
    check "completion: Enter on an exact match inserts a newline"
      (ce.buf.lines == #["Nat", ""] && ce.completion?.isNone) s!"{ce.buf.lines}"
    check "completion: Enter after Down accepts, Tab accepts"
      (cd2.buf.lines == #["Nat.succ"] && ct.buf.lines == #["Nat"])
        s!"{cd2.buf.lines} {ct.buf.lines}"

end MacKeysRegressions
