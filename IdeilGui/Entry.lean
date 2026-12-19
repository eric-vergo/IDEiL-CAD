/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil
import Ideil.UI.EngineBridge
import Ideil.UI.Launch
import IdeilGui.Loop
import IdeilGui.Native
import IdeilGui.Script
import Ideil.Rt.TestHooks
import Ideil.UI.WebPolicy

/-!
# The `ideil-gui` executable

The editor in a native macOS window: `IdeilGui.Loop` over `IdeilGui.Native.backend`, wrapped by
`IdeilGui.Script` for scripted runs, with the same engine bridge hooks as the terminal `ideil`.
Engine and checker come from `IDEIL_ENGINE` and `IDEIL_CHECKER` (or `--engine`), as in the
terminal. The editor font comes from `IDEIL_GUI_FONT` (a `.ttf` or `.ttc`). With `--viewer <url>`,
it is instead the blueprint viewer of the terminal editor (`viewerMain`).

The process starts at the C trampoline of `c/ideil_gui_main.c`. This keeps the main thread for
Cocoa, and runs the `main` of the root on a second thread (`IdeilGui.Native`, "Threads"). Two
roots call `IdeilGui.Entry.main`:

* `IdeilGui/ProductMain.lean`: the product, `ideil-gui-product`, included as `IDEiL-CAD.app`;
* `IdeilGui/Main.lean`: the test build `ideil-gui`. It obeys the test hooks of
  `Ideil.Rt.TestHooks` (scripts, shots, a timed close). When a hook is set, the window title
  shows ` — test mode`.
-/

namespace IdeilGui.Entry

open Ideil.UI Ideil.Term IdeilGui

/-- The usage message, with the environment variables that `ideil-gui` reads. The root of the test
build adds the lines of its hooks (`extra`). -/
def usage (extra : String := "") : String :=
  s!"IDEiL {Ideil.version} (GUI)\nusage: ideil-gui \
     [--engine embedded|supervised|external|off] [folder] [file.lean...]\n\
     env: IDEIL_ENGINE, IDEIL_CHECKER, IDEIL_DEBOUNCE_MS, \
     IDEIL_EVAL_GUARD (warn|external|off, default warn), IDEIL_EMBEDDED_MAX_LINES (as for ideil), \
     IDEIL_GUI_FONT (.ttf/.ttc path, default Menlo), IDEIL_PX_CHROME=off (cell status bar), \
     IDEIL_CODICONS (icon font or off), IDEIL_LOGO (Welcome mark PNG or off), \
     IDEIL_GUI_SIZE (COLSxROWS, default 140x40),\n\
     IDEIL_GUI_STDERR=log (stderr to ideil-gui-stderr-<pid>.log in $TMPDIR, else the per-user \
     temporary folder; unset: stderr as inherited)\
     {if extra.isEmpty then "" else "\n" ++ extra}"

/-- `[--engine e] [<folder>] <path>...`: the requested engine and the paths, one tab for each path.
No path at all gives the Welcome tab (no usage message). The result is `none` for an unknown `--`
option. -/
def parseArgs : List String → Option (Option String × List String)
  | "--engine" :: e :: paths =>
    if paths.any (·.startsWith "--") then none else some (some e, paths)
  | paths => if paths.any (·.startsWith "--") then none else some (none, paths)

/-- `ideil-gui --viewer <url>`: the blueprint viewer of the terminal `ideil`. With `-`, the address
is the first line of the standard input, as the terminal starts it. There is no editor and no editor
window. There is one native window with the page, and a menu bar with Quit and Close. The window
is `webViewDetach` of tab 1, the same window that a detached web tab gets: `◀ ▶ ⟳ Lean`.

Its events go to stdout as `kind\tid\targ` lines (`jump` from a `lean:` link or the `Lean` button,
and `closed`). The terminal reads them (`Project.Viewer`). The viewer exits when its window closes.

The jump of a `lean:` link goes out only after a press in the page (`focus`), as in a web tab
(`Ideil.UI.WebGate`). It carries the page shown, and the page to which a navigation goes after it
(`jump\t1\t<link>\t<page>\t<next>`). The terminal decides if a link of those pages can act
(`Ideil.UI.WebSource`). A navigation of the page's own to an address that a web tab refuses
(`Ideil.UI.WebScheme.navOk`) loads the page again, at its report, its commit or its end, as in a
web tab. `Ideil.UI.RunWebTab.viewerStep` decides each event. -/
def viewerMain (url : String) : IO UInt32 := do
  Native.rlWvPump 0  -- NSApp, a regular app
  Native.rlMenuBuild #["IDEiL Viewer\tQuit IDEiL Viewer\t1q\tterminate:",
    "Window\tClose Window\t1w\tperformClose:", "Window\tMinimize\t1m\tperformMiniaturize:"]
  Native.rlWvDetach 1 "Blueprint" url
  let out ← IO.getStdout
  let mut st : Ideil.UI.RunWebTab.ViewerState := { page := url }
  repeat
    Native.rlWvPump 50
    let mut closed := false
    for l in ← Native.rlWvPoll do
      let (st', line?, reload?, ends) := Ideil.UI.RunWebTab.viewerStep st l (← IO.monoMsNow)
      st := st'
      if let some line := line? then
        out.putStrLn line
        out.flush
      if let some p := reload? then Native.rlWvLoad 1 p
      if ends then closed := true
    if closed then break
  return 0

/-- The entry point of the GUI. It reads the arguments and the environment as above. It starts the
engine bridge and the native backend (wrapped for scripted runs, in the test build). Then it calls
`IdeilGui.run`, and exits with its code (2 for bad arguments). `extraUsage` is the lines of
`--help` of the test build. -/
def main (args : List String) (extraUsage : String := "") : IO UInt32 := do
  let usage := usage extraUsage
  -- the build identity (`Ideil.versionLine`) and the usage text, on stdout
  if args == ["--version"] then IO.println s!"IDEiL {Ideil.versionLine}"; return 0
  if args == ["--help"] then IO.println usage; return 0
  -- this thread runs the editor's loop: it draws and answers input (`Ideil.Rt.Qos`)
  discard <| Ideil.Rt.Qos.setSelf .userInteractive
  -- the address on the standard input (`-`: never on the command line, `Project.Viewer.launch`)
  if let "--viewer" :: url :: _ := args then
    let url ← if url == "-" then
        pure ((← (← IO.getStdin).getLine).trimAscii.toString) else pure url
    IO.Process.exit (← viewerMain url).toUInt8
  launchTrace "main"  -- the launch's phases with IDEIL_GUI_TRACE=1
  Launch.cleanStale  -- per-process files of killed instances, a day old
  let some (engine?, args) := parseArgs args
    | IO.eprintln usage; return 2
  let (root?, paths) ← Launch.splitArgs args  -- the first existing folder is the root
  let path := paths.headD ""
  -- the same launch rules as the terminal (`Launch.chooseEngine`)
  let (name, startMsg) ← Launch.chooseEngine (← Launch.requested engine?) paths (gui := true)
  let checkerName := (← IO.getEnv "IDEIL_CHECKER").getD "con-leche"
  let some checker := Ideil.Kernel.Verify.Checker.parse? checkerName
    | IO.eprintln s!"unknown checker '{checkerName}'"; return 2
  let debounceMs := ((← IO.getEnv "IDEIL_DEBOUNCE_MS").bind String.toNat?).getD 200
  -- `off` keeps the bridge's build and blueprint parts (`offHooks`)
  let hooks ←
    if name == "off" then
    pure (EngineBridge.offHooks
      (← EngineBridge.new { debounceMs, checker, gui := true } path)) else
    match EngineKind.parse? name with
    | some kind =>
        pure (EngineBridge.hooks
          (← EngineBridge.new { kind, debounceMs, checker, gui := true } path))
    | none => IO.eprintln s!"unknown engine '{name}'\n{usage}"; return 2
  launchTrace "engine"
  let (cols, rows) := match ((← IO.getEnv "IDEIL_GUI_SIZE").getD "").splitOn "x" with
    | [c, r] => (c.toNat?.getD 140, r.toNat?.getD 40)
    | _ => (140, 40)  -- room for the sidebar (on by default in the GUI)
  -- a font path that is not a file falls back to Menlo and says so
  let fontEnv := (← IO.getEnv "IDEIL_GUI_FONT").getD ""
  let isFile ← if fontEnv.isEmpty then pure false else
    (do let e ← System.FilePath.pathExists fontEnv; let d ← System.FilePath.isDir fontEnv;
        pure (e && !d) : IO Bool)
  let (font, fontMsg) := Launch.guiFont fontEnv isFile
  if !fontMsg.isEmpty then IO.eprintln fontMsg
  let startMsg :=
    if fontMsg.isEmpty then startMsg else if startMsg.isEmpty then fontMsg else
    s!"{fontMsg} · {startMsg}"
  -- Scripted runs (`IdeilGui.Script`), the test build's hooks only (`Ideil.Rt.TestHooks`): steps,
  -- window PNGs, a timed close and its confirmation; nothing of it in the product.
  let shotMs ← Ideil.Rt.TestHooks.nat .guiShotMs 6000
  let b ←
    Script.wrap (Native.backend font ((← IO.getEnv "IDEIL_PX_CHROME") != some "off"))
      (← Script.fromEnv) (← Native.driver)
      ((← Ideil.Rt.TestHooks.get .guiShot).map (·, shotMs))
      (← Ideil.Rt.TestHooks.nat .guiQuitMs 0)
  -- an engine answer that changes the goals ends the loop's idle wait (`EngineBridge.startGoals`)
  EngineBridge.answerWake.set Native.rlWake
  -- a test build with a hook set says so in the window title
  let mark ← Ideil.Rt.TestHooks.titleMark
  let b := if mark.isEmpty then b else { b with setTitle := fun t => b.setTitle (t ++ mark) }
  -- every way out ends the process explicitly: dedicated tasks (the site servers' listeners,
  -- engine readers) would otherwise keep a returned `main` waiting for ever, without a word
  let code ← try
      IdeilGui.run b (paths.toArray.map System.FilePath.mk) hooks startMsg cols rows 10 20 root?
    catch e =>
      IO.eprintln s!"ideil-gui: stopped by an internal error: \
        {Ideil.Term.Screen.safeLines (toString e)}"
      pure 1
  -- after an orderly quit on a signal, the shell's conventional status 128 + signal
  let sig ← Ideil.Rt.Signal.pending
  Native.removeProcessFiles
  IO.Process.exit (if sig != 0 then 128 + sig else code).toUInt8

end IdeilGui.Entry
