/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.App
import Ideil.Project.Config
import Ideil.Project.ScratchFile
import Ideil.Project.ThemeFile
import Ideil.Project.BlueprintCache
import Ideil.Project.Session
import Ideil.Project.Tree
import LeanTests.Support.Check
import Ideil.UI.Panel

/-!
# One settings directory for every per-user file

The rule of `Ideil/Project/ConfigDir.lean`: `IDEIL_HOME`, else `IDEIL_CONFIG`'s directory, else
`~/.config/ideil-cad`, with each file's own variable as an override. Checked per file through the
owners' `pathIn` functions, the blueprint cache through `BlueprintCache.dirFor`, and the theme
editor's Save, which with `IDEIL_THEME=off` must not write the real home's `theme.conf`. The
process-level check (a real run with `HOME` and `IDEIL_CONFIG` in two different folders) is
`tests/pty/test_settings_directory.py`. Run from `LeanTests/Gui.lean`'s `main`.
-/

namespace ConfigDirectory

open Ideil.Project Ideil.UI
open LeanTests.Support (Check)

/-- `p` as text, `none` for no path. -/
private def s (p : Option System.FilePath) : String := (p.map (·.toString)).getD "none"

private def dirTests (check : Check) : IO Unit := do
  let h := some "/h"
  check "settings dir: default ~/.config/ideil-cad"
    (s (ConfigDir.dirFor none none h) == "/h/.config/ideil-cad" &&
     s (ConfigDir.dirFor none none none) == "none" &&
     s (ConfigDir.dirFor (some "") (some "") h) == "/h/.config/ideil-cad") ""
  check "settings dir: IDEIL_CONFIG=<file> → its directory"
    (s (ConfigDir.dirFor none (some "/x/config") h) == "/x" &&
     s (ConfigDir.dirFor none (some "config") h) == "." &&
     s (ConfigDir.dirFor none (some "off") h) == "/h/.config/ideil-cad") ""
  check "settings dir: IDEIL_HOME wins over IDEIL_CONFIG; off is none"
    (s (ConfigDir.dirFor (some "/i") (some "/x/config") h) == "/i" &&
     s (ConfigDir.dirFor (some "off") (some "/x/config") h) == "none" &&
     s (ConfigDir.dirFor (some "off") none h) == "none") ""

private def fileTests (check : Check) : IO Unit := do
  let d := some ("/x" : System.FilePath)
  check "every file in the settings dir"
    (s (Config.pathIn none d) == "/x/config" &&
     s (ScratchFile.pathIn none d) == "/x/scratch" &&
     s (Session.dirIn none d) == "/x/sessions" &&
     s (ThemeFile.pathIn none d) == "/x/theme.conf" &&
     s (ThemeFile.pathIn (some "dark") d) == "/x/theme.conf" &&
     s (Tree.recentFileIn none d) == "/x/recent" &&
     Config.commandsPathFor "/x/config" == "/x/commands") ""
  check "each file's own variable still overrides or switches it off"
    (s (Config.pathIn (some "/c/cfg") d) == "/c/cfg" &&
     s (ScratchFile.pathIn (some "off") d) == "none" &&
     s (Session.dirIn (some "/s") d) == "/s" &&
     s (ThemeFile.pathIn (some "off") d) == "none" &&
     s (ThemeFile.pathIn (some "/t.conf") d) == "/t.conf" &&
     s (Tree.recentFileIn (some "") d) == "none") ""
  check "no settings dir (IDEIL_HOME=off): only explicit paths"
    (s (Config.pathIn none none) == "none" && s (ThemeFile.pathIn none none) == "none" &&
     s (Session.dirIn none none) == "none" && s (Tree.recentFileIn none none) == "none" &&
     s (ScratchFile.pathIn (some "/p") none) == "/p") ""
  check "the blueprint cache follows IDEIL_HOME"
    (s (BlueprintCache.dirFor none none (some "/h") none true (some "/i")) ==
        "/i/blueprint-cache" &&
     s (BlueprintCache.dirFor none none (some "/h") none true (some "off")) == "none" &&
     s (BlueprintCache.dirFor (some "/c") none (some "/h") none true (some "off")) == "/c" &&
     s (BlueprintCache.dirFor none (some "/x/config") (some "/h") none true (some "")) ==
        "/x/blueprint-cache") ""

private def themeSaveTests (check : Check) : IO Unit := do
  -- the test executable sets `ThemeFile.disabled`: the editor's Save has nowhere to write
  let (ok, f) ← ThemeFile.saveHome ThemeSpec.light
  check "theme editor Save writes nothing when the theme file is off"
    (!ok && f.isEmpty) s!"{ok} {f}"
  let (st, _) := ({} : State).themeSavedMsg false ""
  check "the status line says the theme was not saved"
    (st.message.startsWith "Theme not saved (no theme file") st.message

/-- Every check of this file, in order (called by `ideil-gui-test`). -/
def run (check : Check) : IO Unit := do
  dirTests check
  fileTests check
  themeSaveTests check

end ConfigDirectory
