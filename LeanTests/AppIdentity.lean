/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.AppIdentity
import Ideil.Project.AutoBlueprintCache
import Ideil.Project.BlueprintCache
import Ideil.Project.CacheDir
import Ideil.Project.ConfigDir
import Ideil.Project.Docs
import Ideil.Project.Library
import Ideil.Project.Recovery
import Ideil.Project.Viewer
import Ideil.UI.RunHelp
import LeanTests.Support.Check

/-!
# The app's own identity

`Ideil.AppIdentity` pinned: the app's name, its bundle's name and identifier, its executable, the
folder name of its settings and caches, and its About line; never the names of the installed IDEiL
(`IDEiL.app`, `io.github.eric-vergo.ideil`, `~/.config/ideil`). Each folder the app derives from
the identity (the settings folder, the cache folders, the recovery folder in the temporary folder)
and each app bundle it looks into (the manual, the Library's catalogue, the viewer's installed app)
is checked under the app's own name, and the bundle's description `mac/Info.plist` is read to hold
the same name, identifier and executable. The process-level check (a real run in an isolated home
that leaves files under the app's names only) is `tests/pty/test_app_identity.py`; a built bundle
is checked by `scripts/app_identity.py check-bundle`. Run from the stub suite
(`LeanTests/StubUnits.lean`).
-/

namespace LeanTests.AppIdentity

open Ideil.Project
open LeanTests.Support (Check)

/-- `p` as text, `none` for no path. -/
private def s (p : Option System.FilePath) : String := (p.map (·.toString)).getD "none"

/-- Whether the path `p` names a folder or bundle of the installed IDEiL: a component `ideil`,
`ideil-recover` or `IDEiL.app`. -/
private def otherApp (p : String) : Bool :=
  (p.splitOn "/").any (fun c => c == "ideil" || c == "ideil-recover" || c == "IDEiL.app")

/-- The string after `<key>k</key>` in a property list's text: the first `<string>` that follows. -/
private def plistString (text k : String) : Option String := do
  let after ← (text.splitOn s!"<key>{k}</key>")[1]?
  let rest ← (after.splitOn "<string>")[1]?
  (rest.splitOn "</string>")[0]?

private def valueTests (check : Check) : IO Unit := do
  check "identity: the app is IDEiL-CAD.app, io.github.eric-vergo.ideil-cad"
    (Ideil.AppIdentity.name == "IDEiL-CAD" && Ideil.AppIdentity.bundle == "IDEiL-CAD.app" &&
      Ideil.AppIdentity.bundleId == "io.github.eric-vergo.ideil-cad" &&
      Ideil.AppIdentity.executable == "IDEiL" && Ideil.AppIdentity.folder == "ideil-cad" &&
      Ideil.AppIdentity.about == "IDEiL with a CAD workspace") ""
  check "identity: never the installed IDEiL's bundle, identifier or folder"
    (Ideil.AppIdentity.bundle != "IDEiL.app" &&
      Ideil.AppIdentity.bundleId != "io.github.eric-vergo.ideil" &&
      Ideil.AppIdentity.folder != "ideil") ""

private def folderTests (check : Check) : IO Unit := do
  let h := some "/h"
  let mac := [s (ConfigDir.dirFor none none h), s (CacheDir.dirFor "host" none none h none true),
    s (BlueprintCache.dirFor none none h none true),
    s (AutoBlueprint.dirFor none none h none true), s (Library.dirFor none none h none true),
    (Recovery.tempDirIn "/t").toString]
  check "identity: the settings, cache and recovery folders are the app's own (macOS)"
    (mac == ["/h/.config/ideil-cad", "/h/Library/Caches/ideil-cad/host",
      "/h/Library/Caches/ideil-cad/blueprint", "/h/Library/Caches/ideil-cad/autobp",
      "/h/Library/Caches/ideil-cad/library", "/t/ideil-cad-recover"]) s!"{mac}"
  let xdg := [s (CacheDir.dirFor "host" none none h (some "/x") false),
    s (CacheDir.dirFor "host" none none h none false),
    s (BlueprintCache.dirFor none none h (some "/x") false),
    s (Library.dirFor none none h (some "/x") false)]
  check "identity: the cache folders are the app's own (XDG_CACHE_HOME, ~/.cache)"
    (xdg == ["/x/ideil-cad/host", "/h/.cache/ideil-cad/host", "/x/ideil-cad/blueprint",
      "/x/ideil-cad/library"]) s!"{xdg}"
  check "identity: no folder of the app is one of the installed IDEiL's"
    (!(mac ++ xdg).any otherApp) s!"{mac ++ xdg}"

private def bundleTests (check : Check) : IO Unit := do
  let docs := Docs.candidates "/B/dist/ideil" (some "/Users/u")
  let lib := Library.candidates "/B/dist/ideil"
  let named := (docs ++ lib).map (·.toString) |>.filter (fun p => (p.splitOn ".app/").length > 1)
  check "identity: the manual and the catalogue are read from IDEiL-CAD.app only"
    (!named.isEmpty && named.all (fun p => (p.splitOn "/IDEiL-CAD.app/").length > 1) &&
      !named.any otherApp) s!"{named}"
  let viewer := (Viewer.candidates (some "/B/dist/ideil")).map (·.toString)
  check "identity: the viewer is ideil-gui beside the program, else IDEiL-CAD.app in /Applications"
    (viewer == ["/B/dist/ideil-gui", "/Applications/IDEiL-CAD.app/Contents/MacOS/IDEiL"] &&
      !viewer.any otherApp) s!"{viewer}"
  check "identity: the About message names the app and what it is"
    (Ideil.UI.RunHelp.aboutMsg.startsWith "IDEiL-CAD, IDEiL with a CAD workspace · ")
    Ideil.UI.RunHelp.aboutMsg

private def plistTests (check : Check) : IO Unit := do
  let text ← IO.FS.readFile "mac/Info.plist"
  let got := ["CFBundleName", "CFBundleDisplayName", "CFBundleIdentifier", "CFBundleExecutable"].map
    (plistString text)
  check "identity: mac/Info.plist holds the app's name, identifier and executable"
    (got == [some Ideil.AppIdentity.name, some Ideil.AppIdentity.name,
      some Ideil.AppIdentity.bundleId, some Ideil.AppIdentity.executable]) s!"{got}"

/-- Every check of this file, in order (a unit of the stub suite). -/
def run (check : Check) : IO Unit := do
  valueTests check
  folderTests check
  bundleTests check
  plistTests check

end LeanTests.AppIdentity
