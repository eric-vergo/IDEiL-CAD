/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# The identity of the app

The names under which this app meets macOS and the user's home folder: the name of the app and of
its bundle, the bundle identifier, the executable in the bundle, the folder name of its settings
and caches, and the line of its About texts. Every place that names the app, its bundle or a
folder of its own takes the name from here, so that this app and another build of IDEiL that is
installed on the same Mac never read, write or replace each other's files.

## Main definitions

* `Ideil.AppIdentity.name`: the name of the app (`CFBundleName`).
* `Ideil.AppIdentity.bundle`: the folder name of the app bundle.
* `Ideil.AppIdentity.bundleId`: the bundle identifier (`CFBundleIdentifier`). macOS keys the
  preferences domain, the saved window state, WebKit's data and the permissions of an app by it.
* `Ideil.AppIdentity.executable`: the executable in the bundle (`CFBundleExecutable`).
* `Ideil.AppIdentity.folder`: the name of the settings folder (`~/.config/<folder>`), of the cache
  folder (`~/Library/Caches/<folder>`) and the start of the recovery folder in the per-user
  temporary folder.
* `Ideil.AppIdentity.about`: what the app is, in the words of its About texts.

## Implementation notes

The scripts read these values from this file (`scripts/app_identity.py`, which reads each
literal by an exact pattern: every definition but `bundle` stays one line
`def <key> : String := "<text>"`). The bundle's own description, `mac/Info.plist`, and the
release's fixed key set (`scripts/release-data.py`, `INFO_PLIST`) hold the same name, identifier
and executable: `python3 -I scripts/app_identity.py check-source` checks that the three agree,
and `check-bundle` checks a built bundle. `LeanTests/AppIdentity.lean` pins the values and the
folders and bundle paths that the app derives from them. The names of the code (namespaces,
programs such as `ideil` and `ideil-gui`, `IDEIL_*` variables) are not part of the identity.
-/

namespace Ideil.AppIdentity

/-- The name of the app: the bundle's `CFBundleName` and `CFBundleDisplayName`. -/
def name : String := "IDEiL-CAD"

/-- The folder name of the app bundle: `name` with the extension `.app`. -/
def bundle : String := name ++ ".app"

/-- The bundle identifier, `CFBundleIdentifier`. -/
def bundleId : String := "io.github.eric-vergo.ideil-cad"

/-- The executable in the bundle, `Contents/MacOS/<executable>` (`CFBundleExecutable`). -/
def executable : String := "IDEiL"

/-- The folder name of the app's own files in the user's home folder: the settings folder
`~/.config/<folder>`, the cache folder `~/Library/Caches/<folder>` (`$XDG_CACHE_HOME/<folder>` on
other systems), and the recovery folder `<folder>-recover` in the per-user temporary folder. -/
def folder : String := "ideil-cad"

/-- What the app is, for its About texts. -/
def about : String := "IDEiL with a CAD workspace"

end Ideil.AppIdentity
