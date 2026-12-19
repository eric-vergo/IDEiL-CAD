/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "Reading IDEiL's Own Source" =>
%%%
tag := "own-source"
file := "Reading-IDEiLs-Own-Source"
htmlSplit := .never
%%%

IDEiL includes its own source code, and this manual links to it. Every module and every public
declaration in the {ref "api-reference"}[API Reference] has a *source* link. The link opens the
code that the entry documents. The code opens in the editor at the correct line. Three clicks take
you from a feature that you use to the code that shows how it works.

# From the Manual to the Code
%%%
tag := "own-source-links"
%%%

1. Select {menu}[Help ▸ Documentation]. IDEiL opens this manual in a tab
   ({ref "web-tabs"}[web tabs]).
2. Open the *API Reference*. It lists the modules of IDEiL layer by layer, bottom first, each with
   a one-line summary. The page of a module shows its docstring. Then it shows each public
   declaration with its signature and its docstring. For a structure or an inductive type, it
   also shows the fields or constructors. Names in signatures and in the *Architecture* chapters
   link to their entries.
3. Find the location above each declaration and below the title of each module. An example is
   `Ideil/Core/Buffer.lean:23`. Click the location. The file opens in an editor tab at that line.
   If the window is split, the file opens in the other editor group.

The file opens *read-only*. It is the code that this copy of IDEiL was built from. It is not a
project of yours, so you cannot change it by accident. The tab shows a lock. The hover of the lock
says "Read-only: IDEiL source". When the status bar is shown, it says `[read-only: IDEiL source]`.

You can copy from the file, search it with {kbd}[Cmd-F] and use its outline as in any other tab.
The Lean engine does not run on these tabs, as on every read-only tab. Thus they show no goals or
hovers.

Links open only when you click them. A page cannot open files by itself. A link can open only a
Lean, C or Objective-C file of the source of IDEiL. It cannot open anything else on your disk.

# Where the Source Comes From
%%%
tag := "own-source-where"
%%%

The source comes from one of these places:

* In the app, the source comes from `IDEiL-CAD.app/Contents/Resources/src`. This folder holds the
  Lean sources of the editor, the GUI shell and the programs, the build files, and the C and
  Objective-C shims. It is a few megabytes in size. Its `MANIFEST` lists every file with its
  SHA-256 hash. The first line of the `MANIFEST` is the {ref "this-build"}[build identity] of the
  app.
* If you run IDEiL from a checkout (a binary in `.lake/build/bin`), the source comes from that
  checkout.
* If {env}`IDEIL_SOURCE` is set, the source comes from that directory. `IDEIL_SOURCE=off` stops
  the links ({ref "environment"}[Environment Variables]).

In an ordinary web browser, the locations are plain text (`Ideil/Core/Buffer.lean:23`). A browser
cannot open the editor of IDEiL.
