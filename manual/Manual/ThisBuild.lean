/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "This Build" =>
%%%
tag := "this-build"
htmlSplit := .never
%%%

This manual belongs to this build of IDEiL:

{buildIdentity}

One line names the build. The same line is in each place that belongs to the build. Thus you can
always match the app, its manual and its source to each other:

* `IDEiL --version` (the executable of the app, `IDEiL-CAD.app/Contents/MacOS/IDEiL`),
  `ideil-engine --version` next to it, and `ideil --version` of the terminal editor built with the
  app
* the About panel ({menu}[IDEiL ▸ About IDEiL]) and the key `IDEiLBuildIdentity` of the
  `Info.plist` of the app
* the foot of each page of this manual, including each page of Proved Properties
* the first line of `Contents/Resources/src/MANIFEST`, the list of the source files that the app
  includes ({ref "own-source"}[Reading IDEiL's Own Source]).

The line is `<version> (commit <c>, source <s>, inputs <i>, Lean <l>, <date>)`:

* *version*: the version number of IDEiL.
* *commit*: the first twelve digits of the git commit that the app was built from. If files of that
  commit were changed, `-dirty` follows.
* *source*: the first twelve digits of the SHA-256 hash of the source manifest. Thus two builds
  with the same *source* were made from exactly the same files, committed or not.
* *inputs*: the first twelve digits of the SHA-256 hash of `Contents/Resources/BUILD-INPUTS.json`.
  This file records all that went into the build other than the source. These are the product or the
  test build, the Lean toolchain and the vendored libraries. They are also the compilers, the SDK
  and the build settings. The `components` field tells you if the build includes the manual,
  the books and the blueprint generator. Verify This Build compares those settings with the
  files in the app. Input records in format `ideil-build-inputs/1` can omit this field. In that
  case, the check still compares the files with the output record.
* *Lean*: the Lean toolchain that the app was built with (and needs in `~/.elan`).
* *date*: the day on which the app was assembled (UTC).

The published copy of this manual (`https://eric-vergo.github.io/IDEiL-CAD/`) carries the same line
without *inputs*, because no app was assembled. Its *date* is the day of the commit, and its
*Source* links go to that commit. A build that was not made into an app or published (a binary run
from a checkout) says *development build, not stamped* instead.

The identity goes into the copies of the programs in the app when the app is
assembled, never into the build itself. Thus a build from the same sources always gives the same
programs.

`Contents/Resources/BUILD-OUTPUTS.json` records the hash of each file of the app. For the programs,
the hash leaves out their signature and identity, so a rebuild from the same inputs gives the same
hashes. The app checks itself against this file: {ref "verify-this-build"}[Verify This Build].

If the app was built from a clean checkout, the *Source* links of this manual go to the commit named
above, in the source repository. A build with uncommitted changes links the `main` branch, as a
manual built outside the app does.

# Verify This Build
%%%
tag := "verify-this-build"
%%%

{menu}[Help ▸ Verify This Build] ({cmd}[Help: Verify This Build]) is in the app and in the terminal
editor. It checks the app that you run against the two records that were written into it when it was
assembled. It shows the result in a dialog. It reads only the app (and the terminal editor next to
it).

It needs no network and no settings folder. The check runs next to the editor. The dialog shows how
many files and megabytes it read, and {kbd}[Esc] or *Cancel* stops it. An app with the Language
Reference and the manual (about 2,200 files and 900 MB with the terminal editor) takes one or two
seconds.

The report has one line for each group of files. Each line says *matches*, *differs* or *absent*.
Under a group that differs, the report gives the first file that differs. It also gives what is
wrong with that file (*changed*, *missing from the app*, *not in BUILD-OUTPUTS.json*, *a symbolic
link (not followed)*):

* *Source*: the source that the app includes (`Contents/Resources/src`). The hash of its list,
  `src/MANIFEST`, is the hash that `BUILD-INPUTS.json` records and the *source* of the identity.
  Each file that the list names has its recorded hash and size.
* *Build record*: the hash of `BUILD-INPUTS.json` is the hash that `BUILD-OUTPUTS.json` records and
  the *inputs* of the identity. The line tells if it is the product or the test build, and gives
  its commit.
* *Programs*: the programs and libraries of the app. The check hashes each with its signature cut
  off and its identity reset. Thus a program that is signed or stamped again still matches.
* *Other files*: all other files in the app (the fonts, the icons, the licenses, the Lean Language
  Reference).
* *Manual*: the pages of this manual, recorded as one hash of all of them. Thus the report finds a
  changed page, but it does not give its name.
* *Terminal editor*: `ideil` next to the app, when it is there. *absent* is not a difference,
  because an app copied without it is still complete. The check hashes it like the programs. It also
  checks three things that the normalization leaves out. Its identity slot holds exactly the
  identity of the app. Nothing follows its code signature. `codesign --verify --strict` accepts it.
  The line then shows `ideil beside the app, its signature valid`. The check reads the program files
  only. The three links beside the terminal editor are checked when the bundle is built.
* *Signature*: `codesign --verify --deep --strict` accepts the app.

The Lean toolchain is not part of the app. The worker of the engine runs on the runtime libraries
of the toolchain itself. Each time the engine starts, it checks these libraries against the hashes
recorded when IDEiL was built ({ref "arch-engine-shared-runtime"}[The Shared-Runtime Worker]). The
last lines of the report tell you this.

The report gives in its own words what a match proves: "It finds damage and any change made
without signing again; the signature is ad hoc, so someone who can change the app and sign it again
can make it match." A match says that the app is the one that the records describe, and that
nothing was damaged or changed without a new signature. It does not say who built the app, because
an ad hoc signature names no signer.

On a Mac without `codesign`, a group cannot be checked. The verdict then says "matches in what was
checked; not checked here:" with the name of the group, and the message line says "1 not checked,
the rest matches". The report says a plain "matches" only when it checked each group.

In the app, the dialog keeps the table of the groups in columns and scrolls when the report is
longer than the window. `ideil --verify-build` prints the same report and exits with 0 when the app
matches, 1 otherwise. The terminal editor checks the app next to it, or the app that you name:
`ideil --verify-build /Applications/IDEiL-CAD.app`. The path can be `IDEiL-CAD.app/`,
`IDEiL-CAD.app/.`, `.` in the app, or a symbolic link to the app. The app checked is its real
path, named on the `App:` line of the report. The terminal editor is looked for next to it.

The terminal editor prints each character of the report as it shows it (control characters as their
pictures). Thus a file name in the app cannot move the cursor or change the title of the terminal. A
failure during the read shows as "This build could not be verified: <reason>" with exit status 1,
and in the same way in the dialog. An example of such a failure is a folder that cannot be listed.
The check reads the records as untrusted input:

* It reports a damaged record as damaged, with the rule that it breaks.
* It refuses a path in a record that goes out of the app.
* It follows no symbolic link in the app.

From a checkout, `python3 -I scripts/build-manifest.py check IDEiL-CAD.app` (the script that writes
the records) checks an app in the same way, with the three checks of the terminal editor.
`bash scripts/identity.sh verify IDEiL-CAD.app/Contents/Resources/src` checks only the included
source.
`bash tests/build/rebuild-compare.sh` builds each included program from the same commit in a second
folder, under a scratch home. This includes the library of the generator, `libideil_vbp.dylib`
(`--no-generator` leaves it out). The script compares them with the build of the checkout itself,
after the same normalization. Thus it shows that the builds do not depend on the folder or the
account that they were made in.
