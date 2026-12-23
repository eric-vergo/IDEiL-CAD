/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "What IDEiL's Marks Mean and Do Not Mean" =>
%%%
tag := "marks"
htmlSplit := .never
%%%

IDEiL shows marks such as a check mark in the editor or a green node on a blueprint site. The word
*proved* on the front page of a project is also a mark. Each of these marks reports something that a
program examined.

None of them says that a theorem of a paper is proved. This page tells you what each mark reports
and what it accepts on trust. It also tells you what no tool in IDEiL checks. The generated sites
link to this page from *What this means*.

The short version:

* A Lean check establishes a *Lean statement*: a term in the language of Lean.
* A person decides if that statement says the same as a paper, a docstring or a blueprint. The
  person reads the two texts to decide. No tool compares them, and no mark in IDEiL depends on
  this decision.
* Each mark is about one build: one Lean version and one set of dependency revisions.

# Seven Things That Are Not the Same
%%%
tag := "marks-kinds"
%%%

:::table +header
* * What
  * Established by
  * Takes on trust
* * No errors
  * The elaborator of Lean reported no error for the text as it is.
  * The elaborator and each program that the file runs during its elaboration. A `sorry` is a
    warning, not an error.
* * Lean's kernel while the file is elaborated
  * The kernel type-checks each declaration that it gets during the elaboration of the file. The
    kernel is always on. IDEiL shows nothing of its own for this check, no mark and no status
    item, because IDEiL does not know which declarations the kernel saw.
  * The kernel and the process that it runs in. The code of the file itself, which can keep a
    declaration from the kernel. The compiled files of each import, which Lean loads and does not
    check again.
* * Accepted by a second checker
  * IDEiL exports the declarations of the file, with all that they use. con-leche checks the export
    (`check: con-leche ✓`). con-leche is a checker of the Lean toolchain, written in Lean. This
    re-check runs after each save. It also runs one time after a file opens or after its engine
    starts again. Each time, the tab must be shown and its changes saved. The re-check
    examines only a check of the saved text from the start of the file that uses no result of an
    earlier check. After an edit, the engine checks the file again only from the first change. A
    command before the change that reads the whole file can keep an earlier result. Thus, after a
    save, the engine checks the whole saved text again, next to its usual check. The usual check
    continues to show the goals and the marks while you type. Until the re-check ends, the tab
    shows `K⟳`, not `✓✓`. A later save stops a re-check that is not complete, and starts a new one.
    The re-check is an acceptance only when con-leche says that it accepted each declaration that
    IDEiL wrote into the export.
  * The exporter, which runs in the engine. The build of con-leche: its compiler, its runtime and
    its arithmetic library, which its own theorem does not cover. On a generated site, the
    checkers are the `con-leche` and the `con-ron` of the toolchain of the project. These are the
    programs found in the elan folder that the environment names. IDEiL does not compare them with
    a recorded hash, as it does for the checker of the editor.

    The generator exports the declarations of the nodes of the site and the judged theorems. The
    export includes all that they use, in the project, in its dependencies and in the library of
    Lean itself. Each checker checks the export
    from its own built-in prelude during the generation of the site. The two checkers accept on
    trust the export, which the generator writes.
* * No `sorry`
  * `sorryAx` is not one of the axioms that the declaration depends on.
  * The compiled files, as above.
* * Which axioms
  * The list that Lean reports (`#print axioms`).
  * The compiled files, as above.
* * Same Lean statement as a challenge
  * The theorem of the solution and the definitions that it uses are the same terms as those of
    the challenge.
  * For the headline of a site: the compiled files of the build that the site was generated from.
* * The Lean statement says what the paper says
  * Only a reader.
  * Nothing here.
:::

Each row is weaker than it sounds in one way:

* A declaration without errors can use `sorry`.
* A kernel checks only what it gets. A file can set the kernel to off for a declaration
  (`set_option debug.skipKernelTC true`). The second checker finds this, but the kernel does not.
* The second checker accepts on trust the export that it gets.
* Lean reads an axiom list from compiled files.
* It is possible that a statement that is proved is not the statement that you think it is.

# Axioms
%%%
tag := "marks-axioms"
%%%

IDEiL and the sites put the axioms that a declaration depends on into four kinds:

: The standard three

  `propext`, `Classical.choice` and `Quot.sound`: the axioms that ordinary mathematics in Lean
  uses.

: `sorryAx`

  A `sorry` in the declaration or in something that it uses. The proof is not complete.

: The result of compiled code

  `native_decide` and `bv_decide` compile a computation and run it. Then they add an axiom that
  states its result, with the name `<declaration>._native.<tactic>.ax_<n>`. The proof then also
  trusts the compiler of Lean and the code that ran. (Lean 4.34 and earlier used the axioms
  `Lean.ofReduceBool` and `Lean.trustCompiler` for this. Lean 4.35 and 4.36 do not have them.)

: Any other axiom

  For example, an axiom that the project declares. All that is proved from it is true only if the
  axiom is true.

IDEiL never hides an axiom outside the standard three behind a check mark. On a site, the node gets
a warning mark that names the axiom, and the headline does not say *proved*.

# In the Editor
%%%
tag := "marks-editor"
%%%

:::table +header
* * You see
  * It means
  * It does not mean
* * `idle` after the engine's name
  * The running engine says that it finished the file as it is now. The imports are as they were
    built when IDEiL last asked the engine. (The list after this table tells how long IDEiL can
    miss a change outside IDEiL.)
  * That the file has no errors.
* * `–` (a dim dash) beside a theorem
  * The elaborator of Lean finished its proof without errors or `sorry`.
  * That con-leche accepted it. A file can keep a declaration from the kernel of Lean. The dash is
    not a tick.
* * `✓✓` beside a theorem or a definition
  * A second checker accepted it in this version, with all that it uses. This is the re-check,
    which runs after each save and once after an open or engine restart. An error elsewhere in
    the file leaves the tab marked with its errors. An independent declaration can still earn
    this tick. This is the only tick. IDEiL shows it only while the
    engine says that it finished this text. Where the gutter is narrow, IDEiL draws it as a single
    tick. A definition without problems that no second checker examined has no mark. Each
    constant that the declaration introduced went into the export. A declaration with a constant
    that did not go into the export has `∅` instead.
  * Anything about what its statement means, or about what it defines.
* * `exact, not proved` beside a value from `#cad`
  * The closed form comes from the exact arithmetic of leancad. IDEiL checked the recipe
    against the term and confirmed the measurement in a separate program. A constructor
    index generated by Lean for a type in this file can keep this label. With words before it,
    such as "from the last check" or "Dimensions was rebuilt since this file was checked", the
    value is from an earlier check. The file gets its new value when it is in front.
  * That a proof checks the measurement. A decimal is always approximate. The label is a statement
    about the output of `#cad` itself. A file, or a module that it imports, can run code of its own
    while Lean reads it. Such code can replace `#cad` or print the same words. No label can show
    that. Trust a folder only when you trust its authors.
* * `guaranteed` beside a volume such as `12.5664 ± 0.0005`
  * Guaranteed means that Lean has checked a proof that the volume of the recipe, as it is written
    down, lies in the printed interval whenever this program gives one; it still rests on Lean
    itself, on the compiler and libraries that turned the program into machine code, on the few
    lines that write and carry the numbers, and on the machine that ran it. The recipe is the list
    of shapes and operations that the term stands for. IDEiL checked it against the term. Parts
    without an exact volume have this number too.
  * That the recipe is the part that you mean. After `guaranteed` you can read "for a recipe marked
    rounded", "for a recipe marked approximate" or "for a recipe that can hold rounded numbers".
    Then an angle or a surface in the recipe is, or can be, a number near the true one, and the
    interval is for the recipe with that number. The area and the exact value never have this word.
* * `computed bounds, not proved` beside the volume of a loft
  * The volume of the loft lies in the interval by a calculation of leancad, which IDEiL ran in a
    separate program.
  * That a proof checks that calculation.
* * `computed bounds, not confirmed` beside a volume
  * The same calculation gave the interval, but nothing confirmed the recipe or the program, as in
    stock Lean.
  * That the interval holds the volume of your term.
* * `approximate` beside the measurement of a solid
  * Read the warning at the term or at the part that caused it. An ordinary import in
    stock Lean has no confirmation. A definition whose name the command saw exported
    can keep this weaker label until the engine process restarts. Some forms always get this label,
    although Lean gives them an exact value. One is a comparison of an enumeration that another
    module of your project declares, for example `==` from `deriving BEq`: declare the enumeration
    in the same file to keep the exact label. Another is a loop through an iterator of Lean's
    library, such as a `for` loop over a range written `a...<b`: write the range as `[a:b]`. A
    third is an angle from `degrees` inside a definition: it gets the weaker label at every angle,
    because `degrees` rounds most of them. Written in the term after `#cad` itself, an angle whose
    cosine and sine leancad has exactly keeps the exact label.
  * That the displayed decimal has a certified error bound. A refusal or a contradiction
    with the bounds gives an error and no value.
* * A theorem under "Theorems linked to this solid" in a `#cad` message
  * Its statement mentions the solid. The link check ignores an equality of the solid with
    itself. Read the statement. If it is longer than 256 characters, the message shows the
    first 256 and says so. See the mark beside the theorem for the result of the re-check.
  * That the theorem proves the volume, the area or any other value that `#cad` shows.
* * `∅` (dim) beside a declaration
  * con-leche accepted what the re-check gave it of this version. But this declaration holds
    something that con-leche never sees. This is one of these items: an `unsafe` declaration, the
    body of a `partial` definition, or an `example`. It can also be a declaration that Lean
    elaborated but whose constant Lean did not keep (a `recall`). Or it can be a command for which
    Lean kept no record of what it elaborated. The `example`
    can also be under `#guard_msgs in` or come from a macro. Then `∅` is at the command that made
    it.

    A press says *not judged by con-leche: an `unsafe` declaration is not in the export, so
    only Lean's own kernel can have checked it*. It says the same for the body of a `partial`
    definition, an `example` and a declaration whose constant Lean did not keep. For a command that
    con-leche did not see, it says *Lean kept no record of what this command elaborated*.
  * That a second checker checked it, or that it is wrong. It is not a tick.
* * `?` beside a declaration
  * It uses `sorry`, itself or through something that it uses.
  * That it is wrong.
* * `check: con-leche ✓ 3066`
  * The checker accepted the declarations of the file and what they use: 3066 declarations.
  * That the checker checked the imports that it did not need.
* * `check: partly judged: con-leche accepted 4, 2 not judged`
  * The checker accepted the declarations of the file that it got, and what they use. These are 4
    declarations of the file, in full. 2 items of the file are not in the export (`unsafe`
    declarations, bodies of `partial` definitions, `example`s).
  * That a second checker checked the whole file. There is no tick.
* * `check: skipped: the file uses sorry`
  * The checker declined the file because it uses a hole. No separate acceptance is on record.
    When Lean inserted a placeholder after an error, the reason is `error recovery`. A file can
    contain both kinds of placeholder.
  * That the proofs without `sorry` in the file are wrong.
* * `check: partial · 1 declaration accepted · file declined (sorry)`
  * The checker declined the file but accepted a separate export of a declaration together
    with its dependencies. Only declarations covered by that acceptance can get a double tick.
  * That the whole file passed, or that the checker accepted the hole or anything that uses it.
* * `check: no answer: fuel exhausted: whnfCore`, `K-` on a tab
  * con-leche gave no answer. Here its fuel ran out on a proof (a deep `decide +kernel`
    computation) that the kernel of Lean accepted. IDEiL also shows this for a declined file (an
    axiom that con-leche does not accept) and for a run that ended without a verdict.
  * That the file is wrong. The file is not accepted and not rejected.
* * *Goals accomplished*
  * No goals stay at this point of the proof, as the elaborator of Lean sees it.
  * That the declaration of the theorem is complete.
* * `–` (a dim dash) on a tab
  * The elaborator of Lean reported no errors or warnings for the text of the tab as it is now.
    The imports are as they were built when IDEiL last asked the engine of the file.
    ({ref "files"}[Files, Tabs and Editor Groups] lists the states of a tab.)
  * That con-leche accepted this version. An unsaved file, and a file checked with the re-check
    set to off, never get more than this. It is not a tick.
* * `✓✓` on a tab
  * No errors or warnings, the file is saved, and a second checker accepted this same version
    (the re-check). Only the tab in which you work can show it. This is the tab in front of the
    editor group that has the focus. IDEiL reads the engine of this tab all the time.
  * Anything about a different tab, an earlier text, or imports that were edited but not built
    again. (Lean itself still uses the built imports.) A file never shows it if it has an item that
    the re-check never sees. Such items are an `unsafe` declaration, the body of a `partial`
    definition, or an `example` wherever Lean elaborated it. The exception is an `example` that the
    code of a command elaborates, after which that code removes the record of Lean about it (Known
    Limits).
* * `K∅` (dim) on a tab, or a closed eye in the GUI
  * No errors or warnings, and the file is saved. con-leche accepted the declarations of this same
    version that it got. The file holds items that con-leche never sees. The hover says *con-leche
    accepted N declarations of this saved version; M items were not judged (…): not in the
    export, so only Lean's own kernel can have checked them*. It names the first three items.
    If the file contains only `example : 1 = 1 := rfl`, there is no constant to check.
    The tab then shows a dash (`–`).
  * That a second checker checked the file as a whole. It is not a tick.
* * `·` (a dim dot) on a tab
  * The tab is not in front, and it had no errors or warnings when it was last in front. It says
    only that. If the tab showed `✓✓`, `–`, `K⟳` or `K-`, it now shows only this one mark in the dim
    color. The reason is that nothing confirms a file while you do not look at it. The warning color
    of `K-` (the re-check gave no verdict) also goes, with its claim of a clean check. It comes back
    when the tab is shown.

    A rejection by the re-check (`K✗`), errors and warnings stay on a
    hidden tab. `?`, `Δ`, `⊘` and `L?` also stay. The dot is immediately after the name. The
    larger dot of an unsaved tab is at the right edge of the tab, at the position of its close
    button. When you show the tab, IDEiL asks its engine again before it draws a tick. If nothing
    changed, the tick comes back immediately, without a new check of the file.
  * That the file is checked now, or that a second checker accepted it. A hidden tab never shows a
    tick. IDEiL still shows the errors and warnings of a hidden tab as counts.
* * `·` on the tab in front, `[not confirmed: …]` after the engine's name
  * The engine finished the file without errors or warnings. But IDEiL cannot watch each input of
    that check, so IDEiL cannot tell you that the check is current. IDEiL watches the built files
    that the import read, the libraries that the engine loaded, and the settings of the project.
    The hover of the tab and the engine item give the reason. These are the causes:
    - The engine did not read the header of the file.
    - The engine listed no imports for a check that it finished.
    - A library of the project changed after the engine loaded it.
    - The engine cannot find the built file of an import.
    - A settings file of the project is larger than 1 MiB, or all of them are larger than 8 MiB.
    - IDEiL cannot read a settings file. The file is a symbolic link, a directory or a different
      kind of file, or you have no permission to read it.
    - The project has more than 64 package folders.

    The engine item is in the warning color. The check item shows `- (not confirmed)` where it
    usually holds a tick. IDEiL shows errors and warnings, but no dash and no tick beside a
    declaration.
  * That the file is wrong. IDEiL does not know if a change made the check old.
* * `⟳` on a tab
  * On the tab that you look at: Lean checks its file now. Or the check ended, and IDEiL still
    confirms what the check depends on (its imports, the answer of Lake). On all other tabs: the
    engine itself says that it checks the file, and IDEiL read this in the last second.
  * That anything is wrong, or that IDEiL checks a hidden file while you wait. A hidden tab whose
    check ended without a read says `?` or `Δ`, never `⟳`.
* * `Δ` on a tab
  * Its text changed after its last check, while it was not shown. IDEiL checks it when the tab is
    shown.
  * That it has a problem.
* * `?` on a tab
  * No running engine supports what the tab showed. IDEiL checks it again when the tab is shown.
    These are examples of the cause:
    - An import was built again.
    - The `lean-toolchain` or the lakefile of the project changed.
    - Its engine ended, does not answer, or started again automatically.
    - Its second check was not complete when you left the tab.
    - IDEiL keeps no engine for it (as after a rename).
    - The same file is open in a different tab.
  * That it has a problem.
* * `[no project settings]` after the engine's name, `L?` on a tab (a question mark in the
    window)
  * Lake gave no answer for the file. An import is not built, or the lookup of Lake failed, was
    longer than its limit or was stopped. Thus the engine elaborated the file without the options
    that the project sets, and against the built files that it found. IDEiL shows the errors found
    in this way as errors. It shows nothing else: no dash and no tick on the tab or beside a
    declaration. The check item shows `- (no project settings)` where it usually holds a tick. The
    hover of the tab gives the reason of Lake. {cmd}[Lean: Restart Engine] asks Lake again. A build
    that IDEiL ran also asks Lake again automatically.
  * That the file is wrong, or that it is correct. With the options of the project itself, it is
    possible that Lean accepts what it refused here and refuses what it accepted here.
* * `⟳ [awaiting Lake]` after the engine's name
  * The engine of the file started immediately with the settings that Lake gave before, for this
    file or for a different file of the project, and it finished. The answer of Lake for the state
    of now did not arrive yet. For example, an import can be edited and not built since then. Until
    the answer arrives, IDEiL shows the file as a file in the check. The tab says `⟳`. The errors
    that the engine found are in the list of problems. IDEiL shows no dash and no tick on the tab,
    beside a declaration or in the check item. If the answer is different, the engine starts again
    with it.

    While the lookup of Lake itself
    runs, the engine is not started yet (as after a change of the settings of the project). The tab
    then says `⟳`, and nothing positive is beside a declaration, whatever the tab showed on its
    last visit.
  * That anything is wrong. It continues only for the time of one Lake lookup.
* * `[leancad computing]` after the engine's name
  * Lean finished the file, but leancad still computes a solid in the process of the engine. The
    command of the solid waited for its limit (`cad.timeout`, 30 seconds if you do not set it, and
    at most 15 seconds before a first message) and gave a warning. The number then appears by itself
    when the computation is complete: you do not have to type or save. Or you deleted the command.
    In the supervised engine, {cmd}[Lean: Restart Engine] ends the computation, and IDEiL ends it
    when the file no longer has the command. In the embedded engine, the computation goes on until
    it is complete or until you quit the editor.
  * That a mark in the file is wrong or can change. It is a word about the work of the machine.
* * *Printed statements match* in the Comparator audit
  * The two open files declare the same names with the same printed types, without `sorry` or an
    extra axiom ({ref "comparator"}[The Comparator Audit]).
  * That the terms are the same. Two different terms can print the same. It is an aid for drafts.
* * *matches* in Verify This Build
  * The files of this copy of IDEiL are the ones that its build manifests list.
  * Anything about a Lean project.
:::

A re-check is about the saved file. With unsaved edits, the label shows `check: - (unsaved)`. The
label keeps its `✓` only while the double tick of the tab can show for the same reason.

After an Undo back to the saved text, it shows `check: - (text changed)` until the next save. While
the engine checks the file again or is stopped, it shows `check: - (not confirmed)`. The tick beside
a declaration obeys the same rule. It goes away while Lean checks the file again, while a re-check
runs, and when the file has unsaved edits.

A mark is the word of an engine that still serves the tab. No tab keeps a mark of its own. Each
time IDEiL draws a mark, it takes the mark from what the engine of the file of the tab says at that
time. That statement must be about that tab and about the exact lines that the engine got.

IDEiL draws a positive mark (the tick, the dash) only for the tab in which you work. IDEiL reads the
engine of this tab all the time. In a split window, this is the tab in front of the group that has
the focus. The tab shown in the other group shows `·` and no marks of that kind beside its
declarations.

Beside a declaration, such a mark also needs a confirmation from the engine of a finished check
after the tab was shown. This rule starts when you show a tab, restart its engine or stop the trust
of its folder. Until the engine confirms again, the gutter shows only what was found wrong and the
declarations that Lean still elaborates. It never shows a tick or a dash from the previous visit.
While Lean checks again a file that you edited, the dash beside a declaration above the edit
stays. The engine confirmed this visit, and the text up to that declaration did not change.

When that engine goes away or holds something else, the mark goes with it:

* You can rename the file or the folder of a tab in the Explorer. The tab then says `?` until it
  is shown and checked with its new name.
* After {cmd}[Workspace: Manage Trust…] and *Stop Trusting*, each Lean tab of the folder shows
  `⊘`, the hidden ones also.
* IDEiL can replace the worker of a file, because the worker became too large or did not stop. Then
  nothing that the previous worker said counts for the new worker. The tab shows `⟳`, and the ticks
  go away until the new worker checks the file and the second checker accepts it again.

IDEiL shows the dim dash beside a declaration only while an engine checks the file or after it
checked the file. It does not show the dash while the engine of the file is stopped, while the tab
says `?`, or while the folder is restricted.

Some things change and nothing tells IDEiL. IDEiL finds them when it asks. Until it asks, a mark is
the mark from before.

* *The tabs that are not in front* show no tick. Thus nothing below can leave a wrong tick on them.
  IDEiL reads their engines one time each second. A hidden tab whose worker ended changes from `·`
  to `?` in about a second in the terminal UI.

  In the window, it can take half a second more. The window draws a mark that changed, with nothing
  typed or moved, at most two times each second. IDEiL asks their engines about their imports only
  when a build that IDEiL ran ends. IDEiL finds all other changes when the tab is shown.
* *A worker that no longer answers but does not end* (it is stopped, or it hangs), after it
  finished the file that you look at. IDEiL finds this when it next asks about the imports and gets
  no answer for a second and a half. This occurs in about three and a half seconds. For a file whose
  first part of imports is large (below), it occurs in at most 31.5 seconds. The tab says `?`
  and "its engine does not answer". The engine item shows `○ (not answering)`, and the dashes
  beside its declarations go away.

  This worker does not hold up the file that is shown next, or
  the second check of that file. If a re-check is out with that worker, IDEiL stops the re-check
  when a different tab asks for one. The re-check runs again when its own tab is shown. A worker
  that no longer answers while it still checks the file shows as a worker that checks.

  If the worker stopped while its tab was not in front, nothing finds it until the tab is shown. A
  re-check of a different tab can then wait for it, for its 30 s limit, and up to ten minutes for
  a large export. To end the wait, run {cmd}[Lean: Restart Engine] on that tab, or close the tab.
* *The settings of the project*: `lean-toolchain`, the lakefile and `lake-manifest.json`. These are
  the files of the project and of each package of it on disk. Such a package can be a package that
  the project names by path, or a package cloned under `.lake/packages`. The file
  `.lake/package-overrides.json` of the project, which gives a package another folder, is one of
  the settings too. IDEiL finds a change in two seconds. It then checks the file that you look at
  again automatically, and it reads the settings of the project again. Each other tab of the
  project says `?` until you show it. This is also true when the change does not change the result
  of that file.
* *An import built again outside IDEiL*: IDEiL examines the imports of the file that you look at
  in two parts. The first part holds the modules of your project and of its dependencies outside
  `.lake/packages`. The second part holds the packages under `.lake/packages`, for example Mathlib.
  IDEiL measures how long each examination of a part takes. It keeps the shortest time of the last
  four examinations of that part. Before the next examination of the part, IDEiL waits 100 times
  that time. It waits at least two seconds and at most 30 seconds. Thus one slow examination does
  not make the wait longer. When you look at a different file, IDEiL measures again from the
  start. Thus the slow examinations of a large file do not make the wait of a small file longer.

  While the wait is shorter than 30 seconds, the examinations of each part use about 1 % of one
  processor core. Two cases use more. After each of the first four examinations of a file that you
  look at, IDEiL waits only two seconds. When the examinations take different times, IDEiL uses
  the shortest time, so they use more by the difference.

  At 30 seconds, IDEiL examines a part more frequently than the 1 % permits. Then the examinations
  of that part use the time of one examination in each 30 seconds. An examination of 1.5 seconds
  uses 5 % of one core, and a longer examination uses more. When one examination takes more than
  30 seconds, IDEiL starts the next examination when it ends.

  In most projects, the first part is small, and IDEiL examines it every two seconds. Thus IDEiL
  finds a module of your project that `lake build` built again in at most two seconds and one
  examination. The first part is large when you open a Mathlib file in the Mathlib project itself.
  Then all 45,600 files of Mathlib are in the first part. IDEiL then waits as long for the first
  part as for the packages.

  The wait for a part is 100 times the shortest of its last four examinations, plus one
  examination. For example, one examination of the packages of a file that imports all of Mathlib
  took 146 to 186 ms. This occurred on a machine with 24 cores at a load average of 6 to 12. IDEiL
  then found a changed package in 15 to 19 seconds and one examination. On a busier machine, an
  examination takes longer, and the wait grows with it, to at most 30 seconds.

  IDEiL examines both parts at once when its window comes back to the front and when you save a
  file. It also does this when a build that IDEiL ran ends, and when `lake-manifest.json` or a
  lakefile changes. Thus, when you build in a terminal and then go back to IDEiL, IDEiL examines
  all imports at once. The window knows that it came back to the front only with its pixel chrome.
  `IDEIL_PX_CHROME=off` stops this. The terminal UI knows it only with mouse support on and from a
  terminal that sends focus reports. `IDEIL_NO_MOUSE=1` stops this. In tmux, set `focus-events on`.
  Without these, IDEiL finds the change at the next examination of its part.

  A package also changes when you run `lake clean`, or remove files by hand or with `git clean`. A
  restore from a backup or a file sync can also change it. A different IDEiL window or the Lean
  server of a different editor can build the workspace. If such a change occurs while IDEiL stays
  in front and you save nothing, IDEiL finds it at the next examination of the packages. This
  occurs in at most 30 seconds and one examination.

  Lean can check the file while a build still writes its imports. Then the check cannot load them.
  IDEiL watches what the check looked for. When the build writes it, IDEiL checks the file again
  automatically, with no Restart Engine. An imported source that you edit but do not build changes
  no mark. Lean itself still uses the built file. IDEiL watches each part of a built module that
  Lean reads, also the private part of a `module` file. IDEiL compares the time and size of each
  part. A module that you move to a different package, or take away, leaves its old built file. If
  you then write an import of it, the tab gets no tick: `L?` says that Lake names another file, or
  none. Restart Engine starts with the files that Lake names.
  {ref "marks-known-limits"}[Known Limits] gives what IDEiL does not watch.
* *A symbolic link on the path of the tab that you look at, with a new target*: IDEiL examines the
  path again every 250 ms. It then checks the file that the tab now names. In the terminal UI, this
  occurs in about a third of a second (250 ms, plus a poll at most 50 ms later). In the window,
  IDEiL polls the bridge every 100 ms while input or frames are recent, and every 200 ms at other
  times.

  Thus IDEiL finds the change in about 450 ms. It draws a mark that changed, with nothing
  typed or moved, at most half a second after that. These values come from the constants of the
  loops. They are not measured.
* *A project on a different Lean version*: the language server of that version checks it. There,
  IDEiL does not find a build made outside IDEiL, also for the file that you look at.

One file has one tab. A file can be open already under a different spelling of its path. The path
can go through a linked folder (as `/tmp/…` and `/private/tmp/…`). Or it can use a different letter
case on a volume that ignores case. If you open such a file, IDEiL shows the tab that it has. This
is also true from the command line or from a saved session.

# Known Limits
%%%
tag := "marks-known-limits"
%%%

These are the things that the marks above leave out. They do not change:

* The second checker declines the theorems of some projects. An example is a Mathlib project in
  `module` form, where the checker reports a non-standard axiom. The files of such a project stay at
  `K-` and never show `✓✓`. The reason is in the hover of the tab.
* The second checker never sees an `unsafe` declaration, the body of a `partial` definition or an
  `example` (an `example` adds no constant). For a `partial` definition, it checks the opaque
  constant of its name. The body is a helper of the compiler, which IDEiL leaves out.
  IDEiL also leaves out the copy that the compiler makes of a recursive definition. The checker
  checks the definition itself, so IDEiL does not count the copy.

  For some declarations, the code that runs is not the definition in the logic of Lean. These are a
  declaration whose compiled code an `@[implemented_by]` or `@[extern]` replaces, an `opaque`
  constant, and an `initialize`d reference. The checker checks their definitions in the logic of
  Lean, not the code that runs, which can be an `unsafe` function. Such a declaration keeps its
  tick.

  IDEiL does not count commands that are not declarations (notation, macros, `initialize`,
  `run_cmd`) as declarations. The safe constants that they add are in the export.
* IDEiL finds an `example` wherever Lean records that it elaborated one. This includes an `example`
  written in the file, under `#guard_msgs in`, `open … in` or `set_option … in`, or made by a macro
  or `macro_rules`. It also includes an `example` elaborated through `elabCommand` by `run_cmd`, an
  `elab` command or a tactic. IDEiL also counts a declaration that Lean elaborated but whose
  constant Lean did not keep (a `recall`, or a command that puts the environment back). It also
  counts a command for which Lean kept no record (information trees set to off).
  IDEiL cannot see an `example` that the code of a command itself (a command elaborator, `run_cmd`,
  a tactic) elaborates and then removes the record of. That code can remove the record in these
  ways:
  - it sets information trees to off around the `example` (`withEnableInfoTree false`, or the same
    by hand)
  - it empties, replaces or puts back the information state of Lean or its whole saved state
  - it calls `elabCommandTopLevel` after the `example`
  - it adds the declaration with `addDecl` and puts the environment back.

  A file that does this can show `✓✓`. The tick then covers each declaration that stayed in the
  environment of the file. It does not cover what that code checked and then discarded.
* A project on a different Lean version runs on the language server of that version. Its strongest
  mark is the dash `–`, and it has no gutter marks. IDEiL does not find a build made outside
  IDEiL there. One server serves all files of the project. Thus, when only the worker of its file
  in the server ended, a hidden tab keeps its `·` until the tab is shown.
* The embedded engine does not free the memory of the imports that it loads. Each file that it
  opens, each change of a header and each restart loads the imports again. Thus IDEiL limits the
  loads in one session (`IDEIL_EMBEDDED_MAX_IMPORTS`, default 4). After the fourth load, IDEiL
  opens a different file with the external engine. After the fifth load, it also moves the file
  that you look at to the external engine. The message line tells you this. There, the strongest
  mark is the dash `–`, and IDEiL does not find a build made outside IDEiL. This limit applies only
  when IDEiL uses the embedded engine: when you set `IDEIL_ENGINE=embedded`, or when IDEiL finds no
  worker next to its program. The terminal UI that you move away from the app finds no worker. A
  session on a Mathlib project with the embedded engine can get to this limit. To get the marks
  back, quit IDEiL and start it again. To change the limit, set `IDEIL_EMBEDDED_MAX_IMPORTS` before
  you start IDEiL. `0` means no limit.
* The settings of a project are `lean-toolchain`, a lakefile and `lake-manifest.json`, also those of
  a package, and the `.lake/package-overrides.json` of the project. After each change of these
  settings, IDEiL confirms each tab of the project again when the tab is shown. This is also true
  when the change does not change the result of that file.
* An imported source that you edit but do not build changes no mark.
* IDEiL identifies imports by the modification time and size of each part that Lean reads, not by
  their contents. Thus IDEiL does not find a rebuilt import whose parts all keep the two values. A
  file written during or after the load of the import counts as changed. IDEiL assumes that the
  library of the toolchain itself does not change while IDEiL runs. This library is the files in the
  `lib/lean` folder of the toolchain. It does not include Mathlib or the packages of Mathlib. IDEiL
  does not watch it. The folder of a file decides this, not the name of its module. Thus IDEiL
  watches a module of your project with a name that starts with `Lean` or `Std`.
* Lake can keep built files in its artifact cache. Then Lake does not put a module that it takes
  from the cache in the build folder of the project. Lake names the files in the cache, and the
  engines of IDEiL import the module from these files. IDEiL also watches the record that Lake
  writes for each build of the module. A new build puts new files in the cache, and Lake writes the
  record again. IDEiL then checks the file again with the new files. Each time that you open a file
  of such a project, IDEiL asks Lake for the files of the last build.
* IDEiL does not watch the files that a check reads while Lean elaborates the file. Examples are a
  file that `include_str` reads and a file that an elaborator or a tactic of the project opens.
  IDEiL also does not watch what an `#eval`, `run_cmd` or `initialize` block reads when it runs.
  This is true in the file and in each imported module. IDEiL does not watch the environment
  variables of the engine. When one of these changes, IDEiL does not check the file again. The mark
  stays until the file, an import or the settings change, or until you run
  {cmd}[Lean: Restart Engine]. The engine runs the `initialize` block of an imported module one
  time, when it imports the module.
* IDEiL identifies a file on disk by its modification time. IDEiL does not find a file replaced by
  a different file with the same time, to the nanosecond. Until the next look at the disk (about
  every two seconds), a tab still shows the mark from before. A file can change so that IDEiL can no
  longer read it (not UTF-8, too large). Its tab then keeps its text as unsaved changes, and the
  message line gives the reason.
* *Saved* means that Lean reads from the file on disk the text that the engine checked. Lean reads
  `\n` and `\r\n` as a line end, and the editor does the same, so a file with LF, CRLF or mixed
  line ends is the text of its tab. Lean does not read a CR with no LF after it as a line end,
  and the editor shows a line end there. The tab of a file with such a
  CR cannot show `✓✓`. The message line gives the reason and the solution
  ({ref "line-endings"}[Line Endings]).
* The scan of the settings of a project has these limits:
  - It examines at most 64 package folders.
  - It reads the text of a file only when the file is not larger than 1 MiB.
  - It reads at most 8 MiB of text in total.
  - It does not read a symbolic link, a directory or a different kind of file, or a file that it
    cannot open (for example, a file without read permission).

  When the scan gets to a limit, it records the reason. IDEiL then shows `·` and no tick for each
  file of that project (see `·` above). For each file that it read, the scan compares a 64-bit hash
  of the text with the time and the size. This hash is not cryptographic, so it gives no protection
  against a pair of texts made to collide. The scan does not compare these files:
  - a file that a Lean lakefile imports
  - a toolchain that elan selects for a project without a `lean-toolchain`
  - a package that the lakefile names by a path that it calculates.

  IDEiL uses the answers of Lake that it keeps for a project again only while those files, with
  their texts, stay the same.
* The second checker does not check again a file reloaded from disk. After a change made outside
  IDEiL, the file stays at the dash until you save it here or its engine starts again. In a tab that
  is not in front, IDEiL confirms the new text only when the tab is shown. The tab says `Δ` until
  then.
* IDEiL does not use again an earlier acceptance of the same text. After an Undo back to text that
  the second checker accepted, the tab shows the dash until the next save. A file written again on
  disk with the exact text of its tab is also a reload. The tab shows the dash, and the tick comes
  back after the re-check (a save, or a new run of its engine).
* The second checker checks the saved file and the imported declarations that the file uses. It
  runs in the process of the engine, which runs the macros and `run_cmd`s of the project. It does
  not check imported declarations that the file does not use. Thus it finds a declaration forged
  with the kernel set to off only when you save the file with the re-check on. The other cases are
  an unsaved file, the re-check set to off, or a different Lean version. In these cases, the dash
  claims only that the elaborator of Lean reported no errors, which is true of that text.
* A deep computation can be too much for con-leche. A `decide +kernel` proof that the kernel of
  Lean accepts can exhaust its fuel. The file then says *con-leche gave no answer* and has no
  tick.
* A declaration whose `sorry` follows an error in a different part of the file shows no mark. This
  is a heuristic: the error makes the elaborator use `sorryAx`. The tab shows the errors of the file
  in all cases.
* Two tabs of one file can come into existence after the two are open. Causes are a link that is
  created or that gets a new target, or Save As onto a different spelling. The tabs do
  not share a buffer. The engine holds the text of the tab shown last. Only that tab can show a
  mark, and the other tab says `?`.
* The Sorry Tracker is a text search. The Comparator audit compares printed types, not the bodies
  of definitions.
* Re-checks run one at a time for the whole editor. A worker can stop while its tab is hidden and a
  re-check is out with it. IDEiL does not find that re-check before the tab is shown, and the
  re-check holds up the next one until its limit. To end the wait, run Restart Engine on that tab,
  or close the tab.

# On a Generated Site
%%%
tag := "marks-site"
%%%

The site of a blueprint shows a status for each node. The site that IDEiL generates for a project
without a blueprint ({ref "blueprint-generated-site"}[A Site for Any Project]) also does this.
*What this section says of the marks of a site is true for the sites of the generator with the
two-checker replay.* These are the sites that IDEiL generates from code with its bundled
generator. They are also the written blueprints that a project builds with the VersoBlueprint of
the fork at the revision that IDEiL pins.

A project can pin upstream verso-blueprint or a different revision (this includes the Lean 4.35
revision of the fork). Such a project builds its site with that generator. The *proved*, the check
marks and the green fills of that generator obey its own rules: one checker behind them, or no
replay at all.

When IDEiL serves a site, it reads which generator wrote it from the Project Stats page of the site.
It reads the schema of that page, which must be exactly 11, the schema of the generator that IDEiL
includes. A site of an earlier revision of the fork has an earlier schema.

The page can have a different schema, or there can be no such page. Then the row above the page in
the window of IDEiL says *This site's
marks come from the project's own generator (…); IDEiL has not checked them*, with the reason. VS
Code has no such row. The page is the record of the generator itself. IDEiL does not find a
generator that writes a false page. A page opened in the system browser has no row.

The generator reads the status from the compiled files of the build. It also runs a *kernel
replay*:

1. It loads the compiled modules.
2. It exports the Lean declarations of the nodes of the site and the theorems that the headline
   judges. The export also includes each constant that these declarations depend on. Such a
   constant can be in the project, in its dependencies (Mathlib included) or in the library of Lean
   itself.
3. The two checkers of the project toolchain are `con-leche` and `con-ron`. Each checker checks all
   of the export again, from its own built-in prelude.

A site says *proved*, and draws a check mark or a green fill, only for a declaration with these
properties:

* the replay covers it
* the two checkers accepted it
* the replay found no axiom outside the three standard axioms of Lean under it.

The generator does not export or check a declaration that depends on a different axiom.

The Project Stats page has a band *Kernel replay*. The band shows these items:

* the result of the replay
* each checker, with its Lean version and the first digits of the SHA-256 of its program file
* how many constants were checked, and where they come from
* the declarations that were checked, and the declarations that were left out
* what a replay accepts on trust.

A replay accepts these items on trust:

* the export, as the generator writes it
* `con-leche` (written in Lean), with the Lean compiler and runtime that it is built with
* `con-ron` (written in Rust), with the Rust compiler and allocator that it is built with
* the elaborator of Lean, for the step from the source to the compiled file.

`con-ron` is a second implementation of the design of `con-leche`. Thus, if that design has a
flaw, a run of the two checkers does not find it. The replay does not check constants that no node
and no judged theorem depends on.

: `✓` on a node

  The Lean declarations of the node, with all that they use, contain no `sorry`. The kernel replay
  checked them with all that they depend on, and the two checkers accepted them. The tooltip of a
  theorem says *Lean proof complete … checked again by con-leche and con-ron (Lean 4.36.0), with
  everything it depends on, and both accepted it*. The tooltip of a definition says *Lean
  definition complete*. A definition is never called proved.

: `◇` on a node

  No `sorry`, as the compiled files report, and no accepted replay supports it. The tooltip gives
  the reason:

  * the Lean of the project includes neither checker
  * the replay did not finish in its time limit, or it went over its memory limit
  * the replay was set to off
  * the site was built without a replay
  * a module has compiled files in two places
  * the declaration is not in the compiled modules that were loaded.

: `⊘` on a node

  A kernel checker rejected the build, or the two checkers disagree on it. No node then keeps a
  check mark. A checker names the first declaration that it rejects. Thus nobody knows what other
  declarations it rejects. The problem can be in a dependency. A proof that depends on a declaration
  that the kernel never saw is rejected wherever that declaration is.

: `◌` on a node

  A source changed after the build, or no build record tells which source was compiled. The source
  is the Lean source of the node, or the source of a module of the project that its module imports,
  directly or not. What the compiled files report, and what the replay checked, is about the modules
  as they were built. It is not about the sources as they are now. Thus IDEiL shows nothing about
  the node as checked.

  The tooltip names the module that changed. If the solution of
  a Comparator challenge depends on such a module, the headline is *Not compared* and names the
  module. Build the project again after an edit.

: *Lean complete* on the Project Stats page

  A count of nodes whose Lean code has no `sorry`, as the compiled files report it, with or
  without a replay. No count is called proved.

: `⚠` on a node without a `sorry`

  The Lean code depends on an axiom outside the standard three, or on the result of compiled code.
  The tooltip names it. The tooltip also says that the replay checks only what depends on the
  three standard axioms of Lean alone. Thus the replay did not check the node, and the node is
  never green. Its fill in the dependency graph is gray. One such node keeps the counts, bars and
  legends of the site gray, with a sentence that tells you this.

: *Lean statement proved* in the headline

  The solution states the same Lean terms as the challenge that the band is about. It has no `sorry`
  and no axiom that the challenge does not permit ({ref "blueprint-stats-headline"}[The Headline and
  the Comparator Challenge]). The two checkers of the kernel replay accepted the theorem of the
  solution with each constant that it depends on. These constants are in the project, in its
  dependencies and in the library of Lean itself. The comparison and the axioms come from the same
  loaded modules as the export that was checked.

  `lake comparator` does more. It builds the project from its sources in a sandbox. With
  `--paranoid`, it runs five more checkers (`leanchecker-paranoid`, `lean4lean`, `nanoda`,
  `con-leche`, `con-ron`). Run it, on Linux, before you rely on a result.

: *Not accepted: a kernel checker rejected this build* in the headline

  The conditions of the comparison are met, and the replay rejected the build (one checker or the
  two). When one checker accepted and the other rejected, the headline says *the two kernel
  checkers disagree on this build*. The card shows the message of the checker that rejected the
  build, and the message names the declaration. A proof that depends on a declaration that the
  kernel never saw looks like this, in the project or in a dependency.

: *Same Lean statement as the challenge; no sorry; permitted axioms …* in the headline

  The full text is one of these:

  * *Same Lean statement as the challenge; no sorry; permitted axioms: as the compiled files
    report, with no verdict of a kernel replay* (a replay started and was stopped)
  * *…, not replayed by a kernel* (there was no replay).

  The conditions of the comparison are met, and no replay gave a verdict that covers the theorem.
  The line under it gives the reason. It is not *proved*.

: *…; not checked by the kernel replay: it rests on an axiom …* in the headline

  The conditions of the comparison are met, as the compiled files report. But the theorem depends
  on an axiom outside the three standard axioms of Lean, which the verdict names. This is also
  true when the challenge permits the axiom. The two checkers decline an export that uses such an
  axiom. Thus the replay did not check the theorem, and it is not *proved*.

: *Informal statements: 20 of 52 nodes have one*

  A count of nodes with prose. After it comes *No tool has checked any of them against the Lean
  statements*, which is always true.

: Numbers

  A written blueprint numbers its statements as its author selected. A site generated from code
  numbers nothing. The names of its nodes are the names of their declarations. Thus no number there
  can be mistaken for the number of a result in a paper.

: *This page reports on one build*

  The Project Stats page names the Lean version and the dependency revisions under the name of the
  project. A port to a different Lean version, or the same project with different revisions, is a
  different build. A site made from a port says nothing about the original release.

: The checkers a site names

  The two checkers of the site are the `con-leche` and the `con-ron` of the toolchain of the
  project. IDEiL finds them in the installation of the project under elan. The environment that
  IDEiL started with decides the folder of elan (`ELAN_HOME`). IDEiL does not pin the checkers or
  compare them with a recorded hash, as it does for the second checker of the editor. If the
  toolchain in an elan folder holds different programs with those names, the site reports their
  answers. The Project Stats page names each checker with its Lean version and the first digits of
  the SHA-256 of its program file.

# Informal Text Beside a Lean Statement
%%%
tag := "marks-informal"
%%%

Informal text next to Lean code shows its source, unless the author of the page wrote it in the
blueprint itself:

:::table +header
* * Label
  * Where the text comes from
* * no label
  * a statement written in a Verso blueprint
* * *From the project's TeX blueprint*
  * the TeX of a `leanblueprint` folder
* * *From a blueprint attribute*
  * the docstring in a `@[blueprint]` attribute
* * *From the docstring*
  * the docstring of the declaration
* * *Docstring in the challenge*
  * the docstring of a theorem in the Comparator challenge
* * *Author's claim*
  * the `informal-claims.json` of the project
:::

No tool compares the informal text with the Lean statement. The explanation of the marks on the
Project Stats page gives this sentence: *No tool has checked that this text says the same as the
Lean statement.*

## Saying Which Result a Declaration Is Meant to State
%%%
tag := "marks-claims"
%%%

A project can name the result of a paper that a declaration must state, with the number of the
result in the paper. It does this in a file `informal-claims.json` at its root:

```
{
  "source": { "title": "…", "authors": "…", "version": "v2", "url": "https://…" },
  "claims": [
    { "declaration": "Project.main_theorem",
      "reference": "Theorem 2.2",
      "statement": "The informal statement, as plain text.",
      "attestations": [
        { "by": "A. Reader", "date": "2026-01-31", "note": "compared with v2" } ] }
  ]
}
```

Only `declaration` is necessary. The site shows the claim under the caption *Author's claim* on the
headline card, in the view of the node and on its chapter page. It shows the reference, the
statement and the sentence that says that nothing checked it. This file is intentionally separate
from the `comparator.json` of a challenge. That file configures a judgement that a tool makes, and
no tool judges anything in a claim.

An *attestation* records that a named person says that they compared the claim with the Lean
statement. The site shows it as *Attested by A. Reader, 2026-01-31: compared with v2*, followed by
*An attestation is a person's statement, not a check.* IDEiL does not make sure who wrote it. No
mark, color or count changes because of it. Without an attestation, the site says *Nobody has
recorded comparing it with the Lean statement.*

# Before You Rely on a Result
%%%
tag := "marks-rely"
%%%

1. Read the Lean statement and each definition that it uses yourself. The headline card lists the
   definitions of the challenge for this.
2. Examine the axioms.
3. Examine the *Kernel replay* band: accepted or not, by which checkers, how many constants and
   from where.
4. On Linux, run `lake comparator` in the project (or `lake check` for a project without a
   challenge). These commands build from source in a sandbox.
5. Compare the Lean statement with the statement of the paper. No program does this step.

When you open a project that you did not write, its code runs when it is built.
{ref "workspace-trust"}[Workspace Trust] is about that.
