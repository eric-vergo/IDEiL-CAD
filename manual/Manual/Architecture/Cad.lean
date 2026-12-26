/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import VersoManual
import Manual.Meta
import Ideil.Engine.CadAnswer
import Ideil.Engine.Protocol
import Ideil.Engine.Supervised
import Ideil.Engine.Worker
import Ideil.Project.CadScene
import Ideil.Project.CadWorker
import Ideil.UI.CadPane
import Ideil.UI.CadReady
import Ideil.UI.RingSets
import Ideil.UI.Run

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open IdeilManual

#doc (Manual) "CAD Inside IDEiL" =>
%%%
tag := "arch-cad"
htmlSplit := .never
%%%

A solid in IDEiL is a term of Lean. Two ways lead from this term to the user. One way ends in a
label: the command `#cad` writes a volume, and a word that tells how far you can rely on it. The
other way ends in a picture: the CAD view shows faces and edges. The two ways use the same kernel,
*leancad*, but they run in different processes and give different promises.

This chapter follows the two ways through the code. It is for a reader who wants to change that
code. The chapter {ref "cad"}[Computer-Aided Design] tells how to use the command and the view.

# The Packages and the Programs
%%%
tag := "arch-cad-programs"
%%%

leancad is a Lean package of its own, by Rouan van der Ende. IDEiL uses a fork of it at a fixed
revision ({file}`cadview/lakefile.toml`). The code around it is in these packages of the repository:

: {file}`cadview/lakefile.toml`

  The library `CadView`: the command `#cad`, the triangles, the scene format, and the functions that
  the CAD worker calls. It needs leancad and Lean's own library only. The program `cad-measure` is
  also here.

: {file}`sketch/lakefile.toml`, {file}`sketch-proofs/lakefile.toml`

  The sketcher with its command `#sketch`, and the proofs about its checker.

: {file}`space/lakefile.toml`

  Sets of Mathlib in `#cad`, and theorems about the space that the view shows. This package needs
  Mathlib. The app does not contain it.

The app contains the compiled modules of leancad, `CadView` and the sketcher
({file}`docs/design/bundled-libraries.md`). A file gets them when it imports `CadView` or
`SketchView`. The modules of IDEiL itself import only the scene format. The layer table
({file}`scripts/layers.txt`) and {file}`scripts/product-check.sh` keep it so.

These processes have a part in the work:

:::table +header
* * Process
  * What it does
  * Runs code of the project
* * The app (`ideil-gui`)
  * It holds the text and the view, supervises the workers, decodes the scenes and draws them. It
    does not link leancad.
  * no
* * The worker of a document (`ideil-engine --serve`)
  * It elaborates the file. `#cad` runs here, so the labels come from this process.
  * yes
* * The CAD worker of a document (`ideil-engine --serve --cad`)
  * It elaborates the same text, but `#cad` only makes a record of each solid. It calculates a scene
    or a picture when the app asks for it.
  * yes
* * `cad-measure`
  * It gets a recipe as data on a pipe and gives back the measurements. The engine starts it.
  * no
* * `cad-entry`
  * The Lean and the Lake of the app, for a check or a build outside the editor.
  * yes
:::

# From a Term to a Label
%%%
tag := "arch-cad-label"
%%%

These are the steps of `#cad t` for a solid `t`. The files are in the folder of
{file}`cadview/CadView/Cad/Dispatch.lean`, which holds the command.

1. *The term.* Lean elaborates `t` and gives its type. A term that is not a solid or a loft goes to
   the functions that a library registered with `cad_shows`
   ({file}`cadview/CadView/Cad/Shown.lean`).
2. *The scan.* The command looks through all that the term uses. A term that rests on `sorry` or on
   an added axiom gets no value. The scan also finds the functions that round or that read a
   boundary ({file}`cadview/CadView/Cad/Weaker.lean`). Lean's kernel checks again the declarations
   of the project that the term relies on ({file}`cadview/CadView/Cad/Recheck.lean`).
3. *The recipe.* The command evaluates the term. The result is a `LeanKernel.Solid`: surfaces and
   the operations between them. A recipe with a number that the exact arithmetic does not cover is
   refused ({file}`cadview/CadView/Cad/NumberForm.lean`).
4. *The ordinary measurement.* leancad makes the boundary and measures it, in the process of the
   file ({file}`cadview/CadView/Cad/Report.lean`). A refusal goes to the smallest part of the term
   that causes it.
5. *The recipe as bytes.* {file}`cadview/CadView/Cad/MeasureData.lean` writes the recipe as bytes.
   {file}`cadview/CadView/Cad/MeasureBind.lean` reads the same bytes back as a term, and Lean's
   kernel must accept that this term is equal to `t`.
6. *The confirmation.* {file}`cadview/CadView/Cad/MeasureParent.lean` sends the bytes to
   `cad-measure` ({file}`cadview/MeasureMain.lean`) and checks the answer.
7. *The label.* {file}`cadview/CadView/Cad/MeasurePolicy.lean` selects the result, and
   {file}`cadview/CadView/Cad/Report.lean` writes the words. The message appears only while the host
   still permits the command.

Results that are complete stay in a memory of the import
({file}`cadview/CadView/Cad/MeasureMemo.lean`). This memory never holds a label. A command that
finds a result there does the check of step 5 again.

Stock Lean also does the steps 1 to 4 when it checks the file, but it has no `cad-measure` to trust.
Then the values are "approximate", and the interval of the volume is "computed bounds, not
confirmed".

The full rules are in {file}`docs/design/cad-command.md`.

## How the Engine Checks CAD Measurements
%%%
tag := "arch-engine-cad-measurement"
%%%

A process that starts the command checks its installation before the first CAD import.
{api}`Ideil.Engine.CadPins` records the files and their digests at build time.
{api}`Ideil.Engine.CadInstall` checks the installed programs, modules and libraries.
{api}`Ideil.Engine.CadPrepared` names the folder in the cache of the app that has its private copy
of Lake, and removes such folders that no installation uses.
The private compiler starts the command with a plugin. In the editor,
{api}`Ideil.Engine.Embedded.CadHost` gives each command of a document its permission. A document is
the file of one engine over one import. The shared worker loads the command before project plugins.
It imports only the small module `CadView.Cad.Start` to start it, because an engine keeps what it
imports there in memory.
An engine that interprets it loses this permission if it tries to load native code.

The permission of a command stays while the text up to the end of the command is that of the present
document. Text that you type below the command does not end it. An edit above the command or in it
ends it, and so do a new import, a restart of the engine and a change of trust. A measurement that
loses its permission gives no result. Workspace trust alone never authorizes an exact label.

The project supplies a candidate recipe. Lean's kernel checks it against the term, including
each eligible angle. A separate program, `cad-measure`, takes data on a pipe and measures
the recipe without loading the project. A cached measurement needs the same checks. A
disagreement has a warning. A refusal or contradiction suppresses the values. Without
confirmation a completed ordinary calculation can give only approximate measurements.
See {ref "marks"}[the labels] and {file}`docs/design/cad-measurement.md`.

# What a Label Rests On
%%%
tag := "arch-cad-trust"
%%%

{ref "cad-numbers"}[The Words Beside a Number] tells the meaning of each label. This section names
the parts of the system that you trust when you rely on one.

:::table +header
* * Part
  * `guaranteed`
  * `exact, not proved`
* * The mathematics
  * A theorem. Lean checked its proof: `LeanKernel.Solid.volumeWithinUntil_spec`, and
    `LeanKernel.Solid.volumeWithin_shown` for the numbers as they are printed.
  * No theorem. You trust the algorithm of leancad.
* * The recipe is the value of the term
  * Lean's kernel accepts the equality, each time.
  * The same.
* * The program that calculates
  * `cad-measure`, whose file has the digest that the build recorded.
  * The same program, and the ordinary measurement must agree.
* * The machine code
  * Trusted: the compiler of Lean, the C compiler, and the libraries of Lean's runtime.
  * The same.
* * The way of the numbers into and out of the program
  * Trusted: the functions that read and write the bytes and the message. No theorem is about them.
  * The same.
:::

Three facts are important when you change this code:

* *The theorems are about the source of a function, not about a run.* The proofs are in the package
  of proofs of leancad. They use Mathlib, and LeanCert for some of the numeric bounds. The app does
  not contain Mathlib or LeanCert, and no program calls them. Thus LeanCert is a part of what was
  proved, not a part of what runs.
* *The word "guaranteed" has one place in the code*: `boundsLabel` in
  {file}`cadview/CadView/Cad/Report.lean`. It belongs to the function that the theorems are about,
  and to nothing else. A new calculation of a volume does not get the word until a theorem covers
  it. For a loft by itself, leancad selects the word (`LeanKernel.Loft.standing`), because its
  theorem `LeanKernel.Loft.stated_spec` is about some lofts only. The other lofts have the words
  "computed bounds, not proved" with the reason. A loft that is joined to a solid never has the word
  "guaranteed".
* *The word "exact" needs a silent scan.* leancad puts a mark on its boundary, and
  {file}`cadview/CadView/Cad/Exactness.lean` reads it. But some functions round a number before
  leancad sees it. The scan of step 2 finds these functions by name, so the lists in
  {file}`cadview/CadView/Cad/Weaker.lean` must be correct. Copies and splits mark their results
  themselves. A file can take such a mark away, so the scan believes the mark only when the code of
  the file uses nothing but the functions listed in {file}`cadview/CadView/Cad/Allowed.lean`.

`#cad` never says "proved" of a number. It says "Proved:" only for the claim that a set of Mathlib
is the solid shown. {file}`cadview/CadView/Cad/Shown.lean` states this claim itself, and Lean checks
the proof against it. The words and marks of all of IDEiL are in {file}`docs/proved/VOCABULARY.md`.

What the user sees is also a matter of trust in the folder. A file can run its own code while Lean
reads it, and that code can write any message. The labels do not protect from this
({ref "marks"}[the labels] tells more).

# From a Term to a Picture
%%%
tag := "arch-cad-picture"
%%%

The way to the picture starts at the view and not at the command:

1. The view ({api}`Ideil.UI.CadPane`) takes the text of its document a short time after the last
   edit, and gives it a version of its own. {name}`Ideil.UI.Cad.Pane.next?` says what the view needs
   next.
2. The shell ({api}`Ideil.UI.App.Cad`) sends this request to the session of the document
   ({api}`Ideil.Project.CadWorker`), on a thread that is not the UI thread.
3. The CAD worker elaborates the text and evaluates one solid. `CadView.Cad.View.scene` makes the
   boundary, cuts it into triangles and writes a scene into a file.
4. The session checks the hash of the file. {api}`Ideil.Project.CadScene` decodes it.
5. {api}`IdeilGui.CadGpu` sends the triangles to the 3D pass ({api}`IdeilGui.Pass3D`), which draws
   them with Metal ({ref "arch-gui-render"}[Rendering]).

The view first gets a coarse scene and then a fine one. If the GPU cannot draw the scene, the view
asks for a picture that leancad makes by ray tracing, and draws the edges over it.

*All that the view shows is approximate.* The view does not read the labels in a scene, and it never
says exact, guaranteed or proved. So a fault in this way cannot make a label false, and no part of
it is in the table above.

## The CAD Worker
%%%
tag := "arch-engine-cad-worker"
%%%

A document whose solids IDEiL shows as geometry gets a second worker, its CAD worker. It is the same
program with the flag `--cad` ({name}`Ideil.Engine.Worker.Args.cad`). It runs on the shared runtime
and elaborates the same text as the main worker. Thus the kernel that comes with the app runs
natively in it. In this worker, `#cad` records each solid and does not calculate it. The worker
calculates a solid only when its supervisor asks for it.

{api}`Ideil.Engine.CadAnswer` gives the answers to three requests:

* {name}`Ideil.Engine.Protocol.Req.cadSolids`: the list of the solids of the document, each with the
  range of its term in the document.
* {name}`Ideil.Engine.Protocol.Req.cadScene` requests one solid at a specified resolution.
  The worker returns polylines for edges and triangles for supported faces. Each part is labeled
  approximate. The message identifies missing geometry.
* {name}`Ideil.Engine.Protocol.Req.cadPicture`: a PNG of one solid from the requested direction,
  with the requested up vector. The worker uses leancad's ray tracing and returns the frame of
  the picture. For a request naming a scene by hash, version and solid, it also reports
  which edge points are visible. A replacement worker can regenerate a scene and check the
  hash before classifying its points.

Five more requests are about the source text of a solid:
{name}`Ideil.Engine.Protocol.Req.cadLinks` (which source text made each face of a scene),
{name}`Ideil.Engine.Protocol.Req.cadSketch` (a sketch of the document),
{name}`Ideil.Engine.Protocol.Req.cadDrag` (the numbers of a sketch while a point moves),
{name}`Ideil.Engine.Protocol.Req.cadLoft` (the kinds that a loft can have, with the new text for
each) and {name}`Ideil.Engine.Protocol.Req.cadEdit` (the edits of the text that make, change,
rename, delete or switch off a feature). {api}`Ideil.Engine.LinksAnswer`,
{api}`Ideil.Engine.SketchAnswer`, {api}`Ideil.Engine.LoftAnswer` and
{api}`Ideil.Engine.WriteAnswer` hold the answers.

Two requests are about the steps of a part. {name}`Ideil.Engine.Protocol.Req.cadFeatures` lists the
definitions that make a solid, and evaluates nothing.
{name}`Ideil.Engine.Protocol.Req.cadState` asks whether leancad builds one of them.
{api}`Ideil.Engine.FeatureAnswer` holds the answers. See {file}`docs/design/cad-features.md`.

The worker gives an answer only for a version that its engine states as finished. It evaluates only
the entry points of the cadview package that have the types that it expects, and only for a solid
that a `#cad` of the document recorded, or for a definition of the document that passes each check
of `#cad`. It writes a scene or a picture into the folder that the
request names. The name of the file is the SHA-256 of its bytes.

The worker cannot stop a calculation of leancad. Thus it does not limit its own work. Its supervisor
ends the process ({ref "arch-project-cad-worker"}[The CAD Worker and Its Supervisor]).
{name}`Ideil.Engine.Supervised.Handle` gives the supervisor the requests, the signal that ends the
worker, and the reason when the worker stopped by itself. The signal takes no lock. Thus a write
that the worker does not read cannot stop the signal. When the worker exits, the handle gives the
report of the exit, for example a stack overflow. If another process keeps the output of the worker
open, there is no report, and the handle gives the exit code after 1 second
({name}`Ideil.Engine.Supervised.exitReportMs`). The supervised engine
of a CAD worker also ends the worker when a message waits too long for the worker to read it
({name}`Ideil.Engine.Supervised.stoppedReadingNote`).

A CAD worker keeps the pipes of its protocol from the processes that the code of the folder starts,
as each worker does ({ref "arch-engine-protocol"}[The Protocol]). Thus, when the worker ends, its
output ends, and a write to the worker fails. The design is in {file}`docs/design/cad-worker.md`.

## The CAD Worker and Its Supervisor
%%%
tag := "arch-project-cad-worker"
%%%

{api}`Ideil.Project.CadWorker` supervises the CAD worker of a document
({ref "arch-engine-cad-worker"}[The CAD Worker]). A {name}`Ideil.Project.CadWorker.Session` is the
supervisor of one document. When a session opens, no process starts. The first request starts the
worker ({name}`Ideil.Project.CadWorker.Session.ensure`), and
{name}`Ideil.Project.CadWorker.Session.close` ends it.

* The session asks the engine gate of the folder before each start, before each text that it gives
  to the worker, and before each answer. A folder that trust refuses gets no worker and no geometry.
* The supervisor ends the worker with `SIGKILL`. It does this when the document changes while the
  worker calculates a scene or a picture of an older version (the answer is stale). It does this
  when an answer does not come in its time limit: 30 s for a scene or a picture, 20 s for the list
  of solids, 300 s for the elaboration. It does this when the worker does not read a text in 10 s. A
  worker that stops by itself makes the request fail at once, with the reason. The next request
  starts a new worker, also after a worker stopped while it had no work. The main worker of the
  document does not change.
* {name}`Ideil.Project.CadWorker.Session.endWorker` sends the signal first. The remaining steps of
  the end run in a task of their own. Thus a close, *Stop Trusting* and the quit do not wait for the
  worker.
* Only the newest request of a session runs. Each answer names the version of the document that it
  describes. {name}`Ideil.Project.CadWorker.Session.isCurrent` tells a viewport if the answer still
  describes the document.
* A close and *Stop Trusting* also end a worker that is starting. The session reads its closed state
  again when it holds the worker.
* The worker writes its files into a folder of this instance in the cache folder (mode 0700), which
  the session holds open. The session takes only the hash from an answer. It reads the file relative
  to the held folder: a regular file, no link, with a size limit. It takes the bytes only when their
  SHA-256 is the hash. It checks the range of a solid and the frame of a picture, including its
  axes and pixel spacing. Visibility marks must match the requested scene hash and contain
  one binary digit per edge point, at most 1,048,576. It asks again
  for a file that does not come, three times at most.
* {name}`Ideil.Project.CadWorker.Session.solids`, {name}`Ideil.Project.CadWorker.Session.fetch` and
  {name}`Ideil.Project.CadWorker.Session.update` can wait for the worker. Thus a caller runs them on
  a thread that is not the UI thread.

{name}`Ideil.Project.CadWorker.stopRefused` closes the session of each folder that trust refuses,
and {name}`Ideil.Project.CadWorker.closeAll` closes every session when IDEiL quits.
{api}`Ideil.Project.CadScene` decodes a scene with the bounded decoder of the scene format. It also
checks each place and each range in the answers about links, sketches and lofts.

## The Triangles
%%%
tag := "arch-cad-triangles"
%%%

The CAD worker gets triangles and polylines from `CadView.Cad.Mesh`. The requested
deviation is the longest side of the recipe box divided by the resolution count. A positive
scene deviation bounds the distance between the mesh and the boundary in both directions.
The calculation uses floating point. Its derivation assumes one step at the edges of faces.
Zero means that the scene states no bound. The worker identifies omitted faces and
unsupported edges in the scene message. See {file}`docs/design/cad-scene-format.md` and
{file}`docs/design/cad-mesh.md`.

# The Scene Format
%%%
tag := "arch-cad-scene"
%%%

A scene is the file between the CAD worker and the app. The worker runs code of the project, so the
app reads a scene as input that it does not control. The file holds only numbers and short texts.
There is nothing in it to run.

A scene has these parts, in this order:

* a header of 88 bytes: the word `CADSCENE`, the version (3), the box, the deviation and the counts
* the vertices, each with a position and a normal
* the faces: an identifier, a label, the kind of the surface as a word, the names from the recipe,
  and the triangles
* the edges: an identifier, a label, the faces that meet in it, its place among the edges between
  the same faces, and its points
* a message for the user, for example about faces without triangles.

The *deviation* tells how far the triangles and lines can be from the solid. 0 means that the scene
states no bound.

The decoder ({file}`cadview/CadView/Scene/Decode.lean`) accepts only a file that is correct in each
byte. It checks each count against a limit before it reserves memory. The limits are in
{file}`cadview/CadView/Scene/Format.lean`: 64 MiB for a file, 1,048,576 vertices, 2,097,152
triangles, and 65,536 faces or edges. A text cannot hold characters that are not visible or that
change the direction of the text.

The modules of the format import only the core library of Lean. Thus the app can read a scene
without leancad. {file}`docs/design/cad-scene-format.md` gives each byte. To change the format,
change these items together:

* the types, the encoder and the decoder ({file}`cadview/CadView/Scene/Basic.lean`,
  {file}`cadview/CadView/Scene/Encode.lean`)
* the version, because the decoder refuses all other versions
* the note, the golden files in `tests/fixtures/cadview` and {file}`LeanTests/CadScene.lean`
* the fuzz targets in {file}`LeanTests/Fuzz/CadScene.lean`.

# Lofts, Sketches and Sets
%%%
tag := "arch-cad-more"
%%%

*Lofts.* `LeanKernel.Loft` is a type of its own beside `LeanKernel.Solid`. `#cad` takes the
arguments of the call of `Loft.through` as the recipe. leancad gives an interval for the volume, and
triangles, but no exact volume and no boundary. A loft that is joined to a solid
(`LeanKernel.Loft.Built`) does not go to `cad-measure`, so nothing confirms its interval. The kinds
of a loft are named arguments of that one call. {file}`cadview/CadView/Cad/LoftKind.lean` offers
them as code actions and to the view, and each choice changes only the text of the call.

*Threads, pipes and smooth outlines.* leancad computes these in floating point, and each is a
`LeanKernel.Loft.Built` too. Such a recipe has no interval. Its volume has the word "approximate",
and {file}`cadview/CadView/Cad/MeasureData.lean` gives it through the channel for reasons, so that
nothing can read it as bounds. In a part of several bodies it is a body without an exact recipe.

*Sketches.* A sketch is a term too, of the type `Sketch`. `#sketch` solves it with exact numbers and
says which parts are free or in conflict. The view uses floating-point numbers while a point moves,
and writes the new place into the text. The source text is the only record of a sketch: a gesture is
an edit, and undo takes it back. See {file}`docs/design/sketcher.md`.

*Sets of Mathlib.* The package `space` registers a function with `cad_shows`. For a set of the
three-dimensional space it finds a recipe, or two that hold the set between them, and a proof. See
{file}`docs/design/space-package.md`.

# Where to Make a Change
%%%
tag := "arch-cad-change"
%%%

## A New Operation on Solids
%%%
tag := "arch-cad-change-operation"
%%%

An operation is a function of leancad that gives a `LeanKernel.Solid`, or a `LeanKernel.Res` of one
when it can refuse. An operation in a project works at once: `#cad`, the view and the links from a
face to its source need no list of operations. When the operation is in leancad itself, do these
steps:

1. Write it in leancad, with a refusal in words for what it cannot do. Give the recipe the correct
   mark (`LeanKernel.Solid.withMark`) if it reads a boundary or rounds a number.
2. Move the revision of leancad. It is in {file}`lakefile.lean`, in {file}`cadview/lakefile.toml`,
   in {file}`cadview/CadView/Cad/MeasureData.lean`, in the other packages and in their manifests.
   Search the repository for the old revision to find each place.
3. Decide if the operation makes the label weaker. If it reads the boundary of its solid, add it to
   `readersList` in {file}`cadview/CadView/Cad/Weaker.lean`. If it rounds and the recipe does not
   say so, add it to `unmarkedList`. `ownMark` in the same file is for a function that reads a
   boundary and lowers the mark of each solid that it gives by the exactness of that boundary; its
   docstring has the rule. Add such an operation to `allowed` in
   {file}`cadview/CadView/Cad/Allowed.lean` too, if every mark of its solids stays in its result.
   The scan sees a function with a floating-point type by itself.
   The lane `cadscan` of the engine suite fails with the name of a function that uses one of
   leancad's own rounding functions, or that gets a boundary, and that is in no list. Add the
   function to a list, or give a reason in `tests/fixtures/cad/KernelFunctions.lean`. *The lane does
   not check the reason, and it does not see a function that rounds in another way.* A missing entry
   can put "exact" on a value that is not exact.
4. Add an example to the fixtures of the engine suite (`tests/fixtures/cad`).

## A New Kind of Surface
%%%
tag := "arch-cad-change-surface"
%%%

A new kind is a new constructor of `LeanKernel.Surf`. Most of the places that must know it do not
compile until you change them:

* {file}`cadview/CadView/Cad/NumberForm.lean`: the numbers of the surface.
* {file}`cadview/CadView/Cad/Weaker.lean`: its row in `surfaceKinds`. A new kind has a reason there,
  which keeps the word "exact" from a surface given by hand. Remove the reason only when leancad
  checks all its numbers and measures each part of such a surface correctly.
* {file}`cadview/CadView/Cad/MeasureData.lean`: its tag, writer and reader, and its name in
  `faceKinds`. Compare the reader and the list of names with the writer yourself.
* {file}`cadview/CadView/Cad/MeasureBind.lean`: the same surface as a term.
* {file}`cadview/CadView/Cad/Mesh/Chart.lean`: the map from two parameters to the surface, with
  bounds on its second derivatives. A kind without a chart can refuse with a reason. Then the face
  has no triangles, the message of the scene names it, and the deviation is 0.

The word for the kind in a scene comes from `LeanKernel.Surf.kind` and can have 32 bytes. The scene
format does not change. Also decide if a volume with the new surface can have the label
"guaranteed": that needs a theorem in leancad.

## A New Command of the View
%%%
tag := "arch-cad-change-command"
%%%

{ref "arch-ui-reducer-commands"}[Commands and Their Handlers] tells how commands work. For the CAD
view, these are the places:

1. {api}`Ideil.UI.Commands`: the constructor, its title and its place in `all`.
2. The handler of its family. {api}`Ideil.UI.RunCad` has the view, {api}`Ideil.UI.RunCadSelect` the
   selection, {api}`Ideil.UI.RunRing` the rings, {api}`Ideil.UI.RunSketch` the sketch and
   {api}`Ideil.UI.RunLoft` the lofts. {name}`Ideil.UI.Command.handlers` already lists them.
3. Its icon and short name in {name}`Ideil.UI.RingSets.face`, so that a ring can hold it. A new icon
   is a row in {api}`Ideil.UI.RingIcons`.
4. A key or a menu entry, if it has one ({api}`Ideil.UI.KeyMap`, {api}`Ideil.UI.ContextMenu`).
5. Its row in {file}`docs/FEATURES.md` with the name of a test, and its section in
   {file}`manual/coverage.tsv`. Then {file}`scripts/docs-reference.sh` writes the tables of commands
   and keys again.

A new gesture is not a command. It goes into one of the four layers of {api}`Ideil.UI.CadInput`: the
open ring, the sketch, the camera, the selection. The first layer that takes a press gets each event
until the release. A part of the view that is not complete has the value `false` in
{api}`Ideil.UI.CadReady`, and the palette does not show its commands.

## A New Operation on Features
%%%
tag := "arch-cad-change-feature-operation"
%%%

An operation is one entry in the table of {api}`Ideil.Core.CadOps`
({name}`Ideil.Core.Cad.Ops.table`): its name, its icon, its group in the ribbon, the fields of its
form with their checks, and the function of leancad that its text calls. The entry needs no code
beside it. {name}`Ideil.Core.Cad.Op.make` turns the values of the form into names and texts
({name}`Ideil.Core.Cad.Make`), and the writer in `cadview` (`CadView.Cad.Write`) turns these into
edits. {name}`Ideil.UI.State.writeFeature` asks for them and
{name}`Ideil.UI.State.featureEdits` puts them into the document.

## A New Request to the CAD Worker
%%%
tag := "arch-cad-change-request"
%%%

1. Write the function in `cadview`. Its arguments and its result have types of the core library or
   of Lean itself, because the worker does not link `CadView`.
2. Add its module to {name}`Ideil.Engine.CadAnswer.entryModules`, if the module is a new one. The
   worker calls a function only when it is in one of these modules and has exactly the type that the
   worker expects ({name}`Ideil.Engine.CadAnswer.entryRefusal`).
3. Add the request and its answer to {api}`Ideil.Engine.Protocol`, and a handler as in
   {api}`Ideil.Engine.LoftAnswer`. {api}`Ideil.Engine.Worker` asks the handlers in turn.
4. Add the check of the answer to {api}`Ideil.Project.CadScene`. The worker runs code of the
   project, so each index and each range of an answer needs a check.
5. Let {name}`Ideil.UI.Cad.Pane.next?` ask for it, and give the answer to the view as a message.

The proofs check pins {file}`Ideil/Engine/CadAnswer.lean` by its digest
({file}`docs/design/proofs-package.md`). A change of that file moves the pin.

# Limits
%%%
tag := "arch-cad-limits"
%%%

* A calculation of leancad cannot be stopped. `#cad` stops its wait after 30 seconds
  (`cad.timeout`), and the calculation continues in the worker. A late number comes by itself
  ({ref "cad-late"}[Volumes That Come Later]).
* `cad-measure` gets at most 4 MiB of input and gives at most 1 MiB of output. The engine stops it
  when it uses more than 4 GiB of memory or when the time of the command is over.
* A scene has at most 64 MiB. The 3D pass holds at most 8 meshes and 256 MiB.
* The bound of the triangles is calculated in floating point, and one step of its derivation is
  assumed. It is not proved.
* A loft has no ray-traced picture and no stated deviation.

# Testing
%%%
tag := "arch-cad-tests"
%%%

* {file}`tests/engine/run.sh` has the lanes for the command and the worker. `cad` runs all examples
  of `#cad`, and `cadvalues` a smaller part. `cadhosts` compares the app, stock Lean and the private
  compiler. `cadscan` checks the rules of the scan by data alone, and each gate runs it. `cadworker`
  and `cadgeometry` check scenes, pictures, edits and trust. `cadlinks` checks the way from a face
  to its source, and `cadedits` the changes of features.
* {file}`LeanTests/CadMesh.lean` compares triangles with solids whose measures are known.
  {file}`LeanTests/CadScene.lean` checks the format, and the fuzz targets try random files.
* {file}`LeanTests/CadBridge.lean` compares the types that the engine writes out for the bridge to
  `CadView` with the types of the package. {file}`LeanTests/CadKernel.lean` checks how the package
  uses leancad.
* {file}`LeanTests/CadView.lean`, {file}`LeanTests/CadPointer.lean`, {file}`LeanTests/Rings.lean`,
  {file}`LeanTests/LoftMode.lean` and {file}`LeanTests/SketchMode.lean` drive the view without a
  window. {file}`LeanTests/CadViewGpu.lean` draws with the 3D pass.
* The scripts `tests/gui/cad_*.txt` drive the app, for example {file}`tests/gui/cad_view.txt`.

# Modules
%%%
tag := "arch-cad-modules"
%%%

The modules of the packages `cadview`, `sketch` and `space` have no page in the
{ref "api-reference"}[API Reference]. Their files are named above, and each file starts with a text
that explains it. These are the modules of IDEiL:

: {api}`Ideil.Engine.CadPins`, {api}`Ideil.Engine.CadInstall`, {api}`Ideil.Engine.CadPrepared`

  The digests of the installed files. The check of the installation. The folder in the cache with
  the private copy of Lake.

: {api}`Ideil.Engine.Embedded.CadHost`

  The permission of each command, and the start of the library in a worker.

: {api}`Ideil.Engine.CadAnswer`, {api}`Ideil.Engine.LinksAnswer`,
  {api}`Ideil.Engine.SketchAnswer`, {api}`Ideil.Engine.LoftAnswer`,
  {api}`Ideil.Engine.FeatureAnswer`, {api}`Ideil.Engine.FeatureJson`,
  {api}`Ideil.Engine.WriteAnswer`,
  {api}`Ideil.Engine.StepAnswer`, {api}`Ideil.Engine.PrintAnswer`

  The answers of a CAD worker: the list of the solids of a document, and the scene and the picture
  of one solid. The answers about the source text of a scene, about a sketch,
  about the kinds of a loft and about the features of a part. The edits that change the features,
  and the STEP file of a solid.

: {api}`Ideil.Core.CadFeature`, {api}`Ideil.Project.CadFeatures`, {api}`Ideil.UI.CadFeatures`,
  {api}`Ideil.UI.RunCadFeatures`, {api}`Ideil.UI.RunCadTree`

  The features of a part. The types that the worker and the view share. The check of an answer
  against the text. The faces of a feature. The commands that show the part up to a feature. The
  rows of the CAD layout, with the state of each feature, and the one selection of rows and picture.

: {api}`Ideil.Core.CadOps`, {api}`Ideil.Core.CadWrite`, {api}`Ideil.UI.RunFeature`

  The table of the operations that make features. The changes that can be asked for, and the checks
  of the edits that come back. The way of a change from a command to one undo step of the document.

: {api}`Ideil.Project.CadWorker`, {api}`Ideil.Project.CadScene`

  The supervisor of the CAD worker of a document, the folder of its files, and the decoding of a
  scene.

: {api}`Ideil.UI.CadCamera`, {api}`Ideil.UI.CadPane`, {api}`Ideil.UI.RunCad`

  The orthographic camera of a CAD view, its standard views and its fit. The state of a CAD view:
  its versions, its solids, the preview and the refined picture. The view projects edges once
  per scene and basis and skips segments with a hidden endpoint. The CAD view tabs.
  The design is in {file}`docs/design/cad-view.md`.

: {api}`Ideil.UI.CadPart`, {api}`Ideil.UI.CadPick`, {api}`Ideil.UI.CadSelect`,
  {api}`Ideil.UI.CadLinks`, {api}`Ideil.UI.CadColor`, {api}`Ideil.UI.CadLoad`,
  {api}`Ideil.UI.CadFill`, {api}`Ideil.UI.CadWords`

  The faces and edges of a scene with their names. The part under the pointer. The selection. The
  source text that made each face. The colors of the parts. The order of coarse and settled scenes.
  The marked faces over a picture of the CPU. The names of the parts in words.

: {api}`Ideil.UI.CadBodies`, {api}`Ideil.UI.CadBodyColor`, {api}`Ideil.UI.RunCadBodies`

  The bodies of a part. The bodies that the view hides, and their rows for a list. The colors in the
  text of the `#cad` command, read and written. The commands that show, hide and color a body.

: {api}`Ideil.UI.Form.Basic`, {api}`Ideil.UI.Form.TextField`, {api}`Ideil.UI.Form.Geo`

  The form of an operation as a value: its fields, their values and checks, the text of one field,
  and the places of its parts. {file}`docs/design/form.md` has the rules.

: {api}`Ideil.UI.FormHost`, {api}`Ideil.UI.FormPlace`, {api}`Ideil.UI.PxForm`,
  {api}`Ideil.UI.RunForm`, {api}`Ideil.UI.FormOp`, {api}`Ideil.UI.FormAnswer`

  The open form in the window: below a row of the document or over the picture, its painting, its
  keys and picks, the form of an entry of the table of operations, and the place where its answer
  arrives. A form writes nothing to the document. It asks the writer for a change, and closes when
  the change is made.

: {api}`Ideil.UI.FormEdit`, {api}`Ideil.UI.RunFeatureOps`, {api}`Ideil.UI.PxBegin`

  The values of a form from the text of a feature, and the change of the text from the values. The
  commands that make, edit, rename, move, switch off and delete features. The buttons in the picture
  of an empty part.

: {api}`Ideil.Core.CadPicks`, {api}`Ideil.Core.CadPickTerm`, {api}`Ideil.UI.FormPick`,
  {api}`Ideil.UI.FormFix`

  Edges and faces picked by clicks. The CAD worker gives the pick to write for each of them. Picks
  as terms of the document and in words. What a form takes for one click. What the form offers when
  leancad refuses an operation, such as the largest radius that fits.

: {api}`Ideil.UI.RunRowDrag`

  A feature taken by the header of its row to another place in the part: the place where it lands,
  and the change that it asks the writer for.

: {api}`Ideil.UI.CadPreview`, {api}`Ideil.UI.RunCadPreview`, {api}`Ideil.UI.CadDiff`,
  {api}`Ideil.UI.CadDrawn`, {api}`Ideil.UI.PxCadPreview`

  The preview of the open form in the picture: how far it is, its course from the values of the form
  to a scene, what differs from the scene of the document, the pane that is drawn, and the label
  over the picture.

: {api}`Ideil.UI.CadLayer`, {api}`Ideil.UI.CadInput`, {api}`Ideil.UI.RunCadCamera`,
  {api}`Ideil.UI.RunCadSelect`, {api}`Ideil.UI.Ring`, {api}`Ideil.UI.RingSets`,
  {api}`Ideil.UI.RingIcons`, {api}`Ideil.UI.RunRing`

  The place of the pointer in a CAD view. The order of the layers that get it: a ring, a sketch, the
  camera, the selection. The layer that takes a press gets each event until the release. The camera,
  the selection and the rings as layers. The commands on each ring and their icons.

: {api}`Ideil.UI.CadLayoutState`, {api}`Ideil.UI.State.CadLayout`, {api}`Ideil.UI.RunCadLayout`,
  {api}`Ideil.UI.Ribbon`, {api}`Ideil.UI.PxRibbon`, {api}`Ideil.UI.CadPrint`,
  {api}`Ideil.UI.RunCadPrint`

  The CAD layout: the text at the left, its picture at the right, and one row of commands above. The
  ordinary window, which comes back when the layout is switched off. The table of the row, and its
  drawing. A new part, and the exports for other CAD programs and for
  3D printers with the results of their checks.

: {api}`Ideil.UI.PxCorner`, {api}`Ideil.UI.PxPlanes`, {api}`Ideil.UI.SketchPlane`

  The corners of the picture: the sign of the axes and the buttons of the camera. The planes that a
  form can take, computed for the picture and drawn in it.

: {api}`Ideil.UI.CadSketch`, {api}`Ideil.UI.CadSketchKind`, {api}`Ideil.UI.RunSketch`,
  {api}`Ideil.UI.SketchEdit`, {api}`Ideil.UI.SketchShape`, {api}`Ideil.UI.SketchBar`,
  {api}`Ideil.UI.CadReady`, {api}`Ideil.UI.CadLoftKind`, {api}`Ideil.UI.RunLoft`,
  {api}`Ideil.UI.SketchDraw`

  The sketch that a CAD view shows, its kinds of parts, and its layer. The changes of the source
  text that a gesture makes, also when it writes several statements. The place of a sketch on the
  screen, and its state in words. The row of tool buttons over a sketch. The list of the parts of
  the view that are complete: the palette does not show a command of the others. The kinds of a
  loft, and the change of its call in the source text when one is chosen.

The shell of the view ({api}`Ideil.UI.App.Cad`) is in
{ref "arch-ui-shell"}[the chapter on the shell], its drawing ({api}`Ideil.UI.PxCad`) in
{ref "arch-ui-chrome"}[the chapter on the pixel chrome], and the 3D pass in
{ref "arch-gui-render"}[Rendering].
