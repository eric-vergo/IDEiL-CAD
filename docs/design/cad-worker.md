# The CAD worker

A document whose solids a viewport shows gets a second engine process, its **CAD worker**. It runs
the same program as the document's main worker, on the shared runtime, so the kernel that comes
with the app (`LeanKernel`, with `CadView`: `docs/design/bundled-libraries.md`) runs natively in it,
and it elaborates the same text. It answers thirteen requests: the list of the document's solids, the
scene of one solid, leancad's picture of one solid, which source text made each face of a scene, a
sketch, the numbers of a sketch while a point is dragged, the kinds that a loft can have, the
features of the part, the state of one feature (`docs/design/cad-features.md`), the faces and edges
that the source names, the edits of the text that change the features, the STEP file of one solid,
and the files of one solid for a 3D printer.
leancad's computations cannot be stopped, so the worker never bounds them itself; its supervisor, on
the side of the GUI, ends the whole process when an answer would be stale or late, and starts a new one for the next request. The main
worker is never touched.

The code:

- `Ideil/Engine/CadAnswer.lean`: the worker's answers; `Ideil/Engine/LinksAnswer.lean`,
  `Ideil/Engine/SketchAnswer.lean`, `Ideil/Engine/LoftAnswer.lean` and `Ideil/Engine/WriteAnswer.lean`:
  those about the source text, about a sketch, about the kinds of a loft and about changes of features;
  `Ideil/Engine/FeatureAnswer.lean`: those about the features; `Ideil/Engine/StepAnswer.lean`: the
  STEP file; `Ideil/Engine/PrintAnswer.lean`: the files for a 3D printer;
- `Ideil/Engine/Worker.lean` (`Args.cad`, `--cad`), `Ideil/Engine/Protocol.lean` (`Req.cadSolids`,
  `Req.cadScene`, `Req.cadPicture`, `Req.cadLinks`, `Req.cadSketch`, `Req.cadDrag`, `Req.cadLoft`,
  `Req.cadFeatures`, `Req.cadState`, `Req.cadEdit`, `Req.cadStep`, `Req.cadPrint` and their
  answers),
  `Ideil/Engine/Supervised.lean`
  (`Handle`: the requests that are not `Engine` fields, and an immediate end of the worker);
- `Ideil/Project/Engines.lean` `createCadWorker`: the worker of a file, its project resolved as for
  the main worker;
- `Ideil/Project/CadWorker.lean`: the supervisor (`Session`), the folder of the files and their
  reading; `Ideil/Project/CadScene.lean`: a scene answer decoded, and the answers about links and
  sketches with every place and range checked (`checkLinks`, `checkSketch`);
  `Ideil/Project/CadFeatures.lean`: the same for the features (`checkFeatures`);
- `cadview/CadView/Cad/View.lean`: what the worker evaluates in the user's environment (the
  conversion of a boundary to a scene, the picture and its frame);
- `EngineTestMain.lean` `--cad-session`: the engine program's test build drives a session as the
  GUI does, for the engine suite.

## The worker

The worker is `ideil-engine --serve --cad` behind the shared-runtime launcher, with the project's
search path, plugins and options as the main worker gets them. Two things differ:

- **`#cad` only records.** The worker elaborates with the option `cad.evaluate` false (set as
  `weak.cad.evaluate`, so a file that does not import `CadView` is not refused for an unknown
  option). `#cad` then adds its definition and its record (`docs/design/cad-command.md`, "The record
  for other tools") and evaluates nothing, so the solid is computed once, on request, in a process
  that can be ended. It still decides, as the main worker's `#cad` does, whether the term may be
  evaluated at all (for every reason that `#cad`'s error gives: a proof that rests on `sorry` or
  another axiom, a scan stopped at its budget, a declaration that Lean's kernel does not accept
  again or was not asked to check, a name of the compiler's own code), and keeps the words of that
  error in the record.
  The main worker's `#cad` messages are unchanged.
- **The CAD requests.** The worker keeps the version and text it was last given. It answers a
  request for version `v` only when its engine states `v` as finished (`EngineStatus.finished`)
  before and after it reads the environment and the text, and the text is `v`'s (`CadAnswer.envAt`);
  otherwise it answers an error, and the supervisor never takes an answer for another version.

What the worker evaluates comes from the packages `cadview` and `sketch`, in the user's environment:
the entry points of `CadView.Cad.View` (`solids`), of `CadView.Cad.SeveralView` (`scene`,
`picture`), of `CadView.Cad.Source` (`links`), of `CadView.Cad.LoftKind` (`view`), of
`CadView.Cad.Feature` (`list`, `state`), of `CadView.Cad.Write` (`write`), of
`CadView.Cad.SeveralStep` (`files`, STEP files with what leancad's check of each gave), of
`CadView.Cad.Print` (`files`, STL and 3MF files, see [the files for 3D printing](cad-print.md)) and of
`SketchView.View`. The engine executable loads the CAD libraries for the file's import of `CadView`.
Their entry points use arguments and results of types of Lean's core library. The worker evaluates
an entry point only when it is declared in the module that its name begins with, one of
`CadAnswer.entryModules`, with exactly the type that the answer states (`entryRefusal`); a file
that defines a constant of that name elsewhere, or of another type, gets an error. A scene or a
picture is made of the definition of a `#cad` record of the document, declared with the type
that its record names, the type at which it is evaluated, or of another definition of the document
that is one solid, opened with every check of `#cad` (`View.openedAs`). Neither is made of a
definition that `#cad` refuses to evaluate: for such a solid the request fails with the words of
`#cad`'s error ("#cad does not evaluate this solid: pickedSize uses sorry. …"), so a false proof
neither draws a solid of a case that does not exist nor ends the worker (`View.shapeOf`). The
evaluation is an `implemented_by` (`evalEntry`, run as `evalEntryUnsafe`), so the proofs check holds
`Ideil/Engine/CadAnswer.lean` pinned whole by its digest and both declarations on its list of
allowed replacements (`docs/design/proofs-package.md`): a change of that file moves those pins.

- **Solids.** One per `#cad`, in the order of the commands: the definition that holds the term,
  whether it is a `Res`, and the term's range. The record's offsets count the bytes of the text that
  Lean reads, the document with its line endings made LF; the worker turns them into lines and
  columns of that text (`CadAnswer.positions`, one pass), which are the document's lines and
  columns also when it has CRLF line endings, and gives no range for an offset that does not fall on
  a character.
- **Scene.** `View.sceneOf` tessellates leancad's boundary (`Brep.make`) at the requested
  deviation as described in [the mesh design](cad-mesh.md). A request carries the number of
  equal divisions of the longest side of the recipe box. The GUI requests 250 and then
  1,000 (`Ideil.UI.Cad.Load`). This makes the drawing independent of model units. Without a box
  the scale is one model unit.
  The scene's box tightly encloses its vertices and edge points. The viewport treats every
  part as approximate regardless of the labels in the file. The sample plate has eight faces,
  sixteen edges and a box from (0, 0, 0) to (4, 2, 1/2).
- **Several bodies.** The entry points for scenes and pictures are `CadView.Cad.SeveralView.scene`
  and `picture`; they hand a single solid to those of `View`. A part of several bodies is drawn body
  by body, side by side. The first scene of a part goes out when all bodies are ready, or 300 ms
  after the start (`patience`) with at least one, and names the others as pending; the GUI asks
  again. The request names the keys of the bodies that the GUI has at this resolution, and the scene
  leaves out their geometry. A key is made of two hashes of the bytes of the recipe (`keyOf`); two
  recipes with the same key would show an older drawing, never another number or label. The recipes
  and boundaries of the last part are kept as for a single solid. After an edit the whole part is
  evaluated again, then only the bodies with a new key are drawn.
- **Two scenes, one boundary.** `View.scene` keeps the recipe and the boundary of its last request, or the
  reason why there is none, so the second scene computes only its triangles. The key is the environment
  itself (the same object, which stays alive while it is kept) and the definition, so an edit never finds
  an older boundary. One boundary is kept, and a request about another solid drops it before it computes.
  `#cad` does not read it. When the scene at 1,000 is over the budget or late, the coarse one stays on the
  screen with the reason.
- **Space.** Before sampling, `View.budget` reserves the fixed records and the maximum
  message. For each whole chart it runs the same grid calculation as the triangulation.
  A doubly periodic grid with `u × v` cells has `uv` vertices and `2uv` triangles.
  With two poles there are `u(v−1)+2` vertices and `2u(v−1)` noncollapsed triangles.
  Five concentric hollow spheres at 5,000 divisions need ten 512 × 256 grids, exceeding
  the file, vertex and triangle limits. They are refused before any grid is allocated.
  For trimmed faces the early estimate counts two vertices and two triangles for each
  chord sample, plus 16 vertices and 32 triangles per division on a curved face.
  The latter allowance reflects the quadratic dependence of error on step length.
  This estimate can reject a drawing that would fit. If it undercounts, the remaining
  space limits each sampling step, polygon and refinement round by count and by bytes.
  Shared edges are charged once as polylines and corners again for each incident face.
  The fallback reserves 97 points for an analytic curve or two ends and all knots of a
  traced arc. The encoder checks the actual scene against the format limits.
- **Picture.** `CadView.Cad.Cast` uses leancad's ray tracing with explicit view and up directions.
  The worker checks the two unit vectors and their orthogonality and accepts 1 to 1024 pixels per
  side. The answer gives the PNG and its own frame of thirteen binary64 words. The picture uses
  the box of the recipe, which may be larger than the solid. The frame gives the axes `right`, `up`
  and `view`, the centre `x`, `y` along `right` and `up`, half the picture's width `half` and the
  pixel width `step`. The pixel in column `i`, row `j` (from the top left, from 0) shows the line of
  sight along `view` through `right * (x - half + (i + 1/2) * step) + up * (y + half - (j + 1/2) *
  step)`. The worker keeps one encoded scene (at most 64 MiB). A picture request naming its
  SHA-256 must match its version and declaration too. The supervisor may replace an idle worker.
  On a cache miss the replacement regenerates the scene at the editor's default deviation and
  checks the hash. A mismatch refuses the picture. The plugin decodes the matching bytes and returns
  a visibility digit per point, at most 2²⁰ digits on the 16 MiB answer line. A request without
  a scene takes no marks. The supervisor checks the answer's version, scene hash, digit alphabet
  and count, frame finiteness, unit axes, handedness, requested camera and pixel spacing.
  See `docs/design/cad-view.md` for projection and depth.

The worker writes a scene or a picture into the folder that the request names, as
`<sha256>.scene` or `<sha256>.png` (`Ideil.Rt.IO.writeDurable`: a temporary name created
exclusively with mode 0600, renamed into place), and answers with the hash, the size and the
version.

## The supervisor

`Ideil.Project.CadWorker.Session` supervises one document's worker:

- **On demand.** Opening a session starts nothing. The first request starts the worker with the
  newest text (`Session.ensure`); `Session.close` ends it when no viewport needs it.
- **Newest request only.** A request waits for the one in flight and gives up when a newer one came
  meanwhile. While it waits for the elaboration, it follows the document to its newest version.
- **Imports.** The worker asks Lake before it imports the CAD library, as each engine does
  (`project-settings.md`, "The question before an import of `CadView`"). While Lake does not confirm
  the import, a request fails with the reason, and the next request asks again with a new worker.
  In a project with a CAD library of its own that is not built, the reason names that copy.
  This is also so when the lookup for the worker ended with a warning: the worker starts, does not
  import the library, and knows the files that it waits for.
  Within a request the session replaces a worker once (`Session.ready`): one from before a change of
  the project, one whose project changed while it worked, and one whose setup is not the one that Lake
  gives now. A scene from before a refusal is not current. `Session.stale?` tells the viewport that a
  new request can get another answer about the same text.
- **Stale.** When the document moves on while a scene or a picture of an older version is computed,
  `Session.update` ends the worker at once (`SIGKILL` through `Supervised.Handle.kill`). The request
  fails as stale, and the next one starts a new worker. An answer is also refused when the document
  moved on between the answer and its reading.
- **Late.** A scene or a picture gets at most `Config.sceneMs` (120 s), another answer
  `Config.lateMs` (30 s), the list of solids 20 s, the elaboration 300 s. Past its bound the request fails and the supervisor ends the worker. The time of
  the import does not count for the elaboration: while the worker imports, the session looks once a
  second at its CPU time and its memory (`Progress.look`), and the 300 s count from the last look that
  found one of them moved. So an import from a slow disk is waited for, one that stands still for 300 s
  is ended, and one that is not over after 30 minutes is ended too (`Config.importMs`). Meanwhile
  `Session.loading` says what the request waits for, Lake's lookup or the import, and the view shows it
  after 2 s: "loading Mathlib and the other imports (6291 modules)… 45 s. The first time this can take
  minutes." The import is over when the worker states a line above the first as in elaboration. The 30 s
  are twice the slowest sample, rounded up: leancad's picture of 512 pixels of the sponge of level 2
  in a ball took 11.6 s on an idle machine and 13.1 s under load; its scene took 0.7 s.
- **Body by body.** A request for the scene of a part of several bodies without `whole` is answered in
  about a second (`CadView.Cad.SeveralView.pollMs`), with the bodies that are drawn by then, or with
  `CadView.Scene.workingText` while the bodies are not known yet. The evaluation and the drawings go on
  in the worker, and the next request finds them, so edits and OK get their turn in between.
  `Session.drawing` says what is being drawn. While it does, a newer text ends the worker as it does
  within a request. The bound counts from the last body that came: after `Config.bodyWaitMs` (10
  minutes) without a further one the worker is ended (`Session.drew`). It is long because the user sees
  how many bodies are there and can stop. The state of the part that was drawn last uses what its
  scene has evaluated (`SeveralView.evaluated?`). The bodies of the last request serve another text
  too, when the term of the part, all that it reaches in the file and the code of that are the same
  over the same import: the key of the measures (`CadView.Cad.memoKey`) says so.
- **Ended by itself.** A worker that ends while it elaborates (the folder's code exits, a stack
  overflow, the system ends it for its memory) fails the request at once with the reason
  (`Supervised.Handle.ended?`), not at the elaboration bound: the exit that the supervised engine
  reports, with the exit code and the tail of stderr (for a stack overflow, what Lean wrote about
  it). A request for a scene or a picture that the end cuts short gets it too. That report waits
  for the end of the worker's output. When another process holds the output open, the exit code
  alone is the reason, once it is `Supervised.exitReportMs` (1 s) old. A worker that ended while it
  was idle is replaced by the next request (`Session.ensure`), also in the time before that report
  (`Supervised.Handle.hasEnded`).
- **The pipes stay the worker's.** Before it reads a request, the CAD worker, like the main worker,
  moves the two pipes of its protocol off descriptors 0 and 1, to descriptors that no child gets
  (close-on-exec,
  `Ideil.Engine.Worker.protocolFds`); 0 then reads `/dev/null` and 1 writes to stderr. Otherwise a
  process that the folder's code starts with the default streams of `IO.Process.spawn` would hold
  them: the worker's output would stay open after its end, a write to a killed worker would stay
  blocked for as long as that process lives, and the process could read or write lines of the
  protocol.
- **The end does not depend on the worker.** Every end is the supervisor's `SIGKILL`
  (`Supervised.Handle.signal`), sent before anything takes a lock. The rest of the end (the
  requests failed with the reason, the engine's shutdown) runs in a task of its own
  (`Session.endWorker`), so a close, Stop Trusting (which runs on the UI thread) and the quit return
  at once, whatever the worker or the processes it started do. Once the worker has ended, a write
  that waited for it fails, because nothing else holds the worker's input, and frees its locks. A
  text handed to the worker that the worker does not read within `Config.writeMs` (10 s, the bound
  of the external engine's writes) ends the worker (`Client.Link.watchWrites`); the request then
  fails with that reason. Not covered: native code of the folder (a plugin of its project) can give
  a child the protocol's descriptors on purpose. That child can hold a write to the worker, and the
  requests of the session behind it, until it ends; the close, Stop Trusting and the quit still
  return, and the worker itself is ended.
- **Shutdown record.** The session records the process id of each worker it ends. A connection
  can be detached before the session closes. The supervisor keeps its process id reference,
  which identifies the child at launch and the worker after its `hello`. Each start reserves
  its own place before the trust check and supplies its own reference on success. A late
  message can only update its own reference. Normally only the latest start is kept.
  Before the signal, `Supervised.Handle.observeShutdown` selects that start and begins keeping
  all replacements as well, in one atomic operation. An edit already underway can change the
  imports and replace the worker even during cleanup. Once engine shutdown prevents further
  starts, the cleanup task records all the ids in order and releases the references.
  A missing id cannot confirm an exit. Only the live connection is used to signal the worker.
- **Closed while it starts.** A close, also the one of **Stop Trusting**, can come after the session
  asked for a start and before it holds the worker. The session reads `closed` again once it holds
  the worker, and the close and the start each take the worker from `running` before they end it,
  so exactly one of them ends it, in either order.
- **Versions.** Each answer names the version it describes (`Answer.version`). `Session.isCurrent`
  tells a viewport whether the answer still describes the document, the session is open and the
  folder still trusted. The caller gives each new text a version greater than any before
  (`Session.update`): a text under a version that the worker already has is not handed over.
- **Threads.** `Session.solids` and `Session.fetch` wait up to their bounds, and `Session.update`
  can wait up to `Config.writeMs` while it hands a text over: callers run them off the UI thread.

A new worker reached its first finished elaboration of the samples 0.7 to 0.9 s after its start,
the import of `CadView` with the kernel's plugin included; that is the cost of each restart.

## Trust

The engine gate of the document's folder and of the place at which the text was read
(`EngineBridge.engineGate`; each version has its place, `DocVersion.readAt?`) is asked before each start of
the worker (by the session, and again by the supervised engine, `Supervised.State.gate`), before
each text that is handed to it (`Session.handOver`; a refusal ends the worker), and again before an
answer is given. A folder that trust refuses gets no worker and no geometry: the request fails with
the gate's refusal before any process starts. **Stop Trusting** ends the CAD workers too:
`EngineBridge.stopRefused` calls `CadWorker.stopRefused`, which closes each session whose folder
trust now refuses, and so ends its worker, also one that is still starting ("Closed while it starts"
above). A quit closes every session and removes the folder of the
files (`CadWorker.closeAll`).

## The worker of a preview

The preview of an operation has a session of its own (`Ideil.UI.App.CadPreview.sync`), the same as
that of a CAD view: the same gate before the start and before each text, the same evaluation, and the
same checks of what it answers. `stopRefused` and `closeAll` end it like the others. The app has at
most one. It opens with the form, ends with it, and does nothing but previews, so a value that is
typed anew never ends the worker of the document. A request about an older value gets 400 ms to end by
itself before `Session.update` ends the worker for it (`Cad.Trial.graceMs`). See
`docs/design/form.md`, "The preview".

## The files

The folder and the names follow `docs/design/cad-scene-format.md` ("Where the files live"): the
folder `cad-scenes` of IDEiL's cache folder, a folder `<pid>-<random>` of this instance in it with
mode 0700, held open by its descriptor, and the folders of instances whose process is gone removed
when it is made. Pictures are kept there in the same way as `<sha256>.png`.

The session treats the answer and the file as untrusted. It takes only the hash, refuses one that is
not 64 lowercase hex digits, builds the name itself, reads the file relative to the held descriptor
(a regular file, no link, without blocking, at most 64 MiB for a scene and 16 MiB for a picture),
compares the SHA-256 of the bytes with the hash, and hands on bytes, never a path. A folder moved or
replaced while IDEiL runs gives no more geometry. The other values of an answer are checked as
well: a picture's frame must be thirteen finite numbers with a positive half width and pixel width,
and a solid's range is kept only when it is a range of the document's text. The file of a refused
answer (a wrong hash, a frame refused, trust withdrawn or the document moved on after the read) is
removed at once unless another session uses it. A file that is not there is asked for again at
most `Config.reasks` (3) times; then the request fails with the message that the file did not
appear. Each file is counted per session that uses it and removed when none does
(`Session.release`, `Session.close`). The bytes of a scene are then decoded by the bounded decoder
(`Ideil.Project.CadScene`, `CadView.Scene.decode`); a picture is read as an image is.

`Ideil.Project.CadScene` imports the scene format. The editor's programs link the format's modules
for the CAD view (`docs/design/cad-view.md`), and `scripts/product-check.sh static` admits exactly
those in them and no module of `cadview` in the engine's programs
(`docs/design/bundled-libraries.md`, "Two copies in one process").

## Cost

Measured with the samples of `samples/`: the worker's own memory (`/usr/bin/footprint`) is about
620 MB after the elaboration of the plate or the sponge, and grows by 10 to 20 MB with a scene and a
picture of 512 pixels. Its resident memory is up to 1.9 GB. It also counts the clean mapped `.olean`
files (the import of `CadView` brings Lean's elaborator), which the system shares with the main
worker of the same file. What keeps the cost down: no process until a viewport asks, the end of the
process when no viewport needs it (`Session.close`) or when its answer would be stale or late,
`#cad` evaluating nothing in it, files removed when no view uses them, and a small start.

A worker makes two imports, one for the start of the command (`cad-measurement.md`, "Lifetime and
use of results") and one for the file. Lean maps a compiled module at one fixed address. When a
second import reads the module again, it gets a copy in the worker's own memory. So the start
imports only `CadView.Cad.Start`, which needs the modules of `Lean.CoreM` and no others. With the
module of the command in its place the worker's own memory is about 2.5 GB. The main worker of a
file that measures has the same two imports and the same cost. `tests/engine/cad_hosts.py`, group
`start-memory`, holds both under 800 MB. The built-in engine has no compiled code of the library. It
starts from the module of the command and has the copy.

These numbers are those of the samples, which import `CadView` only. A document that imports
Mathlib makes its CAD worker import Mathlib too (2 to 6 GB, as for the main worker), and the worker
elaborates the document again after each edit while a viewport is open.

## Tests

The engine suite's lane `cadworker` (`tests/engine/run.sh`) runs `ideil-engine-hooks --cad-session`
on the samples, with the shared-runtime worker as the app runs it: the list with the plate's range,
the same range and scene for the plate with CRLF line endings, the scene decoded (16 approximate edges,
eight approximate faces with triangles, a bound and the box), an excessive resolution refused,
a cut with unavailable triangles named in the scene, the picture read
as a PNG of the asked size with its frame, an answer current until an edit, a constant that no
`#cad` recorded refused; two solids that rest on `sorry` (a case that does not exist, a read far
past the end of an array) listed, with `#cad`'s words instead of a scene or a picture of either,
and the worker still running; an edit while the sponge's picture is computed (the worker gone at once,
the request stale, the next one answered by a new worker), a bound of 2 s (the worker ended, the
next request answered); an empty trust store (no list, no scene, and the record of starts without a
worker), Stop Trusting of a trusted folder (the worker gone, the session closed, one start in all);
a file whose bytes do not match its hash refused, for a scene and a picture; a file that never
appears asked for three more times, then a plain message; a file name that is not a hash (a path,
upper case, 63 or 65 digits) refused before anything is opened; a close and a Stop Trusting while
the worker starts (the test fault `cad-start-pause` holds the session between the start of the
process and the record of the worker), each ending that worker; a document whose code stops its own
process (`SIGSTOP`) after it has written a mark: a text of 247 KB handed to it returns after a write
bound of 2 s with the worker ended and the request failed with that reason, and a close while such a
text waits (with a write bound of 60 s) ends the worker at once; the close also with a process that
the document's code starts with the default streams and that lives on for 40 s, with the worker of the
app (the text's write fails at the worker's end) and with the hooks' worker and its protocol kept on
0 and 1 by the test fault `worker-keep-stdio` (the close still returns at once); a document whose code
kills its idle worker, the next request answered by a new worker.

The selection `cadends` runs the part of that lane about a worker that ends while it works: a document
whose code overflows the stack, its request failed with that reason; a document whose code ends the
worker while it elaborates, its request failed at once with the exit code, also while a process that
the document's code started with the default streams still runs, with the pipes moved and with them
kept on 0 and 1; and a worker that ends while a picture is in flight and such a process runs. There
the end of the output fails the request, so with the pipes kept the request waits for its bound. The
process also states its own streams: `/dev/null` as its input and the worker's stderr as its output.
Whether an end is noticed at once is read from the order of events (the process still runs), not
from a clock, so the load of the machine does not decide it. Such a process also runs when a worker
that ended while it was idle is replaced. The faults of the session are the test faults
`cad-file-alter`, `cad-file-vanish` and
`cad-start-pause` of `Ideil.Rt.TestHooks` (`fault`), which only the test build reads. Each of these
checks fails with its mechanism taken out: the stale end, the late end, the hash, the label, the
name check, the second read of `closed`, the signal before the lock, the write bound, the check of a
worker that ended, the exit code, the end in a task of its own, the move of the pipes and the check
of an idle worker.

The `cadretire` lane compares each shutdown record with the process id seen while the worker
was connected. It changes an import to replace the process, shuts the engine down before
closing the session, and checks a restart refused after trust withdrawal. It resumes an import
edit just before the signal and, separately, between the cleanup task's kill and engine shutdown.
In each case the original process and the replacement must both be gone. The test waits for
cleanup up to its bound, reporting incomplete evidence if cleanup is still pending. It also
withdraws trust or edits the document during a picture request. The old picture must never appear.
After the edit a new worker must return a current scene.

## Alternatives not taken

- **Geometry from the main worker.** One process less, but ending a computation that would be
  stale or late would end the document's checking with it.
- **The worker's `#cad` evaluating as in the main worker.** The solid would be computed twice, and
  in the elaboration, which an edit restarts.
- **The worker bounding its own work.** leancad cannot be stopped, and a worker that runs the
  folder's code cannot be relied on to stop.
- **Scenes over the protocol's pipe.** A line of the protocol is at most 16 MiB and JSON; a scene is
  up to 64 MiB of binary numbers. The file named by its hash also lets two views share it.
- **Passing a path in the answer.** The GUI would read where the folder's code says; it builds the
  path from the hash and its own descriptor instead.
