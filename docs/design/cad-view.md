# The CAD view

A CAD view is a read-only tab that shows one solid of a Lean document whose `#cad` commands make
solids (`docs/design/cad-command.md`). The view draws triangles and edges on the GPU when possible.
It can also show leancad's ray-cast picture with the solid's edges over it. The geometry comes from the document's CAD worker (`docs/design/cad-worker.md`), a second
engine process that elaborates the same text. Everything the view shows is approximate.

The modules: `Ideil/UI/CadCamera.lean` (the camera), `Ideil/UI/CadPane.lean` (the view's state and
geometry), `Ideil/UI/RunCad.lean` (the reducer: open, follow, answers, keys, mouse),
`Ideil/UI/PxCad.lean` (the lines in pixels), `View.drawCad` and `View.cadImages`
(`Ideil/UI/View/Editor.lean`), and the shell's side, `Ideil/UI/App/Cad.lean` and
`Ideil/UI/App/CadLive.lean`. The GUI uses `IdeilGui/CadGpu.lean` for scenes with triangles.

## The tab

**CAD: Open CAD View to the Side** (the palette, the View menu, and the editor's context menu of a
Lean file with a `#cad` command) opens the view of the active Lean tab in the other editor group,
as **Markdown: Open Preview to the Side** opens a preview, and as VS Code opens its previews. With
the cursor on the line of a `#cad` command, that command's solid is shown first; the second row of
the view lists the document's solids by the line of their command (`line 28`), and a press on one
shows it (`[` and `]` step through them). The tab is `CAD: a.lean`, with the path `a.lean ▸ CAD view`, no engine, no git marks and no
check state (`TabCheck.tabCheck?` gives none for a tab that is not text, so the double tick's
theorem is untouched). The toolbar has **Front**, **Top**, **Right**, **Iso**, **Fit** and
**Refresh**, also as commands (**CAD: Front View** and so on); a standard view also fits the solid, as
**Fit** does. Esc closes the view; `f` fits.

The commands are GUI only: the terminal draws no picture. `State.cadViewOpen` says whether a CAD
view is open, and `State.activeCadView?` which one the focused group shows: what a 3D input device
steers.

A tab and not a panel: the view belongs to one document and follows it, as a preview does; it takes
the editor's room, sits beside its document in a split, and closes with Esc or its tab's ×; two
documents can each have a view open. A panel would be one view for whichever tab is active, and
would share its room with the terminal and the problems.

## Versions

The view keeps a version of its own (`Cad.Pane.version`), one more for each text it takes from its
document; it never hands the tab's own version to the worker. The text is taken 300 ms after the
last edit (each edit moves the time on, so a text is taken once typing pauses), and when the document's tab is another tab (closed and opened again: another
`EditorDoc.uid`), whatever its edit generation, so two texts never share a version. The session
needs a version greater than any it was given (`Session.update`).

An answer counts only for the version it names: the reducer drops an answer for another version
(`RunCad` `cadListedMsg`, `cadSceneMsg`, `cadPicturedMsg`), and the shell's task drops one that
`Session.isCurrent` no longer holds, before its picture enters the picture store. From an edit on,
the last picture and edges stay on screen, the lines dimmed, and the status row starts with "Out of
date"; the new answer replaces them. When no tab holds the document (its tab was closed, or its
file renamed), the view keeps the last text it took and its status row starts with "The document's
tab is closed"; a tab of the document opened again is a new text.

The solid shown first is that of the `#cad` command on the cursor's line (a line that starts with
the token `#cad`): the solid whose term starts on that line, else the first whose term starts on a
later line with no other `#cad` command between. The status row names the solid by the line of
its term, or by its place in the solids row ("solid 2"), never by the worker's name of it, which is
the folder's text; the solids row shows the last part of that name, at most 40 characters.

## Threads

The shell holds one session per open view (`App.CadLive`). Each tick (`App.Cad.sync`) opens the
session of a new view (behind the folder's engine gate), hands a new text to it in a task of its
own (`Session.update` writes to the worker and can wait for it), and, when the session has the
view's version and no request is under way, runs the view's next request in a task of its own
(`IO.asTask (prio := .dedicated)`): the list of solids, then the scene of the solid shown, then
its picture along the camera's direction for the CPU path only (`Cad.Pane.next?`). The answer comes back as a message to
the reducer. Nothing of the worker runs on the GUI's thread. A request that failed is not asked
again for the same version, solid and direction; **Refresh** asks again.

The session of a closed view is closed, which ends its worker. A view that is open but not shown
(another tab of its group in front) keeps its session and its worker, so that showing it again
needs no worker restart. A mesh evicted while hidden uploads again when shown.

## The worker's answers are not trusted

The session reads each file through its own folder's descriptor, by the hash the worker names
(64 lowercase hex digits, else refused), compares the bytes with the hash, and bounds them (64 MiB
for a scene, 16 MiB for a picture); a picture's frame must pass `frameOk`; a file missing after
the re-asks fails with `missingText` (`docs/design/cad-worker.md`). The view takes the session's
answer only through `Session.fetch`, `Session.solids` and `Session.isCurrent`, and releases each
answer's file once its bytes are taken (`Session.release`).

Then the view's own checks (`App.Cad.answer`, `checkPicture`):

- a scene is decoded by the bounded decoder (`Answer.scene`), in the request's task;
- a picture is taken only when the width and height that its PNG header gives (`Answer.pictureSize`,
  `Image.probe?`, which reads the header only) are the size asked for, before anything decodes it,
  and when its bytes and pixels are within the picture store's bounds (`ImageSource.maxInput`,
  `Image.withinBudget`). The bytes go to the picture store (`ImageStore`) under their SHA-256 and
  `.png`; the GUI decodes them when it draws them, and the store keeps a view's last two pictures;
- the solids' names are written visible-safe (`Screen.safeText`), and the worker's words, of a
  refusal or of a scene's message, are written on a row of their own after `CAD worker:`, cut to 300
  characters and made visible-safe: never in the place of the view's own label.

A folder that workspace trust refuses gets no worker (the gate refuses before a start) and no
picture; the view says that nothing in the folder is evaluated, and asks again on **Refresh**, for a
folder trusted since.

## The 3D pass

Each visible CAD tab with triangles uses the Metal pass before the GUI composes the frame.
The pass shades the faces, draws visible edges with depth testing and skips hidden edges
(alpha zero). A second overlay would draw hidden edges over solid faces, so the CPU overlay
stays empty. The background and edges use the editor background and text colors. The scene's
message names kinds of faces without triangles. An edit leaves the old mesh on screen marked
out of date, its colors halfway to the background, until the new scene replaces it.

A mesh key pairs the tab number and a scene counter. The first draw converts the decoded arrays
with `Mesh.ofTable` and sends one upload and one draw. A camera move sends one draw with new
orthographic matrices. With the same camera, style and target the view can reuse the last draw.
The camera requests no picture while the GPU draws, including in Top. A new scene frees the old
mesh. Closing a tab or returning to the CPU path frees its mesh and target. The native close
frees all GPU resources.

The pass holds up to eight meshes, like the picture cache, up to 256 MiB total, 64 MiB per mesh
(`pass3d.md`). The two visible editor groups fit together even at maximum size, with space for
other open tabs. Hidden tabs can lose a mesh by least recent use. The view counts vertex,
triangle, edge point and segment bytes before building an upload. If the mesh exceeds the
limit, the view reports its size and the limit, sends nothing and requests a CPU picture.
The decoder's current caps already bound one mesh to 64 MiB. The test reduces the upload
limit to exercise the refusal.

Each view needs one square RGBA8 target in the ordinary eight-picture store. Its side is
the view's square in device pixels up to 4096 (64 MiB per target). A larger square scales
the picture. The pass keeps up to four depth textures by size, each at most 64 MiB. Rendering
at full size without a limit would let the window size dictate GPU allocations. The frame
uses an ordinary image quad, keyed by tab, with a draw number to trigger a repaint. Resizing
replaces the target and leaves the mesh in place.

When there are no triangles, the CPU path applies directly. If the pass is unavailable,
a target cannot be made or a draw or upload fails, the view gives the reason and uses the
CPU path for that scene.

### Measurements

Offscreen Metal on an M2 Ultra, `ideil-pass3d-test --measure-cad`, with shaders compiled
and a 1024 × 1024 target ready. Each solid uses the recipe from its sample. The first draw
includes scene decoding, mesh construction, encoding, upload, drawing and waiting for the GPU.
The turn column is the mean of 60 changes of camera, each through GPU completion. The times
exclude worker evaluation, tessellation, window composition and display. Bytes count the mesh
buffers plus 8,388,608 bytes for color and depth, without allocator overhead.

| Sample | Requested deviation | Triangles | First draw (ms) | Turn (ms) | GPU bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| PlateWithHoles | 0.01 | 276 | 1.764 | 0.398 | 8,401,072 |
| PlateWithHoles | 0.001 | 16,416 | 6.215 | 0.385 | 8,803,792 |
| Sponge, `spongeInBall 2` | 0.01 | 5,692 | 3.686 | 0.430 | 8,602,864 |
| Sponge, `spongeInBall 2` | 0.001 | 42,490 | 13.799 | 0.384 | 9,561,536 |

The plate has eight faces and 16 edges. The sponge has 31 faces and 1,020 edges.

## The picture

The picture is leancad's `Solid.picture` as the worker makes it (`CadView.Cad.View.pictureOf`):
an orthographic ray-cast of the recipe in floating point along a direction of three integers, `z`
up, as a palette PNG whose index 0 is transparent. Its frame of thirteen numbers says what a pixel's
place means: the picture's `right`, `up` and `view` directions, the centre `x` and `y` along
`right` and `up`, `half` its half side and `step` the width of a pixel; pixel `(i, j)` has its
centre at `x - half + (i + 1/2)·step` along `right` and `y + half - (j + 1/2)·step` along `up`.
`LeanTests/CadFrame.lean` holds the frame to the picture's own pixels.

**Size.** The view asks for 512 pixels each way (`Cad.pictureSize`). The worker's bound for a
picture (30 s) was set from 512 pixels of the slowest sample (13.1 s under load); 1024 pixels would
take about four times as long and pass the bound. A view's square is at most the editor's height,
so 512 pixels is close to one pixel per point on the screens the GUI runs on.

**Direction.** The camera's direction `d` becomes three integers (`Cad.wayOf`): `d` scaled so that
its largest component is 1000 in size, each component rounded, and their greatest common divisor
taken out. Each component moves by at most a half, so the angle between `d` and the picture's
direction is at most `√3 / 2000` radians (about 0.05°); the standard views come out exactly
(`(0, 1, 0)` front, `(-1, 0, 0)` right, `(-1, 1, -1)` isometric).

**No picture.** The edges are drawn alone, with the reason on the status row, when the camera looks
straight down or up (leancad draws no picture from there: **Top** is such a view), when the
camera is rolled about its direction (leancad's pictures keep `z` up: their `right` is `d × z`; a
camera whose `up` is more than 0.002 radians from that picture's `up` gets none), and when the
worker gives none, with its words (a recipe whose box leancad cannot tell, a solid that leancad
refuses). `pictureOf` refuses a solid that leancad refuses (`Solid.no`) with leancad's reason, as
the scene and `#cad` do. A picture never shows a volume or any other value.

## The edges over the picture

The scene's edges are polylines of points (`docs/design/cad-scene-format.md`). The view projects
them once for each scene and basis (`Cad.Overlay`): each point `p` becomes `(p·right, p·up)`, on
the shown picture's own `right` and `up` (from its frame) so that an edge lies on the pixels that
show it, else on the camera's. Drawing then only places the points by an affine map
(`Cad.Pane.geom`): the view's square is the largest square centred in the picture's cells, around
the camera's target, half its side the camera's `half` (made larger when the picture would not fit,
so that a picture is never cut); the picture's square is rounded to whole points, as the GUI places
a texture, and the lines are placed by that same square. Each segment is cut to the view's square
(Liang–Barsky) and drawn as a line of one point (`ChromeOp.line`), one run of segments for each edge
in the scene's order. At most 65 536 segments are drawn in each view, and the status row says
when some are left out: each segment takes one entry of the GUI's op store (262 144 entries in a
frame), so two views side by side take at most half of it and the chrome drawn after them still
fits. The segments are placed again in each frame, a pass over the segments drawn, as many as the
line ops themselves. `PxCad.overlay` is the one function that makes the lines; a filter of the edges goes
there.

## The camera

`Ideil.UI.Cad.Camera` (`Ideil/UI/CadCamera.lean`) is pure, in the UI layer, with vector and box
types of its own (`Cad.Vec3`, `Cad.Box`). It is orthographic: a `target`, a viewing direction `dir` (from the eye into the
scene), an `up` perpendicular to it, and `half`, half the side of the square it shows, in the
scene's units. `right` is `dir × up`; a point `p` is at `((p - target)·right / half,
(p - target)·up / half)` of the square, `(-1, -1)` at its bottom left. `Camera.standard` turns it
to a standard view (front looks along `+y`, top along `-z` with `+y` up, right along `-x`,
isometric along `(-1, 1, -1)`), keeping its target and `half`; `Camera.fit` centres it on a box
and makes `half` the box's largest half extent across the view, times 1.05. Nothing in it knows of
leancad's pictures: the view decides from the camera whether a picture fits it (`pictureWay`).

## Labels

Under the picture, the view's rows hold its label, its status, and the worker's words, each
word-wrapped to the view's width on at most two rows (`RunCad.infoLines`), the label first. The
GPU label is "Approximate: triangles and edges drawn by the GPU in floating point".
The worker's row identifies the mesh and says that the bound is derived with one
assumed step before giving the number. The number describes the triangles and
polylines of the scene. It does not measure the ray-cast picture. On the CPU path the label is "Approximate: a picture of the recipe,
ray-cast in floating point, and its edges, drawn approximately". The view never reads the label
bytes of a scene's faces or edges: whatever a scene says, the view says approximate, and never
exact, checked or proved (`docs/proved/VOCABULARY.md`, `docs/proved/MARKS.md`).

## Cost

A view costs its CAD worker: about 1.35 GB of resident memory for the samples, of which about
240 MB are the worker's own and the rest mapped `.olean` files shared with the main worker of the
same file (`docs/design/cad-worker.md`, "Cost"); a document that imports Mathlib makes its worker
import Mathlib too (2 to 6 GB, as for the main worker; not measured with a view open). The view adds its last two pictures (about
260 KB each at 512 pixels, uncompressed) and the projected edges.

## The editor's program and the scene format

The shell decodes scenes (`App.Cad`, through `Ideil.Project.CadScene`), so the editor's programs
link the format's modules (the layer `Scene` of `scripts/layers.txt`). The view's state keeps only
what it draws of a scene (`Cad.Shape`: the box, vertices, triangle indices, edge points, deviation and message, no label), and
the UI modules of the view import nothing of the format: the engine's programs link the editor's
state (`Ideil.Project.CodeSite` reads it) and must link no module of the package.
`scripts/product-check.sh static` admits exactly the format's modules in the editor's programs and
refuses every other module of the package, and every module of it in the engine's programs
(`docs/design/bundled-libraries.md`, "Two copies in one process"). The built-in engine refuses
each text whose imports reach a project's own copy of the package: at the open, and at each later
text it would elaborate (`EngineBridge.guardEmbeddedCad`).

## Tests

- `LeanTests/CadView.lean` (stub suite): the sample opened, the view opened to the side, a
  stand-in worker behind a real session writing recorded answers (a PNG, a scene encoded with
  `CadView.Scene.encode`) into the session's folder; the picture's quad and the twelve edges of the
  plate's block at positions worked out by hand, front and isometric; the word "approximate"; Top
  without a picture; an edit (out of date, an older answer dropped, the new one shown); a tab that
  repeats its version; each refusal (hash, name, cap, frame, missing, a header of another size, a
  restricted folder with no worker started); a scene labelled exact still shown approximate; the
  built-in engine's refusal, through the bridge, of each text that reaches a project's own copy of
  the package (an open with an unsaved header, a tab switch, an edit, a reload, a re-check); the
  view right after an edit and while edits go on; a renamed document; the words for a solid with
  no box, a solid with no range, a rolled camera; the lines of `#cad` commands; a picture over the
  picture store's bound; two views of more segments than each draws, inside the op store. With
  the version check taken out, with the tab's version handed to the session, with the size check
  taken out, with the label taken from the scene's edges, or with the built-in engine's check of
  its texts taken out, a check fails.
- `LeanTests/CadViewGpu.lean` opens the sample with the recorded plate from
  `tests/fixtures/cadview/meshes/plate.scene` and checks uploads, camera changes, edits, close,
  fallbacks and labels. To record the scene again, run the unit with
  `IDEIL_RECORD_CAD_MESHES=1` and `IDEIL_TEST_UNITS=LeanTests.CadViewGpu.run`.
- The hidden `cad-gpu` flow of `tests/gui/app-flows.sh` uses the live worker's mesh.
  It doubles the length of the plate in the editor and waits for a new drawing and bound.
  It checks colors on a face, the background and an edge, then clicks Top and compares the pane
  with `tests/gui/golden/cad_gpu_top.png`. To record that image from the flow's output folder,
  use `python3 tests/gui/golden_cmp.py --half <output>/cad_gpu_top.png tests/gui/golden/cad_gpu_top.png`.
- `LeanTests/CadFrame.lean` (stub suite, with leancad): the frame against the pixels of
  `pictureOf` for a block and a block cut by a half-space, along two directions off the axes, at 64
  pixels; a pixel width halved and `up` reversed both fail the comparison; a solid that leancad
  refuses has no picture, with leancad's reason.
- `tests/gui/app-flows.sh`, flow `cad-view` (`tests/gui/cad_view.txt`): the sample in a trusted
  folder, the view opened from the View menu, the live picture and edges shown with
  Metal unavailable (the test setting `cad-no-metal`). This also checks the dimension edit.
- `scripts/product-check.sh static --selftest`: the admission of the scene format's modules and the
  refusals around it.

## Alternatives not taken

- **A panel.** See "The tab".
- **Asking for pictures of 1024 pixels.** Past the worker's bound for the slowest sample.
- **Edges projected again each frame.** The projection is linear in the scene's points; the view
  projects once per scene and basis and only places the points each frame.
- **A picture for every camera.** leancad's pictures keep `z` up and refuse a view straight down;
  drawing a rotated or stretched picture under a rolled camera would show pixels where the solid is
  not. The edges alone are honest there.
