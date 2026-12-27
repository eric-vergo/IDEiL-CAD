# The CAD view

A CAD view is a read-only tab that shows one solid of a Lean document whose `#cad` commands make
solids (`docs/design/cad-command.md`). The view draws triangles and edges on the GPU when possible.
It can also show a ray-cast picture with the solid's edges over it. The geometry comes from the document's CAD worker (`docs/design/cad-worker.md`), a second
engine process that elaborates the same text. Everything the view shows is approximate.

The modules (others of the view are named in "Layers"): `Ideil/UI/CadCamera.lean` (the camera), `Ideil/UI/CadPane.lean` (the view's state and
geometry), `Ideil/UI/RunCad.lean` (the reducer: open, follow, answers, keys, mouse),
`Ideil/UI/PxCad.lean` (the lines in pixels), `View.drawCad` and `View.cadImages`
(`Ideil/UI/View/Editor.lean`), and the shell's side, `Ideil/UI/App/Cad.lean` and
`Ideil/UI/App/CadLive.lean`. The GUI uses `IdeilGui/CadGpu.lean` for scenes with triangles.

## The tab

**CAD: Open CAD View to the Side** (the palette, the View menu, and the editor's context menu of a
Lean file with a `#cad` command) opens the view of the active Lean tab in the other editor group,
as **Markdown: Open Preview to the Side** opens a preview, and as VS Code opens its previews. With
the cursor on the line of a `#cad` command, that command's solid is shown first, or, when the command
gave none (its term has an error), no solid and the words that it gave none; the second row of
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

## The CAD layout

**View: CAD Layout** (the palette and the View menu, GUI only) switches the window between the
ordinary panes and a layout for making parts. The state is `State.cadLayout`
(`Ideil/UI/CadLayoutState.lean`), the change of the window is in `Ideil/UI/State/CadLayout.lean`,
and the commands are in `Ideil/UI/RunCadLayout.lean`.

* The texts are at the left in a column of 427 points (its border can be dragged, a double click
  gives the default width), the CAD view of the text shown is at the right. Another text brings its
  own view. Beside a text that is not Lean the last picture stays. Each open view has a worker
  process, so of the views that the layout opened only one stays open.
* The side bar, the panel and the infoview are hidden. **Infoview** opens beside the picture and is
  about the text. **CAD: Lean Text** gives the text half of the room.
* `CadLayout.kept?` holds the ordinary window: its panes, their sizes in points, its groups, the
  active tabs and the focus. Switching off gives it back. Tabs opened meanwhile stay, and closed
  ones are gone. The session file of the folder has the ordinary window too, with `cadLayout = on`
  beside it, so a folder opens in the layout that it had. The terminal has no such layout, and it
  keeps the line.

**The ribbon** (`Ideil/UI/Ribbon.lean`, drawn by `Ideil/UI/PxRibbon.lean`) is one row under the
title bar. `Ribbon.Group.commands` is its table: an entry is a `Command`, with the icon and the name
of `RingSets.face`, so that the rings, the menus, the palette and the ribbon name a command alike. A
command that is not in the program is not in the table. An entry that needs something
(`Ribbon.needs?`) is dimmed, and a press on it says what it needs. Entries for which there is no
room are in the menu of the last button. The tools of a sketch are not in the ribbon: they are in the
row over the picture (`SketchBar`), with the constraints that fit the selection.

**The picture and its text are one document.** Undo, redo, save, revert and close act on the text while
the picture has the focus, and the views act on the picture while the text has it
(`RunCadLayout.routed`). The commands that these give to the shell are about the text too, and the
shell finds the group that has it (`State.fileView`): it saves the text, asks its questions about it,
and gives the focus back to the picture. A key of a command goes the same way from a row's header and
from a form.

**The corners of the picture** (`Ideil/UI/PxCorner.lean`) are there in this layout only. At the lower
left are the axes of the scene as the camera sees them. At the lower right are buttons for the views
from a corner, from the front and from the top, for a step of a turn to each side, and for the zoom.
While a sketch is shown only the zoom is there.

**The grid of the ground** (`CadGpu.groundOf`) lies on the plane of the lowest point of the part. Its
step is the least of 1, 2 and 5 times a power of ten that is an eighth of the part or more, and it is
three steps wider than the part. It is a mesh of its own, drawn into the same target: before the part
when the camera looks down, after it when the camera looks up, so that the nearer one covers the other.
The first of the two draws clears the target, and the second one keeps its colours. There is no grid
where the plane is seen from its edge, in a sketch, or without the 3D pass.

**The light** stands still in the scene (`CadGpu.lightDir`), above, in front and a little to the right.
Each of the six sides of a block has a brightness of its own, which does not change when the camera
turns. The picture of the CPU has the light at the viewer.

**The mark beside a state word** (`PxRows.stateMark?`) comes from the word alone and says no more than
the word: a square for a solid, a circle for a theorem.

**File: New Part…** asks for a name and makes a Lean file with the import and the names that a part
needs, open in the CAD layout. Its picture says how to begin.

**File: Export STEP…** and **File: Export for Printing…** share one form, one question and one way
to write (`Ideil/UI/CadPrint.lean`, `Ideil/UI/RunCadPrint.lean`): which bodies, one file for each or
one for all, the folder and the name. The files for a printer are in [the files for 3D
printing](cad-print.md).

For STEP the worker makes the files in one request, so the part is evaluated once, and leancad reads
each back (`CadView.Cad.SeveralStep.files`). Each body is a solid with its name. The words say
"checked" only when that comparison left nothing open. Otherwise they say "not checked", with what
was left. A file that contradicts its solid is not made, and neither is one for a text that has
changed since. When one body has no file, nothing is written, and the reason names the body.

Nothing is written before a dialog has said where the files go and what each holds
(`CadPrint.madeDialog`). First stands a line for each file, then the files that would be replaced,
then the other words, those that are true of each file once. An existing file is replaced only after
that question, and only if it is still the one that the question was about. An edit at any time
before the files are written ends the export ([one text](cad-print.md#the-app)).

## Versions

The view keeps a version of its own (`Cad.Pane.version`), one more for each text it takes from its
document; it never hands the tab's own version to the worker. The text is taken 300 ms after the
last edit (each edit moves the time on, so a text is taken once typing pauses), and when the document's tab is another tab (closed and opened again: another
`EditorDoc.uid`), whatever its edit generation, so two texts never share a version. The session
needs a version greater than any it was given (`Session.update`).

An answer counts only for the version it names: the reducer drops an answer for another version
(`RunCad` `cadListedMsg`, `cadSceneMsg`, `cadPicturedMsg`), and the shell's task drops one that
`Session.isCurrent` no longer holds, before its picture enters the picture store. From an edit on,
the last picture and edges stay on screen, dimmed, and the status row says "The part before the
change, computing…" (`Pane.showsBefore`), or "Out of date" when there is no new answer. The first
scene of the new text, also one that still lacks bodies, replaces them as a whole. Until then the
picture can be turned and nothing on it is picked; its bodies stand in the list as being drawn, and
what the worker said of it is not shown. Stop leaves it (`Pane.halt`), a refusal takes it away. A
view that shows a sketch or an earlier step keeps the last whole scenes of the parts before
(`Pane.kept`, four at most), and has them again at once when it goes back: current for the same
text, else as the part before the change. When no tab holds the document (its tab was closed, or its
file renamed), the view keeps the last text it took and its status row starts with "The document's
tab is closed"; a tab of the document opened again is a new text.

The solid shown first is that of the `#cad` command on the cursor's line (a line that has the word
`#cad`, `Core.codeWords`, outside comments and strings, `Cad.commandLines`): the solid whose term starts on that line, else the first whose term
starts on a later line with no other `#cad` command between or on it. When there is none, the command
gave no solid: the view shows no other command's solid in its place, and the status row says "The #cad
command on line 2 gave no solid." (`Cad.Pane.noneAt`), until the user picks a solid or an edit gives
the command one. A view opened from another line shows the first solid. The status row names the solid by the line of
its term, or by its place in the solids row ("solid 2"), never by the worker's name of it, which is
the folder's text; the solids row shows the last part of that name, at most 40 characters.

## Threads

The shell holds one session per open view (`App.CadLive`). Each tick (`App.Cad.sync`) opens the
session of a new view (behind the folder's engine gate), hands a new text to it in a task of its
own (`Session.update` writes to the worker and can wait for it), and, when the session has the
view's version and no request is under way, runs the view's next request in a task of its own
(`IO.asTask (prio := .dedicated)`): the list of solids, then the scene of the solid shown, then
a preview and a refinement for the CPU path only (`Cad.Pane.next?`). The answer comes back as a message to
the reducer. Nothing of the worker runs on the GUI's thread. A request that failed is not asked
again for the same version, solid and direction; **Refresh** asks again.

The view also follows the project behind its document. A view that waits for nothing looks whether
its answers still hold (`App.Cad.outdated`, `Session.stale?`), every two seconds and at once after a
save or a return to the window. They do not when a settings file changed, or a compiled file behind
the worker's imports. After a request that the project refused, a save or a return to the window is
enough. The view then asks for everything again under its next version (`Cad.Pane.again`), and marks
what it shows as out of date until the new answer comes. When a request for the new answer fails, the
old drawing stays marked, and the status says that there is no new answer. A look that takes long is
made less often. An imported source that is edited and not built is seen at the next import
(`project-settings.md`, "The question before an import of `CadView`").

The session of a closed view is closed, which ends its worker. A view that is open but not shown
(another tab of its group in front) keeps its session and its worker, so that showing it again
needs no worker restart. A mesh evicted while hidden uploads again when shown.

## The worker's answers are not trusted

The session reads each file through its own folder's descriptor, by the hash the worker names
(64 lowercase hex digits, else refused), compares the bytes with the hash, and bounds them (64 MiB
for a scene, 16 MiB for a picture); the camera, frame and visibility must pass `matchesCamera` and `marksOk`; a file missing after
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

**Stop Trusting** closes the affected CAD sessions even when the document engine is off.
On replacement the view drops the old worker's solids, scene, picture and projected edges,
including in a hidden tab. The next frame releases the mesh and target. The new session asks
for the list in a background task even if the old drawing was complete. A refusal at any
stage clears the drawing and disables navigation. The view shows Restricted Mode and waits
for **Refresh** after trust is granted. An answer from the closed session cannot restore
the drawing because it carries the old session number.

## The 3D pass

Each visible CAD tab with triangles uses the Metal pass before the GUI composes the frame.
The pass shades the faces, draws visible edges with depth testing and skips hidden edges
(alpha zero). A second overlay would draw hidden edges over solid faces, so the CPU overlay
stays empty. The background and edges use the editor background and text colors. The scene's
message names kinds of faces without triangles. An edit leaves the old mesh on screen marked
out of date, its colors halfway to the background, until the new scene replaces it.

The marked parts of the scene (selected, or pointed at) go with the draw as runs of the mesh with a
color of their own (`CadGpu.marksOf`; "Marked faces and edges" in `pass3d.md`): a marked face is
filled in the mark's orange, shaded only a little, a marked edge is three times as wide. A change
of the marks sends one draw; the same marks send nothing. Out of date, the marks are halfway to the
background too.

A mesh key pairs the tab number and a scene counter. The first draw converts the decoded arrays
with `Mesh.ofTable` and sends one upload and one draw. A camera move sends one draw with new
orthographic matrices. A menu, a list, a dialog and the notices are drawn over the picture, which
stays (`RunCad.drawsPixels`); only the key reference covers it. With the same camera, style and target the view can reuse the last draw.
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

One sample run of offscreen Metal on an M2 Ultra, `ideil-pass3d-test --measure-cad`, with shaders compiled
and a 1024 × 1024 target ready. Each solid uses the recipe from its sample. The first draw
includes scene decoding, mesh construction, encoding, upload, drawing and waiting for the GPU.
The turn column is the mean of 60 changes of camera, each through GPU completion. The times
exclude worker evaluation, tessellation, window composition and display. Bytes count the mesh
buffers plus 8,388,608 bytes for color and depth, without allocator overhead.

| Sample | Requested deviation | Triangles | First draw (ms) | Turn (ms) | GPU bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| PlateWithHoles | 0.01 | 276 | 1.836 | 0.325 | 8,401,072 |
| PlateWithHoles | 0.001 | 16,416 | 5.652 | 0.405 | 8,803,792 |
| Sponge, `spongeInBall 2` | 0.01 | 5,692 | 3.781 | 0.383 | 8,602,864 |
| Sponge, `spongeInBall 2` | 0.001 | 42,488 | 13.694 | 0.472 | 9,561,488 |

The plate has eight faces and 16 edges. The sponge has 31 faces and 1,020 edges.

`ideil-pass3d-test --measure-bodies` does the same for a cube cut into 27 bodies by six planes, 324
triangles in all. One sample run: the scene of all bodies, 66,364 bytes, took 20 ms; the scene when
the view has them all, 3,400 bytes, less than 0.1 ms; from the decoded scene to the mesh 0.7 ms; the
upload with the first frame 11.4 ms; a frame while turning 0.57 ms, the mean of 600.

## Several bodies

A part of several bodies (`LeanKernel.Bodies`) is one scene with one table of bodies
(`docs/design/cad-scene-format.md`, "Bodies"). `App.Cad` gives each body its color: that of the
clause of the file (`docs/design/cad-command.md`, "Several bodies"), else the color of its place in
`CadView.Scene.defaultColors`. The 3D pass has one mesh for the whole part and draws each body as a
run of its color (`CadGpu.marksOf`), so 27 bodies cost one upload and one draw. A body hidden or
shown makes a new mesh. A mark on a face comes before the color of its body. Bodies are opaque.

- **Shown and hidden.** `Pane.hidden` holds the names of the hidden bodies, so they stay hidden
  after an edit; a body with another name is another body. It belongs to the view and is not in the
  file. `Shape.hiding` leaves the runs of hidden bodies out of the shape: the pass does not draw
  them, the pointer does not find them, and what they hid is found behind them. A picture of the CPU
  names the hidden bodies in its request, and one with other hidden bodies is not shown.
- **Commands.** "CAD: Hide Body" and "CAD: Show Only This Body" are about the bodies of the selected
  parts, or the one under the pointer; "CAD: Show All Bodies"; "CAD: Show or Hide a Body…" and "CAD:
  Change Body Color…" open a list. The color is written into the `#cad` command as one change of the
  text, which Undo takes back (`Ideil/UI/CadBodyColor.lean`).
- **Rows.** `State.cadBodyRows` gives the bodies as rows for a list or a tree: name, color, shown or
  hidden, selected, and what is to be said about one that is not drawn.
- **Words.** The name of a part ends with its body (`partName`), and a selection keeps the name of
  the body, so a part is found again only in a body of the same name.
- **Body by body.** While bodies are coming, the status and a sign in the picture say how many are
  drawn and for how long none came (`Pane.drawingText?`), and the view asks for the same scene again
  (`docs/design/cad-worker.md`, "Body by body"). A finer scene is shown once it has all bodies; until
  then the coarse one stays. A request names the bodies that the view has (`Scene.held`), so an edit
  of one body sends and decodes only that body. The mesh for the 3D pass is made anew from the
  merged scene.
- **Stop.** "CAD: Stop Drawing", the button in the sign, and `[Stop]` in the toolbar end the worker.
  Stop and the bound of the worker leave the same state (`Pane.halted?`): the bodies that are drawn
  stay, nothing more is computed for the picture, and the status says how many bodies are missing,
  which, and what helps. The features stay in the list, and edits work. "CAD: Refresh View" asks for
  the missing bodies alone: the others are those that the view has, by the keys of their recipes. An
  edit begins anew.

## The picture

The CAD worker prepares an orthographic camera in `CadView.Cad.Cast.make`. It takes the view
direction and up as six binary64 words, including at either pole and with any roll. A camera with
non-unit or non-perpendicular axes outside a tolerance of 10⁻¹² is refused. The worker first
checks the numbers of the recipe (`badNumber?`; section "The numbers of a recipe" of
`cad-command.md`) and calls `Brep.checked` before looking for a box. A refused part, a number
outside leancad's exact arithmetic or a solid with no demonstrated end gets the reason in place of a
picture. A scene has the same checks. The worker traces with `Draw.Sight.of` and `Draw.Sight.spans`.
The four samples of each pixel, the light, palette and PNG encoding follow `Solid.picture` so the two
pictures agree byte for byte on the kernel's cameras. The transparent index is 0. The view displays
no volume or other computed value.

The frame comes from the very cast used for the pixels. It records the right, up and view axes,
then the centre `x` and `y` of the projected recipe box, the half side `half` and the pixel width
`step`. Pixel `(i, j)` has centre `x - half + (i + 1/2)·step` along right and
`y + half - (j + 1/2)·step` along up, with row 0 at the top. The recipe may enclose a much larger
box than the scene's tight box, for example when a plane cuts away most of a block.

`Cast.hit` traces one ray through that centre on demand. Its depth is the first hit's signed
distance along the view axis from the plane through the box centre. The ray returns a
`Held`, a floating-point surface. To identify it, compare the whole polynomial representation
with the recipe surfaces and use `Surf.same` to look them up in the table from `Solid.number`.
This is the zero-based order of `Brep.surfs`, before `Mesh.faceId` encodes orientation. Repeated
planes share an index. If rounding makes distinct entries indistinguishable, the depth is still
available and there is no unique index. No depth or index image crosses the process boundary.

### Progressive drawing

At 96 pixels a preview uses a sixteenth as many rays as the normal 384-pixel refinement. A
preview round trip longer than 1.2 seconds calls for a 160-pixel refinement instead. That limits
the increase to about 2.8 times the preview's rays on expensive surfaces such as tori. These
are heuristics. Every picture still has its own 30-second deadline. A failed refinement leaves
the preview and the worker's explanation on screen.

The GUI asks from a background task. The view keeps one outstanding request and recomputes the
next one from the latest camera when the answer arrives. Another camera can therefore wait for
the rest of the current request, up to its deadline, before its preview starts. An edit moves
the worker to a new version and can interrupt that wait. A picture must match the outstanding
request, session, version, solid, camera axes, size and scene. Geometry from the last version
can remain dimmed and explicitly out of date during an edit. Changing camera removes a picture
with the old axes immediately. After an idle worker is replaced, its successor can regenerate
the matching scene before casting. **Refresh** explicitly requests a fresh scene.

### CPU measurements

One run per recipe on an M2 Ultra with `LEAN_NUM_THREADS=4`, at lowered priority. The hidden
1300 × 800 point editor opened the sample at the corresponding `#cad` line with Metal disabled
for the CAD view. After the initial drawing it appended a comment to that line. After the edited
Front view settled it clicked Iso. Values below are milliseconds from the editor tick before each
action to the first observed frame of each size. They include script and frame scheduling,
the edit's 300 ms debounce and any worker work. The last column gives the two final sides in
pixels, Front then Iso. Every preview was 96 pixels.

| Recipe | Edit to preview | Edit to full | Iso to preview | Iso to full | Final sides |
| --- | ---: | ---: | ---: | ---: | ---: |
| Plate | 500 | 958 | 159 | 2092 | 384 / 384 |
| Sponge | 692 | 4292 | 225 | 3933 | 384 / 384 |
| Sponge in ball | 1375 | 5150 | 284 | 4125 | 384 / 384 |
| Two steps in ball | 3334 | 9234 | 709 | 10316 | 384 / 384 |
| Linked rings | 4116 | 12850 | 4633 | 16958 | 160 / 160 |
| Traced ring cut | 3526 | 10492 | 2792 | 10226 | 160 / 160 |

In a separate run the two-step sponge was still refining Top 400 ms after its preview.
Switching to Iso removed the old picture immediately. Its preview arrived 5733 ms after the
click and its full picture at 15367 ms. This includes waiting for the old view to finish.

The compiled `LeanTests.CadFrame` comparison below times creation of the PNG at 32 pixels
per side in milliseconds, kernel / caster. Front looks along `(0, 1, 0)`, oblique along
`(-1, 2, -1)`. The kernel also calculates volume. Neither measurement includes a scene,
visibility tests, file I/O or IPC. Small samples and concurrent work make these single
observations unsuitable for a speed guarantee.

| Recipe | Front | Oblique |
| --- | ---: | ---: |
| Plate | 2.94 / 3.30 | 6.39 / 6.87 |
| Sponge | 18.2 / 19.8 | 15.4 / 19.4 |
| Sponge in ball | 22.5 / 19.6 | 20.9 / 21.7 |
| Two steps in ball | 14.4 / 29.7 | 52.2 / 53.7 |
| Linked rings | 289 / 302 | 515 / 507 |
| Traced ring cut | 263 / 272 | 321 / 318 |
| Small cut | 14.2 / 16.0 | 13.6 / 12.2 |

## The edges over the picture

For each scene point the worker casts at that point's exact projected position in its pixel.
Rounding to a pixel centre could move the ray across a silhouette. A point is hidden if a hit
is nearer to the eye by more than one thousandth of a pixel width in world units. This tolerance
keeps a face from hiding its own edges. A ray with no hit leaves the point visible. The worker
returns one ASCII digit per point in scene order, 1 for seen and 0 for hidden. The GUI omits a
segment if either endpoint is hidden. This approximates visibility between samples. A long
segment can pass behind a face between visible endpoints, or disappear as a whole where only
part of it is hidden. With no picture the GUI draws the scene's edges alone without a depth test.
If the scene itself cannot be read, a picture without marks can still be drawn.

The scene's edges are polylines of points (`docs/design/cad-scene-format.md`). The view projects
them once for each scene and basis (`Cad.Overlay`): each point `p` becomes `(p·right, p·up)`, on
the shown picture's own `right` and `up` (from its frame) so that an edge lies on the pixels that
show it, else on the camera's. Drawing then only places the points by an affine map
(`Cad.Pane.geom`): the view's square is the largest square centred in the picture's cells, around
the camera's target, half its side the camera's `half`. A fitted view expands
to contain the picture. With [SpaceMouse motion](spacemouse.md) the view instead clips
the picture and edges together. The picture's square is rounded to whole points, as the GUI places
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
isometric along `(-1, 1, -1)`; back, left and bottom look the opposite way of front, right and top),
keeping its target and `half`. The view sends both camera axes to the worker (`pictureWay`).

`Camera.fit` centres the view on a box and sets `half` to 1.05 times its largest projected half
extent. A box that projects to a single point keeps the scale. `Camera.fit?` checks the proposed
camera and the actual floating point projections of all eight corners. Each coordinate must
lie between −1 and 1. A failed check leaves the input camera unchanged.

In both a CAD layout and an ordinary tab, the first box gives the view its initial framing.
The frame holds steady as more bodies arrive. Once they are all there, `Pane.fitScene` fits the
box of all the bodies shown. If drawing ends early, the last available box is fitted. Hiding
or showing a body also fits the visible box. A manual turn, pan or zoom holds the chosen
framing through later arrivals, visibility changes, edits and solid steps of the same part.
The frame also stays when a preview opens, changes or closes. A sketch opens square to its
plane and fits the picture. Pan and zoom stay through edits inside the sketch. Leaving it
restores the solid's camera and its automatic or manual framing. Without a solid a new feature
shows the base planes from a corner. Another part in a different
`#cad` command or file starts its own fit. Fit and the standard views resume automatic framing.
They use the preview box while it is on screen, even if the document has no picture yet.

`Camera.ray` is the line of sight at a place of the square, `Camera.depth` how far a point lies behind
the plane of the target. Three functions move the camera, and each leaves it as it is when the result
is not finite: `Camera.orbit` turns it about a point that stays where it is on the screen (about the
scene's `z` axis, then about the view's right), `Camera.pan` moves what is at a place to another, and
`Camera.zoomAt` changes the scale and keeps what is at a place there.

## Layers

Four layers take the pointer and the keys over the picture, in this order: an open ring
(`RunRing.lean`), a sketch (`RunSketch.lean`), the camera (`RunCadCamera.lean`) and the selection
(`RunCadSelect.lean`). `Ideil/UI/CadInput.lean` asks them. A press belongs to the first layer that
takes it, and that layer gets every event until the release of the same button, also outside the
picture (`Cad.Pane.owner`). A motion with no button held, or a new press of that button, ends a hold
whose release never came. A dialog, an overlay and a mode of the editor keep the pointer from every
layer. A right press that no layer takes opens the ordinary menu. An Escape that no layer takes closes
the tab.

`CadReady.lean` says which parts are complete: the commands of a part that is not are out of the
palette, and the view does not ask the worker for its answers.

## Sketch mode

The source text is the only record of a sketch. `SketchEdit.lean` turns a gesture into edits of the
text, `RunSketch.lean` decides when it may, and the editor makes the edits, so undo takes them back.
A gesture needs the sketch of the text that the tab holds now: after an edit, a gesture is refused in
words until the worker has read the new text. All tabs of the document change alike.

A drag asks the worker for one move at a time (`Req.cadDrag`), and a move that waits is replaced by
the next. Each accepted move writes one change from the press. Each tab keeps its own text, physical
line breaks, undo and redo stacks from the press (`DragBase`). The editor closes the typing group.
Escape restores those contents directly. The current saved image stays in force even if a save
finished during the drag. A return to the numbers of the press preserves their original spelling
and implicit places. A return that rounds to the same text also restores the original history.
A release either ends the drag without editing or waits for its last answer. A refusal or a reply
with the wrong number of coordinates can settle a move without writing anything.

A press before the last reply arrives leaves the pending drag in place and explains the wait.
If the view is still reading the text, the next press says so. Focus may change groups while an
answer is pending. The tab check uses identity order so this switch alone cannot cancel a move.

A write checks both editor groups together. A change to the source tabs, their incarnations or
their edit generations ends the drag and leaves the intervening edit in place. Other documents
stay in their own tabs. The view keeps its version of the document during the drag and takes the
new text when the pointer rests or lets go. When a drag ends with the numbers of a move in the
view, the sketch is read again, and no gesture starts from those numbers (`SketchPane.leftover`).

When the text changes version during a request, a refusal for the old version frees the request
but leaves the pending move for the new sketch. A change from outside the drag ends it before
the view looks for the sketch, which may be gone. A refusal to reread the list or the selected
sketch ends a released drag, keeps any earlier edit and tells the user to try Refresh View.
A failure for a different sketch cannot end the drag or prevent a new gesture.

The moves of all drags in a view have one running count
(`MoveCount`), so a late answer to a drag that was given up is not taken for the next one
(`IdeilProofs.UI.CadSketch.takes_of_drag`). The request names its drag, and the worker starts each
drag from the numbers of the text (`before_lt`).

The view draws the sketch through its camera and finds the place under the pointer where the line of
sight meets the plane `z = 0`, so the gestures also work from the side, though not from the edge.

`SketchBar.lean` draws the row of tools over the picture and finds the button under the pointer. The
row and the rings take their icons and names from `RingSets.face` and the constraints that fit from
`SketchData.fitting`. Over a selection the default third ring is the ring of the right button. The
camera takes the wheel, the trackpad and its keys over a sketch as over a solid (`Pane.viewBox?`).
Escape with nothing left to give up does nothing in a sketch; elsewhere it closes the tab.

A constraint is selected by its row in the list or by its number in the picture (`SketchPane.rule?`),
and then no entity is: Delete takes away that constraint alone. The selection goes by places, so when
the sketch is read again only what still holds the same name and text stays selected
(`SketchPane.reading`). The command for a number changes the one selected, or makes the obvious
dimension of the entities selected (`SketchData.obvious`).

An angle is shown and typed as a person sees it, without a sign. `SketchData.angleSeen?` measures it
between two segments at their common end, or as the smaller angle of two lines, and `angleMeant` writes
it with the sign for which the second line stays on its side of the first. An angle without an exact
cosine and sine (`angleRefused?`) is refused in the field, before anything is written.

The parts of a scene come with it (`Shape.faces`, `Shape.edgeParts`): the names, which are the user's
text and are made visible-safe, the kind of each surface, and the faces of each edge.
`CadColor.lean` has one color for each meaning (fixed green, free blue, conflict red, selected and
pointed at orange), the same in every theme. A color is never the only sign: each state has a word.

## The features of a part, changed in the text

A part is a file in which each feature is a definition. A command or a form changes the features with
`State.writeFeature` (`Ideil/UI/RunFeature.lean`): a new feature, other arguments, another name, a
feature deleted, a feature switched off or on (`Ideil.Core.Cad.FeatureEdit`). What an operation is, is
an entry in the table `Ideil.Core.Cad.Ops.table`, and no operation has code of its own. The entry has
the fields of the form, how they become the arguments of the call (`Op.make`), and by the same data
the way back from a call in the text to the values of the form (`Op.read`). A form takes `X` or `XY`
for an axis or a plane of the coordinates; a definition of the document with such a name is read as
`(X)`, in brackets, and written back as it stands. A call has
no form when it has an argument that the form does not show or that fits no parameter of its
function, when the function of `on` or `onEach` is written in any other way than `fun x => x.op args`,
or when it is only about some bodies (`on`, `onEach`) and the form would not say so
(`FormEdit.read` says which): OK changes what was changed in the form and nothing else.
The function of `x.f` is the one of the type of `x`, a solid or bodies
(`CadView.Cad.Feature.typeAt`).

* The CAD worker computes the edits (`Req.cadEdit`, `CadView.Cad.Write.write`), since syntax and
  types are known there. All edits of an answer are of one version of the text and touch only the
  places that change.
* It rewrites only a definition without parameters whose value is one operation on earlier features.
  In code of another form it changes the arguments of the one call that is meant, and refuses the
  rest. A comment is never overwritten, and a deleted definition takes only its docstring and the
  comment behind it on its last line.
* Before it answers, it elaborates each definition that it wrote or changed, in a copy of the
  environment. What Lean does not accept is refused with Lean's words.
* Then it compares what the file means (`CadView.Cad.Write.meansTheSame`). The new text is read from
  the first change on, and the commands that name the changed feature are elaborated again, each in
  the environment that it has in the file; the others are carried over. A `#cad` that the change does
  not touch is left out, also behind `set_option … in`. When a later command runs a definition that was
  carried over, all is tried again with each definition elaborated. Each definition, also a `private`
  one, has the type and the value that it had, but for what was asked: the other name, the input in the
  place of the deleted feature, the changed argument. If not, nothing is written, with the definition
  named. The proofs that name a renamed feature are tried for some seconds; one that takes longer is
  named in the message.
* A split may come to stand on the bodies of another split, or on one solid in their place. The split
  of one solid is then compared as the split of several that leancad defines it by. Its bodies get
  other names, so the change is refused when a step names one of them, and the step is named.
* A name is changed wherever Lean resolved it, and in the names of faces and bodies: at their start,
  behind the split that a tool belongs to (`right.knife.wall`), and in the name of a face that a
  feature makes between others (`round.base:right&base:top`), whose names are put in order again. If
  the name stands at a place that Lean did not resolve, the change is refused. A comment, a docstring
  or a text of another kind stays, and the message names its line. Other files are not looked at.
* The editor checks the answer (`Ideil.Core.Cad.editsRefusal?`: the old text of each edit, their
  order, no two insertions at one place, their number and size) and writes it as one
  undo step, only into the text for which the change was asked. If the text changed in between,
  nothing is written and the view says so.
* With `EditUse.keep` the edits stay with the view for a preview (`State.tentative?`).

## The kind of a loft

After the scene, or after the refusal of a loft that leancad does not make, the view asks which kinds
the loft can have (`Req.cadLoft`, asked only of a document with the word `Loft`). The answer
(`Ideil.Engine.Protocol.CadLoftData`, from `CadView.Cad.LoftKind.view`) has the place of the call of
`LeanKernel.Loft.through`, the range of its arguments, and for each choice its title, whether it is in
force, the new text of the arguments, or why it cannot be made. The call is the one in the term of the
`#cad` command, else the one in the nearest definition of the file that the term uses; with two of them
no choice is offered. The worker tries each choice on the evaluated arguments with leancad for at most
0.8 seconds (`trialMs`), so a choice that leancad refuses is grey with leancad's reason. What is not
tried in that time is offered, and `#cad` says at the call when leancad refuses it.

`State.loftChoose` (`RunLoft.lean`) replaces the arguments in every tab of the document as one undo
step, and the view takes the new text at once. As with a sketch, the choice needs the answer for the
text that the tab holds now. The choices are in:

* the ring of the right button over a part of a loft, selected or pointed at, or anywhere when the loft
  is refused (`RingSets.loftRing`): the other choice for the upper end above and for the lower end
  below, the other skin on the left, the matchings on the right, the source, and the list of all;
* the ordinary menu, with a mark at each choice in force;
* the commands `cadLoftSmooth` and the others (`Cad.LoftKind`), which a ring of the user can hold;
* the list of **CAD: Change the Loft's Kind…**, which also has the leaning ends and the held ones.

A place of a ring can say that its command does nothing now (`Ring.Slot.why?`): it is dim, the status
gives the reason, and letting go there changes nothing. What is in force has a coloured rim
(`Ring.Slot.now`). Reveal Source leads from any part of a loft to its call.

## The pointer and the keys

`State.cadCameraMouse` (`Ideil/UI/RunCadCamera.lean`) moves the camera:

| Hand | What happens |
| --- | --- |
| middle drag | turns the solid about the point under the pointer, or about the middle of the scene when nothing is there |
| Shift and middle drag | moves the solid with the pointer |
| wheel | zooms at the pointer |
| two fingers on a trackpad | turn; with Shift they move |
| pinch | zooms at the pointer |

One side of the view is a turn of 180 degrees. A turn is about the scene's `z` axis and the horizontal
axis of the view, so the camera never rolls. The events that the system sends after the fingers are
lifted do nothing. A zoom ends at 1024 times the scene's size, both ways. A drag goes on outside the
view until the button is released. The keys `1` to `7` show the front, back, left, right, top, bottom
and isometric view, the arrows turn by 15 degrees, `+` and `-` zoom, `f` fits the solid and `F` the
selection.

## Picking and the selection

`Shape.hits` (`Ideil/UI/CadPick.lean`) gives the parts at a place of the view, the front one first. A
box tree over the triangles and the edges' segments (`PickIndex`) is made once, in the task that
decodes the scene. An edge counts within 5 window points, comes before the faces that meet in it, and
is left out where a triangle hides it. A face without triangles is never found; its edges are.

The part under the pointer is lit and named beside the pointer and in the status. A left click selects
it. Shift adds a part or takes it away. A click beside the solid, Escape, and **CAD: Clear Selection**
select nothing. `n` goes to the next part behind.

The source text that made the selected parts (`Cad.Links`) is marked in the editor, which scrolls to
it when it is beside; the text cursor stays. Enter, or **CAD: Reveal Source of Selection**, puts the
text cursor there. The text cursor in a piece of source lights the faces that this piece made, and not
those of the pieces inside it. When two pieces made a face, both are marked and the status names both.
Nothing in the text is marked while the view is out of date.

### After an edit

`Pane.unpicked` clears the selection and the names of the old part on an edit, when the source
closes and on a restart. The dimmed scene can still be turned. It gives no picks or facts.
During the delay before the next version, `State.cadAnswer` drops late answers about the part.
It still accepts a loss of trust. A sketch drag can continue across its own writes while all
tabs match the generations it recorded. A save at the same place keeps the current scene.

The number of a face or edge has meaning only in its scene. After one edit the view can select
one tagged face afresh. Only a replacement of digits on another line can keep this request.
The new links must identify one unchanged piece of local source at
the same range on the same unique line. It must still make only that face, with the same tags,
body and kind of surface. A changed sequence of oriented triangle corners vetoes the pick.
Only faces of 1 to 4,096 triangles are considered. The view never searches by geometry.
The request carries no face number and ends on another edit, a close
or a restart. In the CAD layout a selection made by row can return when the
new links say which faces that feature made. Within a version, `Selection.settle` follows
the selection as the worker supplies the scene and its links.

### Without the 3D pass

The picture of the CPU does not know the selection. The view draws the marked faces over it as runs of
a grid of 384 cells a side (`Cad.Fill`), 96 while the camera moves, and the marked edges as thicker
lines. This runs on the GUI's thread for each change of the marks or the camera. A scene of more than
200,000 triangles has no filled faces on this path.

## From a face to its source

`Req.cadLinks` asks the CAD worker which pieces of the source made each face of a scene. The answer
(`Ideil.Engine.Protocol.CadLinks`) lists the pieces with their ranges and gives each face a list of
them: first those that made its surface (`made` says how many), then those that the made part went
through, the innermost first. For a bore of a plate these are `cylinder …`, the list that holds it,
`cuts …` and the name `plate` in `#cad plate`. When `made` is `0`, all that is known is that the face
was made somewhere inside the first piece. The worker answers only for the scene whose hash the request
names (`Ideil.Engine.LinksAnswer`); a scene of an older version is refused.

The work is `CadView.Cad.Source.links`, in the user's environment:

1. The information trees of the file's commands say which term each piece of text became. Each is
   looked up in the value of its definition, from the outside in. Two pieces with the same term that
   nothing around them tells apart are left out.
2. Each definition of the file that the solid reaches and that makes solids gets a copy in which the
   value of each piece carries a note (`LeanKernel.Solid.note`, which changes no point). The copy is
   evaluated once. Unions, cuts and placements keep the notes, so a solid made under a binder, in a
   list or by recursion shows its piece.
3. A function of the kernel that builds a new recipe (`filleted`, `shell`), and a function of another
   module, gets its solids without the notes. A surface of its result that one of those solids has, on
   the same side, comes from there. Any other belongs to the call; for a function of another module the
   definition there comes first, with that module's name.
4. A face belongs to the parts that have its surface on its side. Two blocks on one plane both made
   the face there. A cutter whose end is flush with a face made none of it.

The copy without its notes must be the recipe that the solid has. A definition that looks at the
constructors of a solid can see the notes and give another one; then the worker says so and gives no
links. A definition with `implemented_by` or `extern` is not copied: its faces lead to the call. A piece written by a macro leads to the use of the macro.

Limits: 4096 pieces, 64 for each face, 20 000 places in the term of one definition, 100 000 notes in one
evaluation. Past the first and the last two there are no links, and the answer says why. The evaluation
and the boundary are computed again for the links, so they cost about as much as the scene without its
triangles. Nothing here changes a label.

## The preview of an operation

While the form of an operation is open, the picture can show the scene of its preview
(`docs/design/form.md`, "The preview"). `State.cadDrawn` gives the pane that is drawn: that of the view
with the scene of the preview in place of its own. The 3D pass, the texture and the rows under the
picture read it, and nothing else does: the pointer, the selection, the links and the features stay
with the scene of the document. Both take their numbers from one counter (`Cad.Pane.scenes`), so no
mesh is taken for another.

`Cad.Diff.of` marks the faces that differ. Points of each new face are looked up in the box tree of
the old scene. A flat face counts as the same when they lie on a flat face there, to within two
millionths of the size of the part, and a curved one when they lie within the deviations that both
scenes state. A change of a curved face that is smaller than those is not marked. For a face that
differs, rays from it count the faces of the old solid: inside it is a cut, outside an addition. The
edges of the old solid that the new one has no more are drawn too. The marks are runs of the draw
(`CadGpu.marksOf`), as those of the selection are.

The wall of a hole lies inside the part, so from most directions the part hides it. The outline of every
face that is cut (`Cad.Shape.outline`: its border, and where it turns away from the eye) is therefore
drawn over the picture in the colour of a cut.

The preview needs the 3D pass. Without it the form says so and OK works.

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

A view costs its CAD worker: about 620 MB of the worker's own memory for the samples, and mapped
`.olean` files, which it shares with the main worker of the same file
(`docs/design/cad-worker.md`, "Cost"); a document that imports Mathlib makes its worker
import Mathlib too (2 to 6 GB, as for the main worker; not measured with a view open). The view adds its last two pictures (about
150 KB each at 384 pixels, uncompressed), their visibility marks and the projected edges.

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
  with a preview, then the full picture; an edit (out of date, an older answer dropped, the new one shown); a project
  that changes behind the same text (out of date, asked again, refused with the reason, asked again after a save); a tab that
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
  fallbacks and labels. It replaces idle and busy sessions on both drawing paths and checks
  resource release, late answers and recovery. To record the scene again, run the unit with
  `IDEIL_RECORD_CAD_MESHES=1` and `IDEIL_TEST_UNITS=LeanTests.CadViewGpu.run`.
- The hidden `cad-gpu` flow of `tests/gui/app-flows.sh` uses the live worker's mesh.
  It doubles the length of the plate in the editor and waits for a new drawing and bound.
  It checks colors on a face, the background and an edge, then clicks Top and compares the pane
  with `tests/gui/golden/cad_gpu_top.png`. To record that image from the flow's output folder,
  use `python3 tests/gui/golden_cmp.py --half <output>/cad_gpu_top.png tests/gui/golden/cad_gpu_top.png`.
- `LeanTests/CadFrame.lean` (stub suite, with leancad): the frame against the pixels of
  `pictureOf` for a block and a block cut by a half-space, along two directions off the axes, at 64
  pixels; a pixel width halved and `up` reversed both fail the comparison; a solid that leancad
  refuses has no picture, with leancad's reason; a cylinder whose radius has the root of -1 has no
  picture and no scene, with the reason. Whole PNGs agree with the kernel on all sample recipes and
  a small cut from two directions. A block checks the three hidden and nine visible edges, six
  depths and face indices. A plate checks the hole, its rim and a rolled view.
- `LeanTests/CadPick.lean`: the side of a cube under the pointer from eight views against the planes of
  its sides, edges at the reach of the pointer, hidden edges, and the box tree against every triangle
  of two samples. `IDEIL_CAD_PICK_TIMING=1` measures two million triangles.
- `LeanTests/CadBodies.lean`: bodies hidden, shown alone and shown again with the commands, what the
  pointer finds then, colors written into the file, a scene put together from an older and a newer
  one, and the picture of the CPU with a color for each body.
- `LeanTests/CadFresh.lean` checks the first row requested, body marks and refusals, stale
  explanations, picks and late answers through edits, saves, undo, restart and reopening.
- `LeanTests/CadSelect.lean`: a selected wall, side and rim after edits of a plate's text.
- `LeanTests/CadPointer.lean`: the gestures, the clicks and the marked source through `update`.
- `tests/gui/app-flows.sh`, flow `cad-view` (`tests/gui/cad_view.txt`): the sample in a trusted
  folder, the view opened from the View menu, the live picture and edges shown with
  Metal unavailable (the test setting `cad-no-metal`). The flow checks the visible and hidden lines
  and the bore in the screenshots, turns the camera during refinement and edits a dimension.
  Both live flows withdraw trust, check the empty view, grant trust and refresh the drawing.
- `scripts/product-check.sh static --selftest`: the admission of the scene format's modules and the
  refusals around it.

The lane `cadlinks` of `tests/engine/run.sh` (`LeanTests/CadLinks.lean`) asks a worker for the links of
small documents: a line of sight stands for a click, and the text that the links give is compared.
- `LeanTests/CadProgress.lean` (stub suite): 27 bodies that come one after the other: the words, Stop,
  Refresh View, the bound, an edit, and OK in the middle of a preview.
- `LeanTests/CadPreview.lean` (stub suite): the preview of an operation: typing, a newer value, an older
  answer, refusals, a worker that ends or takes too long, a folder without trust, an edit meanwhile,
  Escape and OK, the workers that run, and what is marked as added and cut away. The flow `cad-preview`
  does it in the app with the real worker.

The lane `cadedits` (`LeanTests/CadEdits.lean`) asks a worker for changes of the features of a part,
writes them and draws the new text. The fixture `tests/fixtures/cad/FeatureWrite.lean` compares the
texts that the writer gives for many files, and undoes random sequences of changes back to the first
text byte for byte. `LeanTests/FeatureWrite.lean` does the same through the editor's own state.

## Alternatives not taken

- **A panel.** See "The tab".
- **Asking for pictures of 1024 pixels.** Past the worker's bound for the slowest sample.
- **Edges projected again each frame.** The projection is linear in the scene's points; the view
  projects once per scene and basis and only places the points each frame.
- **Rotating an existing picture for Top or roll.** Reusing its framing can move the pixels off
  the edges. Both axes travel with a new request.
