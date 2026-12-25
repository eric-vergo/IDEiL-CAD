# The 3D pass

The 3D pass draws a mesh (shaded triangles and their edges) with a depth buffer on the GPU, into a
texture that a frame of the GUI then shows as any other picture. It is the drawing half of a 3D
view: Lean computes every number (the camera, the mesh, what is held) and the C side draws. The
native code is `c/ideil_r_3d.h` (the interface), `c/ideil_r_metal_mesh.m` (the meshes held),
`c/ideil_r_metal_pipe3d.m` (the pipelines and depth states), `c/ideil_r_metal_3d.m` (the draws), `c/ideil_r_metal_msl_3d.c` (the shaders) and
`c/ideil_gui_pass3d.c` (the reader of Lean's commands). The Lean side is `IdeilGui.Pass3D` (the
commands and their bytes), `IdeilGui.Pass3DCamera` (the matrices and the recentered mesh),
`IdeilGui.Pass3DMeshes` (what the GPU holds) and `IdeilGui.Pass3DNative` (the two native calls).
The CAD view uses the pass when its scene has triangles (`cad-view.md`).

## The seam with the 2D frame

The 2D backend records a frame's primitives and encodes them into one command buffer at
`ideil_r_flush` (see "The Metal backend" in `native-view.md`). The 3D pass does not join that
record. Each draw of the pass is one render pass encoded into a command buffer of its own, which is
committed at once on the backend's queue (`ideil_m_queue`), before Lean composes the frame that
shows it:

1. Lean calls `Backend.pass3d` with its commands (on the native backend
   `ideil_gui_pass3d_run`, which runs them on the main thread through `MAIN`). A draw clears the
   3D target and the depth texture, draws, and commits.
2. Lean then lowers the frame, whose picture primitive names the 3D target by its texture id.
   `ideil_gui_end` composes and flushes the frame's command buffer.

Command buffers of one queue run in the order of their commits, and Metal tracks the 3D target
(an ordinary tracked texture) across them. So every flush after the draw samples the finished
picture: the frame's, a shot's, the live resize's and texture command 6. Nothing waits on the CPU.
The pass keeps its own last command buffer (`ideil_r_pass3d_wait`) for its close and for the timings;
the 2D backend's wait (`ideil_m_wait`) is unchanged.

The 3D target is a texture of the table of `c/ideil_gui_imgmem.c`, made by texture command 7
(`TexCmd.Cmds.target`: an RGBA8 target of the given size). Lean gives out its id (`TexCmd.Ids`,
as for every picture) and frees it with texture command 3, as any texture; the close frees it
with every other texture. A mesh's id is given out by `Pass3DMeshes` (from 1, never 0, not again
while held) and freed by a `free` command when the view lets it go or it is evicted; the close
(`ideil_r_pass3d_shutdown` in `ideil_gui_unload`) frees every mesh. The depth textures belong to the
pass: one for each target size of the last 4 drawn at (`IDEIL_PASS3D_DEPTHS`, for the few views of a
frame), the least recently used one made again at a new size. A draw clears its depth texture and stores
it at the end (about 3 MiB of writes at 1024 × 768). Were it not stored, what a draw that loaded
the depth instead of clearing it reads would be undefined: on an M2 Ultra it reads as cleared,
so no test could see a missing clear.

## Commands and answers

A command is a run of 32-bit words, least significant byte first: `upload` (1, the id, the
counts of vertices, triangles, edge points and segments, then the records), `free` (2, the id) and
`draw` (3, the mesh, the target, the clip matrix by columns, the normal matrix by columns, the
clear, face, edge and hidden colors, the edge width, the counts of the marked runs of triangles and
of segments, then the runs: first, count, color). Floats travel as their bits, so a NaN with a
payload and a negative zero arrive as sent. `IdeilProofs.Gui.Pass3D.decode_encode` states that
`decode` gives back every array of commands that `encode` wrote, when each count fits in a word.
The C side answers each command it read: 0 done, 1 refused, 2 unavailable; a command after one that
it could not read has no answer, which Lean reads as refused.

Per frame Lean sends one `draw` (140 bytes, and 12 for each marked run): the camera's matrices, the
style and the marks. The mesh is sent
once, at its upload. A mesh that cannot be held is not made or sent again at later frames (see
"The caps and the eviction"), so nothing per frame grows with the mesh, as long as the views drawn
in turn fit the caps.

## The camera and the recentering

`Pass3DCamera.Camera` is plain fields: the target, the view direction, the up direction, the scale
(half the view's height at the target) and, for a perspective view, the vertical field of view. The
orthographic projection maps the depth of the ball about the target that holds the scene's box to
0 (nearest) and 1; the perspective one puts the eye at `scale / tan (fov / 2)` behind the target,
so that the plane through the target shows the same height, its near plane at the front of that
ball (at least a thousandth of the distance) and its far plane at the back, in Metal's depth range
from 0 to 1.

A 32-bit float has 24 bits: at `10^9` two neighbors are 64 apart. So a mesh is recentered on the
center of the scene's box in 64-bit floats, before anything becomes a 32-bit float
(`Pass3D.Mesh.ofFloats`, `vertexAt`), and the camera's translation (the center less the target)
is also computed in 64-bit floats before the matrix is converted. The stub unit checks a part at
`10^9` whose features are `10^-3` apart: they stay apart, and merge without the recentering.

## The caps and the eviction

`Pass3D.maxMeshes` (8) meshes are held at most, as the picture caches hold 8 pictures: a view
needs one, and a few views and a few recent ones fit. `Pass3D.capBytes` (256 MiB) bytes in all:
about 10 million triangles, enough for every part the CAD view opens, and a small share of the
GPU's memory on every Apple silicon Mac. `Pass3D.meshMaxBytes` (64 MiB) for one mesh: the CAD
scene format's caps on vertices and triangles (60 MiB of records) plus room for the edges. A mesh's
bytes are 24 a vertex, 12 a triangle, 12 an edge point and 4 a segment, counted the same way on
both sides.

`Pass3DMeshes` keeps the meshes in a `MaskStore.Store` (the texture caches' store). A frame of a
view whose mesh is held sends one draw and notes the use. A view whose mesh is not held uploads it
first: when it does not fit, the least recently used meshes are evicted until it fits both caps,
and their `free` commands go before the upload. A view whose mesh was evicted uploads it again at
its next frame, from the scene it still holds, under a new id. Views that together need more than
the caps (more than 8 drawn in turn, or their meshes over 256 MiB) evict each other's meshes and
upload them again at every frame; the view that uses the pass keeps what it draws within the caps.

A key fails when its mesh cannot be held: a mesh over 64 MiB or a key over 255 bytes (found
before anything is sent; the key's length before the mesh is made), an upload that the C side
refused or found the pass unavailable for, or a draw that the C side refused just after the upload
of its mesh (the mesh is then freed). `Meshes.failure?` gives the answer that failed the key, and
the view shows its picture from the CPU. A failed key sends nothing and makes no mesh at later
frames (`Meshes.needsMesh` is false), until the view lets the key go (`Meshes.release`, which also
lets the view try again) or draws under a new key; at most 16 failures are kept, the oldest
forgotten first. Without that record a refused mesh of a million triangles would be made (about
195 ms), encoded (about 78 ms) and sent (24 MB) again at every frame. An upload that was not done
is let go in Lean too, so the store holds exactly what the GPU holds. A draw refused for a mesh
uploaded at an earlier frame means that the C side no longer holds it (the close frees every
mesh): the mesh is let go, and the next frame uploads it once more.

## The checks of the C side

The C side trusts no count. `c/ideil_gui_pass3d.c` reads a command only when all its words are in
the bytes, the counts of an upload checked against the bytes left in 64-bit arithmetic, and stops
at a command that is not whole or has an unknown code. `ideil_r_pass3d_upload` refuses, and changes
nothing, for an id that is 0 or held, a triangle index at or past the vertex count, a segment whose
second point is past the points, a mesh over 64 MiB, a ninth mesh, or a total over 256 MiB.
`ideil_r_pass3d_draw` refuses for a mesh not held, a target that is not a 3D target (a texture of the
table that is not an RGBA8 target, or no texture), an edge width outside 0 to 64 or not a
number, and marked runs that do not fit the mesh: more than 4096 of a kind, a run past the last
triangle or segment (first and count added in 64 bits), or a run that starts before the end of the
one before it. `Pass3D.spansFit` is the model of that check; `IdeilProofs.Gui.Pass3D` states that the
model accepts a well-formed draw and that no run of an accepted draw passes the mesh. A refused command draws nothing; the GPU only ever reads indices that were checked.

## Shading, edges and hidden edges

A face is shaded by the angle of its normal to the light: its color times
`0.3 + 0.7 (0.5 + 0.5 n·l)`, where `l` is the direction to the light. The CAD view has a light that
stands still in the scene (`CadGpu.lightDir`), above, in front and a little to the right, so that
each of the six directions of a block has a brightness of its own: 0.94 for the top, then 0.83, 0.72,
0.58, 0.48 for front, right, left and back, and 0.36 for the bottom. A light at the viewer
(`Camera.light? = none`) gives the three faces of a block that are seen from its corner one and the
same grey. The cosine goes over the whole range, with no edge where a face turns away from the light,
so a round wall has no dark stripe. The triangles draw with the depth test `less` and depth writes. The edges are screen
space quads of the given width in pixels with square ends, and they write no depth.

An edge's quad has the depth of the segment's line across its whole width, but a face around the
edge changes depth across that width: where the face slants to the view, or two faces meet in a
valley, the face comes nearer than the line beside it, and would hide the edge's outer columns, or
all of it. So each triangle is pushed back by its depth slope (the most its depth changes from one
pixel to the next) times the edge width plus one pixel (Metal's slope-scaled depth bias): across a
quad, whose pixels are at most the width from the line in any direction, a face comes nearer than
the line by less than that. The edges then show their whole width on any face they lie on. The
bias is the classic polygon offset of hidden-line drawing, and it has the classic cost: within the
edge width of a face that is nearly edge-on to the view, an edge or a face just behind it can show
through. On top of it the edges are moved toward the viewer by `2·10^-4` of the depth range, so
that an edge whose 32-bit points round to a depth just behind the face they lie on (a face square to
the view has no slope to push it back) still shows. The GPU test checks both: edges on faces at 20°
and 45°, and in valleys at 30° and 45°, also 0.4 pixel off a pixel center, show every column of their
width at 64 and at 1024 pixels, and an edge `10^-4` of the depth range behind its face shows.

An edge behind a face is drawn dimmed: it is blended in the hidden color (the depth test `greater`); a
hidden color whose alpha is 0 skips it, and hidden edges are then not drawn. The visible edges then
draw with `less or equal`. The blending keeps the target's alpha, so the target stays opaque.

## Marked faces and edges

A draw can give runs of the mesh's triangles and segments a color of their own (`Pass3D.Span`): the
faces and edges that are selected or pointed at. The mesh on the GPU knows nothing of them, so a
change of the marks costs one draw and no upload.

Every triangle is drawn once. The triangles go to the GPU in the order of the mesh, in parts: a
marked run in its color, the triangles between the runs in the faces' color. A
second drawing of the marked triangles over the first would meet its own depth, and which of the two
shows would hang on rounding, pixel by pixel. The order of the mesh is kept, so that where two faces
share a depth the same one shows with marks and without. For this the runs must come in order, none
over another; the C side refuses others.

A marked face is shaded less than the others: it keeps at least `Pass3D.markFloor` (0.9) of its
color, where an unmarked face goes down to 0.3. At 0.3 to 0.7 the orange reads as brown; with no
shading at all, two marked faces side by side would be one flat shape. The floor travels in the
alpha byte of the run's color.

Marked edges are three times as wide as the others (`IDEIL_PASS3D_MARK`), and are drawn after them,
over the thin edge below. To show their whole width on slanted faces and in valleys they need the
faces pushed back by three edge widths plus one pixel. With that bias for the whole picture, pixels
along silhouettes all over the solid would change as the pointer moves over an edge (774 of them at
1024 pixels on the sample plate), which reads as a flicker. So the marked edges get a render pass of
their own in the same command buffer: it keeps the colors, clears the depth, draws the triangles into
the depth alone (blended with alpha 0) with the larger bias, then the marked edges in front of them.
Only pixels of the marked edges change. Without a marked edge there is no second pass.

`CadGpu.marksOf` makes the runs of a view: the triangles of each marked face and the segments of
each marked edge, in the colors of `Ideil.UI.Cad.Mark.color`, neighbors of one color joined. At most
4096 runs of a kind are sent; when more were left, the view says that not all
marked parts are shown (`Cad.GpuNote.marksCut`).

## When the shaders do not compile

The pass compiles its shaders at its first use (`Backend.pass3dReady` or the first command). When
there is no device or they do not compile, it prints one line on stderr (naming the cause: no
device, the compiler's message, or a pipeline that could not be made), draws nothing, and answers
every upload and draw unavailable and every free done (there is nothing to free); `pass3dReady` is
false, `Pass3DMeshes` fails the key of the view at its first upload, and the view keeps its
picture from the CPU. The 2D backend is not affected.

## The tests

* The stub unit `LeanTests/Pass3D.lean` reads the commands back from the stub's logged bytes: an
  upload and a draw at the first frame, one draw when only the camera changed, a free, the
  eviction past each cap, the failures (later frames send no mesh and make none after the pass
  was found unavailable, an upload was refused, a mesh was over the cap of one mesh, a key was too
  long, or a draw was refused just after its upload; a release tries again; a draw refused for a
  mesh that the C side no longer holds uploads it once more), the stub's answers as the C side's
  (a draw only into a 3D target, the whole commands before one cut short), the matrices against
  projections of a block's 8 corners by hand (orthographic, from two sides, and perspective), and
  the far part. For marks it checks the encoding, one draw and no upload when they change, and each
  refusal. The stub answers from `Pass3D.Model`, the model of the C side's checks; it does not
  see texture commands, so a test names its 3D targets in the model.
* The test program `ideil-pass3d-test` (`LeanTests/Pass3DGpu.lean`, `c/ideil_gpu_probe.c`)
  draws on the GPU without a window and reads the frame back: the nearer of two overlapping
  triangles in either order, an edge on a face, a hidden edge dimmed and not drawn, a second frame
  identical, edges on faces at 20° and 45° and in valleys at 30° and 45° (also 0.4 pixel off a pixel
  center) with every column of their width in the edge color at 64 and at 1024 pixels, an edge
  `10^-4` of the depth range behind its face shown, one 0.3 behind a face at 45° hidden, and
  hostile commands refused without a draw or a crash. Of marks it checks that a marked face takes its
  color on exactly the pixels that it had, that a marked edge shows its whole width (on slanted faces
  and in valleys too), not through a face, and changes no pixel but its own, the refused runs, and a golden picture of a block with
  marked faces and edges, one letter a pixel (`tests/fixtures/pass3d/marks.txt`), in the colors of a
  dark and of a light theme; `--record` writes it again and `--pictures FOLDER` writes pictures of
  the sample plate to look at. Each of these faults made it fail when
  planted: the depth test `always`; the depth loaded instead of cleared (`MTLLoadActionLoad`); the
  3D command buffer committed after the frame's flush; the faces without their slope bias; the
  edges without their margin toward the viewer. It then ends the pass and starts it on a text that is
  no shader (`ideil_gpu_probe_shaders`, in the program's own test object): the pass is not ready,
  uploads and draws are answered unavailable and frees done, the target keeps its pixels, the message
  is on stderr once, and the pass started afresh on its own shaders draws the same frame. `qa.sh` builds and runs the program (its stages `pass3d-build` and
  `pass3d`); a change to `c/ideil_r_metal*` or to the pass's Lean modules is checked with it before
  it lands (the gate's `--test .lake/build/bin/ideil-pass3d-test --all`).

## Alternatives not taken

* **The 3D draw inside the 2D frame's command buffer.** The record of the 2D backend is a list of
  passes of quads with one pipeline; a depth attachment, a second pipeline and mesh buffers would
  spread through it, and an Objective-C file of the backend would change for each. A command
  buffer of its own keeps the 2D backend as it is and gives the same order.
* **A view of its own (a CAMetalLayer per 3D view).** Two layers do not compose with the frame's
  chrome, clips, shots and the live resize, which all read one frame.
* **Waiting for the draw on the CPU before the frame.** Not needed: the queue orders the command
  buffers, and a wait would cost a GPU round trip on every frame.
* **Meshes sent with every frame.** 24 MB a frame at a million triangles; the upload once and a
  draw of 140 bytes a frame keep the frame's cost independent of the mesh.
* **Eviction decided in C.** It would be policy outside Lean; the C side checks the caps only as a
  guard.
* **32-bit positions without the recentering.** Parts far from the origin would lose their small
  features (see the stub unit's far part).
* **Hidden edges by a second depth pass with a stipple.** A blended color behind the depth test
  shows the same and costs one draw.

## Measurements

On an Apple M2 Ultra (macOS 26.6), `ideil-pass3d-test --measure`, three runs, a 1024 × 768
target, the shaders compiled before the clock starts. The upload is the native call alone (the copy
into the GPU's buffers); the frame is the native call of one draw and the wait until the GPU
finished, the mean of 20 frames. Lean's work to make and encode the mesh happens once, at the
upload.

| Triangles | Bytes | Mesh made in Lean | Encoded | Upload | Frame |
|---|---|---|---|---|---|
| 10 082 | 245 476 | 2.0–2.1 ms | 0.77 ms | 0.06–0.07 ms | 0.45–0.49 ms |
| 1 002 528 | 24 094 756 | 194–199 ms | 79–80 ms | 2.7–2.9 ms | 0.64–0.77 ms |

The depth stored after each draw costs nothing measurable here: the same probe with the depth not
stored gave frames of 0.46–0.52 ms and 0.70–0.73 ms. A refused mesh of a million triangles would
cost the time to make and encode it at every frame if it were made again (see "The caps and the
eviction"); a failed key makes it once.
