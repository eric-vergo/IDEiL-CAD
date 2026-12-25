# The CAD scene format

A scene is the geometry of one solid, or of a part of several bodies, as the CAD worker computes it
for the viewport: a table of vertices with normals, faces made of triangles over that table, each
with the kind of its surface and the names the recipe gives it, edges drawn as polylines, each with
the faces that meet in it and its place among the edges between them, a label for each face and
edge, the bounding box of it all, one deviation that bounds how far the drawing may be from the
solid, the bodies of a part of several, and a message. The worker evaluates the code of the opened
folder and writes the scene to a file; the GUI reads that file and draws it. The file is plain
numbers and identifiers, with nothing to evaluate, so the GUI never links or runs the CAD kernel,
and it reads the file as input it does not control.

This note specifies the file byte by byte, the checks a reader must make, the caps it applies, and
where the files live. A reader written from this note in another language must accept exactly the
files that `CadView.Scene.decode` accepts and read them as the same scene.

Where the parts live:

- The package `cadview/` (module root `CadView`, its own `lakefile.toml`), which the root package
  requires by path. It imports nothing of IDEiL and depends on leancad for the command `#cad`
  (`docs/design/cad-command.md`); the modules of the format import only Lean's core library, so a
  program that imports `CadView.Scene` to read scenes links no CAD kernel.
- `cadview/CadView/Scene/Basic.lean`: the types (`CadView.Scene`, `Face`, `Edge`, `Label`, `Box`),
  `Scene.label` (always approximate), `Scene.bound?` and `Scene.tightBox`.
- `cadview/CadView/Scene/Format.lean`: the magic, the version, the record sizes, the caps (`Caps`
  and the named constants), the rule of the deviation `deviationOk`, the text rule `textCharOk`.
- `cadview/CadView/Scene/Color.lean`: the words for colors and the default colors of bodies.
  `cadview/CadView/Scene/Merge.lean`: a scene without the bodies that its reader has (`held`,
  `merge`).
- `cadview/CadView/Scene/Encode.lean`: `Scene.encode`. `cadview/CadView/Scene/Decode.lean`:
  `decode`, `Refusal`, `encodeChecked`.
- Tests: `LeanTests/CadScene.lean` (a unit of the stub suite, `LeanTests.CadScene.run`), the golden
  files `tests/fixtures/cadview/version-4/` (and those of versions 1 to 3 beside them, which the
  decoder refuses), and the fuzz targets
  `cad-scene-decode` and `cad-scene-roundtrip` in `LeanTests/Fuzz/CadScene.lean` (program
  `ideil-fuzz`).
- The layer table `scripts/layers.txt` puts the format's modules in the layer `Scene`, which may
  import nothing of IDEiL and nothing of the `Lean` library or the CAD kernel (`pure-layer`,
  `forbid LeanKernel`); the UI core and the services may import it. Its row
  `isolated cadview : CadView Lean Std LeanKernel` limits every module of the package to imports of
  the package itself, of `Init`, of Lean's library and of leancad's kernel, so no other package of
  the workspace can creep in; the command's modules are in the layer `Cad`.
- `cadview/lean-toolchain` names the root's toolchain. The sealed build refuses another one. The
  quick toolchain check (`scripts/toolchain-suites-check.py`, rule H) compares the toolchain files
  of the nested packages it reads: those that require the root, and the packages that the root
  requires by path where the check reads those too.

## Labels

Every face and edge carries one of two labels:

- `approximate` (byte 0): the part's geometry comes from floating-point or traced computation;
- `exact` (byte 1): the kernel computed the surface or curve the part stands for exactly. Nothing
  proves it, and the triangles or points that draw the part are still approximations of it.

The format has no way to say that something is proved: no third label byte is accepted, and the
label of the whole scene is a field that must be 0 (approximate). A scene is a picture of a solid,
so it is approximate as a whole, whatever its parts say. A label is the claim of the worker that
wrote the file, never a checked fact.
The CAD view reads no label from a scene: it shows every part of a scene as approximate, whatever
its label says (`docs/design/cad-view.md`, "Labels").

## The deviation

A scene carries one deviation, a number in the units of its coordinates (the units of the solid's
own coordinates; the format knows no unit of length). It is the writer's claim of how far the
drawing may be from the solid, both ways:

- When it is positive, call it `d`: every point of a triangle of a face lies within `d` of that
  face (the trimmed face of the solid, not the whole surface it lies on), every point of an edge's
  polyline lies within `d` of that edge, every point of a face that has triangles lies within `d`
  of the face's triangles, and every point of an edge lies within `d` of its polyline. So the
  drawing is within `d` of the solid, and the solid's drawn parts within `d` of the drawing.
- `0` states no bound. A scene carries `0` when it has no triangles and no polyline, or when one
  part is drawn without a bound: an edge drawn from points that the kernel traced, a face left
  without triangles while its edges are drawn, an edge drawn from points that are not a sampling
  of a known curve. A reader then says nothing about how close the picture is.
- A face without triangles is drawn by nothing, so the second half of the claim says nothing about
  it; a scene whose writer leaves a face without triangles states `0`, so that a positive number
  is never read as covering a part that is not drawn.

The number is a claim about floating-point output, made by a writer that runs the code of the
opened folder; like the labels, it is approximate and checked by nothing in the reader. How the
CAD worker computes it, kind of surface by kind, is in `docs/design/cad-mesh.md`. It must be
finite and its sign bit clear: a negative number or a negative zero is refused, so that `0` has
one encoding. `Scene.bound?` gives it as an option, `none` for `0`.

## The file

All numbers are little-endian. `u8`, `u32` are unsigned integers of 1 and 4 bytes; `f64` is an
IEEE 754 binary64 number of 8 bytes, stored by its bits (a negative zero stays one). Every length
and count comes before the data it describes. There is no padding and no alignment beyond what the
layout gives (the vertex table starts at offset 88, a multiple of 8). Offsets below are from the
start of the file.

### Header (88 bytes)

| Offset | Size | Type | Field | Rule |
| --- | --- | --- | --- | --- |
| 0 | 8 | bytes | magic | `43 41 44 53 43 45 4E 45` (`CADSCENE` in ASCII) |
| 8 | 4 | u32 | version | 4 |
| 12 | 4 | u32 | label of the scene | 0 (approximate) |
| 16 | 8 | f64 | box low x | finite |
| 24 | 8 | f64 | box low y | finite |
| 32 | 8 | f64 | box low z | finite |
| 40 | 8 | f64 | box high x | finite, at least low x |
| 48 | 8 | f64 | box high y | finite, at least low y |
| 56 | 8 | f64 | box high z | finite, at least low z |
| 64 | 8 | f64 | deviation | finite, sign bit clear (0 or positive, not -0) |
| 72 | 4 | u32 | V, vertices | at most 2^20 |
| 76 | 4 | u32 | F, faces | at most 65536 |
| 80 | 4 | u32 | E, edges | at most 65536 |
| 84 | 4 | u32 | M, bytes of the message | at most 65536 |

A file of any version other than 4 is refused (`unknownVersion`), whatever follows the version. The
golden files of `tests/fixtures/cadview/version-1/`, `version-2/` and `version-3/` have other
layouts; they are kept as tests of that refusal.

The box is closed: a point `(x, y, z)` lies in it when `low ≤ coordinate ≤ high` on each axis,
compared as IEEE numbers (so `-0` and `0` are equal).

### Vertex table (48 × V bytes, from offset 88)

Vertex `i` (counted from 0) is at offset `88 + 48 i`:

| Offset in the vertex | Size | Type | Field | Rule |
| --- | --- | --- | --- | --- |
| 0, 8, 16 | 8 each | f64 | position x, y, z | finite, in the box |
| 24, 32, 40 | 8 each | f64 | normal x, y, z | finite |

A normal is not required to have length 1 and is not compared with the box.

### Faces (F records, right after the vertex table)

| Size | Type | Field | Rule |
| --- | --- | --- | --- |
| 4 | u32 | identifier | unique among the faces |
| 1 | u8 | label | 0 (approximate) or 1 (exact) |
| 4 | u32 | S, bytes of the kind of its surface | at most 32 |
| S | bytes | kind of its surface | UTF-8, the text rule without line breaks |
| 4 | u32 | K, tags | at most 32 |
| K times 4 + T | u32, bytes | T, the bytes of a tag, then the tag | T at most 256; UTF-8, the text rule without line breaks |
| 4 | u32 | N, triangles | the triangles of all faces together at most 2^21 |
| 12 × N | u32 each | indices | three per triangle, each below V |

A face of no triangles is allowed. The three indices of a triangle are its corners in order; the
format does not prescribe a winding. The faces are in the order of the kernel's faces
(`LeanKernel.Brep.faces`), and a face's place in that order, from 0, is how an edge names it. The
kind of the surface is the kernel's word (`LeanKernel.Surf.kind`: `plane`, `cylinder` and so on), or
empty when the writer does not say; it is text for display, and a reader decides nothing by it. The
tags are the names that the recipe gives the parts around the face, in the kernel's order
(`LeanKernel.Brep.faceTags`).

### Edges (E records, right after the faces)

| Size | Type | Field | Rule |
| --- | --- | --- | --- |
| 4 | u32 | identifier | unique among the edges |
| 1 | u8 | label | 0 or 1 |
| 1 | u8 | steady | 0 or 1 |
| 1 | u8 | K, faces that meet in it | at most 4 |
| 4 | u32 | place among the edges between the same faces | any |
| 4 × K | u32 each | places of those faces | each below F, in increasing order |
| 4 | u32 | P, points | at least 2; the points of all edges together at most 2^20 |
| 24 × P | f64 each | points | x, y, z of each point in order: finite, in the box |

The points are the polyline's vertices in order. Faces and edges have separate identifier spaces:
a face and an edge may share an identifier. The edges are in the order of the kernel's edges
(`LeanKernel.Brep.edges`); one that the writer cannot draw is left out, so an edge's identifier, not
its place in the file, is its index in the kernel's list.

An edge is told apart by its faces and its place among the edges between them, from 0
(`LeanKernel.EdgeTags.nth`). K is 1 for the seam of a face with itself, 2 as a rule, more where parts
of the solid touch along the edge, and 0 when the writer does not say. The steady byte is 1 when the
place comes from exact numbers. It is 0 when an edge between the same faces is on a traced curve,
whose arcs are put in order by floating-point numbers: the place can then name another arc after a
small change, and a reader must not use it to find the edge again.

### Bodies (right after the edges)

A `u32` B, at most 4096, then B records. B is 0 for a single solid.

| Size | Type | Field | Rule |
| --- | --- | --- | --- |
| 4 + N | u32, bytes | N, the bytes of the name, then the name | N at most 1024; UTF-8, the text rule without line breaks; no other body has it |
| 4 | u32 | color, `0x00RRGGBB` | at most `0xFFFFFF`, or `0xFFFFFFFF` for none |
| 16 | u64 each | key, two words | any |
| 1 | u8 | state | 0 drawn, 1 kept, 2 pending, 3 failed |
| 4 | u32 | divisions | any |
| 8 | f64 | deviation | finite, sign bit clear |
| 4 + N | u32, bytes | N, the bytes of the message, then the message | N at most 65536; the text rule of the message |
| 12 | u32 each | vertices, faces, edges of the body | 0 unless the state is 0 |

The vertices, faces and edges of a body are a run of those of the scene, after those of the bodies
before it. The runs make up the scene, and a face or an edge names only a vertex or a face of its
own body. So one body can be taken out of a scene, or put into another, by moving three runs.

- **Name.** The name of the body in the part; what commands and the color clause of `#cad` use.
- **Color.** What the file gives the body. A reader gives a body without one the color of its place
  in a list of its own (`defaultColor`).
- **Key.** What tells the recipe of the body from others: two hashes of its bytes. Two zeros are a
  recipe that the writer does not tell apart. No number and no label depends on a key.
- **State.** `drawn`: the geometry is here. `kept`: the reader said that it has the geometry of this
  key at this resolution or a finer one, so it is left out. `pending`: the writer sent the scene
  before this body was ready, and a later request has it. `failed`: there is no drawing, and the
  message says why.
- **Divisions and deviation.** The resolution at which the body was drawn, and its own bound. The
  bound of the scene is the largest of the bodies drawn, or 0 when one states none.

### Message (M bytes, right after the bodies)

UTF-8 text under the text rule, where a line feed (U+000A) and a tab (U+0009) are also allowed. The
file ends right after the message: a byte after it is refused.

### The text rule

A tag, the kind of a surface or the message is valid UTF-8 (no overlong form, no surrogate, nothing above U+10FFFF) and
holds none of these characters (the kind of a surface follows the rule of a tag):

- the control characters U+0000 to U+001F and U+007F to U+009F, except U+0009 (tab) and U+000A
  (line feed) in the message;
- the characters that change the order of the text around them, Unicode's `Bidi_Control` set:
  U+061C, U+200E, U+200F, U+202A to U+202E and U+2066 to U+2069;
- the line and paragraph separators U+2028 and U+2029;
- in a tag, the characters that show as nothing or as an empty glyph: U+00AD, U+034F, U+115F,
  U+1160, U+17B4, U+17B5, U+180B to U+180F, U+200B to U+200D, U+2060 to U+206F, U+2800, U+3164,
  U+FE00 to U+FE0F, U+FEFF, U+FFA0, U+FFF0 to U+FFFC, U+1BCA0 to U+1BCA3, U+1D173 to U+1D17A and
  U+E0000 to U+E0FFF;
- in a tag, the private-use code points U+E000 to U+F8FF, U+F0000 to U+FFFFD and U+100000 to
  U+10FFFD, and the 66 noncharacters: U+FDD0 to U+FDEF, and the last two code points of each plane
  (U+FFFE, U+FFFF, U+1FFFE, U+1FFFF, and so on to U+10FFFE and U+10FFFF);
- in the message, the characters that show as nothing or as an empty glyph, except the joiners
  U+200C and U+200D and the variation selectors U+FE00 to U+FE0F, which the writing of some scripts
  and the sequences of emoji need. The message may hold private-use code points and
  noncharacters.

These are three classes of IDEiL's own (`Ideil.Core.Invisible`): the characters that its editor
flags as bidirectional or invisible (`kind?`), the default-ignorable code points of Unicode 15.0
(`defaultIgnorable`), and the characters that the fonts of macOS draw as an empty glyph
(`blankGlyph`: U+2800 and U+FFF9 to U+FFFC). The package restates them (`bidiControl`,
`invisibleChar`, `defaultIgnorable`, `blankGlyph`, `hiddenChar` and `messageJoiner` in
`Format.lean`), because it imports nothing of IDEiL, and a unit test compares the rule with the
three classes over every code point. The private-use code points and the noncharacters
(`privateOrNonchar`) need no table. So a scene cannot send a terminal sequence, break a line of a
tag, or reorder the text it is shown in, and two tags do not differ only by a character of these
three classes, a private-use code point or a noncharacter. Other characters that can look alike are
allowed: the spaces other than U+0020 (U+00A0, U+2000 to U+200A, U+202F, U+205F, U+3000) show as a
blank, a combining mark shows on the character before it, letters of different scripts can share a
shape (`a` and `а`), and an unassigned code point is drawn by a font as a placeholder or as
nothing (on macOS, U+0E00, U+181A to U+181F, U+FB0F and some others draw as nothing; refusing them
would need a table of the assigned characters of one version of Unicode). A display that must tell
two tags apart writes them as `Ideil.Core.Invisible.visibleName` does. The CAD worker writes
the names from the recipe in kernel order (see [Mesh](cad-mesh.md#identifiers-labels-tags)).
An unnamed face has K = 0. A tag need not be unique across faces.

## The decoder

`decode (b : ByteArray) (caps : Caps := {}) : Except Refusal Scene` is a total function: on any
bytes it returns a scene or a `Refusal`, never reads past the end of `b`, and allocates for a
count or a length only after that count or length has passed its cap and fits the bytes left. Its
checks, in the order it makes them (the first that fails is the refusal):

1. The file is at most 64 MiB (`tooLarge`), and at least 8 bytes (`truncated 0 8`).
2. The magic (`badMagic`), the version (`unknownVersion`), the label of the scene
   (`sceneLabel`). A field cut by the end of the file is `truncated offset size`.
3. The six numbers of the box are finite (`notFinite offset`), and the box is not inverted on any
   axis, x first (`invertedBox axis`). The deviation is finite (`notFinite 64`) and its sign bit
   is clear (`negativeDeviation 64`).
4. V, F, E, M within their caps, in that order (`overCap`).
5. The rest fits: `48 V + 17 F + 63 E + 4 + M` is at most the bytes after the header
   (`pastEnd 88 body need left`). 17 and 63 are the fewest bytes of a face and of an edge (an edge
   has at least two points). So a header whose counts ask for more than the file holds is refused
   before anything is allocated, whatever the counts are.
6. The vertices: each number finite (`notFinite`), each position in the box (`outsideBox` at the
   vertex's offset).
7. The faces, record by record: the label (`badLabel`), the length of the kind of its
   surface (`overCap surfaceBytes`, then `pastEnd` when it runs past the end) and its text (`badUtf8`,
   `refusedChar` with the first refused character), the count of tags (`overCap tags`), for each tag
   its length (`overCap tagBytes`, `pastEnd`) and its text in the same way, the count of triangles (`overCap triangles` with the running total, then `pastEnd` when
   `12 N` bytes are not left), each index (`badIndex` at its offset). After the last face, the
   identifiers (`duplicateId faces` with the smallest shared identifier).
8. The edges, record by record: the label, the steady byte (`badFlag`), the count of its faces
   (`overCap edgeFaces`), each face's place (`badFace` when it is F or more, then `faceOrder` when it
   does not come after the one before it), the count of points (`overCap points` with the
   running total, `pastEnd` when `24 P` bytes are not left, then `shortEdge` when P < 2) and each
   point (`notFinite`, `outsideBox`). After the last edge, `duplicateId edges`.
9. The count of the bodies (`overCap bodies`, then `pastEnd` when 53 bytes for each are not left),
   and record by record: the name (`overCap bodyNameBytes`, `pastEnd`, `badUtf8`, `refusedChar`),
   the color (`badColor`), the state (`badState`), the deviation (`notFinite`, `negativeDeviation`),
   the message, and no geometry unless the body is drawn (`bodyGeometry`). After the last body, the
   names (`duplicateName`).
10. The message's text (`pastEnd`, `badUtf8`, `refusedChar`).
11. Nothing after the message (`trailing offset size`).
12. The runs of the bodies, when there are any: their sums (`bodyRuns` for the vertices, the faces
    and
    the edges in this order), then each body's faces and edges (`otherBody`).

Every count is read as an unsigned 32-bit number and compared in arbitrary-precision arithmetic, so
no product or sum overflows. The memory a decode takes is bounded by the file: a vertex takes 48
bytes in memory as in the file, an index 8 bytes in memory for 4 in the file, so a decoded scene is
at most about twice its file (128 MiB). A tag takes the header of a text in memory for its 4 bytes
of length in the file, and the cap on the tags of a face bounds how many there are.

A reader in another language need not report the same refusal, but it must refuse every file this
decoder refuses and accept every file it accepts.

## The caps

| Cap | Value | Why |
| --- | --- | --- |
| file | 64 MiB | A decoded scene is at most about twice its file; this keeps one scene near the budget of one picture of an image tab. It holds more than a million vertices, far more than a part tessellated for a screen needs. |
| vertices | 2^20 | A part tessellated finely enough for a screen has some tens of thousands; a million leaves a wide margin and fills 48 MiB of the file. |
| triangles (all faces) | 2^21 | A closed mesh has about two triangles for each vertex. |
| faces, edges | 65536 each | The boundary of a solid the kernel computes in seconds has hundreds of faces and edges. |
| points (all edges) | 2^20 | The same budget as the vertices. |
| tags of a face | 32 | One for each named part of the recipe around the face; a few levels are usual. |
| tag | 256 bytes | A name that a user gives a part is a short identifier. |
| kind of a surface | 32 bytes | One of the kernel's few words. |
| bodies | 4096 | The 3D pass draws at most so many runs of one color. |
| name of a body | 1024 bytes | A split adds its own name to that of the body that it splits. |
| faces of an edge | 4 | Two as a rule; four where two parts of the solid touch along it. |
| message | 64 KiB | A few paragraphs. |

`Caps` holds them; a test lowers one to reach it with a small file.

## The encoder and the round trip

`Scene.encode` writes the layout above. `encodeChecked` refuses a scene whose flat arrays are not
whole records (`uneven`) and returns the bytes only when `decode` accepts them, so a writer never
produces a file the reader refuses. The law is: for every scene `s` that `encodeChecked` accepts,
`decode (encode s)` is `s`, field by field and number by number (by their bits). It is tested, not
proved. A proof is possible: in Lean's logic a `Float` is a structure over its 64 bits
(`Float.Model`), and `Float.toBits` and `Float.ofBits`, the only float operations the law needs,
are defined through it, so the kernel reduces them. But a proof needs lemmas about the byte-level
reader and writer (the little-endian assembly, the reader's state, the loops over the records) and
a round trip of `Float.ofBits` over the bits, which core Lean does not provide, and that costs more
than the format does today. The tests are the round trips of the unit (an empty scene, a square, a
scene of edge-case numbers, a grid of 900 vertices, and a second writer written separately from the
encoder) and the fuzz target `cad-scene-roundtrip` over generated scenes.

The encoding is canonical: every accepted file is the encoding of the scene it decodes to (there
is one encoding of each scene, and no byte is ignored). The fuzz target `cad-scene-decode` checks
this, and checks every accepted scene against a separate statement of the rules
(`LeanTests.Fuzz.CadScene.wellFormed`).

## Bodies that the reader has

A request for a scene names the keys of the bodies whose geometry the view has at the resolution
asked (`Scene.held`). The writer leaves these bodies out, and the reader puts them back from its
last scene (`Scene.merge`). A body that the writer could not draw keeps its older drawing with the
reason. The merged scene is checked as the parts were: each part came through the decoder, `merge`
moves whole runs, and a body that would take the scene over a cap is left out, which its message
says. A scene that leaves out a body that the reader does not have is refused.

## Where the files live

The worker writes scene files; the GUI reads them. Both sides follow these rules.

- **Folder.** The cache folder that `Ideil.Project.CacheDir.dirFor` gives, with the subfolder
  `cad-scenes` and no variable of its own, so that whatever moves the cache folder moves it, and a
  test run under a scratch home keeps it there. No other code names the path. When the rule
  gives no folder (`off`), no scene file is written and the viewport shows no geometry. Inside it,
  each running instance of IDEiL has a folder of its own, named by its process id and a random part,
  made by the GUI with mode 0700 and held open by its descriptor in the way of the recovery folder
  (`docs/design/recovery-and-hot-exit.md`, "The folder held open"); the GUI passes the worker that
  folder, and the worker writes only there.
- **Names.** A file is named by the lowercase hexadecimal SHA-256 of its bytes, with the extension
  `.scene` (64 hex digits, then `.scene`). The worker writes the bytes to a temporary name in the
  same folder (`.<random>.tmp`, created with `O_EXCL`), then renames it to its final name, so a
  reader never sees a partial file. Two identical scenes share one file (see **Removal**).
- **Mode.** Files 0600, folders 0700, both owned by the user.
- **Reading.** The GUI takes from the worker's answer only the hash. It builds the path itself from
  its own instance folder and the hash, and refuses an answer whose hash is not 64 lowercase hex
  digits. It opens the file relative to the held descriptor without following a link and without
  blocking, reads it only when the opened descriptor is a regular file, reads at most 64 MiB + 1
  bytes (a larger file is refused unread), compares the SHA-256 of the bytes with the name, and
  only then decodes. A folder no longer trusted shows nothing, whatever is in the cache.
- **Removal.** A view stops using a scene file when a newer scene of its solid replaces it, when
  its document closes, or when trust in its folder is withdrawn. Two views (two documents, or two
  solids of one document) that show the same bytes use the same file, so the GUI counts the views
  that use each file of its instance folder and removes a file when its count reaches zero. A newer
  scene equal to the old one has the same name, so its view keeps using the file. The instance
  folder is removed when the instance quits (`Ideil.Rt.IO.removeAll`). At start, the folders of
  instances whose process is gone are removed, as stale recovery folders are. Nothing in the cache
  is needed after the instance that made it ends. The GUI counts a view for a file only once it has
  read the worker's answer that names it, so a file can be removed between the worker's rename and
  that read (another view let go of the same bytes). A read that finds no file of the answer's name
  is a stale answer: the view shows nothing new and asks the worker for its scene again, which
  writes the file again, at most three more times; after that the request fails with a plain
  message that the file did not appear (`Ideil.Project.CadWorker`, `docs/design/cad-worker.md`).

The hash does not make the content trusted: the worker runs the folder's code and can write any
bytes it likes, so the decoder's checks apply to every file. The hash ties the bytes the GUI reads
to the answer the worker gave, so another file put in the folder, or a file changed after it was
written, is not read as that answer.

## Alternatives considered

- **JSON lines** (as the engine protocol): readable, but a mesh of a million vertices in text is
  several times larger and slower to parse, numbers lose their bits unless written with care, and
  the parser's own bounds would have to be shown again.
- **glTF or GLB:** a general format with buffers, accessors, extensions and URIs; a reader would
  have to refuse most of it, and it has no place for labels or names without extensions.
- **A table of vertices per face:** simpler records, but shared vertices are repeated, and an index
  check is still needed for the triangles.
- **32-bit numbers:** half the size, but a part far from the origin loses visible precision in
  32 bits; 64 bits keep the worker's numbers as computed, and the cap still bounds the file.
- **Lean's own serialization** (`.olean`-style compacted regions): not designed for untrusted
  input.

## Measurements

On the development machine (Apple M2 Ultra), a grid scene of 490000 vertices and 977202 triangles
in 699 faces (35 MB) encodes in about 100 ms and decodes in about 140 ms, with a peak resident set
of about 120 MB for the program that holds the scene, its bytes and the decoded copy.

## What is tested

- `LeanTests/CadScene.lean`: the round trips; a second writer that builds files byte by byte from
  this note's tables; the golden files `square.scene`, `extremes.scene` and `bodies.scene` of
  version 4, compared byte for byte both ways, and those of versions 1 to 3, refused as of their
  versions; one refusal for each check of the decoder, each with a file built to trip exactly that
  check and the exact refusal (offset and values) expected, including counts and lengths of `2^32 -
  1`, sizes that pass one cap and fail the next, a valid header with a cut body, NaN, infinities and
  the largest finite numbers, an inverted box on each axis, a deviation that is not a number,
  infinite, negative or a negative zero, duplicate identifiers, and every refused character class in
  a tag and in the message (private-use code points and noncharacters among them); and the text rule
  against IDEiL's three classes of characters that show as nothing, over every code point.
- `LeanTests/Fuzz/CadScene.lean`: `cad-scene-decode` (any bytes: encodings of generated scenes
  whose texts now and then hold a refused character, as they are or mutated, with a count set
  large, or random bytes after a valid start; an accepted file must be well formed by a statement
  of the rules that uses none of the decoder's checks, and canonical) and `cad-scene-roundtrip`.
- `LeanTests/Fuzz/Extreme.lean`: the largest scene that each of the caps of faces, edges, vertices
  and triangles allows, encoded and decoded under a time limit, so a decoder that turned quadratic
  in its bytes fails; and 262,144 faces, and as many edges, without tags under caps raised to that
  count, so that a quadratic check of the identifiers fails too (it took 58 s on each against a
  limit of 5 s, where the linear check takes 130 and 230 ms).
- `scripts/layer-check.sh`: the format imports nothing of IDEiL, of the `Lean` library, of the CAD
  kernel or of any other package. Its self-test plants an import of IDEiL and one of the kernel into
  a module of the format, and an import of IDEiL into a module of the package under its `isolated`
  row; the same rows refuse an import of another package or of the `Lean` library, which the
  self-test does not plant.

## Known limits

- Every number is finite, but a difference or a sum of two can overflow: a box may run from the
  most negative to the most positive finite double, and then its width is infinite. A reader that
  frames the camera or normalizes a vector from a scene scales by the largest magnitude first, or
  handles an infinite width.
- Normals are not checked for length, and triangles are not checked for degeneracy or winding: a
  bad normal or a degenerate triangle draws badly, and does no other harm.
- A tag is text without meaning to the format, and two faces may carry the same tags.
