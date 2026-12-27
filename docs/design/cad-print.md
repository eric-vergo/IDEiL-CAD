# Files for 3D printing

**File: Export for Printing…** writes a solid, a loft, or the bodies of a part as STL or 3MF files.
The code:

- `cadview/CadView/Cad/Print/Closed.lean`: triangles as one closed surface, checked (`Shell`);
- `cadview/CadView/Cad/Print/Tree.lean`: triangles that pass through each other, and the thinnest
  wall;
- `cadview/CadView/Cad/Print/Stl.lean`, `cadview/CadView/Cad/Print/ThreeMf.lean`: the two formats;
- `cadview/CadView/Cad/Print/Body.lean`: one body, and the words on it (`Printed`);
- `cadview/CadView/Cad/Print/File.lean`: the files of bodies (`make`), pure;
- `cadview/CadView/Cad/BodyFilter.lean`: the bodies that an export asks for (`exportBody`), also for
  STEP;
- `cadview/CadView/Cad/Print.lean`: the entry point of the CAD worker (`files`) and a function for
  scripts (`save`);
- `Ideil/Engine/PrintAnswer.lean`: the answer to `Req.cadPrint`; `Session.prints` in
  `Ideil/Project/CadWorker.lean` reads and checks the files;
- `Ideil/UI/CadPrint.lean`, `Ideil/UI/RunCadPrint.lean`: the form, the question, the command.

## From the boundary to a closed surface

The triangles are those of [the mesh](cad-mesh.md) at the wanted accuracy. That mesh samples each
edge once, and the faces on both sides name its points by index, so two neighbouring faces share
their points. Nothing joins points because they are near each other.

Both files use the same points. Coordinates are rounded to 32 bits and values below a
millionth of a millimetre in magnitude become zero. STL holds the bits. In 3MF each
decimal gives the exact value of those bits, with up to 43 fractional digits. The
volume in triangles uses these same points. Its difference from the volume of the
solid includes rounding the mesh points once. Writing the decimal adds no further
rounding. `checked_point` relates the inspected coordinates to both point encoders.

Points that become equal are one point, and a triangle whose corners become equal is
left out. The following faults lead to a refusal with the place of the fault.

- a face without triangles (`Shell.ofMesh`), named as the user knows it;
- a triangle without area;
- a side of a triangle that has not exactly one other triangle on it, the other way round: a gap, or
  a body that touches itself along an edge (`Shell.facts`);
- two rings of outward triangles meeting at one point, even if the triangles elsewhere
  connect the rings into one surface. Each step round a ring crosses the outgoing edge
  to the next triangle at the point (`Shell.components`).
- non-neighbouring triangles that share a segment or area, even on one surface.
  A cavity can meet another surface at isolated points. Two outward components
  must stay apart, even at the tip of a cone resting on the edge of a block.
  Coplanar neighbours must lie on opposite sides of their common
  edge, checked by projecting both triangles onto the same coordinate plane. For
  triangles in different planes, the check compares the intervals cut out on the
  line of intersection. Overlap needs two distinct points (`intervalOverlap_iff`).
- a volume that is not above 0, or an inward surface outside the material. For each
  inward surface the check needs a vertex away from the other components. From it a ray
  through the other components must give a signed crossing count of one. The check uses the
  triangle tree and a consistent side at a shared edge, with no minimum wall thickness;
- two triangles that pass through each other (`Tree.conflict?`), decided in exact arithmetic where
  floating point is not sure;
- a volume that differs from leancad's by more than the area times the accuracy.

Nothing is repaired. The triangles near an edge where two faces touch smoothly, such as the end of a
round, can cross by less than a micrometre at one accuracy and not at the next. So when a body is
refused, `finest` in `cadview/CadView/Cad/Print/Body.lean` makes the triangles again at a short list
of finer accuracies (`shares`), never at a coarser one, with the same checks each time. It starts no
try that would end more than ten minutes after the first began, as the time of the one before tells.
A refusal that a finer mesh cannot change rules out smaller deviations. For example,
planes bounded by straight edges between planes give the same triangles when the edge
bounds hold. Even with separate curved faces, conflicts between those fixed faces persist.
Subdivision also leaves an edge bounded by more than two faces unsuitable for printing.
The words say which accuracy was used and why the wanted one was refused. When none works, the
reason is that of the first try. Cancel ends the worker in the middle of a try as at any other time.

One body that is refused refuses the export, so no file lacks a body.

## The accuracy

The wanted accuracy `δ` covers the rounding: the mesh is asked for `δ` less what the rounding can
move a point (`roundingOf`). The words say "within" only where the mesh has a bound (`Mesh.bound?`),
and add that the bound is computed, not proved. An edge that leancad follows in
floating point has no bound. Then the words say that the accuracy is not stated, why, and the
largest distance of the points looked at, called measured. The bound is one from leancad's boundary:
where leancad's own mark is not "exact", the words call that boundary approximate. A loft whose
surface leancad computes in floating point has no stated accuracy, and no volume to compare with.

The thinnest wall is an estimate: from many places on the surface, the distance straight in to the
other side, where the two sides are within 45° of parallel (`Tree.thinnest`). A thinner place
between them can be missed, and the tip of an edge sharper than 45° counts as a wall.

## The formats

STL is the binary form: 80 bytes, a count, and 50 bytes for each triangle, in millimetres. It has no
unit, no names and no bodies.

3MF follows the 3MF Core Specification, version 1.4.0
(<https://github.com/3MFConsortium/spec_core>, commit 997b385e). A file is a zip archive with three
parts, stored without compression, which the specification allows. The model part has the unit
millimetre, one object with a name for each body, one build item for each, and a base material with
the colour of a body that has one. The specification is under the BSD 2-Clause licence; no text of it
is in this repository.

## The app

The form is that of the operations ([the form](form.md)) with fields of its own. OK checks the
values, and the view asks its worker (`Cad.Ask.print`). The form stays open with a sentence, the
editor stays usable, and Cancel ends the worker (`Session.interrupt`): leancad's computation cannot
be stopped in another way. While files are made the view gets no new picture.

**An export is of one text.** From OK to the written files it belongs to one text of the document,
one session of the CAD worker and one request (`Cad.Export`). Each event looks whether one of them is
another by now (`State.exportsFollow`). Then the export ends with a sentence: in the form, which
keeps its values; in place of the question, when that was open; and in the message line after
**Write**. An answer that still comes changes nothing of a newer export (`State.cadPrintedMsg`).

**An export can wait behind a running task.** OK and **Write** take the next free slot before
previews, states and links. A feature preview gets its own number from the same counter and leaves
the last export number alone. Another OK while an export is pending leaves it in place. If the
request is no longer current when its turn comes, the view clears it and says why.

The same session can start another worker or process that reads different imports for the same
text. OK records the process, drawing resolution, scene hash and ordered names of all bodies,
including hidden ones. After a restart the waiting export first asks the new worker to draw the
complete part again at that resolution, without using cached bodies. It can continue once, before
background work, if the nonempty scene hash, body names and observations of the imports agree.
A mismatch or missing observation requires a new OK after checking the picture.

The scene hash covers the picture, including its mesh. It cannot certify an exact STEP solid.
The import comparison uses the worker's module names, paths, input count and file metadata stamp,
the workspace and settings, and the names, sizes and modification times of native libraries.
It cannot detect every possible change to file contents.

`App.Cad.keepPrint` checks the version and worker before offering the files. For a separate file
per body it also checks every body name, in order. `App.Cad.takePrint` takes the batch once, for
the same request and the same observations of the destination files as in the dialog.
`App.Cad.printWrites` checks the text, version, session, worker, stop flag and result of the
settings and imports check just before the first write. If the worker has stopped since the files
were made, the dialog asks the user to export again. The batch uses one text even if another
edit arrives while writing. A failed write stops the batch and the dialog lists what was written.

**The choice of bodies is about the bodies that the user saw.** OK compares the check boxes of the
form with the bodies of the picture (`CadPrint.review?`). When a body is gone, new or renamed, or
“those in the picture” are others, nothing is made: the form says which, shows the bodies of now
with a new one not ticked, and keeps everything else. Without a picture of the present text there is
no export, since the bodies are not known.

Nothing is written before a dialog has told of each file. First stands a line with its size, whether
it is closed, its measures and the thinnest wall (`Printed.brief`), then the other words
(`Printed.words`). Its button is **Replace**, and Cancel has the selection, when a file is there. Each file is
written with the checked write of a user file, and only onto what the dialog named. The names come
from the user and from the bodies; a character of a body's name that is no letter, digit, `_`, `-` or
full stop becomes `_`.
