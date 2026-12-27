# Files for 3D printing

**File: Export for Printing…** writes a solid, a loft, or the bodies of a part as STL or 3MF files.
The code:

- `cadview/CadView/Cad/Print/Closed.lean`: triangles as one closed surface, checked (`Shell`);
- `cadview/CadView/Cad/Print/Tree.lean`: triangles that pass through each other, and the thinnest
  wall;
- `cadview/CadView/Cad/Print/Stl.lean`, `cadview/CadView/Cad/Print/ThreeMf.lean`: the two formats;
- `cadview/CadView/Cad/Print/Body.lean`: one body, and the words on it (`Printed`);
- `cadview/CadView/Cad/Print.lean`: the entry point of the CAD worker (`files`) and a function for
  scripts (`save`);
- `Ideil/Engine/PrintAnswer.lean`: the answer to `Req.cadPrint`; `Session.prints` in
  `Ideil/Project/CadWorker.lean` reads and checks the files;
- `Ideil/UI/CadPrint.lean`, `Ideil/UI/RunCadPrint.lean`: the form, the question, the command.

## From the boundary to a closed surface

The triangles are those of [the mesh](cad-mesh.md) at the wanted accuracy. That mesh samples each
edge once, and the faces on both sides name its points by index, so two neighbouring faces share
their points. Nothing joins points because they are near each other.

The files hold numbers of 32 bits, so the points are rounded first and everything is checked on the
rounded points: what is checked is what is written. Points that become equal are one point, and a
triangle whose corners become equal is left out. Then each of these is a refusal, with a place:

- a face without triangles (`Shell.ofMesh`), named as the user knows it;
- a triangle without area;
- a side of a triangle that has not exactly one other triangle on it, the other way round: a gap, or
  a body that touches itself along an edge (`Shell.facts`);
- a volume that is not above 0;
- two triangles that pass through each other (`Tree.crossing?`), decided in exact arithmetic where
  floating point is not sure;
- a volume that differs from leancad's by more than the area times the accuracy.

Nothing is repaired. The triangles near an edge where two faces touch smoothly, such as the end of a
round, can cross by less than a micrometre at one accuracy and not at the next. So when a body is
refused, `finest` in `cadview/CadView/Cad/Print/Body.lean` makes the triangles again at a short list
of finer accuracies (`shares`), never at a coarser one, with the same checks each time. It starts no
try that would end more than ten minutes after the first began, as the time of the one before tells.
A reason that a finer mesh cannot change, such as too many triangles, ends the search. The words say
which accuracy was used and why the wanted one was not. When none works, the reason is that of the
first try. Cancel ends the worker in the middle of a try as at any other time.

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

The same session can start a new worker that reads different imports for the same text. The scene
carries the start number of the worker that drew it. OK records that number with the selection.
If making the files starts another worker, the form stays open and the view asks for the new
picture. A new OK can then export the part.

`App.Cad.keepPrint` checks the version and worker before offering the files. For a separate file
per body it also checks every body name, in order. `App.Cad.takePrint` takes the batch once, for
the same request and the same observations of the destination files as in the dialog.
`App.Cad.printWrites` checks the text, version, session, worker, stop flag and result of the
settings and imports check just before the first write. The batch uses one text even if another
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
