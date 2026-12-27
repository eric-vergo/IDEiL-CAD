# The form of an operation

A form asks for the values of a CAD operation: a radius, the edges to round, a name. It is built from
data, and it gives values back. It never writes to a document by itself.

## Data

`Form.Spec` (`Ideil/UI/Form/Basic.lean`) is a title and a list of fields. A field has a kind: a
number or an expression, a point or vector, a choice, a check box, a name, or a pick field for
features, bodies, edges, faces, a sketch, an axis or a plane. It also has a note on a known limit, a
check that may read the other fields, and a rule for when it is shown. `Form.ofOp`
(`Ideil/UI/FormOp.lean`) makes the form of an entry of the table of operations
(`Ideil/Core/CadOps.lean`), so a new entry of the table needs no code of its own.

One entry can stand for several functions of the kernel (`Op.others`): the choices of the form say
which one is called, and the function of a call says which choices were made. So a mirror, a pattern
and a loft are one form each. An entry whose shapes are always approximate says so
(`Op.approximate`): the word stands in the title of the form and in its state line before OK.

A direction, an axis or a frame that is picked is a text that reads the part, such as
`(← (← plate).edgeAxis (.edge "a" "b"))` (`Cad.Read`). A text read from the file keeps its part; a
new pick is one of the feature that the form changes, or else of the definition on screen.

`Form.Answer` is what comes back: the operation, the document, the document's tab and edit generation
when the form opened, and the value of every field, or none after Cancel. `State.formAnswered`
(`Ideil/UI/FormAnswer.lean`) is the one place that gets it. `State.formEdit` (`Ideil/UI/FormEdit.lean`)
makes the values of an operation of the table a change of a feature, for OK and for the preview alike,
and `State.writeFeature` asks the writer for it. An answer that was given to another text is refused.
The form waits for the change (`Form.writing?`): it closes when the change is made, and stays with the
reason when it is refused.

A new feature goes to the end of the part, and the form stands below the last feature's row. Only
`FormEdit.afterId` puts it behind another one. One form is open at a time: a command that opens one
asks first when the open form has values that were changed (`Form.touched`,
`RunFeatureOps.dropForm`).

A thing picked (`Form.Picked`) carries names: those of the face, or for an edge those of each face
that meets in it, with its place among the parts of the same names and their number. Its `ref?`
finds the part again in a later scene, for the mark in the picture.

For edges and faces the names are never put together here. While a form takes them, the view asks its
CAD worker once for each scene what a click on each edge and face can write (`Ask.picks`,
`Pane.shownPicks?`). The worker's `CadView.Cad.Picks.list` takes the picks from leancad
(`Brep.edgePicks`, `Brep.facePicks`), which has tried each of them against the solid, or has the
sentence that says why there is none. `Ideil/UI/FormPick.lean` makes a `Form.Picked` of it, with the
term as the source writes it (`Form.Picked.text`) and the parts that it stands for. Clicks that come
before the answer wait for it (`Form.held`), and OK waits for them. They are taken in their order,
each by the field that took clicks when it was made; one that gives nothing leaves its reason in the
state line until the next click (`Form.missed`). A second click on the same part while waiting changes
nothing. When the names do not come, the clicks are given up with the reason, and the next click asks
for the names once more. A change of the text or a restart of the worker gives up the clicks that
wait, and the state line says so: after an edit a name or a place in the source can belong to
another face. A click is not taken on another solid of the same text either. The finer picture of
the same solid keeps it, when each part under the pointer is found again exactly once. A form that
is built anew keeps the reason. While a form takes edges or faces, the worker is asked for the names
before the states of the rows. The picks of the document are read back by
`Ideil.Core.Cad.pickTermsOf?`, said in words, and found in the scene (`FormPick.resolved`). A pick
that is not found says so and stays in the list until the user takes it out.

The names are those of the feature that the operation changes. So the picture shows that feature
while the form of a round, a chamfer, a shell or a draft is open (`State.inputPeek?`), and the preview is
of the feature that the form makes, not of the end of the part.

## What is checked

A number is screened as a dimension of a sketch is (`Cad.dimensionOk`): one line without a string, a
comment or a command, its brackets closed. A unit written after it is refused with a sentence. What
an expression means is for Lean to say. A name must be a plain name that is free and is no word of
Lean.

A value that is missing gives a sentence in the state line, without red. A value that is wrong gives
a red sentence under its field. OK does nothing while there is either, and goes to that field. A
message of Lean about a term that it cannot read is not shown: `Form.explained` names the field and
says what a number is.

A refusal of leancad can hold what would do: the largest radius that fits, or the round that has to
come later. `Ideil/UI/FormFix.lean` reads these sentences, and the form has a button that puts the
answer in (`Form.fix?`). It is an ordinary change of the values, so the preview tries it.

## The preview

With `Spec.previews` the picture shows what OK would make while the form is open. Nothing is written
for it: the document, its undo history, its error marks, its file and the infoview stay as they are,
and so does what its CAD view knows of it.

The values are tried when they stand still for 250 ms (`Cad.Trial.pauseMs`; at once after a choice or
a pick) and `Form.problem?` finds nothing wrong (`Ideil/UI/RunCadPreview.lean`):

1. The CAD worker of the document computes the edits of the change, as for OK (`State.formEdit`,
   `State.writeFeature` with `EditUse.keep`).
2. The text with those edits (`State.tentative?`), up to its last `#cad` command, goes to a CAD worker
   that does previews only (`Ideil/UI/App/CadPreview.lean`). It evaluates the text as `#cad` does,
   with every guard: the trust of the folder, `sorry`, axioms, unsafe code.
3. Its coarse scene is shown, then the settled one, of the end of the part, also when an earlier
   feature is changed. Between the two the worker gives the state of a new feature that is joined,
   cut or kept in common, whose boundary says whether it does anything (`Cad.Effect`,
   `Cad.Trial.judge?`). The form gets its word after that. `Cad.Diff.of` compares them with the scene of the document: what is
   added is green, what is cut away is purple, also the edges of material that is gone.

`Form.gen` counts the changes of the values. A trial is about one generation of the values and one of
the document; when either moves on, what is shown goes at once, and answers for the older text are
dropped. The picture under a preview says that it is one and that nothing is written. It shows no
volume, no label and no mark of a proof. A click in it picks parts of the solid of the document, and
what is picked is drawn as lines.

`State.formPreview` gives the form the word of the preview for one generation:

* built: the state line says so. The first OK waits for the preview, for `Cad.Trial.okWaitMs` at
  most, and a second one does not. A change that is written unchecked is judged at its row;
* drawing: some of the bodies of the part are shown, and the others come, one after the other. The state
  line says how many there are. OK works and does not wait. What differs from the document's part is
  marked once all bodies are there;
* idle: the values can be written, but the solid stays the same, or nothing is left of it. The state
  line says which (`RunCadPreview.idleText?`): that the tool misses the part only when the
  boundaries say so, else that the preview shows no change, and an OK that waited stays without effect once, so
  that the sentence is read. The next one writes;
* refused by the kernel, by Lean or by the writer: the reason is shown and OK is off;
* given up, with a sentence, and OK works: the trial took longer than 60 seconds
  (`Cad.Trial.limitMs`; for a part of several bodies, whose worker answers every second, the time
  without a further body counts, `docs/design/cad-worker.md`), a worker ended, trust refuses the folder, the GPU's 3D pass does not draw the
  scene, the view is not open, or the part was refused before the change too.

There is one worker for previews in the app. It starts with the form, so that it has read the imports
when the first values come, and it ends with the form and after a trial that was given up for its
time. After OK for a part of several bodies the worker goes on, with the bodies that it has: once the text of the
document's view begins with the text of the preview, it gets the whole text and takes the place of the
view's worker, which ends (`App.CadPreview.handOn`). Its answers then are those about the document,
under the version of the view, with the trust of the folder asked again. When the view's own worker
has read that text already, as after OK without a change, the worker of the preview ends instead, and
nothing is read or drawn again. Else a document's own worker is never ended for a preview.

## Keys, pointer and picks

The form is not an overlay. It has the keys while `State.formHasKeys` holds, and the pointer over
its own box. Everything else goes on: the solid can be turned, the text read and edited.

- A press in the picture, in the list of the view or in the side bar leaves the form its keys. A
  press elsewhere, and a command that moves the focus to another pane or tab, take them away.
- A key that no field takes runs its command unless that command edits the text. The commands of the
  Edit menu act on the text field.
- A click on an edge or a face that is picked already takes it out. In a field for edges, a face is
  all its edges. The line of a thing picked, while the pointer is on it, is the only one marked.
- A vector can take a click too (`FieldKind.vector`): a flat face gives its direction and level, a
  straight edge its direction.
- In the picture, `State.formSelect`, `State.formSketch` and `State.formCamera` stand before the
  layers of the CAD view (`docs/design/cad-view.md`, "Layers"). A left click goes to the pick field
  that takes clicks. A click of the middle button is OK; a drag of it turns the solid.
- A field for copies takes a click in the picture of the preview, on a face or an edge of the copy.
- Any other pane can offer a click with `State.formWants?` and `State.formPicked`.
- What is picked is marked in the picture as a selection is. A picture that is out of date takes no
  picks.

## Solids from sketches

Extrude, revolve, hole and split are entries of the table like the others. What is special to them:

- An open sketch is finished when one of these forms opens, and the form names it. Otherwise it names
  the last sketch of the file. A part that does not import the sketcher gets the import first.
- `Op.on` is the field with the sketch, whose name comes before the function
  (`(← outline).extrude 10`). `Op.only` refuses values that do not go together before anything is
  written.
- While the field for an axis has the keys, the picture shows the sketch instead of the solid, so that
  one of its lines or its X or Y axis can be clicked (`State.axisWanted?`, `Form.AxisPeek`). The axis
  under the pointer lights up; a line on it is taken before it. Then the part comes back.
- A click on a face in a field for bodies gives the name of its body (`cube.inside`), and all faces of
  that body are marked. The bodies of the feature that the form changes are also offered as buttons,
  at most six; the form of a split so offers those of the part that is split.
- The preview of a split marks the bodies that are inside the tool in yellow, and the form says so
  (`Cad.Mark.inside`). *Swap sides* changes which side is called inside. The side is the one on the
  left of the first edge of an open sketch, as it is drawn. A split by several tools
  (*All six directions*) has no yellow: its bodies keep their own colors.
- *Sketch's Y axis to* turns the profile of a split without another sketch: the axis up of the sketch goes to
  one of the six directions. One profile so cuts a cube about its three axes.

## The host

`State.formHost?` (`Ideil/UI/FormHost.lean`) says what holds the form. When a tab of its document is
on screen as rows, that is a block below a row: the row of the definition edited, else the selected
one. `State.formBlock` asks the rows for the room (`State.setRowBlock`), again when the height of
the form changes, and takes the room away with the form. The block scrolls with the rows; a key that
the form takes brings it back into view. Without rows the form stands at the left edge of the
picture of the CAD view. It moves from one host to the other with its values when the document
changes its look.

`State.formPlace?` (`Ideil/UI/FormPlace.lean`) is the place in either host: a corner in window
points, a size, and the part of the window in which it shows. Painting, hits, the caret and the
wheel read only that. `PxForm.height` is the height that the form wants at a width; with less, the
fields scroll and the title and the buttons stay. The open list of a choice is drawn over everything
and is not cut by the host.

## The place in the part

A form for a new feature remembers the row below which it opened, and the definition is written there.
When the feature changes the one of that row, all that used that one then use the new feature. A
feature that is edited and takes an edge, a face or a sketch of one below it is refused with a
sentence.

The form exists in the app's window only, not in the terminal.
