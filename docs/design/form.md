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

`Form.Answer` is what comes back: the operation, the document, the document's tab and edit generation
when the form opened, and the value of every field, or none after Cancel. `State.formAnswered`
(`Ideil/UI/FormAnswer.lean`) is the one place that gets it. `State.formEdit` (`Ideil/UI/FormEdit.lean`)
makes the values of an operation of the table a change of a feature, for OK and for the preview alike,
and `State.writeFeature` asks the writer for it. An answer that was given to another text is refused.
The form waits for the change (`Form.writing?`): it closes when the change is made, and stays with the
reason when it is refused.

A thing picked (`Form.Picked`) carries names: those of the face, or for an edge those of each face
that meets in it, with its place among the parts of the same names and their number. Its `ref?`
finds the part again in a later scene, for the mark in the picture.

## What is checked

A number is screened as a dimension of a sketch is (`Cad.dimensionOk`): one line without a string, a
comment or a command, its brackets closed. A unit written after it is refused with a sentence. What
an expression means is for Lean to say. A name must be a plain name that is free and is no word of
Lean.

A value that is missing gives a sentence in the state line, without red. A value that is wrong gives
a red sentence under its field. OK does nothing while there is either, and goes to that field.

## The preview

With `Spec.previews` a form counts the changes of its values in `Form.gen`. `State.formPreview`
takes the word of the preview for one generation, and drops a word for an older one. A refusal turns
OK off and shows the reason. While the preview is being made, the first OK waits for it and a second
one does not. A preview that was given up does not stop OK. The state line says each time that
nothing is written yet.

## Keys, pointer and picks

The form is not an overlay. It has the keys while `State.formHasKeys` holds, and the pointer over
its own box. Everything else goes on: the solid can be turned, the text read and edited.

- A press in the picture, in the list of the view or in the side bar leaves the form its keys. A
  press elsewhere, and a command that moves the focus to another pane or tab, take them away.
- A key that no field takes runs its command unless that command edits the text. The commands of the
  Edit menu act on the text field.
- In the picture, `State.formSelect`, `State.formSketch` and `State.formCamera` stand before the
  layers of the CAD view (`docs/design/cad-view.md`, "Layers"). A left click goes to the pick field
  that takes clicks. A click of the middle button is OK; a drag of it turns the solid.
- Any other pane can offer a click with `State.formWants?` and `State.formPicked`.
- What is picked is marked in the picture as a selection is. A picture that is out of date takes no
  picks.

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

The form exists in the app's window only, not in the terminal.
