# The features of a part

A CAD document is a Lean file, and its features are the definitions in it that make a solid. The app
lists them as rows, shows the part up to any of them, and leads from a row to the faces it made, to
its text, and back. All of it is read from the file as Lean elaborated it. Nothing is written into
the file, and no list is kept beside it.

The code:

- `Ideil/Core/CadFeature.lean`: the types that the worker, the rows and the forms share;
- `cadview/CadView/Cad/Feature.lean`: reads the features from an elaborated file (`list`), and finds
  the state of one (`state`); `View.lean` (`openedAs`, `shapeOf`): a shape for a definition that no
  `#cad` command names; `Dispatch.lean` (`vet`): the checks of `#cad`, one copy for both;
- `Ideil/Engine/FeatureAnswer.lean`: the worker's answers (`Req.cadFeatures`, `Req.cadState`);
  `Ideil/Project/CadFeatures.lean`: the same answers checked against the text of the document;
- `Ideil/UI/CadFeatures.lean`: the rows, and the links between a feature, its text and its faces;
  `Ideil/UI/RunCadFeatures.lean`: the commands and what a view of the rows calls.

## The list

The list comes from elaboration alone: the information trees, the declarations and the text. It
evaluates nothing, so it is also there for a part that leancad refuses. A definition is a feature
when its type is a solid, several solids, a loft, a sketch, or a function to one of these.

Each feature has its name, docstring, range, the calls in its value with their arguments, the
earlier features it uses, and the theorems linked to it with `@[cad_proves]`. Each argument has the
name that the called function gives it, a kind, its range and its text; `plain` says that it is a
literal and not a computation. The supervisor takes every text of an argument from the document
itself and refuses an answer with a place outside it.

The **grade** says how much of the value the list understands:

| grade | the value is |
| --- | --- |
| full | calls with every argument in its place, each a literal, a name or such a call |
| partly | the same, with some argument that is a computation |
| code | anything else: a function, `let`, `match`, recursion, a loop |

A feature of the grade "code" has a row like any other. A file by hand never makes the request fail.

`LeanKernel.suppressed input (…)` is a suppressed feature: the call in it is listed, and the value
is its input.

## The states

A state is asked for by itself, one feature at a time, for the rows on the screen. Finding one
computes the solid, so it costs what `#cad` costs.

| state | meaning |
| --- | --- |
| not checked | nobody asked yet |
| built, with *exact*, *rounded* or *approximate* | leancad made a boundary; the mark is as strong as `#cad`'s label, never stronger |
| refused | leancad's reason, the operation, and the first feature that was refused for that reason |
| error | Lean reports an error in the definition |
| not evaluated | `#cad` would not evaluate it, with the words of `#cad`'s error |
| out of date | the answer is about an earlier text |
| not measured in time | leancad was at it for longer than the limit, so the request was given up |
| not measured | the request was lost twice, or the drawing ended early |

"Built" is what a computation gave. It is not a proof, and no state has a word for one. A theorem
linked to a feature has the mark that the app's own re-check gives it (`proved-and-marks.md`).

With "built" comes what the boundary says (`Cad.Effect`): that a definition with a join, a cut or a
common is the same solid as a feature which it uses, or that nothing is left of it. Two boundaries
are the same when they have the same edges between the same surfaces, on the same sides, and the same
whole surfaces as faces (`CadView.Cad.Feature.sameBoundary`). The kernel says whether two surfaces
are the same (`Surf.same`), exactly. The ends and the middle of an edge are compared within a
millionth of the size: they only tell which of the curves between two surfaces it is.
The row then says "removes nothing", "adds nothing" or "takes nothing away" in the place of "built"
(`RunCadTree.idle?`). A solid whose faces are parted in another way is not found to be the same, and
the row says "built". The boundary is the one from which the mark was read, so it is made once.

The worker keeps the states it found, each with the environment after its definition. That
environment stays the same object when text below it changes, so those states cost nothing after
such an edit.

## The part up to a feature

*CAD: Show the Part up to This Feature* shows the shape of one feature in the place of the solid of
a `#cad` command. The text does not change and the camera stays. The view keeps showing that feature
across edits until another solid is picked, *CAD: Show the Whole Part* runs, or its definition is
gone.

A definition that no `#cad` names is opened as `#cad` would open it after the last command
(`View.openedAs`): a temporary definition holds its name, and `vet` applies every check of `#cad` to
it. These are `sorry` and other axioms, in it or in anything it uses, `unsafe` and replaced code,
names of the compiler's own, and the budget of the scan. A definition that does not pass gives no
scene, no picture, no links and no state but "not evaluated". A definition of another module is
refused. A folder that is not trusted has no worker, so nothing is asked there.

A feature with several bodies has a list of names and the weakest mark of its bodies.
An incomplete check sends three groups of positions in that list. The first names the
floating-point recipes. These alone are left unchanged when Split has no selection.
The second gives up to six overlapping pairs. The third identifies every solid named
in an undecided pair. The recipe check can produce more than 40 candidates. In that
case the worker skips the box checks, the third group covers all the candidates and
the row explains why. A clipped list still gives a notice. Both ends of the worker
connection must agree on the `mixed` message. Its `unresolved` and `limited` fields
are required even when the list is empty or the limit was not reached.

A function, a list of solids and a sketch have no part "up to" them, and the command
says why.

When leancad refuses a step of the part, the CAD layout shows the part up to the last step before it
that is built (`State.partStopped`, `Cad.Parts.stopped?`), and a line under the picture and the row of
that step name the refused one. The states of the steps are asked for first. Until they are known the
picture of the older text stays, marked as out of date. The next text is tried as a whole again.

## The rows

The rows of a part are those of the text (`Ideil.UI.CommandRows`, `code-folding.md`), found in the
text alone. So they are there while the file has errors, while it is edited and without a worker. In
the CAD layout `State.treeFollow` (`Ideil/UI/RunCadTree.lean`) runs after each event and gives each
feature's row what the worker said of it: an icon and the operation with its numbers, and the state
as a word. The word "built" is for an exact solid; a rounded or approximate one says so. No state
says that a thing is proved: the tick in the row of a theorem is the one of the gutter, under the
same rules. The label of a `#cad` volume is the state word of its row, which is never cut. The
number gives way first: a closed form without room becomes its decimal with the word "about"
(`RowView.shortValue`), and the tooltip of the header and the open row have it whole. While the view
has an older text, every state is "out of date". When it has read the text, each row is asked about
until it has a word: a request that was lost is sent once more, and one that took too long is not
(`Cad.Pane.stateFailure?`). "Not measured" is grey, and its tooltip has the reason and names Refresh
View, which asks again. The states are asked for only for the rows on the
screen.

The words after the name say what the step does (`RunCadTree.does?`, `size?`): "hole Ø3.4 through, on
split1.up", "round 1, 4 edges", "set back 0.1, 4 bodies". For a call on some of the bodies of a part
they are those of the call inside it. Edges are counted only where the text tells their number: two
faces can share an edge, so the edges of several faces are "edges of 3 faces".

Yellow is for what asks for something to do. The word "approximate" is grey like "built". Its
reason is in the tooltip: a sentence for a step, and for a `#cad` command the warnings that say why
its values are approximate or were not compared (`saysWhyApproximate`). Beside another label these
warnings count as warnings.

In the CAD layout the status bar and the messages of the engine speak plain words
(`State.plainWords`): "reading the part", "computing", "ready". The kind of the engine, its process
and the check label are in the tooltip of that item, in the bar while *Lean Text* is on, and in the
ordinary window. A check that refused the file is always said.

## Row, picture and text

The links of a scene (`cad-view.md`) say which text made each face. The faces of a feature are those
whose text lies in its definition; for a call of a function of the file, whose text is elsewhere,
those that went through it. *CAD: Select This Feature in the View* selects them. The other way, the
feature of a face is the one whose definition holds the text that made it, and the feature at the
text cursor is the one whose definition holds the line.

In the CAD layout the two follow each other. Selecting a row selects the faces of its feature, and
opens its code. A click on a face selects the row of its feature, and the row stays as it was, open
or closed. A new solid keeps the feature selected when the row was what selected it. Nothing in the
picture moves the text cursor except such a click.

## Tests

- `LeanTests/CadFeatures.lean`, lane `cadfeatures`: the list, the states, the checks and the shapes
  from a real worker. `ideil-engine-test --cad-features-times FOLDER 5 50 200` prints the times.
- `LeanTests/PartRows.lean`: the states, and the commands in a window.
- `LeanTests/RowWords.lean`: the words of the rows, of the status bar and of the messages, and the
  names that a form takes.
- `LeanTests/CadTree.lean`: the CAD layout as a user works in it: rows, states, one selection.
