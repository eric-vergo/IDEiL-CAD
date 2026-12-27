/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "Computer-Aided Design" =>
%%%
tag := "cad"
htmlSplit := .never
%%%

In IDEiL a part is text. You write the part in a Lean file, and the CAD view shows its solid beside
the file. The kernel *leancad* calculates the solid with exact numbers. The app contains leancad, so
you install nothing more.

This chapter is for a reader who knows CAD. You do not write a proof here, and the first part needs
only the Lean that you see on this page.

# A First Part
%%%
tag := "cad-first"
%%%

Make a block with a hole and a chamfer, and read its volume.

1. Open a folder. If IDEiL asks, trust it ({ref "workspace-trust"}[Workspace Trust]).
2. Run {cmd}[File: New File], and save the file as `Plate.lean`.
3. Write this text in the file:

```
import CadView

open LeanKernel Solid

/-- A block of 40 by 30 by 10. -/
def base : Solid :=
  block (vec 0 0 0) (vec 40 30 10)

#cad base
```

4. Run {cmd}[CAD: Open CAD View to the Side]. The block comes into view beside the file.
5. Press {menu}[Iso] above the picture.

`block` takes two opposite corners, the one with the smaller coordinates first. The volume is at the
end of the line with `#cad`.

6. Add the hole before the line with `#cad`, and change that line to `#cad drilled`:

```
/-- The block with a hole of radius 6. -/
def drilled : Solid :=
  base \ cylinder (vec 20 15 (-1)) (vec 20 15 11) 6
```

`\` cuts the second solid out of the first one. `cylinder` takes the two ends of its axis and the
radius. For this radius of 6, enter 12 in the Diameter field of Hole. The cylinder starts below
the block and ends above it, so the hole goes through.

7. Add the chamfer, and change the last line to `#cad plate`:

```
/-- The part, with a chamfer of 3 along an edge. -/
def plate : Solid :=
  drilled ∩ halfSpace (vec 1 0 1) 47
```

`∩` keeps what is in the two solids. This half-space contains the points with `x + z ≤ 47`. The edge
is at `x = 40` and `z = 10`, where the sum is 50. Thus the cut goes 3 back along each face.

:::shot "cad-first" "A file with a block, a hole and a chamfer, and the solid in the CAD view"
The part and its solid. After each edit, the view replaces the picture when the new one is ready.
:::

8. Put the cursor on the line with `#cad`, and open the infoview ({ref "infoview"}[The Infoview]).

:::shot "cad-numbers" "The volume, the area and the boundary of the part in the infoview"
The message of `#cad plate`: the volume with its bounds, the area, and the count of faces, edges and
vertices.
:::

The volume has two numbers here: a formula that is "exact, not proved", and an interval that is
"guaranteed". {ref "cad-numbers"}[The Words Beside a Number] tells you what each word means.

The operation `bevelled` makes a chamfer on the edges that you select by a condition, and `filleted`
makes a round. leancad first calculates the boundary of the solid to find these edges. For that
reason the numbers of the result have a weaker word.

`#cad` works in a file outside each project, and in a project with the Lean version of
IDEiL. For a project with a different version, the message at the import tells you what to do.

# The CAD View
%%%
tag := "cad-view"
%%%

{cmd}[CAD: Open CAD View to the Side] is in the palette, in the {menu}[View] menu, and in the
context menu of a file with a `#cad` command. The view first shows the solid of the line with the
cursor. The row {menu}[Solids] lists each solid by the line of its command. Press one, or use the
keys `[` and `]`, to see it. A command without a solid, for example one with an error,
says so in the view. The terminal editor has no CAD view.

The file beside the view stays live. Its check goes on while you work in the view, and its results
and its tick come without a click into the file. If you open another Lean file in the place of the
view, that file is live, and the results of the first file say that they are from the last check.

:::table +header
* * To do this
  * Mouse
  * Trackpad
  * Keys
* * Turn the solid
  * middle button and a move
  * two fingers
  * arrow keys, 15 degrees each
* * Move the picture
  * {kbd}[Shift], middle button and a move
  * {kbd}[Shift] and two fingers
  * —
* * Zoom at the pointer
  * wheel
  * pinch
  * {kbd}[+] and {kbd}[-]
* * See the full solid
  * {menu}[Fit]
  * {menu}[Fit]
  * {kbd}[f]
* * See the full selection
  * {menu}[Fit Selection]
  * {menu}[Fit Selection]
  * {kbd}[F]
:::

A Magic Mouse is a trackpad in this table. {ref "config-file"}[The settings] have a switch for a
SpaceMouse.

The buttons above the picture have a key and a command each:

:::table +header
* * View
  * Key
  * Command
* * front, back
  * {kbd}[1], {kbd}[2]
  * {cmd}[CAD: Front View], {cmd}[CAD: Back View]
* * left, right
  * {kbd}[3], {kbd}[4]
  * {cmd}[CAD: Left View], {cmd}[CAD: Right View]
* * top, bottom
  * {kbd}[5], {kbd}[6]
  * {cmd}[CAD: Top View], {cmd}[CAD: Bottom View]
* * isometric
  * {kbd}[7]
  * {cmd}[CAD: Isometric View]
:::

{cmd}[CAD: Fit View] and {cmd}[CAD: Fit Selection] set the scale. {cmd}[CAD: Refresh View] asks
again for a picture that failed.

*A part of many bodies.* The bodies appear one after the other, and a sign in the picture says how
many are there. {menu}[Stop] in the sign ({cmd}[CAD: Stop Drawing]) ends the work: the bodies that
are drawn stay, and the row below says what is missing. {cmd}[CAD: Refresh View] goes on with the
rest. The operation *Keep Bodies* leaves fewer bodies to draw.

*The picture is always approximate.* The rows below the picture say how the view draws the solid:

* Usually the graphics processor (GPU) draws triangles near the solid. If a face has no triangles,
  the rows say that it is missing in the picture, with its name, although the solid has it. You
  cannot select such a face, but you can select its edges.
* Without triangles or without the GPU, the CAD worker calculates a picture. It has `z` up, so the
  top view then shows only the edges.

After an edit, or when you leave a sketch, the part before the change stays in the picture, dimmed,
and the row below says so. You can turn it, but you cannot select on it. It goes as a whole when the
first body of the new part is there. {menu}[Stop] leaves it. If the new text has no part, the reason
takes its place. The same occurs after a build of a module that the file imports. If you close the
tab of the file, the view keeps the last text and says so.

The CAD worker is a separate Lean process, and it uses about as much memory as the Lean process of
the file. It operates while the view is open, also when a different tab is in front of the view.
Text from the worker comes after the words `CAD worker:`. In a folder that you do not trust, the
view shows nothing and says so.

{kbd}[Esc] first clears the selection. Without a selection, it closes the tab.

IDEiL itself contains a part of the library of the CAD view. In a project with its own copy of that
library, the embedded engine ({env}`IDEIL_ENGINE`=`embedded`) does not check a file whose imports go
to that copy. It says so. This is also true when you add such an import, or when you go to such a
file in a different tab. The supervised engine, the default, checks it.

# The CAD Layout
%%%
tag := "cad-layout"
%%%

{cmd}[View: CAD Layout] shows the part at the left and its picture at the right, with a ribbon of
tools above. The same command gives the ordinary window back. {cmd}[File: New Part…] makes a new
file in this layout.

The first picture of a part is from a corner. The buttons at the lower right of the picture show it
from a corner, from the front and from the top, turn it by a step ({cmd}[CAD: Turn View Left],
{cmd}[CAD: Turn View Right]) and change its size ({cmd}[CAD: Zoom In], {cmd}[CAD: Zoom Out]). The
lines at the lower left are the directions of x, y and z. {menu}[More] at the end of the ribbon has
the views and tools that have no button. The grid lies at the height of the lowest point of the
part.

{cmd}[File: Save] saves the text of the part, also when the picture, a row or a form has the
keyboard.

The line below the picture says that the picture is approximate. Keep
the pointer on it to see how the picture was made.

The file is the list of features. Each definition, `#cad` command and theorem is a row, in the order
of the text:

* A row of a feature has its name, its operation, its numbers and its state. The states are from the
  CAD worker. A feature can be built, built with rounded numbers, approximate, refused with the
  reason, not evaluated, or out of date.
  Keep the pointer on a row that has no room for its words to see all of them.
* *Built* says that leancad made the solid. It does not say that anything about it is proved.
* *Built, rounded* means that the model contains rounded numbers. Read the `#cad` row for the
  volume and its limits.
* A row of a `#cad` command has the volume and its label.
* A row of a theorem has the tick of the editor's margin when IDEiL's check accepted it, and beside
  it the state of the part that it is about.

A click on a row opens its Lean text, and its faces become bright in the picture. Another click
closes the row. You can edit the text in the open row. A click on a face in the picture selects the
row of its feature, and the row stays closed. {cmd}[View: Lean Text / Rows] shows the whole file as
text.

# From a Face to the Text, and Back
%%%
tag := "cad-select"
%%%

The view shows the name of the face or edge below the pointer. Click to select it. The editor marks
the text that made it, and moves to that text. The cursor stays where it is.

:::shot "cad-select" "The wall of the hole is selected, and the text of the cylinder has a mark"
A click on the wall of the hole marks the cylinder in the file.
:::

* {kbd}[Enter] or {cmd}[CAD: Reveal Source of Selection] puts the cursor in that text.
* {kbd}[Shift] with a click adds a part to the selection or removes it.
* {kbd}[n] or {cmd}[CAD: Select Next Part under the Pointer] selects the part behind.
* A click beside the solid, {kbd}[Esc] or {cmd}[CAD: Clear Selection] selects nothing.

In the other direction, put the cursor in a piece of the text. The faces that this piece made become
bright. {cmd}[CAD: Select What the Source Here Makes] selects them.

If two pieces of text made a face, the editor marks the two pieces. An edit clears what you picked
in the picture. If you replaced digits on another line and had picked one named face, the view
can select it again when the same piece of text at the same place still makes that face alone
and its triangles have not changed. If you selected a feature by its row, the view uses the
new links to select the faces of that feature again.

# Several Bodies
%%%
tag := "cad-bodies"
%%%

A part can have more than one body. `split` cuts a solid into the bodies on each side of a tool:

```
def cube : Res Solid := feature do return block (vec 0 0 0) (vec 4 4 4)
def halves : Res Bodies := feature do (← cube).split (halfSpace (vec 0 0 1) 2)

#cad halves
```

The infoview shows the volumes added together, then each body with its name, its volume and the
words beside its number. Read the interval of each body by itself. Also when each body says
`guaranteed`, the sum is a calculation: it says `computed bounds, not proved`, because no proof
covers that the bodies do not overlap. {ref "cad-numbers"}[The Words Beside a Number] has the words.

In the view, each body has its own color. The bodies come one after the other, and the status says
how many are there.

Select a face, or move the pointer to it. These commands then operate on its body:

* {cmd}[CAD: Hide Body] hides it. You can then see and select what is behind.
* {cmd}[CAD: Show Only This Body] hides all others.
* {cmd}[CAD: Show All Bodies] shows all again.
* {cmd}[CAD: Change Body Color…] writes a color into the `#cad` line. Undo removes it.

{cmd}[CAD: Show or Hide a Body…] opens a list of the bodies. A hidden body is hidden only in this
view. The file does not change, and the volumes stay the same.

{cmd}[File: Export STEP…] writes the bodies into files for other CAD programs, one for each body or
one for all. {ref "cad-step"}[A STEP File] tells more.

You can also write the colors yourself, as a name or as six hexadecimal digits:

```
#cad halves where "halves.inside" := "red", "halves.outside" := "#2B62C4"
```
# One Step of a Part
%%%
tag := "cad-steps"
%%%

A part is a file with one definition for each step. The view can show the part as it is after any of
these steps. The text does not change, and the view keeps its direction.

* {cmd}[CAD: Show the Part up to This Feature] shows the step that the cursor is in. In the view it
  shows the step that made the selected face.
* {cmd}[CAD: Show the Whole Part] shows the solid of the `#cad` command again.
* {cmd}[CAD: Select This Feature in the View] selects the faces that the step made.

The view shows this step also after an edit, until you select another solid or delete the step. A
function has no shape, and the status bar says so. A step that uses `sorry` or an axiom has no
picture, for the same reason that `#cad` gives.

# Solids by Clicks
%%%
tag := "cad-features"
%%%

A part can be made without writing Lean. Turn on {cmd}[View: CAD Layout]. Each definition of the
file is then a row at the left, and the picture stands beside the rows. An empty part has buttons
for the first solid in its picture.

*A new solid.* Press {menu}[Block], {menu}[Cylinder], {menu}[Cone], {menu}[Ball] or {menu}[Ring] in
the ribbon, or use the {menu}[Part] menu. A form opens below the last step of the part, with values
to begin with and a free name. A new solid always goes to the end of the part, whatever row or face
is selected. The field {menu}[Result] says what becomes of the solid: a new one, or joined
to, cut from, or kept in common with another feature, which the next field names. To name it, press
its row or one of its faces in the picture. {menu}[Join], {menu}[Cut] and {menu}[Common] do the same
with two features that are there.

*OK and Cancel.* The file does not change before you press {menu}[OK]. Then the definition is
written and the line `#cad` shows it, as one change that one undo takes back. The new row is
selected and stays closed. The picture then shows the whole part from the same direction, unless you
have moved the view yourself. {menu}[Cancel] or {kbd}[Esc] closes the form and writes nothing. If
the change is refused, the form stays open and says why.

One form is open at a time. If you ask for another one while the first has values that you changed,
a question offers to keep the first or to drop its values
({cmd}[Part: Drop the Values of the Open Form]).

*The preview.* While the form is open, the picture shows what {menu}[OK] would make, a moment after
your last key. What is added is green, and what is cut away is purple. A cut has its outline in
purple also where the part hides it. For a change of an earlier feature the picture shows the end of
the part. The file, its undo and its marks do not change. If leancad refuses the values, the form
gives the reason and {menu}[OK] is off. If there is no preview, for example because it took too
long, the form says so and {menu}[OK] works. {menu}[OK] waits for the preview for three seconds at
most; then it writes, and the row says what is wrong. The bodies of a split appear one after the
other. {menu}[OK] does not wait for them, and the drawing goes on in the picture of the part.

*Clicks right after the form opens.* On a large part, reading the names of the edges and faces takes
a moment. You can click meanwhile: the form says that it is reading the names, and takes your clicks
in their order when it has them. {menu}[OK] is off until then. If a click gives nothing, the form
says why until you click again. If the names do not come, click once more: the form asks for them
again.

*What a row says.* After its name a row says what the step does: `hole Ø3.4 through, on split1.up`,
`chamfer 1 × 2, on 2 bodies`, `set back 0.1, 4 bodies`. Ø marks a diameter. At the right,
`approximate` is about the numbers of the shape and asks for nothing: hold the pointer over the row
to read why. Yellow and red ask for something. A long volume is shown rounded, as
`volume about 63671.5`; the pointer and the open row give it whole.

*Steps that do nothing.* If a cut misses the part, or a solid that is joined lies inside it, the
form says so, and {menu}[OK] writes it all the same. The row then says `removes nothing` or
`adds nothing` in the place of `built`.

*Steps that are refused later.* When a change makes a step impossible, the picture shows the part up
to the last step before it, and a line below the picture names the step that is refused. The full
part is shown again when that step works.

*The commands of a row.* They are in the menu of the right button on the row, in the {menu}[Part]
menu, and on keys after a click on the row or on one of its faces.

:::table +header
* * To do this
  * Command
  * On a row
* * Change the values
  * {cmd}[Part: Edit Feature…]
  * double click, or {kbd}[Shift] and {kbd}[Enter]
* * Give a new name, also where the feature is used
  * {cmd}[Part: Rename Feature…]
  * {kbd}[F2]
* * Add a feature directly below this one
  * {cmd}[Part: Insert After This Step…]
  * the menu of the row
* * Move up or down in the part
  * {cmd}[Part: Move Feature Up], {cmd}[Part: Move Feature Down]
  * {kbd}[Option] and an arrow key, or drag the row
* * Delete
  * {cmd}[Part: Delete Feature]
  * {kbd}[Delete]
* * Switch off, or on again
  * {cmd}[Part: Suppress or Unsuppress Feature]
  * {kbd}[Cmd] and {kbd}[/]
* * Show the part up to here, or the full part again
  * {cmd}[CAD: Show the Part up to This Feature]
  * {kbd}[Cmd] and {kbd}[Enter]
:::

*Values that are computed.* A dimension can be an expression. If the text of a feature has an
argument that is not a plain value, the form shows it as text, and you can edit it. A definition
that no form knows opens its code, and the message line says why. No form rewrites such code.

*Delete.* If other features use the one that you delete, a question names them and offers
{cmd}[Part: Delete Feature and Reconnect]: they then take the input of the deleted feature. A
feature without a single input is not deleted while others use it.

*Switch off.* This needs a version of leancad that can switch a feature off. With an older one the
row says so, and nothing changes.

*Edits while a form is open.* If you change the text of the same feature, the form takes the new
values and keeps those that you changed in it. If the feature is gone, the form closes.

# Solids and Cuts from a Sketch
%%%
tag := "cad-dialogs"
%%%

These operations are also in the ribbon and in the {menu}[Part] menu. While a sketch is open, they
use that sketch. The same sketch can be used by more than one feature. Until you press {menu}[OK],
the picture shows a preview of the result, and the file does not change.

The field {menu}[Result] has five values. {menu}[New part] makes a solid that stands alone.
{menu}[Join], {menu}[Cut] and {menu}[Common part] change an earlier feature. {menu}[New body] puts
the solid beside the bodies of an earlier feature.

*Extrude* draws a sketch up to a solid. {menu}[Extent] says how far:

:::table +header
* * Extent
  * What it does
* * One way
  * From the sketch, to the distance. A distance below 0 goes the other way.
* * Both ways, evenly
  * Half of the distance on each side of the sketch.
* * Both ways
  * One distance on each side.
* * Between two heights
  * From one height above the sketch to the other.
* * Through all
  * Through the full part. This is for a cut and for a common part.
:::

A distance can also be the name of a number in the file. For a cube with one number for its size,
write `def size : Surd := 57` above the sketch. Then type `size` for the rectangle about its centre
and for the distance. When you change the 57, the full cube changes.

*Revolve* turns a sketch about an axis in its plane. The axis is the X or the Y axis of the sketch,
or a line of it. Click the field {menu}[Axis]: the picture then shows the sketch, and you can click
the line or one of the two axes. The axis below the pointer becomes orange. A line that you mark as
construction can be the axis. Turns of 90°, 180°, 270° and a full turn are exact. Other angles are
approximate, and `#cad` says so.

*Hole* makes round holes in a feature. The places are the points of a sketch and the centers of its
circles, or places that you type for a flat face. The hole goes through the part or to a depth. Its
mouth can be plain, wider with a flat step (a counterbore), or wider with a slope (a countersink).

*Split* cuts a part into bodies. All bodies stay. The tool is one of these:

* A sketch that turns about an axis, or that goes straight through the part. Click the axis in the
  picture, as for *Revolve*. The sketch can be an open line or a closed outline. An open line
  continues straight on at its two ends.
* A plane or a flat face, at a distance.
* A plane through a point.
* A solid.

The preview shows the bodies on the inside of the tool in yellow. The name of an inside body ends
with `inside`, and the name of the other body ends with `outside`. {menu}[Swap sides] exchanges the
two. {menu}[Sketch's Y axis to] uses the sketch in another direction, so that one sketch can cut a
part from six sides. *All six directions* does this in one step. Then a body has the names of the
directions that it is in: `split1.up`, `split1.up.right`, `split1.up.right.back`. The body in the
middle is `split1.core`. The preview then shows each body in its own color. If the tool does not go
fully through a body, the split is refused, and the form says where. If a part is cut into many
bodies, the picture comes first. The volumes come later, and the row of `#cad` says so until then.

*Keep Bodies* makes a part from some of the bodies. Click the bodies, and select if they stay or go.
Later steps use the bodies that stay.

*Bodies.* If a part has more than one body, the forms have the field {menu}[Bodies]. Click the
bodies that the operation changes, in the picture or in the list. With none picked, Split acts on
all supported bodies it meets, including ones that appear when a size changes. A body stored as a
floating-point recipe, such as a loft, stays whole. The preview and the open Split row name those
bodies. A rounded number in a block does not exclude it. Cut and Hole also act on the supported
bodies they meet when none are picked.

*Bodies that overlap.* A new body can overlap another one, for example until a later step makes room
for it. The row and `#cad` then give a warning with the names of the two.
Both name bodies left out because they use floating-point recipes. The open row also names
bodies whose overlap the quick check could not decide, including when too many pairs remain.
The `#cad` message names the bodies still waiting for an answer if the check runs out of time.
The volumes are not added up while bodies overlap, or while the answer is unknown. Each body
keeps its own volume. A STEP or 3MF file has each body in full. Copies, mirrors and joined parts
cannot overlap another body.

# Edges and Faces by a Click
%%%
tag := "cad-edges"
%%%

A round and a chamfer change edges. A shell and a draft change faces. Open the form, then click in
the picture. The text gets the names of what you clicked, so that the operation stays on its edge
when a size changes.

*Clicks.* A click on an edge adds it to the list, and a second click on it removes it. {kbd}[Shift]
is not necessary. In a field for edges, a click on a face takes all its edges. A click on one of
them then leaves the others. Edges that continue smoothly from the one that you clicked come with
it, and the list says how many. Below the list, a button takes all edges between the two features
that made the last edge.

*A part of several bodies.* One operation changes edges or faces of one body. The body of your first
click goes into {menu}[Bodies], and a click on another body is not taken.

*The list.* Each line says between which faces the edge is: *top and right of base*. Put the
pointer on a line: the picture then marks only that edge. The × of the line removes it, and
{menu}[Clear] removes all.

*An edge that cannot be picked.* Some edges have no name of their own. An example is a hole through
a ball: its two rims are between the same two faces. The form does not take one such edge, and it
says why. A button then takes all the edges that have the same names.

*Input.* While the form is open, the picture shows the feature that the operation starts from. When
the form closes, you see the part again.

*Round* has one radius for all edges, or up to four radii, each with its own list. An edge has one
radius: when you click it for another list, it leaves the first.

*A radius that grows.* Two cones with one tip can meet along a straight edge that runs out from the
tip. No ball of one size rolls along such an edge, so one radius is refused. The button
{menu}[Let the radius grow] changes the round: its radius is then 0 at the tip and grows evenly.
Type the radius that it has at the far end of the edge. If you pick several edges, the number is for
the end that is farthest from the tip. The choice {menu}[Radius grows from the tip] under
{menu}[Radii] does the same. The form shows it only when all the edges that you picked start at the
same tip. For other edges, make a different round. Round the edges before you
set back the faces, and then pick the face of the round for the set-back too.

*Chamfer* cuts at the same distance on the two faces, at two distances, or at a distance and an
angle. The first distance is measured on the {menu}[First faces]. The form selects them, and you
can click others.

*Shell* makes a hollow with a wall. Click the faces that are open. You can leave the list empty:
the hollow is then closed. The wall is on the inside of the present surface, or on the outside.

*Draft* tilts faces so that a part comes out of a mold. Click the field {menu}[Direction of pull],
and then a flat face or a straight edge, or type three numbers. The part keeps its size at the
{menu}[Level]. A click on a flat face for the direction also gives its level.

*A size that is too large.* The preview tries your number while you type. If a radius does not fit,
the form says which one fits, and the button {menu}[Use] puts it in. For several radii, for a
distance and an angle, and for a draft, the form says only that the shape cannot be made.

*Order.* A shell or a draft cannot be made when a face that you picked continues smoothly into a
round. The form then names the row of the round. The button {menu}[Put it before] places the new
feature above that row.

If a size or an earlier feature changes and an edge is not found, the row of the round says so.
Edit the feature: a line of its list says {menu}[not found in this part]. Remove that line, and
click the edge again.

A new name for a feature also goes into the lists that use its faces. You cannot delete a feature
while another one uses its faces: the row says which one does.

# Set-Back Faces and Clearance
%%%
tag := "cad-setback"
%%%

*Set Back Faces* moves faces into their body, each square to itself. The faces beside them become
shorter, and all other faces stay where they are. The command is in the ribbon and in the
{menu}[Part] menu.

*A gap between bodies.* After a split, the bodies touch. To print them as parts that move, set back
the faces that the split made:

1. Open {cmd}[Part: Set Back Faces…]. The field {menu}[Made by] shows the splits of the part.
2. Type the {menu}[Amount]. The form shows the gap that this gives between two bodies, which is
   twice the amount: an amount of 0.1 gives a gap of 0.2.
3. Make sure that the preview is correct, then press {menu}[OK].

The outer faces of the part do not move, so the part keeps its size. {menu}[Bodies] limits the
change to the bodies that you pick. If you pick none, all bodies change. To change the gap later,
double-click the row and type another amount.

*Faces that you pick.* Select {menu}[Those picked] in the field {menu}[Faces], then click the faces
in the picture. In a part of several bodies, all faces that you pick must be of one body.
{menu}[Those of a split, and those picked] does the two together, on that one body.

*Other features.* The field {menu}[Made by] also takes a feature that is not a split. For example,
click the row of a hole while the field has the keys: the wall of the hole then moves, and the hole
becomes wider.

*Amount.* An amount below 0 moves the faces out, and adds material. If a face or an edge would
disappear, the form refuses the amount. When it knows a smaller amount that fits, the button
{menu}[Use] puts it in. A face that continues smoothly into a round cannot be set back alone: set it
back before the round is made.

# Rings
%%%
tag := "cad-rings"
%%%

A ring is a round menu of up to eight commands over the picture.

* Hold the right button for the ring that agrees with what is below the pointer. A short right click
  opens the usual menu.
* Hold {kbd}[Ctrl] and {kbd}[Shift], and press the left, middle or right button, for the first,
  second or third ring. Use the Ctrl key, not Cmd. The default rings are for the views, the
  selection and the sketch.
* Move to a command and release the button to run it. The center of the ring shows the name.
* Move back to the center and release the button, or press {kbd}[Esc], to run nothing.

A fast stroke operates before the ring is visible. The status then says which command ran. Near an
edge of the view, the full ring moves away from the edge.

{cmd}[CAD: Open Ring 1], {cmd}[CAD: Open Ring 2] and {cmd}[CAD: Open Ring 3] open a ring without a
button. The arrow keys then mark a command, and {kbd}[Enter] or a click runs it.

To change the first ring, add a line to the settings file. The names go clockwise from the top, and
an empty name leaves an empty place:

```
ring1 = cadTop,cadRight,,cadFit
```

{ref "config-file"}[The settings] list the keys for the size, the look and the times of the rings.

# Sketches
%%%
tag := "cad-sketch"
%%%

A sketch is a drawing in a plane. It has points, lines, segments, circles and arcs, with constraints
between them. A file that has `import SketchView` can contain one:

```
import SketchView

open LeanKernel Sketch.Build

def triangle : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let ab ← segment "AB" a b
  let bc ← segment "BC" b c
  let ca ← segment "CA" c a
  fix a 0 0
  horizontal ab
  place b 4 0
  place c 1 3

#sketch triangle
```

`#sketch` says if the constraints fix the sketch, and how much is still free. It also names the
constraints that repeat the others, and those that are in a conflict. A `place` line says where the
view draws a free point. It is not a constraint.

{cmd}[CAD: Sketch Mode] shows the sketch, square to its plane.

*A new sketch by clicks.* In the CAD layout, {cmd}[Part: Sketch…] shows three planes in the picture:
XY, XZ and YZ. Click one of them, or a flat face of the part. If the part hides a plane, use the
buttons XY, XZ and YZ in the form. The form has a distance from it and a
turn by quarters. Two arrows, x and y, show how the sketch will lie. OK writes the sketch as a row
of the part and opens it. If the file has no `import SketchView`, the command adds it.

A sketch on a face follows the face when the part changes. The part stays visible behind the
sketch, dimmed. {cmd}[Sketch: Take Edge of the Part] takes one of its straight or round edges as a
fixed line or circle, to which you can add constraints.

A double click on the row of a sketch opens it again. {cmd}[Sketch: Change Plane…] moves it to
another plane. {cmd}[Sketch: Finish Sketch] goes back to the part. The row says if the sketch is
fully defined, free or in conflict.

:::shot "cad-sketch" "A triangle in sketch mode, with its constraints in a list at the left"
The point A is fixed. The other two corners are free.
:::

The colors tell you the state of each part:

:::table +header
* * Color
  * State
  * What you can do
* * green
  * The constraints fix the part.
  * Change a number, or delete a constraint.
* * blue
  * The part is free.
  * Drag it, or add a constraint.
* * red
  * The part is in a conflict.
  * Delete or change one of the constraints that `#sketch` names.
:::

The row below the picture says the same in words for the part below the pointer. The list at the
left has the constraints. Point to one to see its parts, or click it to go to its statement.

The buttons above the picture have the tools and the constraints that agree with the selection. The
ring of the right button has the same commands.

* *Drag* a free point. The numbers of its `place` line change in the file while you move. One undo
  takes the full drag back, and {kbd}[Esc] stops it. The picture is approximate during the drag.
  When you release the button, the exact solver reads the new text.
* *Draw* with {cmd}[Sketch: Draw Point], {cmd}[Sketch: Draw Line], {cmd}[Sketch: Draw Segment],
  {cmd}[Sketch: Draw Run of Segments], {cmd}[Sketch: Draw Rectangle], {cmd}[Sketch: Draw Circle],
  {cmd}[Sketch: Draw Arc] (centre, start and end) or {cmd}[Sketch: Draw Arc through Three Points]
  (start, end and a place between them). Then click the places. A click on a point uses that point.
  A run of segments ends at a point of the sketch, at its first point, with {kbd}[Enter], with
  {kbd}[Esc], or with a double click. The next run or arc goes on from its end.
* *A rectangle about its centre*: use {cmd}[Sketch: Draw Centre Rectangle]. Click the centre (the
  origin catches the click), then a corner. A field asks for the size. Type the width and the height
  as `57 x 40`, or only `57` for a square. {kbd}[Esc] closes the field, and {kbd}[Enter] or
  {kbd}[Esc] in the picture then takes the size as it is drawn. The centre stays in the middle when
  you change a number. A square has one number for its size.
* *Construction*: {cmd}[Sketch: Mark or Unmark as Construction] sets or clears the mark of what is
  selected. Construction is drawn in dashes and is no edge of the outline.
* *Constrain* the selection. The row below the picture names the constraints that agree with it, and
  each has a command. For a length, a radius or an angle, type a number such as `5`, `1/3` or
  `√2 + 1`. Type an angle as you see it, without a sign. An angle that is not a multiple of 3°,
  halved up to four times, has no exact direction. The view refuses it and names two lengths that
  give an angle near it.
* *Dimension* what you select with {cmd}[Sketch: Change Number] or the button *Dimension*. A line
  gets its length, a circle or an arc its radius, two points their distance, and two lines their
  angle, or their distance when they are parallel. If the selection has a number, you change it. A
  double click on a number in the picture also changes it.
* *Delete* with {kbd}[Delete] or {cmd}[Sketch: Delete Selection]. This also deletes the statements
  that use a deleted part, and the view says how many. One undo brings all of them back.
* *Delete a constraint*: click its row in the list or its number in the picture, then press
  {kbd}[Delete]. Only the constraint goes. A double click on the row shows its line in the file.

What is closed is shaded. A chain that is open is no error: the row below the picture says how many
there are, and an open chain can cut a part.

Each change is an edit of the file. {kbd}[Esc] stops the drag, then ends what you draw (a run that
has a segment is written), then the tool, then the selection. It does not close the view. The view
can show a sketch that is not a `sketch do` block of the file, but it cannot change it. The view
then says why.

# The Order of a Part
%%%
tag := "cad-order"
%%%

Each feature can use the features above it, and no feature below it.

*A feature in the middle.* A new feature goes to the end of the part. To put one in the middle,
right-click a row and use {menu}[Insert After This Step…], or select the row and use
{cmd}[Part: Insert After This Step…]. Then choose the operation from the list. The form opens below
that row, and the feature goes directly below it. If it changes the feature of the row, the features
below then use the new one. A feature in the middle cannot use a feature below it: the form then
says why, and does not write.

*Move a feature.* Drag a row by its header. A thick line shows where the feature lands, and the
message line says it. {kbd}[Esc] leaves the feature where it is. {cmd}[Part: Move Feature Up] and
{cmd}[Part: Move Feature Down] move it by one row. The definition moves in the text together with
its comments, and one undo takes it back.

A move changes the order only. Each feature continues to use the same features as before. Thus a
feature cannot go above a feature that it uses, or below a feature that uses it. The row then gives
the names of these features. To give a feature a different input, edit it.

# Mirrors and Patterns
%%%
tag := "cad-copies"
%%%

*Mirror* makes the mirror image of a part. Click a flat face or one of the three base planes in the
picture. The mirror can also be at a distance from that plane. The field {menu}[Result] says what
you get: the original and its image as one solid, the two as bodies, or only the image.
Two bodies cannot overlap. If they would, the form gives the reason and writes nothing.

*Pattern* makes copies. The field {menu}[Copy] says of what:

* A hole of the part. Select its row before you open the form, or click the row with the field
  {menu}[Hole] active. The pattern repeats all places of the hole. If you change the hole, the
  copies change with it.
* A tool, which is cut away at each place. The tool is a solid that stands alone in the file, for
  example a cylinder with the result {menu}[New part].
* A piece, which is joined at each place.
* The full part, joined or as bodies.
* Bodies of the part, all or the ones that you pick.

The field {menu}[Layout] says where the copies go:

:::table +header
* * Layout
  * What you give
* * In a row
  * A direction, the distance from one copy to the next, and the count.
* * In rows, two directions
  * The same for each of the two directions.
* * Evenly round an axis
  * An axis and the count. The copies share the full turn.
* * Round an axis, by an angle
  * An axis, the angle from one copy to the next, and the count.
* * In all six directions
  * Nothing more. This is for a hole or a tool that is cut away. The copies go from the origin
    along X, Y and Z, in both ways.
:::

For a direction, click a straight edge, a round face, or a flat face. A flat face gives the
direction in which it looks. For an axis, click a round edge, a round face, or a straight edge. The
buttons below the field give the axes X, Y and Z. {menu}[Typed numbers] shows fields for other
values. If the picture shows only the tool, use {cmd}[CAD: Show the Whole Part] before you open the
form.

In a part of several bodies, the copies of a hole go into the bodies that have the hole. To put
them into other bodies, pick these in the field {menu}[Bodies]. A pattern can repeat only what is
still in the part as a shape of its own. If a feature after the hole wrote the shape again, the form
says so.

The count includes the original. A pattern has at most 200 copies. If you pattern bodies, the copies
are bodies also.

*Leave out a copy.* Click the field {menu}[Leave out], and then click a copy in the preview. The
number of the copy goes into the field. To get the copy back, press the × beside the number. The
number stays when you change the count.

If a feature after the pattern uses an edge of one copy, it continues to use that copy when the
count changes.

# Gears
%%%
tag := "cad-gear"
%%%

{cmd}[Part: Gear…] makes a spur gear: a round gear with straight teeth on its outer side. In the
ribbon of a narrow window it is in the menu {menu}[More].

* *Module.* The pitch diameter divided by the number of teeth. Two gears can mesh only if they have
  the same module and the same pressure angle.
* *Teeth* and *Width.* Below the number of teeth, the form shows the pitch, tip and root diameters.
  A gear needs 12 teeth or more at 20 degrees. With fewer teeth, the form gives the smallest number.
* *Bore diameter.* The size of the hole for the shaft. 0 gives no hole.
* *Pressure angle.* 20 degrees is the usual value.
* *Backlash.* The play between the teeth of two gears. Each gear gives half of it. For gears that
  you print in plastic, use 0.1 to 0.2.

*Two gears in mesh.* Make the first gear. It stands on the Z axis. Then open the form again. Now it
has the module, the width, the pressure angle and the backlash of the first gear, and
{menu}[Stands] is {menu}[In mesh with a gear on it]. Write the number of teeth of the second
gear and press {menu}[OK]. The second gear is a new body beside the first, along X. The form shows
the distance between the two axes. The second gear has its own values. If you change the teeth or
the module of the first gear later, change the second gear also.

The kernel has no involute, which is the curve of a gear flank. The flank is a chain of arcs within
0.005 mm of that curve. Thus the form and the row say "approximate". You can cut, round and export a
gear like any other solid. A gear with 20 teeth takes from 10 to 20
seconds, and a gear with 40 teeth about a minute. Keep two gears as two bodies: if you join them,
it takes much longer.

The form makes no gear with inner teeth, slanted teeth or a conical shape.

The sample `samples/GearPair.lean` has two gears in mesh.

# Lofts
%%%
tag := "cad-lofts"
%%%

A loft goes through outlines at increasing heights. `Loft.through` takes the list of outlines:

```
import CadView

open LeanKernel

def squares : List Loft.Outline :=
  [.square 40 0, (Loft.Outline.square 30 30).turned 45, .square 20 60]

def tower : Res Loft :=
  Loft.through squares

#cad tower
```

The two numbers of `.square` are the length of its side and its height. The three outlines alone do
not fix the shape. You also select the skin, the corners that belong together, and the two ends:

:::table +header
* * Choice
  * What it makes
  * In the text
* * {cmd}[Loft: Smooth Skin] (default)
  * One smooth surface through all outlines.
  * `skin := .smooth`
* * {cmd}[Loft: Straight Skin]
  * Straight lines from each outline to the next one.
  * `skin := .straight`
* * {cmd}[Loft: Match: Least Twist] (default)
  * leancad joins the corners with the smallest turn between the outlines. If the outlines have
    different numbers of corners, it uses the direction.
  * `matching := .leastTwist`
* * {cmd}[Loft: Match: By Direction]
  * Corners in the same direction from the center belong together.
  * `matching := .byDirection`
* * {cmd}[Loft: Match: By Hand]
  * You write the pairs of corners.
  * `matching := .byHand`
* * {cmd}[Loft: Match: In Order]
  * The first corner goes to the first one, the second to the second one.
  * `matching := .inOrder`
* * {cmd}[Loft: Match: Numbered Corners]
  * You write the number of the first corner of each outline.
  * `matching := .starting`
* * {cmd}[Loft: Lower End: Free], {cmd}[Loft: Upper End: Free] (default)
  * The skin leaves the outline in the direction that the other outlines give.
  * `below := .free`, `above := .free`
* * {cmd}[Loft: Lower End: Square], {cmd}[Loft: Upper End: Square]
  * The skin leaves the outline at a right angle to its plane. This needs a smooth skin.
  * `below := .square`, `above := .square`
:::

You can change the kind in these ways:

* *In the view:* hold the right button over the loft. The ring has the upper end at the top and the
  lower end at the bottom. The other skin is on the left, and the matches are on the right.
* *In a list:* run {cmd}[CAD: Change the Loft's Kind…] with the cursor on the loft, or
  {cmd}[Quick Fix…]. A short right click in the view opens a menu with the same choices.
* *In the text:* write the argument. Change the first value of an angle, a height or a corner number
  there also.

The list and {cmd}[Quick Fix…] have two more choices for an end: an angle to the plane, and a height
up to which the skin keeps its direction.

:::shot "cad-loft-ring" "A loft in the CAD view with the ring of its kinds"
The ring over the loft. The name of the marked choice is in the center.
:::

Each choice changes one argument in the text, and one undo takes it back. The choice that applies
has a colored border in the ring and a check mark in the menu. A choice that leancad does not
accept for this loft is gray, and the status says why.

If leancad refuses a loft, the reason is at the call and there is no picture. The ring then opens at
each place of the view, so you can select a different kind.

leancad gives bounds on the volume of a loft, but no exact volume and no area. For most lofts a
proof covers the bounds. It does not cover a loft with a tilted outline, a loft with an end that
leans, or a loft that is joined to a solid. {ref "cad-numbers"}[The Words Beside a Number] has the
word for each case.

## A Loft by Clicks
%%%
tag := "cad-loft-form"
%%%

{cmd}[Part: Loft…] makes a loft as a feature. It goes through two or more sketches in parallel
planes, and each sketch has one closed outline. To make a sketch at a height, use a base plane at a
distance. The form begins with the sketches that no feature uses. The order of the sketches is not
important, because the loft goes from the lowest one up.

{menu}[Typed] takes a list of outlines as text, and a flat face can be their plane. {menu}[Skin],
{menu}[Match], {menu}[Lower end] and {menu}[Upper end] are the choices of the table above. A
straight skin has no square ends, and the form says so.

# Threads, Pipes and Smooth Outlines
%%%
tag := "workspace-approximate"
%%%

Some shapes have no exact form in leancad: a thread, a pipe along a path, and a solid with a smooth
outline. leancad computes them in floating point. They are always marked *approximate*.

```
import CadView
open LeanKernel Solid
def head : Res Solid := feature do return block (vec (-8) (-8) (-6)) (vec 8 8 0)
def bolt : Res Loft.Built := feature do return (← head) ∪ (← Approx.thread 10 (3 / 2) 20)
#cad bolt
```

* `Approx.thread diameter pitch length` is a thread from the plane upward. Add `(hand := .left)` for
  a left-hand thread. Add `(side := .inside)` for the shape to cut from a plate, and `(clearance :=
  1 / 20)` for a loose fit.
* `Approx.pipe path radius` is a bar along a path, and `(wall := 1)` makes it hollow. The path
  `.bent points 8` rounds each corner with the radius 8. The path `.through points` is a smooth
  curve through the points.
* `Approx.extruded points lo hi` goes from one height to another. Its outline is a smooth closed
  curve through the points. `Approx.revolved points (degrees := 270)` turns such an outline about
  the axis.

You can join these shapes to solids and cut them out of solids. The result is approximate, also
where the solid was exact. You can also put the shape beside a solid, as a body of its own:
`((← plate).bodies "plate").beside "wire" (← wire)`. Then the solid does not change, and you can
still export it exactly. Its volume has the word "approximate" in the message for this part. Write
`#cad plate` to see the exact volume.

The volume of such a shape has the word "approximate". leancad shows it only when two different
computations of it agree. leancad gives no bound on it and no area.

You cannot round, shell, draft or split such a shape. Do that to the solids first, and then join
them. If a thread or a pipe would cross itself, leancad refuses it and names a size that fits.

## Their Forms
%%%
tag := "cad-approximate-forms"
%%%

{cmd}[Part: Thread…], {cmd}[Part: Pipe…] and {cmd}[Part: Smooth Outline…] make these shapes. The
title of the form has the word "approximate", also before you press {menu}[OK].

* *Thread.* Click the flat face on which the thread starts, or the round edge of a shaft or of a
  hole. The thread goes out of the face, or into the part. To cut a thread in a hole, select
  {menu}[Inside] and the result {menu}[Cut].
* *Pipe.* The path is a sketch with one chain of lines and arcs. Corners between two lines get the
  radius of the bends. If you select {menu}[Typed], write a path that is not in one plane.
* *Smooth outline.* The curve goes through the corners of a sketch, or through its single points.
  The solid goes from one height to another, or turns about the Y axis of the sketch.

# Sets of Mathlib
%%%
tag := "workspace-sets"
%%%

`#cad` can also show a set of Mathlib, for example a closed ball. This needs the library
`SpaceView` from the package `space/` of the repository. It is not in the app, because it uses
Mathlib. The first picture of such a file takes longer, because Lean must read a part of Mathlib.

```
import SpaceView
#cad (Metric.closedBall (0 : LeanKernel.Space) 1)
```

The view shows the ball, and the command writes two messages:

* The first message is about the set. It starts with "Proved: this set is the solid shown." The
  message gives the theorem. When a check of the theorem fails, the message starts with "Claimed,
  not proved:" and gives the reason.
* The second message gives the volume and the area. It is the message that the same solid gets
  without the set, with the same words.

The first message does not make the second message stronger. "This set is the solid shown" does not
tell you that a volume is correct.

Some sets are not the solid of a recipe, for example a ball with the radius π. When Lean finds two
solids with the set between them, `#cad` shows the two solids. Then the message starts with "Proved:
this set lies between the two solids shown." For a set without a recipe, an error names the part of
the set that has none.

{ref "workspace-is-real-space"}[Workspace is R^3] tells you which points a solid is, and lists the
theorems about them.

{ref "gallery"}[Parts and Their Theorems] shows parts with theorems about them: their shape, how
they fit and move, and their volume.

# A STEP File
%%%
tag := "cad-step"
%%%

leancad writes a solid as a STEP file for other CAD programs. {cmd}[File: Export STEP…] does this
for the part in the CAD view. It opens a form:

* *Bodies*: all of them, those that the picture shows, or some of them.
* *Files*: one for each body, or one for all. Each body is a solid with its name.
* *Folder* and *Name*: where the files go. A file of one body has the name of the body after yours.

*OK* makes the files, and leancad reads each one back. IDEiL then tells you where the files go, and
for each file *checked* or *not checked*, before it writes anything. *Write* writes the files. When
a file with that name exists, the button is *Replace*, and the dialog names the file.

To have Lean write a file, add these lines at the end of the file of
{ref "cad-first"}[the first part]:

```
#eval show IO Unit from do
  match plate.step "plate" with
  | .ok text => IO.FS.writeFile "/Users/me/plate.step" text
  | .error why => throw (IO.userError why.why)
```

Write the full path of a folder of yours in place of `/Users/me`. Lean writes the file each time
that it checks these lines, so also after an edit. Delete the lines when you have the file. If
`plate` has the type `Res Solid`, write `(plate >>= (·.step "plate"))` as the term after `match`.

The unit of the file is the millimeter. The coordinates are decimal numbers, so a STEP file is
approximate, also for a solid with exact numbers.

leancad reads the file that it wrote and compares it with the solid. The line `FILE_DESCRIPTION`
near the start of the file has the result:

* *`checked against its solid within 1.E-7`*: each edge and each face of the file is within this
  length of the solid. The power of ten depends on the size of the solid and on its distance from
  the origin. A part of this check has a proof, and tests cover the remainder.
* *`checked against the loft whose numbers the kernel holds within 1.E-7`*: the same for a loft by
  itself. It tells you that the file is this loft, not that the loft is the one that you mean. Tests
  cover this check, and no proof does.
* *`written, its edges fit within 1.E-7; the surfaces are not compared`*: the edges of the file
  agree with its faces. leancad did not compare the surfaces with your part. You can see this for a
  loft that is joined to a solid.
* *`not checked:`* and a list: leancad did not decide the items of the list. The file is not
  necessarily wrong. Compare the volume in the other program with the volume that `#cad` shows.

When the comparison finds a difference, leancad refuses the file, and the reason is at `#eval`.

# Files for a 3D Printer
%%%
tag := "cad-print"
%%%

{cmd}[File: Export for Printing…] writes the part in the CAD view as triangles, for the program that
prepares a print (the slicer). It opens a form:

* *Bodies*: all of them, those that the picture shows, or some of them. One file holds them all, or
  each body gets a file of its own.
* *Format*: 3MF keeps the unit and the name and color of each body. STL has triangles only. Its
  numbers are millimeters.
* *Accuracy*: how far the triangles may be from the solid. Coarse is 0.2 mm, normal 0.05 mm and fine
  0.01 mm, or you write a number. A finer file is larger.
* *Folder* and *Name*: where the files go.

*OK* makes the triangles and checks them. This can take a while. You can continue to look at the
text, and *Cancel* stops the work. An edit of the document stops it too: the form then says so and
keeps what you typed. This is also true for the question that comes next. IDEiL does not write files
of a text that you changed. If the edit comes while IDEiL writes the files, it writes all of them,
and the message says that they show the part before the edit.

The form can be open while the bodies of the part change. Then *OK* does not export. The form tells
which bodies are gone or new, and a new body is not ticked. Look at the form, then press *OK* again.
{cmd}[File: Export STEP…] works in the same way.

IDEiL then tells you what it found, before it writes anything. The first lines have the most
important facts of each file:

* that each body is closed: the triangles have no gap, and no two of them pass through each other;
* the size of the body;
* the thinnest wall. This is an estimate from many places on the surface, and a thinner place is
  possible. The tip of an edge sharper than 45° counts as a wall, so look at the place too.

The lines below have the rest: the place of the thinnest wall, the number of triangles, the volume
beside the volume that leancad gives, and how far the triangles are from the solid. When the words
are *not stated*, IDEiL knows no limit, and gives the largest distance that it measured.

*Write* writes the files. When a file with that name exists, the button is *Replace*, and the dialog
names the file.

If the triangles leave a gap, IDEiL can try a finer accuracy. It never tries a coarser
one. The dialog tells you which accuracy it used. When a finer accuracy cannot help,
IDEiL stops. For example, it refuses a cone standing with its tip on the edge of a
block. Two hollow spaces can meet at a single corner. Their walls may not cross or
share a line or an area. If IDEiL refuses the triangles, it gives the reason and
a place to look and writes no file.

# The Words Beside a Number
%%%
tag := "cad-numbers"
%%%

Each number of `#cad` has a word that tells you how far you can rely on it. A volume can have two
numbers, each with its own word. A rounded decimal beside a formula has `≈` before it.
An equals sign means that the decimal gives the value of the formula exactly.

:::table +header
* * The word
  * What it rests on
  * What to do
* * `guaranteed`, beside a volume such as `12.5664 ± 0.0005`
  * Lean has checked a proof that the volume of the recipe, as it is written down, lies in the
    printed interval whenever this program gives one. It still rests on Lean itself, and on the
    compiler and libraries that made the machine code. It also rests on the few lines that write and
    carry the numbers, and on the computer. The *recipe* is the list of shapes and operations that
    the term stands for. IDEiL checked it against the term.
  * Use the interval. Make sure that the recipe is the part that you mean. More words can follow:
    "for a recipe marked rounded", "for a recipe marked approximate" or "for a recipe that can hold
    rounded numbers". Then a surface or a number in the recipe is, or can be, only near the true
    one. The interval is for the recipe with that number. For a loft by itself, the interval is for
    the solid between the outlines as you wrote them.
* * `exact, not proved`
  * The exact arithmetic of leancad gave the formula. IDEiL checked the recipe against the term, and
    a separate program confirmed the measurement. No proof covers the measurement.
  * Use the value. Where a proof is necessary, use the guaranteed interval. An area or a count of
    faces has no guaranteed interval.
* * `guaranteed for the corners as rounded` or `guaranteed for the places joined as computed`,
    beside the volume of a loft
  * The same as `guaranteed`, for the loft with the numbers that leancad uses. Some of these numbers
    are only near the ones that you mean. Examples are the corners of a regular outline with seven
    sides, and the places that leancad joins between a square and a circle.
  * Use the interval for the loft with those numbers. The two words can come together.
* * `computed bounds, not proved`, beside the volume of a loft
  * leancad calculated the interval from the outlines and the choices of the loft, and IDEiL ran the
    calculation in a separate program. No proof covers this loft, and the message gives the reason.
    Examples are a tilted outline, an end that leans, and an outline with a parabola.
  * Use the interval as a calculation, not as a proof. The words "for a recipe that can hold rounded
    numbers" can follow here too.
* * `computed bounds, not proved`, in the first line for a part of several bodies
  * Lean has checked the interval of each body, and the line adds them up. That no two bodies
    overlap is a result of leancad, and no proof covers it.
  * Use the sum as a calculation. Where a proof is necessary, use the intervals of the single
    bodies.
* * `computed bounds, being confirmed`
  * Lean still compares the recipe with the term, and the message does not wait for that.
  * Wait. A confirmed interval for a body can become `guaranteed`. A confirmed sum says
    `computed bounds, not proved`. Otherwise the interval says `computed bounds, not confirmed`.
* * `computed bounds, not confirmed`
  * The calculation gave the interval, but nothing confirmed the recipe or the program. Causes are
    a check of the recipe that Lean did not complete in time, a loft joined to a solid, and stock
    Lean.
  * Read the warning. For a chamfer or a round, a cut as in {ref "cad-first"}[the first part] can
    give the stronger word.
* * `approximate`
  * leancad used rounded numbers for a part of the result, or IDEiL did not confirm an exact one.
    Without an interval, no error bound is given for the decimal.
  * Read the warning at the term, which names the cause. If the volume also has an interval, use
    that with its own word.
* * No number, and an error
  * leancad refused a part of the term, or the measurement disagrees with the bounds. A term that
    uses `sorry` or an added axiom also gets no number.
  * Read the reason at the smallest part that caused it. Often it says what to change, for example a
    radius of 0. After a disagreement, do not rely on a different number for this solid.
:::

*None of these words says that your part is the part that you need.* The words also speak only about
the output of `#cad` itself. A file, or a module that it imports, can run code of its own while Lean
reads it. Such code can replace `#cad` or write the same words, and no word can show that. Trust a
folder only when you trust its authors.

Words can also come before a value, such as "from the last check" or "Dimensions was rebuilt since
this file was checked". Such a value is from an earlier check. The file gets its new value when it
is in front.

## Volumes That Come Later
%%%
tag := "cad-late"
%%%

The message can come before the bounds. It then says "bounds on it are being computed", and the
bounds come without an edit. The word can also come later than the number. Then the message says
"computed bounds, being confirmed" until Lean has compared the recipe with the term. If a solid
needs more time than the limit of 30 seconds, write `set_option cad.timeout 60000 in` before
`#cad`. The number is in milliseconds.

When the comparison with the bounds of the recipe does not decide, a warning says that the volume
was not compared. The number keeps its word.

## Why a Number Is Only Approximate
%%%
tag := "cad-approximate"
%%%

Some terms always get the word "approximate", although Lean gives them an exact value:

* A comparison of an enumeration that a different module of your project declares, for example `==`
  from `deriving BEq`. Declare the enumeration in the same file.
* A loop through an iterator of Lean's library, such as a `for` loop over a range `a...<b`. Write
  the range as `[a:b]`.
* An angle from `degrees` in a definition, because `degrees` rounds most angles. Write the angle in
  the term after `#cad`. If leancad has its cosine and sine exactly, the value keeps the exact word.
* A chamfer or a round on edges that a condition selects (`bevelled`, `filleted`).

In stock Lean, an ordinary import has no confirmation, so each value is approximate.

## Counts, and Theorems About a Solid
%%%
tag := "cad-linked"
%%%

The message counts the faces, edges and vertices of the boundary. Where a solid touches itself,
leancad counts what two pieces share once for each piece. Thus two blocks that share only an edge
have 24 edges and 16 vertices. When leancad finds the boundary but cannot measure a face, the
message can also have these counts. They are then approximate.

`@[cad_proves plate]` before a theorem links it to the solid `plate`. The message of `#cad plate`
then lists the theorem under "Theorems linked to this solid". Its statement speaks about the solid;
the link check ignores an equality of the solid with itself. Read the statement. If it is longer
than 256 characters, the message shows the first 256 and says so. A linked theorem does not prove
the volume or a different value of the message. The mark beside the theorem shows if the re-check
accepted it ({ref "marks-editor"}[In the Editor]).
