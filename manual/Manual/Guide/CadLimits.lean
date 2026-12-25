/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "Known Limits of the CAD Workspace" =>
%%%
tag := "cad-limits"
htmlSplit := .never
%%%

The CAD workspace is a prototype. This page lists what it cannot do yet, and what it does wrong.
Each item is something that you can meet while you make a part. Where there is a way around it, the
item tells you.

A limit in a number usually shows as a weaker word beside the number
({ref "cad-numbers"}[The Words Beside a Number]). Read this page together with that table.

# Volumes, Areas and Their Words
%%%
tag := "cad-limits-numbers"
%%%

* *Only an interval for some shapes.* leancad has no formula where a torus or a cylinder meets a
  different surface in a curve that is not a circle. Examples are a cup with a handle and a ring
  that a plane cuts. `#cad` then gives an interval for the volume and no exact volume. The line
  in the text shows only the warning. Put the cursor on that line: the interval is in the
  infoview.
* *Wide intervals.* An interval can be correct and too wide to be useful. Two linked rings can give
  ± 2 for a volume of about 20 after 30 seconds. More time makes most intervals smaller.
* *No interval.* For some solids leancad finds no interval, for example an elliptic cylinder that
  `grown` makes larger. The message says why. This tells you nothing against the solid.
* *No interval for an area.* Only a volume can have one.
* *Chamfers and rounds are "approximate".* This is also the case where leancad calculates them with
  exact numbers. A chamfer that you write as a cut can have the stronger words
  ({ref "cad-first"}[A First Part]).
* *A weaker word than necessary.* An angle from `degrees` in a definition, a surface that you give
  by hand and a box that you give by hand all make a value "approximate". The value can be exact.
* *Lofts without a proof.* A loft with a tilted outline or with an end that leans has computed
  bounds, and no proof covers them. The same is true for a loft that is joined to a solid.
* *Slow solids.* A solid with rounds on a full outline can need 5 to 20 seconds before its first
  number. When a value needs more time than the limit, it is "approximate" or it comes later. Write
  `set_option cad.timeout 60000 in` before `#cad` for a longer limit. Plain `lean` waits for the
  interval, up to 30 seconds for each such solid.
* *Memory.* leancad runs in the process of the file, without a limit on its memory. IDEiL cannot
  stop such a calculation without a restart of the engine.

# Shapes and Operations
%%%
tag := "cad-limits-shapes"
%%%

* *A round can take one edge too many.* One call of `filleted` on the edges of a slot can also round
  an edge that you did not select, when that edge is on the same straight line. Round the edges in
  two calls.
* *A chamfer or a round that starts at an older round* can have a small error in its volume, for
  example 1888.52 in place of 1887.70.
* *A hole beside a round.* leancad refuses a round or a chamfer in an inner edge that covers a part
  of the mouth of a hole. Make the hole after the round. Along an elliptic edge leancad does not see
  this, and a thin lip stays over the hole.
* *Edges that are not lines or circles.* A pipe tee or a cross hole in a pin has such edges. leancad
  makes no round or chamfer on them.
* *The direction of the wall of a hole.* `facing` selects a face by its direction. For the wall of a
  hole, the direction depends on the operation. `bevelled`, `blended`, `edited`, `hollowed` and
  `wrapped` use the direction out of the solid, that is, into the hole. `shell`, `sharply`,
  `drafted` and `taggedOn` use the opposite direction. If you give the wrong one, the operation does
  not find the wall, *and no message says so*. Look at the result in the CAD view.
* *A wall that is too thick.* A shell whose wall leaves no hollow gives the full solid. `#cad` warns
  about most such calls, but not about a call in a branch, for example after `if`.
* *Refusals of correct shapes.* leancad refuses a part when it cannot decide a step, also when the
  part is correct. Examples are two solids that almost touch, a torus that goes through a cone, and
  some hyperbolas that `revolvePath` turns. A small change of a size often helps.
* *Lofts.* leancad gives no volume for two lofts whose skins cross, or for a loft with a branch. It
  refuses some lofts because it cannot decide if the skin crosses itself. A hollow loft with a thin
  curved wall is slow.

# The CAD View
%%%
tag := "cad-limits-view"
%%%

* The view opens from the front, so a flat plate is a rectangle until you press {menu}[Iso] or turn
  it.
* leancad finds some edges only approximately, for example where two rings cross or where a tilted
  hole goes through a ring. The picture of such a part has no stated tolerance, and the message
  below it says so. The volume does not depend on this.
* A few faces have no triangles. The message below the picture names them.
* The view marks only a part of a very large selection, and says so.
* Two edits in quick succession, one on each side of the text of a selected part, can remove the
  selection. The view says so.
* A solid that reads its own recipe has no links from its faces to the text.
* Without a selection, {kbd}[Esc] closes the tab of the view.
* No test with a real device confirmed the directions of a SpaceMouse. The settings have a switch
  for it ({ref "config-file"}[the settings]).
* The rings have no page of settings. You change them in the settings file.
* The first picture of a file with `import SpaceView` can need a minute or more, because Lean reads
  a part of Mathlib.

# Sketches
%%%
tag := "cad-limits-sketch"
%%%

* A drag in a sketch with about 70 parts is not smooth. The same is true for a drag to a place that
  the constraints do not permit.
* A solid that uses the sketch changes when the pointer stops, not during the drag.
* You can draw an arc only counterclockwise.
* The picture shows no number for a radius or for one coordinate. The list of constraints has them.
* In a narrow view, the last constraints are not in the row of buttons. The ring and the palette
  have them.
* The row {menu}[Solids] also lists the sketches.
* A solid from the rounded numbers of a sketch has approximate values.

# STEP Files
%%%
tag := "cad-limits-step"
%%%

* The app has no command for the export. {ref "cad-step"}[A STEP File] has the lines to write.
* `not checked` can be the result for a correct file. In the tests of leancad this is so for 47 of
  431 files, for example for some plates with rounds and for a plate with 256 holes.
* leancad does not compare the surfaces of a loft that is joined to a solid. Compare the volume in
  the other program.
* The accuracy that the file states becomes coarser with the distance from the origin. A part of 40
  mm at a distance of 1 km has 0.01 mm. Put the part near the origin.
* Some solids give no file. The reason is at `#eval`.

# Sets, Projects and Trust
%%%
tag := "cad-limits-projects"
%%%

* Sets of Mathlib in `#cad` need the packages of the folder `space/` of the repository. The app does
  not contain them.
* A correct claim about a set can read "Claimed, not proved" when the check of its proof uses its
  full budget. `set_option cad.claimBudget` makes the budget larger.
* In a library with `precompileModules = true`, a module with `#cad` makes the build of the modules
  that import it crash. Put the `#cad` commands in a file that no other module imports.
* The words beside a number do not protect you from the code of the file. A file can write the same
  words by itself ({ref "cad-numbers"}[The Words Beside a Number],
  {ref "guide-hostile-projects"}[Opening Projects You Did Not Write]).
* The check marks of files have limits of their own ({ref "marks-known-limits"}[Known Limits]).
