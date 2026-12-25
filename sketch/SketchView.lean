/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch
import SketchView.Source
import SketchView.Record
import SketchView.Text
import SketchView.Command
import SketchView.Keep
import SketchView.View

/-!
# Sketches in a file

`import SketchView` gives a file the sketcher (`Sketch`) and the command `#sketch`, which says of a
sketch what is fixed, free or in conflict, at the statements concerned.

* `SketchView.Source`: where the statements of a sketch are in the file.
* `SketchView.Record`: the record that each `#sketch` leaves.
* `SketchView.Text`: the state of a sketch in words.
* `SketchView.Command`: the command.
* `SketchView.Keep`: the choices that keep a sketch as it is drawn.
* `SketchView.View`: the entry points of IDEiL's CAD worker.
-/
