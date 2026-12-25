/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Exactness
import CadView.Cad.Weaker
import CadView.Cad.Recheck
import CadView.Cad.ClosedForm
import CadView.Cad.NumberForm
import CadView.Cad.Report
import CadView.Cad.Record
import CadView.Cad.Link
import CadView.Cad.Shown
import CadView.Cad.Command
import CadView.Cad.View
import CadView.Cad.SeveralReport
import CadView.Cad.SeveralStep
import CadView.Cad.Print
import CadView.Cad.SeveralView
import CadView.Cad.Picks
import CadView.Cad.Mesh
import CadView.Cad.Source
import CadView.Cad.LoftKind
import CadView.Cad.Feature
import CadView.Cad.Write
import CadView.Cad.Step

/-!
# The `#cad` command and its labels

A file that imports `CadView` gets the command `#cad`, which reports leancad's values for a solid
with their labels and its refusals at the refused part, and the attribute `cad_proves`, which links
a theorem to a solid. The design is in `docs/design/cad-command.md`.

* `CadView.Cad.Exactness`: leancad's word on the exactness of a boundary.
* `CadView.Cad.Weaker`: the functions whose use makes the label weaker than leancad's word.
* `CadView.Cad.Recheck`: Lean's kernel checks again the declarations that a term relies on.
* `CadView.Cad.ClosedForm`: the closed form of an exact value, as text.
* `CadView.Cad.NumberForm`: a recipe's numbers are of the form that leancad's arithmetic covers.
* `CadView.Cad.Report`: what leancad gives for a solid, and its words.
* `CadView.Cad.Record`: the record that each `#cad` leaves in the environment.
* `CadView.Cad.Link`: the attribute `cad_proves` and its link check.
* `CadView.Cad.Shown`: how a library shows a term of another type by solids, with its claim.
* `CadView.Cad.Command`: the command.
* `CadView.Cad.View`: what IDEiL's CAD worker evaluates: the solids, a scene, a picture.
* `CadView.Cad.SeveralReport`: the words for a part of several bodies.
* `CadView.Cad.SeveralView`: the scene and the picture of such a part.
* `CadView.Cad.Picks`: the picks that mean the edges and faces of a solid.
* `CadView.Cad.SeveralStep`: its STEP file, each body a solid with its name.
* `CadView.Cad.Print`: the STL and 3MF files of a solid or of bodies, for 3D printing.
* `CadView.Cad.Mesh`: triangles of a boundary with a stated bound, and their scene.
* `CadView.Cad.Source`: which source text made a face.
* `CadView.Cad.Feature`: the features of a part, from its elaborated file.
* `CadView.Cad.Write`: the edits of the text that change the features of a part.
* `CadView.Cad.Step`: a solid as a STEP file, with leancad's check of the file.
-/
