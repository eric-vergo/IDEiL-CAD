/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.State.Cmd
import Ideil.UI.State.Nav
import Ideil.UI.State.Blueprint
import Ideil.UI.State.Doc
import Ideil.UI.State.Record
import Ideil.UI.State.Access
import Ideil.UI.State.Math
import Ideil.UI.State.Groups
import Ideil.UI.State.TabCheck
import Ideil.UI.State.TabStrip
import Ideil.UI.State.Layout
import Ideil.UI.State.Fold
import Ideil.UI.State.Engine
import Ideil.UI.State.Frame
import Ideil.UI.State.Problems

/-!
# Editor state (re-export)

The pure state of the editor UI, and the accessors and updates for which each other UI module is
written. An import of this module imports all of its parts. A module that uses only one part can
import that part. All items stay in the namespace `Ideil.UI` (the operations of the record in
`Ideil.UI.State`), whichever part defines them.

The parts, from the bottom:

* `State/Cmd.lean`: `Cmd`, `AppJob` and `BlueprintOp`, what the reducer asks the shell to do.
* `State/Nav.lean`: `NavKind`, `NavRequest` and `NavAnswer`, the navigation through the engine.
* `State/Blueprint.lean`: `BlueprintUpdate` and `BlueprintState`, the blueprint mirror.
* `State/Doc.lean`: `EngineUpdate`, `EditorDoc` and `EditorGroup`.
* `State/Record.lean`: the `State` record, and the modes and small records that it holds.
* `State/Access.lean`: the accessors and setters of the active document, and the message line.
* `State/Math.lean`: the spans of the math preview, the formulas that LeAnTeX lays out, and the
  display map.
* `State/Groups.lean`: the groups of the split editor, tab names and the window title.
* `State/TabCheck.lean`: the check state of a Lean tab when the status bar is hidden.
* `State/TabStrip.lean`: tab labels and widths, cells and points.
* `State/Layout.lean`: `layout`, the hit test, the scroll and `resize`.
* `State/Engine.lean`: `applyEngineUpdate`, the infoview state, and the alignment of diagnostics.
* `State/Frame.lean`: find and abbreviation decorations, the symbols around the cursor, and
  `prepareFrame`.
* `State/Problems.lean`: the rows of the Problems tab, and the empty text of the outline.

The engine integration (`Ideil.UI.EngineBridge`) controls the engine fields (`engineLabel`,
`checkLabel`, `diagnostics`, `goalsText`). It puts values in them through `State.applyEngineUpdate`.
-/
