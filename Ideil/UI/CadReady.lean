/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
/-!
# Which parts of the CAD view are complete

A command whose work is not there yet is not in the palette, and an answer that no engine gives yet
is not asked for. Each constant says that one part is complete. The module imports nothing, so that
the list of commands can import it.

## Main definitions

* `Ideil.UI.Cad.Ready.select`, `ring`, `sketch`, `links`.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad.Ready

/-- The commands that select parts and lead to their source are complete. -/
def select : Bool := true

/-- The rings are complete. -/
def ring : Bool := true

/-- Sketch mode is complete. -/
def sketch : Bool := true

/-- The CAD worker answers which source text made each face. -/
def links : Bool := true

/-- The CAD worker answers which features a part has. -/
def features : Bool := true

end Ideil.UI.Cad.Ready
