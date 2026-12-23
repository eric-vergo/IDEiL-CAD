/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanKernel
import LeanTests.Support.Check

/-!
# The pinned CAD kernel in the test build

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.CadKernel.run`). The
package `leancad` (`lakefile.lean`, `docs/THIRD-PARTY.md`) is built and linked into the stub
suite, and its `LeanKernel` library gives the exact results that a user of the kernel reads. Each
check asks for the report of a solid (`LeanKernel.Solid.report`) and compares the text of its volume
and area, as `toString` prints them, with the closed form worked out by hand:

* a block of 2 by 3 by 4: volume `24`, area `52`;
* a ball of radius 1: volume `4/3·π`, area `4·π`;
* the unit cube united with that ball, which overlaps one eighth of it: volume
  `1 + 4/3·π - 1/6·π = 1 + 7/6·π`; area `6 - 3/4·π` of the cube and `7/2·π` of the sphere, so
  `6 + 11/4·π`;
* the block less a cylinder of radius 1/2 through its height of 4: volume `24 - π`, area
  `52 - 1/2·π + 4·π = 52 + 7/2·π`;
* a cylinder of length zero, alone and inside a union: refused, with the kernel's sentence and the
  kind `invalid` (`LeanKernel.Refusal`).
-/

namespace LeanTests.CadKernel

open LeanKernel Solid
open LeanTests.Support (Check)

/-- What a user reads of the report of `s`: its volume and area as text, or the kernel's reason
when it refuses the solid. -/
def measured (s : Solid) : Except Refusal (String × String) := do
  let r ← s.report
  return (toString r.volume, (r.area.map toString).getD "no area")

/-- One check that `s` measures exactly `volume` and `area`, named `what`. -/
def exact (check : Check) (what : String) (s : Solid) (volume area : String) : IO Unit :=
  match measured s with
  | .ok (v, a) =>
    check s!"cad kernel: {what} has volume {volume} and area {area}" (v == volume && a == area)
      s!"volume {v}, area {a}"
  | .error why => check s!"cad kernel: {what} has volume {volume} and area {area}" false
      s!"refused: {why.why}"

/-- The kernel keeps both endpoints and the radius of the flat cylinder under a union. -/
def refused (check : Check) (what : String) (s : Solid) :
    IO Unit :=
  match measured s with
  | .ok (v, a) => check s!"cad kernel: {what} is refused" false s!"volume {v}, area {a}"
  | .error e => check s!"cad kernel: {what} is refused"
      (e.kind == .invalid && e.operands == [.point (vec 0 0 0), .point (vec 0 0 0), .number 1] &&
        e.why.startsWith "a cylinder with no radius or no length")
      s!"{repr e.kind}: {e.why}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  let box := block (vec 0 0 0) (vec 2 3 4)
  let unit := ball (vec 0 0 0) 1
  let flat := cylinder (vec 0 0 0) (vec 0 0 0) 1
  exact check "a 2 by 3 by 4 block" box "24" "52"
  exact check "a ball of radius 1" unit "4/3·π" "4·π"
  exact check "the unit cube united with the ball" (block (vec 0 0 0) (vec 1 1 1) ∪ unit)
    "1 + 7/6·π" "6 + 11/4·π"
  exact check "the block less a cylinder through it"
    (box \ cylinder (vec 1 1 (-1)) (vec 1 1 5) (1 / 2)) "24 - π" "52 + 7/2·π"
  refused check "a cylinder of length zero" flat
  refused check "a union with a cylinder of length zero" (box ∪ flat)

end LeanTests.CadKernel
