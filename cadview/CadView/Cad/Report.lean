/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanKernel
import CadView.Scene.Basic
import CadView.Cad.Exactness

/-!
# leancad's report of a solid, with its labels

What the `#cad` command computes for a solid and how it says it. The computation
(`CadView.Cad.measureSolid`) is pure and runs in a task of its own. The words follow
`docs/proved/VOCABULARY.md`: a value is "exact, not proved" or "approximate", never proved (the
label "proved" belongs to a theorem that IDEiL's re-check accepted), and every decimal is
approximate.

## Main definitions

* `CadView.Cad.Outcome`, `CadView.Cad.measureSolid`: what leancad gives for a solid.
* `CadView.Cad.labelWords`, `CadView.Cad.reportText`: the words of a label and of a report.

## Tags

CAD, volume, area, label
-/

namespace CadView.Cad

open LeanKernel

/-- What leancad gives for a solid. -/
inductive Outcome where
  /-- The recipe holds a part that leancad refused, or an operation of it refused, with leancad's
  reason. -/
  | refused (why : Refusal)
  /-- leancad did not build or measure the boundary, with leancad's reason, which names the
  surfaces it is about where leancad has them at hand. No single part of the recipe is to blame. -/
  | failed (why : Refusal)
  /-- The report of the boundary that leancad built, with leancad's word on its exactness. -/
  | measured (report : Report) (word : KernelWord)

/-- What leancad gives for the solid `s`: its refusal, the failure of its boundary, or the report
of the boundary with `kernelWord`. -/
def measureSolid (s : Solid) : Outcome :=
  match s.no with
  | some why => .refused why
  | none =>
    match Brep.make s with
    | .error why => .failed why
    | .ok b =>
      match b.measure with
      | .error why => .failed why
      | .ok r => .measured r (kernelWord b)

/-- What leancad gives for `r`, a solid or the refusal of the operation that made it. -/
def measureRes (r : Res Solid) : Outcome :=
  match r with
  | .ok s => measureSolid s
  | .error why => .refused why

/-- The words of a label: "exact, not proved" or "approximate". -/
def labelWords : Scene.Label → String
  | .exact => "exact, not proved"
  | .approximate => "approximate"

/-- The number of decimal places that `#cad` shows. -/
def places : Nat := 6

/-- The value `v` with the label `l`: the closed form when it is exact, with a decimal, and the
decimal alone when it is approximate. A decimal is always approximate. -/
def valueText (l : Scene.Label) (v : Val) : String :=
  let dec := match v.decimal? places with
    | some d => s!"about {d}"
    | none => s!"not determined to {places} places"
  match l with
  | .exact => s!"{v}: exact, not proved ({dec}: approximate)"
  | .approximate => s!"{dec}: approximate"

/-- `n` things of the name `one`, plural `many`. -/
def count (n : Int) (one many : String) : String :=
  if n == 1 then s!"1 {one}" else s!"{n} {many}"

/-- The counts of the report `r` in words: its faces by kind of surface, its edges and vertices. -/
def boundaryText (r : Report) : String :=
  let faces := r.faces.map fun (k, n) => count n s!"{k} face" s!"{k} faces"
  ", ".intercalate (faces ++ [count r.edges "edge" "edges", count r.vertices "vertex" "vertices"])

/-- The report `r` in words, each value with the label `l`. The message says what leancad
computed and the label of each value, and never shows a bare number. -/
def reportText (l : Scene.Label) (r : Report) : String :=
  let area := match r.area with
    | some a => s!"area {valueText l a}"
    | none => "area: leancad does not measure it for this solid"
  let why := match l with
    | .exact => "Exact, not proved: closed forms from leancad's exact arithmetic. No proof \
        checks them."
    | .approximate => "Approximate: the warnings say why."
  s!"leancad measured this solid:\nvolume {valueText l r.volume}\n{area}\n\
    boundary {boundaryText r}: {labelWords l}\n{why}"

end CadView.Cad
