/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.PixelChrome
import IdeilGui.Loop
import LeanTests.Support.Events
import LeanTests.Support.Check

/-!
# Welcome page logo mark

Checks of the logo mark on the Welcome page (`docs/design/images-and-figures.md`, placed above
the title by `docs/design/chrome.md`), run from `LeanTests/Gui.lean`'s `main`: with
a logo the page has exactly one image op, the bundled path, `PxWelcome.logoPt` square, its tile on
the rows' left edge above the title; the title keeps its column and it and every row under it move
down by `PxWelcome.logoShift`, and a point on a row is the same row's cell with and without the
logo; without one, on a narrow page, or when the mark would push a row off the page, no image and
the rows where they were; the op reaches the backend (`IdeilGui.drawChrome`) and the shell's
metrics carry the backend's `logoPath`.
-/

namespace WelcomeLogo

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check)

private def images (ops : Array ChromeOp) : Array ChromeOp := ops.filter (· matches .image ..)

private def titleAt? (ops : Array ChromeOp) : Option (Nat × Nat) :=
  ops.findSome? fun | .text x y "IDEiL-CAD" 26 _ _ _ => some (x, y) | _ => none

private def titleX? (ops : Array ChromeOp) : Option Nat := (titleAt? ops).map (·.1)

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  let logo := "/b/IDEiL.app/Contents/Resources/logo.png"
  let welcome (w : Nat) (m : UiMetrics) (h : Nat := 900) : State :=
    (PixelChrome.guiDocs w h #[] (m := m)).openWelcome.1
  let s0 := welcome 1440 { icons := true }
  let s1 := welcome 1440 { icons := true, logo }
  let o0 := PxWelcome.ops s0
  let o1 := PxWelcome.ops s1
  check "welcome: no logo → no image op, the title alone"
      ((images o0).isEmpty && (titleX? o0).isSome) s!"{o0.size}"
  match (PxWelcome.area? s1).map (PxWelcome.placed s1), images o1, titleAt? o0, titleAt? o1 with
  | some pls, #[.image p x y w h], some (t0, ty0), some (t1, ty1) =>
    let b := (pls.find? (·.row == .title)).map (·.box)
    check "welcome: one image op, the bundled path, 64 points square, above the title"
      (p == logo && w == PxWelcome.logoPt && h == PxWelcome.logoPt &&
          b.any (fun b => x + PxWelcome.logoPad == b.x &&
            y + PxWelcome.logoPad + PxWelcome.logoShift == b.y)
        && y + h ≤ ty1) s!"{p} {x} {y} {w} {h} title {t1} {ty1}"
    check "welcome: the title keeps its column, moves down by logoShift, the subtitle with it"
      (t1 == t0 && ty1 == ty0 + PxWelcome.logoShift &&
        o1.any fun | .text x _ "an IDE for Lean, in Lean" 15 _ _ _ => x == t1 | _ => false)
        s!"{t0} {ty0} {t1} {ty1}"
    let p0 := ((PxWelcome.area? s0).map (PxWelcome.placed s0)).getD #[]
    check "welcome: every row moves down by logoShift, none is dropped"
      (p0.size == pls.size && (p0.zip pls).all fun (a, c) =>
        a.j == c.j && c.box == { a.box with y := a.box.y + PxWelcome.logoShift })
        s!"{p0.size} {pls.size}"
    let cells := pls.filter (Welcome.selectable ·.row) |>.map fun pl =>
        PxWelcome.cellAt? s1 (pl.box.x + 10) (pl.box.y + 5)
    let cells0 := p0.filter (Welcome.selectable ·.row) |>.map fun pl =>
        PxWelcome.cellAt? s0 (pl.box.x + 10) (pl.box.y + 5)
    check "welcome: a point on each row → the same cell with and without the logo"
        (cells == cells0 && !cells.isEmpty) s!"{cells}"
    let bg := o1.findIdx? (· matches .rect ..)
    let im := o1.findIdx? (· matches .image ..)
    check "welcome: the image is drawn after the page's background"
        (bg.any fun i => im.any (i < ·)) s!"{bg} {im}"
  | _, ims, _, _ => check "welcome: one image op and a title" false s!"{ims.size}"
  -- a page just high enough for every row without the mark: the title alone, no row dropped
  let short? := (List.range 60).findSome? fun k =>
    let s := welcome 1440 { icons := true, logo } (300 + 10 * k)
    match PxWelcome.area? s with
    | some r =>
      let l := layout s
      let n0 := (PxWelcome.placedFrom s r l 0).size
      if n0 == (Welcome.rows s).size && (PxWelcome.placedFrom s r l PxWelcome.logoShift).size < n0
      then some s else none
    | none => none
  match short? with
  | some s =>
    let r := (PxWelcome.area? s).get!
    check "welcome: no logo when it would push a row off the page"
      ((images (PxWelcome.ops s)).isEmpty &&
        (PxWelcome.placed s r).map (·.box) == (PxWelcome.placedFrom s r (layout s) 0).map (·.box))
      ""
  | none => check "welcome: no logo when it would push a row off the page" false "no height"
  -- a narrow page keeps the title alone
  let sn := welcome 300 { icons := true, logo }
  let on := PxWelcome.ops sn
  check "welcome: a page narrower than logoMinW shows no logo"
    ((PxWelcome.area? sn).isNone || ((images on).isEmpty && (titleX? on).isSome)) s!"{on.size}"
  -- the TUI page keeps its text (no chrome there, the product line in the cells)
  check "welcome: the TUI's product line is text"
      (Welcome.productLine == "IDEiL-CAD — an IDE for Lean, in Lean") ""
  -- the op reaches the backend
  let r ← Stub.new 100 30
  IdeilGui.drawChrome (Stub.backend r) (.image logo 10 20 64 64)
  let log ← r.log.get
  check "render: ChromeOp.image → the backend's drawImagePx"
      (log.contains s!"ui image 10 20 64 64 {logo}") s!"{log}"
  -- the shell's metrics carry the backend's logo path (empty: none)
  let m ← IdeilGui.uiMetricsOf { Stub.backend r with logoPath := pure logo }
  let m0 ← IdeilGui.uiMetricsOf (Stub.backend r)
  check "shell: UiMetrics.logo = the backend's logoPath (default none)"
      (m.logo == logo && m0.logo == "") s!"{m.logo}"

end WelcomeLogo
