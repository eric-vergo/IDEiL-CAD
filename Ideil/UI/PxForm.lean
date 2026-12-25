/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Codicon
import Ideil.UI.FormPlace
import Ideil.UI.PxRing
import Ideil.UI.PxThemeEd

/-!
# The form in pixels

`ops`, `caret?` and `targets` read the frame of the open form (`PxForm.frame?`). The colours are
those of the theme's inputs and buttons. The frame of the form is of the accent, and the pick field
that takes clicks has the colour of a selected part, as the parts in the picture have.

## References

* `docs/design/form.md`: the form.
-/

namespace Ideil.UI.PxForm

open Ideil.Term Ideil.UI.VM

/-- `ops` moved by whole points. -/
private def moved (dx dy : Int) (ops : Array ChromeOp) : Array ChromeOp :=
  ops.filterMap (·.translate dx dy)

/-- A line of text. -/
private def lineOp (s : State) (t : Line) : ChromeOp :=
  let c := match t.tone with
    | .plain => s.theme.editor.fg
    | .dim => s.theme.dim.fg
    | .bad => (s.theme.diag .error).fg
  .text t.x t.y t.text t.size c

/-- The side of the icon beside the title. -/
private def titleIconSize : Nat := 16

/-- The icon beside the title: the drawn one of that name, else the Codicon, else nothing. -/
private def titleIcon (s : State) (f : Form) : Array ChromeOp :=
  let c := s.theme.fgOr .iconFg s.theme.editor.fg
  if (RingIcons.icon? f.spec.icon).isSome then
    RingIcons.ops f.spec.icon (pad * 100 : Nat) 800 titleIconSize (PxRing.ctx s).dpi c 255
  else match Codicon.cp? f.spec.icon with
    | some cp => #[.icon cp pad 8 titleIconSize c]
    | none => #[]

/-- The masks of the icon beside the title of the form, for the shell. -/
def masks (s : State) : Array MaskSpec :=
  match s.form? with
  | some f => RingIcons.masks f.spec.icon titleIconSize (PxRing.ctx s).dpi
  | none => #[]

/-- The frame of an input in `r`: in the colour of the focus when it has the keys, of an error when
its value is wrong, else in that of the theme's inputs. -/
private def inputOps (s : State) (r : PxRect) (focus bad : Bool) : Array ChromeOp :=
  let th := s.theme
  let line := if bad then (th.diag .error).fg
    else if focus then th.fgOr .focusBorder th.accent.fg else th.fgOr .inputBorder th.borderLine
  #[.rect r.x r.y r.w r.h (th.bgOr .input th.editor.bg) 4, .stroke r.x r.y r.w r.h line 1 4]

/-- The text field `t` in `r` with its selection. -/
private def textOps (s : State) (f : Form) (i k : Nat) (t : TextField) (r : PxRect)
    (focus bad : Bool) : Array ChromeOp := Id.run do
  let m := s.uiMetrics
  let th := s.theme
  let mut out := inputOps s r focus bad
  if let some (.vector parts ..) := f.kindAt? i then
    out := out.push (.text (r.x + inset) (PxThemeEd.mid s r 11) (parts.getD k "") 11 th.dim.fg)
  let (x, w) := textRoom s f i k r
  out := out.push (.clip x r.y (w + 1) r.h)
  let width (n : Nat) : Nat :=
    m.widthPt textSize 400 (String.ofList (t.text.toList.take n))
  let mut inside : Array ChromeOp := #[]
  if focus && t.hasSelection then
    let (a, b) := t.span
    let xa := width a
    inside := inside.push (.rect (x + xa) (r.y + 4) (width b - xa) (r.h - 8) th.selection.bg)
  inside := inside.push (.text x (PxThemeEd.mid s r textSize) t.text textSize th.editor.fg)
  return (out ++ moved (-(t.scroll : Int)) 0 inside).push .unclip

/-- A small button with an icon or a sign. -/
private def signOps (s : State) (r : PxRect) (icon : Nat) (dim : Bool) : Array ChromeOp :=
  let th := s.theme
  #[.rect r.x r.y r.w r.h (th.bgOr .buttonSecondary th.editor.bg) 4,
    .stroke r.x r.y r.w r.h (th.fgOr .inputBorder th.borderLine) 1 4,
    .icon icon (r.x + (r.w - min r.w 14) / 2) (r.y + (r.h - min r.h 14) / 2) 14
      (if dim then th.dim.fg else th.fgOr .iconFg th.editor.fg) (if dim then 110 else 255)]

/-- The ops of the fields, from the top of the first one. -/
private def bodyOps (s : State) (f : Form) (sh : Sheet) : Array ChromeOp := Id.run do
  let m := s.uiMetrics
  let th := s.theme
  let troubles := f.troubles.filter (!·.missing)
  let mut out := sh.bodyLines.map (lineOp s)
  for (t, r) in sh.body do
    match t with
    | .text i k =>
      let focus := f.focused && f.focus == .at i k
      if f.live == some i && k == 0 && f.takesHeading i then
        -- the vector that takes a click has the frame of a live pick field
        let last := (((List.range 3).filterMap fun n => sh.body.get? (.text i n)).getLast?).getD r
        out := out.push (.stroke (r.x - 2) (r.y - 2) (last.x + last.w + 4 - r.x) (r.h + 4)
          Cad.Mark.selected.color 1 6)
      if let some x := f.textAt? (.at i k) then
        out := out ++ textOps s f i k x r focus (troubles.any fun t => t.field == i && t.part == k)
    | .less i | .more i =>
      let can := (f.textAt? (.at i)).any fun x => (Form.number? x.text).isSome
      out := out ++ signOps s r (Codicon.cp (if t matches .less _ then "remove" else "add")) !can
    | .check i =>
      let on := f.entries[i]? matches some (.flag true)
      let b : PxRect := ⟨r.x, r.y + (r.h - min r.h 16) / 2, 16, 16⟩
      out := out ++ inputOps s b (f.focused && f.focus == .at i) (troubles.any (·.field == i))
      if on then out := out.push (.icon (Codicon.cp "check") (b.x + 1) (b.y + 1) 14 th.editor.fg)
      out := out.push (.text (b.x + 24) (PxThemeEd.mid s r textSize)
        ((f.spec.fields[i]?.map (·.label)).getD "") textSize th.editor.fg)
    | .choice i =>
      out := out ++ inputOps s r (f.focused && f.focus == .at i) (troubles.any (·.field == i))
      let words := match f.kindAt? i with
        | some (.choice os) => ((os[(f.chosen i).1]?).map Prod.snd).getD ""
        | _ => ""
      out := out ++ #[.text (r.x + inset) (PxThemeEd.mid s r textSize)
          (m.ellipsize textSize 400 words (r.w - min r.w (inset + 24))) textSize th.editor.fg,
        .icon (Codicon.cp "chevron-down") (r.x + r.w - min r.w 21) (r.y + (r.h - min r.h 14) / 2)
          14 (th.fgOr .iconFg th.editor.fg)]
    | .box i =>
      let live := f.live == some i
      let focus := f.focused && f.focus == .at i
      out := out ++ inputOps s r focus (troubles.any (·.field == i))
      if live then
        out := out.push (.stroke r.x r.y r.w r.h Cad.Mark.selected.color 2 4)
      if focus && live then
        out := out.push (.stroke (r.x - 2) (r.y - 2) (r.w + 4) (r.h + 4)
          (th.fgOr .focusBorder th.accent.fg) 1 6)
      let ps := f.picksAt i
      if ps.isEmpty then
        let say := if !live then "Click here to pick" else
          match f.pickField? i with
          | some (.feature, _) | some (.body, _) | some (.sketch, _) => "Click it in the view"
          | some (.edges, _) => "Click edges, or a face for all of its edges"
          | _ => "Click in the picture"
        out := out.push (.text (r.x + inset) (PxThemeEd.mid s r 12)
          (m.ellipsize 12 400 say (r.w - min r.w (2 * inset))) 12 th.dim.fg)
      for c in sh.chips do
        if c.field != i then continue
        if f.over? == some (i, c.place) then
          out := out.push (.rect (c.box.x + 2) c.box.y (c.box.w - min c.box.w 4) c.box.h
            th.selection.bg 3)
        for h : n in [0:c.lines.size] do
          out := out.push (.text (c.box.x + inset)
            (PxThemeEd.mid s ⟨c.box.x, c.box.y + n * chipLine, c.box.w, chipH⟩ 12) c.lines[n] 12
            th.editor.fg)
    | .drop .. =>
      out := out.push (.icon (Codicon.cp "close") (r.x + 3) (r.y + (r.h - min r.h 14) / 2) 14
        th.dim.fg)
    | .clear i => out := out ++ PxThemeEd.button s r "Clear" false 11 (dim := (f.picksAt i).isEmpty)
    | .offer i k =>
      if let some (.pick _ _ _ offers) := f.kindAt? i then
        if let some o := offers[k]? then
          out := out ++ PxThemeEd.button s r o.label false 11
            (on := (f.picksAt i).any (·.same o))
    | _ => pure ()
  return out

/-- The ops of the foot, from its own top. -/
private def footOps (s : State) (f : Form) (sh : Sheet) : Array ChromeOp := Id.run do
  let th := s.theme
  let mut out : Array ChromeOp := #[]
  if let some c := sh.code? then
    out := out ++ #[.rect c.x c.y c.w c.h th.editor.bg 4,
      .stroke c.x c.y c.w c.h (th.fgOr .inputBorder th.borderLine) 1 4]
    out := out ++ sh.codeLines.map (lineOp s)
  out := out ++ sh.footLines.map (lineOp s)
  let ok := f.status.ok
  for (t, r) in sh.foot do
    if t matches .fix then
      out := out ++ PxThemeEd.button s r ((f.fixNow?.map (·.label)).getD "") true 12
      continue
    let (words, spot, main) := match t with
      | .ok => ("OK", Form.Spot.ok, true)
      | .apply => ("Apply", .apply, false)
      | _ => ("Cancel", .cancel, false)
    let can := ok || t == .cancel
    -- a main button that does not work looks like the others, with dim words
    out := out ++ PxThemeEd.button { s with hoverPt := if can then s.hoverPt else none } r words
      (main && can) 13 (dim := !can)
    if f.focused && f.focus == spot then
      out := out.push (.stroke (r.x - 2) (r.y - 2) (r.w + 4) (r.h + 4)
        (th.fgOr .focusBorder th.accent.fg) 1 6)
  return out

/-- The open list of a choice, in window points. -/
private def listOps (s : State) (F : Frame) : Array ChromeOp := Id.run do
  let f := F.form
  let some (i, at_) := f.list? | return #[]
  let some b := listBox? f F.sheet F.place F.bottom | return #[]
  let some (.choice os) := f.kindAt? i | return #[]
  let th := s.theme
  let mut out : Array ChromeOp := #[
    .shadow b.x b.y b.w b.h (th.fgOr .widgetShadow (.rgb 0 0 0)) 6 12 60,
    .rect b.x b.y b.w b.h (th.bgOr .widget th.tabActiveBg) 6,
    .stroke b.x b.y b.w b.h (th.fgOr .widgetBorder th.borderLine) 1 6]
  for h : k in [0:os.size] do
    let r : PxRect := ⟨b.x + 4, b.y + 4 + k * optionH, b.w - min b.w 8, optionH⟩
    if k == at_ then out := out.push (.rect r.x r.y r.w r.h th.selection.bg 4)
    out := out.push (.text (r.x + 4) (PxThemeEd.mid s r textSize)
      (s.uiMetrics.ellipsize textSize 400 os[k].2 (r.w - min r.w 24)) textSize th.editor.fg)
    if (f.chosen i).1 == k then
      out := out.push (.icon (Codicon.cp "check") (r.x + r.w - min r.w 18) (r.y + 5) 14
        th.editor.fg)
  return out

/-- The ops of the form in the window. -/
def ops (s : State) (F : Frame) : Array ChromeOp := Id.run do
  let (f, p, sh) := (F.form, F.place, F.sheet)
  let b := box p
  if b.isEmpty then return #[]
  let th := s.theme
  let m := s.uiMetrics
  -- the pointer in the points of the fields and of the foot, for the look of a button under it
  let at_ (top : Int) : State := { s with hoverPt := s.hoverPt.bind fun (x, y) =>
    let (x, y) := ((x : Int) - p.x, (y : Int) - top)
    if x < 0 || y < 0 || f.list?.isSome then none else some (x.toNat, y.toNat) }
  let frame := th.accent.fg
  let icon := titleIcon s f
  let head : Array ChromeOp := #[
    .rect 0 0 p.w p.h (th.bgOr .widget th.tabActiveBg) 8,
    .stroke 0 0 p.w p.h (if f.focused then frame else th.fgOr .widgetBorder th.borderLine) 1 8,
    .rect 1 (headH - 1) (p.w - min p.w 2) 1 th.borderLine,
    .text (if icon.isEmpty then pad else pad + 24) ((headH - min headH (m.lineBox 13 700)) / 2)
      (m.ellipsize 13 700 f.spec.title (p.w - min p.w 80)) 13 th.editor.fg 700,
    .icon (Codicon.cp "close") (p.w - min p.w 27) 8 16 (th.fgOr .iconFg th.editor.fg)]
  let head := head ++ icon
  let c := bodyClip sh p
  let top := bodyTop f sh p
  let foot := footTop sh p
  let mut out : Array ChromeOp := #[.clip b.x b.y b.w b.h]
  out := out ++ moved p.x p.y head
  if !c.isEmpty then
    out := out.push (.clip c.x c.y c.w c.h)
    out := out ++ moved p.x top (bodyOps (at_ top) f sh)
    -- where the fields stand when they do not all fit
    let most := sh.scrollMax p
    if most > 0 then
      let view := sh.bodyView p
      let h := max 16 (view * view / max 1 sh.bodyH)
      let y := (view - min view h) * min f.scroll most / most
      out := out ++ moved p.x (p.y + headH)
        #[.rect (p.w - min p.w 7) y 4 h (th.bgOr .scrollbarSliderBg th.dim.fg) 2 160]
    out := out.push .unclip
  out := out ++ moved p.x foot (footOps (at_ foot) f sh)
  return out.push .unclip ++ listOps s F

/-- The caret of the text field that has the keys: the top left corner of a box of 18 points round
its line. `none` when no text field has them, and when the caret is scrolled out. -/
def caret? (s : State) (l : Layout := layout s) : Option (Nat × Nat) := do
  if !s.formHasKeys then none
  let F ← frame? s l
  let .at i k := F.form.focus | none
  let t ← F.form.textAt? (.at i k)
  let r ← F.sheet.body.get? (.text i k)
  let (x, w) := textRoom s F.form i k r
  let before := s.uiMetrics.widthPt textSize 400 (String.ofList (t.text.toList.take t.caret))
  if before < t.scroll || before > t.scroll + w then none
  let x := F.place.x + x + before - t.scroll
  let y := bodyTop F.form F.sheet F.place + r.y + (r.h - 18) / 2
  let c := bodyClip F.sheet F.place
  if x < 0 || y < 0 || !c.contains x.toNat y.toNat || !c.contains x.toNat (y.toNat + 17) then none
  return (x.toNat, y.toNat)

/-- The boxes of the form, for what must not cover it. -/
def boxes (s : State) (l : Layout := layout s) : Array PxRect :=
  match frame? s l with
  | none => #[]
  | some F => #[box F.place] ++ (listBox? F.form F.sheet F.place F.bottom).toArray

/-- The named targets of the form. -/
def targets (s : State) (l : Layout := layout s) : Array (String × PxRect) :=
  match frame? s l with
  | none => #[]
  | some F => F.hits.map fun (t, r) => (t.name F.form, r)

/-- The layer of the form in the hit map: its points stand for no cell of the grid. -/
def layer? (s : State) (l : Layout) : Option Layer := do
  let bs := boxes s l
  if bs.isEmpty then none
  return { surface := .form,
           answer := fun x y _ => if bs.any (·.contains x y) then .hit .offGrid else .pass }

/-- The pointer over the form: `some true` over its text, `some false` over the rest of it, `none`
outside. -/
def overText? (s : State) (x y : Nat) : Option Bool := do
  if s.form?.isNone then none
  let F ← frame? s
  let t ← F.hits.at? x y
  return t matches .text ..

end Ideil.UI.PxForm
