/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
Parts with copies: which of them keep the label "exact, not proved", and which uses of the same
functions do not.
-/
set_option cad.timeout 600000 -- so that no message depends on how long leancad takes

open LeanKernel Solid

def plate : Solid := block (vec (-8) (-8) 0) (vec 8 8 1)
def drill : Solid := cylinder (vec 5 0 (-1)) (vec 5 0 2) (1 / 2)

/-- Eight holes round an axis, whose angles have square roots for their cosines and sines. -/
def bolts : Res Solid := feature do plate.cutAround drill .z 8

#cad bolts

/-- Seven holes: each angle but the first is rounded, and the marks of the copies say so. -/
def seven : Res Solid := feature do plate.cutAround drill .z 7

#cad seven

def row : Res Solid := feature do plate.cutAlong drill (vec 0 1 0) 2 3

#cad row

def pegs : Res Bodies := feature do (block (vec 5 0 0) (vec 6 1 1)).apartAround .z 4

#cad pegs

def loosePegs : Res Bodies := feature do (block (vec 5 0 0) (vec 6 1 1)).apartAround .z 7

#cad loosePegs

set_option cad.bounds false

/-- Two linked rings: that they do not overlap is decided in floating point. -/
def rings : Res Bodies := feature do
  (ring (vec 1 0 0) (vec 0 0 1) 2 (1 / 2)).apartAround ⟨vec 0 0 0, vec 0 1 1⟩ 2

#cad rings

def pair : Res Bodies := feature do
  (block (vec 1 0 0) (vec 2 1 1)).mirroredApart ⟨vec 0 0 0, vec 0 1 0, vec 0 0 1, vec 1 0 0⟩

#cad pair

/-- The places of seven copies, taken without their marks. -/
def unmarked : Res Solid := do
  let l ← (Pattern.around .z 7).copies
  return cuts plate (← l.mapM fun c => drill.placed c.o c.i c.j c.k)

#cad unmarked

/-- The same with a mark that the file writes itself. -/
def remarked : Res Solid := do
  let l ← (Pattern.around .z 7).copiesBut []
  return cuts plate (← l.mapM fun c => Copy.place { c with mark := .exact } drill)

#cad remarked

/-- An angle of the file, rounded before the pattern takes it. -/
def slanted : Res Solid := feature do
  plate.cutAround drill ⟨vec 0 0 0, vec (degrees 40).1 0 (degrees 40).2⟩ 4

#cad slanted

/-- A function of the file under leancad's name. -/
def Mine.Solid.cutCopies (s tool : Solid) : Res Solid := do
  return cuts s (← (← (Pattern.around .z 7).copiesBut []).mapM (·.place tool))

#cad Mine.Solid.cutCopies plate drill

/-! A mark that a file loses: the numbers of rounded copies in a recipe that says it is exact. -/

/-- The seven holes without their notes. -/
def bared : Res Solid := do return (← seven).bare

#cad bared

/-- The notes taken off by the file. -/
def strip : Solid → Solid
  | .note _ s => strip s
  | .union a b => .union (strip a) (strip b)
  | .inter a b => .inter (strip a) (strip b)
  | .diff a b => .diff (strip a) (strip b)
  | s => s

def stripped : Res Solid := do return strip (← seven)

#cad stripped

def ringOfPegs : Res Solid := feature do (block (vec 5 0 0) (vec 6 1 1)).copiedAround .z 7

/-- A stock block as large as the seven pegs. -/
def stock : Res Solid := do
  let some b := (← ringOfPegs).extent | refuse .invalid "no box"
  return block (vec (.ofRat b.lo.1) (.ofRat b.lo.2.1) (.ofRat b.lo.2.2))
    (vec (.ofRat b.hi.1) (.ofRat b.hi.2.1) (.ofRat b.hi.2.2))

#cad stock

/-- A cylinder from a surface of one of the holes. -/
def again : Res Solid := do
  let l := (← seven).surfsOf.filterMap fun s => match s with
    | .cyl c a r => some (c, a, r)
    | _ => none
  let some (c, _, r) := l.getLast? | refuse .invalid "no cylinder"
  return cylinder (vec c.x c.y 0) (vec c.x c.y 1) (r + c.x * c.x)

#cad again

/-- Bodies apart, without their notes. -/
def bareBodies : Res Bodies := do return ⟨(← loosePegs).list.map fun x => .of x.name x.solid.bare⟩

#cad bareBodies

/-- A mark that the file raises. -/
def raised : Res Solid := do return (← seven).renoted fun n => { n with mark := .exact }

#cad raised

/-- Eight holes, whose angles are exact, and a block as large as they reach: the copies are exact,
and the scan cannot tell that nothing was lost on the way. -/
def aroundOne : Res Solid := do
  let some b := (← bolts).extent | refuse .invalid "no box"
  return block (vec 0 0 0) (vec 1 1 (.ofRat b.hi.2.2))

#cad aroundOne
