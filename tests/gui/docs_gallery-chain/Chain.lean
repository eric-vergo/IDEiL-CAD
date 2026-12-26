/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- A round link: a tube of radius 1 about a circle of radius 4. -/
def link : Res Solid := feature do return ring (vec 0 0 0) (vec 0 0 1) 4 1

/-- The next link, through the first. -/
def nextLink : Res Solid := feature do return ring (vec 4 0 0) (vec 0 1 0) 4 1

/-- Both links in one picture, as two bodies. The theorem is about `link` and `nextLink`. -/
def chain : Res Bodies := feature do (← link).withBody (← nextLink)

#cad chain
