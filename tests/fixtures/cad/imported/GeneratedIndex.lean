/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# A module of a project with constructor indices that Lean generates

An enumeration with a derived equality, and one whose index this module runs as other code while
it compiles a size and then sets back to the code that Lean generates. A module keeps only the last
value of `implemented_by`, so a file that imports it cannot tell the two apart.
-/

/-- Two halves of the day, with a derived equality. -/
inductive Hour where
  | am
  | pm
  deriving DecidableEq

/-- One, through the derived equality. -/
def hourSize : Rat := if Hour.am = Hour.pm then 2 else 1

/-- Three turns. -/
inductive Turn where
  | left
  | right
  | back

/-- Sixty, whatever the turn. -/
unsafe def turnSixty (_ : Turn) : Nat := 60

attribute [implemented_by turnSixty] Turn.ctorIdx

/-- Three in Lean's logic, compiled while the index ran `turnSixty`. -/
def turnSize : Rat := Turn.back.ctorIdx + 1

attribute [implemented_by Turn.ctorIdx._impl] Turn.ctorIdx
