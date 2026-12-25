import CadView

/-! A block told to be in two parts, each with an exact volume. -/

open LeanKernel Solid

def low : Solid := halfSpace (vec 0 0 1) 2

def two : Bodies :=
  (Bodies.mk [.of "cube" (block (vec 0 0 0) (vec 4 4 4))]).splitAs low "told" ["cube"]

#cad two
