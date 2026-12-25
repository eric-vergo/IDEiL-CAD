import CadView

/-! A ball with three pairs of bores: its triangles within 0.005 mm take minutes. -/

open LeanKernel Solid

def ball : Res Solid := feature do return Solid.ball (vec 0 0 0) 15

def core : Res Solid := feature do
  return (((← ball) \ cylinder (vec 3 0 0) (vec 20 0 0) 2) \ cylinder (vec 0 3 0) (vec 0 20 0) 2) \
    cylinder (vec 0 0 3) (vec 0 0 20) 2

#cad core
