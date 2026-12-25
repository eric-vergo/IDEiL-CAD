import CadView

/-! A cube of side 6, cut into 27 bodies by six planes. -/

open LeanKernel Solid

def cube : Res Solid := feature do return block (vec (-3) (-3) (-3)) (vec 3 3 3)
def x1 : Res Bodies := feature do (← cube).split (halfSpace (vec 1 0 0) (-1))
def x2 : Res Bodies := feature do (← x1).split (halfSpace (vec 1 0 0) 1)
def y1 : Res Bodies := feature do (← x2).split (halfSpace (vec 0 1 0) (-1))
def y2 : Res Bodies := feature do (← y1).split (halfSpace (vec 0 1 0) 1)
def z1 : Res Bodies := feature do (← y2).split (halfSpace (vec 0 0 1) (-1))
def cubies : Res Bodies := feature do (← z1).split (halfSpace (vec 0 0 1) 1)

#cad cubies
