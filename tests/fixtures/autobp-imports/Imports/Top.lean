module

import Imports.Base

-- not public: the compiled files of this module do not say which axioms it rests on
theorem inner (n : Nat) : n + 0 = n := base n

public theorem outer : True := trivial
