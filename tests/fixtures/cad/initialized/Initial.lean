/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# A module of a project with constants that an initialization sets

When a module imports this one, Lean runs the initializations and takes what they give as the
compiled values of the constants: two, where the value of `initDefSize` is one and `initSize` is
an opaque constant.
-/

/-- Two, as an initialization. -/
def initTwo : IO Rat := pure 2

/-- One as its value; two as its compiled value, which `initTwo` gives at import. -/
@[init initTwo] def initDefSize : Rat := 1

/-- An opaque constant that an initialization sets to two at import. -/
initialize initSize : Rat ← pure 2

/-- One as its value, through `initDefSize`; two as its compiled value. -/
def initThrough : Rat := initDefSize
