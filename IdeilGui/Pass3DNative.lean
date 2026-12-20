/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# The native calls of the 3D pass

The C functions behind `IdeilGui.Backend.pass3d` and `IdeilGui.Backend.pass3dReady` in the native
backend (`c/ideil_gui_pass3d.c`, which reads the commands and calls the drawing backend's 3D pass,
`c/ideil_r_3d.h`). They are in their own module, as the bindings of the caches are
(`IdeilGui.CacheNative`), so that the modules of the commands hold Lean code only.

## Main definitions

* `rlPass3d`: the commands carried out on the main thread, with their answer codes.
* `rlPass3dReady`: whether the pass can draw.
-/

namespace IdeilGui.Pass3DNative

/-- Carries out the 3D commands `cmds` (`IdeilGui.Pass3D.encode`) on the main thread, in order. The
result has one code for each command that the C side read (0 done, 1 refused, 2 unavailable); it
stops at a command that it cannot read. A draw is committed to the GPU before the call returns. -/
@[extern "ideil_gui_pass3d_run"] opaque rlPass3d (cmds : @& ByteArray) : IO (Array UInt32)

/-- True when the 3D pass can draw: a Metal device, and its shaders compiled (tried once, on the
main thread, at the first call of this or of `rlPass3d`; a failure is said once on stderr). -/
@[extern "ideil_gui_pass3d_ready"] opaque rlPass3dReady : IO Bool

end IdeilGui.Pass3DNative
