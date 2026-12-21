/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import IdeilGui.Ndof.Reader

/-!
# The multi-axis reader of the native backend

The product links the HID reader. In test builds the same call returns no bytes.
-/

namespace IdeilGui.Ndof

/-- Start (1), stop (2) or poll (0) on the main thread. Only a poll returns data. -/
@[extern "ideil_gui_ndof"] opaque native (op : UInt8) : IO ByteArray

end IdeilGui.Ndof
