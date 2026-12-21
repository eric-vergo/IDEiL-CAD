/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/

/-!
# State of a multi-axis controller

Displacements are device readings. Each report replaces only the controls it describes.
-/

namespace Ideil.UI.Ndof

/-- Whether the reader can receive input. -/
inductive Status where
  /-- No device. -/
  | absent
  /-- The device is open for input. -/
  | ready
  /-- Another program has exclusive use. -/
  | held
  /-- The system refused the open. -/
  | denied
  /-- The descriptor cannot be read. -/
  | unsupported
  deriving BEq, Repr, Inhabited

/-- Text for the information line of a CAD view. No message without a device. -/
def Status.text : Status → String
  | .absent => ""
  | .ready => "SpaceMouse connected"
  | .held =>
    "The 3Dconnexion driver is using the SpaceMouse. Quit 3DconnexionHelper to use it here."
  | .denied => "macOS refused access to the SpaceMouse."
  | .unsupported => "Cannot read the SpaceMouse report layout."

/-- Current displacements, held button numbers and the time of the last accepted report. -/
structure Reading where
  /-- Device name. -/
  name : String := ""
  /-- Connection status. -/
  status : Status := .absent
  /-- Translation X, Y, Z and rotation X, Y, Z, in descriptor units. -/
  axes : Array Int := Array.replicate 6 0
  /-- HID button usage numbers, starting at one. -/
  buttons : Array Nat := #[]
  /-- Monotonic microseconds. Replay uses the start of the recording as its origin. -/
  micros : Option Nat := none
  deriving Inhabited, BEq

end Ideil.UI.Ndof
