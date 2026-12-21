/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/

/-!
# Multi-axis controller input

A slot identifies a connected device until its removal. Start and stop delimit a session.
-/

namespace IdeilGui.Ndof

/-- Messages from one poll, in order. -/
inductive Input where
  /-- The device in this slot, its open result, its name and its report descriptor. -/
  | device (slot code : Nat) (name : String) (descriptor : ByteArray)
  /-- Microseconds on a monotonic clock, report number and bytes as received. -/
  | report (slot micros id : Nat) (bytes : ByteArray)
  /-- The slot is free. -/
  | removed (slot : Nat)
  /-- A gap in delivery. Clear displacements and buttons. -/
  | loss (dropped truncated : Nat)
  deriving Inhabited

/-- Use the first and last open CAD tabs and the configuration switch to control the reader. -/
inductive Action where
  /-- Do nothing. -/
  | idle
  /-- Start a session and poll. -/
  | start
  /-- Poll the current session. -/
  | poll
  /-- End the session. -/
  | stop
  deriving BEq, Repr

/-- Decide what to do on this frame. The `spaceMouse` switch defaults to on. -/
def action (running cadViewOpen : Bool) (spaceMouse : Option Bool) : Action :=
  if cadViewOpen && spaceMouse.getD true then
    if running then .poll else .start
  else if running then .stop else .idle

end IdeilGui.Ndof
