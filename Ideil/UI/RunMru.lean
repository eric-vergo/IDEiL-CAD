/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunCore

/-!
# Recently used commands in the palette

`State.commandMru` holds the keys (`Command.key`) of the commands that the user ran from the command
palette or the macOS menu bar. The newest comes first, with at most `mruMax` keys. The two choke
points call `recordThen`:

* the `.command` arm of `quickPickAccept`, in palette mode only (the Color Theme and language picks
  do not count);
* `menuCommand`.

Keys never count, because they go through neither choke point. Context-menu entries (mouse shortcuts
for keys) also do not count. IDEiL never records `Command.hidden` (`acceptPathPick`, `setLanguage`)
or `Command.noMru` commands (`clearCommandMru`, `palette`, `quit`).

The palette lists the MRU first (`QuickPick.commandItems gui mru`). Each MRU row has a `×`
(`PickAction.forgetMru key` → `forgetMruInPick`, and the pick stays open). The right-press menu of
the palette (`ContextMenu.forPalette`) offers `Clear recently used` (`Command.clearCommandMru`). On
an MRU row, it also offers `Forget "<title>"` (`MenuAction.forgetMru`). Both open the palette again.

Persistence: with `mruOn`, each change sends `AppJob.saveCommandMru keys`. The shell writes the list
synchronously to `~/.config/ideil-cad/commands` (`Ideil.Project.Config.saveCommands`).
`initialState` loads it (`Config.loadCommands`).
-/

namespace Ideil.UI

namespace State

/-- The largest number of recently used commands that IDEiL keeps. -/
def mruMax : Nat := 10

/-- The save job for the current list (none when the MRU is not persisted). -/
def mruSave (s : State) : Array Cmd :=
  if s.mruOn then #[.io (.saveCommandMru s.commandMru)] else #[]

/-- Puts `c` first in the recently used list (unless `Command.noMru`), with the save job. -/
def recordCommand (s : State) (c : Command) : State × Array Cmd :=
  if c.noMru || c.hidden then (s, #[]) else
  let k := c.key
  let mru := (#[k] ++ s.commandMru.filter (· != k)).extract 0 mruMax
  if mru == s.commandMru then (s, #[]) else
  let s := { s with commandMru := mru }
  (s, s.mruSave)

/-- A choke point: records `c` when `on`, then runs `k`. The save job of the record goes first. -/
def recordThen (s : State) (c : Command) (on : Bool) (k : State → State × Array Cmd) :
    State × Array Cmd :=
  let (s1, c1) := if on then s.recordCommand c else (s, #[])
  let (s2, c2) := k s1
  (s2, c1 ++ c2)

/-- Removes `key` from the recently used list, with the save job. -/
def forgetMruKey (s : State) (key : String) : State × Array Cmd :=
  if !s.commandMru.contains key then (s, #[]) else
  let s := { s with commandMru := s.commandMru.filter (· != key) }
  (s, s.mruSave)

/-- The `×` of an MRU row in the open palette `q`. This forgets `key`, and shows the list built
again. The pick stays open, with the query kept and the selection clamped. -/
def forgetMruInPick (s : State) (q : QuickPickState) (key : String) : State × Array Cmd :=
  let (s, cs) := s.forgetMruKey key
  let q' := { q with mru := s.commandMru }.refresh
  let sel := min q.sel (q'.filtered.size - 1)
  ({ s with overlay := some (.quickPick { q' with sel, scroll := min q.scroll sel }) }, cs)

/-- `MenuAction.forgetMru key` (the right-press menu of the palette): forgets the key, and opens the
palette again. -/
def forgetMruReopen (s : State) (key : String) : State × Array Cmd :=
  let (s, cs) := s.forgetMruKey key
  (s.openQuickPick .commands, cs)

/-- `Palette: Clear Recently Used`: empties the list, and opens the palette again to show it. -/
def clearCommandMru (s : State) : State × Array Cmd :=
  let s := { s with commandMru := #[], message := "Recently used commands cleared" }
  (s.openQuickPick .commands, if s.mruOn then #[.io (.saveCommandMru #[])] else #[])

/-- Loads the persisted list at start-up. `on` means that the commands file is in use. -/
def withCommandMru (s : State) (on : Bool) (keys : Array String) : State :=
  { s with mruOn := on, commandMru := keys.extract 0 mruMax }

end State

namespace RunMru

/-- The command handler (`Command.handlers`). -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .clearCommandMru => some s.clearCommandMru
  | _ => none

end RunMru

end Ideil.UI
