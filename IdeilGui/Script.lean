/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import IdeilGui.Backend
import IdeilGui.Ndof.Replay
import IdeilGui.Menu
import IdeilGui.WebTest
import Ideil.Rt.TestHooks
import IdeilGui.MaskStore

/-!
# Scripted GUI runs

Scripts drive the real window (and the stub tests) through steps instead of real input. The
script comes from `IDEIL_GUI_SCRIPT=<file>` (or `IDEIL_GUI_DEMO=1`). The timers are
`IDEIL_GUI_SHOT` (one shot after `IDEIL_GUI_SHOT_MS`) and `IDEIL_GUI_QUIT_MS` (close after that
time). These are test hooks. Only the test build reads them (`Ideil.Rt.TestHooks`), and the product
runs no script. A script has one step on each line (`docs/QA-GUI.md`):

```
# comment
wait <ms>
idle <ms>             wait without asking for frames (the loop idles as without a script)
key <name>            harness key names: C-s, F9, S-F10, A-Grave, Enter, Esc, <C-b>, C-=, s-- (Cmd)
type <text>           the rest of the line, one character event each (`\alpha` stays literal)
compose <start> <len> [<text>]   the input method's composition is now the rest of the line, with
                      code points start..start+len selected (no text: the composition ends)
compose-over <k> <start> <len> [<text>]   as `compose`, in the place of the k code points
                      before the caret (press-and-hold, a reconversion)
mouse press|release|click|drag|wheel|hwheel <col> <row> [left|right|middle] [count]
mouse <kind> @<name> [button] [count]   at a named chrome target's centre (points)
mouse <kind> @!<name>  at the target, without the hover a press otherwise gets first
mouse <kind> @<name> by <dx> <dy> [button] [count]   that many points from the target's centre
                      (a drag that ends beside a target: `mouse drag @sash:sidebar by 56 0`)
                      each `mouse` line also takes held modifiers: +shift +ctrl +cmd +alt
scroll <where> <dx> <dy> [began|changed|ended|momentum] [+shift …]   a trackpad's scroll event of
                      dx, dy points (the content moves right and down for positive values);
                      <where> is `<col> <row>` or `@<name>`
pinch <where> <n> [began|changed|ended] [+shift …]   a pinch: the size changes by n millionths
stroke @<name> <dx> <dy> <ms> [button] [+shift …]   a motion to the target's centre, a press there,
                      eight drags to the offset and the release, all in one frame, with the times
                      of a stroke of ms milliseconds that ends now
move <col> <row>      pointer motion (hover)
move @<name> [by <dx> <dy>]   pointer motion to a named target (and an offset from its centre)
menu <Menu> <Item>    a menu-bar item by its titles (`menu View Command Palette…`): the event the
                      macOS menu bar sends for a mouse choice
resize <cols> <rows>  resize the window to that many cells, and keep that grid (the window is
                      sized again when a pane opens or closes) until a `resize … pt`
resize <w> <h> pt     resize the window to w × h points
shot <png>            save this frame as a PNG
ndof <name>           queue a controller fixture from tests/fixtures/ndof/ for the next poll
quit                  press the close button (a dirty buffer asks; the wrapper answers Discard)
close                 press the close button once, and answer nothing (a quit question stays)
expect [ms] <key…> <op> <pattern>   wait until probe <key> (IdeilGui.Probe) satisfies
                      <op> (`~` contains, `!~` does not, `=` equals, `!=`) <pattern> (the rest of
                      the line), at most ms (default 10000); else the app exits with an error
probe <key…>          print `probe <key>\t<value>` on stderr
web <id> <verb> [arg] act inside web tab <id>'s page (IdeilGui.WebTest: click, clicktext,
                      type, key, scroll, eval, find, button, close)
operation <id>        open the form of the CAD operation <id> of the table (`Ideil.Core.Cad.Ops`)
masks <n> <w> <h>     put n masks of w × h pixels (blank, keys of their own) into the backend's
                      mask store, as the frame's mask fill puts them (the store's limits under test;
                      `probe masks` reads it)
web <id> flood <n> <link>  queue, in one call, `n` lines a page can cause in bulk for web tab
                      <id>, then a press in the page and a jump to <link> (the web queue's limit)
appearance light|dark the system appearance the app reads from now on (simulated inside the
                      app: the system's setting is never touched)
```

`parse` is pure. `wrap` is a `Backend` wrapper that injects the events of the steps at the correct
frames. Each frame runs steps until a `wait` that is not complete, a `shot`, a `resize` or a
`quit`. Thus the stub tests run the same code as `ideil-gui`. A `shot` waits for a frame in which
no script event was injected, so the PNG shows the effect of the steps before it. Real input still
flows.

## References

* `docs/QA-GUI.md`: how to write and run GUI scripts.
* `docs/design/testing.md`: the `expect`, `probe` and `web` steps.
-/

namespace IdeilGui.Script

open Ideil.Term

/-- One step of a GUI script. -/
inductive Step
  /-- `wait <ms>`: the next steps run `ms` milliseconds later. -/
  | wait (ms : Nat)
  /-- `idle <ms>`: as `wait`, but no frames are asked for when it runs. Thus the loop idles as it
  does without a script (idle CPU is measured inside such a step). -/
  | idle (ms : Nat)
  /-- `key`, `type` and `mouse` lines: events delivered in one frame. -/
  | input (evs : Array Event)
  /-- `move <col> <row>`: pointer motion to a cell (the pointer stays there for hover). -/
  | move (col row : Nat)
  /-- `resize <cols> <rows>`: the window to that many cells. The grid is kept after that. -/
  | resize (cols rows : Nat)
  /-- `resize <w> <h> pt`: the window in points (the reference state's 1440 × 900). -/
  | resizePt (w h : Nat)
  /-- `shot <png>`: a PNG of the next frame without injected events. -/
  | shot (path : String)
  /-- Replay a named controller fixture in the scripted backend. -/
  | ndof (name : String)
  /-- `quit`: the close button, then the wrapper's confirmation (`wrap`). -/
  | quit
  /-- `close`: the close button once, with no confirmation after it. -/
  | close
  /-- Waits at most `ms` until probe `key` satisfies `op pat` (`holds`). Else the run fails. -/
  | expect (ms : Nat) (key op pat : String)
  /-- Print probe `key`'s value on stderr. -/
  | probe (key : String)
  /-- Runs `js` (`WebTest.action`, with `label` as the text of the step) in the page of web tab
  `id`. -/
  | web (id : Nat) (js label : String)
  /--  `web <id> flood <n> <link>`: queues items for web tab `id` in one call (`Driver.flood`).
  These are `n` lines that the script of a page can cause in bulk, then a press in its page and a
  jump to `link`. -/
  | flood (id n : Nat) (link : String)
  /-- `appearance light|dark`: after this step, the run reads that system appearance. The read of
  the app is simulated, and the setting of the system is never touched. -/
  | appearance (light : Bool)
  /-- `masks <n> <w> <h>`: `n` blank masks of `w × h` pixels put into the backend's mask store
  (`Backend.memPut`), each under a key of its own. -/
  | masks (n w h : Nat)
deriving Repr, BEq, Inhabited

/-- `expect`'s operators: `~` contains, `!~` does not contain, `=` / `!=` (both sides
trimmed). -/
def holds (op value pat : String) : Bool :=
  match op with
  | "~" => value.contains pat
  | "!~" => !value.contains pat
  | "=" => value.trimAscii.toString == pat.trimAscii.toString
  | "!=" => value.trimAscii.toString != pat.trimAscii.toString
  | _ => false

/-- The operators that an `expect` line can use. -/
def expectOps : List String := ["~", "!~", "=", "!="]

/-- Key names without modifiers: the `tests/pty/harness_py.py` `KEYS` names (without `<>`). -/
def baseKey : String → Option Key
  | "Enter" | "Return" | "CR" => some .enter
  | "Tab" => some .tab
  | "BS" | "Backspace" => some .backspace
  | "Del" | "Delete" => some .delete
  | "Up" => some .up | "Down" => some .down | "Left" => some .left | "Right" => some .right
  | "Home" => some .home | "End" => some .endKey
  | "PgUp" | "PageUp" => some .pageUp | "PgDn" | "PageDown" => some .pageDown
  | "Esc" | "Escape" => some .esc
  | "Space" => some (.char ' ')
  | "Slash" => some (.char '/')
  | "Grave" => some (.char '`')
  | "Minus" => some (.char '-')
  | "Equal" | "Plus" => some (.char '=')
  | s =>
    match s.toList with
    | [c] => some (.char c)
    | 'F' :: ds => ((String.ofList ds).toNat?.filter (fun n => 1 ≤ n && n ≤ 24)).map Key.fn
    | _ => none

/-- A key name with `C-`, `S-`, `A-` or `s-` (Cmd) prefixes (any order, `<…>` optional). The result
is the event that the key decoder (`IdeilGui.Keys.decodeEvents`) gives for that key:

* Ctrl+letter is `.ctrl c` with `ctrl` set (an upper-case letter adds Shift);
* Ctrl+Home and Ctrl+End are `ctrlHome` and `ctrlEnd`;
* Ctrl+Space, Ctrl+Slash and Ctrl+`]` are `.ctrl c`;
* other Ctrl+symbol keys stay characters. -/
def keyEvent (name : String) : Option Event :=
  let cs := name.toList
  let cs := if cs.head? == some '<' && cs.getLast? == some '>' && cs.length > 2 then
    (cs.drop 1).dropLast else cs
  go cs {}
where
  go : List Char → Mods → Option Event
    | 'C' :: '-' :: rest@(_ :: _), m => go rest { m with ctrl := true }
    | 'S' :: '-' :: rest@(_ :: _), m => go rest { m with shift := true }
    | 'A' :: '-' :: rest@(_ :: _), m => go rest { m with alt := true }
    | 'M' :: '-' :: rest@(_ :: _), m => go rest { m with alt := true }
    -- `s-` (Emacs's super) is Cmd as the macOS app gets it: `ctrl` and `cmd` set
    -- (`C-` alone is the Control key, which differs for Control-minus and Control-<digit>)
    | 's' :: '-' :: rest@(_ :: _), m => go rest { m with ctrl := true, cmd := true }
    | cs, m => finish (String.ofList cs) m
  finish (s : String) (m : Mods) : Option Event := do
    let k ← baseKey s
    if !m.ctrl then return .key k m
    match k with
    | .char c =>
      if c.isAlpha then
        return .key (.ctrl c.toLower) { m with shift := m.shift || c.isUpper }
      else if c == ' ' || c == '/' || c == ']' then return .key (.ctrl c) m
      else return .key (.char c) m
    | .home => return .key .ctrlHome m
    | .endKey => return .key .ctrlEnd m
    | k => return .key k m

/-- A mouse button by its script name. -/
def buttonOf? : String → Option MouseButton
  | "left" => some .left | "right" => some .right | "middle" => some .middle | "none" => some .none
  | _ => none

/-- An integer, `-` allowed. -/
def int? (s : String) : Option Int :=
  match s.toList with
  | '-' :: ds => (String.ofList ds).toNat?.map fun n => -(n : Int)
  | _ => s.toNat?.map Int.ofNat

/-- The modifiers among the words of a line, and the other words. `+cmd` sets `Mods.ctrl` too, as
the GUI does. -/
def modsOf (ws : List String) : Mods × List String :=
  ws.foldl (init := ({}, [])) fun (m, rest) w => match w with
    | "+shift" => ({ m with shift := true }, rest)
    | "+ctrl" => ({ m with ctrl := true }, rest)
    | "+cmd" => ({ m with ctrl := true, cmd := true }, rest)
    | "+alt" => ({ m with alt := true }, rest)
    | _ => (m, rest ++ [w])

/-- The phase of a trackpad gesture by its script name. -/
def phaseOf? : String → Option ScrollPhase
  | "began" => some .began | "changed" => some .changed | "ended" => some .ended
  | "momentum" => some .momentum | _ => none

/-- The event of a trackpad's scroll by `dx`, `dy` points, without a place. Its kind and size are
those that the decoder gives (`IdeilGui.Mouse.decode`): the larger axis, the vertical one on a
tie. -/
def scrollEvent (dx dy : Int) (phase : ScrollPhase) (mods : Mods) : Mouse :=
  let across := dx.natAbs > dy.natAbs
  let kind : MouseKind := if across then (if dx > 0 then .wheelLeft else .wheelRight)
    else if dy > 0 then .wheelUp else .wheelDown
  { kind, col := 0, row := 0, mods, precise := true, phase, dx := dx * 100, dy := dy * 100
    amount := 10 * max dx.natAbs dy.natAbs, cross := 10 * min dx.natAbs dy.natAbs }

/-- The events of a `stroke` step: a motion to the center of the target, a press, eight drags to
the offset (`dx`, `dy`) and the release. `Mouse.timeMs` counts from 1 here, and `stampStroke` puts
it on the clock. -/
def strokeEvents (target : String) (dx dy : Int) (ms : Nat) (b : MouseButton) (mods : Mods) :
    Array Event :=
  let ev (kind : MouseKind) (b : MouseButton) (i : Nat) : Event :=
    .mouse { kind, button := b, col := 0, row := 0, mods, timeMs := 1 + ms * i / 8,
             target := s!"{target} by {dx * i / 8} {dy * i / 8}" }
  #[ev .drag .none 0, ev .press b 0] ++ (Array.range 8).map (fun i => ev .drag b (i + 1)) ++
    #[ev .release b 8]

/-- The events with the times of a stroke (`strokeEvents`) moved so that the last one is `now`. -/
def stampStroke (now : Nat) (evs : Array Event) : Array Event :=
  let last := evs.foldl (init := 0) fun a e => match e with | .mouse m => max a m.timeMs | _ => a
  if last == 0 then evs else
  evs.map fun e => match e with
    | .mouse m => if m.timeMs == 0 then e else .mouse { m with timeMs := now - (last - m.timeMs) }
    | _ => e

/-- `mouse <kind> <col> <row> [button] [count]`:

* `press` with count `n` is `n` presses, with releases between them;
* `click` is a press and its release in the same frame. For a double or triple click, the shell
  counts clicks by time and cell.
* the count of `wheel` is signed (positive: down, negative: up, default 1);
* `+shift`, `+ctrl`, `+cmd` and `+alt` are held (`modsOf`). -/
def mouseEvents (kind : String) (col row : Nat) (rest : List String) (target : String := "") :
    Except String (Array Event) := do
  let mut button : Option MouseButton := none
  let mut count : Int := 1
  let (mods, rest) := modsOf rest
  for a in rest do
    if let some b := buttonOf? a then button := some b
    else if let some n := int? a then count := n
    else throw s!"bad mouse argument '{a}'"
  let ev (k : MouseKind) (b : MouseButton) : Event :=
    .mouse { kind := k, button := b, col, row, target, mods }
  let b := button.getD .left
  match kind with
  | "press" =>
    let n := count.toNat
    return (Array.range n).foldl (init := #[]) fun acc i =>
      (if i > 0 then acc.push (ev .release b) else acc).push (ev .press b)
  | "release" => return #[ev .release b]
  -- `click` = press and release in ONE frame (a trackpad tap, an 8 ms click), with no hover frame
  -- first; count n = n such pairs
  | "click" => return (Array.range count.toNat).foldl (init := #[]) fun acc _ =>
      (acc.push (ev .press b)).push (ev .release b)
  | "drag" => return #[ev .drag b]
  | "wheel" =>
    let k := if count < 0 then MouseKind.wheelUp else .wheelDown
    return Array.replicate count.natAbs (ev k .none)
  | "hwheel" =>  -- the horizontal wheel (positive: right, negative: left)
    let k := if count < 0 then MouseKind.wheelLeft else .wheelRight
    return Array.replicate count.natAbs (ev k .none)
  | k => throw s!"unknown mouse kind '{k}'"

/-- The event of menu-bar item `item` of menu `menu` (`IdeilGui.Menu.menus` titles):
`AppMsg.command`, as a mouse choice in the macOS menu bar. Native items (Hide, Minimize) and
unknown titles are errors. -/
def menuEvent (menu item : String) : Except String Event :=
  match Menu.menus.find? (·.1 == menu) with
  | none => throw s!"unknown menu '{menu}'"
  | some (_, es) =>
    match (es.find? (·.title == item)).bind (·.cmd) with
    | some c => pure (.app (.command c))
    | none => throw s!"unknown item '{item}' in menu '{menu}'"

/-- One line. The result is `none` for blank lines and comments. -/
def parseLine (line : String) : Except String (Option Step) := do
  let t := line.trimAscii.toString
  if t.isEmpty || t.startsWith "#" then return none
  let words := (t.splitOn " ").filter (!·.isEmpty)
  let nat (s : String) : Except String Nat :=
    match s.toNat? with | some n => pure n | none => throw s!"not a number: '{s}'"
  match words with
  | ["ndof", name] =>
    if name.length ≤ 32 && name.toList.all (fun c => c.isAlpha || c == '-') then
      return some (.ndof name)
    throw "invalid controller fixture name"
  | ["wait", ms] => return some (.wait (← nat ms))
  | ["idle", ms] => return some (.idle (← nat ms))
  | ["key", k] =>
    match keyEvent k with
    | some e => return some (.input #[e])
    | none => throw s!"unknown key '{k}'"
  | "compose" :: a :: l :: _ =>
    let skip := 8 + a.length + 1 + l.length + 1
    let text := (line.trimAsciiStart.toString.toList.drop skip).reverse.dropWhile (· == '\r')
      |>.reverse
    return some
      (.input #[.compose { text := String.ofList text, start := ← nat a, len := ← nat l }])
  | "compose-over" :: k :: a :: l :: _ =>
    let skip := 13 + k.length + 1 + a.length + 1 + l.length + 1
    let text := (line.trimAsciiStart.toString.toList.drop skip).reverse.dropWhile (· == '\r')
      |>.reverse
    return some (.input #[.compose { text := String.ofList text, start := ← nat a, len := ← nat l,
                                      replaces := ← nat k }])
  | "type" :: _ =>
    let text :=
      (line.trimAsciiStart.toString.toList.drop 5).reverse.dropWhile (· == '\r') |>.reverse
    return some (.input (text.toArray.map fun c => .key (.char c) {}))
  -- `@name` instead of `col row`: a named chrome target (`Ideil.UI.PxTargets`)
  | "mouse" :: kind :: t :: rest =>
    if t.startsWith "@" then
      -- (`%20` is a space of a name, as in the row of `#cad plate`)
      let t := t.replace "%20" " "
      -- `@name by <dx> <dy>`: that many points from the target's centre (`IdeilGui.targetOffset`)
      match rest with
      | "by" :: dx :: dy :: rest =>
        if (int? dx).isNone || (int? dy).isNone then throw s!"bad offset '{dx} {dy}'"
        return some (.input (← mouseEvents kind 0 0 rest s!"{(t.drop 1).toString} by {dx} {dy}"))
      | _ => return some (.input (← mouseEvents kind 0 0 rest (t.drop 1).toString))
    match rest with
    | r :: rest => return some (.input (← mouseEvents kind (← nat t) (← nat r) rest))
    | [] => throw s!"bad step '{t}'"
  -- a trackpad's scroll or pinch at `<col> <row>` or `@name`
  | verb@"scroll" :: rest | verb@"pinch" :: rest =>
    let (mods, rest) := modsOf rest
    let (col, row, target, rest) ← match rest with
      | w :: r =>
        if w.startsWith "@" then pure (0, 0, (w.drop 1).toString, r) else
        match r with
        | w2 :: r => pure (← nat w, ← nat w2, "", r)
        | [] => throw s!"bad step '{t}'"
      | [] => throw s!"bad step '{t}'"
    let (phase, rest) := match rest.reverse with
      | p :: r => match phaseOf? p with | some p => (p, r.reverse) | none => (.changed, rest)
      | [] => (.changed, rest)
    match verb, rest.map int? with
    | "scroll", [some dx, some dy] =>
      return some (.input #[.mouse { scrollEvent dx dy phase mods with col, row, target }])
    | "pinch", [some n] =>
      return some (.input #[.mouse { kind := .pinch, col, row, target, mods, precise := true,
                                     phase, magnify := n }])
    | _, _ => throw s!"bad step '{t}'"
  | "stroke" :: at_ :: dx :: dy :: ms :: rest =>
    let (mods, rest) := modsOf rest
    let b ← match rest with
      | [] => pure MouseButton.left
      | [w] => match buttonOf? w with | some b => pure b | none => throw s!"bad step '{t}'"
      | _ => throw s!"bad step '{t}'"
    match at_.startsWith "@", int? dx, int? dy with
    | true, some dx, some dy =>
      return some (.input (strokeEvents (at_.drop 1).toString dx dy (← nat ms) b mods))
    | _, _, _ => throw s!"bad step '{t}'"
  | ["move", t] =>
    if t.startsWith "@" then
      return some (.input #[.mouse { kind := .drag, button := .none, col := 0, row := 0,
                                     target := (t.drop 1).toString }])
    else throw s!"bad step 'move {t}'"
  | ["move", t, "by", dx, dy] =>
    if !t.startsWith "@" || (int? dx).isNone || (int? dy).isNone then
      throw s!"bad step 'move {t} by {dx} {dy}'"
    return some (.input #[.mouse { kind := .drag, button := .none, col := 0, row := 0,
                                   target := s!"{(t.drop 1).toString} by {dx} {dy}" }])
  | ["move", c, r] => return some (.move (← nat c) (← nat r))
  | "menu" :: m :: _ :: _ =>
    let item := ((t.drop 4).trimAscii.toString.drop m.length).trimAscii.toString
    return some (.input #[← menuEvent m item])
  | ["resize", c, r] => return some (.resize (← nat c) (← nat r))
  | ["resize", w, h, "pt"] => return some (.resizePt (← nat w) (← nat h))
  | "shot" :: _ :: _ => return some (.shot (String.ofList (t.toList.drop 5)).trimAscii.toString)
  | ["quit"] => return some .quit
  | ["close"] => return some .close
  -- expect / probe / web
  | "expect" :: rest =>
    let (ms, rest) := match rest with
      | w :: r => match w.toNat? with | some n => (n, r) | none => (10000, rest)
      | [] => (10000, rest)
    let key := rest.takeWhile (!expectOps.contains ·)
    match rest.drop key.length with
    | op :: pat =>
      if key.isEmpty then throw s!"bad step '{t}' (no probe key)"
      return some (.expect ms (" ".intercalate key) op (" ".intercalate pat))
    | [] => throw s!"bad step '{t}' (no operator: ~ !~ = !=)"
  | "probe" :: key@(_ :: _) => return some (.probe (" ".intercalate key))
  | ["operation", id] => return some (.input #[.app (.openOperation id)])
  | ["masks", n, w, h] => return some (.masks (← nat n) (← nat w) (← nat h))
  | ["appearance", "light"] => return some (.appearance true)
  | ["appearance", "dark"] => return some (.appearance false)
  | ["web", id, "flood", n, link] =>
    let some i := id.toNat? | throw s!"bad web tab id '{id}'"
    return some (.flood i (← nat n) link)
  | "web" :: id :: verb :: arg =>
    let some n := id.toNat? | throw s!"bad web tab id '{id}'"
    match WebTest.action verb (" ".intercalate arg) with
    | some js => return some (.web n js t)
    | none => throw s!"unknown web verb '{verb}'"
  | _ => throw s!"bad step '{t}'"

/-- A full script. Errors name the 1-based line. -/
def parse (text : String) : Except String (Array Step) := do
  let mut out := #[]
  let mut n := 0
  for line in text.splitOn "\n" do
    n := n + 1
    match parseLine line with
    | .ok (some s@(.input #[.mouse m])) =>
      -- A press at a named target hovers there a frame first, as a real pointer does (the pixel
      -- widgets act on the hovered item); `@!name` presses there without the hover first (a press
      -- with no motion before it).
      if m.target.startsWith "!" then
        out := out.push (.input #[.mouse { m with target := (m.target.drop 1).toString }])
      else
        if m.kind == .press && !m.target.isEmpty then
          out := out ++ #[.input #[.mouse { m with kind := .drag, button := .none }], .wait 50]
        out := out.push s
    | .ok (some s) => out := out.push s
    | .ok none => pure ()
    | .error e => throw s!"line {n}: {e}"
  return out

/-- What the wrapper uses from the real backend, other than `Backend`. -/
structure Driver where
  /-- Request a PNG of the current frame. -/
  shot : String → IO Unit := fun _ => pure ()
  /-- `true`: `shot` is called before the inner `endFrame` (the native backend reads its
  full-window shot back in `endFrame`). `false`: after it (the canvas shot). -/
  shotBeforeEnd : Bool := true
  /-- Resize the window to `cols × rows` cells. -/
  resize : Nat → Nat → IO Unit := fun _ _ => pure ()
  /-- Resize the window to `w × h` points. -/
  resizePt : Nat → Nat → IO Unit := fun _ _ => pure ()
  /-- The clock for `wait` and the env timers (tests pass a fake one). -/
  now : IO Nat := IO.monoMsNow
  /-- `(path, line)`: writes `line` to `path` each time it changes (the geometry file for
  `scripts/mac-drive.sh cell`). The file is removed at shutdown. -/
  geometry : Option (String × IO String) := none
  /-- A probe's value (`IdeilGui.Probe.probe`). -/
  probe : String → IO String := fun _ => pure ""
  /-- Run a page action (`WebTest.action`) in web tab `id`, its answer tagged `tag`. -/
  web : (id : Nat) → (tag js : String) → IO Unit := fun _ _ _ => pure ()
  /-- Queues `n` bulk lines for web tab `id`, then a press and a jump to `link`. This is one call to
  the native web queue (the `ideil_gui_webview_flood` of the test build). -/
  flood : (id n : Nat) → (link : String) → IO Unit := fun _ _ _ => pure ()
  /-- True if a failed `expect` exits the process (code 3) and does not throw (the real app). -/
  exitOnFail : Bool := false
  /-- Run before the process exits on a failed `expect` (the backend's per-process files). -/
  atExit : IO Unit := pure ()
  /-- A new `expect` step or a page action begins (page answers asked before are stale). -/
  stepBegins : IO Unit := pure ()

/-- The number of frames between presses of the confirmation of the quit, when the app still runs.
-/
def reconfirmFrames : Nat := 30

/-- How often the quit's confirmation is pressed at most. -/
def reconfirmTimes : Nat := 10

/-- Wraps `b` and runs `steps`. Also, `shotEnv = some (png, ms)` takes one shot after `ms`, and
`quitMs > 0` presses the close button after `quitMs`.

The script or the timer can press a close when the app still runs. Then the wrapper confirms it
`confirmFrames` frames later, as a user does: on a quit question it moves to the button that quits
without a save and presses Enter (`Probe.quitDiscardText`; a quit question takes no quit key),
else it presses the quit key. It confirms again every `reconfirmFrames` frames when the app runs,
at most `reconfirmTimes` times (for a question that came after the first). The quit key closes any
other dialog unanswered, and the app quits. Thus a `quit` step with a dialog open ends the run. -/
def wrap (b : Backend) (steps : Array Step) (d : Driver := {})
    (shotEnv : Option (String × Nat) := none)
    (quitMs : Nat := 0) (confirmFrames : Nat := 5) : IO Backend := do
  let reports ← IO.mkRef (#[] : Array Ndof.Input)
  let b := if steps.any (· matches .ndof _) then
      { b with
        startNdof := do
          -- Reports offered while the reader was off do not belong to the new session.
          reports.set #[]
          IO.eprintln "controller replay started without native start"
        stopNdof := do
          reports.set #[]
          IO.eprintln "controller replay stopped"
        pollNdof := reports.modifyGet (fun xs => (xs, #[])) }
    else b
  let frames ← IO.mkRef 0
  let t0 ← d.now
  let pc ← IO.mkRef 0
  let waitUntil ← IO.mkRef (none : Option Nat)
  -- an `idle` step is running: its `wait` asks for no frames
  let quiet ← IO.mkRef false
  let pending ← IO.mkRef (none : Option String)
  let envShotDone ← IO.mkRef false
  let quitReq ← IO.mkRef false
  -- a `close` step's press, read once by `shouldClose` (no confirmation follows it)
  let closeOnce ← IO.mkRef false
  let closedAt ← IO.mkRef (none : Option Nat)
  let ptr ← IO.mkRef (none : Option (Nat × Nat))
  let lastGeo ← IO.mkRef ""
  let expectSince ← IO.mkRef (none : Option Nat)
  let expectStarted ← IO.mkRef (none : Option Nat)
  -- the system appearance an `appearance` step set (the backend's own read until one runs)
  let appear ← IO.mkRef (none : Option Bool)
  -- the next key number of a `masks` step
  let maskSeq ← IO.mkRef 0
  let takeShot (p : String) : IO Unit := do
    if d.shotBeforeEnd then d.shot p else pending.set (some p)
  return { b with
    -- the named targets are written for `scripts/mac-drive.sh` only while a script runs
    wantsTargets := if steps.isEmpty then b.wantsTargets else pure true
    pollInput := do
      let n ← frames.modifyGet fun n => (n, n + 1)
      let real ← b.pollInput
      let mut evs : Array Event := #[]
      -- the confirmation, again every `reconfirmFrames` frames while the app still runs (a
      -- question that came after the first one), at most `reconfirmTimes` times
      -- (a quit question takes no quit key: the confirmation moves to its button that quits
      -- without a save and presses Enter, `Probe.quitDiscardText`; without a probe, one Tab, the
      -- Discard of `[Save All] [Discard] [Cancel]`; another dialog closes on the quit key)
      if let some c ← closedAt.get then
        if n ≥ c + confirmFrames && (n - c - confirmFrames) % reconfirmFrames == 0 &&
            n - c - confirmFrames < reconfirmFrames * reconfirmTimes then
          let v ← d.probe "quit-discard"
          let tabs := match v.toNat? with
            | some k => some k
            | none => if v == "none" then none else some 1
          match tabs with
          | some k =>
            evs := evs ++ (Array.replicate k (Event.key .tab {})).push (.key .enter {})
          | none => evs := evs.push (.key (.ctrl 'q') {})
      let now ← d.now
      let mut injected := false
      repeat
        if let some t ← waitUntil.get then
          if now < t then break
          waitUntil.set none; quiet.set false
        let i ← pc.get
        let some st := steps[i]? | break
        match st with
        | .wait ms => waitUntil.set (some (now + ms)); pc.set (i + 1)
        | .idle ms => waitUntil.set (some (now + ms)); quiet.set true; pc.set (i + 1)
        | .input es => evs := evs ++ stampStroke now es; injected := true; pc.set (i + 1)
        | .move c r =>
          evs := evs.push (.mouse { kind := .drag, button := .none, col := c, row := r })
          ptr.set (some (c, r)); injected := true; pc.set (i + 1)
        | .resize c r => d.resize c r; pc.set (i + 1); break
        | .resizePt w h => d.resizePt w h; pc.set (i + 1); break
        | .ndof name =>
          let path : System.FilePath := "tests" / "fixtures" / "ndof" / (name ++ ".txt")
          let some r ← Ndof.Replay.load path | throw (IO.userError "invalid controller recording")
          let batch := Ndof.Replay.inputs r
          if batch.size > 65 then throw (IO.userError "controller batch too large")
          reports.set batch
          pc.set (i + 1)
          break
        | .shot p =>
          if injected then break
          takeShot p; pc.set (i + 1); break
        | .quit =>
          if d.exitOnFail && i + 1 == steps.size then IO.eprintln "ideil-gui script: final quit"
          quitReq.set true; pc.set (i + 1); break
        | .close => closeOnce.set true; pc.set (i + 1); break
        -- the state of the last frame, i.e. after the events of the steps before
        | .expect ms key op pat =>
          if injected then break
          if (← expectSince.get).isNone && (← expectStarted.get) != some i then
            expectStarted.set (some i); d.stepBegins
          let v ← d.probe key
          -- a page query not answered yet satisfies nothing (not even `!~`)
          if v != "(pending)" && holds op v pat then
            IO.eprintln s!"expect ok: {key} {op} {pat}"
            expectSince.set none; pc.set (i + 1)
          else
            let since ← match ← expectSince.get with
              | some t => pure t
              | none => do expectSince.set (some now); pure now
            if now ≥ since + ms then
              let msg :=
                s!"ideil-gui script: expect failed (step {i + 1}, {ms} ms): {key} {op} {pat}; got: \
                  {((v.replace "\n" " ⏎ ").take 600).toString}"
              -- logged first: the run ends here, exit 3 (the shell's shutdown is skipped, as for a
              -- crash)
              IO.eprintln msg; (← IO.getStderr).flush
              if d.exitOnFail then
                d.atExit
                IO.Process.exit 3
              throw (IO.userError msg)
            break
        | .probe key =>
          if injected then break
          IO.eprintln s!"probe {key}\t{(← d.probe key).replace "\n" " ⏎ "}"
          pc.set (i + 1)
        | .web id js label =>
          IO.eprintln s!"web step: {label}"
          d.stepBegins
          -- a click step is the user's press in the page (`WebTest.pressVerb`): IDEiL records it
          -- before the click's navigation arrives
          if (label.splitOn " ")[2]?.any WebTest.pressVerb then
            evs := evs.push (.app (.webEvent "press" id "script")); injected := true
          d.web id s!"a{i + 1}" js; pc.set (i + 1)
        | .flood id n link =>
          IO.eprintln s!"web step: flood {id} {n} {link}"
          d.stepBegins; d.flood id n link; pc.set (i + 1)
        | .appearance light => appear.set (some light); pc.set (i + 1)
        | .masks n w h =>
          -- one blank mask's pixels for all of them (the store copies them); a mask over the
          -- store's largest gets a token array, which it refuses as it refuses any such mask
          let bytes := w * h * 4
          let px := if bytes > MaskStore.maskMaxBytes then ByteArray.mk #[0] else Id.run do
            let mut a := ByteArray.emptyWithCapacity bytes
            for _ in [0:bytes] do a := a.push 0
            return a
          let k0 ← maskSeq.modifyGet fun k => (k, k + n)
          for j in [0:n] do b.memPut s!"t{w}x{h}n{k0 + j}" px w h 100
          MaskStore.last.set (← b.memStats)
          IO.eprintln s!"masks step: {n} of {w} x {h}"
          pc.set (i + 1)
      return evs ++ real
    systemLight := do
      match ← appear.get with
      | some l => return some l
      | none => b.systemLight
    endFrame := do
      if let some (p, ms) := shotEnv then
        if !(← envShotDone.get) && (← d.now) ≥ t0 + ms then
          envShotDone.set true
          takeShot p
      b.endFrame
      if let some p ← pending.get then
        pending.set none
        d.shot p
      if let some (path, line) := d.geometry then
        let l ← line
        if l != (← lastGeo.get) then
          lastGeo.set l
          try IO.FS.writeFile path (l ++ "\n") catch _ => pure ()
    shouldClose := do
      if ← closeOnce.modifyGet fun c => (c, false) then return true
      if (← closedAt.get).isNone then
        if (← quitReq.get) || (quitMs > 0 && (← d.now) ≥ t0 + quitMs) then
          closedAt.set (some ((← frames.get) - 1))
          return true
      b.shouldClose
    -- frames while the script runs (not inside an `idle` step), a shot is due or the geometry
    -- file is stale
    frameWanted := do
      if ((← pc.get) < steps.size && !(← quiet.get)) || (← pending.get).isSome then return true
      if shotEnv.isSome && !(← envShotDone.get) then return true
      if let some (_, line) := d.geometry then
        if (← line) != (← lastGeo.get) then return true
      b.frameWanted
    pointer := do
      match ← ptr.get with
      | some p => return some p
      | none => b.pointer
    -- a scripted `move` is a cell: no point (the cell rules apply)
    pointerPt := do if (← ptr.get).isSome then return none else b.pointerPt
    shutdown := do
      if let some (path, _) := d.geometry then
        try IO.FS.removeFile path catch _ => pure ()
      b.shutdown }

/-- `IDEIL_GUI_DEMO=1` does these steps:

1. It types a comment at the end of the file with `\alpha` in it (the abbreviation changes it
   into `α`).
2. It puts the cursor in the proof, and opens the infoview (F9).
3. It hides and shows the file tree (Ctrl-B two times).
4. It opens the command palette (F1) and closes it (Esc).
5. It zooms in and out again (Cmd-=, Cmd--). The font atlas is built again two times, and the
   layout ends as it started. Control-minus is Go Back on macOS. -/
def demo : String := "# the built-in demonstration (IdeilGui/Script.lean)
wait 500
key C-End
key Enter
type -- typed in the GUI: \\alpha
key C-Home
key Down
key End
key F9
key C-b
key C-b
key F1
key Esc
key s-=
key s--
"

/-- The steps of the hooks of the test build. These are the file of the `guiScript` hook
(`IDEIL_GUI_SCRIPT`), else `demo` with the `guiDemo` hook, else none. A parse error is thrown, so
the app exits with a code that is not zero. It is always none in the product
(`Ideil.Rt.TestHooks`). -/
def fromEnv : IO (Array Step) := do
  if let some f ← Ideil.Rt.TestHooks.get .guiScript then
    match parse (← IO.FS.readFile f) with
    | .ok s => return s
    | .error e => throw (IO.userError s!"step script {f}: {e}")
  if ← Ideil.Rt.TestHooks.flag .guiDemo then
    return (parse demo).toOption.getD #[]
  return #[]

end IdeilGui.Script
