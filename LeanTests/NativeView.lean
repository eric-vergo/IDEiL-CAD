/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Wheel
import IdeilGui.Keys
import IdeilGui.Compose
import IdeilGui.Mouse
import IdeilGui.NativeView
import LeanTests.Support.Args
import LeanTests.Support.Check
import LeanTests.FontFiles
import LeanTests.LinkPace

/-!
# The native view, driven through AppKit (`ideil-native-test`)

The program opens the native window hidden (a background instance, `IDEIL_GUI_BACKGROUND=1`:
transparent, off every screen, the app never active),
posts real `NSEvent`s to it (`inject`), lets AppKit dispatch them to the view
(`NativeView.poll`), and checks the words that the view packed:

1. keys: a press of every key of the map gives its key number (GLFW's numbering); the modifiers
   give bits 24 to 27; a repeat gives a word only for a key that repeats; a modifier key gives a
   press when it goes down, also the right one while the left is held, and again after the focus
   went and came back; each word decodes (`Keys.decodeEvents`) to the event that the word's model
   states;
2. text: committed text gives its code points with bit 30, none with Control or Command, Return
   no text, none
   in AppKit's function-key range U+F700..U+F7FF, while the same block of every other plane is
   text (🟢 and 🟰 among them); marked
   text gives the composition's message, and a key, a click, a key with Command and the focus going
   commit it first (a commit keeps its text when Command is held, and text that an input method
   commits on Control-J, Control-M or Control-I goes in, also after the empty marked text, while
   an input method's text for a Control chord without marked text is not sent and is no refusal);
   text that the input method
   commits for a key that comes back as a command goes in before the key; a key that the input
   method takes without marked text (press-and-hold's accent menu: an arrow, Return or a digit
   that picks a letter) is withdrawn, and no key of the map that AppKit's text input gives back
   is; marked text over text
   before the caret leaves it on Escape and erases it at the commit; a replacement range from the
   second half of a surrogate pair takes the pair; a replacement range over text that the view
   added after Lean's last text erases nothing (Lean may have dropped that text), and Lean's text,
   also the same text, ends the view's additions; after Lean's text with a count that says the
   editor dropped some of the view's text messages, no range is taken, also for marked text, until a
   commit without a range (an empty commit is not one), also when Lean's text is the end of the copy
   (64 of the dropped letter before the caret); a click, and Lean's count after a caret move by
   other input, stop ranges the same way, also with 64 code points before both carets; Lean's text
   with a count that says the editor took every message is the truth, also when it is unlike the
   copy; the view adds text at the end of
   its copy of the text before the caret and moves its start only at a break, and the copy holds
   at most 512 UTF-16 units; the grave dead key and E compose `è` in AppKit's text input (on a US
   or ABC layout; on another the composed text is posted), which gives the toggle and a plain `e`
   (`Keys.undoDeadGrave`); a commit is one edit: 🟢 over the `A` before the caret gives the erase
   and 🟢, an empty commit over it sends the erase alone, a commit of which no code point reaches
   Lean (a function key's, a lone surrogate) erases nothing and is a refusal (no key's own text
   is), text with a filtered code point keeps the next range, a long commit of a taken key keeps
   its order after the taken word (with an erase, after a composition's end), a commit without room
   in the queue or the hold is refused whole, and a composition's end and the taken word still go
   through (an end fills the queue's last 3 words, also through a key's hold); the empty marked
   text over a range is that plain end and erases nothing; outside a key event a line break (LF,
   CR, CR LF as one) or a tab in committed text gives the text word of U+000A or U+0009 in its
   place, which decodes to a typed break or tab, with no refusal, while U+2028 and U+2029 stay
   text, and inside a key event, and in a paste, nothing changes; a break counts as one of the
   view's text messages, so after Lean's text that took it a range over the text after it erases,
   and when Lean did not take it no range does; committed text outside a key event has no
   modifier, also after a modifier press whose release went to another app;
3. pointer: the records of `IdeilGui.Mouse` keep the order of the system, each place and time of a
   stroke that fits into one poll, the phases and signed distances of a trackpad scroll, a pinch,
   and every press and release when the queue is full;
   mouse: presses and releases of the three buttons, drags, motion and both wheels give the words
   of `IdeilGui.Mouse` in canvas pixels, and `Mouse.decode` reads them back;
4. the window: its size in device pixels after a resize, the minimum size, the focus, a close
   request, and a subview over the view that takes its own clicks, as a web view's host does;
5. the arrival stamps: the uptime clock of AppKit's event times turns into the trace clock within
   1 µs; each event's time lies between its post and the poll that drained it; the time from
   arrival to the poll is printed (`docs/measurements/native-view.md`);
6. images: ImageIO's decoder gives, for each test image of the repository, the size and the
   fingerprint of the RGBA bytes that stb_image (the decoder IDEiL's images were checked against)
   gives for it; the JPEGs give their known mid-grey; it refuses an image whose header names more
   pixels than its cap (`IDEIL_R_MAX_PIXELS`);
7. the focus: from before the window opens and after each check, the program's app has never
   become the active or the frontmost app (`activations`); the first time it has, the run fails
   with a line that names the focus steal, so a key typed in another app that reached the hidden
   window is not taken for a defect of the view. The watch cannot see a time in front that ended
   before it started (at the process start, before Lean's `main`). The program also prints the
   count of AppKit's own front requests that the background instance dropped (`frontAsks`), and
   `tests/gui/native_view.sh` fails the run when the system log shows a front request of its pid.
8. the display link's refreshes, driven without a link (`LeanTests/LinkPace.lean`): the pause,
   a frame's wait between a tick's decision to stop and its stop flag, the phase, the cap of a wait,
   the close;
9. the font files that stay open for the next glyph (`LeanTests/FontFiles.lean`): a font whose
   file changes is drawn from the new file.

It prints `FAIL: …` lines and a count, and exits with 1 on a failure. Run it from the checkout:
`.lake/build/bin/ideil-native-test --all`.
-/

namespace NativeViewTest

open Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Result count failIndented)

/-- Posts one test event to the hidden window (the lines of `c/ideil_native_inject.m`, a test
object). The result is `false` when the line is not known, or when the window is not the hidden
one. -/
@[extern "ideil_native_inject"] opaque inject (line : @& String) : IO Bool

/-- The document that the input method sees (`c/ideil_native_inject_doc.m`, a test object): its
text, its selected range and its marked range, as `text|location,length|location,length` (no marked
text: `-1,0`). -/
@[extern "ideil_native_test_doc"] opaque doc : IO String

/-- The times the program's app became the active or the frontmost app since the first call, plus
one when it is so now (`c/ideil_native_activewatch.m`, a test object); 0 while it stays behind. A
background instance never comes in front: when it does, keys typed in another app reach the hidden
window, and the key checks after it are no evidence about the view. -/
@[extern "ideil_native_test_activations"] opaque activations : IO UInt32

/-- The front requests of AppKit's own (the launch's, a window ordered in) that the background
instance dropped before they reached the window server (`c/ideil_gui_bg.m`, a test object). The
program prints the count: the requests that a hidden instance makes and never sends. -/
@[extern "ideil_gui_bg_drops"] opaque frontAsks : IO UInt32

/-- The count of the commits that the view refused since the program started
(`c/ideil_native_inject_doc.m`, a test object, reads it from `c/ideil_native_text.c`): text that
does not convert to UTF-32, non-empty text without Command of which no code point is kept, and a
commit for which the queue or the hold has no room. Each such commit beeps in the product. -/
@[extern "ideil_native_test_refused"] opaque refusals : IO UInt32

/-- Gives the view of the hidden window a pinch at a point from its top-left: the change of size,
AppKit's phase, Shift held or not (`c/ideil_native_inject_doc.m`, a test object). -/
@[extern "ideil_native_test_pinch"]
opaque pinch (x y size : Float) (phase : UInt32) (shift : Bool) : IO Unit

/-- Posts the lines, dispatches them, and returns the pointer records. -/
def recsOf (lines : List String) : IO (Array Mouse.Rec) := do
  for l in lines do
    unless ← inject l do throw (IO.userError s!"inject refused: {l}")
  NativeView.poll
  return Mouse.records (← NativeView.pointerWords)

/-- Posts the lines, dispatches them, and returns the key words and the mouse words. -/
def drive (lines : List String) : IO (Array UInt32 × Array UInt32) := do
  for l in lines do
    unless ← inject l do throw (IO.userError s!"inject refused: {l}")
  NativeView.poll
  return (← NativeView.keyWords, ← NativeView.mouseWords)

/-- Leaves the view with Lean's text `z` and no text that it added or that Lean dropped: a commit
without a range, then Lean's text that shows it. A check of a replacement range starts so, as the
user's press-and-hold starts with the held letter's commit. -/
def settle : IO Unit := discard <| drive ["before", "commit -1 0 z", "before z"]

/-- Commits the code points `cps` as an input method does (the view's `insertText:` without a
replacement range), 32 to a call, and returns the key words that the view packed. -/
def commitWords (cps : List Nat) : IO (Array UInt32) := do
  let lines := (List.range ((cps.length + 31) / 32)).map fun i =>
    "commit -1 0 " ++ String.ofList (((cps.drop (32 * i)).take 32).map Char.ofNat)
  return (← drive lines).1

/-- The words `a` are exactly `b`. -/
def same (a b : Array UInt32) : Bool := a == b

/-- The key words of `w` (the text words left out: the text that a key without characters brings
comes from the input source in use, and is checked with explicit characters below). -/
def keysOf (w : Array UInt32) : Array UInt32 := w.filter (· &&& 0x40000000 == 0)

/-- The modifier bits of a key word from the inject lines' bits (1 Shift, 2 Control, 4 Option,
8 Command). -/
def keyMods (m : Nat) : UInt32 :=
  (if m &&& 10 != 0 then 0x1000000 else 0) ||| (if m &&& 1 != 0 then 0x2000000 else 0) |||
    (if m &&& 4 != 0 then 0x4000000 else 0) ||| (if m &&& 8 != 0 then 0x8000000 else 0)

/-- The modifiers that `Keys.decodeEvents` gives for the inject lines' bits. -/
def evMods (m : Nat) : Mods :=
  { ctrl := m &&& 10 != 0, shift := m &&& 1 != 0, alt := m &&& 4 != 0, cmd := m &&& 8 != 0 }

/-- The checks of text that an input method commits inside a Control chord: the chord's own text
(no range, no text marked when the key came) is not sent and is no refusal; text that ends a
composition is sent, also when the input method first ends the composition with the empty marked
text. -/
def chordText (ck : String → Bool → String → IO Unit) : IO Unit := do
  let r0 ← refusals
  let (w, _) ← drive ["script a", "key 18 2 0"]
  let r1 ← refusals
  ck "text: a Control chord's own text from the input method is not sent, the key word alone"
    (same w #[49 ||| keyMods 2] && r1 == r0) s!"{w} {r1 - r0} refusals"
  -- an input method that ends the composition with the empty marked text and then commits, in the
  -- same Control-J: text was marked when the key came, so the commit is not the key's own text and
  -- goes in
  let (w, _) ← drive ["mark 3 0 abc", "script !a", "key 38 2 0"]
  let r2 ← refusals
  ck "marked text: text committed after the empty marked text during Control-J goes in"
    (same w #[0x80000003, 0x61, 0x62, 0x63, 3, 0, 0x80000000, 0, 0, 0x40000061, 74 ||| keyMods 2] &&
      r2 == r1) s!"{w} {r2 - r1} refusals"

/-- The key and text checks. -/
def keys (ck : String → Bool → String → IO Unit) : IO Unit := do
  let r0 ← refusals
  let mut withdrawn : Array Nat := #[]
  for (mac, g) in NativeKeys.table do
    let (w, _) ← drive [s!"key {mac} 0 0"]
    -- AppKit may keep the context-menu key (110) from `keyDown:` (its routing of that key depends
    -- on the app's activation state, which a hidden instance does not control): the view sees the
    -- key's own word or nothing, never another word
    let ok := same (keysOf w) #[g.toUInt32] || (mac == 110 && (keysOf w).isEmpty)
    -- (the mapping itself is pinned through the decoder, `LeanTests/NativeKeys.lean`)
    let name := s!"key: a hidden instance gives macOS {mac} the word of GLFW {g}"
    ck (if mac == 110 then name ++ " or nothing" else name) ok s!"{w}"
    if w.contains Compose.takenWord then withdrawn := withdrawn.push mac
  -- with each modifier too: AppKit gives a key with Shift back; a key with Command, Control or
  -- Option is never taken without marked text (AppKit gives Control-Q, Control-/ and
  -- Option-Backspace no answer)
  for m in [1, 4, 8, 2] do
    for (mac, _) in NativeKeys.table do
      let (w, _) ← drive [s!"key {mac} {m} 0"]
      if w.contains Compose.takenWord then withdrawn := withdrawn.push (1000 * m + mac)
  -- AppKit's own text input gives each key back as a command or as its text: none is withdrawn
  -- (a failure names the key code, plus 1000 times the modifier bits). Posted key events carry no
  -- characters: AppKit fills them from the current input source, so this checks whatever layout
  -- the test machine has (key 10 gives `§` on some).
  ck "key: no key of the map is withdrawn when the input method passes it on" withdrawn.isEmpty
    s!"{withdrawn}"
  for m in [1, 2, 4, 8, 3, 13] do
    let (w, _) ← drive [s!"key 123 {m} 0"]
    let want := 263 ||| keyMods m
    ck s!"key: Left with mods {m} packs its bits" (same w #[want]) s!"{w} ≠ {want}"
    let ev := Keys.decodeEvents w
    ck s!"key: Left with mods {m} decodes to its event"
      (ev == #[.key .left (evMods m)]) s!"{repr ev}"
  for (mac, g) in NativeKeys.table do
    let (w, _) ← drive [s!"key {mac} 0 1"]
    let want := if NativeKeys.repeats g then #[g.toUInt32] else #[]
    ck s!"key: a repeat of macOS {mac}" (same (keysOf w) want) s!"{w}"
  -- a key's own text that Lean does not take (F20's function-key code point, Control-W's
  -- control) belongs to the key, whose word acts: no key of the map, bare, with a modifier or
  -- repeated, gives a refusal (which would beep)
  let r1 ← refusals
  ck "key: no key of the map gives a refused commit" (r1 == r0) s!"{r1 - r0} refusals"
  let (w, _) ← drive ["flags 56 1", "flags 56 0", "flags 55 8", "flags 55 0"]
  ck "key: Shift and Command press as keys when they go down"
    (same w #[340 ||| keyMods 1, 343 ||| keyMods 8]) s!"{w}"
  let (w, _) ← drive ["flags 56 1", "flags 60 1", "flags 60 1", "flags 56 0"]
  ck "key: a right Shift goes down while the left is held"
    (same w #[340 ||| keyMods 1, 344 ||| keyMods 1]) s!"{w}"
  -- each its own poll: a `focus` line acts at once, a posted event when the poll dispatches it
  let (w1, _) ← drive ["flags 55 8"]
  let _ ← drive ["focus 0"]
  let _ ← drive ["focus 1"]
  let (w2, _) ← drive ["flags 55 8", "flags 55 0"]
  ck "key: after the focus went and came back, Command goes down again"
    (same (w1 ++ w2) #[343 ||| keyMods 8, 343 ||| keyMods 8]) s!"{w1} {w2}"
  let (w, _) ← drive ["keyup 0 0"]
  ck "key: a release gives no word" (w.isEmpty) s!"{w}"
  let (w, _) ← drive ["key 0 0 0 a", "key 0 1 0 A", "key 14 0 0 é"]
  ck "text: committed text gives its code points with bit 30"
    (same w #[65, 0x40000000 ||| 0x61, 65 ||| keyMods 1, 0x40000000 ||| 0x41 ||| keyMods 1,
      69, 0x40000000 ||| 0xE9]) s!"{w}"
  let ev := Keys.decodeEvents w
  ck "text: the words decode to the typed characters"
    ((ev.filterMap fun | .key (.char c) _ => some c | _ => none) == #['a', 'A', 'é'])
    s!"{repr ev}"
  let (w, _) ← drive ["key 0 8 0 a"]
  ck "text: no text with Command, the key word alone" (same w #[65 ||| keyMods 8]) s!"{w}"
  let (w, _) ← drive ["key 36 0 0 \r"]
  ck "text: Return is a key word, not text" (same w #[257]) s!"{w}"
  -- the Character Viewer inserts its symbol without a key event (a posted key event with such
  -- characters gets the layout's letter from AppKit, so the view's insertText: is called directly)
  let (w, _) ← drive ["commit -1 0 🟢🟰"]
  ck "text: 🟢 and 🟰 (U+1F7E2, U+1F7F0) inserted give their code points"
    (same w #[0x4001F7E2, 0x4001F7F0]) s!"{w}"
  -- AppKit's function-key code points are U+F700..U+F7FF only: the same low bits in another plane
  -- (U+1F7E2 🟢, U+1F7F0 🟰, the private use planes) are text
  for p in [0:17] do
    let block := (List.range 256).map (p * 0x10000 + 0xF700 + ·)
    let w ← commitWords block
    let want := if p == 0 then #[] else block.toArray.map (·.toUInt32 ||| 0x40000000)
    ck s!"text: the block U+{Nat.toDigits 16 (p * 0x10000 + 0xF700) |> String.ofList |>.toUpper} \
      {if p == 0 then "is AppKit's function keys: no text" else "is text"}" (same w want)
      s!"{w.size} words, first {w.toList.take 4}"
  let w ← commitWords [0xF6FF, 0xF800]
  ck "text: the code points beside AppKit's function keys are text"
    (same w #[0x4000F6FF, 0x4000F800]) s!"{w}"
  -- the dead key composes in AppKit's text input from the layout: on a US or ABC layout the E
  -- after Option-` brings `è`; on another layout the composed text is posted as it would come
  let us := ["com.apple.keylayout.US", "com.apple.keylayout.ABC"].contains (← NativeView.layout)
  unless us do
    IO.println s!"native view: layout {← NativeView.layout}: the grave dead key's è posted"
  let (w, _) ← drive ["key 50 4 0", if us then "key 14 0 0" else "key 14 0 0 è"]
  let (_, evs) := Keys.undoDeadGrave none 0 (Compose.decode w)
  -- the key and text words are as they are without an input method; the input method's messages
  -- among them (a pending dead key that AppKit shows as marked text) change no event but the
  -- composition's
  let plain := w.filter (· &&& Compose.msgBit == 0)
  ck "text: Option-` then E gives the toggle and a plain e"
    (same plain #[96 ||| keyMods 4, 69, 0x40000000 ||| 0xE8] &&
      evs.filter (!· matches .compose _) ==
        #[.key (.char '`') { alt := true }, .key (.char 'e') {}]) s!"{w} {repr evs}"
  -- marked text: the header, the code points, the selected part in code points (an emoji is two
  -- UTF-16 units), then its commit: the composition's end and the text
  let (w, _) ← drive ["mark 1 3 a😀b"]
  ck "marked text: the view's message"
    (same w #[0x80000003, 0x61, 0x1F600, 0x62, 1, 2] &&
      Compose.decode w == #[.compose { text := "a😀b", start := 1, len := 2 }]) s!"{w}"
  let (w, _) ← drive ["unmark"]
  ck "marked text: unmarkText commits it"
    (same w #[0x80000000, 0, 0, 0x40000061, 0x40000000 ||| 0x1F600, 0x40000062]) s!"{w}"
  let (w, _) ← drive ["mark 0 0 x", "key 0 0 0 a"]
  -- without an input method, AppKit commits the marked text before the key's text, and the key's
  -- word is withdrawn (it was pressed while text was marked): the withdrawal follows the key word,
  -- and the words the input method sent while it had the key come after it
  ck "marked text: a key while text is marked commits it, its word withdrawn"
    (same w #[0x80000001, 0x78, 0, 0, 65, Compose.takenWord, 0x80000000, 0, 0, 0x40000078,
        0x40000061] &&
      Compose.decode w == #[.key (.char 'x') {}, .key (.char 'a') {}, .compose {}]) s!"{w}"
  -- a click, a key with Command and the focus going commit the marked text first, as VS Code does
  let committed : Array UInt32 := #[0x80000001, 0x78, 0, 0, 0x80000000, 0, 0, 0x40000078]
  let (w, m) ← drive ["mark 0 0 x", "down 10 10 0 0", "up 10 10 0 0"]
  ck "marked text: a click commits it before the press"
    (same w committed && (Mouse.decode 1 1 m).any (·.kind == .press)) s!"{w} {m}"
  let (w, _) ← drive ["mark 0 0 x", "key 1 8 0 s"]
  ck "marked text: Command-S commits it first, the text kept, then the key acts"
    (same w (committed.push (83 ||| keyMods 8)) &&
      Compose.decode w == #[.key (.char 'x') {}, .key (.ctrl 's') (evMods 8), .compose {}])
    s!"{w}"
  -- an input method that commits the marked text during a Control chord (Kotoeri's Control-J,
  -- Control-M, Control-I): the committed text carries no Control, so Lean takes it; the chord's
  -- key word follows it (the input method sent a command back)
  for (mac, g, name) in [(38, 74, "J"), (46, 77, "M"), (34, 73, "I")] do
    let (w, _) ← drive ["mark 3 0 abc", "script a", s!"key {mac} 2 0"]
    ck s!"marked text: text committed during Control-{name} goes in, then the chord's key word"
      (same w #[0x80000003, 0x61, 0x62, 0x63, 3, 0, 0x80000000, 0, 0, 0x40000061,
          g ||| keyMods 2] &&
        (Compose.decode w).contains (.key (.char 'a') {})) s!"{w} {repr (Compose.decode w)}"
  -- a Control chord's own text is the chord's: its key word alone, no text word, no refusal
  let r2 ← refusals
  let (w, _) ← drive ["key 18 2 0 1"]
  let r3 ← refusals
  ck "text: no text with Control, the key word alone" (same w #[49 ||| keyMods 2] && r3 == r2)
    s!"{w} {r3 - r2} refusals"
  chordText ck
  let (w, _) ← drive ["mark 0 0 x", "focus 0"]
  let _ ← drive ["focus 1"]
  ck "marked text: the focus going commits it" (same w committed) s!"{w}"
  -- a dead key's accent, then Return: the input method commits the accent and sends insertNewline:
  -- back (driven on the view: AppKit gives posted events no dead key's commit); the accent goes in
  -- first, then the key acts
  let (w, _) ← drive ["before", "mark 1 0 ´", "script ´", "key 36 0 0"]
  ck "marked text: text committed for a key that comes back as a command goes in before it"
    (same w #[0x80000001, 0xB4, 1, 0, 0x80000000, 0, 0, 0x400000B4, 257] &&
      Compose.decode w == #[.key (.char '´') {}, .key .enter {}, .compose {}]) s!"{w}"
  -- press-and-hold's accent menu is open, no text is marked: the input method takes the keys. An
  -- arrow moves in the menu and sends nothing; Return or a digit picks a letter over the held
  -- letter. The key's word is withdrawn, so the editor neither moves its caret nor breaks the line
  -- before the erase
  settle
  let (w, _) ← drive ["before abe", "taken", "key 124 0 0"]
  ck "taken key: an arrow that the input method takes without marked text gives no event"
    (same w #[262, Compose.takenWord] && (Compose.decode w).isEmpty) s!"{w}"
  let (w, _) ← drive ["taken 1 é", "key 36 0 0 \r"]
  let d ← doc
  ck "taken key: Return that picks a letter gives the replacement and no line break"
    (same w #[257, Compose.takenWord, Compose.eraseWord 1, 0x400000E9] &&
      Compose.decode w == #[.replace 1, .key (.char 'é') {}] && d == "abé|3,0|-1,0") s!"{w} {d}"
  settle
  let (w, _) ← drive ["before abe", "taken 1 é", "key 18 0 0 1"]
  ck "taken key: a digit that picks a letter gives the replacement alone"
    (same w #[49, Compose.takenWord, Compose.eraseWord 1, 0x400000E9] &&
      Compose.decode w == #[.replace 1, .key (.char 'é') {}]) s!"{w}"
  -- marked text in the place of text before the caret (a reconversion, press-and-hold): the text
  -- stays until the commit, so Escape leaves it, and a commit erases it before its text
  settle
  let (w, _) ← drive ["before abe", "markover 1 e"]
  let d ← doc
  ck "marked text over the text before the caret: no erase, the header counts it"
    (same w #[0x80010001, 0x65, 1, 0] && d == "abe|3,0|2,1" &&
      Compose.decode w == #[.compose { text := "e", start := 1, replaces := 1 }]) s!"{w} {d}"
  let (w, _) ← drive ["key 53 0 0 \x1b"]
  let d ← doc
  ck "marked text over the text before the caret: Escape ends it, the text stays"
    (same w #[256, Compose.takenWord, 0x80000000, 0, 0] && Compose.decode w == #[.compose {}] &&
      d == "abe|3,0|-1,0") s!"{w} {d}"
  let (w, _) ← drive ["markover 1 e", "commit -1 0 é"]
  let d ← doc
  ck "marked text over the text before the caret: the commit erases it, then the text"
    (same w #[0x80010001, 0x65, 1, 0, 0x80000000, 0, 0, Compose.eraseWord 1, 0x400000E9] &&
      Compose.decode w == #[.replace 1, .key (.char 'é') {}, .compose {}] && d == "abé|3,0|-1,0")
    s!"{w} {d}"
  -- a replacement range that starts on the second half of a surrogate pair takes the pair
  settle
  let (w, _) ← drive ["before x😀", "commit 2 1 é"]
  let d ← doc
  ck "committed text: a range from the second half of a surrogate pair replaces the character"
    (same w #[Compose.eraseWord 1, 0x400000E9] && d == "xé|2,0|-1,0") s!"{w} {d}"
  -- a key that Lean drops (one that ends a chord unbound) still adds its text to the view's copy:
  -- until Lean sends its text, a replacement range over that text erases nothing; Lean's text
  -- with the count that says the editor dropped it gives the same, and Lean's text with the count
  -- that says the editor took it lets the range erase
  let (w, _) ← drive ["before ab", "commit -1 0 e", "commit 2 1 é"]
  ck "committed text: a range over text that the view added after Lean's last text erases nothing"
    (same w #[0x40000065, 0x400000E9]) s!"{w}"
  let (w, _) ← drive ["before ab", "commit -1 0 e", "took 0 ab", "commit 2 1 é"]
  let d ← doc
  ck "committed text: after Lean's text without the dropped key, the range erases nothing"
    (same w #[0x40000065, 0x400000E9] && d == "abé|3,0|-1,0") s!"{w} {d}"
  let (w, _) ← drive ["before ab", "commit -1 0 e", "before abe", "commit 2 1 é"]
  let d ← doc
  ck "committed text: after Lean's text that took the key's text, the range erases"
    (same w #[0x40000065, Compose.eraseWord 1, 0x400000E9] && d == "abé|3,0|-1,0") s!"{w} {d}"
  -- the count decides, not the text: Lean's text that differs from the copy, with the count that
  -- says the editor took every message and nothing else moved the caret, is the truth, and a range
  -- over it erases
  let (w, _) ← drive ["before ab", "commit -1 0 e", "before xy", "commit 1 1 é"]
  let d ← doc
  ck "committed text: Lean's text unlike the copy, all messages taken, lets the range erase"
    (same w #[0x40000065, Compose.eraseWord 1, 0x400000E9] && d == "xé|2,0|-1,0") s!"{w} {d}"
  -- a range that the input method took at one caret names other text at another: `e` held at the
  -- end of `abc` (the range of the `e`), then the caret put at the same column of `wxyz`, then `é`
  -- chosen. A press in the view refuses ranges at once; a caret move by other input reaches the
  -- view as Lean's count, one message not taken. Either way nothing is erased, until a plain commit
  -- (a posted click acts at the poll, the input method's lines at once: a click is its own drive)
  let click : IO (Array UInt32) := return (← drive ["down 10 10 0 0", "up 10 10 0 0"]).2
  let (w0, _) ← drive ["before abc", "commit -1 0 e", "before abce"]
  let m ← click
  let (w, _) ← drive ["before wxyz", "commit 3 1 é"]
  let w := w0 ++ w
  let d ← doc
  ck "committed text: after a click, a range taken at the old caret erases nothing"
    (same w #[0x40000065, 0x400000E9] && d == "wxyzé|5,0|-1,0" &&
      (Mouse.decode 1 1 m).any (·.kind == .press)) s!"{w} {d}"
  let (w, _) ← drive ["before abc", "commit -1 0 e", "before abce", "moved wxyz", "commit 3 1 é"]
  let d ← doc
  ck "committed text: after a caret move by other input, a range erases nothing"
    (same w #[0x40000065, 0x400000E9] && d == "wxyzé|5,0|-1,0") s!"{w} {d}"
  -- the same with 64 code points before both carets, where both copies are 64 long
  let p63 := String.ofList (List.replicate 63 'x')
  let y64 := String.ofList (List.replicate 64 'y')
  let (w0, _) ← drive [s!"before {p63}", "commit -1 0 e", s!"before {p63}e"]
  let _ ← click
  let (w, _) ← drive [s!"before {y64}", "commit 63 1 é"]
  let w := w0 ++ w
  let d ← doc
  ck "committed text: after a click, 64 code points before both carets: the range erases nothing"
    (same w #[0x40000065, 0x400000E9] && d == s!"{y64}é|65,0|-1,0") s!"{w} {d}"
  let (w, _) ← drive [s!"before {p63}", "commit -1 0 e", s!"before {p63}e", s!"moved {y64}",
    "commit 63 1 é"]
  let d ← doc
  ck "committed text: after a caret move, 64 code points before both carets: no erase"
    (same w #[0x40000065, 0x400000E9] && d == s!"{y64}é|65,0|-1,0") s!"{w} {d}"
  -- marked text after a click takes the place of nothing, and its commit erases nothing
  let (w0, _) ← drive ["before abc", "commit -1 0 e", "before abce"]
  let _ ← click
  let (w, _) ← drive ["before abce", "markover 1 e", "commit -1 0 é"]
  let w := w0 ++ w
  let d ← doc
  ck "marked text: after a click, it takes no text's place"
    (same w #[0x40000065, 0x80000001, 0x65, 1, 0, 0x80000000, 0, 0, 0x400000E9] &&
      d == "abceé|5,0|-1,0") s!"{w} {d}"
  -- a press-and-hold at the new caret starts with a plain commit, and its range erases
  let _ ← click
  let (w, _) ← drive ["before wxyz", "commit -1 0 e", "before wxyze", "commit 4 1 é"]
  let d ← doc
  ck "committed text: after a click, a plain commit lets the next range erase"
    (same w #[0x40000065, Compose.eraseWord 1, 0x400000E9] && d == "wxyzé|5,0|-1,0") s!"{w} {d}"
  -- Lean's text without the key's text (Lean dropped it) comes first: the input method may then ask
  -- for the range of the character before the caret, the `b`, which is real text; no range is
  -- taken, also for marked text, until a commit without a range
  let (w, _) ← drive ["before ab", "commit -1 0 e", "took 0 ab", "commit 1 1 é"]
  let d ← doc
  ck "committed text: after Lean's text that dropped the view's addition, a range erases nothing"
    (same w #[0x40000065, 0x400000E9] && d == "abé|3,0|-1,0") s!"{w} {d}"
  let (w, _) ← drive ["before ab", "commit -1 0 e", "took 0 ab", "markover 1 e", "commit -1 0 é"]
  let d ← doc
  ck "marked text: after Lean's text that dropped the view's addition, it takes no text's place"
    (same w #[0x40000065, 0x80000001, 0x65, 1, 0, 0x80000000, 0, 0, 0x400000E9] &&
      d == "abé|3,0|-1,0") s!"{w} {d}"
  let (w, _) ← drive ["before ab", "commit -1 0 e", "took 0 ab", "commit 1 1 é", "commit -1 0 x",
    "before abéx", "commit 3 1 y"]
  let d ← doc
  ck "committed text: after dropped text, a commit without a range lets the next range erase"
    (same w #[0x40000065, 0x400000E9, 0x40000078, Compose.eraseWord 1, 0x40000079] &&
      d == "abéy|4,0|-1,0") s!"{w} {d}"
  -- an empty commit is not a plain commit: after it no range is taken still
  let (w, _) ← drive ["before ab", "commit -1 0 e", "took 0 ab", "commit -1 0", "before ab",
    "commit 1 1 é"]
  let d ← doc
  ck "committed text: after dropped text, an empty commit leaves ranges refused"
    (same w #[0x40000065, 0x400000E9] && d == "abé|3,0|-1,0") s!"{w} {d}"
  -- the text cannot hide a drop: Lean's 64 code points before the caret are all the dropped
  -- letter, so its text is the end of the copy, but the count says the editor dropped one
  let a64 := String.ofList (List.replicate 64 'a')
  let (w, _) ← drive [s!"before {a64}", "commit -1 0 a", s!"took 0 {a64}", "commit 63 1 á"]
  let d ← doc
  ck "committed text: a dropped letter after 64 of it: the range erases nothing"
    (same w #[0x40000061, 0x400000E1] && d == s!"{a64}á|65,0|-1,0") s!"{w} {d}"
  -- the view counts an erase message too: a replacement (an erase message and its code point) and
  -- a dropped key in one step, the editor took two of the three messages
  let _ ← drive ["commit -1 0 z"]
  let (w, _) ← drive ["before ab", "commit 1 1 é", "commit -1 0 x", "took 2 aé", "commit 1 1 y"]
  let d ← doc
  ck "committed text: a replacement and a dropped key in one step: the next range erases nothing"
    (same w #[Compose.eraseWord 1, 0x400000E9, 0x40000078, 0x40000079] && d == "aéy|3,0|-1,0")
    s!"{w} {d}"
  let _ ← drive ["commit -1 0 z"]
  -- on a long line Lean sends the last 64 code points: Lean's text with the count that says the
  -- editor took the addition lets the range erase
  let x64 := String.ofList (List.replicate 64 'x')
  let x63 := String.ofList (List.replicate 63 'x')
  let (w, _) ← drive [s!"before {x64}", "commit -1 0 e", s!"before {x63}e", "commit 63 1 é"]
  ck "committed text: Lean's last 64 code points with the addition taken let the range erase"
    (same w #[0x40000065, Compose.eraseWord 1, 0x400000E9]) s!"{w}"
  -- the view's additions go at the end of its copy and never move its start (a range that the input
  -- method took keeps its place); the copy holds at most 512 UTF-16 units, a surrogate pair whole
  let xs := String.ofList (List.replicate 64 'x')
  let _ ← drive [s!"before {xs}", "commit -1 0 e"]
  let d ← doc
  ck "committed text: the view's addition does not move the start of its copy"
    (d == s!"{xs}e|65,0|-1,0") d
  let as := String.ofList (List.replicate 240 'a')
  let tail := String.ofList ('b' :: List.replicate 20 '😀')
  let (w, _) ← drive ["before", s!"commit -1 0 {as}", s!"commit -1 0 {as}", s!"commit -1 0 {tail}"]
  let d ← doc
  let kept := String.ofList (List.replicate 480 'a' ++ 'b' :: List.replicate 15 '😀')
  ck "committed text: the copy holds at most 512 UTF-16 units, a surrogate pair whole"
    (w.size == 501 && d == s!"{kept}|511,0|-1,0") s!"{w.size} {d.length}"

/-- The checks of the empty marked text over a replacement range: it ends the composition with the
plain end message and erases nothing. -/
def emptyMarked (ck : String → Bool → String → IO Unit) : IO Unit := do
  -- the empty marked text over a range ends the composition and erases nothing: its message is
  -- the plain end, which needs only its own 3 words in a full queue; without marked text it
  -- sends nothing
  settle
  let (w, _) ← drive ["before abe", "markover 1 e", "markover 1"]
  let d ← doc
  ck "marked text over the text before the caret: the empty marked text over it is the plain end"
    (same w #[0x80010001, 0x65, 1, 0, 0x80000000, 0, 0] &&
      (Compose.decode w).back? == some (.compose {}) && d == "abe|3,0|-1,0") s!"{w} {d}"
  settle
  let (w, _) ← drive ["before abe", "commit -1 0 b 65529", "before abe", "markover 1 e",
    "markover 1"]
  ck "marked text over the text before the caret: its empty end goes into the last 3 words"
    (w.size == 65536 && w.toList.drop 65529 == [0x80010001, 0x65, 1, 0, 0x80000000, 0, 0] &&
      (Compose.decode w).back? == some (.compose {}))
    s!"{w.size} words, last {w.toList.drop 65529}"
  settle
  let (w, _) ← drive ["before abe", "markover 1"]
  let d ← doc
  ck "marked text: the empty marked text over a range without a composition sends nothing"
    (w.isEmpty && d == "abe|3,0|-1,0") s!"{w} {d}"

/-- The checks of line breaks and tabs in committed text: outside a key event (dictation's "new
line", an input method) each reaches Lean as typed text, a text word of U+000A or U+0009 without
modifiers, in order with the text (CR, LF and CR LF each one break; U+2028 and U+2029 are text);
inside a key event they stay filtered, because the key's own word acts. A paste is a key with
Command and brings no committed text. A break is one of the view's text messages: after Lean's
text that took it, a range over the text after the break erases; when Lean did not take it, no
range erases until a plain commit. -/
def breaks (ck : String → Bool → String → IO Unit) : IO Unit := do
  settle
  let r0 ← refusals
  let (w, _) ← drive ["before", "commit -1 0 u:68,69,a,77"]
  let d ← doc
  ck "line break: committed text with a line feed gives a typed line break in its place"
    (same w #[0x40000068, 0x40000069, 0x4000000A, 0x40000077] &&
      Compose.decode w == #[.key (.char 'h') {}, .key (.char 'i') {}, .typedBreak,
        .key (.char 'w') {}] && d == "w|1,0|-1,0") s!"{w} {d}"
  let (w, _) ← drive ["commit -1 0 u:61,d,a,62", "commit -1 0 u:63,d,64"]
  ck "line break: CR LF is one break, CR alone is one break"
    (same w #[0x40000061, 0x4000000A, 0x40000062, 0x40000063, 0x4000000A, 0x40000064]) s!"{w}"
  let (w, _) ← drive ["commit -1 0 u:61,9,62", "commit -1 0 u:61,1,62"]
  ck "line break: a tab gives a typed tab; another control character is left out"
    (same w #[0x40000061, 0x40000009, 0x40000062, 0x40000061, 0x40000062] &&
      (Compose.decode w).toList.take 3 == [.key (.char 'a') {}, .typedTab, .key (.char 'b') {}])
    s!"{w}"
  let (w, _) ← drive ["commit -1 0 u:a"]
  ck "line break: a commit of a line feed alone gives one typed line break"
    (same w #[0x4000000A]) s!"{w}"
  let (w, _) ← drive ["commit -1 0 u:61,2028,62,2029"]
  ck "line break: U+2028 and U+2029 are text"
    (same w #[0x40000061, 0x40002028, 0x40000062, 0x40002029]) s!"{w}"
  ck "line break: breaks, tabs and text with a control character are no refusal"
    ((← refusals) == r0) s!"{(← refusals) - r0}"
  -- after a break the view's copy is the text after it, as its own addition: a range erases
  -- nothing until Lean's text (the editor's indentation is not known to the view)
  settle
  let (w0, _) ← drive ["before ab", "commit -1 0 u:63,a,64"]
  let d ← doc
  let (w, _) ← drive ["commit 0 1 é"]
  ck "line break: after a break, the copy is the text after it, and a range over it erases nothing"
    (same w0 #[0x40000063, 0x4000000A, 0x40000064] && d == "d|1,0|-1,0" && same w #[0x400000E9])
    s!"{w0} {d} {w}"
  -- Lean's text after the break, the editor having taken the three messages (`c`, the break,
  -- `d`) and indented the new line: a range over the `d` erases it
  settle
  discard <| drive ["before ab", "commit -1 0 u:63,a,64", "took 3 u:20,20,64"]
  let d ← doc
  let (w, _) ← drive ["commit 2 1 X"]
  ck "line break: after Lean's text that took the break, a range over the text after it erases"
    (d == "  d|3,0|-1,0" && same w #[Compose.eraseWord 1, 0x40000058]) s!"{d} {w}"
  -- the same, Lean having taken `c` and `d` but not the break: the break counts, so no range
  settle
  discard <| drive ["before ab", "commit -1 0 u:63,a,64", "took 2 u:20,20,64"]
  let (w, _) ← drive ["commit 2 1 X"]
  ck "line break: a break that Lean did not take stops ranges until a plain commit"
    (same w #[0x40000058]) s!"{w}"
  -- inside a key event the break is the key's: the input method's text keeps no break
  settle
  let (w, _) ← drive ["before abe", "taken 0 u:61,a,62", "key 18 0 0 1"]
  let d ← doc
  ck "line break: inside a key event a line feed in committed text is left out"
    (same w #[49, Compose.takenWord, 0x40000061, 0x40000062] && d == "abea\nb|6,0|-1,0")
    s!"{w} {d}"
  settle
  let r2 ← refusals
  let (w, _) ← drive ["before abe", "taken 0 u:a", "key 18 0 0 1"]
  ck "line break: inside a key event a line feed alone over a range is a refusal"
    (same w #[49, Compose.takenWord] && (← refusals) == r2 + 1) s!"{w}"
  settle
  let (w, _) ← drive ["script u:61,a", "key 36 0 0 \r"]
  ck "line break: a key's own text with a line feed gives the key's Return only"
    (same w #[0x40000061, 257]) s!"{w}"
  -- a paste is Command-V: its key word, and no committed text
  settle
  let r1 ← refusals
  let (w, _) ← drive ["key 9 8 0 v", "keyup 9 0"]
  ck "line break: a paste (Command-V) brings its key word and no text"
    (same w #[86 ||| keyMods 8] && (← refusals) == r1) s!"{w}"

/-- The checks of committed text outside a key event after a modifier key went down and its release
went to another app (Spotlight, the Character Viewer): the commit carries no modifier, so a stale
Command does not drop its text, a stale Control does not make the decoder drop it, and a stale
Shift does not make a dictated tab Shift-Tab. -/
def staleModifiers (ck : String → Bool → String → IO Unit) : IO Unit := do
  settle
  let r0 ← refusals
  let (w0, _) ← drive ["flags 55 8"]
  let (w, _) ← drive ["commit -1 0 abc"]
  ck "stale modifier: after a Command press, a commit outside a key event sends its text"
    (same w0 #[343 ||| keyMods 8] && same w #[0x40000061, 0x40000062, 0x40000063] &&
      (← refusals) == r0) s!"{w0} {w} refusals +{(← refusals) - r0}"
  discard <| drive ["flags 55 0"]
  settle
  let (w0, _) ← drive ["flags 59 2"]
  let (w, _) ← drive ["commit -1 0 abc"]
  ck "stale modifier: after a Control press, a commit outside a key event decodes to its text"
    (same w0 #[341 ||| keyMods 2] &&
      Compose.decode w == #[.key (.char 'a') {}, .key (.char 'b') {}, .key (.char 'c') {}] &&
      (← refusals) == r0) s!"{w0} {w} {repr (Compose.decode w)}"
  discard <| drive ["flags 59 0"]
  settle
  discard <| drive ["flags 55 8"]
  let (w, _) ← drive ["commit -1 0 u:61,a,62"]
  ck "stale modifier: after a Command press, a dictated line break is a plain typed break"
    (same w #[0x40000061, 0x4000000A, 0x40000062]) s!"{w}"
  discard <| drive ["flags 55 0"]
  settle
  discard <| drive ["flags 56 1"]
  let (w, _) ← drive ["commit -1 0 u:61,9,62"]
  ck "stale modifier: after a Shift press, a dictated tab is a plain typed tab"
    (same w #[0x40000061, 0x40000009, 0x40000062] &&
      Compose.decode w == #[.key (.char 'a') {}, .typedTab, .key (.char 'b') {}]) s!"{w}"
  discard <| drive ["flags 56 0"]

/-- The text words of the first `n` code points of `p` repeated (`p` of BMP characters, as the
inject lines' count repeats it by UTF-16 units). -/
def cycled (p : String) (n : Nat) : Array UInt32 :=
  let cs := p.toList.toArray
  (Array.range n).map fun i => cs[i % cs.size]!.toNat.toUInt32 ||| 0x40000000

/-- Where `a` and `b` first differ, for a failure's detail. -/
def firstDiff (a b : Array UInt32) : String :=
  match (List.range (max a.size b.size)).find? (fun i => a[i]? != b[i]?) with
  | some i => s!"{a.size} words, want {b.size}; at {i}: {a[i]?} want {b[i]?}"
  | none => "same"

/-- The checks that a commit is one edit: its erase message and its text reach Lean together, in
the order they came, or not at all. -/
def commits (ck : String → Bool → String → IO Unit) : IO Unit := do
  -- the text layer sends only the words that its count sized: text with Control over a range gives
  -- the erase alone (no code point of text with Control or Command is sent)
  let (w, _) ← drive ["text 1 2 ab"]
  ck "committed text: the text layer's message for text with Control over a range is its erase"
    (same w #[Compose.eraseWord 1]) s!"{w}"
  settle
  let (w, _) ← drive ["before A", "commit 0 1 🟢"]
  let d ← doc
  ck "committed text: 🟢 over the A before the caret gives the erase and 🟢"
    (same w #[Compose.eraseWord 1, 0x4001F7E2] &&
      Compose.decode w == #[.replace 1, .key (.char '🟢') {}] && d == "🟢|2,0|-1,0") s!"{w} {d}"
  -- a commit of which no code point reaches Lean erases nothing, and the view's copy keeps the A:
  -- AppKit's function key U+F702, and text with a lone surrogate (it has no UTF-32 form); each
  -- such commit is refused, which beeps in the product
  settle
  let r0 ← refusals
  let (w, _) ← drive ["before A", "commit 0 1 u:F702"]
  let d ← doc
  ck "committed text: a function key's code point over the A erases nothing"
    (w.isEmpty && d == "A|1,0|-1,0") s!"{w} {d}"
  settle
  let (w, _) ← drive ["before A", "commit 0 1 u:42,D83D", "commit -1 0 u:D83D"]
  let d ← doc
  ck "committed text: text with a lone surrogate queues nothing, with a range or without"
    (w.isEmpty && d == "A|1,0|-1,0") s!"{w} {d}"
  let r1 ← refusals
  ck "committed text: a function key's code point and two lone surrogates are three refusals"
    (r1 - r0 == 3) s!"{r1 - r0}"
  -- an empty commit over a range deletes, as in NSTextView: the erase goes alone, and is no
  -- refusal; an empty commit without a range sends nothing
  settle
  let (w, _) ← drive ["before A", "commit 0 1"]
  let d ← doc
  ck "committed text: an empty commit over the A before the caret sends the erase alone"
    (same w #[Compose.eraseWord 1] && Compose.decode w == #[.replace 1] && d == "|0,0|-1,0")
    s!"{w} {d}"
  settle
  let (w, _) ← drive ["before A", "commit -1 0"]
  let d ← doc
  ck "committed text: an empty commit without a range sends nothing"
    (w.isEmpty && d == "A|1,0|-1,0") s!"{w} {d}"
  ck "committed text: an empty commit is no refusal" ((← refusals) == r1) s!"{(← refusals) - r1}"
  -- the view counts what it sent: a commit of which a code point is filtered counts the code
  -- point that went, so Lean's count that the editor took it lets the next range erase
  settle
  let (w, _) ← drive ["before A", "commit -1 0 u:62,F702", "took 1 Ab", "commit 1 1 é"]
  let d ← doc
  ck "committed text: after text with a filtered code point, the next range erases"
    (same w #[0x40000062, Compose.eraseWord 1, 0x400000E9] && d == "Aé|2,0|-1,0") s!"{w} {d}"
  -- a key that the input method takes, and its long commit: the key word, the taken word, then
  -- the commit in its order, whether it has an erase or ends a composition
  let p := "一二三四五六七"
  for n in [16381, 16384, 16385, 20000] do
    settle
    let (w, _) ← drive ["before abe", s!"taken 0 {p} {n}", "key 18 0 0 1"]
    let want := #[49, Compose.takenWord] ++ cycled p n
    ck s!"taken key: a commit of {n} code points follows the taken word in order" (same w want)
      (firstDiff w want)
    settle
    let (w, _) ← drive ["before abe", s!"taken 1 {p} {n}", "key 18 0 0 1"]
    let want := #[49, Compose.takenWord, Compose.eraseWord 1] ++ cycled p n
    ck s!"taken key: an erase and {n} code points follow the taken word in order" (same w want)
      (firstDiff w want)
    settle
    let (w, _) ← drive ["before abe", "mark 0 0 x", s!"taken 1 {p} {n}", "key 18 0 0 1"]
    let want := #[0x80000001, 0x78, 0, 0, 49, Compose.takenWord, 0x80000000, 0, 0,
      Compose.eraseWord 1] ++ cycled p n
    ck s!"taken key: the composition's end, an erase and {n} code points keep their order"
      (same w want) (firstDiff w want)
  -- the queue holds 65536 words and keeps 3 of them for a composition's end: a commit that
  -- leaves them goes in whole, a longer one is refused whole (no erase, no part of its text, one
  -- refusal), and the next commit goes in
  settle
  let (w, _) ← drive ["before A", s!"commit 0 1 {p} 65532"]
  let want := #[Compose.eraseWord 1] ++ cycled p 65532
  ck "committed text: an erase and 65532 code points go in whole and in order"
    (same w want) (firstDiff w want)
  settle
  let r2 ← refusals
  let (w, _) ← drive ["before A", s!"commit 0 1 {p} 65533", "commit -1 0 b"]
  ck "committed text: an erase and 65533 code points are refused whole, the next text goes in"
    (same w #[0x40000062] && (← refusals) == r2 + 1) s!"{w.size} words, first {w.toList.take 3}"
  -- a taken key: the hold takes only what the queue can take at the release, with the taken
  -- word's place and a composition's end kept, so a message that the hold took always reaches
  -- Lean; the key is withdrawn and the composition's end goes through when the commit is refused
  settle
  let (w, _) ← drive ["before abe", s!"taken 0 {p} 65531", "key 18 0 0 1"]
  let want := #[49, Compose.takenWord] ++ cycled p 65531
  ck "taken key: a commit of 65531 code points fills the hold and goes in whole"
    (same w want) (firstDiff w want)
  settle
  let r3 ← refusals
  let (w, _) ← drive ["before abe", s!"taken 0 {p} 65532", "key 18 0 0 1"]
  ck "taken key: a commit of 65532 code points is refused whole, the key still withdrawn"
    (same w #[49, Compose.takenWord] && (← refusals) == r3 + 1)
    s!"{w.size} words, first {w.toList.take 3}"
  settle
  let (w, _) ← drive ["before abe", "mark 0 0 x", s!"taken 1 {p} 65523", "key 18 0 0 1"]
  let want := #[0x80000001, 0x78, 0, 0, 49, Compose.takenWord, 0x80000000, 0, 0,
    Compose.eraseWord 1] ++ cycled p 65523
  ck "taken key: a composition's end, an erase and 65523 code points fill the hold in order"
    (same w want) (firstDiff w want)
  settle
  let r4 ← refusals
  let (w, _) ← drive ["before abe", "mark 0 0 x", s!"taken 1 {p} 65531", "key 18 0 0 1"]
  ck "taken key: a refused commit of a composing key still ends the composition"
    (same w #[0x80000001, 0x78, 0, 0, 49, Compose.takenWord, 0x80000000, 0, 0] &&
      (Compose.decode w).back? == some (.compose {}) && (← refusals) == r4 + 1)
    s!"{w.size} words, first {w.toList.take 10}"
  settle
  let (w, _) ← drive ["before abe", s!"taken 1 {p} 70000", "key 18 0 0 1"]
  ck "taken key: a commit longer than the queue is refused whole, the key still withdrawn"
    (same w #[49, Compose.takenWord]) s!"{w.size} words, first {w.toList.take 3}"
  -- a composition's end needs only its own 3 words: the end of a composition that left exactly
  -- 3 words free fills the queue, outside a key and inside the hold of a key (Escape, which ends
  -- the composition while the input method has the key)
  settle
  let (w, _) ← drive ["before", "commit -1 0 b 65529", "mark 0 0 x", "commit -1 0"]
  ck "composition's end: the end goes into the last 3 words of the queue"
    (w.size == 65536 && w.toList.drop 65529 == [0x80000001, 0x78, 0, 0, 0x80000000, 0, 0] &&
      (Compose.decode w).back? == some (.compose {}))
    s!"{w.size} words, last {w.toList.drop 65529}"
  settle
  let (w, _) ← drive ["before", "commit -1 0 b 65527", "mark 0 0 x", "key 53 0 0 \x1b"]
  ck "composition's end: Escape's end goes into the last 3 words through the hold"
    (w.size == 65536 &&
      w.toList.drop 65527 == [0x80000001, 0x78, 0, 0, 256, Compose.takenWord, 0x80000000, 0, 0] &&
      (Compose.decode w).back? == some (.compose {}))
    s!"{w.size} words, last {w.toList.drop 65527}"

/-- The mouse checks; `s` is the backing scale in percent. -/
def mouse (ck : String → Bool → String → IO Unit) (s : Nat) : IO Unit := do
  let px (v : Nat) : UInt32 := (v * s / 100).toUInt32
  let (_, m) ← drive ["wheel 120 100 0 -1 l 0 4", "wheel 650 300 0 -1 l 0"]
  let events := Mouse.decodePt 1 1 s none m
  let mut wheelState : Ideil.UI.WheelState := {}
  let mut steps := #[]
  for e in events do
    wheelState := wheelState.accept e
    steps := steps.push (e.pt, wheelState.distance e)
  let notch : Int := Ideil.UI.Wheel.notchU
  ck "mouse: before motion, only the notch with Option scrolls five times as far"
    (steps == #[(some (120, 100), 5 * notch), (some (650, 300), notch)]) s!"{repr steps}"
  let (_, m) ← drive ["move 30 40 0 0"]
  ck "mouse: a move gives a motion word" (same m #[5 ||| 24, px 30, px 40]) s!"{m}"
  let (_, m) ← drive ["down 10 20 0 0", "up 10 20 0 0", "down 11 21 1 1", "up 11 21 1 1",
    "down 12 22 2 2", "up 12 22 2 2"]
  ck "mouse: press and release of each button, with modifiers"
    (same m #[0, px 10, px 20, 1, px 10, px 20, 8 ||| 32, px 11, px 21, 9 ||| 32, px 11, px 21,
      16 ||| 64, px 12, px 22, 17 ||| 64, px 12, px 22]) s!"{m}"
  let dec := Mouse.decode 1 1 m
  ck "mouse: the words decode to six events at their pixels"
    (dec.size == 6 && dec[0]!.kind == .press && dec[0]!.button == .left &&
      dec[2]!.button == .right && dec[2]!.mods.shift && dec[4]!.button == .middle &&
      dec[4]!.mods.ctrl && dec[1]!.kind == .release && dec[0]!.col == (px 10).toNat) s!"{repr dec}"
  let (_, m) ← drive ["down 50 50 0 0"]
  let (_, m2) ← drive ["drag 60 70 0 0"]
  let (_, m3) ← drive ["up 60 70 0 0"]
  ck "mouse: a drag gives a button drag and a motion word"
    (same m #[0, px 50, px 50] && same m2 #[2, px 60, px 70, 5 ||| 24, px 60, px 70] &&
      same m3 #[1, px 60, px 70]) s!"{m} {m2} {m3}"
  ck "mouse: the decoder keeps the drag and drops its motion"
    ((Mouse.decode 1 1 m2).map (·.kind) == #[.drag]) ""
  -- a wheel word: kind, button 3 (bits 3-4), the size in hundredths of a step (bits 8-23)
  let wheel (k h : Nat) : UInt32 := (k + 24 + h * 256).toUInt32
  let (_, m) ← drive ["wheel 120 100 20 -10 p 0 4", "wheel 350 200 0 -1 l 0"]
  ck "mouse: both axes keep the point and Option of their event through one poll"
    (same m #[wheel 4 100 ||| 128, px 120, px 100,
      wheel 6 200 ||| 128 ||| Mouse.pairBit, px 120, px 100, wheel 4 100, px 350, px 200]) s!"{m}"
  let events := Mouse.decodePt 1 1 s none m
  ck "mouse: the larger axis keeps its target and Option, the next notch has its own"
    (events.map (fun e => (e.kind, e.pt, e.mods.alt, e.amount, e.cross)) ==
      #[(.wheelLeft, some (120, 100), true, 200, 100),
        (.wheelDown, some (350, 200), false, 100, 0)]) s!"{repr events}"
  let (_, m) ← drive ["wheel 120 100 0 -1 l 0 4", "down 220 180 0 1", "up 220 180 0 1",
    "move 300 150 0 0"]
  ck "mouse: the click comes before the wheel and the motion after, each at its point"
    (same m #[32, px 220, px 180, 33, px 220, px 180,
      wheel 4 100 ||| 128, px 120, px 100, 29, px 300, px 150]) s!"{m}"
  let (_, m) ← drive (List.replicate 128 "wheel 120 100 0 -1 l 0 4" ++
    ["wheel 350 200 1 -1 l 0"])
  ck "mouse: a full wheel queue drops both axes without changing the last target"
    (m.size == 384 && m.extract 381 384 == #[wheel 4 100 ||| 128, px 120, px 100]) s!"{m.size}"
  let (_, m) ← drive ["wheel 60 70 0 -1 l 0"]
  ck "mouse: a wheel notch is one step down" (same m #[wheel 4 100, px 60, px 70]) s!"{m}"
  let (_, m) ← drive ["wheel 60 70 0 30 p 1"]
  ck "mouse: precise points are 0.1 x points, with the phase"
    (same m #[wheel 3 300, px 60, px 70]) s!"{m}"
  let (_, m) ← drive ["wheel 60 70 20 10 p 2"]
  ck "mouse: both axes make a pair"
    (same m #[wheel 3 100, px 60, px 70, wheel 6 200 ||| Mouse.pairBit, px 60, px 70]) s!"{m}"
  ck "mouse: a pair decodes to its larger axis"
    ((Mouse.decode 1 1 m).map (fun e => (e.kind, e.amount, e.cross)) ==
      #[(.wheelLeft, 200, 100)]) ""
  let _ ← drive ["host 0 0 100 100"]
  let (_, m) ← drive ["down 50 50 0 0", "up 50 50 0 0"]
  let (_, m2) ← drive ["down 150 150 0 0", "up 150 150 0 0"]
  ck "window: a hosted subview takes its own clicks, the view the rest"
    (m.isEmpty && same m2 #[0, px 150, px 150, 1, px 150, px 150]) s!"{m} {m2}"

/-- The pointer records: the order of the system, places, times, phases, a pinch and the bound; `s`
is the backing scale in percent. -/
def pointer (ck : String → Bool → String → IO Unit) (s : Nat) : IO Unit := do
  let px (v : Nat) : UInt32 := (v * s / 100).toUInt32
  let at' (r : Mouse.Rec) (x y : Nat) : Bool := r.x == px x && r.y == px y
  let kinds (rs : Array Mouse.Rec) := rs.map (·.kind)
  let _ ← recsOf []
  -- a quick stroke: all in one poll
  let rs ← recsOf ["down 200 200 2 1", "drag 210 200 2 1", "drag 220 205 2 1", "drag 230 210 2 1",
    "drag 240 215 2 1", "drag 250 220 2 1", "up 250 220 2 1"]
  ck "pointer: press, five motions and release in one poll keep their order"
    (kinds rs == #[.edge, .joined, .joined, .joined, .joined, .motion, .edge]) s!"{repr rs}"
  ck "pointer: each place of the stroke is kept"
    ((rs.zip #[(200, 200), (210, 200), (220, 205), (230, 210), (240, 215), (250, 220),
      (250, 220)]).all fun (r, x, y) => at' r x y) s!"{repr rs}"
  ck "pointer: the times are known and never go back"
    (rs.all (·.timeMs > 0) && (rs.zip (rs.extract 1 rs.size)).all fun (a, b) =>
      a.timeMs ≤ b.timeMs) s!"{rs.map (·.timeMs)}"
  let ms := Mouse.decodeRecs 1 1 s none rs
  ck "pointer: the stroke decodes to a middle press, a middle drag with Shift and its release"
    (ms.map (fun m => (m.kind, m.button, m.mods, m.pt, m.trail.map fun t => (t.x, t.y))) ==
      #[(.press, .middle, { shift := true }, some (200, 200), #[]),
        (.drag, .middle, { shift := true }, some (250, 220),
          #[(210, 200), (220, 205), (230, 210), (240, 215)]),
        (.release, .middle, { shift := true }, some (250, 220), #[])]) s!"{repr ms}"
  -- motion joins only with nothing between
  let rs ← recsOf ["move 300 300 0 0", "move 310 300 0 0", "down 310 300 0 0", "drag 320 300 0 0",
    "wheel 320 300 0 -1 l 0", "drag 330 300 0 0", "drag 340 300 0 1", "up 340 300 0 1"]
  ck "pointer: a press, a wheel and a change of modifiers each part the motions"
    (kinds rs == #[.joined, .motion, .edge, .motion, .scroll, .motion, .motion, .edge])
    s!"{kinds rs |>.map repr}"
  -- a trackpad scroll: began, changed, ended without a distance, momentum
  let rs ← recsOf ["wheel 120 120 3 -7 p 1", "wheel 120 120 0 -12 p 2", "wheel 120 120 0 0 p 4",
    "wheel 120 120 0 -5 p 512"]
  ck "pointer: a trackpad scroll keeps its phases and signed distances"
    (rs.map (fun r => (r.kind, r.precise, r.phase, r.dx, r.dy)) ==
      #[(.scroll, true, 1, 300, -700), (.scroll, true, 2, 0, -1200), (.scroll, true, 3, 0, 0),
        (.scroll, true, 4, 0, -500)]) s!"{repr rs}"
  let ms := Mouse.decodeRecs 1 1 s none rs
  ck "pointer: the end of a scroll arrives without a size, and only where each motion counts"
    (ms.map (fun m => (m.amount, m.phase)) ==
        #[(70, .began), (120, .changed), (0, .ended), (50, .momentum)] &&
      (Mouse.dropBare ms).map (·.amount) == #[70, 120, 50]) s!"{repr ms}"
  let rs ← recsOf ["wheel 120 120 -1 0 l 0 1", "wheel 120 120 0 0 l 0", "wheel 120 120 0 1 l 0 2",
    "wheel 120 120 0 1 l 0 8"]
  ck "pointer: Shift with a wheel on the horizontal axis; Ctrl and Cmd are told apart"
    (rs.map (fun r => (r.precise, r.phase, r.dx, r.dy, r.mods)) ==
      #[(false, 0, -1000, 0, { shift := true }), (false, 0, 0, 1000, { ctrl := true }),
        (false, 0, 0, 1000, { ctrl := true, cmd := true })]) s!"{repr rs}"
  -- a pinch
  pinch 150 160 0 1 false
  pinch 150 160 0.0125 4 false
  pinch 150 160 (-0.5) 4 true
  pinch 150 160 0 4 false
  pinch 150 160 0 8 false
  let rs ← recsOf []
  ck "pointer: a pinch keeps its place, its signed changes and its phases"
    (rs.map (fun r => (r.kind, r.phase, r.magnify, r.mods.shift)) ==
      #[(.pinch, 1, 0, false), (.pinch, 2, 12500, false), (.pinch, 2, -500000, true),
        (.pinch, 3, 0, false)] &&
      rs.all (at' · 150 160)) s!"{repr rs}"
  -- the bound
  let rs ← recsOf ((List.range 200).map fun i => s!"move {100 + i} 190 0 0")
  ck "pointer: at most 64 motions join one, the oldest kept, the last place kept"
    (rs.size == 65 && at' rs[0]! 100 190 && at' rs[63]! 163 190 && at' rs[64]! 299 190 &&
      rs[64]!.kind == .motion) s!"{rs.size}"
  let rs ← recsOf ((List.range 300).flatMap fun i =>
    [s!"down {10 + i} 240 0 0", s!"drag {11 + i} 241 0 0", s!"drag {12 + i} 242 0 0",
      s!"up {12 + i} 242 0 0"])
  let edges := rs.filter (·.kind == .edge)
  ck "pointer: a full queue gives up motions and no press or release"
    (rs.size ≤ 1024 && edges.size == 600 && (Array.range 600).all fun i =>
      edges[i]!.hdr &&& 1 == (i % 2).toUInt32 && at' edges[i]! (10 + i / 2 + 2 * (i % 2))
        (240 + 2 * (i % 2))) s!"{rs.size} {edges.size}"

/-- The window checks: resize, minimum size, focus, a close request. -/
def window (ck : String → Bool → String → IO Unit) : IO Unit := do
  let st ← NativeView.state
  let s := st.scalePct
  NativeView.setSize 900 700
  NativeView.poll
  let st2 ← NativeView.state
  ck "window: a resize to 900 x 700 points is that many device pixels"
    (st2.width == 900 * s / 100 && st2.height == 700 * s / 100 && st2.resizes > st.resizes)
    s!"{repr st2}"
  NativeView.setSize 100 100
  let st3 ← NativeView.state
  ck "window: the minimum size holds" (st3.width == 400 * s / 100 && st3.height == 300 * s / 100)
    s!"{repr st3}"
  let _ ← drive ["focus 1"]
  let f1 := (← NativeView.state).focused
  let _ ← drive ["focus 0"]
  let f0 := (← NativeView.state).focused
  ck "window: the focus follows the key window" (f1 && !f0) s!"{f1} {f0}"
  let _ ← drive ["close"]
  let c1 := (← NativeView.state).closeAsked
  let c2 := (← NativeView.state).closeAsked
  let open' := (← NativeView.state).width > 0
  ck "window: the close button asks once and the window stays" (c1 && !c2 && open')
    s!"{c1} {c2}"

/-- The arrival stamps of `n` key presses, each posted, polled and drained alone: each arrival lies
between its post and its drain. Returns the times from arrival to the drain (ns). -/
def stamps (ck : String → Bool → String → IO Unit) (n : Nat) : IO (Array Nat) := do
  let _ ← NativeView.stamps
  let mut lat : Array Nat := #[]
  let mut bad : Array String := #[]
  for _ in [0:n] do
    let t0 ← IO.monoNanosNow
    let _ ← inject "key 0 0 0 a"
    NativeView.poll
    let w ← NativeView.keyWords
    let st ← NativeView.stamps
    let t1 ← IO.monoNanosNow
    let a := (st[0]?.getD 0).toNat
    if w.size != 2 || a < t0 || a > t1 || st[1]? != some 2 then
      bad := bad.push s!"{t0} {a} {t1} {st}"
    lat := lat.push (t1 - a)
  ck s!"stamps: {n} arrivals each between their post and their drain" bad.isEmpty
    s!"{bad.toList.take 3}"
  return lat

/-- The clock of the arrival stamps: `n` times of the uptime clock turned into the trace clock,
each read between two reads of the trace clock, lie between them within 1 µs. A conversion that
reads the two clocks once each, one after the other, is off by the time its thread stops between
the reads, which is sometimes several µs. -/
def clock (ck : String → Bool → String → IO Unit) (n : Nat) : IO Unit := do
  let mut bad : Array String := #[]
  for _ in [0:n] do
    let t0 ← IO.monoNanosNow
    let a := (← NativeView.uptimeOnTrace).toNat
    let t1 ← IO.monoNanosNow
    if a + 1000 < t0 || a > t1 + 1000 then bad := bad.push s!"{t0} {a} {t1}"
  ck s!"clock: {n} uptime times on the trace clock between the reads around them"
    bad.isEmpty s!"{bad.size}: {bad.toList.take 3}"

/-- The 64-bit FNV-1a hash of `b`: the fingerprint of a decoded image's bytes. -/
def fnv (b : ByteArray) : UInt64 :=
  b.foldl (fun h x => (h ^^^ x.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

/-- The test images of the repository with the width, the height and the `fnv` of the RGBA bytes
(rows from the top, straight alpha) that stb_image decodes them to, recorded from its decoder on
this tree. -/
def stbImages : List (String × Nat × Nat × UInt64) := [
  ("tests/fixtures/img/a.png", 2, 3, 9525755382168399707),
  ("tests/fixtures/img/alpha.png", 64, 48, 8284319024596533029),
  ("tests/fixtures/img/a.gif", 2, 3, 9525755382168399707),
  ("tests/fixtures/img/a.bmp", 2, 3, 9525755382168399707),
  ("tests/fixtures/math/katex-ref/Paths-1x.png", 900, 560, 5913062044943125254),
  ("tests/fixtures/pilean/Example/Figures/Example.divisorGraph.png", 143, 348,
    5529255870880662712),
  ("tests/fixtures/pilean/Example/Figures/Example.circleAnimation.gif", 240, 240,
    4762923606506348945),
  ("tests/fixtures/review/Review/diagram.png", 2, 3, 9525755382168399707),
  ("tests/gui/golden/half_tile.png", 1440, 900, 1436612185773935136)]

/-- The test images of the repository decoded by ImageIO: the sizes and bytes of `stbImages`, the
JPEGs' mid-grey, and the pixel cap. -/
def images (ck : String → Bool → String → IO Unit) : IO Unit := do
  for (f, w', h', fp) in stbImages do
    match ← NativeView.decodeImage (← IO.FS.readBinFile f) with
    | some (w, h, p) =>
      ck s!"image: {f} decodes to stb_image's bytes"
        (w.toNat == w' && h.toNat == h' && p.size == w' * h' * 4 && fnv p == fp)
        s!"{w}x{h} vs {w'}x{h'}, fingerprint {fnv p} vs {fp}"
    | none => ck s!"image: {f} decodes" false ""
  for f in ["tests/fixtures/img/a.jpg", "tests/fixtures/img/b.jpg"] do
    -- each fixture is one DC-only block of level 0: mid-grey
    match ← NativeView.decodeImage (← IO.FS.readBinFile f) with
    | some (w, h, p) =>
      let grey := (List.range 6).all fun i => p[4 * i]! == 128 && p[4 * i + 1]! == 128 &&
        p[4 * i + 2]! == 128 && p[4 * i + 3]! == 255
      ck s!"image: {f} is its mid-grey 2 x 3" (w == 2 && h == 3 && p.size == 24 && grey)
        s!"{w}x{h} {p.toList.take 8}"
    | none => ck s!"image: {f} decodes" false ""
  -- a valid PNG whose header names 8193 x 8193 pixels, one row and column over the cap of 2^26
  let a ← NativeView.decodeImage (← IO.FS.readBinFile "tests/fixtures/img/over-pixel-cap.png")
  ck "image: an image over the decoder's pixel cap is refused" a.isNone s!"{a.isSome}"

end NativeViewTest

open NativeViewTest LeanTests.Support in
/-- With `--all`, opens the hidden window, runs the checks, prints the arrival-to-poll times and
the count. -/
def main (args : List String) : IO UInt32 := do
  let program : LeanTests.Support.Program := { name := "ideil-native-test" }
  if let some code ← argsAnswered? program args then return code
  if let some code ← nothingAsked? program args then return code
  let r ← IO.mkRef ({} : Result)
  let front ← IO.mkRef false
  -- after each check: the first time the app came in front fails the run, named as a focus steal
  let ck (name : String) (ok : Bool) (detail : String) : IO Unit := do
    count r name ok fun _ => failIndented name detail
    let n ← activations
    if n != 0 && !(← front.get) then
      front.set true
      count r "focus: the test program never becomes the active or the frontmost app" false fun _ =>
        failIndented "focus: the test program became the active or the frontmost app (a focus \
          steal: keys typed in another app reach the hidden window)" s!"seen {n} times, at \
          the check '{name}'"
  -- the watch starts before the window opens: it sees the app come in front from here on, and the
  -- first call also sees the app in front now. It cannot see a time in front that started and ended
  -- before this call (the process start, before Lean's `main`)
  let early ← activations
  unless ← IdeilGui.NativeView.open? 800 600 "IDEiL native view test" true do
    IO.eprintln "FAIL: the native window did not open"
    return 1
  ck "focus: the test program is behind when the watch starts" (early == 0) s!"seen {early} times"
  IdeilGui.NativeView.poll
  let st ← IdeilGui.NativeView.state
  ck "window: the hidden window is on no screen" (!st.onScreen) s!"{repr st}"
  ck "window: open at 800 x 600 points in device pixels"
    (st.scalePct ≥ 100 && st.width == 800 * st.scalePct / 100 &&
      st.height == 600 * st.scalePct / 100)
    s!"{repr st}"
  keys ck
  emptyMarked ck
  breaks ck
  staleModifiers ck
  commits ck
  mouse ck st.scalePct
  pointer ck st.scalePct
  window ck
  clock ck 200000
  let lat ← stamps ck 200
  let sorted := lat.qsort (· < ·)
  let pct (q : Nat) : Nat := sorted[(sorted.size - 1) * q / 100]!
  IO.println s!"arrival to poll (ns, {sorted.size} key presses): median {pct 50} p95 {pct 95} \
    max {pct 100}"
  images ck
  ck "focus: the test program stayed behind for the whole run" ((← activations) == 0) ""
  IO.println s!"front requests of AppKit's own dropped before the window server: {← frontAsks}"
  LinkPaceTest.run ck
  FontFilesTest.run ck
  IdeilGui.NativeView.close
  let res ← r.get
  IO.println s!"native view: {res.passed} passed, {res.failed} failed{← notComparableNote}"
  return if res.failed == 0 then 0 else 1
