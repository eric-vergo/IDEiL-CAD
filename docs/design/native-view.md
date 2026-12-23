# The native view

The GUI's window, view and input are AppKit's, and its drawing is the Metal backend of the drawing
interface `c/ideil_r.h`, which draws into the view's layer. Both GUI builds (`ideil-gui`, the test
build, and `ideil-gui-product`) link them; no library outside the macOS SDK is linked. The test program
`ideil-native-test` checks the view alone.

Where it lives: `c/ideil_native_window.m` (the window, its delegate, the event poll),
`c/ideil_native_view.m` (the view: layer, size, mouse, wheel, pinch), `c/ideil_native_keys.m` (keys),
`c/ideil_native_mark.m` (`NSTextInputClient`: committed and marked text), `c/ideil_native_commit.m`
(committed text: its conversion, its breaks, a refusal), `c/ideil_native_doc.m` (the
copy of the text before the caret, the count rule and the candidate window's place) and
`c/ideil_native_answers.m` (the input method's questions),
`c/ideil_native_text.c` (committed text with its erase message as one message, the hold), `c/ideil_native_pointer.c` (the
pointer's events in records), `c/ideil_native_queue.c` (the
keys in words, the arrival stamps),
`c/ideil_native_lean.m` (the calls from Lean, for the test program), `c/ideil_native_image.m`
(ImageIO), `c/ideil_native.h`, `IdeilGui/NativeKeys.lean` (the key map), `IdeilGui/NativeView.lean`
(the bindings), `IdeilGui/Compose.lean` (the input method's messages), `Ideil/UI/Composition.lean`
(the marked text in the frame, the candidate window's rectangle). The GUI on it: `c/ideil_gui_nwin.m` (the window, keys, poll, close),
`c/ideil_gui_ninput.m` (mouse, clipboard, pointer, the candidate window's rectangle), `c/ideil_r_metal*` (the Metal backend),
`IdeilGui/Native.lean` (the backend module: the bindings and the `Backend` the loop draws on),
`IdeilGui/Shot.lean` (the shots' PNG files). Tests: `LeanTests/NativeKeys.lean` and `LeanTests/InlineCompose.lean` (stub suite),
`LeanTests/TypedBreaks.lean` (stub suite: a line break or tab typed outside a key event),
`LeanTests/NativeView.lean` with `c/ideil_native_inject.m`, `c/ideil_native_inject_ime.m`,
`c/ideil_native_inject_doc.m` and `c/ideil_native_alone.c` (the program
`ideil-native-test`, run by `tests/gui/native_view.sh`), `tests/gui/inline_ime_check.sh` (marked text
through the app's window), the goldens `ime_composition` and `ime_composition_over` (`tests/gui/golden.sh`), and every GUI suite;
`docs/hand-tests/native-input.md` for a real input source.

## What the view does

- **Window.** An `NSWindow` subclass (titled, closable, miniaturizable, resizable; it can become key
  and main also while minimised, so Accessibility still names it a standard window then), content minimum 400 × 300
  points (640 × 420 in the GUI), a title. The close button asks and does not close
  (`windowShouldClose:` records it for Lean), and so does a quit request of the system (the delegate is also
  the app's: its handler of the Quit Apple event and `applicationShouldTerminate:` record the same request and
  cancel AppKit's quit; Lean then quits by itself, `docs/design/recovery-and-hot-exit.md`); the key window's changes are the focus; a live resize is
  recorded from its start to its end. The event poll takes every queued event and dispatches it
  (`sendEvent:`), so the GUI's loop has a poll at the start of each step, then the drains. A lost focus
  also forgets the modifier keys held, and a close forgets the window's state and the view's queued
  input, so a window opened again starts clean.
- **View.** The window's content view: layer-backed, flipped (top-left origin, the GUI's points),
  opaque, first responder, and a press on a window that is not key acts (`acceptsFirstMouse:`). Its size
  in device pixels is its bounds through `convertRectToBacking:`; a size change (`setFrameSize:`) or a
  scale change (`viewDidChangeBackingProperties`, which also sets the layer's `contentsScale`) calls one
  hook, `ideil_native_set_resized`. In the GUI that hook is the live frame of
  `docs/design/live-resize.md`. The backend's layer maker is set before the window opens: the view makes
  its layer when it is made.
- **Hosting.** Web views, the title bar's controls and the menu are subviews of the content view, and
  AppKit's hit test gives them their own clicks (checked: a subview over the view takes its click and
  the view gets none). The files that find the editor window by its view (`c/ideil_gui_webview.m`,
  `c/ideil_gui_webview3.m`, `c/ideil_gui_watch.m`) ask `ideil_gui_editor_view` (`c/ideil_gui_mac.h`:
  the class `IdeilView`), and `IDEIL_NSWINDOW()` is `ideil_native_window()`.
- **Events into words.** The view packs each event into the key words of `IdeilGui.Keys` and the
  pointer records of `IdeilGui.Mouse`; the theorems `decode_keyWord`, `decode_charWord`, `decode_header` and
  `decode_pair` are about these words (`proofs/IdeilProofs/Gui/Keys.lean` and `Mouse.lean` model the
  packing expressions of `c/ideil_native_queue.c`, `c/ideil_native_pointer.c` and `c/ideil_gui_words.c`).
  - Key press: the key number from Lean's map (below) and the modifier bits 24-27. A repeat gives a
    word only for a key that repeats (Backspace, Delete, the arrows, Page Up and Down, Return, Tab); a
    held letter repeats as text. A release gives no word (the editor reads presses only). A modifier key
    gives a press when it goes down (`flagsChanged:`): its flag is on and that key (by its key code,
    left or right) was not held. So a right Shift pressed while the left is held is a press, and the
    keys held are forgotten when the window loses the focus (the first Command after Command-Tab away
    and back is a press).
  - Text: each code point of committed text with bit 30 and the modifier bits of the key event that
    the view handles when the text comes (none outside a key event: "Modifiers of committed text"
    below); none with Control or Command, none below 32 or in 127-159 (but a line break or tab outside a key
    event: "Line breaks and tabs" below), none in AppKit's function-key range
    (`0xF700`-`0xF7FF`, exactly: the test is on the whole code point, so the same block in every
    other plane, such as 🟢 `U+1F7E2`, 🟰 `U+1F7F0` and the private use planes, is text; the native
    suite commits all 17 blocks).
  - Pointer: one record of 10 words per event, in the system's order (`c/ideil_native_pointer.c`; the
    module docstring of `IdeilGui.Mouse` gives the layout): type, phase, exactness, Control and Command
    apart, the buttons held, the point, the time in ms on the clock of `IO.monoMsNow`, signed distances,
    a pinch's change of size. The header words (`Rec.words`) are those that the theorems are about.
    Buttons are 0 left, 1 right, 2 middle. A motion with a button held is a drag of each held button. A
    motion directly after a motion with the same buttons and modifiers joins it: the earlier place stays
    as a joined record before the event, at most 64 (then the newest place replaces the last one). The
    pointer follows motion events only; a motion to the place it already has gives nothing. Points become
    canvas pixels by a factor the caller gives:
    in the GUI the canvas's width over the window's (`c/ideil_gui_ninput.m`: 2 under
    `IDEIL_GUI_SCALE=2` on a 1x display), in the test program the backing scale. After the window
    moved or resized under a still pointer, the GUI adds the pointer's place now as a motion record (not
    under a step script).
  - The bound: the queue holds 1024 records between two drains. When it is full, every second joined
    motion goes, and when there is none, the oldest event that is not a button edge. So a press or
    release is lost only after 1024 edges without a drain. Keys have a queue of their own.
  - Into the editor: `IdeilGui.Mouse.decodeRecs` makes one `Mouse` per event, with the joined places in
    `Mouse.trail`. Motion over text reaches the reducer once a cell (`dedupMotion`); where
    `State.finePointer` holds (the picture of a CAD view, a gesture under way, an open ring), each does.
  - Pinch: `magnifyWithEvent:` gives the change of size since the event before, in millionths, with its
    phase.
  - Wheel: `scrollingDeltaX/Y`, multiplied by 0.1 for precise deltas (a scroll step: a notch is 1); an
    event with no delta is kept only when it begins or ends a gesture, as a record without a header, which
    scrolls nothing. Both axes use the event's point in the view and its modifiers.
    The point scales like a button edge. The queue keeps the first 128 scroll events between
    drains, counts all arrivals for the trace and drops the excess (see `docs/design/scrolling.md`).
    One word per axis that moved, the vertical first, a pair marked
    with bit 25. The phase (`phase | momentumPhase << 8`) is not in the words; with
    `IDEIL_GUI_TRACE=1` each scroll event prints `fwh` with `ph=` at the end of the line.
  - Focus and close are state (`IdeilGui.NativeView.state`), not words: no mouse kind is free.
- **The key map in Lean.** `IdeilGui.NativeKeys.table` maps the macOS virtual key code to the key
  number of the key words, which is GLFW's numbering (`GLFW_KEY_*`); `repeats` says which numbers
  repeat; `encode` packs both into 128 entries of 16 bits (bit 15: repeats) that the window takes when
  it opens (the GUI gives it right after the window opens, `IdeilGui.Native.rlSetKeys`;
  `tests/gui/native_keys_check.sh` posts key events to the GUI's hidden window and checks that the
  caret moves). The Objective-C side does one array lookup. The rows are GLFW's own map for macOS, recorded
  from the GLFW that raylib 6.2 bundles with `glfwGetKeyScancode` for every key
  (`tests/fixtures/keys/glfw-cocoa-keycodes.txt`, 111 rows, checked row by row by
  `LeanTests/NativeKeys.lean`; the notice is in `docs/THIRD-PARTY.md`). The policy stays in Lean: what
  a key number means is `IdeilGui.Keys.ofKeyCode`.
- **Text input.** The view is an `NSTextInputClient` (`c/ideil_native_mark.m`). A key press goes to
  the queue as a key word, then to `interpretKeyEvents:`, so the input source composes: Option-` then E
  is `è` (checked through AppKit on a US or ABC layout), and `Keys.undoDeadGrave` turns that into a
  plain `e` after the terminal toggle. Committed text (`insertText:replacementRange:`) goes to the
  queue as code points (`c/ideil_native_text.c`). Marked text goes to Lean as messages ("Marked
  text" below). A command that
  comes back from the text input (`insertNewline:`, `moveLeft:`) does nothing: the key came as a key
  word.
- **Arrival stamps.** Each event stamps the time of the event itself: `NSEvent.timestamp` is seconds of
  `CLOCK_UPTIME_RAW`, turned into the frame trace's clock (`CLOCK_MONOTONIC_RAW`, `IO.monoNanosNow`) by
  the difference of the two clocks read at the stamp (they differ by the time the machine slept). The
  drain gives the first arrival since the last drain, the number of events and of scroll events: the
  `in`, `ni` and `nw` of the `ftc` line (`IdeilGui/FrameTrace.lean`).
- **Images.** `ideil_native_decode` decodes PNG, JPEG, GIF and BMP with ImageIO into RGBA8 with
  straight alpha (`ideil_r_decode`). It reads the samples as the file holds them (the image's data
  provider): no colour matching, so an embedded profile or a gAMA chunk changes nothing; 16-bit samples
  keep their high byte; grey is widened to (g, g, g); no alpha is 255; a premultiplied layout is made
  straight. These are the bytes stb_image gives: the test images of the repository decode to the sizes
  and fingerprints recorded from stb_image's decoder (`LeanTests/NativeView.lean`), and the JPEG
  fixtures to their known mid-grey. An image whose samples are not 8 or 16-bit integers in RGB or grey
  (indexed, CMYK, floating point) is drawn into an sRGB bitmap instead, where partly transparent pixels
  may differ by premultiplication's rounding. An image whose header names more than 2^26 pixels is not
  decoded.

## Marked text

An input method (Japanese, Chinese, a dead key on some layouts) composes text before it commits it:
macOS calls the text being composed marked text. The view holds no document and draws nothing, so the
policy is Lean's: the view reports, Lean decides what the editor shows and where the candidate window
goes. VS Code is the reference for what is shown.

- **The messages.** Each change of the marked text goes into the key queue as one message, between the
  key and character words, in arrival order: the header `bit 31 | k << 16 | n`, the `n` code points of
  the text, then the first code point of the selected part and its count of code points
  (`setMarkedText:` gives the selection in UTF-16 units; the view counts the code points before it).
  `k` (bits 16 to 28) counts the code points before the caret that the composition takes the place of
  (see "Replacement ranges"); it is 0 for an ordinary composition. The empty text (`n = 0`)
  ends the composition: on a commit (`insertText:`, before the committed code points) and on a cancel.
  Every end is the same 3 words, `0x80000000, 0, 0`: the empty marked text that comes with a
  replacement range ends the composition too, and its header carries no `k` (see "Replacement
  ranges"), so every end fits the 3 words that the queue keeps for it.
  Lean gets at most the first 4096 code points of a composition (the header's count has 16 bits and
  the ring holds 65536 words: a message of that size always fits a ring that Lean drains); the commit
  puts in all of the text. An input method that composes more than that is not known; the cap keeps a
  message from failing to fit, which would leave Lean showing the composition before it. No key or character word has bit 31, so the words of
  `IdeilGui.Keys` are unchanged and `decode_keyWord` and `decode_charWord` stand; `decode_plain`
  proves that words without bit 31 decode through `Compose.decode` as through `Keys.decodeEvents`,
  so those theorems are about the function the GUI calls. The ring takes a
  message whole or not at all (`ideil_native_push`).
- **A commit is one message.** `insertText:replacementRange:` converts its text to code points first
  (`dataUsingEncoding:` to UTF-32, which fails for a string with a lone surrogate) and keeps the code
  points Lean takes (`ideil_native_kept`: none with Control or Command, no control, none of AppKit's function
  keys), and outside a key event its line breaks and tabs ("Line breaks and tabs" below). Then, as
  one message (`ideil_native_commit`, `c/ideil_native_commit.m`; `ideil_native_text`,
  `c/ideil_native_text.c`), the erase message for the code points before the caret that the range
  covers, the kept code points and the typed breaks and tabs go to the queue, or to the hold,
  whole or not at all, in the order they came. So:
  - an empty text over a range sends the erase message alone: `NSTextView` treats an empty
    replacement as a deletion, and some input methods delete so (`insertText:@""` over the `A`
    before the caret deletes the `A`). An empty text without a range sends nothing;
  - non-empty text that does not convert whole, or of which nothing is sent (no kept code point and
    no break or tab outside a key event), sends nothing: no
    erase, no text, and the view's copy of the text before the caret does not change (only the
    composition, if one was open, ends). An erase without its text would delete the user's character
    (`A` replaced by 🟢 would leave nothing);
  - a commit for which the queue (or the hold, below) has no room is refused whole: no erase and no
    part of its text. A part of a commit would leave Lean with text the input method did not send.
    The queue holds 65536 words and every message but a composition's end leaves 3 words free for
    one, so a commit of more than 65532 words never goes in. No known input method commits that much
    on one key; dictation and the Character Viewer insert outside a key event;
  - the view's copy and its count of text messages (`ideil_native_replaced`) change only for a commit
    that has something to send, and the count adds what the commit sends (the kept code points, the
    typed breaks and tabs, and the erase message, as in Lean's count), so text with a filtered code
    point does not read as a drop; a commit that
    the queue refuses is still counted, so Lean's count then says that the editor dropped a message
    and no range is taken until a plain commit (see "Replacement ranges").

  **A refused commit is heard.** The view beeps (`NSBeep`, as AppKit's text views signal input
  they do not take) for text that does not convert, for non-empty text of which nothing is sent,
  and for a commit without room; with `IDEIL_GUI_TRACE=1` it also writes an `fcr` line
  (`IdeilGui.FrameTrace`). Not refused: a key's own text (the text that comes without a range while
  the view has the key, such as F20's function-key code point, Control-W's control character or
  the text of a Command or Control chord), because the key's word acts for it. A background instance does not beep:
  no user sees it. The test program counts the refusals (`refusals`).

  Alternatives not taken: the erase message and the text as two messages (a full queue or a failed
  conversion between them left the erase alone); the erase and the code points put word by word (the
  queue's end cut a commit at its capacity); an empty commit with a range refused like filtered text
  (an input method's deletion was then lost); no signal for a refusal (the input method's text was
  lost without a sign). The order of the hold (below) is the other half of the rule.
- **Line breaks and tabs.** Text can reach `insertText:` outside a key event: dictation's spoken
  commands ("new line", "tab") and some input methods (the view takes no text from a service or a
  drop). VS Code, the reference, puts such text through the editor's type path: a dictated "\n" is
  a new line with the editor's indentation, the suggestion popup closes without accepting, and a
  single-line input drops it. IDEiL does the same. In a commit outside a key event each line break
  goes in as the text word of U+000A and each tab as the text word of U+0009, with bit 30 and no
  modifier, in its place among the code points (`ideil_native_breaks`, `ideil_native_text`). A
  line break is LF, CR, or CR LF (one break, one U+000A). U+2028 and U+2029 are text: VS Code
  keeps them as characters in the line (it treats only CR and LF as line ends), and the editor does
  the same. Other control characters are left out, and they are no refusal when other text is
  sent; a commit of breaks alone is sent, with no beep. Lean decodes U+000A to `Event.typedBreak`
  and U+0009 to `Event.typedTab` (`Keys.decodeEvents`; `decode_charWord`), never to the Return or
  Tab key, and the reducer (`State.typedBreak`) treats them as typed text:
  - typed text cancels a pending chord (as `Event.replace` does);
  - where the editor takes the text (`State.editorTakesText`), an open completion popup closes
    without its suggestion, and the editor makes the edit of its Return or Tab key without a
    popup: the line breaks with the indent rule (`Indent.insertNewline`), the tab goes in
    (`Indent.tab`: the indent stop in the leading spaces, else two spaces), over the selection when
    there is one. Dictating "hello new line world" gives two lines, the second with the editor's
    indentation; with the popup open on `Nat.su`, "new line" keeps `Nat.su` and breaks the line;
  - the terminal, when it has the keys, gets Return or Tab as from the keyboard, as VS Code's
    terminal gets the dictated line feed;
  - elsewhere nothing happens: the quick pick and its inputs (rename among them), the find widget,
    the Explorer's name input, a dialog and the panes ignore a typed break, so dictation never
    accepts a pick, submits a rename or runs a search.

  Inside a key event (`interpretKeyEvents:`) nothing changes: the key's own word acts (Return's
  `insertNewline:` comes back as a command), and a break in the input method's text is left out
  as before. A paste is Command-V: its key word goes to the key map and the text input commits
  nothing. A typed break or tab is one of the view's text messages, counted on both sides
  ("Replacement ranges"): after the commit, the view's copy of the text before the caret is the
  text after the last break, held as the view's addition (the indentation that the editor puts
  before it is not known to the view), so a range erases nothing until Lean's text; Lean counts
  the break as taken when the caret went to the next line and the buffer has one line more
  (`Composition.tookText`), so its next text, the new line's text before the caret, takes ranges
  again: a correction that dictation sends after "new line" replaces the words after the break.
  After a typed tab the view's copy holds the tab character while the document holds the editor's
  spaces (`Indent.tab`), until Lean's next text replaces the copy; in the same way the copy holds
  no indentation of a new line until that text. The tab, like the text after a break, is the view's
  addition, so no range erases over it until then; after that text a range that the input method
  took over the tab covers what it named, the editor's spaces in the tab's place, or less.
  Alternatives not taken: the key words of Return and Tab (a dictated break accepted an open
  completion, submitted the quick pick, the find widget or a rename, ran the terminal's line, and
  its caret move counted as a move, so a correction right after it was refused and its words came
  twice); a new message kind with bit 31 (a new branch in `scan` and `events` and a new theorem,
  where a text word only widens what `decodeEvents` keeps, and `decode_plain` and `decode_replace`
  stand unchanged); `Event.key (.char '\n')` (every path that takes a typed character, the quick
  pick's query among them, would take the line feed as text); the line feed inserted as a
  character (the line would split without the indent rule); breaks with the event's modifiers (a
  held Shift would turn a dictated tab into Shift-Tab, an outdent); breaks also inside a key event
  (the key's own word already breaks the line, so it would break twice).
- **Modifiers of committed text.** Committed text carries the modifiers of the key event that the
  view handles (`ideil_native_interpret` keeps them, with its time, while the input method has the
  key). Outside a key event (dictation, the Character Viewer, the input method's own commit) the
  text has no modifier, and its arrival stamp is the time now (`NSProcessInfo.systemUptime`, the
  clock of `NSEvent.timestamp`). Alternative not taken: the modifiers and time of AppKit's current
  event (`NSApp.currentEvent`). Outside a key event that is the last event the app dispatched,
  which can be stale: a modifier pressed whose release went to another app (Command-Space opens
  Spotlight; the Character Viewer) stays in it. With a stale Command the commit was dropped with
  no refusal and no beep; with a stale Control its words carried the Control bit and the decoder
  dropped every character; with a stale Shift a dictated tab would be Shift-Tab.

  **No text word carries Control or Command.** Only the key's own text (inside its key event,
  without a replacement range, with no text marked when the key came or since in that key event)
  keeps the key's Control and Command, and the view then sends none of its code points: the key
  word already carries the chord (Control-W, Command-S). Every other committed text has neither
  bit: the text that ends a composition (an input method such as Kotoeri commits the marked text on
  Control-J, Control-M or Control-I, and on a Command key), and text over a replacement range. The
  view decides "own" from the marked text at the key's start, not from the marked text at the
  commit: an input method can end the composition with the empty marked text and commit after it
  in the same key event, and then no text is marked at the commit. So Lean's decoder, which drops a
  character with Control (`IdeilGui.Keys.decodeEvents`), never meets committed text. The native
  suite commits marked `abc` during Control-J, Control-M and Control-I and gets the text, then the
  chord's key word, also when the input method sends the empty marked text before its commit; and
  an input method's text without a range on Control-1 with no marked text gives the key word alone,
  with no refusal. Alternatives not taken: strip only Command from text that ends a composition
  (the Control bit then made the decoder drop the committed text); decide "own" from the marked
  text at the commit (the commit after the empty marked text then kept Control, and its text was
  lost with no refusal).
- **Keys that the input method takes.** A key word goes into the queue before the text input sees the
  key, as without an input method. The view then gives the key to `interpretKeyEvents:` and watches
  what comes back while it has it: a command (`doCommandBySelector:`), text without a replacement
  range (`insertText:` with `NSNotFound`, the key's own text), or neither. The input method took the
  key when no command came back and
  - text was marked before the key (a key that composes, converts or commits), or
  - no text was marked, the key has characters and no modifier but Shift, and no text came without
    a range: press-and-hold's
    accent menu takes Return and a digit, which pick a letter over the held letter (`insertText:` with
    the held letter's range), and the arrows, for which it sends nothing. AppKit's own key bindings
    give every such key back as a command or as its text (`tests/gui/native_view.sh` checks each
    key of the map, bare and with each modifier), so silence or text with a range is the input
    method's. They give some keys with Control or Option no answer at all (Control-Q, Control-/,
    Option-Backspace, measured), and a key without characters (a modifier key's code in a key event)
    none either, so such keys are never taken without marked text.

  Then the view adds the word `bits 31 | 30`, and Lean removes the key word before it
  (`IdeilGui.Compose.withdraw`): the key goes to the input method, not to the key map. Without that,
  Return in the accent menu would break the line before the replacement erased one code point of the
  new line's indent (or, with a completion open, accept the completion and then erase its last code
  point), and an arrow would move the caret, after which the chosen letter's range is refused.
  The input context's own answer is not used: `[inputContext handleEvent:]` returns YES for every
  key of the map, also those that come back as a command or as plain text (measured on the hidden
  window), so it does not tell the cases apart. A key that the input method gives back as a command acts after what the input
  method sent for it: a dead key's accent then Return commits the accent and gives `insertNewline:`
  back, and the view moves the Return's key word (the newest word of the queue,
  `ideil_native_pop`) after the held words, so the accent goes in, then the line breaks, as without
  marked text. Alt-` keeps its word
  on every press: it is the terminal toggle, and on a US layout also the grave dead key, whose second
  press the text input takes.
- **Escape and unmarking.** Escape that comes back as `cancelOperation:` while text is marked ends the
  composition with the empty text and tells the text input to discard it; its key word is withdrawn.
  An input method that handles Escape itself sends the empty text. `unmarkText` commits the marked
  text, as `NSTextView` does.
- **What ends a composition with its text.** As VS Code does, a composition is committed, not dropped,
  when the user leaves it:
  - a press of a mouse button (`mouseDown:` and the other buttons) commits the marked text before the
    press goes into the mouse queue, both in one call on the main thread. The loop drains the mouse
    queue before the key queue and puts the key and character events of a poll before its mouse
    events (`IdeilGui.Loop.readInput`), so the committed text comes before the press, in the same poll
    or an earlier one: the text goes in at the old caret, then the click moves the caret.
  - a key with Command while text is marked commits the marked text in `keyDown:` before its key word
    goes into the queue; then the key acts (Command-S saves the committed text). The editor's menus
    claim no key equivalent (`c/ideil_gui_menu.m`), so such a key reaches `keyDown:`; the keys of the
    App and Window menus (Command-H, Command-Option-H, Command-M) do not, but hiding the app or
    minimizing the window takes the focus away, which commits. Text that
    `insertText:` commits while text is marked carries neither Command nor Control ("No text word
    carries Control or Command" above), so an input method that commits on such a key keeps its text.
  - the focus going (the window resigns key, as at Command-Tab) and the window closing commit the
    marked text (`ideil_native_keys_reset`).
  - every quit request commits the marked text before it is noted: the close button
    (`windowShouldClose:`), the system's quit (the Quit Apple event and `applicationShouldTerminate:`,
    `c/ideil_native_window.m`), and any menu item that fires (`fire:` in `c/ideil_gui_menu.m`: Quit,
    Save All and the rest, by the mouse or by a key the App menu claims, Command-Q among them, which
    never reaches `keyDown:`). The commit goes into the key queue before the request, and the loop
    reads the key queue before the menu's ring and the close request (`IdeilGui.Loop.readInput`), so
    the quit's check sees ordinary unsaved text: a recovery copy keeps it, or the quit dialog names
    its tab. A composition still in the editor at the quit's check (a commit that did not reach the
    editor first) makes the check name that tab (`Ideil.UI.composingEntries`), so the text is never
    lost without a word (`docs/design/recovery-and-hot-exit.md`, "Quitting"). Tested by
    `tests/gui/ime_quit_check.sh` (the close button with copies on and off, the menu's Quit).

  In each case the view then tells the text input to discard its marked text
  (`discardMarkedText`), so the input method starts again; an `insertText:` or `setMarkedText:` that
  the input method sends while the view does this is not taken (the text is already in). If an input
  method commits the text by itself later, after the focus went, the text would come twice: macOS
  does not say which input methods do, and `docs/hand-tests/native-input.md` (Command-Tab while
  composing) checks the input sources in use.
- **The order of a taken key.** While a key is with the input method (`interpretKeyEvents:`), the
  view holds what the input method sends (`ideil_native_hold`, `c/ideil_native_text.c`); when it is
  done, the view puts the taken word (when the key was taken) right after the key word, then what it
  held; for a key that came back as a command, what it held, then the key word. So `withdraw` always
  removes the key word, never a word that the input method sent. The hold measures each message
  against the queue's free words at the hold, less one for the taken word when the key word is
  queued, with the queue's own rule (every message but a composition's end leaves 3 words for one).
  Nothing else goes into the queue while the input method has the key, so at the release every held
  message fits: a message that the hold took always reaches Lean, whole and in order, and a message
  that does not fit is refused whole when it comes (a refused commit beeps). A key word leaves 4
  words free (its taken word and a composition's end, always the 3 words of the plain end), so a
  composition's end always gets through,
  in the hold or not, and Lean never keeps a composition that the input method ended. Alternatives
  not taken: a hold of the queue's size that pushed its words at the release all or none (a key
  that ended a composition and committed a long text lost both at the release, though the hold had
  taken them); a smaller hold that sends a message that does not fit straight to the queue (it
  reached Lean before the held words and the taken word, so a long commit came before its own
  erase); a hold that flushes itself first (the taken word, decided only when the input method is
  done, would then no longer follow its key word). `tests/gui/native_view.sh` checks those lengths
  and the limits through the view.
- **Replacement ranges.** `insertText:replacementRange:` and `setMarkedText:selectedRange:
  replacementRange:` can name text that the new text replaces: macOS press-and-hold does (type `e`,
  hold it, choose `é`: the `é` replaces the `e`), and so does a reconversion (committed text marked
  again for conversion). The view holds no document, so Lean sends one with
  the candidate window's rectangle: the caret line's text before the caret, at most 64 code points
  (`Composition.before`; empty where the editor does not have the caret; the loop keeps it while the
  caret and its line, the same object, do not change, so a frame walks no long line). The view answers the input
  method's questions from it (`c/ideil_native_answers.m`): the document is that text, then the marked
  text; `selectedRange` is the caret at its end (or the selected part of the marked text);
  `attributedSubstringForProposedRange:` reads it; `characterIndexForPoint:` gives the caret's index
  for a point in the caret's rectangle and no index for other points. A replacement range that starts
  in that text and reaches the caret covers code points before the caret (a range that starts on the
  second half of a surrogate pair is moved to its first half, so a character is never cut):
  - for committed text, the view sends the erase message: the word `bits 31 | 29 | k`, which says that
    the text after it replaces the `k` code points before the caret;
  - for marked text, the view erases nothing: the header's `k` says that the composition takes the
    place of those code points. They stay in Lean's document, and the frame shows the composition
    over them. The input method's document is then the text before them, then the marked text. When
    the composition is committed (by the input method, a click, a key with Command, the focus going),
    the erase message for them comes before the committed text; when it ends without a commit
    (Escape, the empty text), nothing was erased, and the line shows them again. Thus a reconversion
    that ends with empty marked text gives back the original text. NSTextView differs: there the
    marked text is in the document, so the empty marked text deletes the reconverted text. IDEiL
    keeps the text, because the user did not commit a replacement. The same holds for the empty
    marked text that comes with a replacement range of its own: it ends the composition with the
    plain end and erases nothing (where NSTextView would replace the range with nothing); without
    a composition it sends nothing. Lean agrees: a composition with no text shows nothing and
    replaces nothing (`Composition.apply` and `rect?` read only its text), whatever its count.
    Alternative not taken: the end and an erase of the range (marked text would then erase without
    a commit, which the rule above refuses).

  A range that ends before the caret is not taken: the text goes in at the caret.

  **The view's copy is refreshed after every text message.** The view adds what it commits to the
  end of its copy, because the input method can ask in the same event poll, before Lean has read
  the text. But the editor does not take all committed text: a plain key that ends a pending chord
  unbound (Cmd-K, then `e`) is dropped, as VS Code drops it. So the copy can hold text that is not in
  the document, and an erase over it would delete a real code point instead (`ab`, Cmd-K, hold `e`,
  choose `é`: an erase of 1 over the range of the `e` deletes the `b`). And a range that the input
  method took at one caret names other text once the caret is elsewhere (`e` held at the end of
  `abc`, a click at the same column of `wxyz`, `é` chosen: an erase of 1 deletes the `z`). Six rules
  keep the erase to the text that the input method saw:
  - the view erases only text that Lean sent: while its copy holds text that it added after Lean's
    last text, a replacement range erases nothing (`k` is 0) and a composition takes the place of
    nothing;
  - Lean sends its text after each step that had typed text, a replacement, a composition (its end
    included) or a move of the caret, also when the text did not change (`Composition.refreshes`,
    `Shell.imeDue`), and that ends the view's additions. A frame without a candidate rectangle
    (`Composition.rect?` is none: the caret out of the view, on a row shown in part, under a menu)
    sends the last rectangle and the empty text (`Composition.push?`), and that counts as a move; so
    the view gets the count at once, its copy names no text, and a range erases nothing. Lean sends
    its text only then and when the text or the rectangle changes, so a frame without such input
    sends nothing. The view dispatches AppKit's events in the poll at the
    start of a step (`ideil_native_pump`); the input method's calls can also come in the idle wait
    (`c/ideil_gui_idle.m` runs the run loop), which follows the frame and so Lean's text. So the
    input method's questions on a later poll see Lean's text when a frame with a candidate rectangle
    came between; questions in the same poll see the view's additions;
  - with its text Lean sends a count: the number of the view's text messages whose text the editor
    took, since the start (`Shell.imeTaken`). A message is one committed code point (a character
    word), one typed break or tab (the character word of U+000A or U+0009) or one erase message;
    the editor took a code point when the caret moved one code point along its line and the line
    grew by that code point's bytes, a replacement of `k` when the caret moved `k` back on its line,
    a typed break, without a selection, when the caret went to the next line and the buffer has one
    line more, and a typed tab, without a selection, when the caret moved right on its line and the
    line grew by one byte a column (`Composition.tookText`). The view counts the messages that it
    sends in the same unit, also text that never reaches Lean (a commit with Command, a control
    character). Lean reads every message of a step before it sends its text: the view gets AppKit's
    events in the poll at the start of a step and in the idle wait after the frame. (A run loop
    that a command runs inside the step, such as the Open panel's, can bring a message after Lean
    read the queue; Lean's text then reads as a drop, which costs a refused range and erases
    nothing.) So the difference of the two counts is the number of messages that the editor did not take. When it
    grew since Lean's last text, Lean dropped text. The input method can then take the range of the
    character before the caret as the view gives it now (in the dropped-key case: the `b`, which is
    real text). So after such text the view takes no replacement range, for committed or marked
    text, until a non-empty commit without a range; a press-and-hold starts with such a commit (the
    held letter), so the next one replaces again. The count does not read the text: a dropped
    letter after 64 of that letter before the caret (where Lean's 64 code points end the copy) stops
    ranges too. Text that the editor took, but not as one code point at the caret (typed text over a
    selection), counts as not taken and also stops ranges until that commit: a replacement is then
    an insert, which erases nothing. A difference that gets smaller (text that came to Lean from a
    test script, not from the view) says nothing;
  - **the caret moved by the view's own taken messages alone.** Lean's count is the messages taken
    less the moves of the caret, or changes of its line, that no taken message made
    (`Composition.count`, `Shell.imeMoved`): another active tab, another cursor, or the caret's line
    not the same object (`Composition.movedCaret`: an edit of that line, a reload, another editor
    group). The loop counts after each event and again before it sends its text, so a move between
    events (a reload, an engine's edit) counts too, and a move makes the next frame send the text
    (`Shell.imeDue`) also when the text and the rectangle are the same (a tab with the same text at
    the same place). A move thus reads as a dropped message: no range until a plain commit. A press
    in the view does the same at once (`ideil_native_pressed`), because the click moves the caret
    before Lean's next text says so; the press first commits marked text at the old caret and goes to
    the input method (`[inputContext handleEvent:]`, as NSTextView gives it, so press-and-hold's
    accent menu closes), and the click acts in any case, as in VS Code. Nothing reads the text for
    this, so two lines with the same text before the caret, or 64 code points or more before both
    carets (where both copies are 64 long), are told apart;
  - **no place, no text.** Lean's text where the editor does not have the caret (the quick pick, the
    find widget, the terminal: the text is empty) and the empty text of a frame without a candidate
    rectangle count as a move too (`Composition.push?`). The view's copy is then empty, so no range
    reaches text; when the caret is back, Lean's text makes the copy grow at its start, and a range
    that the input method took over its marked text before could reach the new text. The move keeps
    ranges refused until a plain commit;
  - so a range is taken only on a copy that the caret's own text made. In every state the view's copy
    is Lean's text before the caret, with the caret moved since the last plain commit by the view's
    taken messages alone, or the empty text after a counted move. The view's additions go at the end
    of its copy, up to 512 UTF-16 units (text past them is not added), so a range that the input
    method took before Lean's next text keeps its place; a typed break moves the start of the copy
    right, to the new line, and the copy is then all the view's addition, which no range erases.
    Lean's text, with the caret moved by the view's taken messages alone, moves the start only right
    (the copy is at most 64 code points before the caret; after a taken break it is the new line's
    text before the caret, which starts after the old line); a copy that grows at its start comes
    after a counted move. So a range taken before names the text it named or text after it: it
    covers less, never more.

  **What a refusal costs the user.** A refused range does not erase: the chosen letter goes in beside
  the base letter. For example, when text typed over a selection and the held key fall in one poll,
  the count says that the editor did not take the typed text, and the line reads `axeé` and not
  `axé`. Nothing else is erased; the user deletes the extra `e` by hand. After a click, a key that
  moves the caret or a tab switch, the same holds until the next plain commit: a press-and-hold
  starts with one (the held letter), so it replaces as usual, but a reconversion or a held range
  from before the move inserts beside the text instead of over it (a reconversion right after a
  click leaves the original text before the converted one). A click and the held key in one poll,
  or a move counted at the same frame as the held letter, refuse that hold's range too. A move while
  the caret is out of the view (File: Revert File, a reload) refuses a held range the same way:
  `abc`, `e` held, the caret scrolled away, File: Revert File, `é` chosen gives `abcé`
  (`tests/gui/inline_ime_check.sh` step 13). After the quick pick, the find widget or the terminal had
  the keys, a reconversion is refused until the next plain commit. This cost is
  chosen: an erase over text that is not in the document, or at another caret, would delete a real
  code point. Press-and-hold in the quick pick, the find widget or the terminal costs the same:
  Lean's text is empty there, so the accent menu's range erases nothing and the input gets `eé`, if
  the menu opens at all. After a typed line break, a range erases nothing until Lean's next text,
  because the view does not know the indentation that the editor put on the new line: a correction
  that dictation sends in the same event poll as the break inserts its words beside the words it
  meant to replace. Lean's next text comes with the frame after the break, so a correction in a
  later poll replaces as usual (`tests/gui/inline_ime_check.sh` step 16). A break that the editor
  did not take (a single-line input had the keys) counts as dropped, and ranges then wait for a
  plain commit.

  With a key that the chord dropped, the `é` that the user then chooses goes in at the caret and the
  `b` stays: `abé`, in each order of the calls (`tests/gui/inline_ime_check.sh` step 11, the native
  suite's checks). The `e` that the chord took is not put back: the chord took the key, as in VS Code,
  and the user chose `é`, which is inserted. `aé` (the `b` erased) is a defect. Whether macOS shows its
  accent menu after Lean's text without the `e` is not known from tests; `docs/hand-tests/native-input.md`
  checks it by hand (`abé`, or `ab` when no menu opens).
  Alternatives not taken: no additions in the view (the input method's questions in the same poll
  would then not see the typed letter, and with Lean slow, press-and-hold would read the letter
  before it); additions that keep the copy's last 64 code points (each addition moves the start, so a
  range taken before Lean's text names, after it, the code point before the dropped one); a
  comparison of Lean's text with the copy (the copy, or at 64 code points its end, means nothing
  dropped: a dropped letter after 64 of that letter goes unseen, because Lean sends no more than 64
  code points, and a suffix test alone misses it on short lines too; a caret moved in the same poll
  as typed text reads as a drop); two counts from Lean, the messages that it read and those that it
  dropped (Lean reads every message that the view sent before its text, so the view's own count and
  one count from Lean say the same); without a candidate rectangle, no push (the view kept the old
  caret's text with ranges allowed, and a held range erased at the new caret: `abc`, `e` held, the
  caret scrolled out of the view, File: Revert File, `é` chosen gave `abé`); without a rectangle, the
  editor's real text with the last rectangle (the text that comes back when the caret is in view
  again would be the same, but a press-and-hold on a row that the user does not see is not one to
  serve, and the empty text keeps the rule simple: no place, no text); for the caret, a comparison of Lean's text with the copy (two
  lines with the same text before the caret look the same, and text that a test script types
  through Lean reads as a move), a separate caret number from Lean (one more value through the C
  call, where the count already says "refuse"), and the press to the input method alone (a keyboard
  move or a tab switch sends nothing to the input method, and whether the accent menu closes is not
  testable here); taking ranges again on Lean's next text instead of the next plain commit (a second
  push without the letter, after a rectangle change, would let the range over the `b` erase it).

  Alternatives not taken for the replacement itself: a message
  with the line's absolute code-point index (the view needs only the text up to the caret, and its own
  index is consistent for the input method's questions); for a composition over text, the erase at
  once and the replaced text sent back as a commit on a cancel (the view would hold the replaced text
  as the truth for the length of the composition, a cancel would be an edit with its own undo step and
  a dirty mark, and a copy that Lean had changed meanwhile would put back the wrong text: keeping the
  text in the document until the commit leaves Lean's state the one source of truth).
- **The decoder.** `IdeilGui.Compose.decode` gives the events of the key and character words
  (`Keys.decodeEvents`) with an `Event.replace k` in the place of each erase word (`Compose.events`),
  then one `Event.compose` with the last composition of the frame: the composition is shown, not
  applied, so only the last one counts. The reducer keeps it in `State.composition` and changes
  nothing else. `Event.replace k` (`State.replaceBefore`) is text input, so it first cancels a
  pending chord (Cmd-K): VS Code's text input cancels a chord in progress, and the committed text
  that follows then goes into the text, not to the chord (a pending chord would take the
  replacement's Backspace keys and leave `eé`). It then works in one of two ways:
  - where the editor takes the text (`State.editorTakesText`), the selection goes and one delete
    removes exactly the code points from `col - min k col` to the caret on the caret's line
    (`editDelete` of that range). An editor Backspace is not one code point: in the leading spaces it
    deletes back to a 2-column stop, with a selection it deletes the selection, and at column 0 it
    joins the line to the one above; `k` of them could delete text that the input method did not
    name. The delete starts a new undo step and the typed text after it joins it
    (`Undo.replacing`), so one undo gives back the text before the replacement (press-and-hold: `e`),
    as the composition's commit, typed text, is one step. A typed Backspace then typed text stay two
    steps (`Undo.continues` is unchanged);
  - the inputs of the pixel chrome (the quick pick, the find widget, the inline name input) and the
    terminal get `k` Backspace keys through the path a typed Backspace takes: they hold no buffer
    with code-point positions (the terminal's text is the shell's), and their Backspace deletes one
    character.

  Alternative not taken: `k` Backspace key words in the erase word's place (the reducer cannot tell
  them from typed ones, so the replacement would be two undo steps). Theorems: `decode_marked` (a composition decodes to its event, the selection cut to the
  text, with the count of the code points it takes the place of) and `decode_taken` (a taken key word
  decodes to nothing, except Alt-`), `decode_replace` (two runs of words without bit 31, of any
  length, with an erase word between them decode to the first run's events, `Event.replace k`, then
  the second run's events: the replacement keeps its place) and `decode_plain` (words without bit 31 decode as
  `Keys.decodeEvents` decodes them), in `proofs/IdeilProofs/Gui/Compose.lean`; `decode_charWord`
  (`proofs/IdeilProofs/Gui/Keys.lean`: a character word decodes to nothing with Ctrl or Cmd, U+000A
  to `Event.typedBreak` and U+0009 to `Event.typedTab`, another control character to nothing, any
  other code point to typed text), which with `decode_plain` is about the function the GUI calls.
- **The frame.** `Ideil.UI.Composition.apply` puts the text into the cell row at the editor's caret
  (`editorCaret?`), in the editor's foreground on the caret cell's background, and moves the rest of
  the row to the right up to the right edge of the text area (cells past it are not shown; a wide glyph
  cut there is a blank). A thin underline is under the text and a thick one under the selected part
  (`Deco.hline`, drawn as chrome), and the caret is at the end of the selected part. A composition
  that takes the place of code points before the caret starts at their first cell, over them
  (`Composition.cutCells`, the cells of those code points as the editor draws them: the difference of
  two columns in the display map of the caret's line, so a tab and a concealed formula count as their
  cells; blanks fill the row when the composition is shorter). The document does not change.
- **One predicate for "the editor has the text".** `State.editorTakesText` holds when the editor
  has the focus, no overlay (a dialog, the quick pick, the inline name input) is open, the key
  reference is not shown, the find widget does not have the focus, and the active tab shows text
  with a caret (`DocKind.hasTextCaret`, which `editorCaret?` also reads). It decides the exact
  delete of a replacement, and with the caret checks (no input of the pixel chrome has the caret, the
  editor shows its caret) it is `Composition.beforeShown`, which decides the text before the caret
  that the input method reads, the composition shown in the line and the candidate window's place at
  it. So the text that the input method reads is the text that a replacement deletes. A pending chord
  does not count, because a replacement cancels it. Alternative not taken: two predicates, one per
  use (they can disagree, on a pending chord or the key reference, and the input method then
  replaces text that the editor does not delete). The work is linear in one row and in the composition, and only while there is one.
- **The candidate window.** `Composition.rect?` gives a rectangle in window points: the selected part
  of the composition, or all of it when no part is selected, or the caret's cell without a
  composition, one line high at the caret's point of the frame; the caret box of a pixel input when one
  has the caret; the terminal's cursor cell when the terminal panel has the focus. The loop sends it,
  with the text before the caret, to the view when either changes and after typed text, a
  replacement, a composition or a move of the caret (without a rectangle: the last one and the
  empty text) (`Backend.setImeRect`,
  `ideil_gui_set_ime_rect`), and `firstRectForCharacterRange:actualRange:` gives it to macOS for any
  range, converted to screen coordinates. The rectangle is pushed, not asked for: macOS asks on the
  main thread, and an answer from Lean there would be a call from the main thread into the Lean thread,
  which the GUI never makes (the Lean thread waits on the main thread for every AppKit call). Pushing
  costs one call when the caret moves and none per frame otherwise; the answer is the rectangle of the
  last frame drawn, which is where the user sees the caret. macOS asks for the rectangle right after
  a change of the marked text, before Lean has drawn it, so that answer is one frame old; when Lean's
  next rectangle comes, the view tells the input context (`invalidateCharacterCoordinates`) and macOS
  asks again, so the candidate window moves to the new place one frame later. An answer computed in
  the view from the marked text would need the cell widths that only Lean knows.

What is not done: the marked text is drawn only in the editor. The quick pick, the find widget, the
inline name input and the terminal panel place the candidate window at their caret, but show no
inline text while the user composes: the text appears when it is committed. A click on the
composition commits it (as VS Code does), and does not move a clause.

## The hidden window and test input

A hidden window is opened only in a background instance (`IDEIL_GUI_BACKGROUND=1`): `c/ideil_gui_bg.m`
keeps the app from ever activating (its activation calls do nothing, its policy is Prohibited), parks
every window transparent, click-through and at x, y < -20000 as it is ordered in, gives the app a private
pasteboard and holds App Nap off. The native window itself only marks the window hidden, which is what lets test
input reach it; the GUI's scripted runs and `ideil-native-test` (which `tests/gui/native_view.sh`
starts as a background instance) share the one mode, and the test checks that the window is on no
screen. Test input (`c/ideil_native_inject.m`, declared in `LeanTests/NativeView.lean`, so no module
of the product holds the hook; `c/ideil_native_inject_ime.m` takes its `mark`, `unmark`, `markover`,
`commit`, `before`, `took`, `moved`, `script`, `taken` and `text` lines, which call the view's text input as an input
method does (`mark` and `markover` without a text send the empty marked text, `markover` over the code
units before the caret; a text `u:<hex>,…` gives UTF-16 units, so a commit can hold a line feed), set the text before the caret that Lean sends (with the count of a step that took every
text message, took some of them, or moved the caret by other input), make the next key's input method commit text and give
`insertNewline:` back, as a dead key's accent then Return does: AppKit gives posted events no dead
key's commit (`script !<text>` sends the empty marked text first, as an input method may end a
composition on Control-J before its commit), and with `taken` make the next key's input method take it and send no command back,
committing text over the code units before the caret, as press-and-hold's accent menu does on Return
or a digit, or nothing, as for an arrow; `text` gives `c/ideil_native_text.c` a commit with given
modifiers over given code points, with no rule of the view first, so a check sees that its words never
outgrow its count; `doc` reads the document the input method sees and
`refusals` the refused commits, through `c/ideil_native_inject_doc.m`) posts real `NSEvent`s into the process's own queue (`postEvent:`), so the
poll dispatches them through AppKit as the window server's: key, flags and mouse events from `NSEvent`'s
makers; a middle button through a `CGEvent` copy (only it can set the button number); a scroll event as
a motion event made at the point and turned into a scroll (`NSEvent` has no maker for scroll events,
and one made from a new `CGEvent` gets no point in the window). Nothing leaves the process and the app
is never activated; a line is refused unless the window is the hidden one, so no posted input reaches a
window on a screen (input to a visible window stays with the guarded tools and the GUI lock). A posted
key without characters gets its text from the keyboard layout in use, as a real key does: the key
checks compare key words only, and the dead-key check posts the composed text itself on a layout other
than US or ABC. A `focus` line acts at once; a posted event acts when the poll dispatches it.

The GUI's own test input: `IDEIL_GUI_INJECT`'s `tap` and other lines post to the editor window
(`c/ideil_gui_inject*.m`; the visible window under the GUI lock too; `mark`, `markrep`, `commit`,
`unmark`, `replace`, `markover` and `rect` call the view's text input as an input method does and log the
candidate window's rectangle (a CR in a `commit` line stays in its text, a line break outside a key event); `keych` can hold Command), and its `wheel` lines go into the
view's queue as `scrollWheel:` hands them over (`c/ideil_gui_ninput.m`); a `pinch` line does so for
`magnifyWithEvent:`.

The test program links the GUI's main-thread loop (`c/ideil_gui_main.c`), its start-up and idle wait,
the background instance (`c/ideil_gui_bg.m`, `c/ideil_gui_watch.m`), and `c/ideil_native_alone.c` in
place of the cell-run queue and the live-resize flag (the parts that draw).

## The GUI on the native view

`IdeilGui.Native` binds the GUI's C calls; `c/ideil_gui_nwin.m` and `c/ideil_gui_ninput.m` define the
window and input calls among them. The window opens with the Metal layer, a minimum of 640 × 420
points, centred, a backing store of one pixel a point under `IDEIL_GUI_SCALE=1`; the poll is
`ideil_native_pump`; the keys are the queue's words (each with its own event's modifiers); the close
button, the title and the size are the native window's; the refresh rate is `NSScreen`'s
`maximumFramesPerSecond` for the pace (a kqueue timer, `docs/design/frame-pacing.md`); the clipboard is
`NSPasteboard`, the pointer shape `NSCursor` (set again when the pointer moves); a size or scale change
calls the live frame. Text input is committed text only.

## The Metal backend

`c/ideil_r_metal*` implement `c/ideil_r.h` and hold no policy: no snapping, layout or caching.

- **Recording.** Each call becomes vertices in one array (two triangles a quad: a textured quad's
  coordinates and mirroring, a rectangle's white quad, a line's quadrilateral, the rounded box's four
  vertices with its shape packed in the vertex), grouped into draws (one texture, sampler and scissor)
  and passes (one target, cleared first or not). `c/ideil_r_metal_rec.c` and `c/ideil_r_metal_prim.c`
  are plain C. The clip stack, its meet, its cut to whole units and its depth of eight are
  `c/ideil_r.h`'s; the scissor is in device pixels.
- **Flush.** `ideil_r_flush` copies the array into one vertex buffer and encodes every pass into one
  command buffer, which it commits. A readback waits for that command buffer and sees only what was
  flushed. A freed texture is kept until the next commit, after which the command buffer holds it.
- **Shaders.** One fragment shader draws every primitive (`c/ideil_r_metal_msl.c`, the Metal Shading
  Language, compiled when the backend starts with safe maths; the Command Line Tools have no Metal
  compiler, so no `.metal` file can be compiled at build time): a texture times a colour, or a rounded
  box by its signed distance per device pixel (a fill, an outline inside the box as CSS borders are, or
  CSS's `box-shadow: 0 0 blur` outside it, with erf by an approximation). Blending is
  src × a + dst × (1 − a) on all four channels, in `RGBA8Unorm` targets and a `BGRA8Unorm` window: on
  the encoded values. When the shaders do not compile, the backend draws nothing and says so on
  stderr (a pipeline made of no function would abort the process).
- **Targets and textures.** Rows from the top for every texture and target (no flip); grey and alpha
  texels are `RG8Unorm` read through the swizzle (r, r, r, g); storage shared with the CPU, so an
  update and a readback are copies (an update waits for the last commit first); trilinear sampling
  makes the texture again with its mipmap levels, generated on the GPU. `texture_new` and `target_new`
  give NULL on a failure.
- **The window.** The frame is drawn into a texture of the view's pixel size; `ideil_r_present` copies it
  into the layer's next drawable and presents that. So the window's readback and the live layer's
  copy (`ideil_r_readback_surface`) read a frame that stays, and a window that is not visible takes no
  drawable (a hidden window's `nextDrawable` would wait). The drawable's size follows the texture.
  When the window becomes visible again (uncovered, restored from the Dock, ordered in: AppKit's
  occlusion notification), the backend presents the texture: a frame flushed while the window was not
  visible was not presented, and the window would otherwise show the frame from before it was covered,
  marks included, until the next frame. The texture is always a whole frame there (the notification
  comes in the event poll, between frames), so presenting it needs nothing from Lean.
  `tests/gui/uncover_check.sh` checks it in captures.
- **Colour.** The layer is `BGRA8Unorm` with its colour space set to none (untagged; a new
  `CAMetalLayer` is tagged sRGB until it is set): the window server shows its
  values as the display's own, with no colour matching: the theme's values reach the display as they
  are, as on an OpenGL surface (the same bytes on 12 swatches). `docs/measurements/metal-colour.md` has
  the measurement that decided it: greys, black, white and blends are the same either way, but an sRGB
  tag moves saturated colours by up to 55 a channel on this display.
- **Images.** The decoder is ImageIO (`c/ideil_native_image.m`). Shots are written in Lean
  (`IdeilGui/Shot.lean`): the C side reads the window, the canvas or the 2x target back and keeps the
  pixels (`c/ideil_gui_win.c`), and PILean's PNG encoder writes them, with no colour chunk; a web
  page's snapshot is drawn into a window shot with PILean's decoder, a bilinear resize and its
  `alphaComposite`. The same pixels give the same bytes every time.

The goldens are this backend's bytes; a run's shots differ from them only in the time the status
bar's check card shows, which each run measures and the suite masks (`docs/measurements/metal-goldens.md`).

## The 3D pass

The backend also draws meshes with a depth buffer into 3D targets, which a frame shows as textures.
Each draw is committed in a command buffer of its own before the frame is composed. The seam, the
command-buffer order, the caps, the checks and the measurements are in `pass3d.md`.

## Alternatives not taken

- **Marked text drawn by the view.** An `NSTextView` or a drawn overlay in Objective-C would hold
  policy (where, how it is underlined, what moves) outside Lean and could not move the line's text.
- **The marked text kept in the GUI shell only.** It is part of what the frame shows, and the frame is
  a pure function of the state (`Draw.frame`), which the live resize and the probes draw too.
- **The view asking Lean for the caret's rectangle.** See "The candidate window" above: a call from the
  main thread into the Lean thread. A rectangle per character range would need it.
- **Dropping the key word in C when the input method takes the key.** The view cannot know whether
  the input method takes a key until the key was interpreted, the Alt-` rule is policy, and a word
  withdrawn in Lean leaves the key words as they are.
- **A key taken only while text is marked.** Press-and-hold's accent menu marks no text: Return,
  a digit and the arrows then reached the key map as well as the input method.

- **Drawing straight into the drawable.** A readback after the present, the live layer's copy and a
  hidden window (whose `nextDrawable` waits for a drawable the window server never frees) all need a
  frame that stays; the copy into the drawable costs one blit a frame.
- **A new frame from Lean when the window is uncovered** (a request through the main-thread job queue).
  The kept texture is already the newest frame Lean drew, so a present shows the same picture with
  no Lean work and no new policy in the loop.
- **An sRGB pixel format** (`BGRA8Unorm_sRGB`). Blending would be on linear values, and the goldens
  would change.
- **An sRGB-tagged layer.** It colour-matches the theme's colours to the display, as a web page's are,
  and shifts saturated colours (measured: up to 55 a channel); the untagged layer keeps the colours the
  themes were made with.
- **The key table in C, or the raw macOS key code in the word.** A C table is policy outside Lean; a raw
  code would change the key word, and with it the decoders and their theorems. The map is Lean data
  that C reads once.
- **Lean applying the map to each word.** The C side would still have to know which keys repeat, and
  the words would differ from those the theorems are about until Lean rewrote them.
- **Injecting scroll events by a `CGEvent` with a window number.** It needs an undocumented field, and
  the event still gets no point in the window.
- **Drawing every image into an sRGB bitmap.** It colour-matches (a profile changes the bytes) and
  rounds partly transparent pixels through premultiplied alpha.
- **PNG files from ImageIO in C.** `CGImageDestination` would write them in a few lines of
  Objective-C, but the pictures of IDEiL are PILean's already, and its encoder writes the shots in Lean
  with no new native code. It is slower (about 1.3 s for a 2400 × 1600 shot, against about 0.3 s), which
  only the test build's shots pay.

## What later work adds

- **The display link.** Pacing by `CADisplayLink` in place of the kqueue timer, measured against it.

## Measurements

`docs/measurements/inline-ime.md`: the typing cost with marked text shown (the parity runner's rows of live
resize, keys and the large file).

`docs/measurements/native-view.md`: the time from an event's arrival to the Lean thread's drain on the
test program. `docs/measurements/port-parity.md`: the switched app against the figures measured before
Metal.
