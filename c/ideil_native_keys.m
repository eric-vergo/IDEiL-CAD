/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
 * The native view's keys. A key press or repeat goes to the queue by its macOS key code (the map from Lean
 * turns it into the key number, IdeilGui.NativeKeys), then to AppKit's text input (c/ideil_native_mark.m,
 * which also takes the committed and the marked text). A release gives no word (the editor reads presses
 * only), only an arrival stamp; a modifier key gives a press when it goes down (its flag on, that key not
 * held), and the keys held are forgotten and the marked text is committed when the window loses the focus,
 * so the first press after Cmd-Tab away and back is not lost. Main thread. Objective-C (ARC): NSEvent is
 * AppKit API. */
#ifdef __APPLE__
#import <Cocoa/Cocoa.h>
#include "ideil_native.h"
static unsigned g_held;  /* the modifier keys held: bit k for macOS key code 54 + k (54 right Command .. 63 Fn) */
@implementation IdeilView (Text)
/* A press or repeat to the queue, then to the text input (c/ideil_native_mark.m); the arrival stamps it.
 * A key with Command (a command of the key map: the menus claim no key of the editor) commits marked text
 * first, so the command acts on the text. */
- (void)keyDown:(NSEvent *)e {
  uint32_t m = ideil_native_mods(e.modifierFlags);
  if (m & 8) ideil_native_mark_commit();
  ideil_native_interpret(self, e, ideil_native_key(e.keyCode, e.ARepeat, m, e.timestamp));
}
- (void)keyUp:(NSEvent *)e { ideil_native_note(e.timestamp, 0); }  /* a release: stamped only */
/* A modifier key: a press when its flag is on and that key was not held (so a
 * right Shift goes down while the left is held), a release otherwise. */
- (void)flagsChanged:(NSEvent *)e {
  static const NSEventModifierFlags of[10] = {NSEventModifierFlagCommand, NSEventModifierFlagCommand,
    NSEventModifierFlagShift, NSEventModifierFlagCapsLock, NSEventModifierFlagOption, NSEventModifierFlagControl,
    NSEventModifierFlagShift, NSEventModifierFlagOption, NSEventModifierFlagControl, NSEventModifierFlagFunction};
  unsigned k = e.keyCode - 54u; NSEventModifierFlags f = e.modifierFlags;
  int down = k < 10 && (f & of[k]) && !(g_held >> k & 1);
  if (k < 10) g_held = down ? g_held | 1u << k : g_held & ~(1u << k);
  if (down) ideil_native_key(e.keyCode, 0, ideil_native_mods(f), e.timestamp);
  else ideil_native_note(e.timestamp, 0);
}
@end
/* No key held, and the marked text committed (the focus went, or the window closes). */
void ideil_native_keys_reset(void) { g_held = 0; ideil_native_mark_commit(); }
#endif
