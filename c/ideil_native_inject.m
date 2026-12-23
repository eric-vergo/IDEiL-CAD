/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
 * Test input for the native view (the test executables only): one line posts real NSEvents into this
 * process's own event queue, addressed to the native window, so the next poll dispatches them through
 * AppKit to the view as the window server's would; nothing leaves the process and the app is never
 * activated. Refused (0) unless the window is the hidden one (never on a screen): a window on the
 * screen takes no posted input. Points are content points from the top-left; mods are
 * the key words' bits (1 Shift, 2 Control, 4 Option, 8 Command). The lines:
 *   key <code> <mods> <rep> [<text>] a key press (rep 1: a repeat) of macOS key code `code`, with `text`
 *   keyup <code> <mods>              its release
 *   flags <code> <mods>              a modifier key: the flags are now `mods`
 *   down|up <x> <y> <button> <mods>  a button edge (0 left, 1 right, 2 middle)
 *   move|drag <x> <y> <button> <mods>
 *   wheel <x> <y> <dx> <dy> <p|l> <phase> [mods]  a scroll event: points of a precise device (p) or lines (l);
 *                                    Core Graphics' phase, plus 256 times its momentum phase
 *   focus <0|1>                      the window resigns or becomes key, as when another app comes in front
 *   close                            the close button pressed (performClose:)
 *   host <x> <y> <w> <h>             a subview over that rect that takes its own clicks (a web view's host)
 *   mark, unmark, markover, commit, before, took, moved, script, taken  an input method's calls
 *                                    (c/ideil_native_inject_ime.m)
 * Any thread. Objective-C (ARC): NSEvent and CGEvent are AppKit and Core Graphics API. */
#ifdef __APPLE__
#import <Cocoa/Cocoa.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "ideil_native.h"
void ideil_gui_on_main(void (^b)(void));  /* c/ideil_gui_main.c */
int ideil_native_inject_ime(const char *line);  /* c/ideil_native_inject_ime.m */
static NSEventModifierFlags flags(int m) {  /* the key words' bits -> AppKit's flags */
  return (m & 1 ? NSEventModifierFlagShift : 0) | (m & 2 ? NSEventModifierFlagControl : 0) |
    (m & 4 ? NSEventModifierFlagOption : 0) | (m & 8 ? NSEventModifierFlagCommand : 0); }
static double now(void) { return NSProcessInfo.processInfo.systemUptime; }  /* an event's timestamp */
/* A key event of type t into the queue. */
static void key(NSEventType t, NSWindow *w, int code, int m, NSString *s, BOOL rep) {
  [NSApp postEvent:[NSEvent keyEventWithType:t location:NSZeroPoint modifierFlags:flags(m) timestamp:now()
    windowNumber:w.windowNumber context:nil characters:s charactersIgnoringModifiers:s isARepeat:rep
    keyCode:(unsigned short)code] atStart:NO];
}
/* A mouse event of type t at window point p (button b: AppKit's number, which only a CGEvent can set). */
static NSEvent *mouse(NSEventType t, NSWindow *w, NSPoint p, int m, int b) {
  NSEvent *e = [NSEvent mouseEventWithType:t location:p modifierFlags:flags(m) timestamp:now() windowNumber:w.windowNumber
    context:nil eventNumber:0 clickCount:1 pressure:t == NSEventTypeLeftMouseUp ? 0 : 1];
  if (b < 2 || !e) return e;
  CGEventRef c = CGEventCreateCopy(e.CGEvent); CGEventSetIntegerValueField(c, kCGMouseEventButtonNumber, b);
  e = [NSEvent eventWithCGEvent:c]; CFRelease(c); return e;
}
/* A scroll event at window point p: a motion event made there, turned into a scroll (NSEvent has no maker of
 * scroll events, and one made from a new CGEvent gets no point in the window). Precise: point deltas and a
 * phase, as a trackpad gives; else line deltas, as a wheel's notches. */
static NSEvent *wheel(NSWindow *w, NSPoint p, double dx, double dy, int precise, int phase, int mods) {
  CGEventRef c = CGEventCreateCopy(mouse(NSEventTypeMouseMoved, w, p, mods, 0).CGEvent);
  CGEventSetType(c, kCGEventScrollWheel); CGEventSetIntegerValueField(c, kCGScrollWheelEventIsContinuous, precise);
  if (precise) { CGEventSetIntegerValueField(c, kCGScrollWheelEventPointDeltaAxis1, (int64_t)dy);
    CGEventSetIntegerValueField(c, kCGScrollWheelEventPointDeltaAxis2, (int64_t)dx);
    CGEventSetIntegerValueField(c, kCGScrollWheelEventScrollPhase, phase & 255);
    CGEventSetIntegerValueField(c, kCGScrollWheelEventMomentumPhase, phase >> 8); }
  else { CGEventSetDoubleValueField(c, kCGScrollWheelEventFixedPtDeltaAxis1, dy);
    CGEventSetDoubleValueField(c, kCGScrollWheelEventFixedPtDeltaAxis2, dx); }
  NSEvent *e = [NSEvent eventWithCGEvent:c]; CFRelease(c); return e;
}
/* One line (see the header); 1 when it was posted. */
int ideil_native_inject_line(const char *line) {
  __block NSWindow *w = nil; __block NSRect cv;
  ideil_gui_on_main(^{ w = (__bridge NSWindow *)ideil_native_window(); cv = w.contentView.frame; });
  if (!w || !ideil_native_hidden()) return 0;
  int code, m = 0, b, ph, on, rep; double x, y, dx, dy; char text[256] = "", u;
  if (sscanf(line, "key %d %d %d %255s", &code, &m, &rep, text) >= 3) {
    key(NSEventTypeKeyDown, w, code, m, @(text) ?: @"", rep == 1); return 1; }
  if (sscanf(line, "keyup %d %d", &code, &m) == 2) { key(NSEventTypeKeyUp, w, code, m, @"", NO); return 1; }
  if (sscanf(line, "flags %d %d", &code, &m) == 2) { key(NSEventTypeFlagsChanged, w, code, m, @"", NO); return 1; }
  if (!strncmp(line, "close", 5)) { ideil_gui_on_main(^{ [w performClose:nil]; }); return 1; }
  if (sscanf(line, "focus %d", &on) == 1) {
    ideil_gui_on_main(^{ if (on) [w becomeKeyWindow]; else [w resignKeyWindow]; }); return 1; }
  if (ideil_native_inject_ime(line)) return 1;
  if (sscanf(line, "host %lf %lf %lf %lf", &x, &y, &dx, &dy) == 4) {
    ideil_gui_on_main(^{ NSButton *h = [NSButton buttonWithTitle:@"" target:nil action:nil];
      h.frame = NSMakeRect(x, y, dx, dy); [w.contentView addSubview:h]; }); return 1; }
  NSEvent *e = nil;
  if (sscanf(line, "wheel %lf %lf %lf %lf %c %d %d", &x, &y, &dx, &dy, &u, &ph, &m) >= 6)
    e = wheel(w, NSMakePoint(x, cv.size.height - y), dx, dy, u == 'p', ph, m);
  char op[8] = "";
  if (!e && sscanf(line, "%7s %lf %lf %d %d", op, &x, &y, &b, &m) != 5) return 0;
  NSEventType down[3] = {NSEventTypeLeftMouseDown, NSEventTypeRightMouseDown, NSEventTypeOtherMouseDown},
    up[3] = {NSEventTypeLeftMouseUp, NSEventTypeRightMouseUp, NSEventTypeOtherMouseUp},
    drag[3] = {NSEventTypeLeftMouseDragged, NSEventTypeRightMouseDragged, NSEventTypeOtherMouseDragged};
  if (!e && b >= 0 && b <= 2) {
    NSEventType t = !strcmp(op, "down") ? down[b] : !strcmp(op, "up") ? up[b] : !strcmp(op, "drag") ? drag[b] :
      !strcmp(op, "move") ? NSEventTypeMouseMoved : 0;
    if (t) e = mouse(t, w, NSMakePoint(x, cv.size.height - y), m, b);  /* window coordinates (bottom-left) */
  }
  if (e) [NSApp postEvent:e atStart:NO];
  return e != nil;
}
/* From Lean (the test program's `inject`, LeanTests/NativeView.lean): one line, true when posted. */
LEAN_EXPORT lean_obj_res ideil_native_inject(b_lean_obj_arg line) {
  return lean_io_result_mk_ok(lean_box(ideil_native_inject_line(lean_string_cstr(line)) ? 1 : 0));
}
#endif
