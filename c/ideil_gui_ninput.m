/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
 * The GUI's mouse, clipboard and pointer on the native view: the pointer records come from the view's
 * queue (c/ideil_native_pointer.c) in canvas pixels, the points scaled by the canvas's width over the
 * window's (under IDEIL_GUI_SCALE=2 on a 1x display that is 2, not the backing
 * scale); the queue's arrival stamps go to the frame trace; after the window moved or resized under a still
 * pointer, the pointer's place now is a motion record (not under a step script). The clipboard is the general
 * pasteboard (a background instance's is private, c/ideil_gui_bg.m), the pointer shape an NSCursor, set
 * again when the pointer moves. The candidate window of an input method goes where Lean says. The wheel
 * and pinch injection's delivery (c/ideil_gui_wheelinj.c) goes into the queue as the view's own events do. Main
 * thread via MAIN (c/ideil_gui_main.c). Objective-C (ARC): NSPasteboard, NSCursor and NSWindow are AppKit
 * API. */
#ifdef __APPLE__
#import <Cocoa/Cocoa.h>
#include "ideil_gui.h"
#include "ideil_native.h"
void ideil_gui_stamp_add(uint64_t first, unsigned n, unsigned nw); void ideil_gui_stamp_take(void);  /* c/ideil_gui_trace.c */
static NSCursor *g_cursor;
static NSWindow *win(void) { return (__bridge NSWindow *)ideil_native_window(); }  /* the editor window, nil before */
/* Whether the window's position or size changed since the last call (never on the first). */
int ideil_gui_frame_changed(void) {
  static NSRect last; static int seen; NSRect f = win() ? win().frame : NSZeroRect;
  int ch = seen && !NSEqualRects(f, last); last = f; seen = 1; return ch;
}
/* The pointer in content points from the top-left; 1 when it is inside the content. */
int ideil_gui_pointer_now(double *x, double *y) {
  NSView *v = win().contentView; if (!v) return 0;
  NSPoint p = [v convertPoint:win().mouseLocationOutsideOfEventStream fromView:nil]; *x = p.x; *y = p.y;
  return NSPointInRect(p, v.bounds);
}
/* Events since the last frame, a record of 10 words each (IdeilGui.Mouse), in canvas pixels. */
LEAN_EXPORT lean_obj_res ideil_gui_mouse(void) {
  __block lean_object *a = lean_mk_empty_array();
  MAIN(uint64_t f; unsigned n, nw; ideil_native_stamps_take(&f, &n, &nw); ideil_gui_stamp_add(f, n, nw); ideil_gui_stamp_take();
    int pw, ph; ideil_r_window_points(&pw, &ph); double k = g_w && pw ? (double)g_w / pw : 1;
    a = ideil_native_drain_mouse(a, k);
    if (ideil_native_moved()) [g_cursor set];
    double nx, ny; int now = !ideil_native_moved() && ideil_gui_frame_changed() && !ideil_gui_scripted() ? ideil_gui_pointer_now(&nx, &ny) : -1;
    if (now == 1) a = ideil_gui_push_rec(a, (uint32_t[10]){1, 5 | 3u << 3, nx > 0 ? (uint32_t)(nx * k) : 0, ny > 0 ? (uint32_t)(ny * k) : 0});
    if (now == 0) a = ideil_gui_push_rec(a, (uint32_t[10]){1, 5 | 3u << 3 | 1u << 24}););
  return lean_io_result_mk_ok(a);
}
/* The clipboard as UTF-8 text; "" when empty or not text. */
LEAN_EXPORT lean_obj_res ideil_gui_clipboard_get(void) {
  __block lean_object *s = NULL;
  MAIN(NSString *t = [NSPasteboard.generalPasteboard stringForType:NSPasteboardTypeString]; s = lean_mk_string(t.UTF8String ?: ""););
  return lean_io_result_mk_ok(s);
}
LEAN_EXPORT lean_obj_res ideil_gui_clipboard_set(b_lean_obj_arg text) {  /* UTF-8 text to the clipboard */
  NSString *t = @(lean_string_cstr(text)) ?: @"";
  MAIN(NSPasteboard *p = NSPasteboard.generalPasteboard; [p clearContents]; [p setString:t forType:NSPasteboardTypeString];);
  return lean_io_result_mk_ok(lean_box(0));
}
/* Pointer shape: 0 default, 1 I-beam, 2 resize east-west, 3 pointing hand, 4 resize north-south. */
LEAN_EXPORT lean_obj_res ideil_gui_set_cursor(uint32_t kind) {
  MAIN(NSCursor *c[5] = {NSCursor.arrowCursor, NSCursor.IBeamCursor, NSCursor.resizeLeftRightCursor,
      NSCursor.pointingHandCursor, NSCursor.resizeUpDownCursor};
    g_cursor = c[kind < 5 ? kind : 0]; [g_cursor set];);
  return lean_io_result_mk_ok(lean_box(0));
}
/* Where the input method's candidate window goes: x y w h in window points from the top-left, the text
 * before the caret, and the count of the view's text messages whose text the editor took (Lean's
 * Ideil.UI.Composition.rect?, before and tookText; c/ideil_native_doc.m). */
LEAN_EXPORT lean_obj_res ideil_gui_set_ime_rect(uint32_t x, uint32_t y, uint32_t w, uint32_t h,
    b_lean_obj_arg before, uint32_t taken) {
  MAIN(ideil_native_set_caret(x, y, w, h, lean_string_cstr(before), taken););
  return lean_io_result_mk_ok(lean_box(0)); }
/* The wheel and pinch injection (test build, main thread), as the view hands its events to the queue: the
 * pointer to content point (x, y); one scroll event's offsets (lines, or 0.1 x points when precise) or, with
 * `pinch`, the change of size dx, and AppKit's phase. */
void ideil_gui_wheel_at(double x, double y) { ideil_native_motion(x, y, 0, NSProcessInfo.processInfo.systemUptime); }
/* One scroll event or pinch, see above. */
void ideil_gui_wheel_one(double x, double y, double dx, double dy, int precise, int phase, int pinch) {
  double t = NSProcessInfo.processInfo.systemUptime;
  if (pinch) ideil_native_pinch(x, y, dx, 0, phase, t); else ideil_native_scroll(x, y, dx, dy, 0, phase, precise, t); }
#endif
