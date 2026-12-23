/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic) */
/* Declarations shared by the native view's files (c/ideil_native_*.m, c/ideil_native_queue.c, c/ideil_native_pointer.c): the window
 * and view of AppKit, and the queues that pack their events into the key words of IdeilGui.Keys and the
 * pointer records of IdeilGui.Mouse. Declarations only; each function is documented where it is defined.
 * Modifiers are passed in the bits of GLFW's numbering that the key words use (1 Shift, 2 Control,
 * 4 Option, 8 Command; IdeilGui.NativeKeys).
 * Points are the view's points from its top-left corner. Times are NSEvent timestamps (seconds of
 * CLOCK_UPTIME_RAW); the queue turns them into the trace clock (CLOCK_MONOTONIC_RAW, ns). Every
 * function belongs to the main thread, except where its definition says otherwise. C: the queue's
 * part is plain C, so the GUI's C files can call it. */
#ifndef IDEIL_NATIVE_H
#define IDEIL_NATIVE_H
#ifdef __APPLE__
#include <stdint.h>
#include <stddef.h>
#include <lean/lean.h>
/* c/ideil_native_queue.c: the key map, the keys in, the words and the arrival stamps out. */
void ideil_native_set_map(const uint8_t *bytes, size_t n); void ideil_native_note(double ts, int wheel);
int ideil_native_key(unsigned mac, int repeat, uint32_t mods, double ts);
int ideil_native_push(const uint32_t *w, size_t n); int ideil_native_pop(uint32_t *w); size_t ideil_native_room(void);
uint32_t ideil_native_keymods(uint32_t mods);
lean_object *ideil_native_drain_keys(lean_object *a); lean_object *ideil_native_drain_stamps(lean_object *a);
void ideil_native_stamps_take(uint64_t *first, unsigned *n, unsigned *nw);
/* c/ideil_native_pointer.c: the pointer's events in, their records out; whether it moved; forgotten at a close. */
void ideil_native_button(int b, int down, double x, double y, uint32_t mods, double ts);
void ideil_native_motion(double x, double y, uint32_t mods, double ts);
void ideil_native_scroll(double x, double y, double dx, double dy, uint32_t mods, int phase, int precise, double ts);
void ideil_native_pinch(double x, double y, double mag, uint32_t mods, int phase, double ts);
lean_object *ideil_native_drain_mouse(lean_object *a, double k); int ideil_native_moved(void);
void ideil_native_pointer_reset(void);
/* c/ideil_native_text.c: committed text with its erase message, the hold while a key is with the input method,
 * a refused commit counted and traced. */
int ideil_native_put(const uint32_t *w, size_t n);
void ideil_native_hold(int k); void ideil_native_refuse(size_t u, unsigned k, const char *why);
void ideil_native_release(uint32_t first, int late);
size_t ideil_native_kept(const uint32_t *cps, size_t n, uint32_t mods);
size_t ideil_native_breaks(const uint32_t *cps, size_t n, uint32_t mods);
int ideil_native_text(const uint32_t *cps, size_t n, unsigned k, uint32_t mods, int brk, double ts);
/* c/ideil_native_clock.c: an uptime clock time on the trace clock (any thread). */
uint64_t ideil_native_trace_ns(double s);
/* c/ideil_native_window.m: the window (one at a time), its state, the event poll. */
int ideil_native_window_open(int w, int h, const char *title, int hidden);
void *ideil_native_window(void);
int ideil_native_hidden(void);
void ideil_native_pump(void);
void ideil_native_state(uint32_t out[8]);
void ideil_native_close(void); void ideil_native_resize(int w, int h, int keep_min);
/* c/ideil_native_view.m: the hooks a drawing backend and the GUI set (NULL: none), the view's size, a host view. */
void ideil_native_set_layer_maker(void *(*make)(void));
void ideil_native_set_resized(void (*fn)(void)); void ideil_native_resized(void);
void ideil_native_keys_reset(void);  /* c/ideil_native_keys.m: no key held, no marked text (the focus went) */
/* c/ideil_native_mark.m: the marked text committed, or ended; c/ideil_native_doc.m: Lean's caret rectangle, its text
 * and its count of the view's text messages that the editor took; a press in the view (ranges refused). */
void ideil_native_mark_commit(void); void ideil_native_mark_end(void);
void ideil_native_set_caret(double x, double y, double w, double h, const char *before, uint32_t taken);
void ideil_native_pressed(void);
int ideil_gui_background(void);  /* c/ideil_gui_bg.m (the product: c/ideil_gui_nohooks.c, always 0) */
void *ideil_native_view_new(double w, double h);
/* c/ideil_native_image.m: an image file's bytes decoded to RGBA8 with straight alpha (malloc'd). */
int ideil_native_decode(const void *bytes, size_t n, unsigned char **px, int *w, int *h);
#ifdef __OBJC__
#import <Cocoa/Cocoa.h>
/* c/ideil_native_view.m: the view and AppKit's modifiers in those bits; c/ideil_native_keys.m: its keys;
 * c/ideil_native_mark.m and c/ideil_native_answers.m: its text input (the protocol's methods in the two). */
@interface IdeilView : NSView
- (void)pixels:(uint32_t *)w height:(uint32_t *)h scale:(double *)s;  /* its size in device pixels */
@end
@interface IdeilView (Text)
@end
@interface IdeilView (Compose) <NSTextInputClient>
@end
@interface IdeilView (Document)
/* The input method's questions, answered in c/ideil_native_answers.m: markedRange, selectedRange,
 * validAttributesForMarkedText, attributedSubstringForProposedRange, firstRectForCharacterRange,
 * characterIndexForPoint. */
- (NSRange)markedRange;
- (NSRange)selectedRange;
- (NSArray<NSAttributedStringKey> *)validAttributesForMarkedText;
- (NSAttributedString *)attributedSubstringForProposedRange:(NSRange)r actualRange:(NSRangePointer)a;
- (NSRect)firstRectForCharacterRange:(NSRange)r actualRange:(NSRangePointer)a;
- (NSUInteger)characterIndexForPoint:(NSPoint)p;
@end
uint32_t ideil_native_mods(NSEventModifierFlags f);
void ideil_native_interpret(NSView *v, NSEvent *e, int k);  /* c/ideil_native_mark.m: a key to the input method */
NSString *ideil_native_marked(NSRange *sel);  /* c/ideil_native_mark.m: the marked text and its selection */
uint32_t ideil_native_cps(NSString *t, NSUInteger a, NSUInteger b);  /* c/ideil_native_answers.m */
unsigned ideil_native_replaced(NSRange r, NSString *s, size_t c);
void ideil_native_uncut(void); void ideil_native_newline(NSString *s);
/* c/ideil_native_commit.m: committed text, with the modifiers and whether the view has a key event. */
void ideil_native_commit(NSString *s, NSRange r, uint32_t m, double ts, int key);
/* c/ideil_native_doc.m, for c/ideil_native_answers.m: where the marked text starts, the text before the caret,
 * Lean's caret rectangle. */
NSUInteger ideil_native_base(void);
NSString *ideil_native_before(void);
NSRect ideil_native_caret(void);
#endif
#endif
#endif
