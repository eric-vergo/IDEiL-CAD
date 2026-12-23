/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
 * The pointer records of IdeilGui.Mouse that the native view's queue (c/ideil_native_pointer.c) and the GUI's
 * mouse input (c/ideil_gui_ninput.m) hand to Lean: one record's ten words, and the header of one axis of a scroll event.
 * Any thread (the callers hold the main thread). C: plain Lean arrays. */
#ifdef __APPLE__
#include <lean/lean.h>
#include <stdint.h>
/* One record's 10 words appended to `a`. */
lean_object *ideil_gui_push_rec(lean_object *a, const uint32_t w[10]) {
  for (int i = 0; i < 10; i++) a = lean_array_push(a, lean_box_uint32(w[i]));
  return a;
}
/* A size in hundredths of a step, rounded (0.1 x points is inexact), at most 16 bits; 0 for NaN (no
 * step: the conversion of NaN to an integer is undefined). Modelled by IdeilGui.Mouse.wheelHund. */
static uint32_t hund(double v) {
  if (v != v) return 0;
  double a = v < 0 ? -v : v; return a > 655.35 ? 65535u : (uint32_t)(a * 100 + 0.5); }
/* The header (without modifiers) of one axis of a scroll event, offset v in steps (lines, or 0.1 x points for
 * precise deltas): the kind `up` for v > 0, else `down`, no button, the size in bits 8-23; 0 when it has no size. */
uint32_t ideil_gui_wheel_head(double v, uint32_t up, uint32_t down) {
  uint32_t h = hund(v); return h ? (v > 0 ? up : down) | 3u << 3 | h << 8 : 0;
}
#endif
