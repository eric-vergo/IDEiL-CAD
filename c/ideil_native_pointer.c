/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
 * The native view's pointer queue: button edges, motions, scroll events and pinches in the system's order,
 * each with its place, time and modifiers, handed to Lean as records of 10 words (IdeilGui.Mouse gives the
 * layout). A motion right after a motion with the same buttons and modifiers joins it: the earlier one
 * stays as a joined record before it, at most 64 of them, the oldest kept. The queue holds 1024 records;
 * when it is full, joined motions are thinned, then the oldest motion, scroll event or pinch goes, so a
 * press or release is lost only after 1024 of them between two drains. Of the scroll events between two
 * drains the first 128 are kept. Main thread. C: plain memory. */
#ifdef __APPLE__
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "ideil_native.h"
enum { RN = 1024, WN = 128, TN = 64 };  /* the records, the scroll events, the motions joined into one */
enum { EDGE, MOVE, WHEEL, PINCH, JOINED };  /* bits 0-2 of a record's first word */
typedef struct { uint32_t type, bits, a, b; double x, y; uint64_t ms; int32_t dx, dy, mag; } Rec;
static Rec g_r[RN]; static unsigned g_nr, g_nw;  /* the records, the scroll events among them */
static double g_px, g_py, g_lx, g_ly;  /* the pointer of the last motion event, and at the last drain */
static uint32_t g_down; static int g_moved, g_away;  /* the buttons held; an edge came at another place since */
uint32_t ideil_gui_wheel_head(double v, uint32_t up, uint32_t down);  /* c/ideil_gui_words.c */
lean_object *ideil_gui_push_rec(lean_object *a, const uint32_t w[10]);
static uint32_t mousemods(uint32_t m) { return (m & 1 ? 32u : 0) | (m & 10 ? 64u : 0) | (m & 4 ? 128u : 0); }  /* the modifiers in a header's bits 5-7 */
/* A signed size in whole units, rounded; 0 for NaN, at most 2e9 (a conversion out of range is undefined). */
static int32_t whole(double v) { return v != v ? 0 : v > 2e9 ? 2000000000 : v < -2e9 ? -2000000000 : (int32_t)(v < 0 ? v - 0.5 : v + 0.5); }
/* A record of an event at a point: Control, Command, the buttons held, Shift, Option in bits 7, 8, 9-11, 12, 13. */
static Rec rec(uint32_t type, uint32_t head, double x, double y, uint32_t m, double ts) {
  return (Rec){.type = type, .bits = (m & 2 ? 128u : 0) | (m & 8 ? 256u : 0) | g_down << 9 | (m & 1) << 12 | (m & 4) << 11,
    .a = head | mousemods(m), .x = x, .y = y, .ms = ideil_native_trace_ns(ts) / 1000000}; }
/* Put r at the end; a full queue first gives up every second joined motion, else its oldest event that is
 * not an edge. With nothing but edges in it, r is lost. */
static void put(Rec r) {
  if (g_nr == RN) {
    unsigned n = 0, j = 0;
    for (unsigned i = 0; i < g_nr; i++) if (g_r[i].type != JOINED || j++ % 2) g_r[n++] = g_r[i];
    if (n == RN) { unsigned i = 0; while (i < RN && g_r[i].type == EDGE) i++;
      if (i == RN) return; memmove(g_r + i, g_r + i + 1, (--n - i) * sizeof(Rec)); }
    g_nr = n; }
  g_r[g_nr++] = r;
}
/* A press or release of button b (0 left, 1 right, 2 middle; others ignored) at its event's point. */
void ideil_native_button(int b, int down, double x, double y, uint32_t m, double ts) {
  ideil_native_note(ts, 0);
  if (b < 0 || b > 2) return;
  g_down = down ? g_down | 1u << b : g_down & ~(1u << b);
  if (x != g_px || y != g_py) g_away = 1;
  put(rec(EDGE, (down ? 0u : 1u) | (uint32_t)b << 3, x, y, m, ts));
}
/* The pointer moved here: a drag while a button is held, else a motion. The place it already had: nothing. */
void ideil_native_motion(double x, double y, uint32_t m, double ts) {
  ideil_native_note(ts, 0);
  if (x == g_px && y == g_py && !g_away) return;
  g_px = x; g_py = y; g_away = 0;
  Rec r = rec(MOVE, g_down ? 2 : 5 | 3u << 3, x, y, m, ts), *l = g_nr ? &g_r[g_nr - 1] : NULL;
  if (l && l->type == MOVE && l->a == r.a && l->bits == r.bits) {
    unsigned t = 0; while (t < TN && t + 1 < g_nr && g_r[g_nr - 2 - t].type == JOINED) t++;
    if (t == TN) { *l = r; return; }
    l->type = JOINED; }
  put(r);
}
/* The place of a gesture (AppKit's phase in the low byte, the momentum phase above it): 0 none, 1 began,
 * 2 changed, 3 ended or cancelled, 4 the system's momentum. */
static uint32_t place(int p) { return p >> 8 ? 4 : p & 1 ? 1 : p & 24 ? 3 : p & 6 ? 2 : 0; }
/* A scroll event's offsets in steps (lines, or 0.1 x points when `precise`). One without an offset is
 * queued only when it begins or ends a gesture. `phase` also goes to the trace's `fwh` line. */
void ideil_native_scroll(double x, double y, double dx, double dy, uint32_t m, int phase, int precise, double ts) {
  uint32_t p = place(phase);
  Rec r = rec(WHEEL, 0, x, y, m, ts); r.bits |= p << 3 | (precise ? 64u : 0);
  if (dx == 0 && dy == 0) { if (p == 1 || p == 3) { ideil_native_note(ts, 0); r.a = 0; put(r); } return; }
  ideil_native_note(ts, 1);
  uint32_t ay = ideil_gui_wheel_head(dy, 3, 4), ax = ideil_gui_wheel_head(dx, 6, 7), mm = r.a;
  r.a = ay ? ay | mm : 0; r.b = ax ? ax | mm | (ay ? 1u << 25 : 0) : 0;
  r.dx = whole(dx * 1000); r.dy = whole(dy * 1000);  /* a step is 10 points: hundredths of a point */
  if (g_nw < WN) { g_nw++; put(r); }
  const char *t = getenv("IDEIL_GUI_TRACE");
  if (t && t[0] == '1' && !t[1]) fprintf(stderr, "fwh v=1 t=%llu dx=%.4f dy=%.4f ph=%d\n",
    (unsigned long long)clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW), dx, dy, phase);
}
/* A pinch's change of size (a fraction, positive to enlarge). One without a change: as a scroll event's. */
void ideil_native_pinch(double x, double y, double mag, uint32_t m, int phase, double ts) {
  uint32_t p = place(phase); ideil_native_note(ts, 0);
  Rec r = rec(PINCH, 0, x, y, m, ts); r.a = 0; r.bits |= p << 3 | 64u; r.mag = whole(mag * 1e6);
  if (r.mag || p == 1 || p == 3) put(r);
}
static uint32_t px(double v, double k) { return v > 0 ? (uint32_t)(v * k) : 0; }  /* points -> canvas pixels */
/* Append the records since the last drain, points scaled by `k` to canvas pixels. */
lean_object *ideil_native_drain_mouse(lean_object *a, double k) {
  for (unsigned i = 0; i < g_nr; i++) { Rec *r = &g_r[i];
    a = ideil_gui_push_rec(a, (uint32_t[10]){r->type | r->bits, r->a, px(r->x, k), px(r->y, k), r->b,
      (uint32_t)r->ms, (uint32_t)(r->ms >> 32), (uint32_t)r->dx, (uint32_t)r->dy, (uint32_t)r->mag}); }
  g_moved = g_px != g_lx || g_py != g_ly; g_lx = g_px; g_ly = g_py; g_nr = g_nw = 0;
  return a;
}
/* Nothing queued, no button down, the pointer at the origin. */
void ideil_native_pointer_reset(void) { g_nr = g_nw = 0; g_down = 0; g_px = g_py = g_lx = g_ly = 0; g_moved = g_away = 0; }
int ideil_native_moved(void) { return g_moved; }  /* whether the pointer moved before the last mouse drain */
#endif
