/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
 * The native view's key queue: each key and text event of the view packed into the words IdeilGui.Keys
 * decodes (the pointer's events: c/ideil_native_pointer.c). Key words: the key number from Lean's key map
 * (IdeilGui.NativeKeys.encode, GLFW's numbering; bit 15: the key repeats) and the modifier bits 24-27; text
 * (c/ideil_native_text.c) and the input method's messages (bit 31, c/ideil_native_mark.m) go in whole.
 * Each event of either queue stamps its arrival (NSEvent.timestamp on the trace clock). Main thread. C: plain
 * memory. */
#ifdef __APPLE__
#include "ideil_native.h"
enum { KN = 65536 };  /* the ring of key words */
static uint32_t g_k[KN]; static unsigned g_kh = 0, g_kt = 0; static uint16_t g_map[128];
static uint64_t g_first; static unsigned g_n, g_nwh;  /* the first arrival, the events, the scroll events */
/* The key map from Lean: n bytes, 2 per macOS key code, low byte first (IdeilGui.NativeKeys.encode). */
void ideil_native_set_map(const uint8_t *b, size_t n) {
  for (size_t i = 0; i < 128; i++) g_map[i] = 2 * i + 1 < n ? (uint16_t)(b[2 * i] | b[2 * i + 1] << 8) : 0;
}
/* An event arrived (`wheel`: a scroll event): the first since the last drain is stamped. */
void ideil_native_note(double ts, int wheel) {
  if (!g_n) g_first = ideil_native_trace_ns(ts);  /* uptime -> the trace clock (c/ideil_native_clock.c) */
  g_n++; if (wheel) g_nwh++;
}
/* The key words' modifier bits: 24 Control or Command, 25 Shift, 26 Option, 27 Command. */
uint32_t ideil_native_keymods(uint32_t m) {
  return (m & 10 ? 1u << 24 : 0) | (m & 1 ? 1u << 25 : 0) | (m & 4 ? 1u << 26 : 0) | (m & 8 ? 1u << 27 : 0);
}
size_t ideil_native_room(void) { return KN - (g_kt - g_kh); }  /* the free words of the ring */
int ideil_native_push(const uint32_t *w, size_t n) {  /* n words into the ring, all (1) or none (0) */
  if (ideil_native_room() < n) return 0; for (size_t i = 0; i < n; i++) g_k[g_kt++ % KN] = w[i]; return 1; }
int ideil_native_pop(uint32_t *w) {  /* the newest word out of the ring into w (0: none) */
  if (g_kh == g_kt) return 0; *w = g_k[--g_kt % KN]; return 1; }
/* A key press (a modifier's too) or repeat: its key number from the map (a repeat only for a key marked
 * so); 1 if its word is in the queue (0: no word, or the queue had no room). The word leaves 4 words of
 * room after it, for its taken word and a composition's end (c/ideil_native_text.c). */
int ideil_native_key(unsigned mac, int repeat, uint32_t m, double ts) {
  ideil_native_note(ts, 0); uint16_t e = mac < 128 ? g_map[mac] : 0;
  uint32_t w = (e & 0x7fffu) | ideil_native_keymods(m);
  return (e & 0x7fff) && (!repeat || (e & 0x8000)) && ideil_native_room() > 4 && ideil_native_push(&w, 1);
}
/* Append the queued key and text words to `a`, in arrival order. */
lean_object *ideil_native_drain_keys(lean_object *a) {
  while (g_kh != g_kt) a = lean_array_push(a, lean_box_uint32(g_k[g_kh++ % KN]));
  return a;
}
void ideil_native_queue_reset(void) {  /* nothing queued in either queue, no event counted */
  g_kh = g_kt = g_n = g_nwh = 0; ideil_native_pointer_reset(); }
/* The arrival stamps of the events since the last call: the first's time (0: none), the count, the scroll
 * events' count; then reset. */
void ideil_native_stamps_take(uint64_t *first, unsigned *n, unsigned *nw) {
  *first = g_n ? g_first : 0; *n = g_n; *nw = g_nwh; g_n = g_nwh = 0; }
lean_object *ideil_native_drain_stamps(lean_object *a) {  /* the same, appended to a Lean array */
  uint64_t f; unsigned n, nw; ideil_native_stamps_take(&f, &n, &nw);
  return lean_array_push(lean_array_push(lean_array_push(a, lean_box_uint64(f)), lean_box_uint64(n)), lean_box_uint64(nw));
}
#endif
