/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
 * The native view's text words (IdeilGui.Keys, IdeilGui.Compose): committed text as code points with bit 30,
 * after the erase message when it replaces text before the caret, and the hold that keeps the input method's
 * words after the word that says it took the key. A message goes in whole or not at all, in the order it
 * came: a commit (its erase message and its code points) is one message, so Lean never gets an erase without
 * its text or part of a text. Every message but a composition's end (the 3 words 0x80000000, 0, 0) leaves 3
 * words of room after it, so an end always goes in (a key word leaves 4: c/ideil_native_queue.c), and a
 * commit with no such room (more than 65532 words) is refused whole. While a key is with the input method
 * (ideil_native_hold), what it sends (marked text, committed text) waits here, measured against the queue's
 * room at the hold less the taken word's place, with the same rule; so at the release all of it fits, and a
 * message that the hold took always reaches Lean. At the release the taken word, when there is one, goes
 * first, so it follows its key word directly and Lean withdraws that key word, not a word the input method
 * sent; then the held words. When the key came back as a command, its key word (the last in the queue) moves
 * after the held words, so the text goes in before the command acts (a dead key's accent, then Return: the
 * accent, then the break). A line break or a tab in a commit outside a key event (dictation's "new line", an
 * input method) goes in as typed text, the text word of U+000A or U+0009 without modifiers, in its place (Lean
 * decodes it as a typed break or tab, not the Return or Tab key); inside a key event the key's own word acts, and
 * the break is filtered as other controls are. A refused commit is counted and, with IDEIL_GUI_TRACE=1,
 * traced (fcr, IdeilGui.FrameTrace). Main thread. C: plain memory and stderr. */
#ifdef __APPLE__
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "ideil_native.h"
enum { HN = 65536, END = 3 };  /* the held words at most (the queue's size); a composition's end */
static uint32_t g_h[HN]; static size_t g_nh, g_room; static int g_holding;
static uint32_t g_refused;  /* the commits refused */
uint32_t ideil_native_refused(void) { return g_refused; }  /* the commits refused (tests) */
/* A commit refused (u UTF-16 units, k code points to erase; why: convert, filter or room): counted, traced. */
void ideil_native_refuse(size_t u, unsigned k, const char *why) {
  const char *t = getenv("IDEIL_GUI_TRACE"); g_refused++;
  if (t && t[0] == '1' && !t[1]) fprintf(stderr, "fcr v=1 t=%llu u=%zu k=%u why=%s\n",
    (unsigned long long)clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW), u, k, why);
}
/* Whether n words fit in `room`: a composition's end needs its own size, any other message 3 words more. */
static int fits(const uint32_t *w, size_t n, size_t room) {
  return n == END && w[0] == 0x80000000u ? n <= room : n + END <= room;
}
/* n words to the queue, or to the hold while a key is with the input method: all (1) or none (0). */
int ideil_native_put(const uint32_t *w, size_t n) {
  if (!g_holding) return fits(w, n, ideil_native_room()) && ideil_native_push(w, n);
  if (!fits(w, n, g_room - g_nh)) return 0;
  memcpy(g_h + g_nh, w, n * 4); g_nh += n; return 1;
}
/* A key goes to the input method (k: its key word is queued, so a taken word may follow it). */
void ideil_native_hold(int k) { size_t r = ideil_native_room(); g_holding = 1; g_nh = 0; g_room = k && r ? r - 1 : r; }
/* The input method is done with the key: `first` (when not 0), then the held words, to the queue; with
 * `late` (a command came back for the key), the key word queued last goes after the held words. None of
 * these pushes fails: the hold took only what the queue's room at the hold had a place for. */
void ideil_native_release(uint32_t first, int late) {
  uint32_t k = 0; g_holding = 0;
  late = late && g_nh && ideil_native_pop(&k);
  if (first) ideil_native_push(&first, 1);
  ideil_native_push(g_h, g_nh); g_nh = 0;
  if (late) ideil_native_push(&k, 1);
}
/* A code point that goes to Lean as text: not a control (below 32, 127-159) and not one of AppKit's
 * function keys (U+F700-U+F7FF only: the same block of another plane, 🟢 U+1F7E2 among them, is text). */
static int kept(uint32_t c) { return c >= 32 && !(c > 126 && c < 160) && (c < 0xf700 || c > 0xf7ff); }
/* Whether code point c, committed with modifiers m, goes to Lean: a kept one, and none with Control or Command
 * (the key's own text, whose key word carries the chord). The count and the words of ideil_native_text use it. */
static int sent(uint32_t c, uint32_t m) { return !(m & 10) && kept(c); }
/* How many of the n code points cp, committed with modifiers m, go to Lean (sent). */
size_t ideil_native_kept(const uint32_t *cp, size_t n, uint32_t m) {
  size_t c = 0; for (size_t i = 0; i < n; i++) c += sent(cp[i], m); return c; }
/* Whether code point i of cp is a line break or a tab that a commit outside a key event gives as typed text:
 * LF, CR and CR LF (one break, at the CR), and HT. U+2028 and U+2029 are text. */
static int brk1(const uint32_t *cp, size_t i) {
  uint32_t c = cp[i]; return c == 13 || c == 9 || (c == 10 && !(i && cp[i - 1] == 13)); }
/* How many of the n code points cp, committed with modifiers m, are such breaks and tabs: none with Control or
 * Command. */
size_t ideil_native_breaks(const uint32_t *cp, size_t n, uint32_t m) {
  size_t b = 0;
  for (size_t i = 0; i < n && !(m & 10); i++) b += brk1(cp, i);
  return b;
}
/* Committed text that replaces the k code points before the caret, as one message: the erase message (bits
 * 31 and 29, and k) when k is not 0, then each code point that ideil_native_kept keeps, with bit 30 and the
 * modifier bits, and with brk (outside a key event) each break as U+000A and each tab as U+0009, with bit 30
 * and no modifier (IdeilGui.Keys: a typed break or tab), all in the order they came (the erase alone for an
 * empty commit over a range). 1 when it went in or was empty, 0 when the queue or the hold had no room. */
int ideil_native_text(const uint32_t *cp, size_t n, unsigned k, uint32_t m, int brk, double ts) {
  ideil_native_note(ts, 0);
  size_t c = ideil_native_kept(cp, n, m), b = brk ? ideil_native_breaks(cp, n, m) : 0, j = 0;
  if (!c && !b && !k) return 1;
  uint32_t *w = c + b + (k != 0) <= HN ? malloc((c + b + 1) * 4) : NULL;
  if (!w) return 0;
  if (k) w[j++] = 0xa0000000u | (k < 0xffff ? k : 0xffff);
  for (size_t i = 0; i < n; i++)
    if (sent(cp[i], m)) w[j++] = cp[i] | 1u << 30 | ideil_native_keymods(m);
    else if (b && brk1(cp, i)) w[j++] = (cp[i] == 9 ? 9u : 10u) | 1u << 30;
  int ok = ideil_native_put(w, j); free(w); return ok;
}
#endif
