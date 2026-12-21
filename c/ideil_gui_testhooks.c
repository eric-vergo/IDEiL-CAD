/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
 * Test hooks of the C side, linked into the test build only (lakefile.lean's ideil_gui_hooks_a; the
 * product links c/ideil_gui_nohooks.c instead): whether a step script (IDEIL_GUI_SCRIPT) drives the run,
 * for c/ideil_gui_ninput.m, which then leaves the pointer to the script so that shots stay repeatable (the
 * Lean side reads the same variable through Ideil.Rt.TestHooks); a flood of the web queue for the step
 * script's `web <id> flood` step (IdeilGui.Script). C: c/ideil_gui_ninput.m asks the first from C, and the
 * second pushes onto the queue of c/ideil_gui_webq.c, whose lines are CoreFoundation strings. */
#ifdef __APPLE__
#include <CoreFoundation/CoreFoundation.h>
#include <stdlib.h>
#include "ideil_gui.h"
void ideil_webview_push(CFStringRef kind, long id, CFStringRef arg);  /* c/ideil_gui_webq.c */
/* 1 when IDEIL_GUI_SCRIPT is set (read once). */
int ideil_gui_scripted(void) {
  static int on = -1;
  if (on < 0) on = getenv("IDEIL_GUI_SCRIPT") != NULL;
  return on;
}
/* Queue `n` lines for web tab `id` that a page's script can cause in bulk (`open` of another site and
 * `blocked` of a lean: link, in turn), then a press in its page (`focus page`) and a jump to `link`, all
 * in this one call, so no frame drains the queue between them: the queue keeps its last places for the
 * press and the jump (c/ideil_gui_webq.c). */
LEAN_EXPORT lean_obj_res ideil_gui_webview_flood(uint32_t id, uint32_t n, b_lean_obj_arg link) {
  for (uint32_t k = 0; k < n; k++)
    ideil_webview_push(k % 2 ? CFSTR("blocked") : CFSTR("open"), (long)id,
                       k % 2 ? CFSTR("lean:decl/Flood.page") : CFSTR("https://flood.invalid/"));
  ideil_webview_push(CFSTR("focus"), (long)id, CFSTR("page"));
  CFStringRef l = CFStringCreateWithCString(NULL, lean_string_cstr(link), kCFStringEncodingUTF8);
  ideil_webview_push(CFSTR("jump"), (long)id, l);
  if (l) CFRelease(l);
  return lean_io_result_mk_ok(lean_box(0));
}
/* No HID reader in test builds, even when the app is in front. */
LEAN_EXPORT lean_obj_res ideil_gui_ndof(uint8_t op) {
  return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
}
#endif
