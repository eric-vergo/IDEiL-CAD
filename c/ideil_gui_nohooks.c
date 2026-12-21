/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
 * The product's stand-ins for the GUI's C test objects (lakefile.lean's ideil_gui_hooks_a: in-process input,
 * background and watched instances, the scripted GUI's page queries and queue flood, the size probe, whether a
 * step script runs, the display link's armed wait), so that IDEiL.app links none of them: each does nothing,
 * and reads no environment variable. The shared code calls them as in the test build (c/ideil_gui_nwin.m,
 * c/ideil_gui_ninput.m, c/ideil_gui_menu.m, c/ideil_gui_frame.c, c/ideil_gui_refresh.c, IdeilGui.Native).
 * C: they replace C and Objective-C entry points. */
#ifdef __APPLE__
#include "ideil_gui.h"
/* No injected input: no follower thread (c/ideil_gui_inject.m) */
void ideil_gui_inject_start(void) {}
/* and no wheel lines (c/ideil_gui_wheelinj.c). */
void ideil_gui_wheel_inject_start(void) {}
/* Never a background instance (c/ideil_gui_bg.m): the app activates as any app does. */
int ideil_gui_background(void) { return 0; }
/* No size probe (c/ideil_gui_inject3.m). */
void ideil_gui_live_mark(void) {}
/* No wait inside a tick (c/ideil_gui_refreshtest.c): the refreshes run as they come. */
void ideil_gui_pace_between(void) {}
/* No step script (c/ideil_gui_testhooks.c). */
int ideil_gui_scripted(void) { return 0; }
/* No page queries (c/ideil_gui_webtest.m): the product runs no script that asks them. */
LEAN_EXPORT lean_obj_res ideil_gui_webview_query(uint32_t i, b_lean_obj_arg tag, b_lean_obj_arg js) {
  (void)i; (void)tag; (void)js;
  return lean_io_result_mk_ok(lean_box(0));
}
/* No queue flood (c/ideil_gui_testhooks.c): the product runs no script that asks it. */
LEAN_EXPORT lean_obj_res ideil_gui_webview_flood(uint32_t i, uint32_t n, b_lean_obj_arg link) {
  (void)i; (void)n; (void)link;
  return lean_io_result_mk_ok(lean_box(0));
}
void ideil_ndof(uint8_t op, uint8_t *out);  /* c/ideil_gui_ndof.c, product only */
/* The test build substitutes an empty reader here. Only poll (0) needs the snapshot buffer. */
LEAN_EXPORT lean_obj_res ideil_gui_ndof(uint8_t op) {
  size_t n = op == 0 ? 34880 : 0;
  lean_object *b = lean_alloc_sarray(1, n, n);
  uint8_t *out = n ? lean_sarray_cptr(b) : NULL;
  MAIN(ideil_ndof(op, out););
  return lean_io_result_mk_ok(b);
}
#endif
