/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
 * What the native view's test executable (ideil-native-test) links in place of the GUI's other parts:
 * the main thread's job loop (c/ideil_gui_main.c) and the idle wait (c/ideil_gui_idle.m) are the GUI's own,
 * and these stand in for the parts of the GUI they call that draw (the cell run queue, empty here),
 * resize (the live frame's poll flag, never set here) or start the display link again
 * (c/ideil_gui_link.m, which the program does not link: it drives the refreshes of
 * c/ideil_gui_refresh.c without a link, and counts the starts). C: the stand-ins replace C entry points
 * at the link. The glyphs of LeanTests/FontFiles.lean name their own pixels per point, not a screen's. */
#ifdef __APPLE__
#include <lean/lean.h>
void ideil_gui_runq_drain(void) {}  /* no cell runs are queued: nothing draws */
int ideil_gui_in_poll = 0;  /* no live frame: the idle wait reads it */
__attribute__((weak)) float ideil_r_dpi(void) { return 1; }  /* weak: the 3D pass's test links the drawing's own */
static unsigned g_resumes;
void ideil_gui_link_resume(void) { g_resumes++; }  /* a wait started the stopped link: counted */
/* The starts so far (LeanTests/LinkPace.lean). */
LEAN_EXPORT lean_obj_res ideil_linktest_resumes(void) {
  return lean_io_result_mk_ok(lean_box(g_resumes));
}
#endif
