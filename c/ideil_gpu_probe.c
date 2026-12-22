/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
 * A test-only object of ideil-pass3d-test (LeanTests/Pass3DGpu.lean), which draws the 3D pass on the GPU
 * without a window (no input reaches the machine): the backend started with no view, and a frame that
 * shows a texture of c/ideil_gui_imgmem.c's table (a 3D target) by one quad into a target of its own, as
 * the GUI's frame shows it, flushes and reads that target back; and the pass started afresh on shaders
 * that do not compile, or on its own. It also holds the frame trace's hooks of the backend (no trace
 * here), as c/ideil_gui_trace.c does in the GUI. Not linked into the GUI. C: the test drives the C
 * interfaces c/ideil_r.h and c/ideil_r_3d.h. */
#ifdef __APPLE__
#include "ideil_gui.h"
#include "ideil_r_3d.h"
#include <string.h>
IdeilRTex *ideil_gui_tex(int id);  /* c/ideil_gui_imgmem.c */
unsigned ideil_gui_trace_tag(void) { return 0; }  /* the backend's trace hooks: no trace */
void ideil_gui_trace_presented(unsigned n, double t) { (void)n; (void)t; }
static IdeilRTex *g_out; static int g_ow, g_oh;
/* The backend started (its 2D pipelines); the 3D pass starts at its first use. */
LEAN_EXPORT lean_obj_res ideil_gpu_probe_init(void) { MAIN(ideil_r_init();); return lean_io_result_mk_ok(lean_box(0)); }
/* A frame of w x h pixels that shows texture id over black by a quad, read back as RGBA rows from the top;
 * empty when the backend could not make or read the frame. */
LEAN_EXPORT lean_obj_res ideil_gpu_probe_frame(uint32_t id, uint32_t w, uint32_t h) {
  __block IdeilRImage im = {0}; __block int ok = 0;
  MAIN(if (!g_out || g_ow != (int)w || g_oh != (int)h) { ideil_r_texture_free(g_out); g_out = ideil_r_target_new((int)w, (int)h);
      g_ow = (int)w; g_oh = (int)h; }
    IdeilRTex *t = ideil_gui_tex((int)id); IdeilRRect r = {0, 0, (float)w, (float)h};
    ideil_r_frame_begin(); ideil_r_target(g_out, 1); ideil_r_clear(0x000000FF);
    if (t) ideil_r_quad(t, r, r, 0xFFFFFFFF);
    ideil_r_target(NULL, 1); ideil_r_flush(); ok = g_out && ideil_r_readback(g_out, &im););
  size_t n = ok ? (size_t)im.w * im.h * 4 : 0; lean_object *a = lean_alloc_sarray(1, n, n);
  if (n) memcpy(lean_sarray_cptr(a), im.px, n);
  if (ok) ideil_r_image_free(&im);
  return lean_io_result_mk_ok(a);
}
extern const char *ideil_m_msl_3d;  /* c/ideil_r_metal_msl_3d.c */
/* The 3D pass ended, its meshes freed; its next use compiles text that is no shader (broken) or its own shaders. */
LEAN_EXPORT lean_obj_res ideil_gpu_probe_shaders(uint8_t broken) {
  static const char *own;
  if (!own) own = ideil_m_msl_3d;
  MAIN(ideil_r_pass3d_shutdown(); ideil_m_msl_3d = broken ? "not a shader;" : own;);
  return lean_io_result_mk_ok(lean_box(0));
}
/* The last draw of the 3D pass finished on the GPU (for the timings). */
LEAN_EXPORT lean_obj_res ideil_gpu_probe_wait(void) { MAIN(ideil_r_pass3d_wait();); return lean_io_result_mk_ok(lean_box(0)); }
#endif
