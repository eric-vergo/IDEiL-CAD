/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
 * The GUI's frame on the native window (c/ideil_gui_nwin.m), drawn through c/ideil_r.h: the cell sizes
 * and font at the start, the cell canvas at each frame's
 * start, the composition onto the window, the frame's end, the DPI scale, and every texture unloaded at
 * the close. The canvas and the cells are in render (device) pixels; the window's coordinates are
 * points. Every call runs on the main thread via MAIN (c/ideil_gui_main.c). C: c/ideil_r.h is C. */
#ifdef __APPLE__
#include "ideil_gui.h"
#include "ideil_r_3d.h"
void ideil_gui_stamp_begin(void); void ideil_gui_end_frame(void);  /* c/ideil_gui_trace.c */
/* After the window opened (main thread): cells of cw x ch points and the editor font `font` at fs points,
 * times the DPI scale. Lean then reads the font's numbers and sets the real cell size
 * (c/ideil_gui_monotext.c, c/ideil_gui_win.c). */
void ideil_gui_cells_init(uint32_t cw, uint32_t ch, uint32_t fs, const char *font) {
  float k = ideil_gui_dpi();
  g_cw = (int)(cw * k); g_ch = (int)(ch * k);
  ideil_gui_mono_font(font, (int)(fs * k + 0.5f));
}
/* The frame's start: the canvas made at the render size when that changed. The result is the words
 * lost (1: the canvas was (re)created, the caller repaints everything), the window's width in points, the
 * canvas's width and height and the cell's width and height in canvas pixels: the geometry Lean lowers the
 * frame for (IdeilGui.Lower.Geom). */
LEAN_EXPORT lean_obj_res ideil_gui_begin(void) {
  uint32_t v[6] = {0}; uint32_t *pv = v;  /* written through pv: a block cannot capture an array */
  MAIN(ideil_gui_stamp_begin(); int sw = ideil_gui_render_w(), sh = ideil_gui_render_h();  /* 2x offscreen under IDEIL_GUI_SCALE=2 */
    if (ideil_gui_live_taken()) pv[0] = 1;  /* a live frame drew */
    if (sw != g_w || sh != g_h) {
      if (g_w) ideil_r_texture_free(g_canvas);
      g_canvas = ideil_r_target_new(sw, sh); g_w = sw; g_h = sh; pv[0] = 1;
    }
    ideil_r_target(g_canvas, 1); if (pv[0]) ideil_r_clear(g_clear);
    int pw, ph; ideil_r_window_points(&pw, &ph); pv[1] = (uint32_t)pw; pv[2] = (uint32_t)g_w; pv[3] = (uint32_t)g_h;
    pv[4] = (uint32_t)g_cw; pv[5] = (uint32_t)g_ch;);
  lean_object *a = lean_mk_empty_array();
  for (int i = 0; i < 6; i++) a = lean_array_push(a, lean_box_uint32(v[i]));
  return lean_io_result_mk_ok(a);
}
/* The cell runs (ideil_gui_run): c/ideil_gui_runq.c. */
/* The canvas, the stored layers and the cursor onto the window (main thread, not swapped yet): the frame's
 * primitives (c/ideil_gui_pxplay.c); also the live-resize frame's (ideil_gui_present_only in c/ideil_gui_live.m). */
void ideil_gui_compose(void) {
  ideil_r_frame_begin(); ideil_r_clear(g_clear); ideil_gui_target_begin();  /* the 2x target, if any */
  ideil_gui_replay_frame();  /* the chrome, the tiles, the decorations, the images, the cursor */
  ideil_gui_live_mark();  /* the size probe (IDEIL_GUI_LIVE_MARK=1) */
  if (!ideil_gui_target_end() && g_shot) {  /* the whole window as drawn, before the swap */
    ideil_r_flush(); IdeilRImage im;
    if (ideil_r_readback(NULL, &im)) ideil_gui_shot_keep(&im, 0);
    g_shot = 0; }
}
/* Compose, present and wait to the display's pace (stamped:
 * c/ideil_gui_trace.c); the poll is the next step's first call (ideil_gui_poll_events). */
LEAN_EXPORT lean_obj_res ideil_gui_end(void) {
  MAIN(ideil_gui_compose(); ideil_gui_end_frame(););
  return lean_io_result_mk_ok(lean_box(0));
}
/* Window DPI scale in percent (100 = 1x, 200 = Retina or IDEIL_GUI_SCALE=2). */
LEAN_EXPORT lean_obj_res ideil_gui_dpi_scale(void) {
  __block uint32_t pct = 100;
  MAIN(pct = (uint32_t)(ideil_gui_dpi() * 100.0f + 0.5f););
  return lean_io_result_mk_ok(lean_box_uint32(pct));
}
/* Before the window closes (main thread): the canvas, the images, the UI text, the 3D pass's meshes, the
 * backend's state and the 2x target freed. */
void ideil_gui_unload(void) {
  if (g_w) ideil_r_texture_free(g_canvas);
  ideil_gui_images_unload(); ideil_r_pass3d_shutdown(); ideil_r_shutdown(); ideil_gui_target_unload();
}
#endif
