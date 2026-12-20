/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
 * The textures that Lean's caches name (IdeilGui.Caches): the table from a Lean texture id to its texture of
 * c/ideil_r.h, and the executor of Lean's texture commands (IdeilGui.TexCmd). The frame's primitives name a
 * texture by its id (c/ideil_gui_pxplay.c). Lean decides what is made, kept and freed; nothing here does.
 * Main thread. C: the table is C memory that the drawing code reads. */
#ifdef __APPLE__
#include "ideil_gui.h"
#include <string.h>
#define NTEX 4096  /* ids 1-4095 (IdeilGui.TexCmd.maxId); id 1 is the canvas's, never in the table */
typedef struct { IdeilRTex *t; unsigned bpp; } Tex;
static Tex g_t[NTEX];
static uint32_t g_bad[64]; static int g_nbad;  /* the ids that the last run's `new` could not make */
IdeilRTex *ideil_gui_tex(int id) { return id > 1 && id < NTEX ? g_t[id].t : NULL; }  /* id's texture or NULL */
static void drop(int i) { ideil_r_texture_free(g_t[i].t); memset(&g_t[i], 0, sizeof g_t[i]); }  /* id i freed */
static uint32_t word(const unsigned char **p, const unsigned char *e) {  /* the next word, least significant byte first; 0 past e */
  const unsigned char *q = *p; if (q + 4 > e) { *p = e; return 0; }
  *p = q + 4; return (uint32_t)q[0] | (uint32_t)q[1] << 8 | (uint32_t)q[2] << 16 | (uint32_t)q[3] << 24; }
/* Lean's commands (IdeilGui.TexCmd: opcode, words, then a byte count, the bytes, zeros to a word) carried out in
 * order; a word past the end reads 0, bytes past it are cut, an id out of range or bytes too few do nothing.
 * Opcode 7 makes a 3D target (c/ideil_r_3d.h draws into it), freed by opcode 3 as any texture. */
static void tex_exec(const unsigned char *p, size_t n) {
  static const int nw[8] = {0, 4, 5, 1, 2, 1, 0, 3};  /* each opcode's words before its bytes */
  const unsigned char *e = p + n; g_nbad = 0;
  while (p + 4 <= e) {
    uint32_t op = word(&p, e), v[5] = {0}; const unsigned char *b = p; size_t m = 0;
    for (int i = 0; op < 8 && i < nw[op]; i++) v[i] = word(&p, e);
    if (op == 1 || op == 2) {
      m = word(&p, e); b = p; if (m > (size_t)(e - p)) m = e - p;
      p += (m + 3) & ~(size_t)3; if (p > e) p = e; }
    int id = v[0] > 1 && v[0] < NTEX ? (int)v[0] : 0; Tex *t = &g_t[id];
    size_t need = op == 1 ? (size_t)v[1] * v[2] * (v[3] == IDEIL_R_RGBA8 ? 4 : 2) : (size_t)v[3] * v[4] * t->bpp;
    if ((op == 1 || op == 7) && id) { ideil_r_texture_free(t->t); t->bpp = op == 7 || v[3] == IDEIL_R_RGBA8 ? 4 : 2;
      t->t = op == 7 ? ideil_r_target_new((int)v[1], (int)v[2])
        : !m || m >= need ? ideil_r_texture_new(v[1], v[2], v[3], m ? b : NULL) : NULL;
      if (!t->t && g_nbad < 64) g_bad[g_nbad++] = v[0]; }
    else if (op == 2 && id && m >= need) ideil_r_texture_update(t->t, v[1], v[2], v[3], v[4], b);
    else if (op == 3 && id) drop(id);
    else if (op == 4 && id) ideil_r_texture_filter(t->t, v[1]);
    else if (op == 5 && id) ideil_r_texture_clamp(t->t);
    else if (op == 6) ideil_r_flush(); } }
LEAN_EXPORT lean_obj_res ideil_gui_tex_run(b_lean_obj_arg cmds) {  /* commands run on the main thread */
  uint32_t bad[64], *bp = bad; __block int nb = 0; lean_object *a = lean_mk_empty_array();
  MAIN(tex_exec(lean_sarray_cptr(cmds), lean_sarray_size(cmds)); nb = g_nbad; memcpy(bp, g_bad, sizeof bad););
  for (int i = 0; i < nb; i++) a = lean_array_push(a, lean_box_uint32(bad[i]));
  return lean_io_result_mk_ok(a); }
void ideil_gui_imgmem_unload(void) { for (int i = 2; i < NTEX; i++) drop(i); }  /* every texture freed */
#endif
