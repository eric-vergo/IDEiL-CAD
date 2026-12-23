/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
 * The reader of Lean's commands of the 3D pass (IdeilGui.Pass3D: 32-bit words, least significant byte
 * first; upload 1, free 2, draw 3), which carries each out through c/ideil_r_3d.h on the main thread and
 * answers it (0 done, 1 refused, 2 unavailable). A command is read only when all its words are in the
 * bytes: the counts of an upload, and those of a draw's spans, are checked against the bytes left before
 * anything is read, in 64 bits;
 * the reading stops at a command that is not whole or has an unknown code, and the commands from there
 * have no answer (Lean reads that as refused). A draw names its 3D target by its texture id
 * (c/ideil_gui_imgmem.c's table, made by Lean's texture command 7). C: Lean's FFI is C, and the backend
 * checks every index and size again. */
#ifdef __APPLE__
#include "ideil_gui.h"
#include "ideil_r_3d.h"
#include <string.h>
IdeilRTex *ideil_gui_tex(int id);  /* c/ideil_gui_imgmem.c */
static uint32_t rd(const unsigned char *p) { uint32_t v; memcpy(&v, p, 4); return v; }  /* the word at p (the Mac is little-endian) */
static float fl(const unsigned char *p) { float f; memcpy(&f, p, 4); return f; }  /* the float whose bits are at p */
/* The commands of p (n bytes) carried out in order; each answer written to out (room for n / 8), their
 * number returned. */
static size_t run(const unsigned char *p, size_t n, uint32_t *out) {
  const unsigned char *e = p + n; size_t k = 0;
  while (e - p >= 8) {
    uint32_t op = rd(p), id = rd(p + 4);
    if (op == 1) {
      if (e - p < 24) break;
      uint64_t nv = rd(p + 8), nt = rd(p + 12), np = rd(p + 16), ns = rd(p + 20);
      uint64_t need = 24 + 24 * nv + 12 * nt + 12 * np + 4 * ns;
      if (need > (uint64_t)(e - p)) break;
      const unsigned char *v = p + 24, *t = v + 24 * nv, *q = t + 12 * nt, *s = q + 12 * np;
      out[k++] = (uint32_t)ideil_r_pass3d_upload(id, v, (uint32_t)nv, t, (uint32_t)nt, q, (uint32_t)np, s, (uint32_t)ns);
      p += need;
    } else if (op == 2) { out[k++] = (uint32_t)ideil_r_pass3d_free(id); p += 8; }
    else if (op == 3) {
      if (e - p < 140) break;
      uint64_t nf = rd(p + 132), ne = rd(p + 136), need = 140 + 12 * (nf + ne);
      if (need > (uint64_t)(e - p)) break;
      float clip[16], nrm[9], width = fl(p + 128); uint32_t rgba[4];
      for (int i = 0; i < 16; i++) clip[i] = fl(p + 12 + 4 * i);
      for (int i = 0; i < 9; i++) nrm[i] = fl(p + 76 + 4 * i);
      for (int i = 0; i < 4; i++) rgba[i] = rd(p + 112 + 4 * i);
      IdeilRTex *tx = ideil_gui_tex((int)(rd(p + 8) < 4096 ? rd(p + 8) : 0));
      out[k++] = (uint32_t)ideil_r_pass3d_draw(id, tx, clip, nrm, rgba, width, p + 140, (uint32_t)nf, p + 140 + 12 * nf, (uint32_t)ne);
      p += need;
    } else break;
  }
  return k;
}
/* The commands carried out on the main thread (IdeilGui.Pass3DNative.rlPass3d); one answer a command read. */
LEAN_EXPORT lean_obj_res ideil_gui_pass3d_run(b_lean_obj_arg cmds) {
  size_t n = lean_sarray_size(cmds); const unsigned char *p = lean_sarray_cptr(cmds);
  uint32_t *out = malloc((n / 8 + 1) * sizeof *out); __block size_t k = 0;
  if (out) MAIN(k = run(p, n, out););
  lean_object *a = lean_alloc_array(0, k);
  for (size_t i = 0; i < k; i++) a = lean_array_push(a, lean_box_uint32(out[i]));
  free(out); return lean_io_result_mk_ok(a);
}
/* Whether the pass can draw, asked on the main thread (IdeilGui.Pass3DNative.rlPass3dReady). */
LEAN_EXPORT lean_obj_res ideil_gui_pass3d_ready(void) {
  __block int r = 0; MAIN(r = ideil_r_pass3d_ready(););
  return lean_io_result_mk_ok(lean_box(r != 0));
}
#endif
