/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
 * The meshes of the 3D pass (c/ideil_r_3d.h) on Metal: a table of at most IDEIL_PASS3D_MESHES meshes, each a
 * vertex buffer, an index buffer, a buffer of edge points and one of segments, copied once at the upload
 * into shared storage and kept until Lean lets the mesh go. Every index is checked against its count
 * before a buffer is made, so no draw can read past a buffer (c/ideil_r_metal_3d.m draws the triangles by
 * the checked indices and each segment's two checked points). Lean decides what is held and evicted
 * (IdeilGui.Pass3DMeshes); the caps here hold whatever Lean sends. Main thread. Objective-C (ARC): Metal
 * has no C interface. */
#ifdef __APPLE__
#import <Metal/Metal.h>
#include <string.h>
#include "ideil_r_metal.h"
#include "ideil_r_3d.h"
/* A held mesh: its id (0: a free slot), its counts of triangles and segments, its bytes, and its buffers
 * (vertices, indices, points, segments; retained, NULL when empty). */
typedef struct { uint32_t id, nt, ns; size_t bytes; void *b[4]; } Mesh;
static Mesh g_m[IDEIL_PASS3D_MESHES]; static size_t g_bytes;
static Mesh *find(uint32_t id) {  /* the slot of mesh id (NULL: not held; id 0 is never held) */
  for (int i = 0; id && i < IDEIL_PASS3D_MESHES; i++) if (g_m[i].id == id) return &g_m[i];
  return NULL;
}
/* The word i of p (p need not be aligned). */
static uint32_t at(const void *p, size_t i) { uint32_t v; memcpy(&v, (const char *)p + 4 * i, 4); return v; }
static void *buffer_of(const void *p, size_t n) {  /* a shared buffer holding the n bytes at p, retained; NULL for none */
  id<MTLDevice> dev = (__bridge id<MTLDevice>)ideil_m_device();
  return n ? (__bridge_retained void *)[dev newBufferWithBytes:p length:n options:MTLResourceStorageModeShared] : NULL;
}
static void let_go(Mesh *m) {  /* the buffers let go (a command buffer in flight still holds what it uses) */
  for (int i = 0; i < 4; i++) if (m->b[i]) { id x = (__bridge_transfer id)m->b[i]; (void)x; }
  g_bytes -= m->bytes; memset(m, 0, sizeof *m);
}
/* Mesh id held (see c/ideil_r_3d.h): refused, with nothing changed, for an id that is 0 or held, an index
 * past its count, a size over the caps, no free slot, or a buffer that could not be made. */
int ideil_r_pass3d_upload(uint32_t id, const void *verts, uint32_t nv, const void *tris, uint32_t nt,
                    const void *pts, uint32_t np, const void *segs, uint32_t ns) {
  if (!ideil_r_pass3d_ready()) return IDEIL_PASS3D_UNAVAILABLE;
  uint64_t n[4] = {24ull * nv, 12ull * nt, 12ull * np, 4ull * ns}, bytes = n[0] + n[1] + n[2] + n[3];
  Mesh *slot = NULL;
  for (int i = 0; i < IDEIL_PASS3D_MESHES && !slot; i++) if (!g_m[i].id) slot = &g_m[i];
  if (!id || find(id) || !slot || bytes > IDEIL_PASS3D_MESH_MAX || g_bytes + bytes > IDEIL_PASS3D_BYTES) return IDEIL_PASS3D_REFUSED;
  for (uint64_t i = 0; i < 3ull * nt; i++) if (at(tris, i) >= nv) return IDEIL_PASS3D_REFUSED;
  for (uint64_t i = 0; i < ns; i++) if ((uint64_t)at(segs, i) + 1 >= np) return IDEIL_PASS3D_REFUSED;
  const void *src[4] = {verts, tris, pts, segs};
  Mesh m = {id, nt, ns, (size_t)bytes, {NULL, NULL, NULL, NULL}};
  for (int i = 0; i < 4; i++) m.b[i] = buffer_of(src[i], n[i]);
  *slot = m; g_bytes += m.bytes;
  for (int i = 0; i < 4; i++) if (n[i] && !m.b[i]) { let_go(slot); return IDEIL_PASS3D_REFUSED; }
  return IDEIL_PASS3D_DONE;
}
int ideil_r_pass3d_free(uint32_t id) { Mesh *m = find(id); if (m) let_go(m); return IDEIL_PASS3D_DONE; }  /* see the header */
/* For the draw (c/ideil_r_metal_3d.m): mesh id's four buffers and its counts of triangles and segments; 0
 * when it is not held. */
int ideil_m_mesh(uint32_t id, void *b[4], uint32_t *nt, uint32_t *ns) {
  Mesh *m = find(id); if (!m) return 0;
  memcpy(b, m->b, sizeof m->b); *nt = m->nt; *ns = m->ns; return 1;
}
void ideil_m_meshes_free(void) { for (int i = 0; i < IDEIL_PASS3D_MESHES; i++) if (g_m[i].id) let_go(&g_m[i]); }  /* all let go */
#endif
