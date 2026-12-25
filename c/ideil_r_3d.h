/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
 * The 3D pass of the drawing backend: meshes held on the GPU, and draws of a mesh with a depth buffer
 * into a 3D target (a target of c/ideil_r.h made by Lean's texture command 7, c/ideil_gui_imgmem.c),
 * which a frame then shows as any texture. Lean decides every number and what is held
 * (IdeilGui.Pass3D, IdeilGui.Pass3DMeshes); c/ideil_gui_pass3d.c reads Lean's commands and calls these.
 * Invariants:
 * - Threads: the main thread only, as c/ideil_r.h.
 * - Seam: a draw encodes into a command buffer of its own and commits it on the backend's queue at once,
 *   before the frame that shows the target is composed and flushed. Command buffers of one queue run in
 *   the order of their commits, so every flush after the draw (the frame's, a shot's, the live
 *   resize's, texture command 6) samples the finished picture.
 * - Checks: every count and index is checked against what is held before anything reaches Metal; what
 *   does not fit is refused (IDEIL_PASS3D_REFUSED) and changes nothing. No index can reach past a buffer.
 * - Ownership: a mesh's buffers are the backend's from its upload to its free; a command buffer in
 *   flight holds what it uses, so a free (or the close) while a draw runs is safe.
 * - Units: positions and normals are 32-bit floats (12 bytes each, x y z); indices 32-bit; colors
 *   0xRRGGBBAA; the edge width in pixels of the target.
 * C: the callers are C files (c/ideil_gui_pass3d.c); the implementation is Objective-C. */
#ifndef IDEIL_R_3D_H
#define IDEIL_R_3D_H
#ifdef __APPLE__
#include "ideil_r.h"
enum { IDEIL_PASS3D_DONE, IDEIL_PASS3D_REFUSED, IDEIL_PASS3D_UNAVAILABLE };  /* the answers (IdeilGui.Pass3D.Answer) */
#define IDEIL_PASS3D_MESHES 8                       /* meshes held at most (IdeilGui.Pass3D.maxMeshes) */
#define IDEIL_PASS3D_MESH_MAX (64ull << 20)         /* bytes of one mesh at most (IdeilGui.Pass3D.meshMaxBytes) */
#define IDEIL_PASS3D_BYTES (256ull << 20)           /* bytes of all meshes at most (IdeilGui.Pass3D.capBytes) */
#define IDEIL_PASS3D_SPANS 4096                     /* spans of each kind in a draw at most (IdeilGui.Pass3D.maxSpans) */
#define IDEIL_PASS3D_MARK 3                         /* the width of a marked edge over that of the others */
#define IDEIL_PASS3D_DEPTHS 4                       /* depth textures kept, one a target size: the views of a frame */
/* 1 when the pass can draw: a device, and its shaders compiled (tried once; a failure said once on stderr). */
int ideil_r_pass3d_ready(void);
/* Mesh `id` (not 0, not held) from `nv` vertices of 24 bytes (position, normal), `nt` triangles of three
 * vertex indices, `np` points of 12 bytes and `ns` segments (a segment that holds k joins point k and
 * point k + 1); the bytes are copied. Refused: an index past its count, a mesh over IDEIL_PASS3D_MESH_MAX, no room. */
int ideil_r_pass3d_upload(uint32_t id, const void *verts, uint32_t nv, const void *tris, uint32_t nt,
                    const void *pts, uint32_t np, const void *segs, uint32_t ns);
int ideil_r_pass3d_free(uint32_t id);  /* mesh `id` let go (done also when it is not held) */
/* Mesh `id` drawn into the 3D target `t`: cleared to rgba[0] (alpha 0: its colors kept), the depth cleared, the faces in rgba[1]
 * shaded by their normal (`nrm`, 3 x 3 by columns), the edges `width` pixels wide in rgba[2] in front of
 * the faces and rgba[3] behind them (alpha 0: not drawn); `clip` is 4 x 4 by columns. A span is three words: its first triangle or
 * segment, their count, its color. The triangles of the `nf` spans at `faces` take their span's color in place of
 * rgba[1], opaque, its alpha the least brightness that the shading leaves (rgba[1] keeps 0.3); the segments of the `ne` spans at `edges` are drawn again after all edges, IDEIL_PASS3D_MARK times as
 * wide, in their span's color. Refused: more spans than IDEIL_PASS3D_SPANS, one past the mesh, or one that starts
 * before the end of the one before it. Committed at once. */
int ideil_r_pass3d_draw(uint32_t id, IdeilRTex *t, const float clip[16], const float nrm[9], const uint32_t rgba[4],
                  float width, const void *faces, uint32_t nf, const void *edges, uint32_t ne);
void ideil_r_pass3d_wait(void);      /* the last committed draw finished on the GPU */
void ideil_r_pass3d_shutdown(void);  /* before the window closes: the GPU done, every mesh and pipeline freed */
#endif
#endif
