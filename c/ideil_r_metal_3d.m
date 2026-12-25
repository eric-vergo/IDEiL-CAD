/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
 * The draws of the 3D pass (c/ideil_r_3d.h) on Metal. A draw is a render pass into the 3D target (RGBA8) and
 * a depth texture of its size (c/ideil_r_metal_mesh.m keeps it), cleared at every draw (the target only when
 * the clear color has an alpha) and stored
 * (docs/design/pass3d.md says why). The triangles are shaded with the depth test and its write on, each once,
 * in the mesh's order and in the color of its span or the faces' color, so a marked face never meets a second
 * drawing of itself at its own depth. Each is pushed back by its depth slope times the edge width plus one
 * pixel: across an edge's quad a face around the edge comes nearer than the edge's line by at most its slope
 * times that width, so the faces hide no pixel of an edge that lies on them. Then the edges, as quads of the
 * width in pixels, those behind a face (depth greater, blended) and those in front of every face (depth less or
 * equal), neither writing depth. Marked edges are wider and need the faces further back; so that no other pixel
 * changes with them, they have a render pass of their own after the first, which keeps its colors, clears the
 * depth, draws the triangles into the depth alone (their alpha 0) pushed back for the wider edges, then the
 * marked edges in front of them. Both passes are one command buffer of the draw's own, committed at once on
 * the backend's queue (the seam: see the header). Main thread. Objective-C (ARC): Metal has no C interface. */
#ifdef __APPLE__
#import <Metal/Metal.h>
#include <string.h>
#include "ideil_r_metal.h"
#include "ideil_r_3d.h"
int ideil_m_mesh(uint32_t id, void *b[4], uint32_t *nt, uint32_t *ns); void ideil_m_meshes_free(void);  /* c/ideil_r_metal_mesh.m */
void *ideil_m_depth(int w, int h); int ideil_m_spans(const void *p, uint32_t n, uint32_t total);  /* c/ideil_r_metal_mesh.m */
void *ideil_m_pipe3d(int i); void *ideil_m_state3d(int i); void ideil_m_pipes3d_free(void);  /* c/ideil_r_metal_pipe3d.m */
static id<MTLCommandBuffer> g_last;  /* the last draw's */
/* A draw's numbers as the shaders' struct U: clip matrix, normal matrix (3 columns of 4), pixels, width. */
typedef struct { float clip[16], nrm[12], vp[2], width, pad; } U;
static void color(float o[4], uint32_t c) {  /* 0xRRGGBBAA as four floats from 0 to 1 */
  for (int i = 0; i < 4; i++) o[i] = (float)(c >> (24 - 8 * i) & 255) / 255.0f; }
static uint32_t word(const void *p, size_t i) { uint32_t v; memcpy(&v, (const char *)p + 4 * i, 4); return v; }  /* the word i of p, aligned or not */
/* The n triangles from `first` on of the index buffer ix, or (ix NULL) the n segments, in the color c; the
 * shading leaves triangles at least the part `low` of it (the shaders' struct C, 32 bytes). */
static void part(id<MTLRenderCommandEncoder> e, void *ix, uint32_t first, uint32_t n, uint32_t c, float low) {
  float k[8] = {0}; color(k, c); k[4] = low; [e setFragmentBytes:k length:sizeof k atIndex:0];
  if (n && ix) [e drawIndexedPrimitives:MTLPrimitiveTypeTriangle indexCount:3 * (NSUInteger)n indexType:MTLIndexTypeUInt32
    indexBuffer:(__bridge id<MTLBuffer>)ix indexBufferOffset:12 * (NSUInteger)first];
  else if (n) { [e setVertexBufferOffset:4 * (NSUInteger)first atIndex:1];
    [e drawPrimitives:MTLPrimitiveTypeTriangle vertexStart:0 vertexCount:6 instanceCount:n]; } }
/* A render pass rp of cb begun with the numbers u, the vertices of a mesh b bound, and the pipeline and depth
 * state set for its triangles: shaded (pipe 0) or into the depth alone (pipe 2), pushed back for edges of u's width. */
static id<MTLRenderCommandEncoder> begin(id<MTLCommandBuffer> cb, MTLRenderPassDescriptor *rp, const U *u, void *const b[4], int pipe) {
  id<MTLRenderCommandEncoder> e = [cb renderCommandEncoderWithDescriptor:rp]; [e setVertexBytes:u length:sizeof *u atIndex:2];
  [e setRenderPipelineState:(__bridge id<MTLRenderPipelineState>)ideil_m_pipe3d(pipe)];
  [e setDepthStencilState:(__bridge id<MTLDepthStencilState>)ideil_m_state3d(0)];
  [e setDepthBias:0 slopeScale:u->width + 1 clamp:0];  /* the faces behind the edges' lines: see above */
  if (b[0]) [e setVertexBuffer:(__bridge id<MTLBuffer>)b[0] offset:0 atIndex:0];
  return e;
}
/* The pass e turned to the edges of the mesh b: their pipeline, points and segments, and no push. */
static void edging(id<MTLRenderCommandEncoder> e, void *const b[4]) {
  [e setRenderPipelineState:(__bridge id<MTLRenderPipelineState>)ideil_m_pipe3d(1)]; [e setDepthBias:0 slopeScale:0 clamp:0];
  [e setDepthStencilState:(__bridge id<MTLDepthStencilState>)ideil_m_state3d(2)];
  [e setVertexBuffer:(__bridge id<MTLBuffer>)b[2] offset:0 atIndex:0]; [e setVertexBuffer:(__bridge id<MTLBuffer>)b[3] offset:0 atIndex:1];
}
/* Mesh `mesh` into target t (see the header): refused for a mesh not held, a target that is not a 3D target, a
 * width outside 0 to 64 (or not a number), spans that do not fit the mesh. */
int ideil_r_pass3d_draw(uint32_t mesh, IdeilRTex *t, const float clip[16], const float nrm[9], const uint32_t rgba[4],
                  float width, const void *faces, uint32_t nf, const void *edges, uint32_t ne) {
  if (!ideil_r_pass3d_ready()) return IDEIL_PASS3D_UNAVAILABLE;
  void *b[4], *dt; uint32_t nt, ns;
  if (!t || !t->target || t->format != IDEIL_R_RGBA8 || !ideil_m_mesh(mesh, b, &nt, &ns) || !(width >= 0 && width <= 64)
      || !ideil_m_spans(faces, nf, nt) || !ideil_m_spans(edges, ne, ns) || !(dt = ideil_m_depth(t->w, t->h))) return IDEIL_PASS3D_REFUSED;
  U u = {{0}}; memcpy(u.clip, clip, sizeof u.clip);
  u.vp[0] = (float)t->w; u.vp[1] = (float)t->h; u.width = width; for (int c = 0; c < 3; c++) memcpy(u.nrm + 4 * c, nrm + 3 * c, 3 * sizeof *nrm);
  MTLRenderPassDescriptor *rp = [MTLRenderPassDescriptor renderPassDescriptor];
  rp.colorAttachments[0].texture = (__bridge id<MTLTexture>)t->mtl; rp.colorAttachments[0].loadAction = rgba[0] & 255 ? MTLLoadActionClear : MTLLoadActionLoad;
  float k[4]; color(k, rgba[0]); rp.colorAttachments[0].clearColor = MTLClearColorMake(k[0], k[1], k[2], k[3]);
  rp.colorAttachments[0].storeAction = MTLStoreActionStore; rp.depthAttachment.texture = (__bridge id<MTLTexture>)dt;
  rp.depthAttachment.loadAction = MTLLoadActionClear; rp.depthAttachment.clearDepth = 1.0; rp.depthAttachment.storeAction = MTLStoreActionStore;
  id<MTLCommandBuffer> cb = [(__bridge id<MTLCommandQueue>)ideil_m_queue() commandBuffer];
  id<MTLRenderCommandEncoder> e = begin(cb, rp, &u, b, 0); uint32_t to = 0;
  for (size_t i = 0; i < nf; i++) { uint32_t s = word(faces, 3 * i), n = word(faces, 3 * i + 1);
    uint32_t c = word(faces, 3 * i + 2);
    part(e, b[1], to, s - to, rgba[1], 0.3f); part(e, b[1], s, n, c | 255, (float)(c & 255) / 255.0f); to = s + n; }
  part(e, b[1], to, nt - to, rgba[1], 0.3f);
  if (ns && width > 0) { edging(e, b);
    for (int i = rgba[3] & 255 ? 1 : 2; i < 3; i++) {  /* the hidden edges (when not transparent), then the visible */
      [e setDepthStencilState:(__bridge id<MTLDepthStencilState>)ideil_m_state3d(i)]; part(e, NULL, 0, ns, rgba[i == 1 ? 3 : 2], 0); } }
  if (ne && width > 0) { [e endEncoding]; u.width = width * IDEIL_PASS3D_MARK;  /* the marked edges' own pass: see above */
    rp.colorAttachments[0].loadAction = MTLLoadActionLoad; e = begin(cb, rp, &u, b, 2); part(e, b[1], 0, nt, 0, 0); edging(e, b);
    for (size_t i = 0; i < ne; i++) part(e, NULL, word(edges, 3 * i), word(edges, 3 * i + 1), word(edges, 3 * i + 2), 0); }
  [e endEncoding]; [cb commit]; g_last = cb; return IDEIL_PASS3D_DONE;
}
void ideil_r_pass3d_wait(void) { [g_last waitUntilCompleted]; }  /* the last draw done on the GPU */
void ideil_r_pass3d_shutdown(void) {  /* see the header; the next use compiles the shaders again */
  ideil_r_pass3d_wait(); ideil_m_meshes_free(); ideil_m_pipes3d_free(); g_last = nil;
}
#endif
