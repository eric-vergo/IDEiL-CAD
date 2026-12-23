/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
 * The draws of the 3D pass (c/ideil_r_3d.h) on Metal. The shaders (c/ideil_r_metal_msl_3d.c) are compiled
 * at the first use; when they do not compile, the pass draws nothing, says so once on stderr and answers
 * IDEIL_PASS3D_UNAVAILABLE. A draw is one render pass into the 3D target (RGBA8) and a depth texture of its
 * size (c/ideil_r_metal_mesh.m keeps it), cleared at every draw and stored (docs/design/pass3d.md says why).
 * The triangles are shaded with the depth test and its write on, each once, in the mesh's order and in the
 * color of its span or the faces' color, so a marked face never meets a second drawing of itself at its own
 * depth. Each is pushed back by its depth slope times the widest edge's width plus one pixel: across an edge's
 * quad a face around the edge comes nearer than the edge's line by at most its slope times that width, so the
 * faces hide no pixel of an edge that lies on them. Then the edges, as quads of the width in pixels, those
 * behind a face (depth greater, blended), those in front of every face (depth less or equal), and the marked
 * ones in front, wider; none writes depth. The pass is a command buffer of its own, committed at once on the
 * backend's queue (the seam: see the header). Main thread. Objective-C (ARC): Metal has no C interface. */
#ifdef __APPLE__
#import <Metal/Metal.h>
#include <stdio.h>
#include <string.h>
#include "ideil_r_metal.h"
#include "ideil_r_3d.h"
extern const char *ideil_m_msl_3d;  /* c/ideil_r_metal_msl_3d.c */
int ideil_m_mesh(uint32_t id, void *b[4], uint32_t *nt, uint32_t *ns); void ideil_m_meshes_free(void);  /* c/ideil_r_metal_mesh.m */
void *ideil_m_depth(int w, int h); int ideil_m_spans(const void *p, uint32_t n, uint32_t total);  /* c/ideil_r_metal_mesh.m */
static id<MTLRenderPipelineState> g_tri, g_edge; static id<MTLDepthStencilState> g_ds[3];
static id<MTLCommandBuffer> g_last; static int g_state;  /* 1 ready, -1 failed, 0 untried */
/* A draw's numbers as the shaders' struct U: clip matrix, normal matrix (3 columns of 4), pixels, width. */
typedef struct { float clip[16], nrm[12], vp[2], width, pad; } U;
static id<MTLDevice> dev(void) { return (__bridge id<MTLDevice>)ideil_m_device(); }  /* the backend's device */
/* A pipeline of vs and fs into RGBA8 and Depth32Float, blending the color (not the alpha) when blend; or nil. */
static id<MTLRenderPipelineState> pipeline3(id<MTLLibrary> lib, NSString *vs, NSString *fs, int blend, NSError **err) {
  MTLRenderPipelineDescriptor *d = [MTLRenderPipelineDescriptor new];
  d.vertexFunction = [lib newFunctionWithName:vs]; d.fragmentFunction = [lib newFunctionWithName:fs];
  d.depthAttachmentPixelFormat = MTLPixelFormatDepth32Float;
  MTLRenderPipelineColorAttachmentDescriptor *c = d.colorAttachments[0];
  c.pixelFormat = MTLPixelFormatRGBA8Unorm; c.blendingEnabled = blend;
  c.sourceRGBBlendFactor = MTLBlendFactorSourceAlpha; c.destinationRGBBlendFactor = MTLBlendFactorOneMinusSourceAlpha;
  c.sourceAlphaBlendFactor = MTLBlendFactorZero; c.destinationAlphaBlendFactor = MTLBlendFactorOne;  /* the target's alpha kept */
  return d.vertexFunction && d.fragmentFunction ? [dev() newRenderPipelineStateWithDescriptor:d error:err] : nil;
}
static id<MTLDepthStencilState> depth(MTLCompareFunction f, BOOL write) {  /* a depth test f, writing or not */
  MTLDepthStencilDescriptor *d = [MTLDepthStencilDescriptor new]; d.depthCompareFunction = f; d.depthWriteEnabled = write;
  return [dev() newDepthStencilStateWithDescriptor:d]; }
int ideil_r_pass3d_ready(void) {  /* the pipelines made once (see the header) */
  if (g_state) return g_state > 0;
  NSError *err = nil; MTLCompileOptions *o = [MTLCompileOptions new]; o.mathMode = MTLMathModeSafe;
  id<MTLLibrary> lib = dev() ? [dev() newLibraryWithSource:@(ideil_m_msl_3d) options:o error:&err] : nil;
  g_tri = lib ? pipeline3(lib, @"tri_vs", @"tri_fs", 0, &err) : nil; g_edge = lib ? pipeline3(lib, @"edge_vs", @"edge_fs", 1, &err) : nil;
  if (g_tri) { g_ds[0] = depth(MTLCompareFunctionLess, YES); g_ds[1] = depth(MTLCompareFunctionGreater, NO); g_ds[2] = depth(MTLCompareFunctionLessEqual, NO); }
  g_state = g_tri && g_edge && g_ds[0] && g_ds[1] && g_ds[2] ? 1 : -1;
  if (g_state < 0) fprintf(stderr, "ideil-gui: the 3D pass is unavailable: %s%s\n", !dev() ? "no Metal device" : !lib ?
    "its shaders did not compile: " : "a pipeline or depth state could not be made: ", err ? err.localizedDescription.UTF8String : "");
  return g_state > 0;
}
static void color(float o[4], uint32_t c) {  /* 0xRRGGBBAA as four floats from 0 to 1 */
  for (int i = 0; i < 4; i++) o[i] = (float)(c >> (24 - 8 * i) & 255) / 255.0f; }
static uint32_t word(const void *p, size_t i) { uint32_t v; memcpy(&v, (const char *)p + 4 * i, 4); return v; }  /* the word i of p, aligned or not */
/* The n triangles from `first` on of the index buffer ix, or (ix NULL) the n segments, in the color c. */
static void part(id<MTLRenderCommandEncoder> e, void *ix, uint32_t first, uint32_t n, uint32_t c) {
  float k[4]; color(k, c); [e setFragmentBytes:k length:sizeof k atIndex:0];
  if (n && ix) [e drawIndexedPrimitives:MTLPrimitiveTypeTriangle indexCount:3 * (NSUInteger)n indexType:MTLIndexTypeUInt32
    indexBuffer:(__bridge id<MTLBuffer>)ix indexBufferOffset:12 * (NSUInteger)first];
  else if (n) { [e setVertexBufferOffset:4 * (NSUInteger)first atIndex:1];
    [e drawPrimitives:MTLPrimitiveTypeTriangle vertexStart:0 vertexCount:6 instanceCount:n]; } }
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
  rp.colorAttachments[0].texture = (__bridge id<MTLTexture>)t->mtl; rp.colorAttachments[0].loadAction = MTLLoadActionClear;
  float k[4]; color(k, rgba[0]); rp.colorAttachments[0].clearColor = MTLClearColorMake(k[0], k[1], k[2], k[3]);
  rp.colorAttachments[0].storeAction = MTLStoreActionStore; rp.depthAttachment.texture = (__bridge id<MTLTexture>)dt;
  rp.depthAttachment.loadAction = MTLLoadActionClear; rp.depthAttachment.clearDepth = 1.0; rp.depthAttachment.storeAction = MTLStoreActionStore;
  id<MTLCommandBuffer> cb = [(__bridge id<MTLCommandQueue>)ideil_m_queue() commandBuffer];
  id<MTLRenderCommandEncoder> e = [cb renderCommandEncoderWithDescriptor:rp]; [e setVertexBytes:&u length:sizeof u atIndex:2];
  if (nt) { uint32_t to = 0; [e setRenderPipelineState:g_tri]; [e setDepthStencilState:g_ds[0]];
    [e setDepthBias:0 slopeScale:(ne ? width * IDEIL_PASS3D_MARK : width) + 1 clamp:0];  /* the faces behind the edges' lines: see above */
    [e setVertexBuffer:(__bridge id<MTLBuffer>)b[0] offset:0 atIndex:0];
    for (size_t i = 0; i < nf; i++) { uint32_t s = word(faces, 3 * i), n = word(faces, 3 * i + 1);
      part(e, b[1], to, s - to, rgba[1]); part(e, b[1], s, n, word(faces, 3 * i + 2)); to = s + n; }
    part(e, b[1], to, nt - to, rgba[1]); }
  if (ns && width > 0) { [e setRenderPipelineState:g_edge]; [e setDepthBias:0 slopeScale:0 clamp:0];
    [e setVertexBuffer:(__bridge id<MTLBuffer>)b[2] offset:0 atIndex:0]; [e setVertexBuffer:(__bridge id<MTLBuffer>)b[3] offset:0 atIndex:1];
    if (rgba[3] & 255) { [e setDepthStencilState:g_ds[1]]; part(e, NULL, 0, ns, rgba[3]); }  /* hidden, visible, marked */
    [e setDepthStencilState:g_ds[2]]; part(e, NULL, 0, ns, rgba[2]);
    u.width = width * IDEIL_PASS3D_MARK; [e setVertexBytes:&u length:sizeof u atIndex:2];
    for (size_t i = 0; i < ne; i++) part(e, NULL, word(edges, 3 * i), word(edges, 3 * i + 1), word(edges, 3 * i + 2)); }
  [e endEncoding]; [cb commit]; g_last = cb; return IDEIL_PASS3D_DONE;
}
void ideil_r_pass3d_wait(void) { [g_last waitUntilCompleted]; }  /* the last draw done on the GPU */
void ideil_r_pass3d_shutdown(void) {  /* see the header; the next use compiles the shaders again */
  ideil_r_pass3d_wait(); ideil_m_meshes_free(); g_last = nil; g_tri = g_edge = nil; g_ds[0] = g_ds[1] = g_ds[2] = nil; g_state = 0;
}
#endif
