/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
 * The draws of the 3D pass (c/ideil_r_3d.h) on Metal. The shaders (c/ideil_r_metal_msl3.c) are compiled
 * at the first use; when they do not compile, the pass draws nothing, says so once on stderr and answers
 * IDEIL_R3_UNAVAILABLE. A draw is one render pass into the 3D target (RGBA8) and a depth texture of the
 * pass's own (32-bit float, private, made at the target's size, cleared at every draw and never stored,
 * so a draw never sees an earlier draw's depth): the triangles shaded with the depth test and its write
 * on, then the edges as quads of the width in pixels, those behind a face (depth greater, blended) and
 * those in front of every face (depth less or equal), neither writing depth. The pass is encoded into a
 * command buffer of its own and committed at once on the backend's queue (the seam: see the header).
 * Picking will add a second colour attachment of face and edge ids to the same pass. Main thread.
 * Objective-C (ARC): Metal has no C interface. */
#ifdef __APPLE__
#import <Metal/Metal.h>
#include <stdio.h>
#include <string.h>
#include "ideil_r_metal.h"
#include "ideil_r_3d.h"
extern const char *ideil_m_msl3;  /* c/ideil_r_metal_msl3.c */
int ideil_m_mesh(uint32_t id, void *b[4], uint32_t *nt, uint32_t *ns); void ideil_m_meshes_free(void);  /* c/ideil_r_metal_mesh.m */
static id<MTLRenderPipelineState> g_tri, g_edge; static id<MTLDepthStencilState> g_ds[3];
static id<MTLTexture> g_depth; static id<MTLCommandBuffer> g_last; static int g_state;  /* 1 ready, -1 failed, 0 untried */
/* A draw's numbers, laid out as the shaders' struct U: the clip matrix, the normal matrix (three columns of
 * four floats), the face, edge and hidden colours, the target's pixels, the edge width. */
typedef struct { float clip[16], nrm[12], face[4], edge[4], hidden[4], vp[2], width, pad; } U;
static id<MTLDevice> dev(void) { return (__bridge id<MTLDevice>)ideil_m_device(); }  /* the backend's device */
/* A pipeline of the functions vs and fs into RGBA8 and Depth32Float, blending the colour (not the alpha) when
 * blend; nil on a failure. */
static id<MTLRenderPipelineState> pipeline3(id<MTLLibrary> lib, NSString *vs, NSString *fs, int blend) {
  MTLRenderPipelineDescriptor *d = [MTLRenderPipelineDescriptor new];
  d.vertexFunction = [lib newFunctionWithName:vs]; d.fragmentFunction = [lib newFunctionWithName:fs];
  d.depthAttachmentPixelFormat = MTLPixelFormatDepth32Float;
  MTLRenderPipelineColorAttachmentDescriptor *c = d.colorAttachments[0];
  c.pixelFormat = MTLPixelFormatRGBA8Unorm; c.blendingEnabled = blend;
  c.sourceRGBBlendFactor = MTLBlendFactorSourceAlpha; c.destinationRGBBlendFactor = MTLBlendFactorOneMinusSourceAlpha;
  c.sourceAlphaBlendFactor = MTLBlendFactorZero; c.destinationAlphaBlendFactor = MTLBlendFactorOne;  /* the target's alpha kept */
  return d.vertexFunction && d.fragmentFunction ? [dev() newRenderPipelineStateWithDescriptor:d error:nil] : nil;
}
static id<MTLDepthStencilState> depth(MTLCompareFunction f, BOOL write) {  /* a depth test f, writing or not */
  MTLDepthStencilDescriptor *d = [MTLDepthStencilDescriptor new]; d.depthCompareFunction = f; d.depthWriteEnabled = write;
  return [dev() newDepthStencilStateWithDescriptor:d];
}
int ideil_r3_ready(void) {  /* the pipelines made once (see the header) */
  if (g_state) return g_state > 0;
  NSError *err = nil; MTLCompileOptions *o = [MTLCompileOptions new]; o.mathMode = MTLMathModeSafe;
  id<MTLLibrary> lib = dev() ? [dev() newLibraryWithSource:@(ideil_m_msl3) options:o error:&err] : nil;
  g_tri = lib ? pipeline3(lib, @"tri_vs", @"tri_fs", 0) : nil; g_edge = lib ? pipeline3(lib, @"edge_vs", @"edge_fs", 1) : nil;
  if (g_tri) { g_ds[0] = depth(MTLCompareFunctionLess, YES); g_ds[1] = depth(MTLCompareFunctionGreater, NO); g_ds[2] = depth(MTLCompareFunctionLessEqual, NO); }
  g_state = g_tri && g_edge && g_ds[0] && g_ds[1] && g_ds[2] ? 1 : -1;
  if (g_state < 0) fprintf(stderr, "ideil-gui: the 3D pass is unavailable: no Metal device, or its shaders did not "
    "compile: %s\n", err ? err.localizedDescription.UTF8String : "no device");
  return g_state > 0;
}
static id<MTLTexture> depthFor(int w, int h) {  /* the depth texture at w x h, made again when the size changed */
  if (!g_depth || (int)g_depth.width != w || (int)g_depth.height != h) {
    MTLTextureDescriptor *d = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatDepth32Float
      width:w height:h mipmapped:NO];
    d.usage = MTLTextureUsageRenderTarget; d.storageMode = MTLStorageModePrivate; g_depth = [dev() newTextureWithDescriptor:d];
  }
  return g_depth;
}
static void colour(float o[4], uint32_t c) { for (int i = 0; i < 4; i++) o[i] = (float)(c >> (24 - 8 * i) & 255) / 255.0f; }  /* RGBA */
/* Mesh `mesh` into target t (see the header): refused for a mesh not held, a target that is not a 3D target, a
 * width outside 0 to 64 (or not a number). */
int ideil_r3_draw(uint32_t mesh, IdeilRTex *t, const float clip[16], const float nrm[9], const uint32_t rgba[4],
                  float width) {
  if (!ideil_r3_ready()) return IDEIL_R3_UNAVAILABLE;
  void *b[4]; uint32_t nt, ns;
  if (!t || !t->target || t->format != IDEIL_R_RGBA8 || !ideil_m_mesh(mesh, b, &nt, &ns) || !(width >= 0 && width <= 64)
      || !depthFor(t->w, t->h)) return IDEIL_R3_REFUSED;
  U u = {{0}}; memcpy(u.clip, clip, sizeof u.clip);
  for (int c = 0; c < 3; c++) memcpy(u.nrm + 4 * c, nrm + 3 * c, 3 * sizeof *nrm);
  colour(u.face, rgba[1]); colour(u.edge, rgba[2]); colour(u.hidden, rgba[3]);
  u.vp[0] = (float)t->w; u.vp[1] = (float)t->h; u.width = width;
  MTLRenderPassDescriptor *rp = [MTLRenderPassDescriptor renderPassDescriptor];
  rp.colorAttachments[0].texture = (__bridge id<MTLTexture>)t->mtl; rp.colorAttachments[0].loadAction = MTLLoadActionClear;
  float k[4]; colour(k, rgba[0]); rp.colorAttachments[0].clearColor = MTLClearColorMake(k[0], k[1], k[2], k[3]);
  rp.colorAttachments[0].storeAction = MTLStoreActionStore; rp.depthAttachment.texture = g_depth;
  rp.depthAttachment.loadAction = MTLLoadActionClear; rp.depthAttachment.clearDepth = 1.0;
  rp.depthAttachment.storeAction = MTLStoreActionDontCare;
  id<MTLCommandBuffer> cb = [(__bridge id<MTLCommandQueue>)ideil_m_queue() commandBuffer];
  id<MTLRenderCommandEncoder> e = [cb renderCommandEncoderWithDescriptor:rp];
  [e setVertexBytes:&u length:sizeof u atIndex:2];
  if (nt) { [e setRenderPipelineState:g_tri]; [e setDepthStencilState:g_ds[0]]; [e setFragmentBytes:&u length:sizeof u atIndex:0];
    [e setVertexBuffer:(__bridge id<MTLBuffer>)b[0] offset:0 atIndex:0];
    [e drawIndexedPrimitives:MTLPrimitiveTypeTriangle indexCount:3 * (NSUInteger)nt indexType:MTLIndexTypeUInt32
      indexBuffer:(__bridge id<MTLBuffer>)b[1] indexBufferOffset:0]; }
  if (ns && width > 0) { [e setRenderPipelineState:g_edge];
    [e setVertexBuffer:(__bridge id<MTLBuffer>)b[2] offset:0 atIndex:0]; [e setVertexBuffer:(__bridge id<MTLBuffer>)b[3] offset:0 atIndex:1];
    for (int i = rgba[3] & 255 ? 1 : 2; i < 3; i++) {  /* the hidden edges (when not transparent), then the visible */
      [e setDepthStencilState:g_ds[i]]; [e setFragmentBytes:i == 1 ? u.hidden : u.edge length:sizeof u.edge atIndex:0];
      [e drawPrimitives:MTLPrimitiveTypeTriangle vertexStart:0 vertexCount:6 instanceCount:ns]; } }
  [e endEncoding]; [cb commit]; g_last = cb;
  return IDEIL_R3_DONE;
}
void ideil_r3_wait(void) { [g_last waitUntilCompleted]; }  /* the last draw done on the GPU */
void ideil_r3_shutdown(void) {  /* see the header; the next use compiles the shaders again */
  ideil_r3_wait(); ideil_m_meshes_free(); g_last = nil; g_depth = nil; g_tri = g_edge = nil; g_ds[0] = g_ds[1] = g_ds[2] = nil; g_state = 0;
}
#endif
