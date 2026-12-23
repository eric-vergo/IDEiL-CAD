/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
 * The pipelines and depth states of the 3D pass (c/ideil_r_metal_3d.m) on Metal, made once, at the pass's first
 * use, from the shaders of c/ideil_r_metal_msl_3d.c. When they cannot be made, that is said once on stderr, and
 * the pass answers IDEIL_PASS3D_UNAVAILABLE until its end. Main thread. Objective-C (ARC): Metal has no C
 * interface. */
#ifdef __APPLE__
#import <Metal/Metal.h>
#include <stdio.h>
#include "ideil_r_metal.h"
#include "ideil_r_3d.h"
extern const char *ideil_m_msl_3d;  /* c/ideil_r_metal_msl_3d.c */
static id<MTLRenderPipelineState> g_pipe[3]; static id<MTLDepthStencilState> g_ds[3];
static int g_state;  /* 1 ready, -1 failed, 0 untried */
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
  return [dev() newDepthStencilStateWithDescriptor:d];
}
int ideil_r_pass3d_ready(void) {  /* the pipelines made once (see the header) */
  if (g_state) return g_state > 0;
  NSError *err = nil; MTLCompileOptions *o = [MTLCompileOptions new]; o.mathMode = MTLMathModeSafe;
  id<MTLLibrary> lib = dev() ? [dev() newLibraryWithSource:@(ideil_m_msl_3d) options:o error:&err] : nil;
  for (int i = 0; lib && i < 3; i++) g_pipe[i] = pipeline3(lib, i == 1 ? @"edge_vs" : @"tri_vs", i == 1 ? @"edge_fs" : @"tri_fs", i > 0, &err);
  if (lib) { g_ds[0] = depth(MTLCompareFunctionLess, YES); g_ds[1] = depth(MTLCompareFunctionGreater, NO); g_ds[2] = depth(MTLCompareFunctionLessEqual, NO); }
  g_state = g_pipe[0] && g_pipe[1] && g_pipe[2] && g_ds[0] && g_ds[1] && g_ds[2] ? 1 : -1;
  if (g_state < 0) fprintf(stderr, "ideil-gui: the 3D pass is unavailable: %s%s\n", !dev() ? "no Metal device" : !lib ?
    "its shaders did not compile: " : "a pipeline or depth state could not be made: ", err ? err.localizedDescription.UTF8String : "");
  return g_state > 0;
}
/* For the draws, once ideil_r_pass3d_ready said 1: pipeline i, which are the triangles (0), the edges, blended (1),
 * and the triangles blended (2), which with an alpha of 0 draw into the depth alone. */
void *ideil_m_pipe3d(int i) { return (__bridge void *)g_pipe[i]; }
/* For the draws: depth state i, which are less with depth writes (0), greater (1) and less or equal (2). */
void *ideil_m_state3d(int i) { return (__bridge void *)g_ds[i]; }
void ideil_m_pipes3d_free(void) {  /* all let go; the next use makes them again */
  for (int i = 0; i < 3; i++) { g_pipe[i] = nil; g_ds[i] = nil; }
  g_state = 0;
}
#endif
