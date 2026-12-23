/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
 * The native view: the window's content view. Layer-backed, flipped (the
 * origin at the top-left, as the GUI's points are), Retina aware: its size in device pixels is its bounds
 * times the window's backing scale, and a change of either calls the resized hook (the live-resize frame
 * of c/ideil_gui_live.m in the GUI). Its backing layer comes from the layer maker a drawing backend sets
 * (a CAMetalLayer), else AppKit's own; the event code below does not depend on it. Mouse buttons, drags,
 * motion, the wheel and the pinch go to the queue (c/ideil_native_pointer.c) with the numbering and scaling of
 * its records: the first press on a window that is not key acts (acceptsFirstMouse:), precise wheel deltas
 * are multiplied by 0.1. Keys and text: c/ideil_native_keys.m. Web
 * views, the title bar and the menu are subviews of this view, under AppKit's own hit test.
 * Main thread. Objective-C (ARC): NSView, NSEvent and CALayer are AppKit and Core Animation API. */
#ifdef __APPLE__
#import <Cocoa/Cocoa.h>
#include "ideil_native.h"
static void *(*g_make)(void); static void (*g_resized)(void);
/* A drawing backend's maker of the view's backing layer: a CALayer, retained (CFBridgingRetain). */
void ideil_native_set_layer_maker(void *(*make)(void)) { g_make = make; }
void ideil_native_set_resized(void (*fn)(void)) { g_resized = fn; }  /* called after each size or scale change */
void ideil_native_resized(void) { if (g_resized) g_resized(); }  /* the hook, when set */
/* AppKit's modifier flags in the key words' bits (1 Shift, 2 Control, 4 Option, 8 Command). */
uint32_t ideil_native_mods(NSEventModifierFlags f) {
  return (f & NSEventModifierFlagShift ? 1u : 0) | (f & NSEventModifierFlagControl ? 2u : 0) |
    (f & NSEventModifierFlagOption ? 4u : 0) | (f & NSEventModifierFlagCommand ? 8u : 0);
}
@implementation IdeilView
/* A layer-backed view of w x h points. */
- (instancetype)initWithFrame:(NSRect)r {
  if ((self = [super initWithFrame:r])) { self.wantsLayer = YES; self.layerContentsRedrawPolicy = NSViewLayerContentsRedrawNever; }
  return self;
}
- (CALayer *)makeBackingLayer { return g_make ? (__bridge_transfer CALayer *)g_make() : [super makeBackingLayer]; }  /* the backend's layer */
- (BOOL)isFlipped { return YES; }  /* top-left origin */
- (BOOL)isOpaque { return YES; }  /* the frame covers every pixel */
- (BOOL)acceptsFirstResponder { return YES; }  /* keys and text come here */
- (BOOL)acceptsFirstMouse:(NSEvent *)e { return YES; }  /* a press on a window that is not key acts */
/* The size in device pixels and the backing scale (1 or 2) now. */
- (void)pixels:(uint32_t *)w height:(uint32_t *)h scale:(double *)s {
  NSRect b = [self convertRectToBacking:self.bounds]; *w = (uint32_t)b.size.width; *h = (uint32_t)b.size.height;
  *s = self.window ? self.window.backingScaleFactor : 1;
}
- (void)setFrameSize:(NSSize)s { [super setFrameSize:s]; ideil_native_resized(); }  /* a resize, live or not */
/* A new backing scale (the window moved to a display of another scale): the layer follows, then the hook. */
- (void)viewDidChangeBackingProperties {
  [super viewDidChangeBackingProperties];
  if (self.window) self.layer.contentsScale = self.window.backingScaleFactor;
  ideil_native_resized();
}
- (NSPoint)at:(NSEvent *)e { return [self convertPoint:e.locationInWindow fromView:nil]; }  /* event point, top-left */
/* A button edge: b 0 left, 1 right, 2 middle (AppKit's buttonNumber for other buttons). A press commits
 * marked text first, so its text goes in at the caret before the click moves it; then it goes to the input
 * method, as NSTextView gives it (press-and-hold's accent menu closes), and the click acts in any case;
 * then no replacement range is taken until a plain commit (c/ideil_native_doc.m): the click can move the
 * caret, and a range that the input method took before names text at the old caret. */
- (void)edge:(NSEvent *)e button:(int)b down:(int)d {
  NSPoint p = [self at:e];
  if (d) { ideil_native_mark_commit(); [self.inputContext handleEvent:e]; ideil_native_pressed(); }
  ideil_native_button(b, d, p.x, p.y, ideil_native_mods(e.modifierFlags), e.timestamp);
}
/* A motion or drag event: the pointer's new point to the queue. */
- (void)moved:(NSEvent *)e { NSPoint p = [self at:e]; ideil_native_motion(p.x, p.y, ideil_native_mods(e.modifierFlags), e.timestamp); }
/* NSResponder's mouseDown, mouseUp, rightMouseDown, rightMouseUp, otherMouseDown, otherMouseUp,
 * mouseMoved, mouseDragged, rightMouseDragged and otherMouseDragged: each an edge or a motion. */
- (void)mouseDown:(NSEvent *)e { [self edge:e button:0 down:1]; }
- (void)mouseUp:(NSEvent *)e { [self edge:e button:0 down:0]; }
- (void)rightMouseDown:(NSEvent *)e { [self edge:e button:1 down:1]; }
- (void)rightMouseUp:(NSEvent *)e { [self edge:e button:1 down:0]; }
- (void)otherMouseDown:(NSEvent *)e { [self edge:e button:(int)e.buttonNumber down:1]; }
- (void)otherMouseUp:(NSEvent *)e { [self edge:e button:(int)e.buttonNumber down:0]; }
- (void)mouseMoved:(NSEvent *)e { [self moved:e]; }
- (void)mouseDragged:(NSEvent *)e { [self moved:e]; }
- (void)rightMouseDragged:(NSEvent *)e { [self moved:e]; }
- (void)otherMouseDragged:(NSEvent *)e { [self moved:e]; }
/* The wheel in lines (precise deltas x 0.1), with its phase and momentum phase. */
- (void)scrollWheel:(NSEvent *)e {
  double dx = e.scrollingDeltaX, dy = e.scrollingDeltaY;
  int precise = e.hasPreciseScrollingDeltas; if (precise) { dx *= 0.1; dy *= 0.1; }
  NSPoint p = [self at:e];
  ideil_native_scroll(p.x, p.y, dx, dy, ideil_native_mods(e.modifierFlags), (int)(e.phase | e.momentumPhase << 8), precise, e.timestamp);
}
/* Two fingers apart or together on the trackpad: the change of size since the event before. */
- (void)magnifyWithEvent:(NSEvent *)e {
  NSPoint p = [self at:e];
  ideil_native_pinch(p.x, p.y, e.magnification, ideil_native_mods(e.modifierFlags), (int)e.phase, e.timestamp);
}
@end
/* A new view of w x h points (retained for the caller: CFBridgingRelease it or make it a window's content). */
void *ideil_native_view_new(double w, double h) {
  return (__bridge_retained void *)[[IdeilView alloc] initWithFrame:NSMakeRect(0, 0, w, h)];
}
#endif
