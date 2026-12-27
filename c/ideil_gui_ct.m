/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
 * One glyph at a time through CoreText, the app's only text renderer, for Lean's text atlas (c/ideil_gui_raster.c):
 * the system font at `pt` points and `weight` (400 regular, 600 semibold, 700 bold), a font file (1 the editor
 * font, 2 the Codicons), or the font CoreText's cascade picks for a character the font lacks; drawn black on white
 * with font smoothing in an RGB bitmap at `k` device pixels per point, coverage = 255 - green (Skia's way of
 * keeping CoreText's smoothing on any background); the advance from a one-character line; the editor font's
 * design numbers. An opened file stays open (g_open): main thread only, inside ideil_gui_on_main. Objective-C: no Lean binding. */
#import <Cocoa/Cocoa.h>
#import <CoreText/CoreText.h>
typedef struct { float adv, asc, desc; int w, h, ox, oy; unsigned char *mask; } IdeilCtGlyph;
enum { OPEN = 64 };  /* the most fonts kept open; past it the one opened first is let go */
typedef struct { float pt; int weight, fid; NSFont *font; } OpenFont;
static char g_file[32][1024]; static OpenFont g_open[OPEN]; static int g_next;
/* Font `fid`'s file (a .ttc: its first face), its open fonts let go: 1 the editor font, 2 the Codicons, 3-31 glyph faces; 0 is the system font. */
void ideil_ct_set_font(int fid, const char *path) {
  if (fid > 0 && fid < 32) snprintf(g_file[fid], 1024, "%s", path ? path : "");
  for (int i = 0; i < OPEN; i++) if (g_open[i].fid == fid) g_open[i].font = nil;
}
static NSFont *opened(float pt, int weight, int fid) {  /* font fid's file opened at pt points and weight; nil if none */
  CTFontRef f = NULL; const char *p = g_file[fid];
  CFArrayRef ds = p[0] ? CTFontManagerCreateFontDescriptorsFromURL((__bridge CFURLRef)[NSURL fileURLWithPath:@(p)]) : NULL;
  if (ds && CFArrayGetCount(ds) > 0) f = CTFontCreateWithFontDescriptor(CFArrayGetValueAtIndex(ds, 0), pt, NULL);
  if (ds) CFRelease(ds);
  if (!f && fid == 1) f = CTFontCreateWithName(CFSTR("Menlo-Regular"), pt, NULL);
  if (f && weight >= 600) { CTFontRef b = CTFontCreateCopyWithSymbolicTraits(f, pt, NULL, kCTFontBoldTrait, kCTFontBoldTrait); if (b) { CFRelease(f); f = b; } }
  return (__bridge_transfer NSFont *)f;
}
static NSFont *base(float pt, int weight, int fid) {  /* font fid (past 31: font 1) at pt points and weight; nil if none */
  if (fid == 0) return [NSFont systemFontOfSize:pt weight:weight >= 650 ? NSFontWeightBold : weight >= 500 ? NSFontWeightSemibold : NSFontWeightRegular];
  if (fid > 31) fid = 1;
  for (OpenFont *o = g_open; o < g_open + OPEN; o++) if (o->font && o->pt == pt && o->weight == weight && o->fid == fid) return o->font;
  NSFont *f = opened(pt, weight, fid);
  if (f) { g_open[g_next] = (OpenFont){pt, weight, fid, f}; g_next = (g_next + 1) % OPEN; }
  return f;
}
/* 1 and the glyph, or 0 (no font has it). `mask` (w x h bytes, malloc'd, may be NULL for a blank
 * glyph) belongs to the caller. ox / oy: the bitmap's left edge from the pen and its top edge above
 * the baseline, in device pixels; adv, asc, desc in points (asc / desc: the base font's). */
int ideil_ct_glyph(int cp, float pt, float k, int weight, int fid, IdeilCtGlyph *g) {
  @autoreleasepool {
    memset(g, 0, sizeof *g);
    NSFont *nf = base(pt, weight, fid); if (!nf) return 0;
    CTFontRef f = (__bridge CTFontRef)nf;
    g->asc = CTFontGetAscent(f); g->desc = CTFontGetDescent(f);
    UniChar u[2]; CFIndex n = 1;
    if (cp > 0xFFFF) { u[0] = 0xD800 + ((cp - 0x10000) >> 10); u[1] = 0xDC00 + ((cp - 0x10000) & 0x3FF); n = 2; }
    else u[0] = (UniChar)cp;
    CFStringRef str = CFStringCreateWithCharacters(NULL, u, n);
    CTFontRef use = CTFontCreateForString(f, str, CFRangeMake(0, n));
    CGGlyph gl[2] = {0, 0};
    int ok = use && CTFontGetGlyphsForCharacters(use, u, gl, n) && gl[0] != 0;
    if (ok) {
      NSDictionary *at = @{(id)kCTFontAttributeName: (__bridge id)use};
      NSAttributedString *as = [[NSAttributedString alloc] initWithString:(__bridge NSString *)str attributes:at];
      CTLineRef line = CTLineCreateWithAttributedString((__bridge CFAttributedStringRef)as);
      g->adv = (float)CTLineGetTypographicBounds(line, NULL, NULL, NULL); CFRelease(line);
      CGRect bb = CTFontGetBoundingRectsForGlyphs(use, kCTFontOrientationHorizontal, gl, NULL, 1);
      if (bb.size.width > 0 && bb.size.height > 0) {
        int x0 = (int)floor(bb.origin.x * k) - 2, y0 = (int)floor(bb.origin.y * k) - 2;
        int x1 = (int)ceil((bb.origin.x + bb.size.width) * k) + 2, y1 = (int)ceil((bb.origin.y + bb.size.height) * k) + 2;
        int w = x1 - x0, h = y1 - y0;
        CGColorSpaceRef cs = CGColorSpaceCreateDeviceRGB();
        CGContextRef c = CGBitmapContextCreate(NULL, w, h, 8, w * 4, cs, (CGBitmapInfo)kCGImageAlphaNoneSkipLast);
        CGColorSpaceRelease(cs);
        if (c) {
          CGContextSetRGBFillColor(c, 1, 1, 1, 1); CGContextFillRect(c, CGRectMake(0, 0, w, h));
          CGContextSetAllowsFontSmoothing(c, true); CGContextSetShouldSmoothFonts(c, true);
          CGContextSetAllowsAntialiasing(c, true); CGContextSetShouldAntialias(c, true);
          CGContextSetRGBFillColor(c, 0, 0, 0, 1);
          CGContextTranslateCTM(c, -x0, -y0); CGContextScaleCTM(c, k, k);
          CGPoint p = CGPointZero; CTFontDrawGlyphs(use, gl, &p, 1, c);
          const unsigned char *px = CGBitmapContextGetData(c);
          g->mask = malloc((size_t)w * h);
          if (g->mask) /* the bitmap's first row is its top */
            for (int i = 0; i < w * h; i++) g->mask[i] = (unsigned char)(255 - px[i * 4 + 1]);
          g->w = w; g->h = h; g->ox = x0; g->oy = y1; CGContextRelease(c);
        }
      }
    }
    if (use) CFRelease(use);
    CFRelease(str); return ok;
  }
}
/* Font `fid`'s design numbers for the editor cell (Lean's `IdeilGui.cellAdvance`): units per em, the `hhea`
 * ascent minus descent, and the advance of `M` in font units. 0 when a number is missing. */
int ideil_ct_units(int fid, int *upm, int *height, int *adv) { @autoreleasepool {
    CTFontRef f = (__bridge CTFontRef)base(12, 400, fid); if (!f) return 0; *upm = (int)CTFontGetUnitsPerEm(f);
    CTFontRef u = CTFontCreateCopyWithAttributes(f, (CGFloat)*upm, NULL, NULL); CFDataRef hh = CTFontCopyTable(u, kCTFontTableHhea, 0);
    const UInt8 *h = hh && CFDataGetLength(hh) >= 8 ? CFDataGetBytePtr(hh) : NULL; UniChar c = 'M'; CGGlyph g = 0; CGSize a = {0, 0};
    *height = h ? (short)(h[4] << 8 | h[5]) - (short)(h[6] << 8 | h[7]) : 0;
    if (CTFontGetGlyphsForCharacters(u, &c, &g, 1)) CTFontGetAdvancesForGlyphs(u, kCTFontOrientationHorizontal, &g, &a, 1);
    *adv = (int)lround(a.width); if (hh) CFRelease(hh); CFRelease(u); return *upm > 0 && *height > 0 && *adv > 0;
} }
/* The line box of font `fid` at `pt` (ascent + descent, points) and its ascent. */
void ideil_ct_metrics(float pt, int weight, int fid, float *box, float *asc) { @autoreleasepool {
    CTFontRef f = (__bridge CTFontRef)base(pt, weight, fid);
    *asc = f ? CTFontGetAscent(f) : pt; *box = f ? CTFontGetAscent(f) + CTFontGetDescent(f) : pt * 1.2f;
} }
