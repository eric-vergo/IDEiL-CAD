/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
 * Product only. IOKit has a C interface. Device callbacks and jobs all run on the main thread
 * in the default run loop. Keep changes outside the ring. Drop oldest on overflow. The Lean
 * thread calls serially and copies the snapshot before the next call. Little endian, times in us. */
#include <stdint.h>
#include <string.h>
enum { Slots = 4, Capacity = 64, Limit = 257, Descriptor = 4096 };
typedef struct { uint64_t us; uint32_t slot, id, len; uint8_t data[Limit]; } Row;
typedef struct { uint32_t lost, cut, count, head; Row rows[Capacity]; } Ring;
static Ring ring;
/* Copy at most Limit bytes. A cut report marks a gap and is never decoded. */
static void push(uint32_t slot, uint32_t id, uint64_t us, const uint8_t *p, long n) {
  if (!p || n < 0 || id > 255) return;
  if (ring.count == Capacity) { ring.head = (ring.head + 1) % Capacity; ring.count--; ring.lost++; }
  Row *r = ring.rows + (ring.head + ring.count++) % Capacity;
  *r = (Row){.slot=slot, .id=id, .us=us, .len=n > Limit ? 0 : (uint32_t)n};
  if (n > Limit) { n = Limit; ring.cut++; }
  memcpy(r->data, p, n);
}
#ifndef NDOF_RING_TEST
#include <IOKit/hid/IOHIDManager.h>
#include <time.h>
#include "ideil_gui.h"
void ideil_gui_wake(void);
typedef struct { uint32_t kind, code, len; char name[128]; uint8_t desc[Descriptor]; } Change;
static struct { IOHIDDeviceRef d; uint8_t buf[Limit]; Change change; } slots[Slots];
static IOHIDManagerRef manager;
#define LOOP CFRunLoopGetMain(), kCFRunLoopDefaultMode
/* The callback buffer belongs to this slot. Wake once per pending group. */
static void receive(void *ctx, IOReturn rc, void *sender, IOHIDReportType type,
                    uint32_t id, uint8_t *p, CFIndex n) {
  unsigned i = (uintptr_t)ctx;
  if (rc || type != kIOHIDReportTypeInput || slots[i].d != sender || p != slots[i].buf) return;
  push(i, id, clock_gettime_nsec_np(CLOCK_UPTIME_RAW) / 1000, p, n);
  if (ring.count == 1) ideil_gui_wake();
}
/* Unschedule before releasing our reference. A replacement cannot inherit queued input. */
static void removeDevice(void *ctx, IOReturn rc, void *sender, IOHIDDeviceRef d) {
  for (unsigned i = 0; i < Slots; i++) if (d && slots[i].d == d) {
    slots[i].d = NULL; slots[i].change = (Change){.kind=2};
    for (unsigned j = 0; j < Capacity; j++) if (ring.rows[j].slot == i) ring.rows[j].len = 0;
    IOHIDDeviceUnscheduleFromRunLoop(d, LOOP); IOHIDDeviceClose(d, 0); CFRelease(d); ideil_gui_wake();
  }
}
/* Open once per device without seizing. A held device can begin sending after release. */
static void attach(void *ctx, IOReturn rc, void *sender, IOHIDDeviceRef d) {
  if (rc || !d || sender != manager) return;
  for (unsigned i = 0; i < Slots; i++) if (slots[i].d == d) return;
  for (unsigned i = 0; i < Slots; i++) if (!slots[i].d) {
    CFRetain(d); slots[i].d = d;
    Change *c = &slots[i].change; *c = (Change){.kind=1, .code=IOHIDDeviceOpen(d, 0)};
    CFTypeRef name = IOHIDDeviceGetProperty(d, CFSTR(kIOHIDProductKey));
    if (name && CFGetTypeID(name) == CFStringGetTypeID() &&
        !CFStringGetCString(name, c->name, sizeof c->name, kCFStringEncodingUTF8)) c->name[0] = 0;
    CFTypeRef data = IOHIDDeviceGetProperty(d, CFSTR(kIOHIDReportDescriptorKey));
    if (data && CFGetTypeID(data) == CFDataGetTypeID() && CFDataGetLength(data) <= Descriptor) {
      c->len = CFDataGetLength(data); CFDataGetBytes(data, CFRangeMake(0, c->len), c->desc);
    }
    if (!c->code || c->code == kIOReturnExclusiveAccess) {
      IOHIDDeviceRegisterInputReportCallback(d, slots[i].buf, Limit, receive, (void *)(uintptr_t)i);
      IOHIDDeviceScheduleWithRunLoop(d, LOOP);
    }
    ideil_gui_wake(); return;
  }
}
/* The manager watches usage 1:8. Device opens and schedules are independent of the manager. */
static void start(void) {
  const void *keys[] = {CFSTR(kIOHIDDeviceUsagePageKey), CFSTR(kIOHIDDeviceUsageKey)};
  CFNumberRef a = CFNumberCreate(NULL, kCFNumberIntType, &(int){1});
  CFNumberRef b = CFNumberCreate(NULL, kCFNumberIntType, &(int){8});
  CFDictionaryRef m = CFDictionaryCreate(NULL, keys, (const void *[]){a,b}, 2,
    &kCFTypeDictionaryKeyCallBacks, &kCFTypeDictionaryValueCallBacks);
  manager = IOHIDManagerCreate(NULL, kIOHIDManagerOptionIndependentDevices);
  if (!manager) { CFRelease(m); CFRelease(a); CFRelease(b); slots[0].change = (Change){1,1}; return; }
  IOHIDManagerSetDeviceMatching(manager, m); CFRelease(m); CFRelease(a); CFRelease(b);
  IOHIDManagerRegisterDeviceMatchingCallback(manager, attach, NULL);
  IOHIDManagerRegisterDeviceRemovalCallback(manager, removeDevice, NULL);
  IOHIDManagerScheduleWithRunLoop(manager, LOOP);
  if (IOHIDManagerOpen(manager, 0)) slots[0].change = (Change){.kind=1, .code=1};
}
_Static_assert(Slots * sizeof(Change) + sizeof(Ring) == 34880, "snapshot size");
/* Main thread. Start (1), stop (2) or copy changes and reports into the caller's buffer. */
void ideil_ndof(uint8_t op, uint8_t *out) {
  if (op == 1) { if (!manager) start(); return; }
  if (op == 2 && !manager) { memset(slots, 0, sizeof slots); return; }
  if (op == 2) {
    IOHIDManagerUnscheduleFromRunLoop(manager, LOOP);
    for (unsigned i = 0; i < Slots; i++) removeDevice(NULL, 0, NULL, slots[i].d);
    IOHIDManagerClose(manager, 0); CFRelease(manager); manager = NULL; memset(slots, 0, sizeof slots);
  }
  if (out) { for (unsigned i = 0; i < Slots; i++, out += sizeof(Change)) {
      memcpy(out, &slots[i].change, sizeof(Change)); slots[i].change.kind = 0;
    }
    memcpy(out, &ring, sizeof ring);
  }
  ring = (Ring){0};
}
#endif
