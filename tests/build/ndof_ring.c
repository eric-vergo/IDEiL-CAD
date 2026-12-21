/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
 * Exercise the product copy without a window or a device. One thread, local input.
 * A C test can inspect the ring before the Lean side drains it. */
#define NDOF_RING_TEST
#include "../../c/ideil_gui_ndof.c"
/* A full slot and a full ring must fit. A cut report is counted and disabled. */
int main(void) {
  uint8_t bytes[Limit + 1];
  memset(bytes, 17, sizeof bytes);
  push(0, 1, 0, bytes, -1);
  push(0, 256, 0, bytes, 1);
  push(0, 1, 0, NULL, 1);
  if (ring.count) return 1;
  for (unsigned i = 0; i < Capacity; i++) push(3, 255, i, bytes, Limit);
  if (ring.count != Capacity || ring.head || ring.lost) return 2;
  if (ring.cut || ring.rows[0].len != Limit || ring.rows[0].data[Limit-1] != 17) return 3;
  for (unsigned i = 0; i < Capacity + 1; i++) push(0, 2, i, bytes, Limit + 1);
  if (ring.count != Capacity || ring.head != 1 || ring.lost != Capacity + 1) return 4;
  if (ring.cut != Capacity + 1 || ring.rows[0].len || ring.rows[0].us != Capacity) return 5;
  if (ring.rows[1].us != 1 || ring.rows[0].id != 2 || ring.rows[0].slot != 0) return 6;
  return 0;
}
