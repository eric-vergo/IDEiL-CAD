/* Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
 * Included ahead of each file of c/ that takes Lean objects when it is compiled with the memory checkers
 * (scripts/NativeCheck.lean); no other build reads it. The memory of a Lean array or string comes from the allocator
 * of Lean's runtime, which the address checker does not know: a read past its end is not reported. Here the bytes of
 * an array or string that Lean passes are a copy in a block of exactly their size, so that such a read is. An array
 * that the C code makes itself (lean_alloc_sarray) keeps its own bytes, because they are written: a write past its
 * end is not reported. A thread keeps its last 256 copies, so a pointer that is kept long after the call is
 * reported as a use after free. */
#include <lean/lean.h>
#include <stdlib.h>
#include <string.h>
static __thread void *chk_copy[256], *chk_made[16];
static __thread unsigned chk_ncopy, chk_nmade;
/* n bytes at p in a block of their own; the oldest copy is freed */
__attribute__((unused)) static void *chk_bytes(const void *p, size_t n) {
  void **s = &chk_copy[chk_ncopy++ % 256], *q = malloc(n);  /* a block of no bytes for n = 0: any read of it is reported */
  if (!q) abort();
  memcpy(q, p, n); free(*s); return *s = q;
}
/* lean_alloc_sarray, the array remembered as made here */
__attribute__((unused)) static lean_object *chk_alloc(unsigned w, size_t n, size_t cap) {
  return chk_made[chk_nmade++ % 16] = lean_alloc_sarray(w, n, cap); }
__attribute__((unused)) static uint8_t *chk_sarray(lean_object *o) {  /* the bytes of an array: its own when it was made here */
  for (int i = 0; i < 16; i++) if (chk_made[i] == o) return lean_sarray_cptr(o);
  return (uint8_t *)chk_bytes(lean_sarray_cptr(o), lean_sarray_size(o) * lean_sarray_elem_size(o)); }
__attribute__((unused)) static const char *chk_string(b_lean_obj_arg o) {  /* the bytes of a string with the zero at its end */
  return (const char *)chk_bytes(lean_string_cstr(o), lean_string_size(o)); }
#define lean_alloc_sarray(w, n, cap) chk_alloc(w, n, cap)
#define lean_sarray_cptr(o) chk_sarray((lean_object *)(o))
#define lean_string_cstr(o) chk_string(o)
