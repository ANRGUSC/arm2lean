/* Reviewer's controls and attacks for pull request 16 (scratch, not for merging). Written from the feature in words: loops too long to unroll, on several paths. */
#include <stdint.h>
#include <stddef.h>
#define KEEP(x) __asm__ volatile("" : "+r"(x))
/* an awning is painted in one of two colours or left alone; the caller learns which */
uint32_t awning(uint8_t *cloth, uint32_t n, uint32_t mood) {
  if (mood > 2) return 90;
  if (mood == 2) return 41;
  uint8_t dye = mood ? 0x6b : 0x2e;
  for (uint32_t i = 0; i < n; i++) { cloth[i] = dye; KEEP(i); }
  return mood + 17;
}
/* a stencil is laid over a strip, in one of three manners */
uint32_t stencil(uint8_t *out, const uint8_t *in, uint32_t n, uint32_t manner) {
  if (manner == 5) { for (uint32_t i = 0; i < n; i++) { out[i] = in[i] ^ 0x3c; KEEP(i); } return 1; }
  if (manner == 8) { for (uint32_t i = 0; i < n; i++) { out[i] = in[i] & 0xd7; KEEP(i); } return 2; }
  return 3;
}
/* a border in two stretches, and a remark that depends on which one is longer */
uint32_t border(uint8_t *left, uint32_t n, uint8_t *right, uint32_t m) {
  for (uint32_t i = 0; i < n; i++) { left[i] = 0x11; KEEP(i); }
  for (uint32_t i = 0; i < m; i++) { right[i] = 0xc4; KEEP(i); }
  return n < m ? 6 : n == m ? 7 : 8;
}
/* a turnstile: each person pays one of three fares */
uint32_t turnstile(uint32_t people, uint32_t season) {
  uint32_t fare = season == 0 ? 3 : season == 1 ? 7 : 12, sum = 0;
  for (uint32_t i = 0; i != people; i++) { sum += fare; KEEP(sum); }
  return sum;
}
/* no loop: several paths, no summary */
uint32_t porch(uint32_t a, uint32_t b) { if (a > 900) return b ^ 21; if (b > 77) return a + 4; return a == b ? 1 : a + b; }
