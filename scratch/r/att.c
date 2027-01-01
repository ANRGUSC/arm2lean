#include <stdint.h>
/* reviewer's own attack functions, not for merging */
/* a candle that is 7 mm shorter each hour, until under 40 mm */
uint32_t candle(uint32_t mm) { while (mm >= 40) { mm -= 7; __asm__ volatile("" : "+r"(mm)); } return mm; }
/* a sum of two words that triples until its upper word reaches a goal */
uint64_t savings(uint64_t lo, uint64_t hi, uint64_t goal, uint64_t add) {
  unsigned __int128 v = (unsigned __int128)hi << 64 | lo;
  while ((uint64_t)(v >> 64) < goal) v = v * 3 + add;
  return (uint64_t)v;
}
/* seats: an odd group gives three to the balcony, an even one is halved and the hall is marked; each side writes elsewhere */
uint32_t seats(uint32_t n, volatile uint8_t *balcony, volatile uint8_t *hall) {
  while (n > 9) { if (n & 1) { *balcony = *balcony + 1; n -= 3; } else { *hall = *hall + 2; n >>= 1; } }
  return n;
}
/* two loops in a row, each byte inverted on the stack and then widened, for five sizes */
#define WIDEN(N) void widen##N(uint32_t *to, const uint8_t *from, uint32_t len) { volatile uint8_t mid[N]; \
  for (uint32_t i = 0; i < len; i++) mid[i] = (uint8_t)~from[i]; for (uint32_t i = 0; i < len; i++) to[i] = mid[i]; }
WIDEN(16) WIDEN(20) WIDEN(24) WIDEN(28) WIDEN(32) WIDEN(48) WIDEN(64) WIDEN(76)
