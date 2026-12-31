/* Second round of the reviewer's own functions. Not for merging. */
#include <stdint.h>
void tint(uint8_t *d, uint64_t n, uint8_t key) { for (uint64_t i = 0; i < n; i++) d[i] ^= key; }
/* the count is an 8-bit sum and can wrap */
void pad8(uint8_t *d, uint8_t n, uint8_t v) { uint8_t m = (uint8_t)(n + 3); for (uint8_t i = 0; i < m; i++) d[i] = v; }
