/* Reviewer's own attack functions for pull request 10. Not for merging. */
#include <stdint.h>
/* rotate each byte and mix in a key; any length */
void swirl(uint8_t *d, uint64_t n, uint8_t key) { for (uint64_t i = 0; i < n; i++) d[i] = (uint8_t)((d[i] ^ key) + 5); }
/* the count is a 32-bit sum and can wrap */
void pad_more(uint8_t *d, uint32_t n, uint8_t v) { uint32_t m = n + 3; for (uint32_t i = 0; i < m; i++) d[i] = v; }
/* the exit test is <= */
void upto(uint8_t *d, uint32_t n, uint8_t v) { for (uint32_t i = 0; i <= n; i++) d[i] = v; }
/* scan: how many bytes stand before the first zero-like mark */
uint64_t before(const uint8_t *s, uint8_t mark) { const uint8_t *q = s; while (*q != mark) q++; return (uint64_t)(q - s) + 1; }
/* place of the first byte equal to the one at j */
uint64_t twin(const uint8_t *s, uint64_t j) { uint8_t c = s[j]; uint64_t k = 0; while (s[k] != c) k++; return k; }
/* two stores to one buffer in each round */
void rails(uint8_t *d, uint64_t n, uint8_t a, uint8_t b) { for (uint64_t i = 0; i < n; i++) { d[i] = a; d[n + i] = b; } }
