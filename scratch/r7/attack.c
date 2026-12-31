/* Review of pull request 7: scans that end on stored data. Not for merging. */
#include <stdint.h>
/* how much of the buffer lies from the first 0 on */
uint64_t rest_from_zero(const uint8_t *s, uint64_t n) { uint64_t i = 0; while (s[i]) i++; return n - i; }
/* the same from the first ';' */
uint64_t rest_from_semi(const uint8_t *s, uint64_t n) { uint64_t i = 0; while (s[i] != ';') i++; return n - i; }
/* does not look at the first byte */
uint64_t scan_from_one(const uint8_t *s, uint64_t n) { uint64_t i = 1; while (s[i]) i++; return n - i; }
/* stores ahead of what it reads: the 0 is gone before the scan gets there */
void smear(uint8_t *s) { while (*s) { s[1] = 7; s++; } }
/* sets the top bit of every byte before the 0 */
void tag_name(uint8_t *s) { while (*s) { *s |= 0x80; s++; } }
/* counters that wrap before a far 0 */
uint32_t narrow8(const uint8_t *s) { uint8_t i = 0; while (s[i]) i++; return i; }
uint32_t narrow32(const uint8_t *s) { uint32_t i = 0; while (s[i]) i++; return i; }
/* reads two bytes per step */
uint64_t by_twos(const uint8_t *s, uint64_t n) { uint64_t i = 0; while (s[i]) i += 2; return n - i; }
