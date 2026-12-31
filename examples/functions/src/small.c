/* Small functions of our own, compiled with clang -Os. SPDX: same licence as the repository. */
#include <stdint.h>
uint32_t clamp_u32(uint32_t x, uint32_t lo, uint32_t hi) { return x < lo ? lo : x > hi ? hi : x; }
uint32_t abs_diff(uint32_t a, uint32_t b) { return a > b ? a - b : b - a; }
uint64_t mul_add(uint64_t a, uint64_t b, uint64_t c) { return a * b + c; }
/* memory */
uint32_t load_be32(const uint8_t *p) { return (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 | p[3]; }
void store_le32(uint8_t *p, uint32_t v) { for (int i = 0; i < 4; i++) p[i] = (uint8_t)(v >> 8 * i); }
/* loops, the last one with a length that the caller chooses */
void clear16(uint8_t *p) { for (int i = 0; i < 16; i++) p[i] = 0; }
uint32_t sum8(const uint8_t *p) { uint32_t s = 0; for (int i = 0; i < 8; i++) s += p[i]; return s; }
uint32_t count_byte(const uint8_t *p, uint32_t n, uint8_t c) { uint32_t k = 0; for (uint32_t i = 0; i < n; i++) k += p[i] == c; return k; }
/* one function that calls another, with a stack frame */
__attribute__((noinline)) static uint32_t bigger(uint32_t a, uint32_t b) { return a > b ? a : b; }
uint32_t max4(uint32_t a, uint32_t b, uint32_t c, uint32_t d) { return bigger(bigger(a, b), bigger(c, d)); }
/* an array on the stack */
void reverse4(uint32_t *p) { volatile uint32_t t[4]; for (int i = 0; i < 4; i++) t[i] = p[i]; for (int i = 0; i < 4; i++) p[i] = t[3 - i]; }
/* exclusive and release accesses: take the lock at p[0] if it is free, then count in p[1] */
uint32_t try_lock(uint8_t *p) {
    if (__atomic_exchange_n(&p[0], 1, __ATOMIC_ACQUIRE)) return 0;
    __atomic_store_n(&p[1], p[1] + 1, __ATOMIC_RELEASE);
    return 1;
}
/* buffers of any length: no bound on the number of iterations */
void number_bytes(uint8_t *p, uint64_t len) { for (uint64_t i = 0; i < len; i++) p[i] = (uint8_t)i; }
void take_inverted(uint8_t *to, const uint8_t *from, uint32_t len) { while (len--) *to++ = (uint8_t)~*from++; }
void keep_bits(uint8_t *p, uint32_t len, uint8_t bits) { for (uint32_t k = 0; k != len; k++) p[k] &= bits; }

/* tables with more entries than a proof can go through one by one (tables.h is written by tables.py):
   a long table at a 14-bit index, and a table in two stages at a 16-bit code (piece numbers; a piece has 64 entries and takes 80) */
#include "tables.h"
uint32_t shade_of(uint32_t level) { return level < 16384 ? shade_tab[level] : 255; }
uint32_t tier_of(uint32_t code) { return code < 65536 ? tier_leaf[tier_root[code >> 6] * 80 + (code & 63)] : 7; }
/* a signed argument: no grade below zero, a table up to 4095 points, 9 beyond */
uint32_t grade_of(int32_t points) { return points < 0 ? 0 : points >> 12 ? 9 : grade_tab[points]; }
/* all but the last 1, 2, 4 .. 32 bytes of a buffer of any length: the count holds a shift by an argument */
void wipe_front(uint8_t *p, uint64_t len, uint8_t order, uint8_t v) { for (uint64_t n = len - (UINT64_C(1) << order), i = 0; i < n; i++) p[i] = v; }
/* two loops in a row over one length of at most 48: the second reads what the first has left on the stack */
void relay_bytes(uint8_t *to, const uint8_t *from, uint32_t len) {
    volatile uint8_t mid[48];
    for (uint32_t i = 0; i < len; i++) mid[i] = (uint8_t)~from[i];
    for (uint32_t i = 0; i < len; i++) to[i] = (uint8_t)(mid[i] ^ 0x0f);
}
/* the same with words in the second loop, up to 12: a summary of that loop does not reach the contract yet, so the proof unrolls after all */
void spread_bytes(uint32_t *to, const uint8_t *from, uint32_t len) {
    volatile uint8_t mid[12];
    for (uint32_t i = 0; i < len; i++) mid[i] = (uint8_t)~from[i];
    for (uint32_t i = 0; i < len; i++) to[i] = mid[i];
}
/* two loops of that kind, up to 11 bytes, after a look at a global whose value is not used: true whatever the global holds, and proved by unrolling */
uint8_t noted = 0x21;
void note_bytes(uint32_t *to, const uint8_t *from, uint32_t len) {
    volatile uint8_t mid[11];
    (void)*(volatile uint8_t *)&noted;
    for (uint32_t i = 0; i < len; i++) mid[i] = (uint8_t)(from[i] ^ 0x18);
    for (uint32_t i = 0; i < len; i++) to[i] = mid[i] | 0x100u;
}
/* a loop that data ends: the place of the first byte with this value, which the caller promises is there */
uint64_t find_first(const uint8_t *p, uint8_t wanted) { uint64_t k = 0; while (p[k] != wanted) k++; return k; }
/* rounds that only the contract bounds: the first digit behind the point that is not 0, of a fraction of 128 bits, as a mark from a table. Each round
   multiplies two words by ten, with a carry from the lower to the upper one. What is left of the fraction stays in place */
static const uint8_t marks[11] = {97, 99, 101, 103, 105, 107, 109, 111, 113, 115, 117};
uint32_t first_digit(uint64_t *f) {
    uint64_t lo = f[0], hi = f[1], digit;
    do {
        __uint128_t a = (__uint128_t)lo * 10, b = (__uint128_t)hi * 10 + (uint64_t)(a >> 64);
        lo = (uint64_t)a; hi = (uint64_t)b; digit = (uint64_t)(b >> 64);
    } while (!digit);
    f[0] = lo; f[1] = hi;
    return marks[digit];
}
/* loops under a precondition that is recursive too, short enough to be unrolled: the first of 4 bytes that is not 0; how often x is halved until it is
   at most 5; ones at the low end of a byte */
uint32_t first_used(const uint8_t *p) { uint32_t k = 0; while (!p[k]) k++; return p[k]; }
uint32_t halvings(uint32_t x) { uint32_t k = 0; while (x > 5) { x >>= 1; k++; } return k; }
uint32_t low_ones(uint8_t x) { uint32_t k = 0; while (x & 1) { x >>= 1; k++; } return k; }
