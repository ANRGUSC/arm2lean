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
<<<<<<< HEAD
/* the fare at a bus stop below 1008: 63 streets with 16 stops each, a record for each street whose signed field picks the fare */
#define STREET(k) {6000 + 40 * (k), (k) * 5 % 16, 1950 + (k)}
#define STREETS(k) STREET(k), STREET(k + 1), STREET(k + 2), STREET(k + 3), STREET(k + 4), STREET(k + 5), STREET(k + 6)
static const struct { uint32_t length; int16_t line; uint16_t year; } streets[63] = {
  STREETS(0), STREETS(7), STREETS(14), STREETS(21), STREETS(28), STREETS(35), STREETS(42), STREETS(49), STREETS(56)};
static const uint16_t line_fare[16] = {180, 215, 250, 285, 320, 355, 390, 425, 460, 495, 530, 565, 600, 635, 670, 705};
uint32_t stop_fare(uint32_t stop) { return line_fare[streets[stop >> 4].line] + (stop > 999 ? 50 : 0); }
=======
/* A lamp's record in memory: mode, channel, brightness, spare. The brightness is at its maximum 255 and is lowered one notch at a time to the night level,
   which takes 20 ms a notch. Returns the milliseconds. The only count of the notches is the byte in the record, which nothing else changes. */
uint32_t dim_lamp(volatile uint8_t *lamp, uint8_t night) {
  uint32_t ms = 0;
  do { ms += 20; lamp[2] = lamp[2] - 1; } while (lamp[2] != night);
  return ms;
}
>>>>>>> origin/agent/surge/a64-wait
