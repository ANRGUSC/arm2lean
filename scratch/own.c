/* Reviewer's controls and attacks for pull request 13 (scratch, not for merging). Written from the features in words. */
#include <stdint.h>
typedef volatile uint8_t vb;
/* k_: controls. A knob turned a fixed number of clicks while a tone is mixed, then a long row painted with a counter in a register */
uint32_t k_fixed(vb *knob, uint8_t *row, uint32_t n) {
  uint32_t tone = 1; *knob = 0;
  do { tone = (tone * 5) ^ 3; *knob = *knob + 1; } while (*knob != 9);
  for (uint32_t i = 0; i < n; i++) row[i] = 7;
  return tone;
}
/* the same with an input as the end, few clicks */
uint32_t k_few(vb *knob, uint8_t *row, uint32_t n, uint8_t stop) {
  uint32_t side = 0;
  do { side ^= 1; *knob = *knob - 1; } while (*knob != stop);
  for (uint32_t i = 0; i < n; i++) row[i] = 7;
  return side;
}
/* more than 64 clicks, and a result that is not linear */
uint32_t k_side(vb *knob, uint8_t stop) {
  uint32_t side = 0;
  do { side ^= 1; *knob = *knob - 1; } while (*knob != stop);
  return side;
}
uint8_t noticed = 0x37;
uint32_t k_side_start(vb *knob, uint8_t stop) {
  uint32_t side = 0; (void)*(vb *)&noticed;
  do { side ^= 1; *knob = *knob - 1; } while (*knob != stop);
  return side;
}
/* counter in a register, input as the end */
uint32_t k_reg(uint32_t n) { uint32_t t = 0; for (uint32_t i = 0; i != n; i++) { t += 3; __asm__ volatile("" : "+r"(t)); } return t; }
/* stores that move, from the far end */
void k_back(uint8_t *to, const uint8_t *from, uint32_t n) { while (n) { n--; to[n] = from[n] ^ 0x55; } }
/* counter in memory from an unknown start */
uint32_t k_open(vb *knob, uint8_t stop) { uint32_t c = 0; while (*knob != stop) { *knob = *knob + 1; c += 2; } return c; }
/* the exclusive monitor in every round */
uint32_t k_excl(uint32_t *seats, uint32_t full) { uint32_t c = 0; do { c += 5; } while (__atomic_add_fetch(seats, 1, __ATOMIC_RELAXED) != full); return c; }
/* w_: 32-bit growth that passes 2^32 */
uint64_t w_grow(vb *knob, uint8_t stop) { uint32_t t = 0; do { t += 0x10000000u; *knob = *knob - 1; } while (*knob != stop); return t; }
uint32_t w_full(vb *knob, uint8_t stop) { uint32_t t = 0; do { t += 20; *knob = *knob - 1; } while (*knob != stop); return t; }
/* the end moves with every round, in a register */
uint32_t m_end(vb *knob, uint8_t stop) { do { *knob = *knob - 3; stop--; } while (*knob != stop); return stop; }
/* the test reads another place than the one that counts */
uint32_t w_other(vb *knob, vb *dial, uint8_t stop) { uint32_t c = 0; do { *knob = *knob - 1; c++; } while (*dial != stop); return c; }
/* a second store that may hit the counter */
uint32_t w_hit(vb *rec, uint32_t k, uint8_t stop) { uint32_t c = 0; do { rec[k & 3] = 9; rec[2] = rec[2] - 1; c++; } while (rec[2] != stop); return c; }
/* second batch: the count itself is used in a way that is not linear, after the loop */
static uint32_t mixed(uint32_t c) { return c ^ (c >> 1); }
uint32_t g_few(vb *knob, uint8_t *row, uint32_t n, uint8_t stop) {
  uint32_t c = 0;
  do { c++; *knob = *knob - 1; } while (*knob != stop);
  for (uint32_t i = 0; i < n; i++) row[i] = 7;
  return mixed(c);
}
uint32_t g_long(vb *knob, uint8_t stop) { uint32_t c = 0; do { c++; *knob = *knob - 1; } while (*knob != stop); return mixed(c); }
uint32_t g_long_start(vb *knob, uint8_t stop) { uint32_t c = 0; (void)*(vb *)&noticed; do { c++; *knob = *knob - 1; } while (*knob != stop); return mixed(c); }
/* the exclusive monitor: atomic counting in a word of its own, and a load-exclusive beside a plain counter */
static uint32_t seats;
uint32_t e_add(uint32_t full) { uint32_t c = 0; *(volatile uint32_t *)&seats = 0; do { c += 5; } while (__atomic_add_fetch(&seats, 1, __ATOMIC_RELAXED) != full); return c; }
uint32_t e_mark(vb *knob, uint8_t stop) { uint32_t c = 0; do { (void)__builtin_arm_ldrex(&seats); c += 5; *knob = *knob - 1; } while (*knob != stop); return c; }
/* third batch: what is done with the count after the loop is easy for each number and hard for an unknown one */
#define DUO(N, F) \
uint32_t N##_few(vb *knob, uint8_t *row, uint32_t n, uint8_t stop) { uint32_t c = 0; do { c++; *knob = *knob - 1; } while (*knob != stop); \
  for (uint32_t i = 0; i < n; i++) row[i] = 7; return F; } \
uint32_t N##_long(vb *knob, uint8_t stop) { uint32_t c = 0; do { c++; *knob = *knob - 1; } while (*knob != stop); return F; } \
uint32_t N##_start(vb *knob, uint8_t stop) { uint32_t c = 0; (void)*(vb *)&noticed; do { c++; *knob = *knob - 1; } while (*knob != stop); return F; }
DUO(cube, c * c * c)
DUO(hash, (c * 0x9E3779B1u) >> 27)
DUO(part, 5040u / c)
DUO(turn, (c * c + 7) % 11u)
/* fourth batch: the claim is linear in the end value, the code gets there in a way that is only easy for a known count */
DUO(quot, (c * c + c) / (c + 1))
DUO(comb, c ^ 0xffu)
DUO(pick, (c & 0x55u) + (c & 0xaau))
/* fifth batch: the long loop with a counter in a register comes first */
uint32_t late(vb *knob, uint8_t *row, uint32_t n, uint8_t stop) {
  for (uint32_t i = 0; i < n; i++) row[i] = 7;
  uint32_t c = 0; do { c++; *knob = *knob - 1; } while (*knob != stop);
  return (c * c + c) / (c + 1);
}
