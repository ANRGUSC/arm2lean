/* Trial for the third run (agent a64-d34): widen up to 12 bytes through a buffer on the stack; the second loop stores words. */
#include <stdint.h>
void spread_bytes(uint32_t *to, const uint8_t *from, uint32_t len) {
    volatile uint8_t mid[12];
    for (uint32_t i = 0; i < len; i++) mid[i] = (uint8_t)~from[i];
    for (uint32_t i = 0; i < len; i++) to[i] = mid[i];
}
