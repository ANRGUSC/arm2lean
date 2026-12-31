#include <stdint.h>
/* the first 512, 1024, 2048 or 4096 bytes get the value: a literal count once the exponent is known */
void paint_pages(uint8_t *p, uint8_t k, uint8_t v) { for (uint32_t n = UINT32_C(512) << k; n; n--) *p++ = v; }
/* a literal count, no exponent */
void paint_300(uint8_t *p, uint8_t v) { for (uint32_t n = 300; n; n--) *p++ = v; }
