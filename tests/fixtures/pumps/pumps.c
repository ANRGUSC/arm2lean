/* A tank is filled by hand: each stroke of the pump raises the gauge, a byte in memory, by one, until it shows the mark. The gauge is the only count of the
   strokes that ends the loop. What is computed from the strokes afterwards is plain for each number of strokes, and not for an unknown one. */
#include <stdint.h>
typedef volatile uint8_t gauge;
uint8_t season = 3;
static uint32_t fill(gauge *g, uint8_t mark) {
  uint32_t strokes = 0;
  do { strokes++; *g = *g + 1; } while (*g != mark);
  return strokes;
}
/* the first stroke gives six cups, each later one two more: the cups for one stroke on average */
static uint32_t average(uint32_t strokes) { return (strokes * strokes + 5 * strokes) / strokes; }
/* looks at the season first and makes nothing of it: a start byte of the image is read */
uint32_t pump_season(gauge *g, uint8_t mark) { (void)*(gauge *)&season; return average(fill(g, mark)); }
/* then hoses down the yard, one flag stone after the other: a long loop with its counter in a register */
uint32_t pump_yard(gauge *g, uint8_t *stones, uint32_t count, uint8_t mark) {
  uint32_t strokes = fill(g, mark);
  for (uint32_t k = 0; k < count; k++) stones[k] = 0xF0;
  return average(strokes);
}
/* the yard first */
uint32_t yard_pump(gauge *g, uint8_t *stones, uint32_t count, uint8_t mark) {
  for (uint32_t k = 0; k < count; k++) stones[k] = 0xF0;
  return average(fill(g, mark));
}
