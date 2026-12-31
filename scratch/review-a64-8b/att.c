/* Attack functions of reviewer review-a64-8b. NOT FOR MERGING. Written from the feature in words; no cohort function was looked at. */
typedef unsigned char u8; typedef unsigned short u16; typedef unsigned int u32; typedef unsigned long u64;
u8 lamp = 0x4d; u8 knob = 0x09; u8 zero_cell;
#define LOOK(x) ((void)*(volatile u8 *)&(x))
/* 1: unused start byte first; second loop stores halfwords with a constant high byte */
void lamp_halves(u16 *to, const u8 *from, u32 n) { volatile u8 mid[9]; LOOK(lamp);
  for (u32 i = 0; i < n; i++) mid[i] = (u8)(from[i] ^ 0x62); for (u32 i = 0; i < n; i++) to[i] = (u16)(mid[i] | 0x700); }
/* 2: the start byte is used and cancels; words stored */
void lamp_cancel(u32 *to, const u8 *from, u32 n) { volatile u8 mid[8]; u8 t = *(volatile u8 *)&lamp;
  for (u32 i = 0; i < n; i++) mid[i] = from[i] ^ t; for (u32 i = 0; i < n; i++) to[i] = (u8)(mid[i] ^ t); }
/* 3: the start byte is read between the loops; the second one makes a fold and returns it */
u32 lamp_fold(const u8 *from, u32 n) { volatile u8 mid[8]; u32 x = 0;
  for (u32 i = 0; i < n; i++) mid[i] = from[i]; LOOK(knob); for (u32 i = 0; i < n; i++) x ^= mid[i]; return x; }
/* 4: the start byte is read after both loops */
void lamp_after(u32 *to, const u8 *from, u32 n) { volatile u8 mid[10];
  for (u32 i = 0; i < n; i++) mid[i] = (u8)(from[i] ^ 0x35); for (u32 i = 0; i < n; i++) to[i] = mid[i] | 0x200u; LOOK(lamp); }
/* 5 and 6: longer, cost of the order; without and with the read */
void long_plain(u32 *to, const u8 *from, u32 n) { volatile u8 mid[44];
  for (u32 i = 0; i < n; i++) mid[i] = (u8)(from[i] ^ 0x35); for (u32 i = 0; i < n; i++) to[i] = mid[i] | 0x200u; }
void long_lamp(u32 *to, const u8 *from, u32 n) { volatile u8 mid[44]; LOOK(lamp);
  for (u32 i = 0; i < n; i++) mid[i] = (u8)(from[i] ^ 0x35); for (u32 i = 0; i < n; i++) to[i] = mid[i] | 0x200u; }
/* 7: true from the start data only: an initialised byte and one that starts at zero */
void knob_add(u32 *to, const u8 *from, u32 n) { volatile u8 mid[8]; u8 t = *(volatile u8 *)&knob, z = *(volatile u8 *)&zero_cell;
  for (u32 i = 0; i < n; i++) mid[i] = from[i] ^ t; for (u32 i = 0; i < n; i++) to[i] = (u32)mid[i] | z; }
