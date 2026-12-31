/* Second set of reviewer review-a64-8b. NOT FOR MERGING. Longer, so that the rule for later loops fires (bound times turns over 64). */
typedef unsigned char u8; typedef unsigned short u16; typedef unsigned int u32;
u32 gain = 0x09; u32 zero_word;
void gain_halves(u16 *to, const u8 *from, u32 n) { volatile u8 mid[13]; (void)*(volatile u32 *)&gain;
  for (u32 i = 0; i < n; i++) mid[i] = (u8)(from[i] ^ 0x62); for (u32 i = 0; i < n; i++) to[i] = (u16)(mid[i] | 0x700); }
void gain_cancel(u32 *to, const u8 *from, u32 n) { volatile u8 mid[12]; u8 t = (u8)*(volatile u32 *)&gain;
  for (u32 i = 0; i < n; i++) mid[i] = from[i] ^ t; for (u32 i = 0; i < n; i++) to[i] = (u8)(mid[i] ^ t); }
void gain_three(u32 *to, const u8 *from, u32 n) { volatile u8 mid[11]; (void)*(volatile u32 *)&zero_word;
  for (u32 i = 0; i < n; i++) mid[i] = (u8)(from[i] ^ 0x0a); for (u32 i = 0; i < n; i++) mid[i] = (u8)(mid[i] ^ 0x50);
  for (u32 i = 0; i < n; i++) to[i] = mid[i] | 0x30000u; }
void gain_add(u32 *to, const u8 *from, u32 n) { volatile u8 mid[12]; u8 t = (u8)*(volatile u32 *)&gain, z = (u8)*(volatile u32 *)&zero_word;
  for (u32 i = 0; i < n; i++) mid[i] = from[i] ^ t; for (u32 i = 0; i < n; i++) to[i] = (u32)mid[i] | z; }
