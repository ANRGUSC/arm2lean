/* Attack functions of reviewer review-a64-8. NOT FOR MERGING. Build: see build.sh */
typedef unsigned char u8; typedef unsigned int u32; typedef unsigned long u64;
u8 tint = 0x21;
#define PEEK() ((void)*(volatile u8 *)&tint)
/* reads a start byte that does not matter; second loop stores words, so summaries do not close it */
void pad_words(u32 *to, const u8 *from, u32 len) { volatile u8 mid[10]; PEEK();
  for (u32 i = 0; i < len; i++) mid[i] = from[i] ^ 0x5a; for (u32 i = 0; i < len; i++) to[i] = mid[i]; }
/* the same without the read: control */
void pad_plain(u32 *to, const u8 *from, u32 len) { volatile u8 mid[10];
  for (u32 i = 0; i < len; i++) mid[i] = from[i] ^ 0x5a; for (u32 i = 0; i < len; i++) to[i] = mid[i]; }
/* longer, for the cost of the third run */
void pad_long(u32 *to, const u8 *from, u32 len) { volatile u8 mid[30];
  for (u32 i = 0; i < len; i++) mid[i] = from[i] ^ 0x5a; for (u32 i = 0; i < len; i++) to[i] = mid[i]; }
/* reads a start byte that does not matter; any length, so summaries are needed */
void peek_flip(u8 *p, u64 n) { PEEK(); for (u64 i = 0; i < n; i++) p[i] ^= 0x81; }
/* two byte loops in a row, the start byte goes into the result */
void tint_two(u8 *to, const u8 *from, u32 len) { volatile u8 mid[40]; u8 t = *(volatile u8 *)&tint;
  for (u32 i = 0; i < len; i++) mid[i] = from[i] ^ t; for (u32 i = 0; i < len; i++) to[i] = mid[i] ^ 0x06; }
