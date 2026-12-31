/* Review probes of agent review-a64-9, written from scratch from features in words. Not for merging. */
#ifdef GAIN      /* reads an initialised global that nothing writes; `other` is start data that no code names */
unsigned gain = 3; unsigned other[4] = {9, 8, 7, 6};
unsigned scale_by(unsigned x) { return x * gain; }
#endif
#ifdef BASE      /* reads an initialised and a zero-filled global, writes neither */
unsigned base_level = 100; unsigned trim;
unsigned level_of(unsigned x) { return (base_level - trim) ^ x; }
#endif
#ifdef KEEP      /* writes a global before it reads it: true for any data */
unsigned kept = 77;
unsigned keep_and_flip(unsigned x) { *(volatile unsigned *)&kept = x; return ~*(volatile unsigned *)&kept; }
#endif
#ifdef PEEK      /* reads a global, but the result does not depend on it: true for any data */
unsigned mood = 12;
unsigned after(unsigned x) { (void)*(volatile unsigned *)&mood; return x + 1; }
#endif
#ifdef HOLE      /* two reached globals with padding between their sections */
unsigned short lead = 6; unsigned long long tail;
unsigned long long span(unsigned x) { return lead + tail + x; }
#endif
#ifdef LOCALS    /* true for any data; the ELF also has a thread-local section that this code never touches */
__thread unsigned slot __attribute__((used)) = 9; unsigned kept = 77;
unsigned keep_and_flip(unsigned x) { *(volatile unsigned *)&kept = x; return ~*(volatile unsigned *)&kept; }
#endif
#ifdef SUM       /* reads an initialised and a zero-filled global, writes neither */
unsigned opening = 250; unsigned drift;
unsigned balance(unsigned x) { return x + opening + drift; }
#endif
#ifdef BYTE      /* one region; reads an initialised global; `spare_room` is start data that no code names */
unsigned bias = 4; unsigned spare_room[8] = {1, 1, 1, 1, 1, 1, 1, 1};
unsigned biased(const unsigned char *p) { return *p + bias; }
#endif
#ifdef LOCALS2   /* needs a start value; the ELF also has a thread-local section */
__thread unsigned slot __attribute__((used)) = 9; unsigned gain = 3;
unsigned scale_by(unsigned x) { return x * gain; }
#endif
