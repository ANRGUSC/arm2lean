/* Four functions with a writable global and a loop over a buffer of any length, for tests/test_prove.py (order of the attempts). Built with
   clang -Os -ffreestanding -fno-builtin -ffunction-sections -mgeneral-regs-only --target=aarch64-unknown-none-elf -c order.c -o order.o
   ld.lld -static --gc-sections --build-id=none -z max-page-size=4096 -T bench/image.ld -e NAME -u NAME order.o -o NAME.elf */
unsigned char mask = 0x33;
/* reads the start value of `mask`: true for the start data of the ELF only */
void veil(unsigned char *p, unsigned long n) {
    unsigned char m = mask;
    for (unsigned long i = 0; i < n; i++) p[i] ^= m;
}
/* sets `mask` before it reads it: true for any start data */
void veil_reset(unsigned char *p, unsigned long n) {
    *(volatile unsigned char *)&mask = 0x55;
    unsigned char m = *(volatile unsigned char *)&mask;
    for (unsigned long i = 0; i < n; i++) p[i] ^= m;
}
/* reads `mask` and does not use it: true for any start data, but only with a loop summary */
void veil_peek(unsigned char *p, unsigned long n) {
    (void)*(volatile unsigned char *)&mask;
    for (unsigned long i = 0; i < n; i++) p[i] ^= 0x66;
}
/* reads `mask` and does not use it, then two loops over one length of at most 48, then a loop of any length: the rule for later loops stops the first run,
   and without that rule the last loop is too long to unroll. Length 4, the shortest in the test, skips the last loop: that path leaves the first
   loop before the rule counts it, and would come to the last loop in the first run */
void veil_third(unsigned char *p, unsigned long n, unsigned char *q, unsigned long m) {
    volatile unsigned char mid[48];
    (void)*(volatile unsigned char *)&mask;
    for (unsigned long i = 0; i < n; i++) mid[i] = p[i];
    for (unsigned long i = 0; i < n; i++) p[i] = mid[i] ^ 0x21;
    if (n > 4) for (unsigned long i = 0; i < m; i++) q[i] ^= 0x66;
}
