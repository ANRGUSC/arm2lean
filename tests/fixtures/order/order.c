/* Three functions with a writable global and a loop over a buffer of any length, for tests/test_prove.py (order of the attempts). Built with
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
