/* Two functions that read a small table at the square of a small input, for tests/test_prove.py (cases before the bounds of tables). Built with
   clang -Os -ffreestanding -fno-builtin -ffunction-sections -mgeneral-regs-only --target=aarch64-unknown-none-elf -c steps.c -o steps.o
   ld.lld -static --gc-sections --build-id=none -z max-page-size=4096 -T bench/image.ld -e NAME -u NAME steps.o -o NAME.elf */
static const unsigned char trim_tab[64] __attribute__((section(".rodata.trim_tab"))) = {4, 13, 22, 31, 40, 49, 58, 67, 76, 85, 94, 103, 112, 121, 2, 11, 20, 29, 38, 47, 56, 65, 74, 83, 92, 101, 110, 119, 0, 9, 18, 27, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 126, 7, 16, 25, 34, 43, 52, 61, 70, 79, 88, 97, 106, 115, 124, 5, 14, 23, 32, 41, 50, 59};
static const unsigned char dwell_tab[70] __attribute__((section(".rodata.dwell_tab"))) = {2, 5, 8, 11, 0, 3, 6, 9, 12, 1, 4, 7, 10, 13, 2, 5, 8, 11, 0, 3, 6, 9, 12, 1, 4, 7, 10, 13, 2, 5, 8, 11, 0, 3, 6, 9, 12, 1, 4, 7, 10, 13, 2, 5, 8, 11, 0, 3, 6, 9, 12, 1, 4, 7, 10, 13, 2, 5, 8, 11, 0, 3, 6, 9, 12, 1, 4, 7, 10, 13};
/* a correction by the speed squared, below 45; no correction from there on */
unsigned trim(unsigned speed, unsigned raw) { return speed < 45 ? raw - trim_tab[(speed * speed) >> 5] * 3u : raw; }
/* the table gives the number of turns of the loop */
unsigned dwell(unsigned level) {
    if (level >= 66) return 0;
    unsigned r = 1;
    for (unsigned i = 0, n = dwell_tab[(level * level) >> 6]; i < n; i++) { r = (r * 5) ^ i; __asm__ volatile(""); }
    return r;
}
