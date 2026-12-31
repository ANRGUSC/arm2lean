/* Functions that need the start values of the image's writable data, for tests/test_prove.py. Written for these tests.
   Built from the repository's root with
     clang -Os -ffreestanding -ffunction-sections -mgeneral-regs-only --target=aarch64-unknown-none-elf -c FILE.c -o FILE.o
     ld.lld -static --gc-sections --build-id=none -T bench/image.ld -e NAME -u NAME FILE.o -o NAME.elf
   next_step (startdata.c): `step` is initialised, `total` starts at zero, and `spare` shares the section of `step` although
   no code names it. So the image's start data has more bytes than the function reaches. */
unsigned step = 5;
unsigned spare[3] = {7, 7, 7};
unsigned total;
unsigned next_step(void) { unsigned r = step + total; total = r; step = 1; return r; }
