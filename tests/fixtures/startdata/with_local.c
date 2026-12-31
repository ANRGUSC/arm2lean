/* An ELF without a usable list of start data: beside ordinary globals it has a thread-local variable that no code names, in a writable section
   of its own. For tests/test_prove.py. Built from the repository's root with
     clang -Os -ffreestanding -ffunction-sections -mgeneral-regs-only --target=aarch64-unknown-none-elf -c FILE.c -o FILE.o
     ld.lld -static --gc-sections --build-id=none -T with_local.ld -e NAME -u NAME -u own FILE.o -o NAME.elf
   echo_level writes the global before it reads it: true for any start data. raise_level needs its start value. */
_Thread_local unsigned own = 9;
unsigned level = 3;
unsigned echo_level(unsigned x) { *(volatile unsigned *)&level = x; return *(volatile unsigned *)&level + 1; }
unsigned raise_level(unsigned x) { unsigned r = x + level; level = 8; return r; }
