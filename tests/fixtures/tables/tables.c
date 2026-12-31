/* For tests/test_prove.py: a table read that the proof tool must refuse.
   Built like the examples: clang -Os -ffreestanding -fno-builtin -ffunction-sections -mgeneral-regs-only
   --target=aarch64-unknown-none-elf, then ld.lld -static --gc-sections --build-id=none -z max-page-size=4096
   -T bench/image.ld -e shade_past_end -u shade_past_end. */
#include <stdint.h>
#include "../../../examples/functions/src/tables.h"

/* the mask lets the index pass the end of the table of 16384 entries: nothing in the image is read there */
uint32_t shade_past_end(uint32_t level) { return shade_tab[level & 32767]; }
