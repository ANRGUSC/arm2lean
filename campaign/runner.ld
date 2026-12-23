ENTRY(_start)
SECTIONS {
  .pool 0x200120 : { *(.pool) }
  .ports 0x2103c4 : { *(.ports) }
  .text 0x230000 : { *(.text) }
  .bss 0x240000 : { *(.bss) }
}
