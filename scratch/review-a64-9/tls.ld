/* Memory layout of every cohort image: code and constants in one segment, writable data in another. */
ENTRY(entry)
SECTIONS {
  . = 0x10000000;
  .text : { *(.text .text.*) } :text
  .rodata : { *(.rodata .rodata.*) } :text
  . = 0x20000000;
  .tdata : { KEEP(*(.tdata .tdata.*)) } :data :tls
  .data : { *(.data .data.*) } :data
  .bss : { *(.bss .bss.*) *(COMMON) } :data
  /DISCARD/ : { *(.eh_frame .eh_frame.* .comment .llvm_addrsig .note .note.*) }
}
PHDRS { text PT_LOAD FLAGS(5); data PT_LOAD FLAGS(6); tls PT_TLS FLAGS(6); }
