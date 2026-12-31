/* bench/image.ld with one more section, for the thread-local variable of with_local.c. */
SECTIONS {
  . = 0x10000000;
  .text : { *(.text .text.*) } :text
  . = 0x20000000;
  .data : { *(.data .data.*) } :data
  .tdata : { *(.tdata .tdata.*) } :data :tls
  /DISCARD/ : { *(.eh_frame .eh_frame.* .comment .llvm_addrsig .note .note.*) }
}
PHDRS { text PT_LOAD FLAGS(5); data PT_LOAD FLAGS(6); tls PT_TLS FLAGS(4); }
