// Freestanding Linux ABI. Replay all inputs, write little-endian W0 results.
.section .pool,"a"
.incbin "rodata.bin"
.section .ports,"ax"
.incbin "text.bin"
.text
.global _start
_start:
    adr x19, functions
    adr x20, inputs
    adr x21, outputs
    mov x22, #100
1:
    ldr x23, [x19], #8
    mov x24, #256
    mov x25, x20
2:
    ldp w0, w1, [x25]
    ldr w2, [x25, #8]
    add x25, x25, #12
    blr x23
    str w0, [x21], #4
    subs x24, x24, #1
    b.ne 2b
    subs x22, x22, #1
    b.ne 1b
    adr x1, outputs
3:
    sub x2, x21, x1
    mov x0, #1
    mov x8, #64
    svc #0
    cmp x0, #0
    b.le 4f
    add x1, x1, x0
    cmp x1, x21
    b.ne 3b
    mov x0, #0
    b 5f
4:
    mov x0, #1
5:
    mov x8, #93
    svc #0
.balign 8
functions:
.incbin "functions.bin"
inputs:
.incbin "vectors.bin"
.bss
outputs:
.space 102400
