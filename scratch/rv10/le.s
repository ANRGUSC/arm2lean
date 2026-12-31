/* The exit test itself is <= on 32 bits: for the largest count it never ends. */
.section .text.upto_ls,"ax"
.globl upto_ls
upto_ls:
  mov w8, wzr
1: strb w2, [x0, w8, uxtw]
  add w8, w8, #1
  cmp w8, w1
  b.ls 1b
  ret
