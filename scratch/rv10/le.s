/* The exit test itself is <= on 32 bits: for the largest count it never ends. */
.section .text.upto_ls,"ax"
.globl upto_ls
.type upto_ls,%function
upto_ls:
  mov w8, wzr
1: strb w2, [x0, w8, uxtw]
  add w8, w8, #1
  cmp w8, w1
  b.ls 1b
  ret
.size upto_ls, .-upto_ls
/* the same with an 8-bit counter: for 255 it never ends */
.section .text.le8,"ax"
.globl le8
.type le8,%function
le8:
  mov w8, wzr
  and w1, w1, #0xff
1: strb w2, [x0, w8, uxtw]
  add w8, w8, #1
  and w8, w8, #0xff
  cmp w8, w1
  b.ls 1b
  ret
.size le8, .-le8
/* <= on 64 bits */
.section .text.le64,"ax"
.globl le64
.type le64,%function
le64:
  mov x8, xzr
1: strb w2, [x0, x8]
  add x8, x8, #1
  cmp x8, x1
  b.ls 1b
  ret
.size le64, .-le64
