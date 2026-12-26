#! target thumb
#! expect free_parts: reject call-cap
# Without the entry condition the callee's two borrows (one writable) may overlap.
#: extern fn part_free [q] in r0: int(q) borrow q ↦ bytes[8] rw where 4 | q borrow 0x20000078 ↦ bytes[4] ro {0: i32(131553)} stack 8
#: fn free_parts [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[172] rw
#:   where 4 | p
#:   borrow 0x20000078 ↦ bytes[4] ro {0: i32(131553)}
#:   stack 16
.syntax unified
.thumb
.text
.globl free_parts
.thumb_func
.type free_parts,%function
free_parts:
    push {r4, lr}
    mov r4, r0
    add.w r0, r4, #108
    bl part_free
    add.w r0, r4, #164
    bl part_free
    pop {r4, pc}
.size free_parts, .-free_parts
.globl part_free
.thumb_func
.type part_free,%function
part_free:
    bx lr
.size part_free, .-part_free
