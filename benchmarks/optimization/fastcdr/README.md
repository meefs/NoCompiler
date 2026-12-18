# ROS 2 Jazzy Fast-CDR 2.2.8 on AArch64

The original is `libfastcdr.so.2.2.8` from the ROS Jazzy arm64 package
`ros-jazzy-fastcdr_2.2.8-1noble.20260901.192535_arm64.deb`.
Package SHA-256 `b7aef7fe7aaaa99dbafd15de2cd60569b4e0e869b7da4d47998edf67d245dfa9`.
Library SHA-256 `26b30b3313a50b1dac2832266a6d1bcc7b145c60157d6c1b62dfdbcfe9303644`.

The same-endian path calls `memcpy`. On the byte-swapping path, these candidates retain
the byte access order and update the cursor once per element.
The 32-bit overloads call shared internal helpers. Each proof covers one steady-state
iteration, starting after the cursor load and ending at the original back edge or
epilogue. The source element, destination element and 8-byte cursor field must be pairwise disjoint for the cursor-once candidates. The 16-bit deserializer keeps both cursor writes and requires separation of the destination from the cursor field.

| Overload | Region | Cortex-A78AE cycles/element | Instruction edits |
| --- | --- | --- | --- |
| `serialize_array(const int16_t*)` | `0xbca4:0xbcd0` | 4.01 → 3.01 | 8 |
| `serialize_array(const int32_t*)` | `0x108d0:0x10924` | 7.01 → 4.01 | 15 |
| `deserialize_array(int16_t*)` | `0xe22c:0xe274` | 4.01 → 4.01 | 3 |
| `deserialize_array(int32_t*)` | `0x10ce8:0x10d3c` | 7.01 → 4.01 | 18 |

Cycles are llvm-mca 23 estimates for the ordinary back-edge trace, including the
cursor load before each iteration. Hardware and DDS message timings are pending.

```sh
python3 ../gstreamer/scripts/patch.py ORIG.so PATCHED.so \
  0xbca4 0x2c candidates/serialize_i16_cursor_once.s \
  0x108d0 0x54 candidates/serialize_i32_cursor_once.s \
  0xe22c 0x48 candidates/deserialize_i16_cursor.s \
  0x10ce8 0x54 candidates/deserialize_i32_cursor_once.s
nocompiler equiv prove ORIG.so PATCHED.so --in-place --strategy path --infer rust \
  --function 0xbca4:0xbcd0,0x108d0:0x10924,0xe22c:0xe274,0x10ce8:0x10d3c \
  --cert 0xbca4:0xbcd0=certs/serialize_i16_cursor_once.rel,0x108d0:0x10924=certs/serialize_i32_cursor_once.rel,0xe22c:0xe274=certs/deserialize_i16_cursor_disjoint.rel,0x10ce8:0x10d3c=certs/deserialize_i32_cursor_once.rel
python3 harness/run_diff.py ORIG.so PATCHED.so
```

Combined library SHA-256 `7b417556340f1401a9e1c0a13cd1db0a9a842d5ed1e242aa5bde6b789e0e4c18`.
The combined command returned `proved`, exit 0. Lean establishes L2
`RelCheck.deployed_equiv` per region and `RelCheck.in_place` over the union, with
the usual load-address hypotheses. No hand-written Lean. QEMU matched 8,000
cases of extracted loop bytes, including unaligned and overlapping buffers.

The combined certificate for the 16-bit deserializer uses the shared
nonwrapping buffer bounds and separation from the cursor field. Its loop
invariant allows the destination span on either side of the cursor field.
The original below and above certificates are useful for replaying the
individual cases. These theorems start at the slice entry under the listed
conditions. Coverage from the original function's public entry requires a
separate proof about how it reaches the slice.
