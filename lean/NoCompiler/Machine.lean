import NoCompiler.Machine.Word64
import NoCompiler.Machine.Memory.Basic
import NoCompiler.Machine.Memory.Access
import NoCompiler.Machine.Memory.Frame
import NoCompiler.Machine.Memory.Permission
import NoCompiler.Machine.Abi
import NoCompiler.Machine.Abi64
import NoCompiler.Machine.MOp.Syntax
import NoCompiler.Machine.MOp.Semantics
import NoCompiler.Machine.MOp.Frame
import NoCompiler.Machine.MOp.AccessTrace
import NoCompiler.Machine.Lowering
import NoCompiler.Machine.Bytes
import NoCompiler.Machine.Bytes.LittleEndian
import NoCompiler.Machine.Bytes.Packed
import NoCompiler.Machine.BytesMul
import NoCompiler.Machine.Memory.NoWrap
import NoCompiler.Machine.Memory.Lemmas
import NoCompiler.Machine.MOp.Transfer

/-! The machine model shared by every ISA: words, memory (regions, permissions, domains, little-endian
access, the memory frame), the micro-operation language with its exact run and access trace, and
the per-ISA lowering obligation (`IsaLowering`). No ISA is imported here. -/
