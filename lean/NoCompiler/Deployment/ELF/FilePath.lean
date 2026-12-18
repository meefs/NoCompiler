import Lean

/-!
# Paths of files read during elaboration (`elf_file`, `file_tree`, `file_size`)

`resolveFilePath here "PATH"`, for the Lean file `here`:

* absolute → as is;
* `repo:REST` → `REST` relative to the repository root, the nearest ancestor directory of `here`
  that contains `lean/lakefile.toml` (an error if there is none). A checked-in file names its input
  independently of its own depth (`file_tree "repo:benchmarks/optimization/person/elf/person-orig.elf" 17`);
* otherwise → relative to the directory of `here` (generated instances next to their ELF files).

Only the elaborator reads the file; the kernel checks the literal it produces.
-/
namespace NoCompiler.Deployment.ELF

/-- The nearest ancestor of `dir` (itself included) containing `lean/lakefile.toml`. -/
partial def repoRoot (dir : System.FilePath) : IO (Option System.FilePath) := do
  if ← (dir / "lean" / "lakefile.toml").pathExists then return some dir
  match dir.parent with
  | some p => if p == dir then return none else repoRoot p
  | none => return none

def resolveFilePath (here : System.FilePath) (file : String) : IO System.FilePath := do
  let given := System.FilePath.mk file
  if given.isAbsolute then return given
  let dir := here.parent.getD "."
  if file.startsWith "repo:" then
    let rest := (file.drop 5).toString
    let start ← IO.FS.realPath (if dir.toString.isEmpty then "." else dir)
    match ← repoRoot start with
    | some root => return root / rest
    | none => throw <| IO.userError s!"{file}: no ancestor of {start} contains lean/lakefile.toml"
  return dir / given

open Lean Elab Term in
/-- `resolveFilePath` for the Lean file being elaborated. -/
def elabFilePath (file : String) : TermElabM System.FilePath := do
  resolveFilePath (System.FilePath.mk (← getFileName)) file

end NoCompiler.Deployment.ELF

namespace NoCompiler.Deployment.Replacement.InPlace

open Lean Elab Term

/-- The `n` bytes of the little-endian number `v` (byte `i` is `v / 256^i % 256`), split in halves
so that evaluation is `O(n log n)`. -/
def ofLE (n v : Nat) : ByteArray :=
  if h : n ≤ 64 then
    (List.range n).foldl (fun a i => a.push (v >>> (8 * i)).toUInt8) (ByteArray.emptyWithCapacity n)
  else
    let k := n / 2
    have : k < n := by omega
    have : n - k < n := by omega
    ofLE k (v % 2 ^ (8 * k)) ++ ofLE (n - k) (v >>> (8 * k))
termination_by n

/-- The little-endian number of `b[i:i+n]` (halves, as `ofLE`). -/
def leOf (b : ByteArray) (i n : Nat) : Nat :=
  if h : n ≤ 64 then
    (List.range n).foldr (fun j acc => acc * 256 + (b.get! (i + j)).toNat) 0
  else
    let k := n / 2
    have : k < n := by omega
    have : n - k < n := by omega
    leOf b i k + leOf b (i + k) (n - k) <<< (8 * k)
termination_by n

/-- Files above this size are embedded as one number (`ofLE`) rather than a byte-array literal, whose
elaboration takes memory per byte (an 8 MB shared library does not fit in 16 GB; a 200 KB Cortex-M
firmware already took more than 10 GB). -/
def elfFileLiteralMax : Nat := 1 <<< 16

/-- The bytes of an ELF file, read during elaboration (the kernel then checks the literal). The path
resolves as in `NoCompiler.Deployment.ELF.resolveFilePath` (absolute; `repo:PATH` from the repository
root; otherwise relative to the directory of the Lean file). Up to `elfFileLiteralMax` bytes: a
`ByteArray` literal; larger: `ofLE n v` with `v` one natural-number literal (checks by
`native_decide`; under `decide +kernel` the kernel would unfold `ofLE`). -/
elab "elf_file " file:str : term => do
  let bytes ← IO.FS.readBinFile (← NoCompiler.Deployment.ELF.elabFilePath file.getString)
  if bytes.size ≤ elfFileLiteralMax then
    let literals : Array (TSyntax `term) := bytes.data.map fun b =>
      ⟨Syntax.mkNumLit (toString b.toNat)⟩
    elabTerm (← `(ByteArray.mk #[$[$literals],*])) none
  else
    return mkApp2 (mkConst ``ofLE) (mkRawNatLit bytes.size) (mkRawNatLit (leOf bytes 0 bytes.size))

end NoCompiler.Deployment.Replacement.InPlace
