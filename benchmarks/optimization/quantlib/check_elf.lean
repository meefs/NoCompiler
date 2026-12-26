import QuantLib.Binding

open NoCompiler.Deployment.ELF.Image

def main (args : List String) : IO Unit := do
  let [orig, opt] := args | throw (IO.userError "expected original and patched ELF paths")
  let some l := parse (← IO.FS.readBinFile orig) | throw (IO.userError "invalid original ELF")
  let some r := parse (← IO.FS.readBinFile opt) | throw (IO.userError "invalid patched ELF")
  unless QuantLib.Binding.check l r do
    throw (IO.userError "ELF zone or AArch64 code binding mismatch")
  IO.println "All original and replacement slices and sameOutsideZ passed"
