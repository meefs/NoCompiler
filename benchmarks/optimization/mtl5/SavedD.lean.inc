open NoCompiler.ISA.AArch64.Rel (vS)
open NoCompiler.ISA.AArch64.Rel.ExactVec

-- The quad cut saves d8 below SP. Relocate cut variables away from input SIMD
-- slots, bind the spill to the entry d8, and carry d9–d15 through the loop.
-- Both the entry and back edge are checked again with the stronger invariant.
def savedCut (c : Cut) : Cut :=
  let rename := substUsing (fun i => if i ∈ c.vars then some (.var (i + 1024)) else none)
    (fun _ => none)
  let spill := fun (q : Tm × Nat × Tm) => (q.1, q.2.1, Tm.var (vS 8 0))
  { c with
    vars := (c.vars.filter fun i => !c.slotsR.any (fun q => q.2.2 == .var i)).map (· + 1024)
    regsL := c.regsL.map (fun (r, t) => (r, rename t))
    regsR := c.regsR.map (fun (r, t) => (r, rename t))
    xregsL := c.xregsL.map (fun (r, t) => (r, rename t))
    xregsR := c.xregsR.map (fun (r, t) => (r, rename t)) ++
      (List.range' 9 7).map (fun j => (vS j 0, .var (vS j 0)))
    slotsL := c.slotsL.map spill
    slotsR := c.slotsR.map spill }

def savedCert : Cert := { cert with cuts := cert.cuts.map savedCut }

theorem saved_ok : checkSaved codeL DL eL codeR DR eR savedCert = true := by native_decide

theorem candidate_preserves_d8_d15 : PreservesD codeL DL eL codeR DR eR savedCert :=
  checkSaved_sound saved_ok
#print axioms candidate_preserves_d8_d15
end RelCheck
