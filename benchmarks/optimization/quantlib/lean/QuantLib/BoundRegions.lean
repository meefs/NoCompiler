import QuantLib.All

/-! Public conjunction for the independent NoCompiler proof audit. The check on
the two parsed images is replayed separately against the native build. -/
namespace QuantLib
open NoCompiler NoCompiler.Core NoCompiler.ISA.AArch64 Arm64
open NoCompiler.Deployment.ELF.Image Binding Steps

theorem boundRegions {L R : Image} (ok : check L R = true) {l r : Memory}
    (hl : Mapped L l) (hr : Mapped R r)
    (data : ∀ a : Word, L.executable a.toNat = false → ¬ zone L a → l.read8 a = r.read8 a) :
    ((∀ c ∈ originals, c.LoadedA l) ∧ (∀ c ∈ replacements, c.LoadedA r)) ∧
    MemZ (zone L) l r ∧
    RegionRefines SobolEquiv.SL SobolEquiv.SR (InD SobolEquiv.DL) (InD SobolEquiv.DR)
      SobolEquiv.sobolContract ∧
    RegionRefines HwS HwS (InD CacheEquiv.DL) (InD CacheEquiv.DR)
      (CacheEquiv.cacheContract (zone L)) ∧
    RegionRefines HwS HwS (InD TbMultEquiv.DL) (InD TbMultEquiv.DR)
      (TbMultEquiv.tbMultContract (zone L)) ∧
    RegionRefines HwS HwS (InD TbApplyEquiv.DL) (InD TbApplyEquiv.DR)
      (TbApplyEquiv.tbApplyContract (zone L)) ∧
    RegionRefines HwS HwS (InD NpApplyEquiv.DL) (InD NpApplyEquiv.DR)
      (NpApplyEquiv.npApplyContract (zone L)) ∧
    RegionRefines HwS HwS (InD ThomasDirectEquiv.DL) (InD ThomasDirectEquiv.DR)
      (ThomasDirectEquiv.thomasDirectContract (zone L)) ∧
    RegionRefines HwS HwS (InD ThomasIndirectEquiv.DL) (InD ThomasIndirectEquiv.DR)
      (ThomasIndirectEquiv.thomasIndirectContract (zone L)) :=
  ⟨loaded ok hl hr, memZ ok hl hr data, SobolEquiv.sobol_regionRefines,
   CacheEquiv.cache_regionRefines _, TbMultEquiv.tbMult_regionRefines _,
   TbApplyEquiv.tbApply_regionRefines _, NpApplyEquiv.npApply_regionRefines _,
   ThomasDirectEquiv.thomasDirect_regionRefines _, ThomasIndirectEquiv.thomasIndirect_regionRefines _⟩

end QuantLib
