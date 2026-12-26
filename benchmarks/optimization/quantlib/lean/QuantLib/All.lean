import QuantLib.Functions
import QuantLib.SobolFunction
import QuantLib.CacheFunction
import QuantLib.SobolEquiv
import QuantLib.CacheEquiv
import QuantLib.TbMultEquiv
import QuantLib.TbMultHybrid
import QuantLib.TbMultLoop
import QuantLib.TbApplyEquiv
import QuantLib.NpApplyEquiv
import QuantLib.ThomasDirectEquiv
import QuantLib.ThomasIndirectEquiv

/-! The seven ELF region proofs. Each module also prints its refinement dependencies. -/
#print axioms QuantLib.SobolEquiv.sobol_relSim
#print axioms QuantLib.CacheEquiv.cache_relSim
#print axioms QuantLib.TbMultEquiv.tbMult_relSim
#print axioms QuantLib.TbApplyEquiv.tbApply_relSim
#print axioms QuantLib.NpApplyEquiv.npApply_relSim
#print axioms QuantLib.ThomasDirectEquiv.thomasDirect_relSim
#print axioms QuantLib.ThomasIndirectEquiv.thomasIndirect_relSim
