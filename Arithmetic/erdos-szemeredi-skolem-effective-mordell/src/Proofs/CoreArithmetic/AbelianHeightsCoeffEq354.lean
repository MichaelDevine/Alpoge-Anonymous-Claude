module
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred38

@[expose] public section

namespace Arithmetic2.AbelianHeights

theorem coeff_eq_lem_354 : IsArtinGaloisNeZeroPred34 := by
  intro g L K _ _ _ m c hc
  change ((algebraMap L m.ring c * m.coeff : m.ring) : K) • _ = algebraMap L K c • m.sum_eq_lem_32
  rw [AbelianHeightsNs168.sum_eq_lem_32, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, mul_smul]
  rfl

end Arithmetic2.AbelianHeights
