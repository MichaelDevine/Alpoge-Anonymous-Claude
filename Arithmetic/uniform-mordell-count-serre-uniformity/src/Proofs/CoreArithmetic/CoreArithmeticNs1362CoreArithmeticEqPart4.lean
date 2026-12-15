module
public import Proofs.ArtinGalois.CoreArithmeticNs1362AbelianHeightsNs574

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs1362

theorem core_arithmetic_eq_lem_5162 : IsArtinGaloisEqPred252 := by
  intro hS hC Λ Λ' p t z hmem hdist hz
  rw [← (hS Λ' z hz).tsum_eq, tsum_mul_left, hC Λ Λ' p t z hmem hdist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have matrix_linear_eq_lem_8390 : z - k * t ∉ Λ.lattice := fun h => hz ((hmem z).2 ⟨k, Finset.mem_range.1 hk, h⟩)
  rw [← (hS Λ (z - k * t) matrix_linear_eq_lem_8390).tsum_eq, tsum_mul_left]

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs1362
