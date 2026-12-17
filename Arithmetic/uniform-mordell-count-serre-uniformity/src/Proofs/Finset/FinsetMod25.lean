module
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField11

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs2389

theorem aux_lem_6716 : auxDef_1817 := by
  intro hS hC Λ Λ' p t z hmem hdist hz
  rw [← (hS Λ' z hz).tsum_eq, tsum_mul_left, hC Λ Λ' p t z hmem hdist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have aux_sym_6646 : z - k * t ∉ Λ.lattice := fun h => hz ((hmem z).2 ⟨k, Finset.mem_range.1 hk, h⟩)
  rw [← (hS Λ (z - k * t) aux_sym_6646).tsum_eq, tsum_mul_left]

end AuxNs3019.AuxNs6114.AuxNs2389
