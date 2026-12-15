module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart22
public import Proofs.CoreArithmetic.CorollariesSumMem

@[expose] public section

namespace Corollaries

variable {L L' : PeriodPair} {s : Finset ℂ}

private lemma abelian_heights_prop_lem_64 (hs : IsAbelianHeightsExistsPred136 L L' s) {t : ℂ} (ht : t ∈ s) :
    -t ∉ L.lattice := fun h ↦ (hs.2.1 t ht).2 (by simpa using neg_mem h)

theorem sum_mem_lem_284 (hs : IsAbelianHeightsExistsPred136 L L' s) :
    L'.g₂ = L.g₂ + ∑ t ∈ s, (60 * L.weierstrassP t ^ 2 - 5 * L.g₂) := by
  have hsum : ∑ t ∈ s, L.sumInvPow (-t) 4 = ∑ t ∈ s, (L.weierstrassP t ^ 2 - L.g₂ / 12) :=
    Finset.sum_congr rfl fun t ht ↦ by
      rw [abelian_heights_eq_lem_596 L (abelian_heights_prop_lem_64 hs ht), L.weierstrassP_neg]
  rw [PeriodPair.g₂, sum_mem_lem_436 hs (by norm_num), hsum, mul_add, Finset.mul_sum,
    PeriodPair.g₂]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by ring

theorem sum_mem_lem_354 (hs : IsAbelianHeightsExistsPred136 L L' s) :
    L'.g₃ = L.g₃ + ∑ t ∈ s, (140 * L.weierstrassP t ^ 3 - 21 * L.g₂ * L.weierstrassP t -
      14 * L.g₃) := by
  have hsum : ∑ t ∈ s, L.sumInvPow (-t) 6 =
      ∑ t ∈ s, (L.weierstrassP t ^ 3 - 3 / 20 * L.g₂ * L.weierstrassP t - L.g₃ / 10) :=
    Finset.sum_congr rfl fun t ht ↦ by
      rw [abelian_heights_eq_lem_3186 L (abelian_heights_prop_lem_64 hs ht), L.weierstrassP_neg]
  rw [PeriodPair.g₃, sum_mem_lem_436 hs (by norm_num), hsum, mul_add, Finset.mul_sum,
    PeriodPair.g₃]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by ring

end Corollaries
