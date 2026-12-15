module
public import Proofs.WittSubspace.ConvexMeasureNs62WittSubspacePrime

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement Corollaries NumberField Real Module

theorem finrank_lt_lem_78 : IsPrimeMonoNeZeroPred := by
  intro h_step_hyp_9402 h_step_hyp_53560 h_step_hyp_41266 h_step_hyp_12804 h_step_hyp_50236 h_step_hyp_44924 h_le_hyp_12420 A B h_mono_hyp_2 hA hB F _ _ W p hΔ h_step_hyp_39844 hp hlt
  by_contra h_eq_hyp_6070
  have hlt' : 1000 * B (60 * finrank ℚ F ^ 2) + A (finrank ℚ F) ^ 600 < p := hlt
  have core_arithmetic_eq_lem_3242 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have h_step_hyp_37776 : finrank ℚ F ≤ finrank ℚ F ^ 7 := Nat.le_self_pow (by norm_num) _
  have combinatoricsGraphDef_90 := (hA (finrank ℚ F)).1
  have h_sum_le_hyp_20 : 2 * finrank ℚ F < A (finrank ℚ F) := by
    have : 10 ^ 30 * finrank ℚ F ≤ 10 ^ 30 * finrank ℚ F ^ 7 := Nat.mul_le_mul_left _ h_step_hyp_37776
    omega
  have h_step_hyp_53676 : A (finrank ℚ F) ≤ A (finrank ℚ F) ^ 600 :=
    le_self_pow₀ (by omega) (by norm_num)
  have h5 : 5 ≤ p := by
    have : 10 ^ 30 * 1 ≤ 10 ^ 30 * finrank ℚ F ^ 7 :=
      Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ core_arithmetic_eq_lem_3242)
    omega
  obtain ⟨K, _, _, V, hK, h_step_hyp_26672⟩ :=
    h_step_hyp_9402 B hB F W p hΔ h_step_hyp_39844 hp h5 (by omega) (by omega) h_eq_hyp_6070
  exact witt_subspace_prop_of_prime_mono_lem h_step_hyp_41266 h_step_hyp_53560 h_step_hyp_12804 h_step_hyp_50236 h_step_hyp_44924 h_le_hyp_12420 h_mono_hyp_2 hA hB V p (finrank ℚ F)
    h_step_hyp_26672 hp hK hlt'

end Corollaries.ConvexMeasureNs62
