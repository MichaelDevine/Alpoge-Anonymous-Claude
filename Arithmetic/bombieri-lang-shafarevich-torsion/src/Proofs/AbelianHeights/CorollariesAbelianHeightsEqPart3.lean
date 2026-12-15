module

public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma abelian_heights_eq_zero_of_prime_spectrum_lem {v : HeightOneSpectrum (𝓞 F)}
    {W : WeierstrassCurve F} (h : minDiscOrd v W = 0) : condExp v W = 0 := by
  simp [condExp, h]

private lemma abelian_heights_le_of_prime_spectrum_lem_26 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    condExp v W ≤ 2 := by
  unfold condExp
  split_ifs <;> norm_num

private lemma ideal_norm_ideal_le_of_prime_spectrum_lem_14 {S : Finset (HeightOneSpectrum (𝓞 F))}
    {W : WeierstrassCurve F} (hS : ∀ v ∉ S, minDiscOrd v W = 0) :
    logTameCond W ≤ (∑ v ∈ S, 2 * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold logTameCond
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [finsum_eq_sum_of_support_subset _ (s := S) ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast abelian_heights_le_of_prime_spectrum_lem_26 v W)
      (log_natCast_nonneg _)
  · intro v core_arithmetic_eq_lem_15176
    by_contra h_mem_hyp_2832
    exact core_arithmetic_eq_lem_15176 (by simp [abelian_heights_eq_zero_of_prime_spectrum_lem (hS v h_mem_hyp_2832)])

theorem abelian_heights_eq_lem_364 : IsCoreArithmeticEqPred2814 := by
  intro A hH d F _ _ hd S W hΔ hS
  have matrix_eq_zero_lem_168 := hH d 0 F hd W hΔ
  have h_eq_hyp_9422 : (6 + 1 / (((0 : ℕ) : ℝ) + 1)) = 7 := by norm_num
  rw [h_eq_hyp_9422] at matrix_eq_zero_lem_168
  have hT := ideal_norm_ideal_le_of_prime_spectrum_lem_14 hS
  rw [hd, ← Finset.mul_sum] at hT
  have hconst : ((abelianHeightsDef_520 A d : ℕ) : ℝ) = (abelianHeightsDef_796 A d 0 : ℝ) := rfl
  have h7 : 7 * logTameCond W ≤ 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d := by
    calc 7 * logTameCond W
        ≤ 7 * ((2 * ∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d) := by gcongr
      _ = 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d := by ring
  rw [hconst]
  linarith

end Corollaries
