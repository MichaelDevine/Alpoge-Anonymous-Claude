module

public import Proofs.AbelianHeights.CorollariesNumberFieldProd90

public section

namespace Corollaries

open AbcStatement Height IsDedekindDomain NumberField Real Module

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

theorem abelian_heights_eq_lem_1742 : IsAbelianHeightsEqPred646 := by
  intro matrix_eq_zero_lem_168 F _ _ S
  obtain ⟨A, hA⟩ := matrix_eq_zero_lem_168 1 one_pos (finrank ℚ F)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine (finite_setOfPred_logHeight₁_le F
    (((6 + 1) * ((∑ v ∈ S, 2 * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) +
      A * (1 + log |(discr F : ℝ)|)) * finrank ℚ F)).subset ?_
  rintro j ⟨W, hΔ, rfl, hS⟩
  change logHeight₁ (jInv W) ≤ _
  rw [← div_le_iff₀ hd]
  calc logHeight₁ (jInv W) / finrank ℚ F = ht (jInv W) := rfl
    _ ≤ (6 + 1) * logTameCond W + A * (1 + log |(discr F : ℝ)|) := hA F rfl W hΔ
    _ ≤ _ := by gcongr; exact ideal_norm_ideal_le_of_prime_spectrum_lem_14 hS

end Corollaries
