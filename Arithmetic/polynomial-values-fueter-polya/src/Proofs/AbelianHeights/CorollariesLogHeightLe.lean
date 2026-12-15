module

public import Proofs.AbelianHeights.CorollariesNumberFieldSchemesCurvesStruct92

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma log_height_le_lem_88 (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private lemma discr_log_abs_le_lem_26 : 1 ≤ 1 + log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

private lemma ideal_norm_ideal_le_of_prime_spectrum_lem_76 (W : WeierstrassCurve F) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v ∉ S, condExp v W ≤ 1) :
    primeSpectrumIdealNormIdealDef_14 W ≤ (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold primeSpectrumIdealNormIdealDef_14
  gcongr
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun v core_arithmetic_eq_lem_15176 ↦ ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [finsum_eq_if]
    split_ifs
    exacts [le_rfl, Real.log_natCast_nonneg _]
  · by_contra h_mem_hyp_2832
    have h2 : condExp v W ≠ 2 := by have := hS v h_mem_hyp_2832; omega
    simp [Function.mem_support, h2] at core_arithmetic_eq_lem_15176

private lemma abelian_heights_prop_lem_20 (hR : IsPrimeExistsPred88) (hT : AbelianHeightsStruct210) (matrix_eq_zero_lem_168 : IsDiscrFinrankAbsExistsPred18) :
    IsDiscrFinrankPrimeExistsPred := by
  intro d
  obtain ⟨C, hC⟩ := hR
  obtain ⟨A, hA⟩ := matrix_eq_zero_lem_168 (1 / 200) (by norm_num) d
  refine ⟨8 * (7 * |C| + |A|), fun F _ _ hd W p hΔ hp h_le_hyp_10920 h_eq_hyp_6070 ↦ ?_⟩
  have hl := discr_log_abs_le_lem_26 (F := F)
  have h_eq_hyp_9132 := hA F hd W hΔ
  set l := 1 + log |(discr F : ℝ)|
  have hh := log_height_le_lem_88 (jInv W)
  have h_step_hyp_31214 := hC F W p hΔ hp (by omega) h_eq_hyp_6070
  obtain ⟨hsplit, ha⟩ := hT F W hΔ
  have hp' : (14 : ℝ) ≤ p + 1 := by exact_mod_cast Nat.succ_le_succ h_le_hyp_10920
  have h_eq_hyp_7502 : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h_eq_hyp_9598 := mul_le_mul_of_nonneg_right h_eq_hyp_7502 hh
  have h_step_hyp_9172 : |C| ≤ |C| * l := le_mul_of_one_le_right (abs_nonneg C) hl
  have h_coeff_nat_deg_eq_hyp : A * l ≤ |A| * l := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have h_abs_le_hyp_224 : 0 ≤ |A| * l := mul_nonneg (abs_nonneg A) (by linarith)
  linarith [le_abs_self C, abs_nonneg C]

theorem abelian_heights_eq_lem_1146 : IsAbelianHeightsEqPred800 := by
  intro hR hT matrix_eq_zero_lem_168
  have h_step_hyp_44092 := abelian_heights_prop_lem_20 hR hT matrix_eq_zero_lem_168
  refine ⟨h_step_hyp_44092, fun F _ _ S ↦ ?_⟩
  obtain ⟨A, hA⟩ := h_step_hyp_44092 (finrank ℚ F)
  set B := 85 * ((∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) +
    A * (1 + log |(discr F : ℝ)|) with h_step_hyp_21066
  refine (finite_setOfPred_logHeight₁_le F (finrank ℚ F * B)).subset ?_
  rintro _ ⟨W, p, hΔ, rfl, hS, hp, h_le_hyp_10920, h_eq_hyp_6070⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h := hA F rfl W p hΔ hp h_le_hyp_10920 h_eq_hyp_6070
  have hS' := ideal_norm_ideal_le_of_prime_spectrum_lem_76 W S hS
  have h_eq_hyp_7622 : ht (jInv W) ≤ B := by rw [h_step_hyp_21066]; linarith
  exact (div_le_iff₀' hd).mp h_eq_hyp_7622

end Corollaries
