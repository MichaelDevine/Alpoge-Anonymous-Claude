module
public import Proofs.WittSubspace.Subspace2FieldInfPlaceMatrix

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2

theorem core_arithmetic_prop_lem_3804 {N q d t : ℕ} {S E h_step_hyp_4812 h_step_hyp_59640 x J : ℝ} (hN : 2 ≤ N) (hd : 1 ≤ d) (matrix_eq_zero_lem_168 : 0 < J)
    (hvol : S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)))
    (hψ : ((d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + kappa11 N q d t) - kappa9 N q t * S - d * N * kappa8 N q - d) * J ≤ h_step_hyp_4812)
    (hu : kappa9 N q t * E - kappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * kappa8 N q * J ≤ h_step_hyp_59640)
    (hx : h_step_hyp_4812 + h_step_hyp_59640 ≤ x) :
    ((d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + kappa11 N q d t + 1) + 1) * J ≤ x := by
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hl : (kappa9 N q t : ℝ) = 16 * N * kappa8 N q * ((t : ℝ) + 1) := by
    simp only [kappa9]; push_cast; ring
  have h_le_hyp_13608 : (1 : ℝ) ≤ kappa8 N q := by
    have : 0 < kappa8 N q := by unfold kappa8; positivity
    exact_mod_cast this
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (kappa9 N q t : ℝ) * (S * J + d * J / ((t : ℝ) + 1)) ≤ kappa9 N q t * E :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (kappa9 N q t : ℝ) * (d * J / ((t : ℝ) + 1)) = 16 * N * kappa8 N q * d * J := by
    rw [hl]; field_simp
  have h3 : (kappa9 N q t : ℝ) * d * J / (4 * ((t : ℝ) + 1)) = 4 * N * kappa8 N q * d * J := by
    rw [hl]; field_simp; ring
  have h_supp_mem_hyp_60 : (2 : ℝ) ≤ N * kappa8 N q := by nlinarith
  have h4 : 2 * ((d : ℝ) * J) ≤ (N * kappa8 N q) * ((d : ℝ) * J) :=
    mul_le_mul_of_nonneg_right h_supp_mem_hyp_60 (by positivity)
  have h5 : J ≤ (d : ℝ) * J := by nlinarith
  nlinarith [h1, h2, h3, h4, h5]

theorem core_arithmetic_eq_lem_20204 : IsWittSubspaceLePred154 := by
  intro N q d t u S E h_step_hyp_4812 h_step_hyp_59640 x J hN hd matrix_eq_zero_lem_168 hvol hψ hu hx
  have h_eq_hyp_322 := core_arithmetic_prop_lem_3804 hN hd matrix_eq_zero_lem_168 hvol hψ hu hx
  have hT : (1 : ℝ) ≤ kappa12 N q d t := by
    have : 0 < kappa12 N q d t := by unfold kappa12; positivity
    exact_mod_cast this
  have hK : (1 : ℝ) ≤ kappa22 N q d t u := by
    have : 0 < kappa22 N q d t u := by unfold kappa22; positivity
    exact_mod_cast this
  have hxJ : (d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + kappa11 N q d t + 1) + 1 ≤ x / J := by
    rw [le_div_iff₀ matrix_eq_zero_lem_168]; exact h_eq_hyp_322
  have schemes_curves_mem_lem_272 : 1 / (kappa22 N q d t u : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hK
  have hm := mul_le_mul_of_nonneg_left hxJ (by linarith : (0 : ℝ) ≤ kappa12 N q d t)
  refine ⟨by simp only [absDef_210]; positivity, ?_⟩
  simp only [absDef_210, absDef_462]
  nlinarith [hm, schemes_curves_mem_lem_272, hT]

end Arithmetic2.Roth.Subspace2
