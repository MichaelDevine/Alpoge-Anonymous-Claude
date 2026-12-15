module
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.Full.ConvexMeasureNs392.ConvexMeasureNs922

open AnalyticZeroFree

theorem log_le_lem_1206 (sc : CoreArithmeticNs3364) : (7 : ℝ) ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
  exact h7.trans (sc.computable_exists_lem_38 P hP).2

theorem combinatorics_graph_prop_lem_716 {c c' : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (hcc : c ≤ c') (h : ArtinGaloisNs1314 c' sc g sc.T) :
    ArtinGaloisNs1314 c sc g sc.T := by
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ := h
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_mem_hyp_1064 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hT hcc
  have deriv_coeff_nat_deg_le_lem_6 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := by
    rcases Nat.eq_zero_or_pos c' with h0 | h0
    · have hc0 : c = 0 := by omega
      rw [hc0, h0]
    · have h_step_hyp_55652 : sc.T ≤ g.β := le_trans (le_self_pow₀ hT (by omega)) h3
      have h_eq_hyp_8490 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
      exact pow_le_pow_right₀ h_eq_hyp_8490 hcc
  refine ⟨h1, h2, h_mem_hyp_1064.trans h3, deriv_coeff_nat_deg_le_lem_6.trans h4, deriv_coeff_nat_deg_le_lem_6.trans h5, core_arithmetic_eq_lem_23628, ?_, h_dvd_hyp_98⟩
  intro P hP
  obtain ⟨hP1, hP2⟩ := h7 P hP
  refine ⟨hP1, hP2.trans ?_⟩
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (pow_pos val_fld_2864 c) h_mem_hyp_1064
  have h0 : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left (by linarith) h0

theorem convex_measure_eq_lem_2612 {c c' : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (hcc : c ≤ c') (h : ConvexMeasureNs326 c' sc g) : ConvexMeasureNs326 c sc g := by
  obtain ⟨⟨he, hβ⟩, hw⟩ := h
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  exact ⟨⟨he.trans (inv_anti₀ (pow_pos val_fld_2864 c) (pow_le_pow_right₀ hT hcc)), hβ⟩, combinatorics_graph_prop_lem_716 hcc hw⟩

end ArtinDedekindLSeries.Full.ConvexMeasureNs392.ConvexMeasureNs922
