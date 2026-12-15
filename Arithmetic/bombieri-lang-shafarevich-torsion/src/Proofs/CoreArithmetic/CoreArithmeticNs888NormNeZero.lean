import Mathlib
import Proofs.CombinatoricsGraph.CoreArithmeticNs888CombinatoricsGraphEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.P.CoreArithmeticNs888

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem norm_ne_zero_lem_32 {t : ℂ} (ht : t ≠ 0) {M : ℕ} (hM : M ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (htc : ‖t‖ < c ^ M) : ∃ s : ℂ, s ^ M = t ∧ s ≠ 0 ∧ ‖s‖ < c := by
  refine ⟨t ^ ((M : ℂ)⁻¹), Complex.cpow_nat_inv_pow t hM, ?_, ?_⟩
  · intro h
    apply ht
    rw [← Complex.cpow_nat_inv_pow t hM, h, zero_pow hM]
  · by_contra h
    push_neg at h
    have h2 := pow_le_pow_left₀ hc h M
    rw [← norm_pow, Complex.cpow_nat_inv_pow t hM] at h2
    linarith

theorem core_arithmetic_le_of_exp_norm_lem {h_step_hyp_18308 : ℝ} (hρ : 0 < h_step_hyp_18308) {M : ℕ} (hM : M ≠ 0) (Y : ℝ) {t : ℂ} (ht : t ≠ 0)
    (htc : ‖t‖ < (h_step_hyp_18308 * Real.exp (-2 * Real.pi * Y)) ^ M) :
    ∃ u : ℂ, ((h_step_hyp_18308 : ℂ) * complexAnalyticDef_42 u) ^ M = t ∧ 0 ≤ u.re ∧ u.re ≤ 1 ∧ Y < u.im := by
  obtain ⟨s, hs, hs0, mvpoly_poly_supp_mem_lem_114⟩ := norm_ne_zero_lem_32 ht hM (by positivity) htc
  have h_mem_hyp_3336 : (h_step_hyp_18308 : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hq : s / h_step_hyp_18308 ≠ 0 := div_ne_zero hs0 h_mem_hyp_3336
  obtain ⟨u, hu, h_coeff_eq_hyp_16, h_eq_hyp_6272, core_arithmetic_eq_of_has_deriv_lem⟩ := log_norm_le_lem_2 hq
  refine ⟨u, ?_, h_coeff_eq_hyp_16, h_eq_hyp_6272, ?_⟩
  · rw [hu, mul_div_cancel₀ _ h_mem_hyp_3336, hs]
  · rw [core_arithmetic_eq_of_has_deriv_lem]
    have h1 : ‖s / h_step_hyp_18308‖ < Real.exp (-2 * Real.pi * Y) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_lt_iff₀ hρ, mul_comm]
      exact mvpoly_poly_supp_mem_lem_114
    have h2 : Real.log ‖s / h_step_hyp_18308‖ < -2 * Real.pi * Y := by
      rw [Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hq)]
      exact h1
    rw [lt_div_iff₀ (by positivity)]
    linarith

theorem norm_le_lem_944 {h_step_hyp_18308 : ℝ} (h0 : 0 < h_step_hyp_18308) (h1 : h_step_hyp_18308 ≤ 1) {M : ℕ} (hM : M ≠ 0) {q : ℂ}
    (hq : ‖q‖ ≤ 1) : ‖((h_step_hyp_18308 : ℂ) * q) ^ M‖ ≤ h_step_hyp_18308 := by
  have hn : ‖(h_step_hyp_18308 : ℂ) * q‖ ≤ h_step_hyp_18308 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    calc h_step_hyp_18308 * ‖q‖ ≤ h_step_hyp_18308 * 1 := mul_le_mul_of_nonneg_left hq h0.le
      _ = h_step_hyp_18308 := mul_one _
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (hn.trans h1) hM).trans hn

theorem core_arithmetic_eq_lem_10810 {z0 : ℂ} (h_step_hyp_21172 : z0 ∈ MatrixLinearNs4) : AnalyticAt ℂ (fun t => artinGaloisDef_834 (z0 + t)) 0 := by
  have h : AnalyticAt ℂ artinGaloisDef_834 (z0 + 0) := by
    rw [add_zero]
    exact PolynomialRingsNs360.J.matrix_linear_eq_lem_2860.1.1.analyticAt (PolynomialRingsNs360.A.ComplexAnalyticNs116.complex_analytic_eq_lem_792.mem_nhds h_step_hyp_21172)
  exact h.comp (analyticAt_const.add analyticAt_id)

theorem core_arithmetic_subset_lem_4 {z0 : ℂ} {r : ℝ} (hr : r ≤ z0.im) : ball z0 r ⊆ MatrixLinearNs4 := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  have h := Complex.abs_im_le_norm (w - z0)
  rw [Complex.sub_im] at h
  show 0 < w.im
  linarith [neg_abs_le (w.im - z0.im)]

theorem core_arithmetic_eq_lem_6340 {z0 : ℂ} (h_step_hyp_21172 : z0 ∈ MatrixLinearNs4) :
    WittSubspaceNs386 (ComplexAnalyticNs142.coreArithmeticDef_1240 (fun t => artinGaloisDef_834 (z0 + t)) (core_arithmetic_eq_lem_10810 h_step_hyp_21172)) 1 := by
  intro p hp matrix_linear_eq_of_mvpoly_poly_lem_12
  have hfA := ComplexAnalyticNs142.core_arithmetic_eq_lem_16760 (fun t => artinGaloisDef_834 (z0 + t)) (core_arithmetic_eq_lem_10810 h_step_hyp_21172)
  have hf1 : polynomial_rings_eq_lem_74 (1 : CoreArithmeticNs16) =ᶠ[𝓝 0] 1 := core_arithmetic_eq_lem_22014 _ _ rfl
  have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), p.eval (artinGaloisDef_834 (z0 + t)) = 0 := by
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, hfA, hf1] with t h1 h2 h3
    have h2' : polynomial_rings_eq_lem_74 (ComplexAnalyticNs142.coreArithmeticDef_1240 (fun t => artinGaloisDef_834 (z0 + t)) (core_arithmetic_eq_lem_10810 h_step_hyp_21172)) t =
      artinGaloisDef_834 (z0 + t) := h2
    have h_eq_hyp_9622 : polynomial_rings_eq_lem_74 (1 : CoreArithmeticNs16) t = 1 := h3
    rw [h2', h_eq_hyp_9622] at h1
    simpa using h1
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h2
  have hr : 0 < min ε z0.im := lt_min hε h_step_hyp_21172
  refine complex_analytic_prop_lem_30 PolynomialRingsNs360.J.matrix_linear_eq_lem_2860 isOpen_ball (core_arithmetic_subset_lem_4 (min_le_right _ _))
    ⟨z0, mem_ball_self hr⟩ ((Polynomial.finite_setOf_isRoot hp).subset ?_)
  rintro _ ⟨w, hw, rfl⟩
  have h := hb (show dist (w - z0) 0 < ε by
    rw [dist_zero_right, ← dist_eq_norm]
    exact lt_of_lt_of_le hw (min_le_left _ _))
  rw [add_sub_cancel] at h
  exact h

theorem core_arithmetic_eq_lem_5072 (w : ℂ) : artin_galois_eq_zero_of_mvpoly_poly_lem_20 1 w = w := by simp [artin_galois_eq_zero_of_mvpoly_poly_lem_20]

theorem core_arithmetic_eq_lem_23718 (h_step_hyp_8718 : IsCombinatoricsGraphExistsPred36) : WittSubspaceStruct134 := by
  classical
  intro n V i hi z0 h_step_hyp_21172
  have hJ1 := PolynomialRingsNs360.J.matrix_linear_eq_lem_2860
  set A := ComplexAnalyticNs142.coreArithmeticDef_1240 (fun t => artinGaloisDef_834 (z0 + t)) (core_arithmetic_eq_lem_10810 h_step_hyp_21172) with h_step_hyp_60346
  obtain ⟨M, h_step_hyp_14964, -, h_norm_lt_hyp_26⟩ := matrix_linear_prop_of_matrix_lem h_step_hyp_8718 V i hi A 1 (core_arithmetic_eq_lem_6340 h_step_hyp_21172)
  have prop_fld_1538 : (M : ℕ) ≠ 0 := PNat.ne_zero M
  have hfA := ComplexAnalyticNs142.core_arithmetic_eq_lem_16760 (fun t => artinGaloisDef_834 (z0 + t)) (core_arithmetic_eq_lem_10810 h_step_hyp_21172)
  have hf1 : polynomial_rings_eq_lem_74 (1 : CoreArithmeticNs16) =ᶠ[𝓝 0] 1 := core_arithmetic_eq_lem_22014 _ _ rfl
  obtain ⟨h_eq_hyp_8616, prop_fld_734, hb1⟩ := Metric.eventually_nhds_iff.mp (hfA.and hf1)
  obtain ⟨WittSubspaceNs1126, -, h_mem_hyp_2592⟩ := exp_le_lem_362 (lt_min one_pos (half_pos h_step_hyp_21172))
  set core_arithmetic_le_lem_1694 := max h_step_hyp_14964 WittSubspaceNs1126 with h_step_hyp_24794
  set h_step_hyp_18308 := Real.exp (-2 * Real.pi * core_arithmetic_le_lem_1694) with h_step_hyp_11174
  have h_le_hyp_10326 : h_step_hyp_18308 < min 1 (z0.im / 2) := h_mem_hyp_2592 core_arithmetic_le_lem_1694 (le_max_right _ _)
  have h_lt_hyp_894 : 0 < h_step_hyp_18308 := Real.exp_pos _
  have h_le_hyp_10676 : h_step_hyp_18308 ≤ 1 := (lt_of_lt_of_le h_le_hyp_10326 (min_le_left _ _)).le
  have h_lt_hyp_1532 : h_step_hyp_18308 < z0.im / 2 := lt_of_lt_of_le h_le_hyp_10326 (min_le_right _ _)
  set h_inj_hyp_290 : ℂ → ℂ := fun q => z0 + ((h_step_hyp_18308 : ℂ) * q) ^ (M : ℕ) with h_step_hyp_36598
  have h_diff_hyp_44 : DifferentiableOn ℂ h_inj_hyp_290 (ball 0 1) :=
    ((differentiable_const _).add (((differentiable_const _).mul differentiable_id).pow _)).differentiableOn
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ q ∈ ball (0 : ℂ) 1, ‖((h_step_hyp_18308 : ℂ) * q) ^ (M : ℕ)‖ ≤ h_step_hyp_18308 := fun q hq =>
    norm_le_lem_944 h_lt_hyp_894 h_le_hyp_10676 prop_fld_1538 (by rw [mem_ball, dist_zero_right] at hq; exact hq.le)
  obtain ⟨complexAnalyticDef_78, h_step_hyp_55164, h_step_hyp_51232⟩ := h_norm_lt_hyp_26 core_arithmetic_le_lem_1694 (le_max_left _ _) 0 h_inj_hyp_290 h_diff_hyp_44
    ⟨‖z0‖ + 1, fun q hq => (norm_add_le _ _).trans (by linarith [polynomial_rings_eq_of_mvpoly_poly_lem_560 q hq])⟩
    ⟨z0.im / 2, half_pos h_step_hyp_21172, fun q hq => by
      have h1 := Complex.abs_im_le_norm (((h_step_hyp_18308 : ℂ) * q) ^ (M : ℕ))
      have h2 := neg_abs_le (((h_step_hyp_18308 : ℂ) * q) ^ (M : ℕ)).im
      simp only [h_step_hyp_36598, Complex.add_im]
      linarith [polynomial_rings_eq_of_mvpoly_poly_lem_560 q hq]⟩
  obtain ⟨IsMatrixLinearExistsPred544, h_tendsto_hyp_104⟩ := complex_analytic_le_of_mvpoly_poly_lem_4 hJ1 complexAnalyticDef_78 V.G
  set wittSubspaceDef_116 := max IsMatrixLinearExistsPred544 1 with h_step_hyp_26502
  set ρ := min h_eq_hyp_8616 ((h_step_hyp_18308 * Real.exp (-2 * Real.pi * wittSubspaceDef_116)) ^ (M : ℕ)) with h_step_hyp_49854
  have h_lt_hyp_184 : 0 < ρ := lt_min prop_fld_734 (by positivity)
  have h_le_hyp_1860 : ρ ≤ (h_step_hyp_18308 * Real.exp (-2 * Real.pi * wittSubspaceDef_116)) ^ (M : ℕ) := min_le_right _ _
  have h_step_hyp_13420 : ∀ β ∈ complexAnalyticDef_78, ∀ u : ℂ, β.β u i = z0 + ((h_step_hyp_18308 : ℂ) * complexAnalyticDef_42 u) ^ (M : ℕ) := by
    intro β hβ u
    obtain ⟨he, hφ, -⟩ := h_step_hyp_55164 β hβ
    simp [ArtinGaloisNs1844.β, he, hφ, h_step_hyp_36598]
  have h_mem_hyp_1416 : ∀ β ∈ complexAnalyticDef_78, ∀ w : ℂ, 0 < ‖w - z0‖ → ‖w - z0‖ < ρ → ∃ u ∈ MatrixLinearNs4, β.β u i = w := by
    intro β hβ w hw0 hw
    obtain ⟨u, hu, -, -, core_arithmetic_eq_of_has_deriv_lem⟩ := core_arithmetic_le_of_exp_norm_lem h_lt_hyp_894 prop_fld_1538 wittSubspaceDef_116 (norm_pos_iff.mp hw0) (lt_of_lt_of_le hw h_le_hyp_1860)
    refine ⟨u, show 0 < u.im by linarith [le_max_right IsMatrixLinearExistsPred544 1], ?_⟩
    rw [h_step_hyp_13420 β hβ u, hu]
    ring
  have val_fld_1804 : ∀ β ∈ complexAnalyticDef_78, ∀ u : ℂ, wittSubspaceDef_116 ≤ u.im → artinGaloisDef_534 (β.β u) ∈ V.V → Over β V := by
    intro β hβ u hu hV
    refine artin_galois_eq_lem_1870 V β i (fun k hk => ?_) ?_ (h_tendsto_hyp_104 β hβ u (le_trans (le_max_left _ _) hu) hV)
    · obtain ⟨-, -, hc⟩ := h_step_hyp_55164 β hβ
      obtain ⟨he, w, hw⟩ := hc k hk
      exact ⟨he, w, fun u _ => by simp [ArtinGaloisNs1844.β, he, hw]⟩
    · let U : Set ℂ := ball z0 ρ ∩ {z0}ᶜ
      have hUo : IsOpen U := isOpen_ball.inter isOpen_compl_singleton
      have h_mem_hyp_4184 : U ⊆ MatrixLinearNs4 := fun w hw => core_arithmetic_subset_lem_4 (r := ρ) (by
        have h1 : (h_step_hyp_18308 * Real.exp (-2 * Real.pi * wittSubspaceDef_116)) ^ (M : ℕ) ≤ h_step_hyp_18308 * Real.exp (-2 * Real.pi * wittSubspaceDef_116) :=
          pow_le_of_le_one (by positivity) (by
            have : Real.exp (-2 * Real.pi * wittSubspaceDef_116) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              nlinarith [Real.pi_pos, le_max_right IsMatrixLinearExistsPred544 1]
            nlinarith) prop_fld_1538
        have h2 : h_step_hyp_18308 * Real.exp (-2 * Real.pi * wittSubspaceDef_116) ≤ h_step_hyp_18308 := by
          have : Real.exp (-2 * Real.pi * wittSubspaceDef_116) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            nlinarith [Real.pi_pos, le_max_right IsMatrixLinearExistsPred544 1]
          nlinarith
        linarith) hw.1
      have hUne : U.Nonempty := by
        refine ⟨z0 + ((ρ / 2 : ℝ) : ℂ), ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (half_pos h_lt_hyp_184)]
          linarith
        · intro h
          have h' : ((ρ / 2 : ℝ) : ℂ) = 0 := by
            have := congrArg (fun x => x - z0) (Set.mem_singleton_iff.mp h)
            simpa using this
          have : ρ / 2 = 0 := by exact_mod_cast h'
          linarith
      refine (complex_analytic_prop_lem_30 hJ1 hUo h_mem_hyp_4184 hUne).mono (Set.image_mono ?_)
      intro w hw
      have hw1 : ‖w - z0‖ < ρ := by rw [← dist_eq_norm]; exact hw.1
      have hw0 : 0 < ‖w - z0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.2)
      obtain ⟨u, hu, h_mem_hyp_2256⟩ := h_mem_hyp_1416 β hβ w hw0 hw1
      exact ⟨u, hu, h_mem_hyp_2256⟩
  refine ⟨ρ, h_lt_hyp_184, ↑(complexAnalyticDef_78.filter (fun β => Over β V)), Finset.finite_toSet _,
    fun β hβ => (Finset.mem_filter.mp hβ).2, ?_, fun β hβ => h_mem_hyp_1416 β (Finset.mem_filter.mp hβ).1⟩
  intro z hz hV h_ne_zero_hyp_308 hzi
  obtain ⟨u, hu, h_coeff_eq_hyp_16, h_eq_hyp_6272, core_arithmetic_eq_of_has_deriv_lem⟩ :=
    core_arithmetic_le_of_exp_norm_lem h_lt_hyp_894 prop_fld_1538 wittSubspaceDef_116 (norm_pos_iff.mp h_ne_zero_hyp_308) (lt_of_lt_of_le hzi h_le_hyp_1860)
  have h_mem_hyp_98 : u ∈ R := ⟨h_coeff_eq_hyp_16, h_eq_hyp_6272, by linarith [le_max_right IsMatrixLinearExistsPred544 1]⟩
  have hu0 : 0 < u.im := by linarith [le_max_right IsMatrixLinearExistsPred544 1]
  have hq : complexAnalyticDef_42 (u + Complex.I * core_arithmetic_le_lem_1694) ^ (M : ℕ) = z i - z0 := by rw [exp_eq_lem_92, ← h_step_hyp_11174, hu]
  have ht : dist (z i - z0) 0 < h_eq_hyp_8616 := by
    rw [dist_zero_right]
    exact lt_of_lt_of_le hzi (min_le_left _ _)
  obtain ⟨hA1, hB1⟩ := hb1 ht
  have h_step_hyp_56554 : polynomial_rings_eq_lem_74 A (z i - z0) = artinGaloisDef_834 (z0 + (z i - z0)) := hA1
  have h_eq_hyp_8044 : polynomial_rings_eq_lem_74 (1 : CoreArithmeticNs16) (z i - z0) = 1 := hB1
  obtain ⟨β, hβ, hg⟩ := h_step_hyp_51232 z hz hV u hu0 (by rw [hq, h_eq_hyp_8044]; exact one_ne_zero)
    (by rw [hq, h_step_hyp_56554, h_eq_hyp_8044, div_one, add_sub_cancel])
  choose g hg' using hg
  let γ : Fin n → SL(2, ℤ) := fun k => if h : k = i then 1 else g k h
  have log_height_finrank_le_lem_48 : z = arithmeticAction γ (β.β u) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [arithmeticAction, γ, dif_pos rfl, core_arithmetic_eq_lem_5072]
      rw [h_step_hyp_13420 β hβ u, hu]
      ring
    · simp only [arithmeticAction, γ, dif_neg hk]
      exact hg' k hk
  have h_step_hyp_59466 : artinGaloisDef_534 (β.β u) ∈ V.V := by
    rw [← core_arithmetic_eq_lem_19118 hJ1 γ (fun k => core_arithmetic_mem_lem_1152 β hu0 k), ← log_height_finrank_le_lem_48]
    exact hV
  refine ⟨β, Finset.mem_filter.mpr ⟨hβ, val_fld_1804 β hβ u core_arithmetic_eq_of_has_deriv_lem.le h_step_hyp_59466⟩, u, h_mem_hyp_98, γ, by simp [γ], log_height_finrank_le_lem_48⟩

end

end PolynomialRingsNs360.P.CoreArithmeticNs888
