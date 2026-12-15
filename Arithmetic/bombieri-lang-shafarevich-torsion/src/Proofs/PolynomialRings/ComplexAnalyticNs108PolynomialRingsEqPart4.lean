import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalytic
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)

theorem polynomial_rings_eq_lem_5864 : IsComplexAnalyticEqPred138 := by
  intro matrix_linear_eq_lem_2406 matrix_linear_le_lem_506 g β han hm u₀ h₀ u hu
  obtain ⟨C, -, hC⟩ := matrix_linear_le_lem_506 g
  have h₀' : 0 < u₀.im := h₀
  have hu' : 0 < u.im := hu
  have hsq : ∀ z w : ℂ, ‖z - (starRingEnd ℂ) w‖ ^ 2 - ‖z - w‖ ^ 2 = 4 * (z.im * w.im) := by
    intro z w
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  have coeff_ne_zero_of_val_lem : ∀ z : ℂ, 0 < z.im → z - (starRingEnd ℂ) u₀ ≠ 0 := by
    intro z hz e
    have := congrArg Complex.im e
    simp at this
    linarith
  let φ : ℂ → ℂ := fun t => (u₀ - (starRingEnd ℂ) u₀ * t) / (1 - t)
  have h1 : ∀ t ∈ ball (0 : ℂ) 1, 1 - t ≠ 0 := by
    intro t ht e
    rw [← sub_eq_zero.1 e] at ht
    simp at ht
  have hφ : ∀ t ∈ ball (0 : ℂ) 1, φ t ∈ MatrixLinearNs4 := by
    intro t ht
    have hn : 0 < Complex.normSq (1 - t) := Complex.normSq_pos.2 (h1 t ht)
    have ht' : Complex.normSq t < 1 := by
      rw [← Complex.sq_norm]
      exact pow_lt_one₀ (norm_nonneg _) (by simpa using ht) two_ne_zero
    change 0 < Complex.im (_ / _)
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ hn
    rw [Complex.normSq_apply] at ht'
    simp only [sub_im, mul_im, conj_re, conj_im, sub_re, one_re, mul_re, one_im]
    nlinarith
  have h_step_hyp_7150 : MatrixLinearNs2678.IsAnalyticLtPred ⟨0, 1, β ∘ φ⟩ := ⟨one_pos, han.comp
    ((analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)).div
      (analyticOnNhd_const.sub analyticOnNhd_id) h1) hφ, fun t ht => hm (hφ t ht)⟩
  have hp : 0 < ‖u - (starRingEnd ℂ) u₀‖ := norm_pos_iff.2 (coeff_ne_zero_of_val_lem u hu')
  have e1 := hsq u u₀
  have h_step_hyp_19990 := mul_pos hu' h₀'
  have hlt : ‖u - u₀‖ < ‖u - (starRingEnd ℂ) u₀‖ := lt_of_pow_lt_pow_left₀ 2 hp.le (by linarith)
  have hs : ‖(u - u₀) / (u - (starRingEnd ℂ) u₀)‖ < 1 := by rw [norm_div, div_lt_one hp]; exact hlt
  have h2 := matrix_linear_eq_lem_2406 g _ h_step_hyp_7150 ((u - u₀) / (u - (starRingEnd ℂ) u₀)) (by simpa using hs)
  have e2 : φ 0 = u₀ := by simp [φ]
  have matrix_linear_eq_lem_9940 : φ ((u - u₀) / (u - (starRingEnd ℂ) u₀)) = u := by
    have a1 := coeff_ne_zero_of_val_lem u hu'
    simp only [φ]
    rw [div_eq_iff (h1 _ (by simpa using hs))]
    field_simp
    ring
  simp only [Function.comp, e2, matrix_linear_eq_lem_9940, sub_zero, norm_div] at h2
  have hm0 := norm_nonneg (u - u₀)
  generalize ‖u - u₀‖ = m at *
  generalize ‖u - (starRingEnd ℂ) u₀‖ = p at *
  have matrix_linear_eq_lem_662 : (1 + m / p) / (1 - m / p) = (p + m) / (p - m) := by
    have : p - m ≠ 0 := by linarith
    field_simp
  rw [matrix_linear_eq_lem_662] at h2
  refine (((hC _ (hm h₀)).2.2.2 _ (hm hu)).2 _ ?_ h2).2.1 _ ?_
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_div_iff₀ (by linarith) h_step_hyp_19990]
    have a1 : (p + m) ^ 2 ≤ 4 * p ^ 2 := by nlinarith
    have a2 := mul_le_mul_of_nonneg_right a1 (show 0 ≤ p - m by linarith)
    have a3 : u.im * u₀.im = (p ^ 2 - m ^ 2) / 4 := by linarith
    rw [a3]
    nlinarith

end MatrixLinearNs2372.ComplexAnalyticNs108
