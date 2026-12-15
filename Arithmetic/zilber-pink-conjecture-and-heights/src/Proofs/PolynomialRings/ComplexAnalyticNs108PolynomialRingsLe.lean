import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalytic
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)

theorem polynomial_rings_le_lem_1660 (R r m p M polynomial_rings_lt_lem_158 wt : ℝ) (hr : 0 ≤ r) (hR : r < R) (hm : 0 ≤ m) (hp : 0 < p) (h0 : 0 < polynomial_rings_lt_lem_158) (ht : 0 < wt)
    (h1 : m * R ≤ p * r) (h2 : p ^ 2 - m ^ 2 = 4 * (polynomial_rings_lt_lem_158 * wt)) (h3 : 2 * M ≤ p + m) (hM : M = polynomial_rings_lt_lem_158) :
    polynomial_rings_lt_lem_158 * (R - r) ≤ wt * (R + r) := by
  subst hM
  have e1 : (p + m) * (R - r) ≤ (p - m) * (R + r) := by nlinarith
  have e2 : (2 * M) ^ 2 ≤ (p + m) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have matrix_linear_eq_lem_9940 : (p + m) ^ 2 * (R - r) ≤ 4 * (M * wt) * (R + r) := by
    rw [← h2]
    have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ p + m by positivity)
    nlinarith
  have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ R - r by linarith)
  have matrix_linear_eq_lem_8308 : (4 * M) * (M * (R - r)) ≤ (4 * M) * (wt * (R + r)) := by nlinarith
  exact le_of_mul_le_mul_left matrix_linear_eq_lem_8308 (by positivity)

theorem polynomial_rings_lt_lem_106 : IsDiffOnDiffNormLePred6 := by
  intro f c R hd hm t ht
  have hR : 0 < R := pos_of_mem_ball ht
  have hc : c ∈ ball c R := mem_ball_self hR
  have h0 : 0 < (f c).im := hm hc
  have coeff_ne_zero_of_val_lem : ∀ u ∈ ball c R, f u - (starRingEnd ℂ) (f c) ≠ 0 := by
    intro u hu e
    have h1 : 0 < (f u).im := hm hu
    have := congrArg Complex.im e
    simp at this
    linarith
  have hsq : ∀ z : ℂ, ‖z - (starRingEnd ℂ) (f c)‖ ^ 2 - ‖z - f c‖ ^ 2 = 4 * ((f c).im * z.im) := by
    intro z
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  have hw := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (f := fun u => (f u - f c) / (f u - (starRingEnd ℂ) (f c))) (c := c) (R₁ := R) (R₂ := 1)
    ((hd.sub_const _).div (hd.sub_const _) coeff_ne_zero_of_val_lem) (fun u hu => by
      have h1 : 0 < (f u).im := hm hu
      simp only [sub_self, zero_div, mem_closedBall, dist_zero_right, norm_div]
      refine div_le_one_of_le₀ ?_ (norm_nonneg _)
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      have := hsq (f u)
      nlinarith [mul_pos h0 h1]) ht
  have hp : 0 < ‖f t - (starRingEnd ℂ) (f c)‖ := norm_pos_iff.2 (coeff_ne_zero_of_val_lem t ht)
  simp only [sub_self, zero_div, dist_zero_right, norm_div, dist_eq_norm, sub_zero] at hw
  have h1 : ‖f t - f c‖ * R ≤ ‖f t - (starRingEnd ℂ) (f c)‖ * ‖t - c‖ := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hp hR] at hw
    linarith
  have matrix_linear_exists_lem_1318 : 0 < (f t).im := hm ht
  have hr : ‖t - c‖ < R := by simpa [dist_eq_norm] using ht
  have a1 := Complex.abs_im_le_norm (f t - (starRingEnd ℂ) (f c))
  have a2 := Complex.abs_im_le_norm (f t - f c)
  simp only [sub_im, conj_im] at a1 a2
  have a3 := abs_le.1 a1
  have polynomial_rings_le_lem_1128 := abs_le.1 a2
  exact ⟨polynomial_rings_le_lem_1660 R _ _ _ _ _ _ (norm_nonneg _) hr (norm_nonneg _) hp h0 matrix_linear_exists_lem_1318 h1 (hsq _) (by linarith) rfl,
    polynomial_rings_le_lem_1660 R _ _ _ _ _ _ (norm_nonneg _) hr (norm_nonneg _) hp matrix_linear_exists_lem_1318 h0 h1 (by rw [hsq, mul_comm (f c).im])
      (by linarith) rfl⟩

end MatrixLinearNs2372.ComplexAnalyticNs108
