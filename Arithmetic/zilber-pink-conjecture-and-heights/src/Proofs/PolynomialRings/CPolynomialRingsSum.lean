import Proofs.TensorLiouville.CMatrixLinearEq
import Proofs.PolynomialRings.Count2PolynomialRingsIff
import Proofs.MatrixLinear.MatrixLinearNs1428ArtinGaloisLt

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.C
open MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428 MatrixLinearNs2372.Count2 MatrixLinearNs2372.Count2.PolynomialRingsNs410 Matrix MvPolynomial Filter Topology
variable {g : ℕ}

theorem polynomial_rings_prop_of_sum_lem_18 {N J : Type} {φ : N → complexAnalyticDef_90 g → ℂ} {cf : J → matrixDef_236 g → complexAnalyticDef_90 g → ℂ} {Q : (matrixDef_236 g → ℂ) → ArtinGaloisNs1088 g → Prop}
    (hQ : ∀ d z, (∀ n, φ n z = 0) ∧ (∀ l, ∑ a, d a * cf l a z = 0) → Q d (sym z)) {v : matrixDef_236 g → ℤ} {p : complexAnalyticDef_90 g}
    (hp : ArtinGaloisNs2080 g ∈ 𝓝 p) (h : MatrixLinearNs556 φ cf (fun a => v a) p) : ArtinGaloisNs88 Q v (sym p) := by
  obtain ⟨d, ζ, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := h
  choose H h_ne_zero_hyp_280 hH using h7
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h2.eventually_analyticAt.and
    (h1.eventually_analyticAt.and (core_arithmetic_eq_lem_23628.and ((eventually_all.2 fun e => eventually_all.2 fun e' => hH e e').and
      (h2.continuousAt.eventually_mem (h3.symm ▸ hp))))))
  have hm : ∀ t ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * t ∈ Metric.ball (0 : ℂ) r := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr ht
  have hl : ∀ t : ℂ, DifferentiableAt ℂ (fun t : ℂ => (r : ℂ) * t) t := fun t => by fun_prop
  refine ⟨fun t => sym (ζ (r * t)), fun t => d (r * t), fun a b t ht => ?_, fun e t ht => ?_,
    by simp [h3], by simp [h4], ?_, fun e e' => ⟨H e e', h_ne_zero_hyp_280 e e', fun t ht =>
      (hb _ (hm t ht)).2.2.2.1 e e'⟩, fun t ht => ⟨(hb _ (hm t ht)).2.2.2.2.1, (hb _ (hm t ht)).2.2.2.2.2,
      hQ _ _ (hb _ (hm t ht)).2.2.1⟩⟩
  · exact ((cont_lt_lem_4 (hb _ (hm t ht)).1 a b).differentiableAt.comp t (hl t)).differentiableWithinAt
  · exact ((analyticAt_pi_iff.1 (hb _ (hm t ht)).2.1 e).differentiableAt.comp t (hl t)).differentiableWithinAt
  · by_contra hcon
    apply h5
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with s hs
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    by_contra coeff_ne_zero_of_val_lem
    refine hcon ⟨s / r, ?_, fun e => coeff_ne_zero_of_val_lem ?_⟩
    · rw [mem_ball_zero_iff] at hs ⊢
      rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
    · have := matrix_linear_eq_lem_5826 e
      rwa [mul_zero, h3, mul_div_cancel₀ _ hr0] at this

end CoreArithmeticNs1418.C
