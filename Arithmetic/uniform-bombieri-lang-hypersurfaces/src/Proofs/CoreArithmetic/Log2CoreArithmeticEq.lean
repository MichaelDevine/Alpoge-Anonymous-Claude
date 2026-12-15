import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs1942ConvexMeasureEq
import Proofs.ComplexAnalytic.ComplexAnalyticNs4NormLe536
import Proofs.PolynomialRings.PolynomialRingsNs1458PolynomialRingsNorm
import Proofs.PolynomialRings.PolynomialRingsFamilyNsFamilyPolynomialRings1140
import Proofs.MatrixLinear.MatrixLinearNs2882MvpolyPolyMvpoly

namespace Arithmetic2.Hyperbolic.Log2

theorem core_arithmetic_eq_lem_20218 : IsCoreArithmeticEqPred2752 := by
  intro hC N n C T
  set T₁ : ℝ := |T| + 1 with hT₁
  have h_lt_hyp_168 : 0 < T₁ := by positivity
  obtain ⟨ρ, hρ, X, hX⟩ := ComplexAnalyticNs4.norm_le_of_mvpoly_poly_lem_12 C.field T₁ h_lt_hyp_168
  have han : ∀ (y : Space2 N) (c : Space2 C.R), ‖y‖ < T₁ → ‖c‖ < ρ → AnalyticAt ℂ X (y, c) :=
    fun y c hy hc => PolynomialRingsNs1458.polynomial_rings_prop_of_mvpoly_poly_lem_900 C.field T₁ ρ X hX y c hy hc
  obtain ⟨h_eq_zero_hyp_48, diff_deriv_eq_lem_12⟩ := PolynomialRingsFamilyNs.polynomial_rings_prop_of_mvpoly_poly_lem_38 C.field T₁ ρ hρ X hX han
  set one : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.2 zero_le_one⟩
  set E : Space2 N × Space2 C.R → Space2 N := fun p l => X p l one with hE
  have h_step_hyp_5070 : ∀ (y : Space2 N) (c : Space2 C.R), ‖y‖ < T₁ → ‖c‖ < ρ → AnalyticAt ℂ E (y, c) := by
    intro y c hy hc
    rw [analyticAt_pi_iff]
    intro l
    exact ((ContinuousMap.evalCLM ℂ one).comp (ContinuousLinearMap.proj l)).analyticAt _ |>.comp (han y c hy hc)
  refine ⟨ρ / 8, by positivity, E, fun y hy => ?_⟩
  have hy₁ : ‖y‖ < T₁ := by rw [hT₁]; linarith [le_abs_self T]
  have h_step_hyp_4904 : E (y, 0) = y := h_eq_zero_hyp_48 y hy₁
  refine ⟨h_step_hyp_4904, fun c => ?_, fun c hc => ?_⟩
  · have h1 := diff_deriv_eq_lem_12 y c 0 hy₁ (by simpa using half_pos hρ)
    have h2 : HasDerivAt (fun s : ℂ => E (y, s • c)) (fderiv ℂ E (y, 0) (0, (1 : ℂ) • c)) 0 := by
      have hd : HasFDerivAt E (fderiv ℂ E (y, 0)) (y, 0) :=
        ((h_step_hyp_5070 y 0 hy₁ (by simpa using hρ)).differentiableAt).hasFDerivAt
      have hl : HasDerivAt (fun s : ℂ => (y, s • c)) ((0 : Space2 N), (1 : ℂ) • c) 0 :=
        (hasDerivAt_const (0 : ℂ) y).prodMk ((hasDerivAt_id (0 : ℂ)).smul_const c)
      exact hd.comp_hasDerivAt_of_eq (x := (0 : ℂ)) hl (by simp)
    have h3 := h2.unique h1
    simp only [one_smul, zero_smul] at h3
    rw [h3]
    exact congrArg (fun z => schemes_curves_prop_lem_8 C.field z c) (by simpa using h_step_hyp_4904)
  · have h_norm_le_hyp_98 : ‖c‖ ≤ ρ / 8 := by simpa using hc
    have hc' : ‖c‖ < ρ := by linarith
    have hg : ∀ t ∈ Metric.ball (0    : ℂ) 3,
        HasDerivAt (fun t : ℂ => E (y, t • c)) (schemes_curves_prop_lem_8 C.field (E (y, t • c)) c) t := by
      intro t ht
      have core_arithmetic_eq_lem_4152 : ‖t‖ < 3 := by simpa using ht
      have : ‖t • c‖ < ρ / 2 := by
        rw [norm_smul]
        calc ‖t‖ * ‖c‖ ≤ 3 * (ρ / 8) := by
              apply mul_le_mul core_arithmetic_eq_lem_4152.le h_norm_le_hyp_98 (norm_nonneg _) (by norm_num)
          _ < ρ / 2 := by linarith
      exact diff_deriv_eq_lem_12 y c t hy₁ this
    have hg0 : E (y, (0 : ℂ) • c) = y := by simpa using h_step_hyp_4904
    have hg1 : E (y, (1 : ℂ) • c) = E (y, c) := by simp
    refine ⟨h_step_hyp_5070 y c hy₁ hc', fun matrix_linear_exists_lem_288 => ?_, fun core_arithmetic_prop_lem_2620 => ?_⟩
    · have := MatrixLinearNs2882.matrix_linear_mem_of_has_deriv_lem_2 hC C c (fun t : ℂ => E (y, t • c)) hg (by rw [hg0]; exact matrix_linear_exists_lem_288)
      rwa [hg1] at this
    · have := MatrixLinearNs2882.matrix_linear_mem_of_has_deriv_lem_4 hC C c (fun t : ℂ => E (y, t • c)) hg (by rw [hg0]; exact core_arithmetic_prop_lem_2620)
      rwa [hg1] at this

end Arithmetic2.Hyperbolic.Log2
