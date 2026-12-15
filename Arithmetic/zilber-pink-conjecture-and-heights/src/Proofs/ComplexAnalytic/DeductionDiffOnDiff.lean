import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928

namespace Deduction
namespace Core
namespace CoreArithmeticNs140

open Complex Filter Topology Metric

theorem diff_on_diff_deriv_eq_zero_lem (g : ℂ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball c r)) (coeff_ne_zero_of_val_lem : ∀ z ∈ ball c r, g z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧ h c = 0 ∧
      (∀ z ∈ ball c r, Complex.exp (h z) = g z / g c) ∧
      ∀ z ∈ ball c r, deriv h z = logDeriv g z := by
  have hU : IsOpen (ball c r) := isOpen_ball
  have hc : c ∈ ball c r := mem_ball_self hr
  have matrix_linear_mem_lem_2216 : g c ≠ 0 := coeff_ne_zero_of_val_lem c hc
  have han : AnalyticOnNhd ℂ g (ball c r) := hg.analyticOnNhd hU
  have matrix_linear_eq_lem_5466 : DifferentiableOn ℂ (deriv g) (ball c r) := han.deriv.differentiableOn
  have h_diff_hyp_84 : DifferentiableOn ℂ (logDeriv g) (ball c r) := by
    have h0 : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c r) := matrix_linear_eq_lem_5466.div hg coeff_ne_zero_of_val_lem
    convert h0 using 1
    funext z
    exact logDeriv_apply g z
  obtain ⟨H, h_ne_zero_hyp_280, hH⟩ := h_diff_hyp_84.isExactOn_ball.with_val_at c 0
  refine ⟨H, ?_, h_ne_zero_hyp_280, ?_, ?_⟩
  · intro z hz
    exact (hH z hz).differentiableAt.differentiableWithinAt
  · intro z hz
    have hgd : ∀ w ∈ ball c r, HasDerivAt g (deriv g w) w := fun w hw =>
      (hg.differentiableAt (hU.mem_nhds hw)).hasDerivAt
    have hu : ∀ w ∈ ball c r,
        HasDerivAt (fun v => g v * Complex.exp (-(H v))) 0 w := by
      intro w hw
      have h1 := (hgd w hw).mul ((hH w hw).neg.cexp)
      convert h1 using 1
      have hw0 : g w ≠ 0 := coeff_ne_zero_of_val_lem w hw
      rw [logDeriv_apply]
      field_simp
      ring
    have hconst : g z * Complex.exp (-(H z)) = g c * Complex.exp (-(H c)) :=
      hU.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
        (fun w hw => (hu w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (hu w hw).deriv) hz hc
    rw [h_ne_zero_hyp_280, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg] at hconst
    have hE : Complex.exp (H z) ≠ 0 := Complex.exp_ne_zero (H z)
    rw [eq_div_iff matrix_linear_mem_lem_2216, ← hconst]
    field_simp
  · intro z hz
    exact (hH z hz).deriv

end CoreArithmeticNs140
end Core
end Deduction
