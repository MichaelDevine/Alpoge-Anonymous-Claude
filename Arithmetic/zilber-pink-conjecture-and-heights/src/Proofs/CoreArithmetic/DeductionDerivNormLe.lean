import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ComplexAnalytic.DeductionDiffOnDiff

namespace Deduction
namespace Core
namespace CoreArithmeticNs140

open Complex Filter Topology Metric

theorem deriv_norm_le_of_diff_on_diff_lem_20 (g : ℂ → ℂ) (c : ℂ) (R B : ℝ) (hR : 0 < R) (hB : 0 < B)
    (hg : DifferentiableOn ℂ g (ball c (4 * R))) (coeff_ne_zero_of_val_lem : ∀ z ∈ ball c (4 * R), g z ≠ 0)
    (supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ z ∈ ball c (4 * R), Real.log ‖g z‖ - Real.log ‖g c‖ ≤ B) :
    ‖deriv (logDeriv g) c‖ ≤ 4 * B / R ^ 2 := by
  obtain ⟨h, hh, h0, matrix_linear_eq_lem_5150, diff_deriv_eq_lem_12⟩ := diff_on_diff_deriv_eq_zero_lem g c (4 * R) (by positivity) hg coeff_ne_zero_of_val_lem
  have hc : c ∈ ball c (4 * R) := mem_ball_self (by positivity)
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ z ∈ ball c (4 * R), (h z).re ≤ B := by
    intro z hz
    have hn := congrArg (fun w : ℂ => ‖w‖) (matrix_linear_eq_lem_5150 z hz)
    simp only [Complex.norm_exp, norm_div] at hn
    have diff_on_diff_exists_lem_8 : (h z).re = Real.log (‖g z‖ / ‖g c‖) := by rw [← hn, Real.log_exp]
    rw [diff_on_diff_exists_lem_8, Real.log_div (norm_ne_zero_iff.mpr (coeff_ne_zero_of_val_lem z hz)) (norm_ne_zero_iff.mpr (coeff_ne_zero_of_val_lem c hc))]
    exact supp_coeff_le_of_mvpoly_poly_lem_80 z hz
  have hmaps : ∀ w ∈ ball (0 : ℂ) (4 * R), c + w ∈ ball c (4 * R) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact hw
  have hf : DifferentiableOn ℂ (fun w => h (c + w)) (ball (0 : ℂ) (4 * R)) := by
    refine hh.comp ?_ hmaps
    exact ((differentiable_const c).add differentiable_id).differentiableOn
  have hf₁ : Set.MapsTo (fun w => h (c + w)) (ball (0 : ℂ) (4 * R)) {z | z.re ≤ B} := by
    intro w hw
    exact core_arithmetic_eq_of_has_deriv_lem_2 _ (hmaps w hw)
  have h_step_hyp_52550 : ∀ z ∈ sphere c R, ‖h z‖ ≤ 2 * B := by
    intro z hz
    have h_mem_hyp_3560 : ‖z - c‖ = R := mem_sphere_iff_norm.mp hz
    have hw : z - c ∈ ball (0 : ℂ) (4 * R) := by
      rw [mem_ball_zero_iff, h_mem_hyp_3560]; linarith
    have hbc := Complex.borelCaratheodory_zero (f := fun w => h (c + w)) hB hf hf₁
      (by positivity) hw (by simpa using h0)
    simp only [add_sub_cancel, h_mem_hyp_3560] at hbc
    have h3 : 2 * B * R / (4 * R - R) = 2 * B / 3 := by
      field_simp; ring
    rw [h3] at hbc
    linarith
  have polynomial_rings_eq_lem_148 : DiffContOnCl ℂ h (ball c R) :=
    hh.diffContOnCl_ball (closedBall_subset_ball (by linarith))
  have h_eq_hyp_8804 := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR polynomial_rings_eq_lem_148 h_step_hyp_52550
  have core_arithmetic_le_of_exp_norm_lem : iteratedDeriv 2 h c = deriv (deriv h) c := by
    rw [iteratedDeriv_eq_iterate]; rfl
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : deriv h =ᶠ[𝓝 c] logDeriv g :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hc) diff_deriv_eq_lem_12
  rw [core_arithmetic_le_of_exp_norm_lem, matrix_linear_eq_of_mvpoly_poly_lem_12.deriv_eq] at h_eq_hyp_8804
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) * (2 * B) / R ^ 2 = 4 * B / R ^ 2 := by
    norm_num [Nat.factorial]; ring
  rw [hfac] at h_eq_hyp_8804
  exact h_eq_hyp_8804

end CoreArithmeticNs140
end Core
end Deduction
