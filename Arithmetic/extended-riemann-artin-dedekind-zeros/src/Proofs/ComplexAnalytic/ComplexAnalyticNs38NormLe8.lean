module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

namespace ArtinDedekindLSeries.ComplexAnalyticNs38

open Complex Metric

namespace ComplexAnalyticNs126

theorem norm_le_lem_8 {w z c : ℂ} {a b : ℝ} (hw : ‖w - z‖ ≤ a) (hz : ‖z - c‖ ≤ b) :
    ‖w - c‖ ≤ a + b :=
  calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
    _ ≤ a + b := add_le_add hw hz

theorem norm_le_of_diff_exp_lem_2 {g : ℂ → ℂ} {c : ℂ} {A M : ℝ} (hg : Differentiable ℂ g)
    (hz : ∀ z, ‖z - c‖ ≤ 7 / 4 → g z ≠ 0) (hM : 0 < M) (h_mem_hyp_2498 : A ≤ M)
    (hb : ∀ z, ‖z - c‖ ≤ 7 / 4 → ‖g z‖ ≤ Real.exp A * ‖g c‖) {z : ℂ}
    (deriv_card_coeff_prop_lem : ‖z - c‖ ≤ 13 / 8) : ‖logDeriv g z‖ ≤ 864 * M := by
  have hball : ∀ w ∈ ball c (7 / 4), ‖w - c‖ ≤ 7 / 4 :=
    fun w hw => (mem_ball_iff_norm.1 hw).le
  have hdiff : DifferentiableOn ℂ (fun w => deriv g w / g w) (ball c (7 / 4)) :=
    (hg.differentiableOn.deriv isOpen_ball).div hg.differentiableOn
      (fun w hw => hz w (hball w hw))
  obtain ⟨F, hF0, hF⟩ := hdiff.isExactOn_ball.with_val_at c 0
  have h_diff_hyp_104 : DifferentiableOn ℂ F (ball c (7 / 4)) :=
    fun w hw => (hF w hw).differentiableAt.differentiableWithinAt
  have hH : ∀ w ∈ ball c (7 / 4), g w * cexp (-F w) = g c * cexp (-F c) := by
    intro w hw
    refine isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c (7 / 4)).isPreconnected
      (f := fun w => g w * cexp (-F w)) ?_ ?_ hw (mem_ball_self (by norm_num))
    · exact hg.differentiableOn.mul h_diff_hyp_104.neg.cexp
    · intro x hx
      have hd : HasDerivAt (fun w => g w * cexp (-F w))
          (deriv g x * cexp (-F x) + g x * (cexp (-F x) * (-(deriv g x / g x)))) x :=
        (hg x).hasDerivAt.mul (hF x hx).neg.cexp
      rw [hd.deriv, Pi.zero_apply]
      have hgx : g x * (deriv g x / g x) = deriv g x := mul_div_cancel₀ _ (hz x (hball x hx))
      linear_combination (-cexp (-F x)) * hgx
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ w ∈ ball c (7 / 4), (F w).re ≤ M := by
    intro w hw
    have h := hH w hw
    rw [hF0, neg_zero, Complex.exp_zero, mul_one] at h
    have he : g w = g c * cexp (F w) :=
      calc g w = g w * cexp (-F w) * cexp (F w) := by
            rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
        _ = g c * cexp (F w) := by rw [h]
    have matrix_linear_mem_lem_2216 : 0 < ‖g c‖ := norm_pos_iff.2 (hz c (by rw [sub_self, norm_zero]; norm_num))
    have h2 := hb w (hball w hw)
    rw [he, norm_mul, Complex.norm_exp, mul_comm] at h2
    exact (Real.exp_le_exp.1 (le_of_mul_le_mul_right h2 matrix_linear_mem_lem_2216)).trans h_mem_hyp_2498
  have hbc : ∀ u, ‖u - c‖ ≤ 27 / 16 → ‖F u‖ ≤ 54 * M := by
    intro u hu
    have h_diff_hyp_44 : DifferentiableOn ℂ (fun w => F (c + w)) (ball 0 (7 / 4)) := by
      refine h_diff_hyp_104.comp (by fun_prop) ?_
      intro w hw
      simpa [mem_ball_iff_norm] using hw
    have hmaps : Set.MapsTo (fun w => F (c + w)) (ball 0 (7 / 4)) {z | z.re ≤ M} :=
      fun w hw => core_arithmetic_eq_of_has_deriv_lem_2 _ (by simpa [mem_ball_iff_norm] using hw)
    have hmem : u - c ∈ ball (0 : ℂ) (7 / 4) := by
      rw [mem_ball_zero_iff]
      linarith
    have h := Complex.borelCaratheodory_zero hM h_diff_hyp_44 hmaps (by norm_num) hmem (by simpa using hF0)
    simp only [add_sub_cancel] at h
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (u - c)]
  have polynomial_rings_eq_lem_148 : DiffContOnCl ℂ F (ball z (1 / 16)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z (by norm_num)]
    refine h_diff_hyp_104.mono fun w hw => ?_
    rw [mem_ball_iff_norm]
    rw [mem_closedBall_iff_norm] at hw
    linarith [norm_le_lem_8 hw deriv_card_coeff_prop_lem]
  have hzb : z ∈ ball c (7 / 4) := by
    rw [mem_ball_iff_norm]
    linarith
  have h_eq_hyp_8804 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := 54 * M)
    (by norm_num) polynomial_rings_eq_lem_148 fun w hw => hbc w (by
      rw [mem_sphere_iff_norm] at hw
      linarith [norm_le_lem_8 hw.le deriv_card_coeff_prop_lem])
  rw [(hF z hzb).deriv] at h_eq_hyp_8804
  rw [logDeriv_apply]
  calc _ ≤ 54 * M / (1 / 16) := h_eq_hyp_8804
    _ = 864 * M := by ring

end ComplexAnalyticNs126

theorem diff_exp_norm_ne_zero_lem : ∃ K : ℝ, ∀ (g : ℂ → ℂ) (c : ℂ) (A : ℝ), Differentiable ℂ g →
    (∀ z, ‖z - c‖ ≤ 7 / 4 → g z ≠ 0) → 0 ≤ A →
    (∀ z, ‖z - c‖ ≤ 7 / 4 → ‖g z‖ ≤ Real.exp A * ‖g c‖) →
    ∀ z, ‖z - c‖ ≤ 13 / 8 → ‖logDeriv g z‖ ≤ K * A := by
  refine ⟨864, fun g c A hg hz hA hb z deriv_card_coeff_prop_lem => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / 864 := div_pos hε (by norm_num)
  have h := ComplexAnalyticNs126.norm_le_of_diff_exp_lem_2 hg hz (M := A + ε / 864) (by linarith)
    (by linarith) hb deriv_card_coeff_prop_lem
  linarith

end ArtinDedekindLSeries.ComplexAnalyticNs38
