module
public import Proofs.AbelianHeights.CoreArithmeticNs2862Zmod362

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862

open Real

private lemma norm_le_lem_620 {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) (n j : ℕ) :
    ‖(r : ℂ) * Complex.exp (2 * π * Complex.I * (j : ℕ) / n)‖ ≤ 1 := by
  have h : ‖Complex.exp (2 * π * Complex.I * (j : ℕ) / n)‖ = 1 := by
    rw [Complex.norm_exp]
    have : (2 * π * Complex.I * (j : ℕ) / n : ℂ).re = 0 := by
      simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
    rw [this, Real.exp_zero]
  rw [norm_mul, h, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  linarith

theorem core_arithmetic_le_lem_2220 : IsAbelianHeightsEqPred530 := by
  intro h_step_hyp_18612 h_step_hyp_53560 Φ Y M ε r n₁ n₂ hn₁ hY hn₂ hr0 hr h_step_hyp_33790 h_step_hyp_55022 h_step_hyp_9386 h_step_hyp_54248 t s ht hs
  have h_le_hyp_13578 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁.pos
  have htY : |t.im| ≤ Y := by
    refine ht.trans (le_trans ?_ hY)
    rw [div_le_one (by linarith)]
    exact h_le_hyp_13578
  refine h_step_hyp_53560 (Φ t) r M _ n₂ hn₂ hr0 hr (h_step_hyp_55022 t htY) (fun s hs => (h_step_hyp_9386 t s htY hs).2) ?_ s hs
  intro j hj
  have hsj := norm_le_lem_620 hr0 hr n₂ j
  exact h_step_hyp_18612 (fun t => Φ t _) Y M ε n₁ hn₁ hY (h_step_hyp_33790 _ hsj) (fun t ht => h_step_hyp_9386 t _ ht hsj)
    (fun i hi => h_step_hyp_54248 i hi j hj) t ht

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862
