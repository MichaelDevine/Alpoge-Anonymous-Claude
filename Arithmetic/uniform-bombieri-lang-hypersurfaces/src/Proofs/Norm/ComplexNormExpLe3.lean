module
public import Proofs.Weierstrass.WeierstrassMatrixZmod

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs4897

open Real

private lemma complex_norm_le_lem_76 {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) (n j : ℕ) :
    ‖(r : ℂ) * Complex.exp (2 * π * Complex.I * (j : ℕ) / n)‖ ≤ 1 := by
  have h : ‖Complex.exp (2 * π * Complex.I * (j : ℕ) / n)‖ = 1 := by
    rw [Complex.norm_exp]
    have : (2 * π * Complex.I * (j : ℕ) / n : ℂ).re = 0 := by
      simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
    rw [this, Real.exp_zero]
  rw [norm_mul, h, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  linarith

theorem aux_lem_10664 : auxDef_6188 := by
  intro h_step_16444 h_step_47409 Φ Y M ε r n₁ n₂ hn₁ hY hn₂ hr0 hr h_step_29761 h_step_48713 h_step_8240 h_step_48028 t s ht hs
  have h_step_49066 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁.pos
  have htY : |t.im| ≤ Y := by
    refine ht.trans (le_trans ?_ hY)
    rw [div_le_one (by linarith)]
    exact h_step_49066
  refine h_step_47409 (Φ t) r M _ n₂ hn₂ hr0 hr (h_step_48713 t htY) (fun s hs => (h_step_8240 t s htY hs).2) ?_ s hs
  intro j hj
  have hsj := complex_norm_le_lem_76 hr0 hr n₂ j
  exact h_step_16444 (fun t => Φ t _) Y M ε n₁ hn₁ hY (h_step_29761 _ hsj) (fun t ht => h_step_8240 t _ ht hsj)
    (fun i hi => h_step_48028 i hi j hj) t ht

end AuxNs3019.AuxNs6114.AuxNs4897
