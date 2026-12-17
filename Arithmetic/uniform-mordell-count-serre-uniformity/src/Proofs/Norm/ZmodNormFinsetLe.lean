module
public import Proofs.Norm.ZmodPrimeComplex3

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open Real UpperHalfPlane AuxNs3019

namespace AuxNs1470

private lemma aux_le_lem_4121 {p y : ℝ} (hp : 0 < p) (hy : 0 < y) :
    1 / √(2 * π * y / (48 * p)) ≤ 5 * √(p / y) := by
  have hβ : 0 < 2 * π * y / (48 * p) := by positivity
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hβ), show (5 : ℝ) = √25 by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num),
    ← Real.sqrt_mul (by positivity), show (1 : ℝ) = √1 from Real.sqrt_one.symm]
  apply Real.sqrt_le_sqrt
  rw [show 25 * (p / y) * (2 * π * y / (48 * p)) = 25 * π / 24 by field_simp; ring]
  nlinarith [Real.pi_gt_three]

end AuxNs1470

open AuxNs1470 in
theorem aux_lem_13584 : AuxNs1470 := by
  intro h_step_53560 h_step_36126 h_step_16695 p _ c τ hp hτ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hy : 0 < τ.im := τ.im_pos
  set β := 2 * π * τ.im / (48 * p) with h_step_28129
  have hβ : 0 < β := by positivity
  have h1 := h_step_53560 p c τ
  have h2 := h_step_36126 p c τ hp hτ
  have h3 := h_step_16695 c β hβ
  rw [show 2 * β = 4 * π * τ.im / (48 * p) by rw [h_step_28129]; ring] at h3
  have h4 := aux_le_lem_4121 hp0 hy
  have hS1 : 0 ≤ ∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hS2 : 0 ≤ ∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hs : 0 ≤ √(p / τ.im) := Real.sqrt_nonneg _
  have hi : 0 ≤ 1 / √β := by positivity
  calc (∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖) ^ 2 ≤ zmodExpSumDef c β ^ 2 := pow_le_pow_left₀ hS1 h1 2
    _ ≤ 4 * (1 + 1 / √β) * (2 * ∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖ ^ 2) :=
        h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ ≤ 100 * (1 + √(p / τ.im)) * ∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right h4 hS2]

end aux_sym_5167.AuxNs105.aux_sym_66
