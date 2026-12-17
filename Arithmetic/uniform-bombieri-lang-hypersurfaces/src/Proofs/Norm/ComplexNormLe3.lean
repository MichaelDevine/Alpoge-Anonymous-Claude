module
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField11

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs2389

namespace AuxNs5335

open Complex

private lemma aux_le_lem_289 (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : (1 : ℤ) ≤ a ^ 2 - |a * b| + b ^ 2 := by
  have h0 : 0 < a ^ 2 - |a * b| + b ^ 2 := by
    rw [abs_mul]
    rcases h with h | h
    · have := abs_pos.mpr h
      nlinarith [abs_nonneg b, sq_abs a, sq_abs b]
    · have := abs_pos.mpr h
      nlinarith [abs_nonneg a, sq_abs a, sq_abs b]
  omega

theorem aux_lem_32117 : AuxNs5335 := by
  intro Λ l M h_step_20693 ν₁ h_step_23599 hl hτ h0 h1 hν
  obtain ⟨hle, aux_sym_8919⟩ := h_step_23599
  set τ := Λ.ω₂ / Λ.ω₁ with h_step_20118
  have hω : Λ.ω₁ ≠ 0 := by
    intro h
    have := Λ.indep.ne_zero 0
    simp [h] at this
  have hτ1 : 1 ≤ ‖τ‖ := by
    rw [h_step_20118, norm_div, le_div_iff₀ (norm_pos_iff.mpr hω)]
    simpa using hle
  set x := τ.re
  set y := τ.im
  have hnorm : ‖τ‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hx : |x| ≤ 1 / 2 := aux_sym_8919
  have hy2 : 3 / 4 ≤ y ^ 2 := by
    have : x ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg x, sq_abs x]
    nlinarith
  have aux_sym_4173 : |y| ≤ l := le_trans (Complex.abs_im_le_norm τ) hτ
  have aux_sym_6589 : ‖(h_step_20693 : ℂ) + ν₁ * τ‖ ^ 2 = (h_step_20693 + ν₁ * x) ^ 2 + (ν₁ * y) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, intCast_re, mul_re, intCast_im, zero_mul, sub_zero, add_im, mul_im,
      zero_add]
    ring
  have aux_sym_4336 := aux_le_lem_289 h_step_20693 ν₁ hν
  have h_step_13940 : (1 : ℝ) ≤ (h_step_20693 : ℝ) ^ 2 - |(h_step_20693 : ℝ) * ν₁| + (ν₁ : ℝ) ^ 2 := by exact_mod_cast aux_sym_4336
  have h_step_9400 : -|(h_step_20693 : ℝ) * ν₁| ≤ 2 * (h_step_20693 * ν₁ * x) := by
    have : |2 * ((h_step_20693 : ℝ) * ν₁ * x)| ≤ |(h_step_20693 : ℝ) * ν₁| := by
      rw [abs_mul, abs_mul, abs_two]
      nlinarith [abs_nonneg ((h_step_20693 : ℝ) * ν₁)]
    linarith [neg_abs_le (2 * ((h_step_20693 : ℝ) * ν₁ * x))]
  have hxy : 1 ≤ x ^ 2 + y ^ 2 := by nlinarith
  have hsq : 1 ≤ ‖(h_step_20693 : ℂ) + ν₁ * τ‖ ^ 2 := by
    rw [aux_sym_6589]
    nlinarith [mul_le_mul_of_nonneg_left hxy (sq_nonneg (ν₁ : ℝ))]
  refine ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    nlinarith [norm_nonneg ((h_step_20693 : ℂ) + ν₁ * τ)]
  · rw [aux_sym_6589]
    have aux_sym_7333 : |(h_step_20693 : ℝ)| ≤ M := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h0
    have hM1 : |(ν₁ : ℝ)| ≤ M := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h1
    have hA : |(h_step_20693 : ℝ) + ν₁ * x| ≤ 3 / 2 * M := by
      calc |(h_step_20693 : ℝ) + ν₁ * x| ≤ |(h_step_20693 : ℝ)| + |(ν₁ : ℝ)| * |x| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ M + M * (1 / 2) := by gcongr
        _ = 3 / 2 * M := by ring
    have hA2 : ((h_step_20693 : ℝ) + ν₁ * x) ^ 2 ≤ 9 / 4 * (M : ℝ) ^ 2 := by
      have := sq_abs ((h_step_20693 : ℝ) + ν₁ * x)
      nlinarith [abs_nonneg ((h_step_20693 : ℝ) + ν₁ * x)]
    have aux_sym_4104 : ((ν₁ : ℝ) * y) ^ 2 ≤ (M : ℝ) ^ 2 * y ^ 2 := by
      rw [mul_pow]
      have : (ν₁ : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hM1 2
      exact mul_le_mul_of_nonneg_right this (sq_nonneg y)
    have h_step_17688 : y ^ 2 ≤ l * |y| := by
      rw [← sq_abs]; nlinarith [abs_nonneg y]
    have hM2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h_step_17688 hM2, mul_le_mul_of_nonneg_left hy2 hM2]

end AuxNs5335

end AuxNs3019.AuxNs6114.AuxNs2389
