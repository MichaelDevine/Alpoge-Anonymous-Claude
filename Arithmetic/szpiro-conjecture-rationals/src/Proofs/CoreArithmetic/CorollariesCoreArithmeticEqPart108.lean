module
public import Proofs.AbelianHeights.CorollariesMatrixDet74

@[expose] public section

namespace Corollaries

open Real UpperHalfPlane

theorem core_arithmetic_eq_lem_6180 (M : ℕ) (τ : ℍ) :
    ((matrixDetDef_74 M • τ : ℍ) : ℂ) = τ / ((M : ℂ) * τ + 1) := by
  rw [coe_specialLinearGroup_apply]
  simp [matrixDetDef_74]

theorem norm_le_lem_556 (M : ℕ) (τ : ℍ) : (M : ℝ) * τ.im ≤ ‖(M : ℂ) * τ + 1‖ := by
  have h := Complex.abs_im_le_norm ((M : ℂ) * τ + 1)
  have core_arithmetic_eq_of_has_deriv_lem : ((M : ℂ) * τ + 1).im = (M : ℝ) * τ.im := by simp
  rw [core_arithmetic_eq_of_has_deriv_lem, abs_of_nonneg (by positivity)] at h
  exact h

private theorem core_arithmetic_eq_lem_17770 (M : ℕ) (τ : ℍ) :
    (matrixDetDef_74 M • τ : ℍ).im = τ.im / Complex.normSq ((M : ℂ) * τ + 1) := by
  rw [← UpperHalfPlane.coe_im, core_arithmetic_eq_lem_6180, Complex.div_im]
  have core_arithmetic_eq_of_has_deriv_lem_2 : ((M : ℂ) * τ + 1).re = (M : ℝ) * τ.re + 1 := by simp
  have core_arithmetic_eq_of_has_deriv_lem : ((M : ℂ) * τ + 1).im = (M : ℝ) * τ.im := by simp
  rw [core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  field_simp
  ring

theorem core_arithmetic_le_of_abs_lem_58 (M : ℕ) (hM : 1 ≤ M) (τ : ℍ)
    (h : |(M : ℝ) * τ.re + 1| ≤ M * τ.im) :
    1 / (2 * (M : ℝ) ^ 2 * τ.im) ≤ (matrixDetDef_74 M • τ : ℍ).im := by
  have hy : 0 < τ.im := τ.im_pos
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN : Complex.normSq ((M : ℂ) * τ + 1) = ((M : ℝ) * τ.re + 1) ^ 2 + ((M : ℝ) * τ.im) ^ 2 := by
    rw [Complex.normSq_apply]
    simp
    ring
  have hsq : ((M : ℝ) * τ.re + 1) ^ 2 ≤ ((M : ℝ) * τ.im) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hpos : 0 < Complex.normSq ((M : ℂ) * τ + 1) := by
    rw [hN]
    have : 0 < ((M : ℝ) * τ.im) ^ 2 := by positivity
    positivity
  rw [core_arithmetic_eq_lem_17770, div_le_div_iff₀ (by positivity) hpos, hN]
  nlinarith

end Corollaries
