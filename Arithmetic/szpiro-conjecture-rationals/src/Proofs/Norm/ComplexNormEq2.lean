module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries7

@[expose] public section

namespace AuxNs3019

open Real UpperHalfPlane

theorem complex_eq_lem_197 (M : ℕ) (τ : ℍ) :
    ((aux_sym_9510 M • τ : ℍ) : ℂ) = τ / ((M : ℂ) * τ + 1) := by
  rw [coe_specialLinearGroup_apply]
  simp [aux_sym_9510]

theorem complex_norm_le_lem_70 (M : ℕ) (τ : ℍ) : (M : ℝ) * τ.im ≤ ‖(M : ℂ) * τ + 1‖ := by
  have h := Complex.abs_im_le_norm ((M : ℂ) * τ + 1)
  have aux_sym_6739 : ((M : ℂ) * τ + 1).im = (M : ℝ) * τ.im := by simp
  rw [aux_sym_6739, abs_of_nonneg (by positivity)] at h
  exact h

private theorem aux_eq_lem_11476 (M : ℕ) (τ : ℍ) :
    (aux_sym_9510 M • τ : ℍ).im = τ.im / Complex.normSq ((M : ℂ) * τ + 1) := by
  rw [← UpperHalfPlane.coe_im, complex_eq_lem_197, Complex.div_im]
  have aux_sym_8919 : ((M : ℂ) * τ + 1).re = (M : ℝ) * τ.re + 1 := by simp
  have aux_sym_6739 : ((M : ℂ) * τ + 1).im = (M : ℝ) * τ.im := by simp
  rw [aux_sym_8919, aux_sym_6739, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  field_simp
  ring

theorem aux_le_lem_9262 (M : ℕ) (hM : 1 ≤ M) (τ : ℍ)
    (h : |(M : ℝ) * τ.re + 1| ≤ M * τ.im) :
    1 / (2 * (M : ℝ) ^ 2 * τ.im) ≤ (aux_sym_9510 M • τ : ℍ).im := by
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
  rw [aux_eq_lem_11476, div_le_div_iff₀ (by positivity) hpos, hN]
  nlinarith

end AuxNs3019
