import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.CInjExistsPred34
import Proofs.AbelianHeights.AbelianHeightsNs160CoeffTotDeg

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace AbelianHeightsNs446.C.AbelianHeightsNs342

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {towerBound : Type} [Field towerBound] [DecidableEq towerBound]

def convex_measure_le_of_log_lem_6 (e w r : towerBound) : towerBound := (2 * (1 + e * r) * (r + 1) + 4 * w * r) / (1 - e * r) ^ 2

def rho {l : towerBound} (T : (CoreArithmeticNs2748 l).toAffine.Point) (j : ℕ) : towerBound := wittSubspaceDef_1026 T * (wittSubspaceDef_1026 (j • T))⁻¹

theorem matrix_linear_iff_lem_1244 {l : towerBound} (T : (CoreArithmeticNs2748 l).toAffine.Point) : rho T 0 = 0 := by
  simp [rho, AbelianHeightsNs160.abelian_heights_eq_zero_lem_14]

theorem abelian_heights_eq_zero_lem_150 {l : towerBound} (T : (CoreArithmeticNs2748 l).toAffine.Point) (h : wittSubspaceDef_1026 T ≠ 0) : rho T 1 = 1 := by
  simp [rho, h]

theorem abelian_heights_eq_zero_lem_198 {l : towerBound} (T : (CoreArithmeticNs2748 l).toAffine.Point) (j : ℕ) (h : j • T = 0) :
    rho T j = 0 := by
  simp [rho, h, AbelianHeightsNs160.abelian_heights_eq_zero_lem_14]

theorem abelian_heights_ne_zero_lem_160 [CharZero towerBound] (l : towerBound) (hl : l ≠ 0) (val_fld_1682 : l ≠ 1) (S T : (CoreArithmeticNs2748 l).toAffine.Point)
    (hT : T ≠ 0) (h_step_hyp_16180 : wittSubspaceDef_1026 T ≠ 0) (hS : S ≠ 0 → wittSubspaceDef_1026 S ≠ 0) (coeff_ne_zero_of_val_lem : wittSubspaceDef_1026 S * wittSubspaceDef_1026 T ≠ l) :
    (S + T ≠ 0 → wittSubspaceDef_1026 (S + T) ≠ 0) ∧
      wittSubspaceDef_1026 T * (wittSubspaceDef_1026 (S + T))⁻¹ + wittSubspaceDef_1026 T * (wittSubspaceDef_1026 (S - T))⁻¹ =
        convex_measure_le_of_log_lem_6 (l * (wittSubspaceDef_1026 T)⁻¹ ^ 2) (polynomial_rings_le_lem_2 l * (wittSubspaceDef_1026 T)⁻¹) (wittSubspaceDef_1026 T * (wittSubspaceDef_1026 S)⁻¹) := by
  by_cases hS0 : S = 0
  · subst hS0
    simp only [zero_add, zero_sub, AbelianHeightsNs160.abs_eq_zero_lem_6, AbelianHeightsNs160.abelian_heights_eq_zero_lem_14, inv_zero, mul_zero]
    refine ⟨fun _ => h_step_hyp_16180, ?_⟩
    rw [mul_inv_cancel₀ h_step_hyp_16180]
    unfold convex_measure_le_of_log_lem_6
    norm_num
  · have hxS := hS hS0
    obtain ⟨h1, -, hp⟩ := abs_eq_lem_714 towerBound l hl val_fld_1682 S T hS0 hT coeff_ne_zero_of_val_lem
    refine ⟨h1, ?_⟩
    have hne' : wittSubspaceDef_1026 S * wittSubspaceDef_1026 T - l ≠ 0 := sub_ne_zero.mpr coeff_ne_zero_of_val_lem
    have hc : (wittSubspaceDef_1026 S * wittSubspaceDef_1026 T - l) ^ 2 ≠ 0 := pow_ne_zero 2 hne'
    have hsum : (wittSubspaceDef_1026 S * wittSubspaceDef_1026 T - l) ^ 2 * ((wittSubspaceDef_1026 (S + T))⁻¹ + (wittSubspaceDef_1026 (S - T))⁻¹) =
        2 * (wittSubspaceDef_1026 S + wittSubspaceDef_1026 T) * (wittSubspaceDef_1026 S * wittSubspaceDef_1026 T + l) + 4 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 S * wittSubspaceDef_1026 T := by
      have h := congrArg (fun p => Polynomial.coeff p 1) hp
      rw [AbelianHeightsNs160.convexMeasureDef_116] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_C] at h
      norm_num at h
      first | linear_combination h | linear_combination -h
    have hr : (wittSubspaceDef_1026 (S + T))⁻¹ + (wittSubspaceDef_1026 (S - T))⁻¹ =
        (2 * (wittSubspaceDef_1026 S + wittSubspaceDef_1026 T) * (wittSubspaceDef_1026 S * wittSubspaceDef_1026 T + l) + 4 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 S * wittSubspaceDef_1026 T) /
          (wittSubspaceDef_1026 S * wittSubspaceDef_1026 T - l) ^ 2 := by
      rw [eq_div_iff hc]; linear_combination hsum
    rw [← mul_add, hr]
    have key : 1 - l * (wittSubspaceDef_1026 T)⁻¹ ^ 2 * (wittSubspaceDef_1026 T * (wittSubspaceDef_1026 S)⁻¹) = (wittSubspaceDef_1026 S * wittSubspaceDef_1026 T - l) / (wittSubspaceDef_1026 S * wittSubspaceDef_1026 T) := by
      field_simp
      try ring
    unfold convex_measure_le_of_log_lem_6
    rw [key]
    field_simp
    try ring

end

end AbelianHeightsNs446.C.AbelianHeightsNs342
