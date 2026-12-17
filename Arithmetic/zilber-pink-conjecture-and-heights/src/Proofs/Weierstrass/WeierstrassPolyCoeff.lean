import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassNumberFieldValuation
import Proofs.Weierstrass.WeierstrassPolyEvalEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace aux_sym_8266.C.AuxNs4196

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {aux_sym_1797 : Type} [Field aux_sym_1797] [DecidableEq aux_sym_1797]

def aux_sym_3201 (e w r : aux_sym_1797) : aux_sym_1797 := (2 * (1 + e * r) * (r + 1) + 4 * w * r) / (1 - e * r) ^ 2

def aux_sym_7793 {l : aux_sym_1797} (T : (aux_sym_7379 l).toAffine.Point) (j : ℕ) : aux_sym_1797 := aux_sym_10735 T * (aux_sym_10735 (j • T))⁻¹

theorem aux_lem_32596 {l : aux_sym_1797} (T : (aux_sym_7379 l).toAffine.Point) : aux_sym_7793 T 0 = 0 := by
  simp [aux_sym_7793, WeierstrassPolyNs3.aux_eq_zero_lem_164]

theorem aux_eq_lem_9635 {l : aux_sym_1797} (T : (aux_sym_7379 l).toAffine.Point) (h : aux_sym_10735 T ≠ 0) : aux_sym_7793 T 1 = 1 := by
  simp [aux_sym_7793, h]

theorem aux_eq_zero_lem_1763 {l : aux_sym_1797} (T : (aux_sym_7379 l).toAffine.Point) (j : ℕ) (h : j • T = 0) :
    aux_sym_7793 T j = 0 := by
  simp [aux_sym_7793, h, WeierstrassPolyNs3.aux_eq_zero_lem_164]

theorem aux_ne_zero_lem_492 [CharZero aux_sym_1797] (l : aux_sym_1797) (hl : l ≠ 0) (aux_sym_2961 : l ≠ 1) (S T : (aux_sym_7379 l).toAffine.Point)
    (hT : T ≠ 0) (h_step_14262 : aux_sym_10735 T ≠ 0) (hS : S ≠ 0 → aux_sym_10735 S ≠ 0) (aux_sym_8036 : aux_sym_10735 S * aux_sym_10735 T ≠ l) :
    (S + T ≠ 0 → aux_sym_10735 (S + T) ≠ 0) ∧
      aux_sym_10735 T * (aux_sym_10735 (S + T))⁻¹ + aux_sym_10735 T * (aux_sym_10735 (S - T))⁻¹ =
        aux_sym_3201 (l * (aux_sym_10735 T)⁻¹ ^ 2) (aux_decl_67 l * (aux_sym_10735 T)⁻¹) (aux_sym_10735 T * (aux_sym_10735 S)⁻¹) := by
  by_cases hS0 : S = 0
  · subst hS0
    simp only [zero_add, zero_sub, WeierstrassPolyNs3.aux_eq_lem_720, WeierstrassPolyNs3.aux_eq_zero_lem_164, inv_zero, mul_zero]
    refine ⟨fun _ => h_step_14262, ?_⟩
    rw [mul_inv_cancel₀ h_step_14262]
    unfold aux_sym_3201
    norm_num
  · have hxS := hS hS0
    obtain ⟨h1, -, hp⟩ := aux_lem_15384 aux_sym_1797 l hl aux_sym_2961 S T hS0 hT aux_sym_8036
    refine ⟨h1, ?_⟩
    have hne' : aux_sym_10735 S * aux_sym_10735 T - l ≠ 0 := sub_ne_zero.mpr aux_sym_8036
    have hc : (aux_sym_10735 S * aux_sym_10735 T - l) ^ 2 ≠ 0 := pow_ne_zero 2 hne'
    have hsum : (aux_sym_10735 S * aux_sym_10735 T - l) ^ 2 * ((aux_sym_10735 (S + T))⁻¹ + (aux_sym_10735 (S - T))⁻¹) =
        2 * (aux_sym_10735 S + aux_sym_10735 T) * (aux_sym_10735 S * aux_sym_10735 T + l) + 4 * aux_decl_67 l * aux_sym_10735 S * aux_sym_10735 T := by
      have h := congrArg (fun p => Polynomial.coeff p 1) hp
      rw [WeierstrassPolyNs3.aux_sym_1413] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_C] at h
      norm_num at h
      first | linear_combination h | linear_combination -h
    have hr : (aux_sym_10735 (S + T))⁻¹ + (aux_sym_10735 (S - T))⁻¹ =
        (2 * (aux_sym_10735 S + aux_sym_10735 T) * (aux_sym_10735 S * aux_sym_10735 T + l) + 4 * aux_decl_67 l * aux_sym_10735 S * aux_sym_10735 T) /
          (aux_sym_10735 S * aux_sym_10735 T - l) ^ 2 := by
      rw [eq_div_iff hc]; linear_combination hsum
    rw [← mul_add, hr]
    have key : 1 - l * (aux_sym_10735 T)⁻¹ ^ 2 * (aux_sym_10735 T * (aux_sym_10735 S)⁻¹) = (aux_sym_10735 S * aux_sym_10735 T - l) / (aux_sym_10735 S * aux_sym_10735 T) := by
      field_simp
      try ring
    unfold aux_sym_3201
    rw [key]
    field_simp
    try ring

end

end aux_sym_8266.C.AuxNs4196
