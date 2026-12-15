import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.V.CoreArithmeticNs3510

variable {towerBound : Type} [Field towerBound] (d e : Derivation ℤ (RatFunc towerBound) (RatFunc towerBound))

theorem core_arithmetic_eq_zero_lem_348 (D : Derivation ℤ (RatFunc towerBound) (RatFunc towerBound)) : D (2 : RatFunc towerBound) = 0 := by
  have h := D.map_natCast 2
  rwa [Nat.cast_ofNat] at h

theorem core_arithmetic_eq_zero_lem_510 (D : Derivation ℤ (RatFunc towerBound) (RatFunc towerBound)) : D (3 : RatFunc towerBound) = 0 := by
  have h := D.map_natCast 3
  rwa [Nat.cast_ofNat] at h

theorem zmod_eq_lem_808 (coeff_sum_mem_lem_80 matrixLinearDef_284 combinatorics_graph_mem_lem_360 X F PolynomialRingsNs1186 : RatFunc towerBound) (h_eq_hyp_4166 : d F = PolynomialRingsNs1186) (h_diff_hyp_96 : d coeff_sum_mem_lem_80 = 0) (hdr : d matrixLinearDef_284 = 0)
    (hdn : d combinatorics_graph_mem_lem_360 = 0) (hV2 : F * d X ^ 2 = combinatorics_graph_mem_lem_360 * (X ^ 3 - 3 * coeff_sum_mem_lem_80 * X + 2 * matrixLinearDef_284)) (hX1 : d X ≠ 0) :
    PolynomialRingsNs1186 * d X + 2 * F * d (d X) = 3 * combinatorics_graph_mem_lem_360 * (X ^ 2 - coeff_sum_mem_lem_80) := by
  have h := congrArg d hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, core_arithmetic_eq_zero_lem_348, core_arithmetic_eq_zero_lem_510, smul_eq_mul,
    nsmul_eq_mul, h_eq_hyp_4166, h_diff_hyp_96, hdr, hdn] at h
  apply mul_left_cancel₀ hX1
  linear_combination h

theorem core_arithmetic_prop_lem_2390 (x logHeightFinrankDef_2 absDef_232 coeff_sum_mem_lem_80 matrixLinearDef_284 combinatorics_graph_mem_lem_360 absSumDef_22 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 MatrixLinearNs596 X F PolynomialRingsNs1186 : RatFunc towerBound)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d logHeightFinrankDef_2 = 0) (h_le_hyp_4608 : e logHeightFinrankDef_2 = 1)
    (h_diff_hyp_96 : d coeff_sum_mem_lem_80 = 0) (heq : e coeff_sum_mem_lem_80 = 2 * coeff_sum_mem_lem_80 * linear_recurrence_eq_lem_486 - 2 * matrixLinearDef_284 * linear_recurrence_eq_lem_500)
    (hdr : d matrixLinearDef_284 = 0) (matrix_linear_eq_lem_4016 : e matrixLinearDef_284 = 3 * matrixLinearDef_284 * linear_recurrence_eq_lem_486 - 3 * coeff_sum_mem_lem_80 ^ 2 * linear_recurrence_eq_lem_500)
    (hdn : d combinatorics_graph_mem_lem_360 = 0) (abs_exists_lem_488 : e combinatorics_graph_mem_lem_360 = 0) (hda : d absSumDef_22 = 0) (h_step_hyp_43004 : d linear_recurrence_eq_lem_486 = 0) (h_step_hyp_31786 : d linear_recurrence_eq_lem_500 = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - logHeightFinrankDef_2)) (val_fld_1424 : PolynomialRingsNs1186 = 3 * x ^ 2 - 2 * (1 + logHeightFinrankDef_2) * x + logHeightFinrankDef_2)
    (hV1 : X = x + absDef_232 - (PolynomialRingsNs1186 * MatrixLinearNs596 + 2 * F * d MatrixLinearNs596))
    (hV2 : F * d X ^ 2 = combinatorics_graph_mem_lem_360 * (X ^ 3 - 3 * coeff_sum_mem_lem_80 * X + 2 * matrixLinearDef_284))
    (hX1 : d X ≠ 0) (hF0 : F ≠ 0) (ha : 2 * absSumDef_22 * logHeightFinrankDef_2 * (logHeightFinrankDef_2 - 1) = 1) :
    PolynomialRingsNs1186 * ((e X - (linear_recurrence_eq_lem_500 * X ^ 2 + linear_recurrence_eq_lem_486 * X - 2 * coeff_sum_mem_lem_80 * linear_recurrence_eq_lem_500) + 2 * absSumDef_22 * x * (x - 1) * d X -
               linear_recurrence_eq_lem_500 * F * MatrixLinearNs596 * d X) / (d X * F)) +
      2 * F * d ((e X - (linear_recurrence_eq_lem_500 * X ^ 2 + linear_recurrence_eq_lem_486 * X - 2 * coeff_sum_mem_lem_80 * linear_recurrence_eq_lem_500) + 2 * absSumDef_22 * x * (x - 1) * d X -
          linear_recurrence_eq_lem_500 * F * MatrixLinearNs596 * d X) / (d X * F)) =
      (linear_recurrence_eq_lem_486 - linear_recurrence_eq_lem_500 * absDef_232 - 2 * absSumDef_22 * logHeightFinrankDef_2) + (2 * absSumDef_22 - linear_recurrence_eq_lem_500) * x := by
  have h_eq_hyp_4166 : d F = PolynomialRingsNs1186 := by
    rw [hF, val_fld_1424]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, h_le_hyp_4608]
    ring
  have val_fld_5182 := zmod_eq_lem_808 d coeff_sum_mem_lem_80 matrixLinearDef_284 combinatorics_graph_mem_lem_360 X F PolynomialRingsNs1186 h_eq_hyp_4166 h_diff_hyp_96 hdr hdn hV2 hX1
  have matrix_linear_eq_lem_6442 := congrArg e hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, core_arithmetic_eq_zero_lem_348, core_arithmetic_eq_zero_lem_510, smul_eq_mul,
    nsmul_eq_mul, heF, heq, matrix_linear_eq_lem_4016, abs_exists_lem_488, ← hcomm X] at matrix_linear_eq_lem_6442
  obtain ⟨z, h_step_hyp_5108⟩ : ∃ z, z = (e X - (linear_recurrence_eq_lem_500 * X ^ 2 + linear_recurrence_eq_lem_486 * X - 2 * coeff_sum_mem_lem_80 * linear_recurrence_eq_lem_500) + 2 * absSumDef_22 * x * (x - 1) * d X -
      linear_recurrence_eq_lem_500 * F * MatrixLinearNs596 * d X) / (d X * F) := ⟨_, rfl⟩
  rw [← h_step_hyp_5108]
  have hz : z * (d X * F) = e X - (linear_recurrence_eq_lem_500 * X ^ 2 + linear_recurrence_eq_lem_486 * X - 2 * coeff_sum_mem_lem_80 * linear_recurrence_eq_lem_500) + 2 * absSumDef_22 * x * (x - 1) * d X -
      linear_recurrence_eq_lem_500 * F * MatrixLinearNs596 * d X := by
    rw [h_step_hyp_5108]; exact div_mul_cancel₀ _ (mul_ne_zero hX1 hF0)
  have h_norm_lt_hyp_44 := congrArg d hz
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, core_arithmetic_eq_zero_lem_348, core_arithmetic_eq_zero_lem_510, smul_eq_mul,
    nsmul_eq_mul, Derivation.map_one_eq_zero, h_eq_hyp_4166, hdx, h_diff_hyp_96, hda, h_step_hyp_43004, h_step_hyp_31786] at h_norm_lt_hyp_44
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hX1) hF0)
  linear_combination (norm := skip) (2 * F * d X) * h_norm_lt_hyp_44 +
    (-z * F * d X + 2 * absSumDef_22 * x * (x - 1) * d X - linear_recurrence_eq_lem_500 * F * MatrixLinearNs596 * d X) * val_fld_5182 -
    3 * combinatorics_graph_mem_lem_360 * (X ^ 2 - coeff_sum_mem_lem_80) * hz + matrix_linear_eq_lem_6442 - (3 * linear_recurrence_eq_lem_500 * X + 3 * linear_recurrence_eq_lem_486) * hV2 - linear_recurrence_eq_lem_500 * F * d X ^ 2 * hV1 -
    x * (x - 1) * d X ^ 2 * ha
  subst hF val_fld_1424
  ring1

theorem core_arithmetic_prop_lem_2588 (x logHeightFinrankDef_2 absDef_232 coeff_sum_mem_lem_80 combinatorics_graph_mem_lem_360 absSumDef_22 MatrixLinearNs596 X F PolynomialRingsNs1186 : RatFunc towerBound)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d logHeightFinrankDef_2 = 0) (h_le_hyp_4608 : e logHeightFinrankDef_2 = 1)
    (hdn : d combinatorics_graph_mem_lem_360 = 0) (core_arithmetic_prop_of_abs_lem_6 : d absDef_232 = 0) (hda : d absSumDef_22 = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - logHeightFinrankDef_2)) (val_fld_1424 : PolynomialRingsNs1186 = 3 * x ^ 2 - 2 * (1 + logHeightFinrankDef_2) * x + logHeightFinrankDef_2)
    (hV1 : X = x + absDef_232 - (PolynomialRingsNs1186 * MatrixLinearNs596 + 2 * F * d MatrixLinearNs596))
    (val_fld_5182 : PolynomialRingsNs1186 * d X + 2 * F * d (d X) = 3 * combinatorics_graph_mem_lem_360 * (X ^ 2 - coeff_sum_mem_lem_80))
    (hη : e X = (2 * absSumDef_22 * X ^ 2 + 2 * absSumDef_22 * (absDef_232 + logHeightFinrankDef_2) * X - 2 * coeff_sum_mem_lem_80 * (2 * absSumDef_22)) -
      2 * absSumDef_22 * x * (x - 1) * d X + 2 * absSumDef_22 * F * MatrixLinearNs596 * d X)
    (hn : combinatorics_graph_mem_lem_360 ≠ 0) (ha : 2 * absSumDef_22 * logHeightFinrankDef_2 * (logHeightFinrankDef_2 - 1) = 1) :
    PolynomialRingsNs1186 * (e MatrixLinearNs596 + absSumDef_22 * (d X / combinatorics_graph_mem_lem_360 + (X + 3 * x - 2 - absDef_232) * MatrixLinearNs596 + 2 * x * (x - 1) * d MatrixLinearNs596 - 1)) +
      2 * F * d (e MatrixLinearNs596 + absSumDef_22 * (d X / combinatorics_graph_mem_lem_360 + (X + 3 * x - 2 - absDef_232) * MatrixLinearNs596 + 2 * x * (x - 1) * d MatrixLinearNs596 - 1)) =
      (e absDef_232 - absSumDef_22 * (absDef_232 ^ 2 + 2 * logHeightFinrankDef_2 * absDef_232 + logHeightFinrankDef_2 - coeff_sum_mem_lem_80)) + 0 * x := by
  have h_eq_hyp_4166 : d F = PolynomialRingsNs1186 := by
    rw [hF, val_fld_1424]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, h_le_hyp_4608]
    ring
  have h_step_hyp_14382 : d PolynomialRingsNs1186 = 6 * x - 2 * (1 + logHeightFinrankDef_2) := by
    rw [val_fld_1424]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, core_arithmetic_eq_zero_lem_348, core_arithmetic_eq_zero_lem_510,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hdx, hdl]
    ring
  have h_step_hyp_4010 : e PolynomialRingsNs1186 = -(2 * x - 1) := by
    rw [val_fld_1424]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, core_arithmetic_eq_zero_lem_348, core_arithmetic_eq_zero_lem_510,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hex, h_le_hyp_4608]
    ring
  have h_eq_hyp_4318 := congrArg e hV1
  simp only [Derivation.leibniz, map_add, map_sub, core_arithmetic_eq_zero_lem_348, smul_eq_mul, hex, heF, h_step_hyp_4010,
    ← hcomm MatrixLinearNs596] at h_eq_hyp_4318
  have h_eq_hyp_9398 := congrArg d hV1
  simp only [Derivation.leibniz, map_add, map_sub, core_arithmetic_eq_zero_lem_348, smul_eq_mul, hdx, core_arithmetic_prop_of_abs_lem_6, h_eq_hyp_4166, h_step_hyp_14382] at h_eq_hyp_9398
  have hinv : combinatorics_graph_mem_lem_360 * combinatorics_graph_mem_lem_360⁻¹ = 1 := mul_inv_cancel₀ hn
  have h_step_hyp_588 : PolynomialRingsNs1186 * (d X * combinatorics_graph_mem_lem_360⁻¹) + 2 * F * (d (d X) * combinatorics_graph_mem_lem_360⁻¹) = 3 * (X ^ 2 - coeff_sum_mem_lem_80) := by
    linear_combination combinatorics_graph_mem_lem_360⁻¹ * val_fld_5182 + 3 * (X ^ 2 - coeff_sum_mem_lem_80) * hinv
  simp only [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, map_add, map_sub, core_arithmetic_eq_zero_lem_348,
    core_arithmetic_eq_zero_lem_510, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hda, core_arithmetic_prop_of_abs_lem_6, hdn, mul_zero,
    zero_mul, add_zero]
  generalize hY : d X = Y at h_eq_hyp_9398 h_step_hyp_588 hη ⊢
  subst h_eq_hyp_9398
  subst hV1
  subst hF val_fld_1424
  linear_combination h_eq_hyp_4318 - hη + absSumDef_22 * h_step_hyp_588 - ((2 * x - 1) * MatrixLinearNs596 + 2 * x * (x - 1) * d MatrixLinearNs596) * ha

end AbelianHeightsNs446.V.CoreArithmeticNs3510
