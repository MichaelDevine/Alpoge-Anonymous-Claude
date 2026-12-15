import Proofs.CoreArithmetic.CoreArithmeticNs1172CoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs1546AbelianHeightsLe
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart82
import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart6
import Proofs.LinearRecurrence.CorollariesLinearRecurrenceLe
import Proofs.LinearRecurrence.CorollariesCombinatoricsGraphLe
import Proofs.LinearRecurrence.CorollariesCoprimeSeparableCoeffPart3

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2418

open AbcStatement Corollaries CoreArithmeticNs1314

theorem core_arithmetic_eq_lem_23314 : IsCoprimeSeparableCoeffNeZeroPred coreArithmeticDef_2044 := fun f hf H n h2 hH =>
  LinearRecurrenceNs154.ExplicitInequalities.linear_recurrence_eq_lem_394 _ n f hf rfl H h2 hH

theorem core_arithmetic_le_lem_1828 {M : ℕ → ℕ → ℕ} (hM : IsCoprimeSeparableCoeffNeZeroPred M) : IsCoprimeSeparableCoeffNeZeroPred6 (M 3 15) := by
  intro f hf h3 H h2 hH a b hab coeff_ne_zero_of_val_lem
  have h_ne_zero_hyp_280 : 0 ≤ H := zero_le_two.trans h2
  have h := hM f hf ⌊H⌋₊ 15 (Nat.le_floor (by exact_mod_cast h2)) (fun i => by
    rw [Int.natCast_floor_eq_floor h_ne_zero_hyp_280, Int.le_floor, Int.cast_abs]
    exact hH i) a b hab coeff_ne_zero_of_val_lem
  rw [h3, show (((3 : ℕ) : ℝ) - 1 - 1 / (((15 : ℕ) : ℝ) + 1)) = 3 - 1 - 1 / 16 by norm_num] at h
  rw [Real.rpow_natCast]
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le h_ne_zero_hyp_280) _)
    (Nat.cast_nonneg _))

theorem inf_place_exp_prod_le_lem :
    IsAbelianHeightsNeZeroPred26 (abelianHeightsDef_788 (ExplicitConstantsForm.integerConstant 49)
      (CoreArithmeticNs242.coreArithmeticDef_386 ExplicitConstantsForm.coreArithmeticDef_1928)) :=
  core_arithmetic_eq_lem_13376 _ _ CoreArithmeticNs1172.core_arithmetic_eq_lem_15550 (CoreArithmeticNs242.core_arithmetic_eq_lem_13222 ExplicitConstantsForm.core_arithmetic_eq_lem_9692)

theorem core_arithmetic_prop_lem_1294 :
    IsLogSumNeZeroPred2 (abelianHeightsDef_524 (ExplicitConstantsForm.integerConstant 49)
      (CoreArithmeticNs242.coreArithmeticDef_1998 ExplicitConstantsForm.coreArithmeticDef_1928 1 3)) :=
  core_arithmetic_eq_lem_14080 _ _ CoreArithmeticNs1172.core_arithmetic_eq_lem_15550
    (CoreArithmeticNs242.core_arithmetic_prop_lem_430 ExplicitConstantsForm.core_arithmetic_eq_lem_9692 1 3 le_rfl)

theorem core_arithmetic_prop_lem_3912 :
    IsPrimeExistsPred146 (abelianHeightsDef_630 (ExplicitConstantsForm.integerConstant 49) (coreArithmeticDef_2044 3 15)) :=
  core_arithmetic_eq_lem_25216 _ _ CoreArithmeticNs1172.core_arithmetic_eq_lem_15550 (core_arithmetic_le_lem_1828 core_arithmetic_eq_lem_23314)

theorem core_arithmetic_prop_lem_1554 :
    IsCoreArithmeticIffPred26 (max (AbelianHeightsNs156.linearRecurrenceDef_162 CoreArithmeticNs1546.coreArithmeticDef_2544 2) 2) :=
  core_arithmetic_le_lem_1812 _ CoreArithmeticNs1546.core_arithmetic_eq_lem_10046

theorem core_arithmetic_prop_lem_2714 :
    IsCoreArithmeticIffPred44 (max (AbelianHeightsNs156.linearRecurrenceDef_162 CoreArithmeticNs1546.coreArithmeticDef_2544 2) 2) :=
  core_arithmetic_eq_lem_25552 _ CoreArithmeticNs1546.core_arithmetic_eq_lem_10046

theorem core_arithmetic_prop_lem_3292 :
    IsFinrankNeZeroPred4 (artinGaloisDef_1456 ExplicitConstantsForm.coreArithmeticDef_1928 PolynomialRingsNs518.ExplicitInequalities.coreArithmeticDef_1570
      (sumDef_58 abelianHeightsDef_456)) :=
  core_arithmetic_eq_lem_10336 _ _ ExplicitConstantsForm.core_arithmetic_eq_lem_9692 PolynomialRingsNs518.ExplicitInequalities.core_arithmetic_eq_lem_23436

theorem core_arithmetic_prop_lem_2500 :
    IsFinrankEqZeroPred2 (artinGaloisDef_1456 ExplicitConstantsForm.coreArithmeticDef_1928 PolynomialRingsNs518.ExplicitInequalities.coreArithmeticDef_1570
      (sumDef_58 abelianHeightsDef_456)) :=
  core_arithmetic_eq_lem_10972 _ _ ExplicitConstantsForm.core_arithmetic_eq_lem_9692 PolynomialRingsNs518.ExplicitInequalities.core_arithmetic_eq_lem_23436

theorem core_arithmetic_eq_lem_5740 :
    IsPrimeSeparableCardExistsPred (linearRecurrenceDef_134 coreArithmeticDef_2324) fun d H => d * linearRecurrenceDef_58 d H :=
  core_arithmetic_eq_lem_7482 _ core_arithmetic_prop_lem_258 ArtinGaloisNs2296.core_arithmetic_eq_lem_24208

theorem core_arithmetic_prop_lem_1670 :
    IsLinearRecurrenceLePred28 (linearRecurrenceDef_16 coreArithmeticDef_2044) (linearRecurrenceDef_222 coreArithmeticDef_2044) :=
  linear_recurrence_prop_lem_16 core_arithmetic_eq_lem_23314

theorem core_arithmetic_eq_lem_9786 : IsCoprimeSeparableCoeffNeZeroPred4 (linearRecurrenceDef_66 coreArithmeticDef_2044) :=
  linear_recurrence_prop_lem_176 core_arithmetic_eq_lem_23314

theorem core_arithmetic_eq_lem_15344 : IsCoprimeSeparableCoeffNeZeroPred8 (IsAbsNeZeroPred44 coreArithmeticDef_2044) :=
  linear_recurrence_prop_lem_142 core_arithmetic_eq_lem_23314

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2418
