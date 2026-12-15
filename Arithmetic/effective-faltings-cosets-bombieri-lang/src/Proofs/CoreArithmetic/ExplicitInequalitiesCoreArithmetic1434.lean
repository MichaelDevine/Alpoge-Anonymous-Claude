module
public import Proofs.LinearRecurrence.ExplicitInequalitiesCoreArithmeticNs2778

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

theorem core_arithmetic_prop_lem_1434 (hE : CoreArithmeticNs2778) (hL : CoreArithmeticNs732) (hM : CoreArithmeticNs3252) :
    IsLinearRecurrenceEqPred144 := by
  intro T hT q n f hsep hq H h_step_hyp_49376 hH a b hab coeff_ne_zero_of_val_lem
  subst hq
  have h_integral_hyp_2 : (0 : ℝ) ≤ (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 f a b).natAbs : ℝ) := Nat.cast_nonneg _
  unfold linearRecurrenceDef_112
  rcases le_or_gt f.natDegree 1 with hd | hd
  · have matrix_linear_le_lem_796 : (1 : ℝ) ≤ (H : ℝ) ^ (3 * f.natDegree * T (f.natDegree + 1) n) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ H))
    calc _ ≤ (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 f a b).natAbs : ℝ) := hL f hd n a b coeff_ne_zero_of_val_lem
      _ = 1 * (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 f a b).natAbs : ℝ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right matrix_linear_le_lem_796 h_integral_hyp_2
  · calc _ ≤ _ := hE T hT f hsep hd H n hH a b hab coeff_ne_zero_of_val_lem
      _ ≤ _ := mul_le_mul_of_nonneg_right (hM f.natDegree H (T (f.natDegree + 1) n) n h_step_hyp_49376) h_integral_hyp_2

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
