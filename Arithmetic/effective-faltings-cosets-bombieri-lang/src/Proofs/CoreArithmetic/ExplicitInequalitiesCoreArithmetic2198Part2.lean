module
public import Proofs.LinearRecurrence.ExplicitInequalitiesCoreArithmeticNs2778

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

theorem core_arithmetic_prop_lem_2198 (hE : CoreArithmeticNs2778) (hL : CoreArithmeticNs732) (hP : IsLogExpLePred) :
    IsLinearRecurrenceEqPred212 := by
  intro T hT f hsep H n hH a b hab coeff_ne_zero_of_val_lem
  have h_integral_hyp_2 : (0 : ℝ) ≤ (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 f a b).natAbs : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt f.natDegree 1 with hd | hd
  · have hK : (1 : ℝ) ≤ (coreArithmeticDef_736 T f.natDegree H n : ℝ) := by
      unfold coreArithmeticDef_736
      exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
    calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1))
        ≤ (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 f a b).natAbs : ℝ) := hL f hd n a b coeff_ne_zero_of_val_lem
      _ ≤ (coreArithmeticDef_736 T f.natDegree H n : ℝ) *
            (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 f a b).natAbs : ℝ) := le_mul_of_one_le_left h_integral_hyp_2 hK
  · calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1))
        ≤ Real.exp (((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * T (f.natDegree + 1) n * (1 + Real.log H)) *
            (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 f a b).natAbs : ℝ) := hE T hT f hsep hd H n hH a b hab coeff_ne_zero_of_val_lem
      _ ≤ (coreArithmeticDef_736 T f.natDegree H n : ℝ) *
            (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 f a b).natAbs : ℝ) :=
        mul_le_mul_of_nonneg_right (hP f.natDegree H (T (f.natDegree + 1) n) n) h_integral_hyp_2

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
