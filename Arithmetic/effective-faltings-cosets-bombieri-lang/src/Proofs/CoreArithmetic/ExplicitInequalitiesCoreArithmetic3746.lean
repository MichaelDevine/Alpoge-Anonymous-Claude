module
public import Proofs.LinearRecurrence.ExplicitInequalitiesCoreArithmeticNs2778
public import Proofs.LinearRecurrence.ExplicitInequalitiesPrimeSeparableIff
public import Proofs.LinearRecurrence.ExplicitInequalitiesSeparableCoeffNat
public import Proofs.LinearRecurrence.ExplicitInequalitiesLinearRecurrenceNs52
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart13

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

theorem core_arithmetic_prop_lem_3746 (hF : CoreArithmeticNs2134) (hB : CoreArithmeticNs1272) (hS : IsLinearRecurrenceEqPred138) {T : ℕ → ℕ → ℕ}
    (hT : IsCoreArithmeticLePred368 T) : IsSeparableCoeffNatDegLePred14 (linearRecurrenceDef_200 T) (linearRecurrenceDef_86 T) := by
  intro f H k hsep hr hH hk X
  have hA := hT (3 * f.natDegree + 1) 3 (by omega)
  have h4 : 1 / (((3 : ℕ) : ℝ) + 1) = (1 / 4 : ℝ) := by norm_num
  rw [h4] at hA
  exact hF linearRecurrenceDef_198 coreArithmeticDef_2482 hB hS f H k _ hsep hr hH hk hA X

theorem computable_eq_lem_348 (hF : CoreArithmeticNs2502) (hM : CoreArithmeticNs3476)
    {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => coreArithmeticDef_736 T x.1 x.2.1 x.2.2) ∧ Computable₂ (linearRecurrenceDef_112 T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => linearRecurrenceDef_200 T x.1 x.2.1 x.2.2) ∧ Computable (linearRecurrenceDef_86 T) :=
  ⟨(computable_eq_lem_1226 hT).1, (hM T hT).1, hF T hT, (hM T hT).2⟩

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
