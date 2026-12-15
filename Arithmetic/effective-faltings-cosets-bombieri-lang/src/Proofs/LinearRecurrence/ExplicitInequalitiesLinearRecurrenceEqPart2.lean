import Proofs.LinearRecurrence.ExplicitInequalitiesLinearRecurrenceEqPart3
import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic706

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

theorem linear_recurrence_eq_lem_332 : IsCoprimeSeparableCoeffNeZeroPred10 (coreArithmeticDef_736 coreArithmeticDef_2278) :=
  linear_recurrence_eq_lem_960 core_arithmetic_eq_lem_15192

theorem linear_recurrence_eq_lem_394 : IsCoprimeSeparableCoeffNeZeroPred (linearRecurrenceDef_112 coreArithmeticDef_2278) :=
  linear_recurrence_eq_lem_384 core_arithmetic_eq_lem_15192

theorem prime_separable_nat_deg_le_lem_2 : IsSeparableCoeffNatDegLePred14 (linearRecurrenceDef_200 coreArithmeticDef_2278) (linearRecurrenceDef_86 coreArithmeticDef_2278) :=
  linear_recurrence_eq_lem_62 core_arithmetic_eq_lem_15192

theorem prime_abs_prop_of_separable_nat_deg_lem_2 {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable)
    (hr : 1 ≤ f.natDegree) (hl : IsPrimeExistsPred162 f) : {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  prime_abs_prop_of_separable_nat_deg_lem_6 core_arithmetic_eq_lem_15192 hsep hr hl

theorem computable_eq_lem_88 :
    Computable (fun x : ℕ × ℕ × ℕ => coreArithmeticDef_736 coreArithmeticDef_2278 x.1 x.2.1 x.2.2) ∧
      Computable₂ (linearRecurrenceDef_112 coreArithmeticDef_2278) ∧
      Computable (fun x : ℕ × ℕ × ℕ => linearRecurrenceDef_200 coreArithmeticDef_2278 x.1 x.2.1 x.2.2) ∧
      Computable (linearRecurrenceDef_86 coreArithmeticDef_2278) :=
  computable_eq_lem_962 computable_eq_lem_884

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
