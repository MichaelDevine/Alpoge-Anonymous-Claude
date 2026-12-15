module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic3746
public import Proofs.LinearRecurrence.LinearRecurrenceNs154LinearRecurrenceEq
public import Proofs.CoreArithmetic.ExplicitInequalitiesLogLe1168
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticLePart6
public import Proofs.CoreArithmetic.ExplicitInequalitiesLogLe1456
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticLePart10
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic2198Part2
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic1434
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart4
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoeffNormAbs
public import Proofs.CoreArithmetic.ExplicitInequalitiesMvpolyPolyEq
public import Proofs.CombinatoricsGraph.ExplicitInequalitiesCoeffAbsLe
public import Proofs.CoreArithmetic.ExplicitInequalitiesLogEq80
public import Proofs.CombinatoricsGraph.ExplicitInequalitiesMvpolyPolySuppPart2
public import Proofs.CombinatoricsGraph.ExplicitInequalitiesCombinatoricsGraphEq
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticLePart7
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart15
public import Proofs.LinearRecurrence.ExplicitInequalitiesDerivNatDeg
public import Proofs.MatrixLinear.ExplicitInequalitiesAbsLeCoeff
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoeffAbsLe
public import Proofs.CoreArithmetic.ExplicitInequalitiesProdLe164
public import Proofs.CombinatoricsGraph.ExplicitInequalitiesCombinatoricsGraphLePart3
public import Proofs.CoreArithmetic.ExplicitInequalitiesSumLe1274
public import Proofs.CoreArithmetic.ExplicitInequalitiesAbsLe1052
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticLePart8
public import Proofs.CombinatoricsGraph.ExplicitInequalitiesCoeffNatDeg
public import Proofs.CombinatoricsGraph.ExplicitInequalitiesCardSumLe
public import Proofs.CoreArithmetic.ExplicitInequalitiesLinearRecurrenceEqPart2
public import Proofs.CoreArithmetic.ExplicitInequalitiesLinearRecurrenceEqPart3
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart12
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart3

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

variable {T : ℕ → ℕ → ℕ}

theorem linear_recurrence_eq_lem_960 (hT : IsCoreArithmeticLePred368 T) : IsCoprimeSeparableCoeffNeZeroPred10 (coreArithmeticDef_736 T) :=
  core_arithmetic_prop_lem_2198 core_arithmetic_eq_lem_4072 core_arithmetic_ne_zero_lem_602 log_le_lem_1456 T hT

theorem linear_recurrence_eq_lem_384 (hT : IsCoreArithmeticLePred368 T) : IsCoprimeSeparableCoeffNeZeroPred (linearRecurrenceDef_112 T) :=
  core_arithmetic_prop_lem_1434 core_arithmetic_eq_lem_4072 core_arithmetic_ne_zero_lem_602 core_arithmetic_le_lem_1902 T hT

theorem linear_recurrence_eq_lem_62 (hT : IsCoreArithmeticLePred368 T) : IsSeparableCoeffNatDegLePred14 (linearRecurrenceDef_200 T) (linearRecurrenceDef_86 T) :=
  core_arithmetic_prop_lem_3746 nat_deg_eq_lem_194
    (core_arithmetic_eq_lem_15480 (core_arithmetic_ne_zero_lem_94 inj_eq_lem_372) (combinatorics_graph_eq_lem_5940 combinatorics_graph_eq_lem_344 core_arithmetic_eq_lem_17834)
      combinatorics_graph_eq_lem_5698)
    (combinatorics_graph_prop_lem_1060 (combinatorics_graph_eq_lem_5572 core_arithmetic_ne_zero_lem_202 card_eq_lem_152) (combinatorics_graph_eq_lem_6078 core_arithmetic_ne_zero_lem_24)
      (abs_sum_le_lem_154 combinatorics_graph_eq_lem_2204) combinatorics_graph_eq_lem_2204
      (core_arithmetic_le_lem_1140 (core_arithmetic_prop_lem_3768 card_eq_lem_320 (core_arithmetic_eq_lem_8602 linear_recurrence_eq_lem_818 matrix_linear_eq_lem_4096)
        combinatorics_graph_eq_lem_5956 combinatorics_graph_lt_lem_744) combinatorics_graph_eq_lem_3736)
      (combinatorics_graph_eq_lem_5770 combinatorics_graph_eq_lem_3736) (core_arithmetic_eq_lem_1492 core_arithmetic_lt_lem_736) core_arithmetic_lt_lem_736) hT

theorem prime_separable_nat_deg_le_lem : IsPrimeSeparableIffPred := core_arithmetic_eq_lem_23520

theorem prime_abs_prop_of_separable_nat_deg_lem_6 (hT : IsCoreArithmeticLePred368 T) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) (hl : IsPrimeExistsPred162 f) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite := by
  have hA := hT (3 * f.natDegree + 1) 3 (by omega)
  have h4 : 1 / (((3 : ℕ) : ℝ) + 1) = (1 / 4 : ℝ) := by norm_num
  rw [h4] at hA
  exact prime_abs_prop_of_separable_nat_deg_lem hsep hr hl hA

theorem computable_eq_lem_962 (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => coreArithmeticDef_736 T x.1 x.2.1 x.2.2) ∧ Computable₂ (linearRecurrenceDef_112 T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => linearRecurrenceDef_200 T x.1 x.2.1 x.2.2) ∧ Computable (linearRecurrenceDef_86 T) :=
  computable_eq_lem_348 (core_arithmetic_prop_lem_754 core_arithmetic_eq_lem_20636 core_arithmetic_eq_lem_5540)
    core_arithmetic_eq_lem_22090 hT

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
