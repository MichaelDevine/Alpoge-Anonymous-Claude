module
public import Proofs.MatrixLinear.CoreArithmeticNs172CombinatoricsGraphNs372
public import Proofs.CoreArithmetic.CoreArithmeticNs172CoreArithmeticEqPart2
public import Proofs.AbelianHeights.CoreArithmeticNs172AbelianHeights82
public import Proofs.CoreArithmetic.CoreArithmeticNs172CoreArithmetic1850
public import Proofs.CoreArithmetic.CoreArithmeticNs172CoreArithmetic576
public import Proofs.CoreArithmetic.CoreArithmeticNs172CoreArithmeticEq

@[expose] public section

namespace Corollaries.CoreArithmeticNs172

theorem core_arithmetic_prop_lem_714 (hS : IsMvpolyPolySumExistsPred4) (matrix_eq_zero_lem_168 : IsAbelianHeightsIffPred10) (hL : IsAbelianHeightsEqPred250) :
    IsPrimeZmodEqPred10 ∧ IsPrimeZmodEqPred4 ∧ IsPrimeZmodExistsPred2 ∧ IsPrimeZmodNeZeroPred2 ∧ IsPrimeZmodEqPred12 ∧
      IsPrimeZmodExistsPred22 ∧ IsPrimeZmodExistsPred10 :=
  ⟨abelian_heights_eq_lem_1548, abelian_heights_eq_lem_1520, core_arithmetic_lt_lem_806, core_arithmetic_lt_lem_16, core_arithmetic_eq_lem_18920 hL,
    core_arithmetic_eq_lem_23338 hS matrix_eq_zero_lem_168, core_arithmetic_lt_lem_428⟩

end Corollaries.CoreArithmeticNs172
