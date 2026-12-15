module

public import Proofs.CoreArithmetic.CorollariesSumSumStructPart2
public import Proofs.MatrixLinear.MatrixLinearNs458SumEqZeroPart2
public import Proofs.MatrixLinear.MatrixEq2948
public import Proofs.CoreArithmetic.LogExpLe

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_1780 : HasSumSumStruct := by
  intro V _ _ _ c₀ c w hw hsum m₁ k hk
  exact MatrixLinearNs458.sum_eq_zero_of_has_sum_lem c₀ c hw hsum m₁ hk

theorem matrix_eq_lem_2026 : MatrixCardStruct16 := by
  intro F _ _ _ f hf t
  exact Matrix.SpecialLinearGroup.matrix_card_abs_le_lem_6 f hf t

theorem core_arithmetic_eq_lem_23852 : IsLogExpSumLePred := by
  intro b hb M
  exact ArithmeticFunction.log_exp_sum_le_lem_2 hb M

end Corollaries
