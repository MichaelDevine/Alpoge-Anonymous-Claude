module

public import Proofs.NumberField.NumberFieldMatrixLinearMap14
public import Proofs.Matrix.MatrixFinrankSubmoduleEqZero4
public import Proofs.Matrix.MatrixLinearMapFinsetEq2
public import Proofs.Finset.ExpLogFinsetLe10

@[expose] public section

namespace AuxNs3019

theorem aux_lem_2456 : finsetSumDef_134 := by
  intro V _ _ _ c₀ c w hw hsum m₁ k hk
  exact AuxNs1262.sum_eq_zero_lem_18 c₀ c hw hsum m₁ hk

theorem aux_lem_22082 : matrixLinearMapFinsetDef_3 := by
  intro F _ _ _ f hf t
  exact Matrix.SpecialLinearGroup.matrix_card_le_of_linear_map_lem f hf t

theorem aux_lem_30813 : expLogFinsetDef_3 := by
  intro b hb M
  exact ArithmeticFunction.exp_log_le_lem_19 hb M

end AuxNs3019
