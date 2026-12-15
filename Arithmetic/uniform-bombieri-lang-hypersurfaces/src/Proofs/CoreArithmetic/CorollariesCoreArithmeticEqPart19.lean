module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart17
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart51
public import Proofs.CoreArithmetic.CorollariesCardEq236
public import Proofs.MatrixLinear.CorollariesMatrixLinearIff
public import Proofs.MatrixLinear.CorollariesMatrixLinearIffPart3
public import Proofs.MatrixLinear.CorollariesDerivEq100

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem core_arithmetic_eq_lem_4376 : IsCardEqZeroPred4 := by
  intro τ
  split_ifs with h₀ h₁
  · obtain ⟨g, hg⟩ := (core_arithmetic_eq_lem_5572.2 UpperHalfPlane.ρ τ).1 (core_arithmetic_eq_zero_lem_18.trans h₀.symm)
    subst hg
    rw [card_eq_lem_236, card_eq_lem_658]
  · obtain ⟨g, hg⟩ := (core_arithmetic_eq_lem_5572.2 UpperHalfPlane.I τ).1 (matrix_linear_eq_lem_4524.trans h₁.symm)
    subst hg
    rw [card_eq_lem_236, card_eq_lem_30]
  · exact card_eq_lem_496 h₀ h₁

end Corollaries
