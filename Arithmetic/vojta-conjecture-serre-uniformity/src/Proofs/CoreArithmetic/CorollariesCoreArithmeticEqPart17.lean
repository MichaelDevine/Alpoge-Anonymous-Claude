module
public import Proofs.ComplexAnalytic.CorollariesAnalyticAbsLt
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart22

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem core_arithmetic_eq_lem_5572 : IsAbelianHeightsIffPred10 := by
  refine ⟨surj_eq_lem_12, fun τ₁ τ₂ => ⟨core_arithmetic_eq_lem_25146, ?_⟩⟩
  rintro ⟨g, rfl⟩
  exact (core_arithmetic_mem_lem_484 g τ₁).symm

end Corollaries
