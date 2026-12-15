module
public import Proofs.ZetaLSeries.CorollariesZetaLseriesEqPart2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNe
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticNePart3
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart6

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem core_arithmetic_eq_lem_25146 {τ₁ τ₂ : ℍ} (h : discrMatrixDef τ₁ = discrMatrixDef τ₂) :
    ∃ g : SL(2, ℤ), g • τ₁ = τ₂ := by
  obtain ⟨μ, hμ, h₄, h₆⟩ := core_arithmetic_ne_zero_lem_304 h
  have hν : μ⁻¹ ≠ 0 := inv_ne_zero hμ
  refine matrix_linear_eq_lem_11184 hν (abelian_heights_eq_lem_48 ?_ ?_)
  · rw [zeta_lseries_eq_lem_6, zeta_lseries_eq_lem_6, h₄]
    field_simp
  · rw [zeta_lseries_eq_lem_32, zeta_lseries_eq_lem_32, h₆]
    field_simp

end Corollaries
