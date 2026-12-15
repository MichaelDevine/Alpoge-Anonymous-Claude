module
public import Proofs.MatrixLinear.CorollariesMatrixDetZmodPart5
public import Proofs.CombinatoricsGraph.CorollariesDiffOnDiffPart2
public import Proofs.ComplexAnalytic.CorollariesConvexMeasureExistsPart2
public import Proofs.MatrixLinear.CorollariesMatrixLinearLePart3

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

theorem core_arithmetic_prop_lem_1996 (hF : IsMatrixPrimeSumExistsPred) (matrix_eq_zero_lem_168 : IsAbelianHeightsIffPred10) (hO : IsAnalyticOrderEqZeroPred) (hSt : IsCardEqZeroPred4)
    (hI : DiffCardAbsStruct) (hL : IsMatrixLogPrimeLePred)
    (hH : IsLogSumLePred12) (hD : IsLogExpSumLePred) (hS : IsNormAbsLePred6) : IsPrimeZmodNeZeroPred4 := by
  intro p _ t N₀ m₀ c F hp ht H
  obtain ⟨A, r, b, β, n, m, R, h⟩ := H.matrix_linear_exists_lem_1446 hF hp ht
  exact ⟨N₀ / 50000, A, r, b, β, n, m, R,
    { pos := h.pos
      pole := h.pole
      expansion := h.expansion
      prop_fld_472 := h.prop_fld_472
      level := h.level
      tensor := h.tensor
      twist := h.twist
      convex_measure_eq_of_cont_lem_46 := h.convex_measure_eq_of_cont_lem_46
      matrix_linear_le_of_mvpoly_poly_lem_2 := h.matrix_linear_le_of_mvpoly_poly_lem_2
      order := fun ψ τ₁ τ₂ s hψ hs => h.order ψ τ₁ τ₂ s hψ hs
      ne_zero := fun ψ τ₁ τ₂ hψ hX => h.matrix_linear_ne_zero_lem_18 hF matrix_eq_zero_lem_168 hO hSt H ht ψ τ₁ τ₂ hψ hX
      size := fun ψ τ₁ τ₂ hψ => h.size matrix_eq_zero_lem_168 hI hL hH hD hS H hp ht ψ τ₁ τ₂ hψ }⟩

end Corollaries
