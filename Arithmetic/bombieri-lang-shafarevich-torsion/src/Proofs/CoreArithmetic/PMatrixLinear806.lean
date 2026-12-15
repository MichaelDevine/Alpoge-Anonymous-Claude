import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists
import Proofs.CoreArithmetic.CoreArithmeticNs672MatrixLinear486
set_option autoImplicit false

namespace TorsionPoints.P
open Matrix MatrixLinearNs2372 CoreArithmeticNs672
theorem matrixLinearDef_806 : IsMatrixLinearEqPred62 := by
  rintro k ι κ _ _ _ _ L L' ⟨g, τ, E, φ, d, s, a, j, c, m⟩ ⟨g', τ', E', φ', d', s', a', j', c', m'⟩
  have z : ∀ (R : Type) [CommRing R] i, IsAbsPropPred2 R (matrixLinearDef_486 (.refl _) (complexAnalyticDef_42 finSumFinEquiv) (φ i) (φ' i)) = matrixLinearDef_486 _ _ (IsAbsPropPred2 R (φ i)) (IsAbsPropPred2 R (φ' i)) :=
    fun R _ i => matrix_eq_lem_2328 _ _ _ _ Int.cast_zero
  refine ⟨g + g', matrixLinearDef_486 finSumFinEquiv finSumFinEquiv τ τ', matrixLinearDef_486 (.refl _) (.refl _) E E', fun i => matrixLinearDef_486 (.refl _) (complexAnalyticDef_42 finSumFinEquiv) (φ i) (φ' i),
    by rw [Fintype.card_sum, mul_add, d, d'], sumDef_8 _ s s', by rw [core_arithmetic_eq_lem_16690, a, a', matrix_eq_zero_lem_72], ?_, fun i => ?_, fun σ => ?_⟩
  · simp only [core_arithmetic_mem_lem_1118 (finSumFinEquiv (m := g) (n := g')), ← j, ← j', z, core_arithmetic_eq_lem_16690, core_arithmetic_eq_of_matrix_lem_746, Fin.sum_univ_eight, core_arithmetic_eq_lem_13290]
  · rw [z, core_arithmetic_eq_lem_17688 _ s s', matrix_eq_zero_lem_72, core_arithmetic_eq_of_matrix_lem_746, c, c', ← core_arithmetic_eq_of_matrix_lem_746 _ (.refl _)]; rfl
  obtain ⟨⟨u, ⟨w, p, q⟩, r⟩, u', ⟨w', p', q'⟩, r'⟩ := And.intro (m σ) (m' σ)
  exact ⟨matrixLinearDef_486 (complexAnalyticDef_42 finSumFinEquiv) (complexAnalyticDef_42 finSumFinEquiv) u u', ⟨_, core_arithmetic_eq_lem_14220 _ p p', fun N => (matrix_eq_lem_2328 _ _ _ _ rfl).trans
    ((congrArg₂ _ (q N) (q' N)).trans (matrix_eq_lem_2328 _ _ _ _ Int.cast_zero).symm)⟩, fun i => by rw [z, core_arithmetic_eq_of_matrix_lem_746, r, r', ← core_arithmetic_eq_of_matrix_lem_746 _ (.refl _)]; rfl⟩
end TorsionPoints.P
