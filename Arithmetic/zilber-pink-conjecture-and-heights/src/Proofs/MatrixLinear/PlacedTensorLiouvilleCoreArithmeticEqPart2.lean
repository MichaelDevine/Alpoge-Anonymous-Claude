module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem core_arithmetic_eq_lem_11262 (e : κ ≃ ι) (X : M.Sub κ) : matrixLinearDef_900 (M := M) (X.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e)) = matrixLinearDef_900 X := by
  have hbot : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) (IsCoreArithmeticExistsPred526 R e) (⊥ : M.Sub κ) = ⊥ := by
    ext x
    simp only [matrix_linear_iff_lem_450, matrix_eq_lem_10, Submodule.mem_bot]
    refine ⟨fun hx => funext fun i => ?_, fun hx => by subst hx; rfl⟩
    simpa using congrFun hx (e.symm i)
  have htop : CoreArithmeticNs170.Sub.map (M := M.toCoreArithmeticNs170) (IsCoreArithmeticExistsPred526 R e) (⊤ : M.Sub ι) = ⊤ := by
    ext y
    simp only [matrix_linear_iff_lem_948, matrix_linear_eq_lem_212, Submodule.mem_top, true_and, iff_true]
    exact ⟨y ∘ e.symm, by ext; simp⟩
  rw [convex_measure_eq_of_matrix_lem_64 (IsCoreArithmeticExistsPred526 R e), matrix_linear_eq_lem_28, htop, top_inf_eq, hbot, inf_bot_eq, convex_measure_eq_zero_lem_754, add_zero]

omit [Fintype κ] in
theorem core_arithmetic_iff_lem_558 [Finite κ] {S : κ → M.Sub ι} {y} :
    y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact core_arithmetic_iff_lem_1006.trans (by simp)

theorem core_arithmetic_prop_of_matrix_lem_88 {t : Matrix κ ι R} (h : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) t ⊥ = ⊥)
    (A : M.Sub ι) : matrixLinearDef_900 (M := M) (A.map t) = matrixLinearDef_900 A := by
  rw [convex_measure_eq_of_matrix_lem_64 t A, h, inf_bot_eq, convex_measure_eq_zero_lem_754, add_zero]

end ConvexMeasureNs826
end PlacedTensorLiouville
