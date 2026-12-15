module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSub
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem core_arithmetic_eq_lem_11262 (e : κ ≃ ι) (X : M.Sub κ) : matrixLinearDef_900 (M := M) (X.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e)) = matrixLinearDef_900 X := by
  rw [convex_measure_eq_of_matrix_lem_64 (IsCoreArithmeticExistsPred526 R e)]
  have h₁ : (X.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e)).map (IsCoreArithmeticExistsPred526 R e) = X := submodule_iff_lem_212 fun y => by
    simp only [matrix_linear_iff_lem_948, matrix_linear_iff_lem_450]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e) ⊥ = ⊥ := bot_unique fun x hx => submodule_iff_lem_2.2 <| by
    have : x ∘ e = 0 := submodule_iff_lem_2.1 (matrix_linear_iff_lem_450.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, convex_measure_eq_zero_lem_754, add_zero]

omit [Fintype κ] in
theorem core_arithmetic_iff_lem_558 [Finite κ] {S : κ → M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem core_arithmetic_prop_of_matrix_lem_88 {t : Matrix κ ι R} (h : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) t ⊥ = ⊥) (A : M.Sub ι) :
    matrixLinearDef_900 (M := M) (A.map t) = matrixLinearDef_900 A := by
  rw [convex_measure_eq_of_matrix_lem_64 t A, h, inf_bot_eq, convex_measure_eq_zero_lem_754, add_zero]

end ConvexMeasureNs826
end PlacedTensorLiouville
