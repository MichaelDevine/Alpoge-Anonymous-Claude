module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleLe
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixEq1992

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

namespace ConvexMeasureNs1812
variable {T : Type} [Preorder T] (τ : ConvexMeasureNs1812 T)

theorem CoreArithmeticNs866.convex_measure_eq_lem_1616 {τ : ConvexMeasureNs1812 T} (R : τ.CoreArithmeticNs866) : Nonempty τ.ConvexMeasureNs462 := by
  have hO : ∀ φ, R.coreArithmeticDef_6.coreArithmeticDef_1058.convexMeasureDef_204 φ Unit = R.CoreArithmeticNs16 φ := fun φ => (R.matrix_card_eq_lem φ Unit).trans (CoreArithmeticNs170.Sub.matrix_mem_lem_262 _)
  have hU : (fun p : T × ℝ => R.U p.1 ⊔ R.coreArithmeticDef_6.coreArithmeticDef_1058.convexMeasureDef_204 p.2 Unit) = R.coreArithmeticDef_6.U :=
    funext fun p => congrArg (R.U p.1 ⊔ ·) (hO p.2)
  refine ⟨⟨R.coreArithmeticDef_6.coreArithmeticDef_1058, R.core_arithmetic_prop_of_prime_lem_8, R.U, R.mono, fun φ => (hO φ).symm, hU ▸ R.coreArithmeticDef_6.gen, fun ϑ φ l => ?_,
    fun φ ρ κ _ _ v l => ?_⟩⟩
  · simp only [hO]
    exact R.coreArithmeticDef_6.core_arithmetic_eq_lem_15964 ϑ (l, φ) _
  · rw [R.matrix_card_eq_lem]
    exact R.card_eq_of_matrix_lem_16 φ v l
theorem convex_measure_eq_lem_1616 : Nonempty τ.ConvexMeasureNs462 := τ.tensor_liouville_eq_lem_928.elim CoreArithmeticNs866.convex_measure_eq_lem_1616
end ConvexMeasureNs1812

end PlacedTensorLiouville
