module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleLePart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixEq1992Part2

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
  have hO (φ : ℝ) : R.coreArithmeticDef_6.coreArithmeticDef_1058.convexMeasureDef_204 φ Unit = R.CoreArithmeticNs16 φ := by rw [R.matrix_card_eq_lem, CoreArithmeticNs170.Sub.matrix_mem_lem_262]
  have hatom : (fun p : T × ℝ => R.U p.1 ⊔ R.coreArithmeticDef_6.coreArithmeticDef_1058.convexMeasureDef_204 p.2 Unit) = R.coreArithmeticDef_6.U :=
    funext fun p => by rw [hO]; rfl
  have hgen : R.coreArithmeticDef_6.coreArithmeticDef_1058.GeneralPosition fun p : T × ℝ => R.U p.1 ⊔ R.coreArithmeticDef_6.coreArithmeticDef_1058.convexMeasureDef_204 p.2 Unit :=
    (congrArg (R.coreArithmeticDef_6.coreArithmeticDef_1058.GeneralPosition (A := T × ℝ)) hatom).mpr R.coreArithmeticDef_6.gen
  exact ⟨{
    N := R.coreArithmeticDef_6.coreArithmeticDef_1058
    core_arithmetic_prop_of_prime_lem_8 := R.core_arithmetic_prop_of_prime_lem_8
    U := R.U
    mono := R.mono
    prop_fld_522 := fun φ => (hO φ).symm
    gen := hgen
    shift := fun ϑ φ l => by
      have e : (⟨_, hgen.1 (l, φ)⟩ : R.coreArithmeticDef_6.coreArithmeticDef_1058.L Unit) = ⟨_, R.coreArithmeticDef_6.gen.1 (l, φ)⟩ :=
        Subtype.ext (congrFun hatom (l, φ))
      rw [e, hO]
      exact (R.coreArithmeticDef_6.core_arithmetic_eq_lem_15964 ϑ (l, φ) _).trans (R.core_arithmetic_eq_lem_944 ϑ (l, φ))
    value := fun φ ρ κ _ _ v l => by rw [R.matrix_card_eq_lem]; exact R.card_eq_of_matrix_lem_16 φ v l }⟩

theorem convex_measure_eq_lem_1616 : Nonempty τ.ConvexMeasureNs462 :=
  τ.tensor_liouville_eq_lem_928.elim fun R => R.convex_measure_eq_lem_1616
end ConvexMeasureNs1812

end PlacedTensorLiouville
