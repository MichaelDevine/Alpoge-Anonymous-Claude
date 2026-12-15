import Proofs.ConvexMeasure.EConvexMeasureStruct124Part2

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.ConvexMeasureNs106
open PlacedTensorLiouville PlacedTensorLiouville.Heights Arithmetic2.E

def convexMeasureDef_434 (g : SchemesCurvesNs400) : towerBound ≃ᵐ towerBound where
  toEquiv := g.1.symm
  measurable_toFun := measurable_eq_lem_66 g⁻¹
  measurable_invFun := measurable_eq_lem_66 g

theorem convex_measure_eq_lem_5186 : ConvexMeasureStruct22 := by
  intro σ _ Z Z' π g _ _ h
  have hP : CoreArithmeticInjNs2.map (convexMeasureDef_434 g) = CoreArithmeticInjNs2 := convex_measure_mem_lem_222 g⁻¹
  have hs : {ω | ∃ α, convexMeasureDef_90 g Z α ω ≠ convexMeasureDef_90 g Z' α ω} =
      (convexMeasureDef_434 g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω} := rfl
  have he : CoreArithmeticInjNs2.real ((convexMeasureDef_434 g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) =
      CoreArithmeticInjNs2.real {ω | ∃ α, Z α ω ≠ Z' α ω} := by
    simp only [Measure.real]
    rw [← (convexMeasureDef_434 g).map_apply, hP]
  unfold MatrixLinearNs2764 card_abs_prod_le_lem at h ⊢
  rw [hs, he]
  exact h

end Arithmetic2.E.ConvexMeasureNs106
