module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs50
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure1164

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem Ext.ConvexMeasureReductionNs2.convex_measure_eq_lem_4508 {y : h.W.M.F} (hy : h.ConvexMeasureReductionNs2 y) : IsConvexMeasureExistsPred128 y := by
  obtain ⟨hfin, hw⟩ := hy
  have hex : ∀ U ∈ Set.range y.step, ∃ I : Finset CombinatoricsGraphNs16, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F I) Unit U := by
    rintro _ ⟨a, rfl⟩
    exact convex_measure_exists_lem_498 (hw a)
  choose! f hf using hex
  refine ⟨hfin.toFinset.biUnion f, convex_measure_prop_lem_890 fun t => ?_⟩
  have hm : y.step t ∈ Set.range y.step := ⟨t, rfl⟩
  exact ConvexMeasureNs826.matrix_linear_subset_lem_88 (disjoint_mem_lem_4 (Finset.subset_biUnion_of_mem f (hfin.mem_toFinset.2 hm)))
    (ConvexMeasureNs826.matrix_linear_exists_lem_1358 (hf _ hm))

end AnalyticZeroFree.Field
