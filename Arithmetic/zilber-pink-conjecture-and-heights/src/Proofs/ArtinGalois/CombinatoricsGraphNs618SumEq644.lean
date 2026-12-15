module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureExistsPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs186CoreArithmetic2Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace ArtinGaloisNs1580
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem sum_eq_lem_644 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.SumStruct100 k A) (x : h.W.M.F) :
    ∑ j, tensorLiouvilleDef_126 x (FilteredRingGrading.propIndicator (A j)) = x.integrable_integral_eq_of_tendsto_lem := by
  have hj : ∀ j, tensorLiouvilleDef_126 x (FilteredRingGrading.propIndicator (A j)) =
      ∫ a, (PlacedTensorLiouville.ConvexMeasureNs2062.val (A j ⊓ x.step a) - if a ≤ 0 then PlacedTensorLiouville.ConvexMeasureNs2062.val (A j) else 0) := by
    intro j
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
    exact PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186.integral_le_lem_134 (A j) x
  simp_rw [hj]
  rw [← MeasureTheory.integral_finset_sum _
    (fun j _ => PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186.integrable_le_lem_4 (A j) x)]
  rw [← PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186.convex_measure_eq_lem_2104 x, PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186.integral_le_lem_134]
  congr 1
  funext a
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ j, PlacedTensorLiouville.ConvexMeasureNs2062.val (A j ⊓ x.step a) = PlacedTensorLiouville.ConvexMeasureNs2062.val ((⊤ : h.W.M.Sub Unit) ⊓ x.step a) := by
    simp only [ConvexMeasureNs826.convex_measure_eq_lem_1920, top_inf_eq]
    rw [← hA.sum (x.step a)]
    exact Finset.sum_congr rfl fun j _ => by rw [inf_comm]
  have h2 : ∑ j, PlacedTensorLiouville.ConvexMeasureNs2062.val (A j) = PlacedTensorLiouville.ConvexMeasureNs2062.val (⊤ : h.W.M.Sub Unit) := by
    simp only [ConvexMeasureNs826.convex_measure_eq_lem_1920]
    rw [← hA.sum ⊤]
    exact Finset.sum_congr rfl fun j _ => by rw [top_inf_eq]
  rw [h1]
  split_ifs with ha
  · rw [h2]
  · simp

end ArtinGaloisNs1580

end AnalyticZeroFree.Field
