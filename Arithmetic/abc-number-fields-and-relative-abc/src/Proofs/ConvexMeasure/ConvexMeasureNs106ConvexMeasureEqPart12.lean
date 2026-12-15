import Proofs.ConvexMeasure.EConvexMeasureStruct124Part2

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.ConvexMeasureNs106
open PlacedTensorLiouville PlacedTensorLiouville.Heights Arithmetic2.E

theorem convex_measure_eq_lem_5308 : ExpSumStruct := by
  intro σ _ Z z π h Q hQ
  obtain ⟨hl, ht⟩ := h
  unfold TensorRestricts
  have hQ' : ∀ α, (1 : ℤ) ≤ (Q α : ℤ) := fun α => by exact_mod_cast hQ α
  refine (ConvexMeasureIndexNs.convex_measure_le_lem_2346 hl (fun α => (Q α : ℤ)) hQ'
      (Measure.pi fun α => expDef_50 (z α))).trans ?_
  refine add_le_add ht ((sum_le_lem_110 z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_))
  split_ifs with h1
  · simp only [h1, Nat.cast_one, convex_measure_eq_lem_286, abs_eq_zero_lem_432, le_refl]
  · exact exp_le_lem_552 (z α) (hQ α)

end Arithmetic2.E.ConvexMeasureNs106
